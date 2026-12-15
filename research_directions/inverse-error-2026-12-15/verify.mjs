// node verify.mjs
// Independent finite check for the report on the worst inverse error.
// All multipliers, offsets and Collatz states use integer arithmetic.
// Number is used for loop counts, indices, parities and small output only.

const N = 8192

function requireTrue(test, message) {
  if (!test) throw new Error(message)
}

function step(x) {
  return (x & 1n ? 3n*x + 1n : x) >> 1n
}

// g grows at each step just enough to maintain a multiplier >= 1.
// At each length we also examine the other candidate g[0..n-1)1.
function words(n) {
  let p = 1n, q = 1n, c = 0n
  const powers = [1n], bits = [], counts = [0], cuts = []
  const opt = [0n], low = [0n], samples = []
  for (let t = 1; t <= n; ++t) {
    q *= 2n
    const rise = p < q
    const newC = 3n*c + q/2n
    opt.push(newC / (3n*p))
    bits.push(Number(rise))
    if (rise) {
      p *= 3n
      c = newC
      powers.push(p)
    }
    requireTrue(q <= p && p < 3n*q, "invalid prefix gain")
    counts.push(powers.length - 1)
    low.push(c/p)
    if (p > 2n*q && t < n) {
      requireTrue(rise, "non-rise at cut")
      cuts.push(t)
    }
    if ([5, 51, 100, 500, 1000, 2048, 4096, n].includes(t)) {
      samples.push([t, counts[t-1]+1, Number(opt[t]), Number(low[t])])
    }
  }
  return {powers, bits, counts, cuts, opt, low, samples}
}

// Aligned inputs X,Z have a remaining difference D in rise counts.
// Store c = X-3^D Z for D>=0 and c = 3^(-D) X-Z otherwise.
// The current parities differ exactly when c is odd.
function advance(D, c, i, powers) {
  const j = i ^ Number(c & 1n)
  const E = D + i - j
  let u
  if (D >= 0 && E >= 0) {
    u = (i ? 3n*c+1n : c) - (j ? powers[E] : 0n)
  } else {
    u = (j ? 3n*c-1n : c) + (i ? powers[-E] : 0n)
  }
  requireTrue(!(u & 1n), "non-integral transition")
  return [E, u >> 1n, j]
}

// A first loss of either candidate would have a shortest beating
// path starting at a cut d in cuts. Check both possible final letters
// before following the common low prefix one step further.
function sweep(n, w) {
  const {powers, counts, cuts, bits} = w
  let labels = 0, steps = 0, maxGap = 0
  for (const d of cuts) {
    const size = n-d
    // c0 = 3 A(v) - A(u) lies in [-size,size] and is 2 mod 3.
    for (let c0 = -size + (size+2)%3; c0 <= size; c0 += 3) {
      let c = BigInt(c0), D = 1, r = 0
      ++labels
      for (let t = d; t < n; ++t) {
        ++steps
        const need = counts[t+1-d]
        // A final rise against a fall requires Z = 3X+1.
        // A final fall against a rise requires X = 3Z+1.
        if ((D === -1 && c === -1n && r >= need) ||
            (D === 1 && c === 1n && !bits[t] && r+1 >= need)) {
          throw new Error("possible defeat at " + JSON.stringify({d, c0, t, D}))
        }
        const [E, u, j] = advance(D, c, bits[t], powers)
        r += j
        if (r < need) break
        c = u
        D = E
        maxGap = Math.max(maxGap, Math.abs(D))
      }
    }
  }
  return {cuts: cuts.length, labels, steps, maxGap}
}

function checkStarts(N) {
  // If a prefix contracts at step i with j rises for the first time,
  // all preceding multipliers are >= 1. An actual increase forces
  // x < j*3^j/(3*(2^i - 3^j)).
  let ceil=0n, triple=1n, binary=1n, j=0, index=0
  for (let i=1;i<=N;++i) {
    binary*=2n
    if(3n*triple<binary){++j;triple*=3n}
    if(!(triple<binary && binary<3n*triple))throw Error("bracket")
    const cap=BigInt(j)*triple/(3n*(binary-triple))
    if(cap>ceil){index=i;ceil=cap}
  }
  let visits=0, longest=0, holder=0n, nonStrict=0
  for (let x=1n;x<=ceil;++x) {
    let a=x,t=0,p=1n,q=1n
    while (t<N&&p>=q) {
      if(a&1n){a=3n*a+1n;p*=3n}
      a>>=1n;q<<=1n;++t
    }
    if(p<q&&a>x)throw Error("counterexample "+x)
    if(p<q&&a===x)++nonStrict
    visits+=t
    if(t>longest){longest=t;holder=x}
  }
  return {index,cutoff:Number(ceil),visits,longest,holder:String(holder),nonStrict}
}

// Direct coordinate test covering both crossings of D=0.
function pairs(powers) {
  const diff = (D, x, z) => D >= 0 ? x-powers[D]*z : powers[-D]*x-z
  let cases = 0
  for (let D = -6; D <= 6; ++D) {
    for (let x = 0n; x < 64n; ++x) {
      for (let z = 0n; z < 64n; ++z) {
        const i = Number(x&1n), j = Number(z&1n)
        const [E, c, v] = advance(D, diff(D,x,z), i, powers)
        requireTrue(v === j && E === D+i-j && c === diff(E, step(x), step(z)),
                    "coordinate mismatch")
        const final = E === 0 && i !== j && step(x) === step(z)
        const flagged = D === 1 && i === 0 && diff(D,x,z) === 1n ||
                        D === -1 && i === 1 && diff(D,x,z) === -1n
        requireTrue(final === flagged, "final test mismatch")
        ++cases
      }
    }
  }
  return cases
}

// Check each candidate separately on a smaller range using actual inputs.
// Compute the representative from its parities, then add one binary period.
// For a rival with s steps and b rises, its start lies in
// [2^s y / 3^b - b/3, 2^s y / 3^b] if it has no contracting prefix.
// The shortest rival has this property. Test all counts with larger
// multiplier, and test all smaller inputs in case of a tie.
function direct(n, w) {
  let cases = 0, trials = 0
  for (let t = 1; t <= n; ++t) {
    for (let last = w.bits[t-1]; last <= 1; ++last) {
      let x = 0n, y = 0n, p = 1n, q = 1n, h = 0
      for (let i = 0; i < t; ++i) {
        const j = i+1 === t ? last : w.bits[i]
        if (Number(y&1n) !== j) { x += q; y += p }
        y = step(y)
        if (j) { p *= 3n; ++h }
        q *= 2n
      }
      x += q
      y += p
      requireTrue(q*y/p-x === (last ? w.opt[t] : w.low[t]), "wrong tag")
      for (let s = 0; s <= t; ++s) {
        const r = 1n << BigInt(s)
        for (let b = s; b >= 0 && w.powers[b]*q >= p*r; --b) {
          const m = w.powers[b], end = r*y/m
          const lo = end-BigInt(Math.ceil(b/3))
          for (let z = lo; z <= end; ++z) {
            if (m*q === p*r && z >= x) continue
            ++trials
            let a = z, count = 0
            for (let k = 0; k < s; ++k) {
              count += Number(a&1n)
              a = step(a)
            }
            requireTrue(count !== b || a !== y, "direct rival")
          }
        }
      }
      ++cases
    }
  }
  return {cases, trials}
}

// Compute all inverse errors across the first period by a separate forward
// enumeration. Starts above the target cannot improve on the empty path.
// Only use short depths so that array indices remain small.
function exact(n, w) {
  let targets = 0
  for (let t = 0; t <= n; ++t) {
    const cap = 3**t, gain = 1n << BigInt(t)
    const best = Array(cap).fill(gain)
    const least = Array.from({length: cap}, (_, i) => BigInt(i))
    for (let x = 0; x < cap; ++x) {
      let y = BigInt(x), p = gain
      for (let i = 0; i < t; ++i) {
        p = (y & 1n ? 3n*p : p) >> 1n
        y = step(y)
        if (y >= BigInt(cap)) continue
        if (best[y] < p) best[y] = p
        if (least[y] > BigInt(x)) least[y] = BigInt(x)
      }
    }
    let largest = 0n
    for (let y = 0; y < cap; ++y) {
      const e = gain*BigInt(y)/best[y] - least[y]
      requireTrue(e >= 0n, "negative error")
      if (e > largest) largest = e
      ++targets
    }
    requireTrue(largest === w.opt[t], "exhaustive error mismatch")
  }
  return targets
}

const w = words(N)
const output = {
  through: N,
  coordinateChecks: pairs(w.powers),
  directThrough64: direct(64, w),
  exhaustiveTargetsThrough11: exact(11, w),
  smallStarts: checkStarts(N),
  rivalCheck: sweep(N, w),
  finalRiseImprovesTag: w.opt.filter((a,t) => a > w.low[t]).length,
  columns: ["time", "rises", "worst error", "low word tag"],
  samples: w.samples
}
console.log(JSON.stringify(output, null, 2))
