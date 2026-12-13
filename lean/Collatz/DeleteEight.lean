import Collatz.FourHalves

/-!
# A sharp first-landing replacement outside the multiples of eight

We now ask a different question. Can we remove a class of sources and still
represent its nondecreasing edges? A replacement for $k$ must lie outside the
omitted class and have exactly the same image under $F$ (`indexStep`).

For $k\equiv4\bmod8$, either $F(k)<k$ or some $j\not\equiv4\bmod8$ satisfies
$j\le4k+3$ and $F(j)=F(k)$ (`DeleteEight.replace_index`). This makes a search
for $j$ finite. If $j$ is larger than $k$, knowing that all smaller indices
converge says nothing about $j$.
-/

namespace Collatz.DeleteEight

private theorem via {n v : Nat} (e : T n = v) (hn : 1 < n) (hs : n%27 ≠ 20) :
    entry n = entry v := (entry_step hn hs).trans (congrArg entry e)

private theorem even {n v : Nat} (e : n = 2*v) : T n = v := by simp [e,T]

private theorem odd {n v : Nat} (e : 3*n+1 = 2*v) : T n = v := by
  unfold T
  split <;> omega

private theorem Lvia {n v : Nat} (e : T n = v) : landing n = entry v :=
  congrArg entry e

/-- The first odd step puts 11 and 23 modulo 27 in the stable class
8 modulo 9. Their shorter neighbors need special care for runs of length one. -/
private theorem pair {b : Nat} (hb : b%27 = 11 ∨ b%27 = 23) (h : b%2 = 1) :
    (b%8 ≠ 1 ∧ entry b = entry ((b-1)/2)) ∨ entry b = landing (2*b+1) := by
  obtain ⟨r,w,e,hw⟩ := split_twos_odd (x := (b+1)/2) (by omega)
  have f : b+1 = 2^(r+1)*w := by rw [Nat.pow_succ',Nat.mul_assoc]; omega
  have t : T b = (3*b+1)/2 := odd (by omega)
  have d : T b+1 = 2^r*(3*w) := by rw [Nat.mul_left_comm]; omega
  have start : entry b = entry (walk (r+1+2) b) :=
    (entry_step (by omega) (by unfold InS; omega)).trans (entry_run (by omega) d)
  rcases adjacent_merger f hw (by omega) with eq | eq
  · left
    have low := (adjacent_lower_iff f hw (by omega)).mp eq
    have notOne : b%8 ≠ 1 := by
      intro hh
      cases r with
      | zero => simp at e low; omega
      | succ r => rw [Nat.pow_succ',Nat.mul_assoc] at e; omega
    refine ⟨notOne,?_⟩
    rw [start,eq]
    let a := (b-1)/2
    have g : a+1 = 2^r*w := by unfold a; omega
    have ha : a%27 = 5 ∨ a%27 = 11 := by unfold a; omega
    change entry (walk (r+2) a) = entry a
    symm
    cases r with
    | zero =>
      have j : T a = a/2 := even (by simp at g; omega)
      exact (entry_step (by omega) (by unfold InS; omega)).trans
        (entry_step (x := T a) (by omega) (by unfold InS; omega))
    | succ r =>
      rw [Nat.pow_succ', Nat.mul_assoc] at g
      have j : T a = (3*a+1)/2 := odd (by omega)
      have k : T a+1 = 2^r*(3*w) := by rw [Nat.mul_left_comm]; omega
      exact (entry_step (by omega) (by unfold InS; omega)).trans (entry_run (by omega) k)
  · right
    have up : T (2*b+1) = 3*b+2 := odd (by omega)
    have g : T (2*b+1)+1 = 2^(r+1)*(3*w) := by rw [Nat.mul_left_comm]; omega
    rw [start,eq]
    exact (entry_run (by omega) g).symm

private theorem start {u : Nat} (hu : u%27 = 16) : landing (8*u) = entry u := by
  rw [Lvia (even (v := 4*u) (by omega)),
    via (even (v := 2*u) (by omega)) (by omega) (by omega),
    via (even (v := u) (by omega)) (by omega) (by omega)]

private theorem upper {u : Nat} (hu : u%27 = 16) : landing (32*u+21) = entry (3*u+2) := by
  rw [Lvia (odd (v := 48*u+32) (by omega)),
    via (even (v := 24*u+16) (by omega)) (by omega) (by omega),
    via (even (v := 12*u+8) (by omega)) (by omega) (by omega),
    via (even (v := 6*u+4) (by omega)) (by omega) (by omega),
    via (even (v := 3*u+2) (by omega)) (by omega) (by omega)]

private theorem lower {u : Nat} (hu : u%27 = 16) (h : u%4 = 3) :
    landing (3*u-1) = entry ((3*u-1)/4) := by
  rw [Lvia (even (v := (3*u-1)/2) (by omega)),
    via (even (v := (3*u-1)/4) (by omega)) (by omega) (by omega)]

private def Has (x z : Nat) : Prop :=
  ∃ y, InS y ∧ y%8 ≠ 0 ∧ y ≤ 4*x+21 ∧ (y%4 ≠ 0 ∨ y < x) ∧ landing y = z

private theorem prev {m n x : Nat} (e : T m = n) (hn : 1 < m) (hs : m%27 ≠ 20)
    (h : Has x (entry m)) : Has x (entry n) := by rwa [via e hn hs] at h

private theorem finish {m n x : Nat} (e : T m = n) (hs : m%27 = 20)
    (hm : m%8 ≠ 0) (cost : m ≤ 4*x+21 ∧ (m%4 ≠ 0 ∨ m < x)) : Has x (entry n) :=
  ⟨m,hs,hm,cost.1,cost.2,Lvia e⟩

-- The prefix 10000 from u gives n = 80 mod 81. Each row is one
-- progression modulo 729. The intermediate points must all avoid S.
private theorem small {u n : Nat} (hu : u%27 = 16) (e : 32*n = 3*u+1) :
    Has (8*u) (entry n) := by
  let k := n/729
  have cases9 : n = 80+729*k ∨
      n = 161+729*k ∨
      n = 242+729*k ∨
      n = 323+729*k ∨
      n = 404+729*k ∨
      n = 485+729*k ∨
      n = 566+729*k ∨
      n = 647+729*k ∨
      n = 728+729*k := by unfold k; omega
  rcases cases9 with g | g | g | g | g | g | g | g | g
  · -- OEEEEEEO
    rw [g]
    apply prev (m := 53+486*k) (odd (by omega)) (by omega) (by omega)
    apply prev (m := 106+972*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 212+1944*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 424+3888*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 848+7776*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 1696+15552*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 3392+31104*k) (even (by omega)) (by omega) (by omega)
    apply finish (m := 2261+20736*k) (odd (by omega)) (by omega) (by omega)
    omega
  · -- OOO
    rw [g]
    apply prev (m := 107+486*k) (odd (by omega)) (by omega) (by omega)
    apply prev (m := 71+324*k) (odd (by omega)) (by omega) (by omega)
    apply finish (m := 47+216*k) (odd (by omega)) (by omega) (by omega)
    omega
  · -- EEEEEEOEEO
    rw [g]
    apply prev (m := 484+1458*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 968+2916*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 1936+5832*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 3872+11664*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 7744+23328*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 15488+46656*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 10325+31104*k) (odd (by omega)) (by omega) (by omega)
    apply prev (m := 20650+62208*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 41300+124416*k) (even (by omega)) (by omega) (by omega)
    apply finish (m := 27533+82944*k) (odd (by omega)) (by omega) (by omega)
    omega
  · -- OEEEEEEO
    rw [g]
    apply prev (m := 215+486*k) (odd (by omega)) (by omega) (by omega)
    apply prev (m := 430+972*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 860+1944*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 1720+3888*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 3440+7776*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 6880+15552*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 13760+31104*k) (even (by omega)) (by omega) (by omega)
    apply finish (m := 9173+20736*k) (odd (by omega)) (by omega) (by omega)
    omega
  · -- OEEEEEEOOE
    rw [g]
    apply prev (m := 269+486*k) (odd (by omega)) (by omega) (by omega)
    apply prev (m := 538+972*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 1076+1944*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 2152+3888*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 4304+7776*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 8608+15552*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 17216+31104*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 11477+20736*k) (odd (by omega)) (by omega) (by omega)
    apply prev (m := 7651+13824*k) (odd (by omega)) (by omega) (by omega)
    apply finish (m := 15302+27648*k) (even (by omega)) (by omega) (by omega)
    omega
  · -- OOEEEEEEO
    rw [g]
    apply prev (m := 323+486*k) (odd (by omega)) (by omega) (by omega)
    apply prev (m := 215+324*k) (odd (by omega)) (by omega) (by omega)
    apply prev (m := 430+648*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 860+1296*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 1720+2592*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 3440+5184*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 6880+10368*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 13760+20736*k) (even (by omega)) (by omega) (by omega)
    apply finish (m := 9173+13824*k) (odd (by omega)) (by omega) (by omega)
    omega
  · -- OOOEE
    rw [g]
    apply prev (m := 377+486*k) (odd (by omega)) (by omega) (by omega)
    apply prev (m := 251+324*k) (odd (by omega)) (by omega) (by omega)
    apply prev (m := 167+216*k) (odd (by omega)) (by omega) (by omega)
    apply prev (m := 334+432*k) (even (by omega)) (by omega) (by omega)
    apply finish (m := 668+864*k) (even (by omega)) (by omega) (by omega)
    omega
  · -- OOEEEEOE
    rw [g]
    apply prev (m := 431+486*k) (odd (by omega)) (by omega) (by omega)
    apply prev (m := 287+324*k) (odd (by omega)) (by omega) (by omega)
    apply prev (m := 574+648*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 1148+1296*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 2296+2592*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 4592+5184*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 3061+3456*k) (odd (by omega)) (by omega) (by omega)
    apply finish (m := 6122+6912*k) (even (by omega)) (by omega) (by omega)
    omega
  · -- OEEEEEEOEEO
    rw [g]
    apply prev (m := 485+486*k) (odd (by omega)) (by omega) (by omega)
    apply prev (m := 970+972*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 1940+1944*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 3880+3888*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 7760+7776*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 15520+15552*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 31040+31104*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 20693+20736*k) (odd (by omega)) (by omega) (by omega)
    apply prev (m := 41386+41472*k) (even (by omega)) (by omega) (by omega)
    apply prev (m := 82772+82944*k) (even (by omega)) (by omega) (by omega)
    apply finish (m := 55181+55296*k) (odd (by omega)) (by omega) (by omega)
    omega

private theorem two {v : Nat} (h : (4*v+2)%27 = 23) :
    entry (4*v+2) = landing (2*(4*v+2)+1) := by
  have p : entry (4*v+2) = entry (3*v+2) :=
    (via (even (v := 2*v+1) (by omega)) (by omega) (by omega)).trans
      (via (odd (by omega)) (by omega) (by omega))
  have q : landing (2*(4*v+2)+1) = entry (3*v+2) :=
    (Lvia (odd (v := 12*v+8) (by omega))).trans
      ((via (even (v := 6*v+4) (by omega)) (by omega) (by omega)).trans
        (via (even (by omega)) (by omega) (by omega)))
  exact p.trans q.symm

private theorem one {v : Nat} (h : (8*v+1)%27 = 16) :
    entry (8*v+1) = entry (3*(8*v+1)+2) := by
  have p : entry (8*v+1) = entry (9*v+2) :=
    (via (odd (v := 12*v+2) (by omega)) (by omega) (by omega)).trans
      ((via (even (v := 6*v+1) (by omega)) (by omega) (by omega)).trans
        (via (odd (by omega)) (by omega) (by omega)))
  have q : entry (3*(8*v+1)+2) = entry (9*v+2) :=
    (via (odd (v := 36*v+8) (by omega)) (by omega) (by omega)).trans
      ((via (even (v := 18*v+4) (by omega)) (by omega) (by omega)).trans
        (via (even (by omega)) (by omega) (by omega)))
  exact p.trans q.symm

private theorem left100 {u c : Nat} (hu : u%27 = 16) (e : 8*c = 3*u+1)
    (hc : c%2 = 1) : Has (8*u) (entry ((c-1)/2)) := by
  have r : c%27 = 23 := by omega
  refine ⟨(u-3)/2,by unfold InS; omega,by omega,by omega,.inl (by omega),?_⟩
  have p : landing ((u-3)/2) = entry (2*c-2) := Lvia (odd (by omega))
  have q : entry (2*c-2) = entry (c-1) := via (even (by omega)) (by omega) (by omega)
  have z : entry (c-1) = entry ((c-1)/2) := via (even (by omega)) (by omega) (by omega)
  exact p.trans (q.trans z)

private theorem down100 {u v : Nat} (hu : u%27 = 16) (e : 8*(4*v) = 3*u+1) :
    Has (8*u) (entry (4*v)) := by
  have r : v%27 = 26 := by omega
  have p : entry (4*v) = entry (2*v) := via (even (by omega)) (by omega) (by omega)
  have q : entry (2*v) = entry v := via (even (by omega)) (by omega) (by omega)
  rw [p,q]
  exact small hu (by omega)

private theorem upper100 {u c : Nat} (hc : c%27 = 23) (e : 8*c = 3*u+1) :
    Has (8*u) (landing (2*c+1)) :=
  ⟨2*c+1,by unfold InS; omega,by omega,by omega,.inl (by omega),rfl⟩

private theorem swap {x a b : Nat} (h : Has x b) (e : a = b) : Has x a :=
  e.symm ▸ h

private theorem odd100 {u c : Nat} (hu : u%27 = 16) (e : 8*c = 3*u+1)
    (hc : c%27 = 23) (h : c%2 = 1) : Has (8*u) (entry c) := by
  rcases pair (b := c) (.inr hc) h with ⟨_,eq⟩ | eq
  · exact swap (left100 hu e h) eq
  · exact swap (upper100 hc e) eq

private theorem after100 {u c : Nat} (hu : u%27 = 16) (e : 8*c = 3*u+1) :
    Has (8*u) (entry c) := by
  have hc : c%27 = 23 := by omega
  by_cases h : c%2 = 1
  · exact odd100 hu e hc h
  by_cases div : c%4 = 0
  · have he : 8*(4*(c/4)) = 3*u+1 := by omega
    exact swap (down100 hu he) (congrArg entry (by omega))
  have ht : entry c = landing (2*c+1) := by
    have gen : ∀ v, v%27 = 23 → v = 4*(c/4)+2 → entry v = landing (2*v+1) := by
      intro v hv eq
      subst v
      exact two hv
    exact gen c hc (by omega)
  exact swap (upper100 hc e) ht

set_option maxHeartbeats 500000 in
private theorem main {u : Nat} (hu : u%27 = 16) (h : u%2 = 1) :
    Has (8*u) (entry u) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    have high (eq : entry u = entry (3*u+2)) : Has (8*u) (entry u) :=
      ⟨32*u+21,by unfold InS; omega,by omega,by omega,.inl (by omega),(upper hu).trans eq.symm⟩
    by_cases h3 : u%4 = 3
    · let b := (3*u+1)/2
      have be : 2*b = 3*u+1 := by unfold b; omega
      have eb : entry u = entry b := via (odd be.symm) (by omega) (by omega)
      rcases pair (b := b) (.inl (by omega)) (by omega) with ⟨notOne,lo⟩ | hi
      · have ep : landing (3*u-1) = entry u := by
          rw [lower hu h3,eb,lo,show (3*u-1)/4 = (b-1)/2 by omega]
        by_cases clear8 : (3*u-1)%8 ≠ 0
        · exact ⟨3*u-1,by unfold InS; omega,clear8,by omega,.inr (by omega),ep⟩
        let v := (3*u-1)/8
        have ev : 8*v = 3*u-1 := by unfold v; omega
        have hv : v%27 = 16 := by omega
        obtain ⟨y,hy,ret,cost,extra,eq⟩ := ih v (by omega) hv (by omega)
        exact ⟨y,hy,ret,by omega,by omega,eq.trans ((start hv).symm.trans (by rw [ev,ep]))⟩
      · apply high
        rw [eb,hi,show 2*b+1 = 3*u+2 by omega]
        exact (entry_step (x := 3*u+2) (by omega) (by unfold InS; omega)).symm
    by_cases five : u%8 = 5
    · let c := (3*u+1)/8
      have ce : 8*c = 3*u+1 := by unfold c; omega
      rw [via (odd (n := u) (v := 4*c) (by omega)) (by omega) (by omega),
          via (even (n := 4*c) (v := 2*c) (by omega)) (by omega) (by omega),
          via (even (n := 2*c) (v := c) (by omega)) (by omega) (by omega)]
      exact after100 hu ce
    apply high
    obtain ⟨v,hv⟩ : ∃ v, u = 8*v+1 := ⟨u/8,by omega⟩
    subst u
    exact one hu

/-- Every source with exactly three halvings has the same first landing
as a retained source at most four times as large, plus 21. -/
theorem replace_strong {x : Nat} (hs : InS x) (h : x%16 = 8) :
    ∃ y, InS y ∧ y%8 ≠ 0 ∧ y ≤ 4*x+21 ∧ (y%4 ≠ 0 ∨ y < x) ∧ landing y = landing x := by
  unfold InS at hs
  let u := x/8
  have hu : u%27 = 16 := by unfold u; omega
  have h8 : x = 8*u := by unfold u; omega
  rw [h8,start hu]
  exact main hu (by omega)

theorem replace {x : Nat} (hs : InS x) (h : x%16 = 8) :
    ∃ y, InS y ∧ y%8 ≠ 0 ∧ y ≤ 4*x+21 ∧ landing y = landing x := by
  obtain ⟨y,hy,clear8,cost,_,e⟩ := replace_strong hs h
  exact ⟨y,hy,clear8,cost,e⟩

theorem outside (k : Nat) : point k % 8 = 0 ↔ k%8 = 4 := by
  unfold point
  omega

private theorem exact_index {k : Nat} (h : k%8 = 4) (n : k%16 ≠ 4) :
    ∃ j, j%8 ≠ 4 ∧ j ≤ 4*k+3 ∧ indexStep j = indexStep k := by
  obtain ⟨y,sy,ret,le,eq⟩ := replace (point_mem k) (by unfold point; omega)
  refine ⟨y/27,?_,?_,?_⟩
  · rw [Ne, ← outside,point_index sy]
    exact ret
  · unfold point at le
    omega
  · unfold indexStep
    rw [point_index sy,eq]

theorem replace_index {k : Nat} (h : k%8 = 4) :
    indexStep k < k ∨ ∃ j, j%8 ≠ 4 ∧ j ≤ 4*k+3 ∧ indexStep j = indexStep k := by
  by_cases down : indexStep k < k
  · exact .inl down
  right
  by_cases n : k%16 = 4
  · obtain ⟨j,lt,other,e⟩ := FourHalves.earlier_image n (by omega)
    by_cases hj : j%8 = 4
    · obtain ⟨i,clean,le,eq⟩ := exact_index hj other
      exact ⟨i,clean,by omega,eq.trans e⟩
    · exact ⟨j,hj,by omega,e⟩
  exact exact_index h n

end Collatz.DeleteEight
