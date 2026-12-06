#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

// Exact shortcut Collatz iteration. No conjectural bound enters the algorithm.
// Large blocks use the standard affine parity polynomial, composed by binary
// splitting. Resource limits produce an unresolved result, never success.
struct Poly { mpz_class a, b; unsigned long k, odd; };
struct Small { unsigned long a, b, odd; };
static std::vector<std::vector<Small>> leaf;
static constexpr unsigned LEAF = 12;

static void init_leaf() {
  leaf.resize(LEAF + 1);
  for (unsigned k = 0; k <= LEAF; ++k) {
    leaf[k].resize(1UL << k);
    for (unsigned long r = 0; r < (1UL << k); ++r) {
      unsigned long y = r, a = 1, odd = 0;
      for (unsigned j = 0; j < k; ++j) {
        if (y & 1) { y = (3*y + 1)/2; a *= 3; ++odd; }
        else y /= 2;
      }
      leaf[k][r] = {a, (y << k) - a*r, odd};
    }
  }
}

static mpz_class low_bits(const mpz_class& n, unsigned long k) {
  mpz_class r;
  mpz_fdiv_r_2exp(r.get_mpz_t(), n.get_mpz_t(), k);
  return r;
}

static Poly polynomial(const mpz_class& r, unsigned long k) {
  if (k <= LEAF) {
    const auto& p = leaf[k][r.get_ui() & ((1UL << k)-1)];
    return {mpz_class(p.a), mpz_class(p.b), k, p.odd};
  }
  const unsigned long k1 = k/2, k2 = k-k1;
  Poly p = polynomial(low_bits(r, k1), k1);
  mpz_class next = (p.a*r + p.b) >> k1;
  Poly q = polynomial(low_bits(next, k2), k2);
  return {q.a*p.a, q.a*p.b + (q.b << k1), k, p.odd + q.odd};
}

static std::vector<std::string> split(const std::string& s, char sep) {
  std::stringstream stream(s);
  std::vector<std::string> out;
  std::string part;
  while (std::getline(stream, part, sep)) out.push_back(part);
  return out;
}

static mpz_class power(unsigned long base, unsigned long exponent) {
  mpz_class n;
  mpz_ui_pow_ui(n.get_mpz_t(), base, exponent);
  return n;
}

static mpz_class construct(const std::string& encoding) {
  const auto p = split(encoding, ':');
  if (p.size() == 2 && p[0] == "mersenne") return power(2, std::stoul(p[1]))-1;
  if (p.size() == 2 && p[0] == "nines") return power(10, std::stoul(p[1]))-1;
  if (p.size() == 2 && p[0] == "repunit") return (power(10, std::stoul(p[1]))-1)/9;
  if (p.size() == 3 && p[0] == "defect") return power(2, std::stoul(p[1]))-mpz_class(p[2]);
  if (p.size() == 2 && p[0] == "reset") {
    mpz_class numerator = power(2, 6*std::stoul(p[1])+2)-13;
    if (!mpz_divisible_ui_p(numerator.get_mpz_t(), 9)) throw std::runtime_error("nonintegral reset");
    return numerator/9;
  }
  if (p.size() == 3 && p[0] == "repeat") {
    if (p[1].empty() || p[1][0] != '1' || p[1].find_first_not_of("01") != std::string::npos)
      throw std::runtime_error("binary block required");
    mpz_class block(p[1], 2), denominator = power(2, p[1].size())-1;
    return block*((power(2, p[1].size()*std::stoul(p[2]))-1)/denominator);
  }
  if (p.size() == 3 && p[0] == "lift") {
    if (p[1].empty() || p[1].find_first_not_of("01") != std::string::npos)
      throw std::runtime_error("parity block required");
    mpz_class a=1, b=0, d=1;
    for (char c : p[1]) {
      if (c == '1') { a *= 3; b = 3*b+d; }
      d *= 2;
    }
    mpz_class delta=a-d, mod=power(2, std::stoul(p[2])), inv, n;
    if (delta <= 0 || !mpz_invert(inv.get_mpz_t(), delta.get_mpz_t(), mod.get_mpz_t()))
      throw std::runtime_error("expanding odd defect required");
    n = (-b*inv)%mod;
    if (n < 0) n += mod;
    return n == 0 ? mod : n;
  }
  if (p.size() == 2 && p[0] == "integer") return mpz_class(p[1]);
  throw std::runtime_error("unknown encoding");
}

static unsigned long bits(const mpz_class& n) { return mpz_sizeinbase(n.get_mpz_t(), 2); }

static void evaluate(const std::string& encoding, double time_limit) {
  mpz_class n=construct(encoding), original=n;
  if (n <= 1) throw std::runtime_error("start must exceed one");
  const unsigned long initial_bits=bits(n), bit_cap=8*initial_bits+4096;
  unsigned long long steps=0, odd=0, macros=0, phases=0, descent_by=0;
  unsigned long max_checkpoint_bits=initial_bits;
  const auto begun=std::chrono::steady_clock::now();
  std::set<mpz_class> seen;
  std::string status="unresolved";
  const auto elapsed=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-begun).count();};
  while (n > 1) {
    if (elapsed()>time_limit) {status="time_limit"; break;}
    if (bits(n)>bit_cap) {status="bit_limit"; break;}
    if (steps>1000000000ULL) {status="step_limit"; break;}
    // Repeating a nonterminal macro checkpoint proves a cycle. A macro cannot
    // visit 1 and later exceed 2, so the small-value branch prevents confusing
    // this with the ordinary stopped terminal orbit.
    if (n>100000 && !seen.insert(n).second) {status="nontrivial_cycle"; break;}
    if (n<=100000) {
      if (mpz_odd_p(n.get_mpz_t())) { n=(3*n+1)/2; ++odd; }
      else n >>= 1;
      ++steps;
    } else if (mpz_even_p(n.get_mpz_t())) {
      unsigned long e=mpz_scan1(n.get_mpz_t(), 0);
      n >>= e; steps += e; ++phases;
    } else {
      mpz_class plus=n+1;
      unsigned long h=mpz_scan1(plus.get_mpz_t(), 0);
      if (h>=64) {
        n=power(3,h)*(plus>>h)-1;
        max_checkpoint_bits=std::max(max_checkpoint_bits,bits(n));
        const unsigned long e=mpz_scan1(n.get_mpz_t(),0);
        n >>= e; steps += h+e; odd += h; ++phases;
      } else {
        // k < bitlength(n)-1 implies all intermediate values exceed one,
        // since every shortcut step is >= half of its input.
        const unsigned long k=bits(n)/2;
        Poly p=polynomial(low_bits(n,k),k);
        mpz_class numerator=p.a*n+p.b;
        if (!mpz_divisible_2exp_p(numerator.get_mpz_t(), k))
          throw std::runtime_error("affine divisibility failed");
        n=numerator>>k; steps+=k; odd+=p.odd; ++macros;
      }
    }
    max_checkpoint_bits=std::max(max_checkpoint_bits,bits(n));
    if (!descent_by && n<original) descent_by=steps;
  }
  if (n==1) status="reached_one";
  mpz_class residue=original%1000000007UL;
  std::cout << "{\"encoding\":\"" << encoding << "\",\"initial_bits\":" << initial_bits
            << ",\"above_2pow73\":" << (original>power(2,73)?"true":"false")
            << ",\"input_mod_1000000007\":\"" << residue << "\",\"status\":\"" << status
            << "\",\"shortcut_steps\":" << steps << ",\"ordinary_steps\":" << steps+odd
            << ",\"odd_steps\":" << odd << ",\"macro_blocks\":" << macros
            << ",\"long_phases\":" << phases << ",\"descent_observed_by_step\":" << descent_by
            << ",\"max_checked_checkpoint_bits\":" << max_checkpoint_bits
            << ",\"final_bits\":" << bits(n) << ",\"elapsed_seconds\":" << elapsed() << "}" << std::endl;
}

int main(int argc,char**argv) {
  try {
    init_leaf();
    if (argc<2) throw std::runtime_error("usage: large_patterns ENCODING [SECONDS]");
    if (std::string(argv[1])=="--batch") {
      std::string encoding;
      const double time_limit=argc>2 ? std::stod(argv[2]) : 120.0;
      while (std::getline(std::cin,encoding)) {
        if (!encoding.empty()) evaluate(encoding,time_limit);
      }
    } else if (std::string(argv[1])=="--advance") {
      if (argc!=4) throw std::runtime_error("usage: large_patterns --advance ENCODING STEPS");
      mpz_class n=construct(argv[2]);
      const unsigned long k=std::stoul(argv[3]);
      Poly p=polynomial(low_bits(n,k),k);
      mpz_class numerator=p.a*n+p.b;
      if (!mpz_divisible_2exp_p(numerator.get_mpz_t(),k))
        throw std::runtime_error("advance divisibility failed");
      mpz_class endpoint=numerator>>k;
      std::cout << "{\"steps\":" << k << ",\"odd_steps\":" << p.odd
                << ",\"endpoint_hex\":\"" << endpoint.get_str(16) << "\"}" << std::endl;
    } else {
      evaluate(argv[1], argc>2 ? std::stod(argv[2]) : 120.0);
    }
  } catch(const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
  return 0;
}
