import Collatz.StreamDigits

/-!
# The exact equivalence for the whole machine

At a fixed depth $d$, group prefixes into three kinds.

* If there has already been a contraction, reject.
* If the prefix has survived and $3^h\ge2^k$, accept.
* Otherwise remember $h$ and the low $s-d$ bits of $c$.

The following equivalence includes all cases. It identifies
precisely the states of the smallest layered machine reading
the ordinary input bits from low to high. The set of high bits
has size $2^{k-d}$. The proof also permits arbitrary extra
digits beyond the prescribed length.
-/

namespace Collatz.Survival

open Coverage

def query (k d x u : Nat) := ¬Contracts k (x+2^d*u)

def state (k s d x : Nat) :=
  if check d 0 0 x then label k s d (oddCount d x) (walk d x) else Bands.Key.no

variable {d k H s x y : Nat}

theorem whole (d x : Nat) : check d 0 0 x=true ↔ ¬Contracts d x := by
  rw [spec]
  simp only [Safe,Good,Contracts,Nat.zero_add,not_exists,not_and,Nat.not_lt]

theorem alive (ok : ¬Contracts d x) : Good d (oddCount d x) :=
  Nat.le_of_not_gt fun p => ok ⟨d,Nat.le_refl _,p⟩

theorem live_query (l : d≤k) (ok : ¬Contracts d x) :
    query k d x=reads k d (oddCount d x) (walk d x) := by
  funext u
  apply propext
  exact (show (¬Contracts k (x+2^d*u)) ↔
      (¬Contracts d x) ∧ Safe (k-d) d (oddCount d x) (3^oddCount d x*u+walk d x)
      from by simpa only [Nat.add_sub_of_le l] using split d (k-d) x u).trans (and_iff_right ok)

theorem live_state (k s : Nat) (ok : ¬Contracts d x) :
    state k s d x=label k s d (oddCount d x) (walk d x) := by
  rw [state,ite_eq_left ((whole ..).mpr ok)]

theorem dead (l : d≤k) (s : Nat) (no : Contracts d x) :
    query k d x=(fun _ => False) ∧ state k s d x=Bands.Key.no := by
  constructor
  · funext u
    apply propext
    apply iff_false_intro
    intro live
    obtain ⟨i,z,p⟩ := (contract_lift (Nat.le_refl d) x u).mpr no
    exact live ⟨i,by omega,p⟩
  · rw [state,ite_eq_right (fun e => (whole ..).mp e no)]

theorem mixed (l : d≤k) (s : Nat) (ok : ¬Contracts d x) (no : Contracts d y) :
    query k d x≠query k d y ∧ state k s d x≠state k s d y := by
  obtain ⟨f,g⟩ := dead l s no
  rw [live_query l ok,live_state k s ok,f,g]
  obtain ⟨v,p⟩ := possible k (walk d x) (alive ok)
  constructor
  · intro bad
    exact Eq.mp (congrFun bad v) p
  · unfold label; split <;> simp

theorem exact (a : Date k H s) (l : d≤k) :
    query k d x=query k d y ↔ state k s d x=state k s d y := by
  by_cases p : Contracts d x
  · by_cases q : Contracts d y
    · rw [(dead l s p).1,(dead l s q).1,(dead l s p).2,(dead l s q).2]
      simp
    obtain ⟨u,v⟩ := mixed l s q p
    simp [Ne.symm u,Ne.symm v]
  by_cases q : Contracts d y
  · obtain ⟨u,v⟩ := mixed l s p q
    simp [u,v]
  rw [live_query l p,live_query l q,live_state k s p,live_state k s q]
  exact reads_eq a l (alive p) (alive q)

theorem suffix (l : d≤k) (u : Nat) : query k d x (u%2^(k-d)) ↔ query k d x u := by
  have e := contract_lift (Nat.le_refl k) (x+2^d*(u%2^(k-d))) (u/2^(k-d))
  have b : x+2^d*(u%2^(k-d))+2^k*(u/2^(k-d))=x+2^d*u := by
    rw [Nat.add_assoc,show 2^k=2^d*2^(k-d) by rw [← Nat.pow_add,Nat.add_sub_of_le l],
      Nat.mul_assoc,← Nat.mul_add,Nat.mod_add_div]
  rw [b] at e
  exact not_congr e.symm

theorem fixed (a : Date k H s) (l : d≤k) :
    (∀ u, u<2^(k-d) → (query k d x u ↔ query k d y u)) ↔
      state k s d x=state k s d y := by
  rw [← exact a l]
  constructor
  · intro same
    funext u
    apply propext
    exact (suffix l u).symm.trans ((same _ (Nat.mod_lt _ (Nat.two_pow_pos _))).trans (suffix l u))
  · intro same u _
    rw [same]

end Collatz.Survival
