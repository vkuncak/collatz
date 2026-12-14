import Collatz.InverseLengths

/-!
# A first possible time always exists for eligible targets

For a positive rise count we need $3\nmid y$. This is also
sufficient. Suppose the destination is $y$. To add one rise
at the beginning of a path, solve
$$
 3x+1=2^a y.
$$
If $y\equiv2\bmod3$ take $a=1$. Otherwise take $a=2$.
The resulting $x$ is odd. We would like it to be eligible
as a destination in the next round as well. If $3\mid x$,
replace $x$ by $4x+1$. This costs two more divisions and
gives a number prime to three. Thus each rise costs at most
four steps. This bound only serves to make the minimum
well defined (`InverseTime.First`). This argument is from
[Alhawarat and Schimmelpfennig, proof of Theorem 3.1](https://doi.org/10.5281/zenodo.24998185).
We use it for shortcut paths with either parity of target.
-/

namespace Collatz.InverseTime

open WordGrowth

theorem lift_odd {x : Nat} (a : x%2=1) (t : Nat) :
    walk (t+1+2) (4*x+1)=walk (t+1) x ∧ oddCount (t+1+2) (4*x+1)=oddCount (t+1) x := by
  have e : T (4*x+1)=4*T x := by unfold T;split <;> split <;> omega
  have k : T (4*T x)=2*T x := by rw [T];split <;> omega
  have m : T (2*T x)=T x := by rw [T];split <;> omega
  rw [walk,orbit,e,orbit,k,orbit,m,orbit,oddCount,e,oddCount,k,oddCount,m,oddCount]
  have f : (4*x+1)%2=1 := by omega
  have g : 4*T x%2=0 := by omega
  simp [a,f,g]

theorem unit_nearby {h y t : Nat} (z : 0<h) (p : OddStart h y t) :
    UnitStart h y t ∨ UnitStart h y (t+2) := by
  have b := p.any.bound
  obtain ⟨x,o,e,r⟩ := p
  by_cases m : x%3=0
  · cases t with
    | zero => omega
    | succ t =>
      have a := lift_odd o t
      exact Or.inr ⟨4*x+1,by omega,by omega,a.1.trans e,a.2.trans r⟩
  · exact Or.inl ⟨x,o,m,e,r⟩

theorem one_predecessor {y : Nat} (p : y%3≠0) :
    ∃ t≤2, OddStart 1 y t := by
  by_cases b : y%3=2
  · let x := (2*y-1)/3
    have q : x%2=1 := by unfold x;omega
    have e : T x=y := by rw [T,ite_eq_right (by omega)]; unfold x;omega
    exact ⟨1,by decide,x,q,e,by simp [oddCount,q]⟩
  · let x := (4*y-1)/3
    have q : x%2=1 := by unfold x;omega
    have e : T x=2*y := by rw [T,ite_eq_right (by omega)]; unfold x;omega
    exact ⟨2,by decide,x,q,by change T (T x)=y; rw [e,T];split <;> omega,
      by simp [oddCount,q,e]⟩

theorem unit_predecessor {y : Nat} (p : y%3≠0) :
    ∃ t≤4, UnitStart 1 y t := by
  obtain ⟨t,l,v⟩ := one_predecessor p
  rcases unit_nearby (by decide) v with a|a
  · exact ⟨_,by omega,a⟩
  · exact ⟨_,by omega,a⟩

theorem unit_bound {y h : Nat} (p : y%3≠0) (z : 0<h) :
    ∃ t≤4*h, UnitStart h y t := by
  induction h with
  | zero => contradiction
  | succ h ih =>
    by_cases b : h=0
    · subst h
      exact unit_predecessor p
    obtain ⟨t,l,x,o,n,e,r⟩ := ih (by omega)
    obtain ⟨k,m,w,u,s,g,f⟩ := unit_predecessor n
    refine ⟨k+t,by omega,w,u,s,?_,?_⟩
    · rw [walk,orbit_add,show orbit T k w=x from g]
      exact e
    · rw [oddCount_add,g,f,r,Nat.add_comm]

theorem bounded_first {h y t : Nat} (p : OddStart h y t) : ∃ m≤t, First h y m := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases b : ∃ n, n<t ∧ OddStart h y n
    · obtain ⟨n,l,q⟩ := b
      obtain ⟨m,r,s⟩ := ih n l q
      exact ⟨m,by omega,s⟩
    · exact ⟨t,Nat.le_refl _,p,fun n q => Nat.le_of_not_gt (fun f => b ⟨n,f,q⟩)⟩

theorem first_exists {h y : Nat} (p : y%3≠0) (z : 0<h) :
    ∃ m, First h y m ∧ h≤m ∧ m≤4*h := by
  obtain ⟨t,l,r⟩ := unit_bound p z
  obtain ⟨m,a,b⟩ := bounded_first r.odd
  exact ⟨m,b,b.1.any.bound,by omega⟩

end Collatz.InverseTime
