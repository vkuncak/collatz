import Collatz.GapStep

/-!
# One calculation for many deadlines

Just after the first aligned step, our input $X$ took
a fall and $Z$ took a rise. This brings the two remaining
rise counts level. The new difference is
$$
 b=(3Z+1-X)/2=(1-c)/2 .
$$
We need $b>0$. Since $c$ is 2 modulo 3, we can start
with $b=3j+1$. If there are at most $m$ ordinary letters
left before the final rise, then $|c|\le m+2$.
It is enough to check $6j\le m+1$.

Run this check after each fall in the list of ordinary
letters (`Multiplier.clearCuts`). The final rise is
tried at every subsequent position. In particular the
list $g_{N-1}$ is enough for all positive deadlines
through $N$.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {x y z n m N : Nat} {p q r u v w : Word} {i j : Bool}

def clearCuts : Word → Bool
  | [] => true
  | true::w => clearCuts w
  | false::w =>
    (List.range ((w.length+1)/6+1)).all (fun j => clearRun w 0 (3*j+1)) && clearCuts w

theorem cut_run (a : clearCuts (p++false::w)=true)
    (g : 6*m≤w.length+1) : clearRun w 0 (3*(m:Int)+1)=true := by
  induction p with
  | nil =>
    rw [List.nil_append,clearCuts,Bool.and_eq_true,List.all_eq_true] at a
    exact a.1 m (List.mem_range.mpr (by omega))
  | cons b p ih =>
    cases b <;> simp only [List.cons_append,clearCuts,Bool.and_eq_true] at a
    · exact ih a.2
    exact ih a

theorem short_tails (a : ShortRival (j::v) (lowWord n++[true]) y)
    (e : lowWord n++[true]=p++i::u) (l : u.length=v.length) : AllTails u v := by
  rintro r s t w rfl rfl k
  rw [List.length_append,List.length_append,k] at l
  rw [e,show p++i::(r++t)=(p++i::r)++t by simp] at a
  change ShortRival ((j::s)++w) ((p++i::r)++t) y at a
  by_cases empty : t=[]
  · rw [empty,List.length_nil] at l
    have f : w=[] := List.eq_nil_of_length_eq_zero (by omega)
    rw [f,empty]
    exact Nat.le_refl _
  have z : lowWord n++[true]=(p++i::r)++t := by simp [e]
  have g := low_before_end z empty
  have b := (low_strip (p++i::r).length).2.2
  rw [← g] at b
  exact a.interior (by omega) (by simp) b

theorem first_steps (g : ones (j::v)=ones (i::u)+1) (h : AllTails u v) :
    i=false ∧ j=true ∧ ones u=ones v := by
  have d := h.start
  cases i <;> cases j <;> simp [before_rise,before_fall] at g ⊢ <;> omega

theorem first_gap (a : x%2=false.toNat) (d : z%2=true.toNat)
    (l : Label n ((x:Int)-3*z)) (h : 0<room 0 (T x) (T z)) :
    ∃ m : Nat, room 0 (T x) (T z)=3*(m:Int)+1 ∧ 6*m+1≤n := by
  unfold Label at l
  have f : (x:Int)-3*z=1-2*room 0 (T x) (T z) := by
    simp [T,d,a,room];simp at a d;omega
  exact ⟨(room 0 (T x) (T z)).toNat/3,by omega,by omega⟩

theorem cuts_safe (a : ShortRival v (lowWord n++[true]) y)
    (f : Fresh (lowWord n++[true])) (e : lowWord n++[true]=p++u)
    (l : u.length=v.length) (r : Word) : clearCuts (lowWord n++r)≠true := by
  intro clear
  have h := challenger_nonempty a.1 (final_rise_high n)
  obtain ⟨s,g⟩ := final_falls f a.1 h
  obtain ⟨x,z,t,m,lab⟩ := initial_label a e l
  have d := (short_cut a e l).2.2.1
  cases v with
  | nil => contradiction
  | cons j v =>
    cases u with
    | nil => simp at l
    | cons i u =>
      have k := short_tails a e (by simpa using l)
      obtain ⟨rfl,rfl,ct⟩ := first_steps d k
      obtain ⟨dx,tx⟩ := single_line t
      obtain ⟨dz,tz⟩ := single_line m
      have hv : ∃ q, v=q++[false] := by
        cases s with
        | nil => simp at g
        | cons b s =>
          simp only [List.cons_append,List.cons.injEq] at g
          exact ⟨s++[false],by simp [g.2]⟩
      obtain ⟨q,rfl⟩ := hv
      obtain ⟨w,b,rfl⟩ := unsnoc (v:=u) (by intro z;simp [z] at l)
      rw [show p++false::(w++[b])=(p++false::w)++[b] by simp] at e
      obtain ⟨j,hb⟩ := List.append_inj e (by simpa [← Nat.add_assoc] using congrArg List.length e)
      obtain rfl : true=b := by simpa using hb
      simp only [List.length_cons,List.length_append] at l lab
      obtain ⟨pos,hit⟩ := run_hits (k:=0) w q r (by omega) k tx tz ct
      obtain ⟨m,g,z⟩ := first_gap dx dz lab pos
      rw [j,List.append_assoc,List.cons_append] at clear
      rw [g,cut_run clear (by rw [List.length_append];simp at z;omega)] at hit
      contradiction

theorem low_longer (l : n≤N) : ∃ v, lowWord N=lowWord n++v := by
  induction l with
  | refl => exact ⟨[],by simp⟩
  | @step m _ ih =>
    obtain ⟨v,h⟩ := ih
    rw [lowWord]
    dsimp only
    rw [h,List.append_assoc]
    exact ⟨_,rfl⟩

theorem clear_wins (h : clearCuts (lowWord N)=true) (l : n≤N) :
    Live (errorWord (n+1)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply Classical.byContradiction
    intro b
    have f := first_low_loss (fun i a => ih i a (by omega)) b
    obtain ⟨v,a⟩ := short_rival f.1
    obtain ⟨r,e⟩ := low_longer l
    let w := lowWord n++[true]
    let d := w.length-v.length
    have g : (w.drop d).length=v.length := by
      have x : v.length≤w.length := a.1.1
      rw [List.length_drop];unfold d;omega
    exact cuts_safe a f (List.take_append_drop d w).symm g r (by rwa [← e])

/-!
# Generating the list

The definition `Multiplier.lowWord` grows the prefix at
its right end. For computation we use `Multiplier.lastRise`
at one more step, then drop its final letter. It builds
the same list directly and keeps the running powers of
two and three.

## Exercise 28.2

**Statement.** Why does the first fall after the cut
restrict the initial difference to $1$ modulo 3? Could
the value one itself begin a successful comparison?

<details class="proof" markdown="1">
<summary>Solution</summary>

Our cut ends with a rise, so $X$ is 2 modulo 3. Hence
$2b=3Z+1-X$ is 2 modulo 3. If $b=1$ with $k=0$, the
next ordinary bit has to be a rise, since a second fall
is unaffordable. The rival bit must be a fall, which
would make $k$ negative. Trying the final rise also
fails since that requires $k=1$.
</details>
-/

def checkOrder (N : Nat) := clearCuts (errorWord (N+1)).dropLast

theorem checked_order (a : checkOrder N=true) (l : n≤N+1) :
    Live (errorWord n) ∧ Live (lowWord n) := by
  have c : clearCuts (lowWord N)=true := by
    simpa [checkOrder,last_low] using a
  refine ⟨?_,low_live (fun i d => clear_wins c (by omega))⟩
  cases n with
  | zero => exact low_live (n:=0) (by intro;omega)
  | succ n => exact clear_wins c (by omega)

theorem order51 : checkOrder 50=true := by decide +kernel

end Collatz.Multiplier
