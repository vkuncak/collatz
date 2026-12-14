import Collatz.FirstRows

/-!
# How many different values have appeared?

Take every start $x<N$, including zero. Call $V(t)$ the number
of **distinct** values anywhere through time $t$, including the
initial column. A periodic orbit can have arbitrarily many visits
without contributing any new states. Two rows that merge have
only one suffix to contribute.

Try all eight starts below 8. At the first step the only
new values are 8 and 11. At the second step the path from
6 visits 5 and the path from 7 visits 17. Only 17 is new.
Here is the rest of the count through step 5.

$
\begin{array}{c|r|r|r}
t & \text{new values} & V(8,t) & M(3,t)\\\hline
0 & 0,\ldots,7 & 8 & 7 \\
1 & 8,11 & 10 & 11 \\
2 & 17 & 11 & 17 \\
3 & 26 & 12 & 26 \\
4 & 13 & 13 & 13 \\
5 & 20 & 14 & 20
\end{array}
$

The last column still compares just the four three-bit
starts. The maximum falls at time 4 while the number of
different values keeps growing.

## Exercise 13.1

**Statement.** Which numbers first appear at steps 6 and 7?
Why can we stop the table at that point?

<details class="proof" markdown="1">
<summary>Solution</summary>

The only new number at step 5 is 20. A repeated number
has an already seen successor by the following step. Thus
only $20\to10$ can give a new number at step 6, and 10 is
indeed new. At step 7 we have $10\to5$, already in the
initial column. The table has closed. All 15 numbers have
their successors among those 15. See the check
(`FirstRows.eight_starts`) in [the lesson on high values](results.html#r-two-tails).

</details>

## From this example to any deterministic map

Here is an exact form of that observation. The increments of
$V$ are nonincreasing. There are integers $s,a$ such that
$$
    V(s+n)=V(s)+an \quad (n\ge0).
$$
The slope $a$ counts the escaping components accessible from
the starts. We prove this by making lists of the winning starts
(`FirstRows.rows`), the values new at one time (`FirstRows.layer`)
and all the distinct states so far (`FirstRows.seen`).
-/

namespace Collatz.FirstRows

def rows (f : Nat → Nat) (N t : Nat) :=
  (List.range N).filter (fun x => decide (First f N t x))

def layer (f : Nat → Nat) (N t : Nat) := (rows f N t).map (orbit f t)

def seen (f : Nat → Nat) (N : Nat) : Nat → List Nat
  | 0 => layer f N 0
  | t+1 => seen f N t ++ layer f N (t+1)

def width (f : Nat → Nat) (N t : Nat) := (rows f N t).length

def volume (f : Nat → Nat) (N t : Nat) := (seen f N t).length

/-- The eventual increase in volume per unit of time. -/
def Rate (f : Nat → Nat) (N a : Nat) : Prop :=
  ∃ s, ∀ t, s ≤ t → width f N t = a

variable {f : Nat → Nat} {N x y i t a : Nat}

theorem mem_rows : x ∈ rows f N t ↔ First f N t x := by
  rw [rows,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun g => ⟨g.1,g⟩⟩

theorem mem_layer : y ∈ layer f N t ↔ ∃ x, First f N t x ∧ orbit f t x=y := by
  simp only [layer,List.mem_map,mem_rows]

theorem unique_rows (f : Nat → Nat) (N t : Nat) : (rows f N t).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem unique_layer (f : Nat → Nat) (N t : Nat) : (layer f N t).Nodup := by
  unfold layer List.Nodup
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun hx hy ne e =>
    ne ((mem_rows.mp hx).unique (mem_rows.mp hy) e).2) (unique_rows f N t)

theorem mem_seen : y ∈ seen f N t ↔ ∃ i, i ≤ t ∧ y ∈ layer f N i := by
  induction t with
  | zero => simp [seen]
  | succ t ih =>
    rw [seen,List.mem_append,ih]
    constructor
    · rintro (⟨i,l,h⟩|h)
      · exact ⟨i,by omega,h⟩
      exact ⟨_,Nat.le_refl _,h⟩
    rintro ⟨i,l,h⟩
    by_cases e : i=t+1
    · exact .inr (e ▸ h)
    exact .inl ⟨i,by omega,h⟩

theorem all_seen : y ∈ seen f N t ↔ ∃ x i, x<N ∧ i ≤ t ∧ orbit f i x=y := by
  rw [mem_seen]
  constructor
  · rintro ⟨i,l,h⟩
    obtain ⟨x,g,e⟩ := mem_layer.mp h
    exact ⟨x,i,g.1,l,e⟩
  rintro ⟨x,i,h,l,rfl⟩
  obtain ⟨j,z,a,b,e⟩ := first_of h f i
  exact ⟨j,by omega,mem_layer.mpr ⟨z,b,e⟩⟩

theorem unique_seen (f : Nat → Nat) (N t : Nat) : (seen f N t).Nodup := by
  induction t with
  | zero => exact unique_layer _ _ _
  | succ t ih =>
    rw [seen,List.nodup_append]
    refine ⟨ih,unique_layer _ _ _,?_⟩
    rintro y m _ n rfl
    obtain ⟨i,l,h⟩ := mem_seen.mp m
    obtain ⟨x,b,e⟩ := mem_layer.mp h
    obtain ⟨z,a,w⟩ := mem_layer.mp n
    have := b.unique a (e.trans w.symm)
    omega

theorem width_anti (f : Nat → Nat) (N : Nat) (le : i ≤ t) : width f N t ≤ width f N i :=
  (unique_rows _ _ _).length_le_of_subset fun _ h =>
    mem_rows.mpr ((mem_rows.mp h).prefix le)

theorem increment (f : Nat → Nat) (N t : Nat) :
    volume f N (t+1) = volume f N t + width f N (t+1) := by
  simp [volume,seen,layer,width]

theorem rate_exists (f : Nat → Nat) (N : Nat) : ∃ a, Rate f N a := by
  obtain ⟨s,h⟩ := stable f N
  refine ⟨width f N s,s,fun t le => ?_⟩
  have e : rows f N t=rows f N s := by
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,h _ le,h s (Nat.le_refl _)]
  rw [width,e,width]

theorem Rate.unique {b : Nat} (u : Rate f N a) (v : Rate f N b) : a=b := by
  obtain ⟨s,h⟩ := u
  obtain ⟨t,g⟩ := v
  exact (h (s+t) (by omega)).symm.trans (g _ (by omega))

theorem Rate.affine (u : Rate f N a) :
    ∃ s, ∀ n, volume f N (s+n) = volume f N s + n*a := by
  obtain ⟨s,h⟩ := u
  refine ⟨s,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,increment,ih,h _ (by omega),Nat.succ_mul,Nat.add_assoc]

theorem Rate.permanent (u : Rate f N a) :
    ∃ xs : List Nat, xs.Nodup ∧ xs.length=a ∧ ∀ x, x ∈ xs ↔ Permanent f N x := by
  obtain ⟨i,h⟩ := u
  obtain ⟨j,g⟩ := stable f N
  exact ⟨rows f N (i+j),unique_rows _ _ _,h _ (by omega),
    fun _ => mem_rows.trans (g _ (by omega) _)⟩

theorem Rate.lower (u : Rate f N a) (t : Nat) : a ≤ width f N t := by
  obtain ⟨s,h⟩ := u
  rw [← h (s+t) (by omega)]
  exact width_anti _ _ (by omega)

theorem rate_zero (f : Nat → Nat) (N : Nat) :
    Rate f N 0 ↔ (∀ x, x<N → ¬ Escapes f x) := by
  rw [← none_iff]
  constructor
  · rintro ⟨s,h⟩
    have e := List.length_eq_zero_iff.mp (h s (Nat.le_refl _))
    refine ⟨s,fun x g => ?_⟩
    have := mem_rows.mpr g
    rw [e] at this
    contradiction
  rintro ⟨s,h⟩
  refine ⟨s,fun t le => List.length_eq_zero_iff.mpr ?_⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun x m => h _ ((mem_rows.mp m).prefix le)

theorem flat_iff (f : Nat → Nat) (N : Nat) :
    (∃ t, volume f N (t+1) = volume f N t) ↔ Rate f N 0 := by
  constructor
  · rintro ⟨t,h⟩
    rw [increment] at h
    refine ⟨t+1,fun i le => ?_⟩
    have := width_anti f N le
    omega
  rintro ⟨s,h⟩
  exact ⟨s,by rw [increment,h _ (by omega),Nat.add_zero]⟩

/-!
## Comparing two different clocks

Suppose we can send each escaping source to an escaping source
in another table. Whenever two images eventually meet, require
that the original two rows meet as well. Then the first slope
is at most the second one (`FirstRows.Rate.compare`). This
only compares the number of distinct escaping tails. A tick
can have very different costs in the two calculations.
-/

theorem Rate.compare {g : Nat → Nat} {M b : Nat} (u : Rate f N a) (v : Rate g M b)
    (R : Nat → Nat → Prop)
    (send : ∀ x, x<N → Escapes f x → ∃ y, y<M ∧ Escapes g y ∧ R x y)
    (back : ∀ {x y z w}, R x y → R z w → Meet g y w → Meet f x z) : a ≤ b := by
  obtain ⟨xs,hx,ex,px⟩ := u.permanent
  obtain ⟨ys,_,ey,py⟩ := v.permanent
  have pick (x) : ∃ y, x ∈ xs → y ∈ ys ∧ ∃ z, R x z ∧ Meet g z y := by
    by_cases h : x ∈ xs
    · have p := (px x).mp h
      obtain ⟨z,l,e,r⟩ := send _ (p 0).1 p.escapes
      obtain ⟨y,k,m,_⟩ := representative l e
      exact ⟨y,fun _ => ⟨(py y).mpr k,z,r,m⟩⟩
    exact ⟨0,fun a => False.elim (h a)⟩
  let choose (x : Nat) := Classical.choose (pick x)
  have q (x) : x ∈ xs → choose x ∈ ys ∧ ∃ z, R x z ∧ Meet g z (choose x) :=
    Classical.choose_spec (pick x)
  have nd : (xs.map choose).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ hx
    intro x z mx mz ne eq
    obtain ⟨y,r,m⟩ := (q _ mx).2
    obtain ⟨w,s,n⟩ := (q _ mz).2
    rw [eq] at m
    exact ne (((px _).mp mx).unique ((px _).mp mz) (back r s (m.trans n.symm)))
  have sub : xs.map choose ⊆ ys := by
    intro y my
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp my
    exact (q x m).1
  simpa [ex,ey] using nd.length_le_of_subset sub

theorem Rate.mono {M b : Nat} (u : Rate f N a) (v : Rate f M b) (h : N ≤ M) : a ≤ b :=
  u.compare v Eq (fun x l e => ⟨x,Nat.lt_of_lt_of_le l h,e,rfl⟩)
    (fun r s => by cases r; cases s; exact id)

end Collatz.FirstRows
