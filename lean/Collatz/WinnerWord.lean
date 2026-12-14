import Collatz.WordChoice
import Collatz.SourceDigits

/-!
# Can a rival discard most of the path?

At each time $n$ there are $2^n$ parity words. We want
to count the words that survive the comparisons. It
helps to treat a word as an object in its own right.

* A word is `Multiplier.Live` if it survives at its least
  binary start (`ResidueProduct.firstSource`). The earlier
  periodicity theorem makes this choice immaterial.
* A word satisfies `Multiplier.Ballot` if every prefix has
  multiplier at least one. It then wins or ties against
  the empty path at each prefix endpoint.

Every live word satisfies the ballot condition. The
converse already fails for 111100, the example from 15.
We will relate the *numbers* of the two kinds of words.
-/

namespace Collatz.Multiplier

open ResidueProduct Neighbors

def Live (w : Word) := ¬Loss (firstSource w) w.length

def Ballot (w : Word) := ∀ p u : Word, w=p++u → 2^p.length≤3^ones p

theorem live_iff {w : Word} {x y : Nat} (l : Line w x y) :
    Live w ↔ ¬Loss x w.length := by
  rw [Live,l.source,← loss_word]

theorem Live.prefix {p u : Word} (h : Live (p++u)) : Live p := by
  have z := source_path (p++u)
  obtain ⟨y,l,_⟩ := z.split
  exact (live_iff l).mpr (no_loss_prefix ((live_iff z).mp h) (by simp))

theorem Live.bound {w : Word} (h : Live w) : 2^w.length≤3^ones w := by
  rw [← path_count (source_path w)]
  exact test_bound h

theorem Live.ballot {w : Word} (h : Live w) : Ballot w := by
  rintro p u rfl
  exact h.prefix.bound

theorem Ballot.prefix {p u : Word} (h : Ballot (p++u)) : Ballot p := by
  rintro q v rfl
  exact h q (v++u) (List.append_assoc ..)

theorem Ballot.bound {w : Word} (h : Ballot w) : 2^w.length≤3^ones w :=
  h w [] (List.append_nil w).symm

theorem Live.unique {v w : Word} (p : Live v) (q : Live w)
    (h : ones v=ones w) (e : residue v=residue w) : v=w := by
  have a := source_path v
  have b := source_path w
  obtain ⟨l,f⟩ := unique_word p q (by rw [path_count a,path_count b,h])
    (by unfold walk; rw [a.orbit_eq,b.orbit_eq,e,path_count a,path_count b,h])
  apply source_inj l
  rwa [Nat.mod_eq_of_lt (source_lt v),Nat.mod_eq_of_lt (source_lt w)] at f

theorem choose_word (w : Word) :
    ∃ v : Word, Live v ∧ Root v (residue w) ∧ ones v≤ones w ∧
      3^ones w*2^v.length≤3^ones v*2^w.length := by
  have q := source_path w
  obtain ⟨x,t,_,c,e,b,h⟩ := choose_score (firstSource w) w.length
  obtain ⟨v,l,p⟩ := path_word x t
  subst t
  rw [path_count p,path_count q] at c b
  unfold walk at e
  rw [q.orbit_eq] at e
  rw [e] at p
  exact ⟨v,(live_iff p).mpr h,p.root,c,b⟩

/-!
## Splitting off the missing rises

Choose a live rival $v$ at least as good as the ballot
word $w$. Split $w=pu$ so that the suffix $u$ has
as many rises as $v$. Then $u$ and $v$ are legal at
the same endpoint. The multiplier of $p$ is at least one.
Thus $v$ has at most as many steps as $u$. The
difference $g=|u|-|v|$ measures the time saved **after**
discounting the discarded prefix.

The two multiplier comparisons give
$$
  1\le q(p)\le 2^g.
$$
There is no restriction on the locations of the falls
in $u$ or $v$. The next lemma is what lets a count
keep that freedom.
-/

def Split (p u v : Word) (g : Nat) :=
  Ballot p ∧ Live v ∧ ones u=ones v ∧ residue u=residue v ∧
  u.length=v.length+g ∧ 3^ones p≤2^p.length*2^g

theorem cut_rises {w : Word} {a : Nat} (l : a≤ones w) :
    ∃ p u : Word, w=p++u ∧ ones u=a := by
  induction w with
  | nil =>
    have e : ones [] = 0 := rfl
    exact ⟨[],[],rfl,Nat.le_antisymm (by omega) l⟩
  | cons b w ih =>
    by_cases f : a≤ones w
    · obtain ⟨p,u,rfl,j⟩ := ih f
      exact ⟨b::p,u,rfl,j⟩
    have g : ones (b::w)=a := by
      cases b
      · rw [ones_fall] at l
        omega
      rw [ones_rise] at l ⊢
      omega
    exact ⟨[],b::w,rfl,g⟩

theorem given_split {w v : Word} (h : Ballot w) (a : Live v)
    (e : Root v (residue w)) (c : ones v≤ones w)
    (b : 3^ones w*2^v.length≤3^ones v*2^w.length) :
    ∃ p u g, w=p++u ∧ Split p u v g := by
  obtain ⟨p,u,rfl,k⟩ := cut_rises c
  have f := h.prefix
  have m := Nat.mul_le_mul_right (2^v.length) f.bound
  rw [ones_append,k,List.length_append,Nat.pow_add,Nat.pow_add,
    Nat.mul_comm (3^ones p),Nat.mul_assoc] at b
  have j := Nat.le_of_mul_le_mul_left b (Nat.pow_pos (by decide : 0<3))
  have z : v.length≤u.length := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_of_mul_le_mul_left (Nat.le_trans m j) (Nat.two_pow_pos _))
  obtain ⟨g,d⟩ := Nat.exists_eq_add_of_le z
  rw [d,Nat.pow_add,Nat.mul_comm (2^v.length),← Nat.mul_assoc] at j
  have o := (root_iff ..).mp (root_residue (p++u)).suffix
  rw [k] at o
  exact ⟨p,u,g,rfl,f,a,k,o.symm.trans ((root_iff ..).mp e),d,
    Nat.le_of_mul_le_mul_right j (Nat.two_pow_pos _)⟩

theorem selected_split {w : Word} (h : Ballot w) :
    ∃ p u v g, w=p++u ∧ Split p u v g := by
  obtain ⟨v,a,e,c,b⟩ := choose_word w
  obtain ⟨p,u,g,f,r⟩ := given_split h a e c b
  exact ⟨p,u,v,g,f,r⟩

/-!
## How many suffixes can share a rival?

Write $C(w)$ for the additive term in
$2^{|w|}y=3^{h(w)}x+C(w)$. Suppose
$C(w)/3^{h(w)}<K$, where $K$ is a positive integer.
The contribution of $u$ alone to this quotient is
$C(u)/(3^{h(u)}q(p))$. Therefore
$$
 \frac{C(u)}{3^{h(u)}} < K\,2^g .
$$

For fixed $p,v,g$ we know the length, the rise count
$a$ and the terminal residue of $u$. This determines
$C(u)\bmod3^a$. To remember $u$ in full we need
only the quotient $\lfloor C(u)/3^a\rfloor$
(`Multiplier.tag`). By the last bound **at most
$K\,2^g$ suffixes** can share the given data.
-/

def tag (u : Word) := C u / 3^ones u

theorem Split.tag_lt {p u v : Word} {g K : Nat} (h : Split p u v g)
    (b : C (p++u)<K*3^ones (p++u)) : tag u<K*2^g := by
  rw [tag,Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<3))]
  apply Nat.lt_of_mul_lt_mul_left
  calc
    2^p.length*C u ≤ C (p++u) := by rw [C_append];omega
    _ < K*3^ones (p++u) := b
    _ = K*(3^ones p*3^ones u) := by rw [ones_append,Nat.pow_add]
    _ ≤ K*(2^p.length*2^g*3^ones u) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.2.2.2.2.2)
    _ = _ := by ac_rfl

theorem Split.identify {p u v w : Word} {g : Nat} (h : Split p u v g)
    (d : Split p w v g) (b : tag u=tag w) : u=w := by
  obtain ⟨_,_,a,e,l,_⟩ := h
  obtain ⟨_,_,c,f,m,_⟩ := d
  apply C_inj (l.trans m.symm) (a.trans c.symm)
  have j := root_residue u
  have k := root_residue w
  unfold Root at j k
  rw [a,l,e] at j
  rw [c,m,f] at k
  have r := Nat.mod_add_div (C u) (3^ones u)
  have s := Nat.mod_add_div (C w) (3^ones w)
  unfold tag at b
  rw [a] at r b
  rw [c] at s b
  rw [b,← j,k] at r
  exact r.symm.trans s

/-!
## Exercise 19.5

**Statement.** The split forgets $g$ steps while
preserving the total number of rises in $p$ and $v$.
If each odd input has weight $a$ and each even input
has weight $1-a$, how does the weight of $w$ compare
with the product of the weights of $p$ and $v$?

<details class="proof" markdown="1">
<summary>Solution</summary>

The missing steps are all falls in the counts,
so the ratio is $(1-a)^g$ for $0<a<1$. Including up to
$K2^g$ possible tags gives the factor $K[2(1-a)]^g$.
For $a>1/2$ this is summable over $g$. There are still
many possible split positions. We must control their
contribution as well.

</details>
-/

end Collatz.Multiplier
