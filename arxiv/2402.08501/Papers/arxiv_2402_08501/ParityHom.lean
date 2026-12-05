module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costantino Delizia, Mikel E. Garciarena,
   Marialaura Noce, "On verbal subgroups of the group of automorphisms of regular rooted trees",
   arXiv:2402.08501, https://arxiv.org/abs/2402.08501. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2402_08501.WreathCalculus
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.OrderOfElement

/-!
# The Level-Parity Homomorphism, Its Kernel, and Order-Two Coset Representatives

This module formalizes the level-parity epimorphism
$P : \mathrm{Aut}\,\mathcal{T}_d \to \mathbb{Z}_2^{\mathbb{N}_0}$ and the order-$2$ coset
representatives for Delizia, Garciarena, and Noce (*On verbal subgroups of the group of
automorphisms of regular rooted trees*, `arXiv:2402.08501`):

1. **Level-parity homomorphism (`parityCoordHom`, `parityHom`, `parityBit`)**:
   the sign homomorphism `signToZMod2 : ℤˣ →* Multiplicative (ZMod 2)` and the levelwise parity
   homomorphism `parityHom d : TreeAut (Fin d) →* (ℕ → Multiplicative (ZMod 2))` sending `g` to
   the sequence $\varepsilon_n(g) \in \mathbb{Z}_2$ recording whether
   $\prod_{u \in X^n} g_{(u)} \in \mathrm{Alt}(d)$.
2. **Kernel characterization and commutator inclusion**:
   the recursive characterization
   $\ker P = \{(g_1, \dots, g_d)\sigma \mid g_1 \cdots g_d \in \ker P,\, \sigma \in
   \mathrm{Alt}(d)\}$ (`mem_ker_parityHom_wreathPair_iff`) and the inclusion
   $(\mathrm{Aut}\,\mathcal{T}_d)' \le \ker P$ (`commutator_le_ker_parityHom`).
3. **Surjectivity and Lemma 8 (order-2 coset representatives)**:
   spinal parity witnesses `spinalParityWitness d ε` realizing any parity sequence for $d \ge 2$
   (`parityHom_surjective`, `quotientKerParityHomEquiv`), an order-$2$ kernel witness `tauPair d`,
   and Lemma 8 (`exists_orderOf_two_in_coset_ker_parityHom`): for $d \ge 3$, every coset of
   $\ker P$ contains an element of order $2$.

All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_08501.signToZMod2`, `Papers.arxiv_2402_08501.parityCoordHom`,
  `Papers.arxiv_2402_08501.parityHom`, `Papers.arxiv_2402_08501.parityBit`
- `Papers.arxiv_2402_08501.mem_ker_parityHom_wreathPair_iff`,
  `Papers.arxiv_2402_08501.commutator_le_ker_parityHom`
- `Papers.arxiv_2402_08501.spinalParityWitness`, `Papers.arxiv_2402_08501.tauPair`,
  `Papers.arxiv_2402_08501.parityHom_surjective`,
  `Papers.arxiv_2402_08501.exists_orderOf_two_in_coset_ker_parityHom`

## Source correspondence

- `survey.tex`, Section 3 (First results):
  lines 314–328 (parity map $P$, $\varepsilon_n(g)$, $(\mathrm{Aut}\,\mathcal{T})' \le \ker P$,
  and recursive description of $\ker P$) and lines 426–439 (Lemma 8).

## Formalization notes

- Proof of Lemma 8 (`survey.tex` lines 430–438): the construction restricts to parity sequences
  $(\varepsilon_i)_{i \ge 0}$ with at least one $\varepsilon_i \ne 0$, omitting an order-$2$
  representative for the trivial coset $(\mathrm{Aut}\,\mathcal{T})' = \ker P$. `ParityHom.lean`
  supplies `tauPair d` (order $2$ in $\ker P$ for $d \ge 2$) to cover that coset.
-/

public section

namespace Papers.arxiv_2402_08501

/-! ### 1. Sign Conversion and the Level-Parity Homomorphism -/

section ParityMap

/-- Group homomorphism `ℤˣ →* Multiplicative (ZMod 2)` sending `1 ↦ 1` and `-1 ↦ ofAdd 1`. -/
def signToZMod2 : ℤˣ →* Multiplicative (ZMod 2) where
  toFun u := if u = 1 then 1 else Multiplicative.ofAdd 1
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp
    · simp
    · simp only [neg_mul, mul_neg, neg_neg, one_mul, ite_true]; decide

/-- Explicit evaluation formula for `signToZMod2`. -/
theorem signToZMod2_def (u : ℤˣ) :
    signToZMod2 u = if u = 1 then 1 else Multiplicative.ofAdd 1 := by rfl

/-- `signToZMod2` sends `1` to `1`. -/
@[simp, grind =]
theorem signToZMod2_one : signToZMod2 1 = 1 := by simp [signToZMod2_def]

/-- `signToZMod2` sends `-1` to `Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem signToZMod2_neg_one : signToZMod2 (-1) = Multiplicative.ofAdd 1 := by
  simp [signToZMod2_def]

/-- `signToZMod2 u = 1` if and only if `u = 1`. -/
@[simp, grind =]
theorem signToZMod2_eq_one_iff (u : ℤˣ) : signToZMod2 u = 1 ↔ u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Every value of `signToZMod2` squares to `1`. -/
@[simp, grind =]
theorem signToZMod2_sq (u : ℤˣ) : signToZMod2 u ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp only [pow_two, signToZMod2_neg_one, ← ofAdd_add]; decide

private def vectorConsEquiv (X : Type*) (n : ℕ) :
    X × List.Vector X n ≃ List.Vector X (n + 1) where
  toFun p := p.1 ::ᵥ p.2
  invFun u := (u.head, u.tail)
  left_inv p := Prod.ext (List.Vector.head_cons p.1 p.2) (List.Vector.tail_cons p.1 p.2)
  right_inv u := List.Vector.cons_head_tail u

private lemma vectorConsEquiv_val {X : Type*} {n : ℕ} (x : X) (v : List.Vector X n) :
    (vectorConsEquiv X n (x, v)).1 = x :: v.1 :=
  List.Vector.toList_cons x v

/-- Level-$n$ parity homomorphism $\varepsilon_n : \mathrm{Aut}\,\mathcal{T}_d \to
\mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z})$ recording the sign parity of
$\prod_{u \in X^n} g_{(u)}$. -/
def parityCoordHom (d n : ℕ) : TreeAut (Fin d) →* Multiplicative (ZMod 2) where
  toFun g := signToZMod2 (∏ u : List.Vector (Fin d) n, (vertexLabel g u.1).sign)
  map_one' := by simp
  map_mul' g h := by
    have hmul :
        (∏ u : List.Vector (Fin d) n, (vertexLabel (g * h) u.1).sign) =
          (∏ u : List.Vector (Fin d) n, (vertexLabel g u.1).sign) *
            (∏ u : List.Vector (Fin d) n, (vertexLabel h u.1).sign) := by
      calc ∏ u : List.Vector (Fin d) n, (vertexLabel (g * h) u.1).sign
          = ∏ u : List.Vector (Fin d) n,
              ((vertexLabel g (h u.1)).sign * (vertexLabel h u.1).sign) :=
            Finset.prod_congr rfl fun u _ ↦ by rw [vertexLabel_mul, Equiv.Perm.sign_mul]
        _ = (∏ u : List.Vector (Fin d) n, (vertexLabel g (h u.1)).sign) *
              (∏ u : List.Vector (Fin d) n, (vertexLabel h u.1).sign) :=
            Finset.prod_mul_distrib
        _ = (∏ v : List.Vector (Fin d) n, (vertexLabel g v.1).sign) *
              (∏ u : List.Vector (Fin d) n, (vertexLabel h u.1).sign) := by
            congr 1
            exact Fintype.prod_equiv (TreeAut.levelHom n h) _ _ fun u ↦ by
              rw [TreeAut.levelHom_val]
    rw [hmul, map_mul]

/-- Explicit evaluation formula for `parityCoordHom d n g`. -/
theorem parityCoordHom_def (d n : ℕ) (g : TreeAut (Fin d)) :
    parityCoordHom d n g =
      signToZMod2 (∏ u : List.Vector (Fin d) n, (vertexLabel g u.1).sign) := by rfl

/-- Every value of `parityCoordHom` squares to `1`. -/
@[simp, grind =]
theorem parityCoordHom_sq (d n : ℕ) (g : TreeAut (Fin d)) :
    parityCoordHom d n g ^ 2 = 1 := by
  rw [parityCoordHom_def]; exact signToZMod2_sq _

/-- Level-$0$ parity depends only on `g.firstLevelPerm.sign`. -/
@[simp]
theorem parityCoordHom_zero (d : ℕ) (g : TreeAut (Fin d)) :
    parityCoordHom d 0 g = signToZMod2 g.firstLevelPerm.sign := by
  rw [parityCoordHom_def]
  have hprod : (∏ u : List.Vector (Fin d) 0, (vertexLabel g u.1).sign) =
      (vertexLabel g List.Vector.nil.1).sign :=
    Fintype.prod_eq_single List.Vector.nil fun u hu ↦
      False.elim (hu (List.Vector.eq_of_length_zero rfl u List.Vector.nil))
  have hnil : (List.Vector.nil : List.Vector (Fin d) 0).1 = [] := rfl
  rw [hprod, hnil, vertexLabel_nil]

/-- Level `n + 1` parity is the product of level `n` parities of first-level sections. -/
theorem parityCoordHom_succ (d n : ℕ) (g : TreeAut (Fin d)) :
    parityCoordHom d (n + 1) g = ∏ x : Fin d, parityCoordHom d n (g.restrictLetter x) := by
  rw [parityCoordHom_def]
  have hprod :
      (∏ u : List.Vector (Fin d) (n + 1), (vertexLabel g u.1).sign) =
        ∏ x : Fin d,
          ∏ v : List.Vector (Fin d) n, (vertexLabel (g.restrictLetter x) v.1).sign := by
    rw [← Fintype.prod_equiv (vectorConsEquiv (Fin d) n)
      (fun p ↦ (vertexLabel g (p.1 :: p.2.1)).sign)
      (fun u ↦ (vertexLabel g u.1).sign) (fun p ↦ by rw [vectorConsEquiv_val])]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun x _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
    rw [vertexLabel_def, TreeAut.restrict_cons, vertexLabel_def]
  rw [hprod, map_prod]; rfl

/-- Level `n + 1` parity of `wreathPair f σ` equals level `n` parity of `(List.ofFn f).prod`. -/
@[simp]
theorem parityCoordHom_succ_wreathPair (d n : ℕ) (f : Fin d → TreeAut (Fin d))
    (σ : Equiv.Perm (Fin d)) :
    parityCoordHom d (n + 1) (wreathPair f σ) = parityCoordHom d n (List.ofFn f).prod := by
  rw [parityCoordHom_succ, map_list_prod]
  have h1 : (∏ x : Fin d, parityCoordHom d n ((wreathPair f σ).restrictLetter x)) =
      ∏ y : Fin d, parityCoordHom d n (f y) :=
    Fintype.prod_equiv σ _ _ fun x ↦ by rw [restrictLetter_wreathPair]
  rw [h1, List.map_ofFn, List.prod_ofFn]; rfl

/-- Level-parity homomorphism
$P : \mathrm{Aut}\,\mathcal{T}_d \to (\mathbb{N} \to
\mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z}))$. -/
def parityHom (d : ℕ) : TreeAut (Fin d) →* (ℕ → Multiplicative (ZMod 2)) :=
  MonoidHom.pi (fun n ↦ parityCoordHom d n)

/-- Coordinate evaluation of `parityHom`. -/
@[simp, grind =]
theorem parityHom_apply (d : ℕ) (g : TreeAut (Fin d)) (n : ℕ) :
    parityHom d g n = parityCoordHom d n g := by rfl

/-- Every value of `parityHom` squares to `1`. -/
@[simp, grind =]
theorem parityHom_sq (d : ℕ) (g : TreeAut (Fin d)) : parityHom d g ^ 2 = 1 := by
  ext n; simp

/-- Additive level-$n$ parity bit $\varepsilon_n(g) \in \mathbb{Z}/2\mathbb{Z}$. -/
def parityBit (d n : ℕ) (g : TreeAut (Fin d)) : ZMod 2 := (parityHom d g n).toAdd

/-- Definitional unfolding of `parityBit`. -/
theorem parityBit_def (d n : ℕ) (g : TreeAut (Fin d)) :
    parityBit d n g = (parityHom d g n).toAdd := by rfl

/-- `parityBit` of the identity is `0`. -/
@[simp]
theorem parityBit_one (d n : ℕ) : parityBit d n 1 = 0 := by simp [parityBit_def]

/-- `parityBit` is additive under multiplication in `TreeAut (Fin d)`. -/
@[simp]
theorem parityBit_mul (d n : ℕ) (g h : TreeAut (Fin d)) :
    parityBit d n (g * h) = parityBit d n g + parityBit d n h := by simp [parityBit_def]

/-- `parityBit` is invariant under inversion in `TreeAut (Fin d)`. -/
@[simp]
theorem parityBit_inv (d n : ℕ) (g : TreeAut (Fin d)) :
    parityBit d n g⁻¹ = parityBit d n g := by
  have h := congrArg Multiplicative.toAdd (parityCoordHom_sq d n g)
  rw [pow_two, toAdd_mul, toAdd_one] at h
  simp only [parityBit_def, parityHom_apply, map_inv, toAdd_inv]
  exact (eq_neg_of_add_eq_zero_left h).symm

/-- `parityBit d n g = 0` iff `parityCoordHom d n g = 1`. -/
theorem parityBit_eq_zero_iff_parityCoordHom (d n : ℕ) (g : TreeAut (Fin d)) :
    parityBit d n g = 0 ↔ parityCoordHom d n g = 1 := by simp [parityBit_def]

/-- Level-$0$ parity bit is `0` iff `g.firstLevelPerm ∈ alternatingGroup (Fin d)`. -/
@[simp]
theorem parityBit_zero_iff (d : ℕ) (g : TreeAut (Fin d)) :
    parityBit d 0 g = 0 ↔ g.firstLevelPerm ∈ alternatingGroup (Fin d) := by
  rw [parityBit_eq_zero_iff_parityCoordHom, parityCoordHom_zero, signToZMod2_eq_one_iff,
    Equiv.Perm.mem_alternatingGroup]

/-- Level-$0$ parity bit is `1` iff `g.firstLevelPerm ∉ alternatingGroup (Fin d)`. -/
theorem parityBit_zero_eq_one_iff (d : ℕ) (g : TreeAut (Fin d)) :
    parityBit d 0 g = 1 ↔ g.firstLevelPerm ∉ alternatingGroup (Fin d) := by
  rw [← parityBit_zero_iff]
  exact (by decide : ∀ z : ZMod 2, z = 1 ↔ ¬z = 0) _

/-- Level-$n$ parity bit is `0` iff the product of vertex label signs at level $n$ is `1`. -/
theorem parityBit_eq_zero_iff (d n : ℕ) (g : TreeAut (Fin d)) :
    parityBit d n g = 0 ↔ (∏ u : List.Vector (Fin d) n, (vertexLabel g u.1).sign) = 1 := by
  rw [parityBit_eq_zero_iff_parityCoordHom, parityCoordHom_def, signToZMod2_eq_one_iff]

/-- Level-$n$ parity bit is `0` iff `(L.map (vertexLabel g)).prod ∈ alternatingGroup (Fin d)`
for any duplicate-free list `L` enumerating all words of length `n`. -/
theorem parityBit_eq_zero_iff_listProd_mem_alternatingGroup {d n : ℕ} {g : TreeAut (Fin d)}
    {L : List (List (Fin d))} (hL_nodup : L.Nodup) (hL_mem : ∀ u, u ∈ L ↔ u.length = n) :
    parityBit d n g = 0 ↔ (L.map (vertexLabel g)).prod ∈ alternatingGroup (Fin d) := by
  rw [parityBit_eq_zero_iff, Equiv.Perm.mem_alternatingGroup, map_list_prod]
  have hmap : ((L.map (vertexLabel g)).map Equiv.Perm.sign).prod =
      (L.map (fun u ↦ (vertexLabel g u).sign)).prod := by rw [List.map_map]; rfl
  have hprod : (L.map (fun u ↦ (vertexLabel g u).sign)).prod =
      ∏ u : List.Vector (Fin d) n, (vertexLabel g u.1).sign := by
    rw [← List.prod_toFinset _ hL_nodup]
    exact Finset.prod_bij (fun u hu ↦ ⟨u, (hL_mem u).mp (List.mem_toFinset.mp hu)⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun v _ ↦ ⟨v.1, List.mem_toFinset.mpr ((hL_mem v.1).mpr v.2), Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hmap, hprod]

/-- Level-$n$ parity bit is `1` iff `(L.map (vertexLabel g)).prod ∉ alternatingGroup (Fin d)`
for any duplicate-free list `L` enumerating all words of length `n`. -/
theorem parityBit_eq_one_iff_listProd_not_mem_alternatingGroup {d n : ℕ} {g : TreeAut (Fin d)}
    {L : List (List (Fin d))} (hL_nodup : L.Nodup) (hL_mem : ∀ u, u ∈ L ↔ u.length = n) :
    parityBit d n g = 1 ↔ (L.map (vertexLabel g)).prod ∉ alternatingGroup (Fin d) := by
  rw [← parityBit_eq_zero_iff_listProd_mem_alternatingGroup hL_nodup hL_mem]
  exact (by decide : ∀ z : ZMod 2, z = 1 ↔ ¬z = 0) _

end ParityMap

/-! ### 2. Kernel Characterization and Derived Subgroup Inclusion -/

section Kernel

/-- `g ∈ (parityHom d).ker` iff all level parity bits `parityBit d n g` vanish. -/
theorem mem_ker_parityHom_iff (d : ℕ) (g : TreeAut (Fin d)) :
    g ∈ (parityHom d).ker ↔ ∀ n : ℕ, parityBit d n g = 0 := by
  simp only [MonoidHom.mem_ker, funext_iff, parityHom_apply, Pi.one_apply,
    ← parityBit_eq_zero_iff_parityCoordHom]

/-- Recursive characterization of $\ker P$:
$(g_1, \dots, g_d)\sigma \in \ker P \iff g_1 \cdots g_d \in \ker P \land
\sigma \in \mathrm{Alt}(d)$. -/
theorem mem_ker_parityHom_wreathPair_iff {d : ℕ} {f : Fin d → TreeAut (Fin d)}
    {σ : Equiv.Perm (Fin d)} :
    wreathPair f σ ∈ (parityHom d).ker ↔
      (List.ofFn f).prod ∈ (parityHom d).ker ∧ σ ∈ alternatingGroup (Fin d) := by
  simp only [MonoidHom.mem_ker, funext_iff, parityHom_apply, Pi.one_apply]
  refine ⟨fun h ↦ ⟨fun n ↦ ?_, ?_⟩, fun ⟨hf, hσ⟩ n ↦ ?_⟩
  · simpa [parityCoordHom_succ_wreathPair] using h (n + 1)
  · simpa [parityCoordHom_zero, Equiv.Perm.mem_alternatingGroup] using h 0
  · cases n with
    | zero => simpa [parityCoordHom_zero, Equiv.Perm.mem_alternatingGroup] using hσ
    | succ n => simpa [parityCoordHom_succ_wreathPair] using hf n

/-- The derived subgroup $(\mathrm{Aut}\,\mathcal{T}_d)'$ is contained in $\ker P$. -/
theorem commutator_le_ker_parityHom (d : ℕ) :
    commutator (TreeAut (Fin d)) ≤ (parityHom d).ker :=
  Group.Abelianization.commutator_le_ker (parityHom d)

/-- Every paper commutator `paperComm g h` lies in $\ker P$. -/
theorem paperComm_mem_ker_parityHom (d : ℕ) (g h : TreeAut (Fin d)) :
    paperComm g h ∈ (parityHom d).ker :=
  commutator_le_ker_parityHom d (paperComm_mem_commutator g h)

end Kernel

/-! ### 3. Surjectivity of `P` and Order-Two Coset Representatives -/

section CosetRepresentatives

private def paritySwap (d : ℕ) : Equiv.Perm (Fin d) :=
  if h : 2 ≤ d then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else 1

private lemma paritySwap_eq {d : ℕ} (hd : 2 ≤ d) :
    paritySwap d = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  rw [paritySwap]; simp [hd]

/-- Mealy automaton generating the spinal element with prescribed level parities $\varepsilon_n$
for $d \ge 2$. State `some i` acts on the first level by `(0 1)^{\varepsilon_i}` and transitions
to `some (i + 1)` on letter `d - 1` and to the trivial state `none` elsewhere. -/
def spinalParityMealy (d : ℕ) (ε : ℕ → ZMod 2) :
    TreeAut.MealyAutomaton (Option ℕ) (Fin d) where
  output q := match q with | none => 1 | some i => if ε i = 1 then paritySwap d else 1
  step q x := match q with | none => none | some i => if x.1 + 1 = d then some (i + 1) else none

/-- Spinal parity witness $a \in \mathrm{Aut}\,\mathcal{T}_d$ realizing any parity sequence
$\varepsilon$ for $d \ge 2$, and having $a^2 = 1$ for $d \ge 3$. -/
def spinalParityWitness (d : ℕ) (ε : ℕ → ZMod 2) : TreeAut (Fin d) :=
  (spinalParityMealy d ε).toTreeAut (some 0)

/-- Definitional unfolding of `spinalParityWitness`. -/
theorem spinalParityWitness_def (d : ℕ) (ε : ℕ → ZMod 2) :
    spinalParityWitness d ε = (spinalParityMealy d ε).toTreeAut (some 0) := by rfl

private lemma toTreeAut_spinalParityMealy_none (d : ℕ) (ε : ℕ → ZMod 2) :
    (spinalParityMealy d ε).toTreeAut none = 1 := by
  ext1 w; rw [TreeAut.one_apply]
  induction w with
  | nil => simp
  | cons x w ih =>
    change (spinalParityMealy d ε).output none x ::
      (spinalParityMealy d ε).toTreeAut ((spinalParityMealy d ε).step none x) w = x :: w
    rw [show (spinalParityMealy d ε).output none = 1 from rfl,
      show (spinalParityMealy d ε).step none x = none from rfl, Equiv.Perm.one_apply, ih]

private lemma parityCoordHom_toTreeAut_spinalParityMealy {d : ℕ} (hd : 2 ≤ d)
    (ε : ℕ → ZMod 2) (n i : ℕ) :
    parityCoordHom d n ((spinalParityMealy d ε).toTreeAut (some i)) =
      Multiplicative.ofAdd (ε (i + n)) := by
  induction n generalizing i with
  | zero =>
    rw [parityCoordHom_zero, TreeAut.MealyAutomaton.firstLevelPerm_toTreeAut, Nat.add_zero]
    have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    change signToZMod2 (if ε i = 1 then paritySwap d else 1).sign = Multiplicative.ofAdd (ε i)
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (ε i) with hz | hz <;>
      simp [hz, paritySwap_eq hd, Equiv.Perm.sign_swap hne]
  | succ n ih =>
    rw [parityCoordHom_succ]
    let last : Fin d := ⟨d - 1, by omega⟩
    have hsingle :
        (∏ x : Fin d, parityCoordHom d n
            (((spinalParityMealy d ε).toTreeAut (some i)).restrictLetter x)) =
          parityCoordHom d n
            (((spinalParityMealy d ε).toTreeAut (some i)).restrictLetter last) := by
      refine Finset.prod_eq_single last (fun x _ hx ↦ ?_)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))
      have hxlt : x.1 < d := x.isLt
      have hne : x.1 + 1 ≠ d := fun heq ↦ hx (Fin.ext (by dsimp [last]; omega))
      rw [TreeAut.MealyAutomaton.restrictLetter_toTreeAut]
      change parityCoordHom d n
        ((spinalParityMealy d ε).toTreeAut (if x.1 + 1 = d then some (i + 1) else none)) = 1
      simp [hne, toTreeAut_spinalParityMealy_none]
    rw [hsingle, TreeAut.MealyAutomaton.restrictLetter_toTreeAut]
    have hlast : last.1 + 1 = d := by dsimp [last]; omega
    change parityCoordHom d n
      ((spinalParityMealy d ε).toTreeAut (if last.1 + 1 = d then some (i + 1) else none)) = _
    simp [hlast, ih (i + 1), Nat.add_assoc, Nat.add_comm 1 n]

/-- Level-$n$ coordinate parity of `spinalParityWitness d ε` equals `ofAdd (ε n)` for `2 ≤ d`. -/
@[simp]
theorem parityCoordHom_spinalParityWitness {d : ℕ} (hd : 2 ≤ d) (ε : ℕ → ZMod 2) (n : ℕ) :
    parityCoordHom d n (spinalParityWitness d ε) = Multiplicative.ofAdd (ε n) := by
  rw [spinalParityWitness_def, parityCoordHom_toTreeAut_spinalParityMealy hd ε n 0, Nat.zero_add]

/-- Level-$n$ value of `parityHom d (spinalParityWitness d ε)` equals `ofAdd (ε n)` for
`2 ≤ d`. -/
theorem parityHom_spinalParityWitness {d : ℕ} (hd : 2 ≤ d) (ε : ℕ → ZMod 2) (n : ℕ) :
    parityHom d (spinalParityWitness d ε) n = Multiplicative.ofAdd (ε n) := by simp [hd]

/-- Surjectivity of $P : \mathrm{Aut}\,\mathcal{T}_d \to \mathbb{Z}_2^{\mathbb{N}_0}$
for $d \ge 2$. -/
theorem parityHom_surjective {d : ℕ} (hd : 2 ≤ d) : Function.Surjective (parityHom d) := by
  intro y
  refine ⟨spinalParityWitness d (fun n ↦ (y n).toAdd), ?_⟩
  ext n; rw [parityHom_spinalParityWitness hd _ n, ofAdd_toAdd]

/-- The image `(parityHom d).range` is `⊤` for `2 ≤ d`. -/
theorem parityHom_range {d : ℕ} (hd : 2 ≤ d) : (parityHom d).range = ⊤ :=
  MonoidHom.range_eq_top.mpr (parityHom_surjective hd)

/-- Quotient isomorphism
$\mathrm{Aut}\,\mathcal{T}_d / \ker P \simeq^* \mathbb{Z}_2^{\mathbb{N}_0}$ for $d \ge 2$. -/
noncomputable def quotientKerParityHomEquiv {d : ℕ} (hd : 2 ≤ d) :
    TreeAut (Fin d) ⧸ (parityHom d).ker ≃* (ℕ → Multiplicative (ZMod 2)) :=
  QuotientGroup.quotientKerEquivOfSurjective (parityHom d) (parityHom_surjective hd)

/-- Evaluation of `quotientKerParityHomEquiv` on a coset `QuotientGroup.mk g`. -/
@[simp]
theorem quotientKerParityHomEquiv_mk {d : ℕ} (hd : 2 ≤ d) (g : TreeAut (Fin d)) :
    quotientKerParityHomEquiv hd (QuotientGroup.mk g) = parityHom d g := by
  rw [quotientKerParityHomEquiv, QuotientGroup.quotientKerEquivOfSurjective]
  simp

private lemma toTreeAut_spinalParityMealy_sq {d : ℕ} (hd : 3 ≤ d) (ε : ℕ → ZMod 2) (i : ℕ) :
    ((spinalParityMealy d ε).toTreeAut (some i)) ^ 2 = 1 := by
  rw [pow_two]; ext1 w; rw [TreeAut.mul_apply, TreeAut.one_apply]
  induction w generalizing i with
  | nil => simp
  | cons x w ih =>
    have hd2 : 2 ≤ d := by omega
    let σ := (spinalParityMealy d ε).output (some i)
    have hσ_invol : σ (σ x) = x := by
      change (if ε i = 1 then paritySwap d else 1) ((if ε i = 1 then paritySwap d else 1) x) = x
      split_ifs <;> simp [paritySwap_eq hd2, Equiv.swap_apply_self]
    have hσ_last : (σ x).1 + 1 = d ↔ x.1 + 1 = d := by
      change ((if ε i = 1 then paritySwap d else 1) x).1 + 1 = d ↔ x.1 + 1 = d
      split_ifs
      · rw [paritySwap_eq hd2]
        have h0 : (⟨0, by omega⟩ : Fin d).1 + 1 ≠ d := by simp; omega
        have h1 : (⟨1, by omega⟩ : Fin d).1 + 1 ≠ d := by simp; omega
        by_cases hx0 : x = ⟨0, by omega⟩
        · rw [hx0, Equiv.swap_apply_left]; exact iff_of_false h1 h0
        · by_cases hx1 : x = ⟨1, by omega⟩
          · rw [hx1, Equiv.swap_apply_right]; exact iff_of_false h0 h1
          · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1]
      · rfl
    rw [TreeAut.MealyAutomaton.toTreeAut_cons, TreeAut.MealyAutomaton.toTreeAut_cons]
    change σ (σ x) ::
        (spinalParityMealy d ε).toTreeAut ((spinalParityMealy d ε).step (some i) (σ x))
          ((spinalParityMealy d ε).toTreeAut ((spinalParityMealy d ε).step (some i) x) w) =
      x :: w
    rw [hσ_invol]; congr 1
    change (spinalParityMealy d ε).toTreeAut (if (σ x).1 + 1 = d then some (i + 1) else none)
      ((spinalParityMealy d ε).toTreeAut (if x.1 + 1 = d then some (i + 1) else none) w) = w
    by_cases hx : x.1 + 1 = d
    · simp only [hx, hσ_last.mpr hx, ite_true]; exact ih (i + 1)
    · simp [hx, mt hσ_last.mp hx, toTreeAut_spinalParityMealy_none]

/-- For `3 ≤ d`, every `spinalParityWitness d ε` satisfies `a ^ 2 = 1`. -/
theorem spinalParityWitness_sq {d : ℕ} (hd : 3 ≤ d) (ε : ℕ → ZMod 2) :
    spinalParityWitness d ε ^ 2 = 1 :=
  toTreeAut_spinalParityMealy_sq hd ε 0

/-- For `2 ≤ d`, `spinalParityWitness d ε ≠ 1` whenever `ε` has a nonzero coordinate. -/
theorem spinalParityWitness_ne_one {d : ℕ} (hd : 2 ≤ d) {ε : ℕ → ZMod 2}
    (hε : ∃ n : ℕ, ε n ≠ 0) : spinalParityWitness d ε ≠ 1 := by
  obtain ⟨n, hn⟩ := hε
  intro h1
  have h := congrArg (fun g ↦ (parityHom d g n).toAdd) h1
  rw [parityHom_spinalParityWitness hd ε n, toAdd_ofAdd, map_one, Pi.one_apply, toAdd_one] at h
  exact hn h

/-- For `3 ≤ d`, `spinalParityWitness d ε` has order `2` whenever `ε` has a nonzero coordinate. -/
theorem orderOf_spinalParityWitness {d : ℕ} (hd : 3 ≤ d) {ε : ℕ → ZMod 2}
    (hε : ∃ n : ℕ, ε n ≠ 0) : orderOf (spinalParityWitness d ε) = 2 := by
  rw [orderOf_eq_iff (by decide : 0 < 2)]
  refine ⟨spinalParityWitness_sq hd ε, fun m hm hm0 ↦ ?_⟩
  obtain rfl : m = 1 := by omega
  rw [pow_one]; exact spinalParityWitness_ne_one (by omega) hε

/-- Order-$2$ element in $\ker P$ for $d \ge 2$, acting by the transposition $(0\;1)$ on the first
two subtrees. -/
def tauPair (d : ℕ) : TreeAut (Fin d) :=
  if h : 2 ≤ d then
    wreathPair
      (fun i : Fin d ↦
        if i.1 = 0 ∨ i.1 = 1 then rootedPermHom (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) else 1)
      1
  else 1

/-- Explicit `wreathPair` formula for `tauPair d` when `2 ≤ d`. -/
theorem tauPair_eq_wreathPair {d : ℕ} (hd : 2 ≤ d) :
    tauPair d =
      wreathPair
        (fun i : Fin d ↦
          if i.1 = 0 ∨ i.1 = 1 then
            rootedPermHom (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)
          else 1)
        1 := by
  rw [tauPair]; simp [hd]

/-- `tauPair d` squares to `1`. -/
theorem tauPair_sq (d : ℕ) : tauPair d ^ 2 = 1 := by
  by_cases hd : 2 ≤ d
  · rw [tauPair_eq_wreathPair hd, pow_two, wreathPair_mul, one_mul, inv_one, ← wreathPair_one]
    congr 1; ext1 i
    simp only [Equiv.Perm.coe_one, id_eq, Pi.one_apply]
    by_cases hi : i.1 = 0 ∨ i.1 = 1 <;> simp [hi, ← map_mul, Equiv.swap_mul_self]
  · rw [tauPair]; simp [hd]

/-- `tauPair d ≠ 1` for `2 ≤ d`. -/
theorem tauPair_ne_one {d : ℕ} (hd : 2 ≤ d) : tauPair d ≠ 1 := by
  rw [tauPair_eq_wreathPair hd, ← wreathPair_one]
  intro h
  have hf := congrFun (wreathPair_eq_iff.mp h).1 ⟨0, by omega⟩
  dsimp only at hf
  rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (Or.inl rfl))), Pi.one_apply,
    ← map_one (rootedPermHom (X := Fin d))] at hf
  have h0 := congrArg (fun σ : Equiv.Perm (Fin d) ↦ (σ ⟨0, by omega⟩).1)
    (rootedPermHom_injective hf)
  simp at h0

/-- `tauPair d` has order `2` for `2 ≤ d`. -/
theorem orderOf_tauPair {d : ℕ} (hd : 2 ≤ d) : orderOf (tauPair d) = 2 := by
  rw [orderOf_eq_iff (by decide : 0 < 2)]
  refine ⟨tauPair_sq d, fun m hm hm0 ↦ ?_⟩
  obtain rfl : m = 1 := by omega
  rw [pow_one]; exact tauPair_ne_one hd

/-- `tauPair d` lies in `(parityHom d).ker`. -/
theorem tauPair_mem_ker_parityHom (d : ℕ) : tauPair d ∈ (parityHom d).ker := by
  by_cases hd : 2 ≤ d
  · rw [tauPair_eq_wreathPair hd, mem_ker_parityHom_wreathPair_iff]
    refine ⟨?_, Subgroup.one_mem _⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    let s : TreeAut (Fin (m + 2)) := rootedPermHom (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)
    let f : Fin (m + 2) → TreeAut (Fin (m + 2)) := fun i ↦ if i.1 = 0 ∨ i.1 = 1 then s else 1
    have htail : (List.ofFn (fun j : Fin m ↦ f j.succ.succ)).prod = 1 :=
      List.prod_eq_one fun x hx ↦ by
        rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; dsimp [f]
    have hprod : (List.ofFn f).prod = 1 := by
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, htail, mul_one]
      rw [show f 0 = s from by dsimp [f], show f (0 : Fin (m + 1)).succ = s from by dsimp [f]]
      dsimp [s]; rw [← map_mul, Equiv.swap_mul_self, map_one]
    change (List.ofFn f).prod ∈ (parityHom (m + 2)).ker
    rw [hprod]; exact Subgroup.one_mem _
  · rw [tauPair]; simp [hd]

/-- For $d \ge 3$, every coset of $\ker P$ in $\mathrm{Aut}\,\mathcal{T}_d$ contains an element of
order $2$. -/
theorem exists_orderOf_two_in_coset_ker_parityHom {d : ℕ} (hd : 3 ≤ d) (g : TreeAut (Fin d)) :
    ∃ a : TreeAut (Fin d), orderOf a = 2 ∧ a⁻¹ * g ∈ (parityHom d).ker := by
  by_cases hg : g ∈ (parityHom d).ker
  · exact ⟨tauPair d, orderOf_tauPair (by omega),
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (tauPair_mem_ker_parityHom d)) hg⟩
  · have hne : ∃ n : ℕ, parityBit d n g ≠ 0 := by
      by_contra h; push Not at h; exact hg ((mem_ker_parityHom_iff d g).mpr h)
    let a := spinalParityWitness d (fun n ↦ parityBit d n g)
    refine ⟨a, orderOf_spinalParityWitness hd hne, ?_⟩
    have ha_eq : parityHom d a = parityHom d g := by
      ext n
      rw [parityHom_spinalParityWitness (by omega), parityBit_def, parityHom_apply, ofAdd_toAdd]
    rw [MonoidHom.mem_ker, map_mul, map_inv, ha_eq, inv_mul_cancel]

/-- Right-coset form: for $d \ge 3$ and every $g$, there exists $a$ of order $2$ with
$g a^{-1} \in \ker P$. -/
theorem exists_orderOf_two_mul_inv_mem_ker_parityHom {d : ℕ} (hd : 3 ≤ d) (g : TreeAut (Fin d)) :
    ∃ a : TreeAut (Fin d), orderOf a = 2 ∧ g * a⁻¹ ∈ (parityHom d).ker := by
  obtain ⟨a, ha_ord, hker⟩ := exists_orderOf_two_in_coset_ker_parityHom hd g
  refine ⟨a, ha_ord, ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv] at hker ⊢
  rw [mul_comm, hker]

/-- Explicit $a^2 = 1 \land a \ne 1$ coset representative form for $d \ge 3$. -/
theorem exists_sq_eq_one_ne_one_in_coset_ker_parityHom {d : ℕ} (hd : 3 ≤ d)
    (g : TreeAut (Fin d)) :
    ∃ a : TreeAut (Fin d), a ^ 2 = 1 ∧ a ≠ 1 ∧ g * a⁻¹ ∈ (parityHom d).ker := by
  obtain ⟨a, ha_ord, hker⟩ := exists_orderOf_two_mul_inv_mem_ker_parityHom hd g
  rw [orderOf_eq_iff (by decide : 0 < 2)] at ha_ord
  exact ⟨a, ha_ord.1, by simpa using ha_ord.2 1 (by decide) (by decide), hker⟩

end CosetRepresentatives

end Papers.arxiv_2402_08501
