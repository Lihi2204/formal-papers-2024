module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Multi-indices
   coproducts from ODEs to singular SPDEs", arXiv:2405.11314, https://arxiv.org/abs/2405.11314,
   DOI: https://doi.org/10.1090/tran/9411. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2405_11314.SpdeAdjoints

/-!
# Base-Zero SPDE Multi-Indices `\mathcal{M}_0` and Undecorated SPDE Forests

Formalization of the base-zero multi-index space `\mathcal{M}_0` (`\label{extraction_SPDE_1}`
setup in Section 5.3) and undecorated SPDE forest polynomials for Y. Bruned and Y. Hou,
*Multi-indices coproducts from ODEs to singular SPDEs* (`arXiv:2405.11314`), under standard
Lean axioms:

1. **Base-zero multi-indices `\mathcal{M}_0`**:
   `IsSpdeBaseZero`, `SpdeBaseZero`, `SpdeBaseZero.toPopulated`, and
   `spdeBaseTupleMultiIndex`.
2. **Undecorated SPDE forests and symmetry factors**:
   `spdeTreeSum`, `spdeTreeLength`, `spdeTreeNorm`, `spdeTreeOfTuple`, `spdeTreeRepTuple`,
   `spdeTreeExtSym`, `spdeTreeSym`, `spdeTreeBasis`, `spdeTreePair`, and `spdeEcTensorPair`.

## Formalization Notes

See `Counterexamples.lean` (`exBaseZero_multiplicity_two`) and `README.md#formalization-notes` for
the omitted
exponents `\alpha(0, w)` in the unnumbered display defining `\mathcal{M}_0` (Section 5.3,
line 3630).
-/

public section

namespace Papers.arxiv_2405_11314.Spde

open MvPolynomial
open scoped TensorProduct

/-! ### 1. Base-Zero Multi-Indices `\mathcal{M}_0` and Undecorated SPDE Forests -/

section BaseZeroAndForests

/-- Base-zero population predicate selecting multi-indices `α ∈ \mathcal{M}_0` supported only
on variables `z_{(0, w)}` (`0 ∈ \mathfrak{L}^-`). -/
def IsSpdeBaseZero {L : Type*} [Zero L] {d : ℕ} (α : (L × CanonWord d) →₀ ℕ) : Prop :=
  IsSpdePopulated α ∧ ∀ x ∈ α.support, x.1 = 0

/-- Definitional expansion of `IsSpdeBaseZero`. -/
theorem isSpdeBaseZero_def {L : Type*} [Zero L] {d : ℕ} (α : (L × CanonWord d) →₀ ℕ) :
    IsSpdeBaseZero α ↔ IsSpdePopulated α ∧ ∀ x ∈ α.support, x.1 = 0 := Iff.rfl

/-- Simp characterization of `IsSpdeBaseZero`. -/
@[simp, grind =] theorem isSpdeBaseZero_iff {L : Type*} [Zero L] {d : ℕ}
    (α : (L × CanonWord d) →₀ ℕ) :
    IsSpdeBaseZero α ↔ spdeFertility α = 1 ∧ ∀ x, α x ≠ 0 → x.1 = 0 := by
  simp [isSpdeBaseZero_def]

/-- Any base-zero multi-index is populated. -/
theorem IsSpdeBaseZero.isSpdePopulated {L : Type*} [Zero L] {d : ℕ}
    {α : (L × CanonWord d) →₀ ℕ} (hα : IsSpdeBaseZero α) : IsSpdePopulated α := hα.1

/-- Every variable in the support of a base-zero multi-index has first coordinate `0`. -/
theorem IsSpdeBaseZero.fst_eq_zero {L : Type*} [Zero L] {d : ℕ}
    {α : (L × CanonWord d) →₀ ℕ} (hα : IsSpdeBaseZero α) {x : L × CanonWord d}
    (hx : x ∈ α.support) : x.1 = 0 := hα.2 x hx

/-- The zero multi-index is not base-zero populated. -/
theorem not_isSpdeBaseZero_zero {L : Type*} [Zero L] {d : ℕ} :
    ¬ IsSpdeBaseZero (0 : (L × CanonWord d) →₀ ℕ) := by simp [isSpdeBaseZero_iff]

/-- Single `b`-letter variable at label `0` is base-zero populated. -/
theorem isSpdeBaseZero_single_b {L : Type*} [Zero L] {d : ℕ} (u : Fin (d + 1) → ℕ) :
    IsSpdeBaseZero (Finsupp.single ((0 : L), (u, 0)) 1) := by
  refine ⟨isSpdePopulated_single_b 0 u, fun x hx ↦ ?_⟩
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]

/-- Subtype `\mathcal{M}_0` of base-zero populated SPDE multi-indices. -/
abbrev SpdeBaseZero (L : Type*) [Zero L] (d : ℕ) :=
  {α : (L × CanonWord d) →₀ ℕ // IsSpdeBaseZero α}

/-- Coerce a base-zero populated multi-index `α : SpdeBaseZero L d` to `SpdePopulated L d`. -/
def SpdeBaseZero.toPopulated {L : Type*} [Zero L] {d : ℕ} (α : SpdeBaseZero L d) :
    SpdePopulated L d :=
  ⟨α.1, α.2.isSpdePopulated⟩

/-- Definitional expansion of `SpdeBaseZero.toPopulated`. -/
theorem SpdeBaseZero.toPopulated_def {L : Type*} [Zero L] {d : ℕ} (α : SpdeBaseZero L d) :
    α.toPopulated = ⟨α.1, α.2.isSpdePopulated⟩ := by rfl

/-- Underlying exponent vector of `α.toPopulated`. -/
@[simp, grind =] theorem SpdeBaseZero.coe_toPopulated {L : Type*} [Zero L] {d : ℕ}
    (α : SpdeBaseZero L d) : α.toPopulated.1 = α.1 := by rfl

instance instNonemptySpdeBaseZero {L : Type*} [Zero L] {d : ℕ} :
    Nonempty (SpdeBaseZero L d) :=
  ⟨⟨Finsupp.single ((0 : L), (0, 0)) 1, isSpdeBaseZero_single_b 0⟩⟩

/-- Every canonical word `x.2` in the support of a populated multi-index `β` satisfies
`|x.2| < |β|`. -/
theorem lt_spdeNorm_of_mem_support_of_isSpdePopulated {L : Type*} {d : ℕ}
    {β : (L × CanonWord d) →₀ ℕ} (hβ : IsSpdePopulated β) {x : L × CanonWord d}
    (hx : x ∈ β.support) : canonLength x.2 < spdeNorm β := by
  have hxpos : 1 ≤ β x := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx))
  have hle : canonLength x.2 ≤ spdeTotalN β := by
    rw [spdeTotalN_def, Finsupp.sum]
    exact (Nat.le_mul_of_pos_left _ hxpos).trans
      (Finset.single_le_sum (f := fun y ↦ β y * canonLength y.2) (fun _ _ ↦ Nat.zero_le _) hx)
  rw [hβ.spdeTotalN_add_one]; omega

/-- Base-zero multi-index `z^\alpha = \prod_{i=1}^n z_{(0, w_i)}` associated to
`w : Fin n → CanonWord d`. -/
noncomputable def spdeBaseTupleMultiIndex {L : Type*} [Zero L] {n d : ℕ}
    (w : Fin n → CanonWord d) : (L × CanonWord d) →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single ((0 : L), w i) 1

/-- Definitional expansion of `spdeBaseTupleMultiIndex`. -/
theorem spdeBaseTupleMultiIndex_def {L : Type*} [Zero L] {n d : ℕ} (w : Fin n → CanonWord d) :
    spdeBaseTupleMultiIndex (L := L) w = ∑ i : Fin n, Finsupp.single ((0 : L), w i) 1 := by
  rfl

/-- `spdeBaseTupleMultiIndex` on an empty tuple vanishes. -/
@[simp, grind =] theorem spdeBaseTupleMultiIndex_zero {L : Type*} [Zero L] {d : ℕ}
    (w : Fin 0 → CanonWord d) : spdeBaseTupleMultiIndex (L := L) w = 0 := by
  simp [spdeBaseTupleMultiIndex_def]

/-- Norm `|z^\alpha|` of `spdeBaseTupleMultiIndex w` equals tuple length `n`. -/
@[simp, grind =] theorem spdeNorm_spdeBaseTupleMultiIndex {L : Type*} [Zero L] {n d : ℕ}
    (w : Fin n → CanonWord d) : spdeNorm (spdeBaseTupleMultiIndex (L := L) w) = n := by
  rw [spdeBaseTupleMultiIndex_def, spdeNorm_sum]; simp

/-- Permutation invariance of `spdeBaseTupleMultiIndex`. -/
theorem spdeBaseTupleMultiIndex_comp_equiv {L : Type*} [Zero L] {n d : ℕ}
    (w : Fin n → CanonWord d) (σ : Equiv.Perm (Fin n)) :
    spdeBaseTupleMultiIndex (L := L) (w ∘ σ) = spdeBaseTupleMultiIndex (L := L) w :=
  Equiv.sum_comp σ (fun i ↦ Finsupp.single ((0 : L), w i) 1)

/-- Support characterization for `spdeBaseTupleMultiIndex w`. -/
theorem mem_support_spdeBaseTupleMultiIndex_iff {L : Type*} [Zero L] {n d : ℕ}
    (w : Fin n → CanonWord d) (x : L × CanonWord d) :
    x ∈ (spdeBaseTupleMultiIndex (L := L) w).support ↔ ∃ i : Fin n, ((0 : L), w i) = x := by
  classical
  rw [spdeBaseTupleMultiIndex_def, Finsupp.mem_support_iff]
  have happly : (∑ i : Fin n, Finsupp.single ((0 : L), w i) 1) x =
      ∑ i : Fin n, (Finsupp.single ((0 : L), w i) 1) x := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, Finset.sum_insert hi, ih]
  rw [happly, ne_eq, Finset.sum_eq_zero_iff]; push Not
  refine ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, ?_⟩⟩
  · by_contra hne; exact hi (Finsupp.single_eq_of_ne (Ne.symm hne))
  · rw [hi, Finsupp.single_eq_same]; exact one_ne_zero

/-- Every element in the support of `spdeBaseTupleMultiIndex w` has first coordinate `0`. -/
theorem fst_eq_zero_of_mem_support_spdeBaseTupleMultiIndex {L : Type*} [Zero L] {n d : ℕ}
    (w : Fin n → CanonWord d) {x : L × CanonWord d}
    (hx : x ∈ (spdeBaseTupleMultiIndex (L := L) w).support) : x.1 = 0 := by
  obtain ⟨_, rfl⟩ := (mem_support_spdeBaseTupleMultiIndex_iff w x).mp hx; rfl

/-- Fertility of `spdeBaseTupleMultiIndex w` equals `\sum_i (1 - |w_i|)`. -/
theorem spdeFertility_spdeBaseTupleMultiIndex {L : Type*} [Zero L] {n d : ℕ}
    (w : Fin n → CanonWord d) :
    spdeFertility (spdeBaseTupleMultiIndex (L := L) w) =
      ∑ i : Fin n, (1 - (canonLength (w i) : ℤ)) := by
  rw [spdeBaseTupleMultiIndex_def, spdeFertility_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Characterization of `IsSpdeBaseZero (spdeBaseTupleMultiIndex w)` independent of `L`. -/
theorem isSpdeBaseZero_spdeBaseTupleMultiIndex_iff {L : Type*} [Zero L] {n d : ℕ}
    (w : Fin n → CanonWord d) :
    IsSpdeBaseZero (spdeBaseTupleMultiIndex (L := L) w) ↔
      ∑ i : Fin n, (1 - (canonLength (w i) : ℤ)) = 1 := by
  rw [isSpdeBaseZero_def, isSpdePopulated_iff, spdeFertility_spdeBaseTupleMultiIndex]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hx ↦
    fst_eq_zero_of_mem_support_spdeBaseTupleMultiIndex w hx⟩⟩

/-- Sum `\sum_{\beta} f(\beta) \beta` of the populated multi-indices in an undecorated SPDE
forest `f : SpdePopulated L d →₀ ℕ`. -/
noncomputable def spdeTreeSum {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) :
    (L × CanonWord d) →₀ ℕ :=
  f.sum fun β r ↦ r • β.1

/-- Definitional expansion of `spdeTreeSum`. -/
theorem spdeTreeSum_def {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) :
    spdeTreeSum f = f.sum fun β r ↦ r • β.1 := by rfl

/-- `spdeTreeSum` vanishes on the empty forest `0`. -/
@[simp, grind =] theorem spdeTreeSum_zero {L : Type*} {d : ℕ} :
    spdeTreeSum (0 : SpdePopulated L d →₀ ℕ) = 0 := Finsupp.sum_zero_index

/-- `spdeTreeSum` evaluated on a single-tree forest. -/
@[simp, grind =] theorem spdeTreeSum_single {L : Type*} {d : ℕ} (β : SpdePopulated L d)
    (r : ℕ) : spdeTreeSum (Finsupp.single β r) = r • β.1 :=
  Finsupp.sum_single_index (zero_smul _ _)

/-- Additivity of `spdeTreeSum`. -/
@[simp, grind =] theorem spdeTreeSum_add {L : Type*} {d : ℕ}
    (f g : SpdePopulated L d →₀ ℕ) :
    spdeTreeSum (f + g) = spdeTreeSum f + spdeTreeSum g :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

/-- Number of trees `|f| = f.\mathrm{degree}` in an undecorated SPDE forest `f`. -/
noncomputable def spdeTreeLength {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) : ℕ :=
  f.degree

/-- Definitional expansion of `spdeTreeLength`. -/
theorem spdeTreeLength_def {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) :
    spdeTreeLength f = f.degree := by rfl

/-- `spdeTreeLength 0 = 0`. -/
@[simp, grind =] theorem spdeTreeLength_zero {L : Type*} {d : ℕ} :
    spdeTreeLength (0 : SpdePopulated L d →₀ ℕ) = 0 := by simp [spdeTreeLength_def]

/-- `spdeTreeLength (Finsupp.single β r) = r`. -/
@[simp, grind =] theorem spdeTreeLength_single {L : Type*} {d : ℕ} (β : SpdePopulated L d)
    (r : ℕ) : spdeTreeLength (Finsupp.single β r) = r := by simp [spdeTreeLength_def]

/-- Additivity of `spdeTreeLength`. -/
@[simp, grind =] theorem spdeTreeLength_add {L : Type*} {d : ℕ}
    (f g : SpdePopulated L d →₀ ℕ) :
    spdeTreeLength (f + g) = spdeTreeLength f + spdeTreeLength g := by
  simp [spdeTreeLength_def]

/-- Total multi-index norm `\sum_{\beta} f(\beta) |\beta|` of an undecorated SPDE forest `f`. -/
noncomputable def spdeTreeNorm {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) : ℕ :=
  f.sum fun β r ↦ r * spdeNorm β.1

/-- Definitional expansion of `spdeTreeNorm`. -/
theorem spdeTreeNorm_def {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) :
    spdeTreeNorm f = f.sum fun β r ↦ r * spdeNorm β.1 := by rfl

/-- `spdeTreeNorm 0 = 0`. -/
@[simp, grind =] theorem spdeTreeNorm_zero {L : Type*} {d : ℕ} :
    spdeTreeNorm (0 : SpdePopulated L d →₀ ℕ) = 0 := Finsupp.sum_zero_index

/-- `spdeTreeNorm (Finsupp.single β r) = r * spdeNorm β.1`. -/
@[simp, grind =] theorem spdeTreeNorm_single {L : Type*} {d : ℕ} (β : SpdePopulated L d)
    (r : ℕ) : spdeTreeNorm (Finsupp.single β r) = r * spdeNorm β.1 :=
  Finsupp.sum_single_index (zero_mul _)

/-- Additivity of `spdeTreeNorm`. -/
@[simp, grind =] theorem spdeTreeNorm_add {L : Type*} {d : ℕ}
    (f g : SpdePopulated L d →₀ ℕ) :
    spdeTreeNorm (f + g) = spdeTreeNorm f + spdeTreeNorm g :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Finite sum distributivity of `spdeTreeNorm`. -/
theorem spdeTreeNorm_sum {L ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → SpdePopulated L d →₀ ℕ) :
    spdeTreeNorm (∑ i ∈ s, f i) = ∑ i ∈ s, spdeTreeNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, spdeTreeNorm_add, Finset.sum_insert hi, ih]

/-- `spdeTreeNorm f = 0 ↔ f = 0`. -/
@[simp, grind =] theorem spdeTreeNorm_eq_zero_iff {L : Type*} {d : ℕ}
    (f : SpdePopulated L d →₀ ℕ) : spdeTreeNorm f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun β ↦ ?_, fun h ↦ by rw [h, spdeTreeNorm_zero]⟩
  by_cases hm : β ∈ f.support
  · rw [spdeTreeNorm_def, Finsupp.sum] at h
    have hmul : f β * spdeNorm β.1 = 0 :=
      Finset.sum_eq_zero_iff.mp h β hm
    exact (mul_eq_zero.mp hmul).resolve_right β.2.spdeNorm_pos.ne'
  · exact Finsupp.notMem_support_iff.mp hm

/-- `spdeNorm (spdeTreeSum f) = spdeTreeNorm f`. -/
@[simp, grind =] theorem spdeNorm_spdeTreeSum {L : Type*} {d : ℕ}
    (f : SpdePopulated L d →₀ ℕ) : spdeNorm (spdeTreeSum f) = spdeTreeNorm f := by
  rw [spdeTreeSum_def, spdeTreeNorm_def, Finsupp.sum, Finsupp.sum, spdeNorm_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  generalize f β = r
  induction r with
  | zero => simp
  | succ r ih => rw [succ_nsmul, spdeNorm_add, ih]; ring

/-- Fertility of `spdeTreeSum f` equals `spdeTreeLength f`. -/
@[simp, grind =] theorem spdeFertility_spdeTreeSum {L : Type*} {d : ℕ}
    (f : SpdePopulated L d →₀ ℕ) :
    spdeFertility (spdeTreeSum f) = (spdeTreeLength f : ℤ) := by
  rw [spdeTreeSum_def, spdeTreeLength_def, Finsupp.degree_apply, Finsupp.sum,
    spdeFertility_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  generalize f β = r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [succ_nsmul, spdeFertility_add, ih, (isSpdePopulated_iff β.1).mp β.2]; push_cast; ring

/-- Undecorated SPDE forest constructed from an ordered tuple `g : Fin n → SpdePopulated L d`. -/
noncomputable def spdeTreeOfTuple {L : Type*} {n d : ℕ} (g : Fin n → SpdePopulated L d) :
    SpdePopulated L d →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (g i) 1

/-- Definitional expansion of `spdeTreeOfTuple`. -/
theorem spdeTreeOfTuple_def {L : Type*} {n d : ℕ} (g : Fin n → SpdePopulated L d) :
    spdeTreeOfTuple g = ∑ i : Fin n, Finsupp.single (g i) 1 := by rfl

/-- `spdeTreeOfTuple` on an empty tuple vanishes. -/
@[simp, grind =] theorem spdeTreeOfTuple_zero {L : Type*} {d : ℕ}
    (g : Fin 0 → SpdePopulated L d) : spdeTreeOfTuple g = 0 := by
  simp [spdeTreeOfTuple_def]

/-- Inductive decomposition of `spdeTreeOfTuple` on `Fin (n + 1)`. -/
theorem spdeTreeOfTuple_succ {L : Type*} {n d : ℕ} (g : Fin (n + 1) → SpdePopulated L d) :
    spdeTreeOfTuple g = Finsupp.single (g 0) 1 + spdeTreeOfTuple (fun i : Fin n ↦ g i.succ) := by
  rw [spdeTreeOfTuple_def, spdeTreeOfTuple_def, Fin.sum_univ_succ]

/-- `spdeTreeLength (spdeTreeOfTuple g) = n`. -/
@[simp, grind =] theorem spdeTreeLength_ofTuple {L : Type*} {n d : ℕ}
    (g : Fin n → SpdePopulated L d) : spdeTreeLength (spdeTreeOfTuple g) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [spdeTreeOfTuple_succ, spdeTreeLength_add, spdeTreeLength_single, ih, add_comm]

/-- `spdeTreeSum (spdeTreeOfTuple g) = ∑ i, (g i).1`. -/
theorem spdeTreeSum_ofTuple {L : Type*} {n d : ℕ} (g : Fin n → SpdePopulated L d) :
    spdeTreeSum (spdeTreeOfTuple g) = ∑ i : Fin n, (g i).1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [spdeTreeOfTuple_succ, spdeTreeSum_add, spdeTreeSum_single, one_smul,
      ih, Fin.sum_univ_succ]

/-- `spdeTreeNorm (spdeTreeOfTuple g) = ∑ i, spdeNorm (g i).1`. -/
theorem spdeTreeNorm_ofTuple {L : Type*} {n d : ℕ} (g : Fin n → SpdePopulated L d) :
    spdeTreeNorm (spdeTreeOfTuple g) = ∑ i : Fin n, spdeNorm (g i).1 := by
  rw [← spdeNorm_spdeTreeSum, spdeTreeSum_ofTuple, spdeNorm_sum]

private lemma spdeTreeOfTuple_eq_toFinsupp {L : Type*} {d : ℕ} [DecidableEq (SpdePopulated L d)]
    {n : ℕ} (g : Fin n → SpdePopulated L d) :
    spdeTreeOfTuple g = (List.ofFn g : Multiset (SpdePopulated L d)).toFinsupp := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [spdeTreeOfTuple_succ, List.ofFn_succ, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, ih]

/-- Support membership characterization for `spdeTreeOfTuple g`. -/
theorem mem_support_spdeTreeOfTuple_iff {L : Type*} {n d : ℕ}
    (g : Fin n → SpdePopulated L d) (β : SpdePopulated L d) :
    β ∈ (spdeTreeOfTuple g).support ↔ ∃ i : Fin n, g i = β := by
  classical
  rw [spdeTreeOfTuple_eq_toFinsupp, Multiset.toFinsupp_support, Multiset.mem_toFinset,
    Multiset.mem_coe, List.mem_ofFn]

private lemma exists_perm_of_ofFn_perm {γ : Type*} :
    ∀ {n : ℕ} (g f : Fin n → γ), List.Perm (List.ofFn g) (List.ofFn f) →
      ∃ π : Equiv.Perm (Fin n), g ∘ π = f
  | 0, _, _, _ => ⟨1, funext fun i ↦ Fin.elim0 i⟩
  | n + 1, g, f, h => by
    classical
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp (h.symm.subset (List.mem_ofFn.mpr ⟨0, rfl⟩))
    let τ := Equiv.swap (0 : Fin (n + 1)) j
    have hg0 : (g ∘ τ) 0 = f 0 := by simp [τ, hj]
    have hτ := (Equiv.Perm.ofFn_comp_perm τ g).trans h
    rw [List.ofFn_succ, List.ofFn_succ, hg0] at hτ
    obtain ⟨π', hπ'⟩ := exists_perm_of_ofFn_perm _ _ ((List.perm_cons (f 0)).mp hτ)
    let π₁ : Equiv.Perm (Fin (n + 1)) := ⟨Fin.cases 0 (fun i ↦ (π' i).succ),
      Fin.cases 0 (fun i ↦ (π'.symm i).succ), fun k ↦ Fin.cases rfl (fun _ ↦ by simp) k,
      fun k ↦ Fin.cases rfl (fun _ ↦ by simp) k⟩
    exact ⟨τ * π₁, funext fun k ↦ Fin.cases (by simpa [π₁] using hg0)
      (fun i ↦ by simpa [π₁] using congrFun hπ' i) k⟩

/-- Two `n`-tuples represent the same undecorated SPDE forest iff they differ by a
permutation of `Fin n`. -/
theorem spdeTreeOfTuple_eq_ofTuple_iff_exists_perm {L : Type*} {n d : ℕ}
    (g₁ g₂ : Fin n → SpdePopulated L d) :
    spdeTreeOfTuple g₁ = spdeTreeOfTuple g₂ ↔ ∃ σ : Equiv.Perm (Fin n), g₁ ∘ σ = g₂ := by
  classical
  rw [spdeTreeOfTuple_eq_toFinsupp g₁, spdeTreeOfTuple_eq_toFinsupp g₂]
  exact ⟨fun h ↦ exists_perm_of_ofFn_perm g₁ g₂ (Multiset.coe_eq_coe.mp (by
      simpa only [Multiset.toFinsupp_toMultiset] using congrArg Finsupp.toMultiset h)),
    fun ⟨σ, hσ⟩ ↦ by
      subst hσ
      exact congrArg Multiset.toFinsupp
        (Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm σ g₁).symm)⟩

/-- Canonical ordered tuple representative of an undecorated forest
`f : SpdePopulated L d →₀ ℕ`. -/
noncomputable def spdeTreeRepTuple {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) :
    Fin (spdeTreeLength f) → SpdePopulated L d :=
  have hl : f.toMultiset.toList.length = spdeTreeLength f := by
    rw [spdeTreeLength_def, Finsupp.degree_apply, Multiset.length_toList,
      Finsupp.card_toMultiset]; rfl
  fun i ↦ f.toMultiset.toList[i.1]'(by omega)

/-- Definitional expansion of `spdeTreeRepTuple`. -/
theorem spdeTreeRepTuple_def {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) :
    spdeTreeRepTuple f = fun i : Fin (spdeTreeLength f) ↦
      f.toMultiset.toList[i.1]'(by
        have hl : f.toMultiset.toList.length = spdeTreeLength f := by
          rw [spdeTreeLength_def, Finsupp.degree_apply, Multiset.length_toList,
            Finsupp.card_toMultiset]; rfl
        omega) := by rfl

/-- Reconstructing an undecorated forest from `spdeTreeRepTuple f` recovers `f`. -/
@[simp, grind =] theorem spdeTreeOfTuple_repTuple {L : Type*} {d : ℕ}
    (f : SpdePopulated L d →₀ ℕ) : spdeTreeOfTuple (spdeTreeRepTuple f) = f := by
  classical
  rw [spdeTreeOfTuple_eq_toFinsupp]
  have hlist : List.ofFn (spdeTreeRepTuple f) = f.toMultiset.toList :=
    List.ext_getElem (by
      rw [List.length_ofFn, spdeTreeLength_def, Finsupp.degree_apply, Multiset.length_toList,
        Finsupp.card_toMultiset]; rfl) fun _ _ _ ↦ by simp [spdeTreeRepTuple_def]
  rw [hlist, Multiset.coe_toList, Finsupp.toMultiset_toFinsupp]

theorem spdeTreeOfTuple_comp_cast {L : Type*} {m n d : ℕ} (h : m = n)
    (g : Fin m → SpdePopulated L d) :
    spdeTreeOfTuple (g ∘ Fin.cast h.symm) = spdeTreeOfTuple g := by subst h; rfl

/-- External symmetry factor `S_{\mathrm{ext}}(\tilde{\prod} z^{\beta_i}) = \prod_i r_i!`. -/
def spdeTreeExtSym {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) : ℕ :=
  MvPolynomial.degreeFactorialProd f

/-- Definitional expansion of `spdeTreeExtSym`. -/
theorem spdeTreeExtSym_def {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) :
    spdeTreeExtSym f = MvPolynomial.degreeFactorialProd f := by rfl

/-- `spdeTreeExtSym 0 = 1`. -/
@[simp, grind =] theorem spdeTreeExtSym_zero {L : Type*} {d : ℕ} :
    spdeTreeExtSym (0 : SpdePopulated L d →₀ ℕ) = 1 :=
  MvPolynomial.degreeFactorialProd_zero

/-- External symmetry factor of a single repeated tree. -/
theorem spdeTreeExtSym_single {L : Type*} {d : ℕ} (β : SpdePopulated L d) (r : ℕ) :
    spdeTreeExtSym (Finsupp.single β r) = r.factorial :=
  MvPolynomial.degreeFactorialProd_single β r

/-- `spdeTreeExtSym (Finsupp.single β 1) = 1`. -/
@[simp, grind =] theorem spdeTreeExtSym_single_one {L : Type*} {d : ℕ}
    (β : SpdePopulated L d) : spdeTreeExtSym (Finsupp.single β 1) = 1 := by
  rw [spdeTreeExtSym_single, Nat.factorial_one]

/-- Recurrence of `spdeTreeExtSym` under incrementing a tree multiplicity. -/
@[simp, grind =] theorem spdeTreeExtSym_add_single {L : Type*} {d : ℕ}
    (f : SpdePopulated L d →₀ ℕ) (β : SpdePopulated L d) :
    spdeTreeExtSym (f + Finsupp.single β 1) = (f β + 1) * spdeTreeExtSym f :=
  MvPolynomial.degreeFactorialProd_add_single f β

/-- Positivity of `spdeTreeExtSym f`. -/
theorem spdeTreeExtSym_pos {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) :
    0 < spdeTreeExtSym f :=
  MvPolynomial.degreeFactorialProd_pos f

/-- Nonvanishing of `spdeTreeExtSym f`. -/
theorem spdeTreeExtSym_ne_zero {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) :
    spdeTreeExtSym f ≠ 0 :=
  MvPolynomial.degreeFactorialProd_ne_zero f

/-- Total symmetry factor `S(\tilde{\prod}_i z^{\beta_i}) = S_{\mathrm{ext}}(f) S(\sum f)`. -/
noncomputable def spdeTreeSym {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) : ℕ :=
  spdeTreeExtSym f * spdeSym (spdeTreeSum f)

/-- Definitional expansion of `spdeTreeSym`. -/
theorem spdeTreeSym_def {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) :
    spdeTreeSym f = spdeTreeExtSym f * spdeSym (spdeTreeSum f) := by rfl

/-- `spdeTreeSym 0 = 1`. -/
@[simp, grind =] theorem spdeTreeSym_zero {L : Type*} {d : ℕ} :
    spdeTreeSym (0 : SpdePopulated L d →₀ ℕ) = 1 := by
  rw [spdeTreeSym_def, spdeTreeExtSym_zero, spdeTreeSum_zero, spdeSym_zero, mul_one]

/-- Total symmetry factor of a single repeated tree. -/
theorem spdeTreeSym_single {L : Type*} {d : ℕ} (β : SpdePopulated L d) (r : ℕ) :
    spdeTreeSym (Finsupp.single β r) = r.factorial * (spdeSym β.1) ^ r := by
  rw [spdeTreeSym_def, spdeTreeExtSym_single, spdeTreeSum_single]
  congr 1
  induction r with
  | zero => simp
  | succ r ih => rw [succ_nsmul, spdeSym_add, pow_succ, ← ih]

/-- `spdeTreeSym (Finsupp.single β 1) = spdeSym β.1`. -/
@[simp, grind =] theorem spdeTreeSym_single_one {L : Type*} {d : ℕ} (β : SpdePopulated L d) :
    spdeTreeSym (Finsupp.single β 1) = spdeSym β.1 := by
  rw [spdeTreeSym_single, Nat.factorial_one, pow_one, one_mul]

/-- Positivity of `spdeTreeSym f`. -/
theorem spdeTreeSym_pos {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) :
    0 < spdeTreeSym f :=
  mul_pos (spdeTreeExtSym_pos f) (spdeSym_pos _)

/-- Nonvanishing of `spdeTreeSym f`. -/
theorem spdeTreeSym_ne_zero {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) :
    spdeTreeSym f ≠ 0 :=
  (spdeTreeSym_pos f).ne'

/-- Factorization of `spdeTreeSym` into external symmetry and multi-index symmetry. -/
theorem spdeTreeSym_eq_extSym_mul_symFactor {L : Type*} {d : ℕ}
    (f : SpdePopulated L d →₀ ℕ) :
    spdeTreeSym f = spdeTreeExtSym f * spdeSym (spdeTreeSum f) := by rfl

/-- Explicit product expansion `S(f) = \prod_{\beta} f(\beta)! S(z^\beta)^{f(\beta)}`. -/
theorem spdeTreeSym_eq_prod {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) :
    spdeTreeSym f = ∏ β ∈ f.support, (f β).factorial * (spdeSym β.1) ^ (f β) := by
  have hext : spdeTreeExtSym f = ∏ β ∈ f.support, (f β).factorial := by
    rw [spdeTreeExtSym_def, MvPolynomial.degreeFactorialProd_def, Finsupp.prod]
  have hsym : spdeSym (spdeTreeSum f) = ∏ β ∈ f.support, (spdeSym β.1) ^ (f β) := by
    rw [spdeTreeSum_def, Finsupp.sum, spdeSym_sum]
    refine Finset.prod_congr rfl fun β _ ↦ ?_
    generalize f β = r
    induction r with
    | zero => simp
    | succ r ih => rw [succ_nsmul, spdeSym_add, pow_succ, ← ih]
  rw [spdeTreeSym_def, hext, hsym, ← Finset.prod_mul_distrib]

/-- Coherence with `SpdeForestVar`: `spdeTreeSym f` agrees with `spdeForestSym` at zero
spatial exponents and zero `\mathbf{n}`-decorations. -/
theorem spdeTreeSym_eq_spdeForestSym {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ) :
    spdeTreeSym f =
      spdeForestSym (mkSpdeForest 0 (f.mapDomain (·, (0 : Fin (d + 1) → ℕ)))) := by
  let emb : SpdePopulated L d ↪ SpdePopulated L d × (Fin (d + 1) → ℕ) :=
    ⟨(·, (0 : Fin (d + 1) → ℕ)), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  have hext : spdeForestExtSym (mkSpdeForest 0 (f.mapDomain (·, (0 : Fin (d + 1) → ℕ)))) =
      spdeTreeExtSym f := by
    rw [spdeForestExtSym_mkSpdeForest, multiFactorial_zero, one_mul, spdeTreeExtSym_def,
      MvPolynomial.degreeFactorialProd_def, MvPolynomial.degreeFactorialProd_def, Finsupp.prod,
      Finsupp.prod, show f.mapDomain (·, (0 : Fin (d + 1) → ℕ)) = f.mapDomain emb from rfl,
      Finsupp.support_mapDomain_embedding, Finset.prod_map]
    exact Finset.prod_congr rfl fun β _ ↦ by
      rw [Finsupp.mapDomain_apply_of_injective emb.injective]
  have hsum : spdeForestSum (mkSpdeForest 0 (f.mapDomain (·, (0 : Fin (d + 1) → ℕ)))) =
      spdeTreeSum f := by
    rw [spdeForestSum_def, spdeForestTrees_mkSpdeForest, spdeTreeSum_def, Finsupp.sum, Finsupp.sum,
      show f.mapDomain (·, (0 : Fin (d + 1) → ℕ)) = f.mapDomain emb from rfl,
      Finsupp.support_mapDomain_embedding, Finset.sum_map]
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [Finsupp.mapDomain_apply_of_injective emb.injective]; rfl
  rw [spdeForestSym_def, hext, hsum, spdeTreeSym_def]

/-- Canonical monic basis monomial `monomial f 1` in `MvPolynomial (SpdePopulated L d) R`. -/
noncomputable def spdeTreeBasis {L R : Type*} [CommSemiring R] {d : ℕ}
    (f : SpdePopulated L d →₀ ℕ) : MvPolynomial (SpdePopulated L d) R :=
  monomial f 1

/-- Definitional expansion of `spdeTreeBasis`. -/
theorem spdeTreeBasis_def {L R : Type*} [CommSemiring R] {d : ℕ}
    (f : SpdePopulated L d →₀ ℕ) :
    (spdeTreeBasis f : MvPolynomial (SpdePopulated L d) R) = monomial f 1 := by rfl

/-- `spdeTreeBasis 0 = 1`. -/
@[simp, grind =] theorem spdeTreeBasis_zero {L R : Type*} [CommSemiring R] {d : ℕ} :
    (spdeTreeBasis 0 : MvPolynomial (SpdePopulated L d) R) = 1 := by
  simp [spdeTreeBasis_def]

/-- Multiplicativity of `spdeTreeBasis`. -/
@[simp, grind =] theorem spdeTreeBasis_mul {L R : Type*} [CommSemiring R] {d : ℕ}
    (f g : SpdePopulated L d →₀ ℕ) :
    (spdeTreeBasis f : MvPolynomial (SpdePopulated L d) R) * spdeTreeBasis g =
      spdeTreeBasis (f + g) := by
  rw [spdeTreeBasis_def, spdeTreeBasis_def, spdeTreeBasis_def, monomial_mul_monomial, one_mul]

/-- `spdeTreeBasis (Finsupp.single β 1) = X β`. -/
@[simp, grind =] theorem spdeTreeBasis_single_one {L R : Type*} [CommSemiring R] {d : ℕ}
    (β : SpdePopulated L d) :
    (spdeTreeBasis (Finsupp.single β 1) : MvPolynomial (SpdePopulated L d) R) = X β := by
  rw [spdeTreeBasis_def, X]

/-- Product form of `spdeTreeBasis (spdeTreeOfTuple g)`. -/
theorem spdeTreeBasis_ofTuple {L R : Type*} [CommSemiring R] {n d : ℕ}
    (g : Fin n → SpdePopulated L d) :
    (spdeTreeBasis (spdeTreeOfTuple g) : MvPolynomial (SpdePopulated L d) R) =
      ∏ i : Fin n, X (g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [spdeTreeOfTuple_succ, ← spdeTreeBasis_mul, spdeTreeBasis_single_one, ih,
      Fin.prod_univ_succ]

private lemma sum_spdeTreeSym_coeff_eq_of_subset {L R : Type*} [CommSemiring R] {d : ℕ}
    {u : Finset (SpdePopulated L d →₀ ℕ)} (P Q : MvPolynomial (SpdePopulated L d) R)
    (hu : P.support ⊆ u) :
    (∑ f ∈ P.support, (spdeTreeSym f : R) * P.coeff f * Q.coeff f) =
      ∑ f ∈ u, (spdeTreeSym f : R) * P.coeff f * Q.coeff f :=
  Finset.sum_subset hu fun f _ hf ↦ by rw [notMem_support_iff.mp hf, mul_zero, zero_mul]

/-- Diagonal orthogonal pairing on undecorated SPDE forest polynomials with weight
`spdeTreeSym f`. -/
noncomputable def spdeTreePair {L R : Type*} [CommSemiring R] {d : ℕ} :
    MvPolynomial (SpdePopulated L d) R →ₗ[R] MvPolynomial (SpdePopulated L d) R →ₗ[R] R :=
  LinearMap.mk₂ R (fun P Q ↦ ∑ f ∈ P.support, (spdeTreeSym f : R) * P.coeff f * Q.coeff f)
    (fun P₁ P₂ Q ↦ by
      classical
      rw [sum_spdeTreeSym_coeff_eq_of_subset (P₁ + P₂) Q support_add,
        sum_spdeTreeSym_coeff_eq_of_subset P₁ Q Finset.subset_union_left,
        sum_spdeTreeSym_coeff_eq_of_subset P₂ Q Finset.subset_union_right,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ ↦ by
        change (spdeTreeSym f : R) * (P₁.coeff f + P₂.coeff f) * Q.coeff f = _; ring)
    (fun r P Q ↦ by
      classical
      rw [sum_spdeTreeSym_coeff_eq_of_subset (r • P) Q support_smul, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_smul, smul_eq_mul]; ring)
    (fun P Q₁ Q₂ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ ↦ by
        change (spdeTreeSym f : R) * P.coeff f * (Q₁.coeff f + Q₂.coeff f) = _; ring)
    (fun r P Q ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_smul, smul_eq_mul]; ring)

/-- Definitional expansion of `spdeTreePair`. -/
theorem spdeTreePair_def {L R : Type*} [CommSemiring R] {d : ℕ}
    (P Q : MvPolynomial (SpdePopulated L d) R) :
    spdeTreePair P Q = ∑ f ∈ P.support, (spdeTreeSym f : R) * P.coeff f * Q.coeff f := by
  rfl

/-- Symmetry of `spdeTreePair`. -/
theorem spdeTreePair_comm {L R : Type*} [CommSemiring R] {d : ℕ}
    (P Q : MvPolynomial (SpdePopulated L d) R) :
    spdeTreePair P Q = spdeTreePair Q P := by
  classical
  rw [spdeTreePair_def, spdeTreePair_def,
    sum_spdeTreeSym_coeff_eq_of_subset P Q Finset.subset_union_left,
    sum_spdeTreeSym_coeff_eq_of_subset Q P Finset.subset_union_right]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left monomial evaluation of `spdeTreePair`. -/
@[simp, grind =] theorem spdeTreePair_monomial_left {L R : Type*} [CommSemiring R] {d : ℕ}
    (f : SpdePopulated L d →₀ ℕ) (a : R) (Q : MvPolynomial (SpdePopulated L d) R) :
    spdeTreePair (monomial f a) Q = (spdeTreeSym f : R) * a * Q.coeff f := by
  classical
  rw [spdeTreePair_def,
    sum_spdeTreeSym_coeff_eq_of_subset (monomial f a) Q support_monomial_subset,
    Finset.sum_singleton, coeff_monomial]; simp

/-- Right monomial evaluation of `spdeTreePair`. -/
@[simp, grind =] theorem spdeTreePair_monomial_right {L R : Type*} [CommSemiring R] {d : ℕ}
    (P : MvPolynomial (SpdePopulated L d) R) (g : SpdePopulated L d →₀ ℕ) (b : R) :
    spdeTreePair P (monomial g b) = (spdeTreeSym g : R) * P.coeff g * b := by
  rw [spdeTreePair_comm, spdeTreePair_monomial_left]; ring

/-- Left scalar evaluation of `spdeTreePair`. -/
@[simp, grind =] theorem spdeTreePair_C_left {L R : Type*} [CommSemiring R] {d : ℕ} (a : R)
    (Q : MvPolynomial (SpdePopulated L d) R) :
    spdeTreePair (C a) Q = a * constantCoeff Q := by
  rw [← monomial_zero', spdeTreePair_monomial_left, spdeTreeSym_zero, Nat.cast_one, one_mul,
    constantCoeff_eq]

/-- Right scalar evaluation of `spdeTreePair`. -/
@[simp, grind =] theorem spdeTreePair_C_right {L R : Type*} [CommSemiring R] {d : ℕ}
    (P : MvPolynomial (SpdePopulated L d) R) (b : R) :
    spdeTreePair P (C b) = constantCoeff P * b := by
  rw [spdeTreePair_comm, spdeTreePair_C_left, mul_comm]

/-- `spdeTreePair 1 Q = constantCoeff Q`. -/
@[simp, grind =] theorem spdeTreePair_one_left {L R : Type*} [CommSemiring R] {d : ℕ}
    (Q : MvPolynomial (SpdePopulated L d) R) :
    spdeTreePair 1 Q = constantCoeff Q := by
  rw [← C_1, spdeTreePair_C_left, one_mul]

/-- `spdeTreePair P 1 = constantCoeff P`. -/
@[simp, grind =] theorem spdeTreePair_one_right {L R : Type*} [CommSemiring R] {d : ℕ}
    (P : MvPolynomial (SpdePopulated L d) R) :
    spdeTreePair P 1 = constantCoeff P := by
  rw [← C_1, spdeTreePair_C_right, mul_one]

/-- Diagonal evaluation of `spdeTreePair` on two monomials. -/
theorem spdeTreePair_monomial {L R : Type*} [CommSemiring R] {d : ℕ}
    (f g : SpdePopulated L d →₀ ℕ) (a b : R) [Decidable (f = g)] :
    spdeTreePair (monomial f a) (monomial g b) =
      if f = g then (spdeTreeSym f : R) * a * b else 0 := by
  classical
  rw [spdeTreePair_monomial_left, coeff_monomial]
  by_cases h : f = g <;> simp [h, eq_comm]

/-- Diagonal evaluation of `spdeTreePair` on `spdeTreeBasis`. -/
theorem spdeTreePair_spdeTreeBasis {L R : Type*} [CommSemiring R] {d : ℕ}
    (f g : SpdePopulated L d →₀ ℕ) [Decidable (f = g)] :
    spdeTreePair (spdeTreeBasis f : MvPolynomial (SpdePopulated L d) R) (spdeTreeBasis g) =
      if f = g then (spdeTreeSym f : R) else 0 := by
  rw [spdeTreeBasis_def, spdeTreeBasis_def, spdeTreePair_monomial, mul_one, mul_one]

/-- Orthogonal basis expansion in `MvPolynomial (SpdePopulated L d) 𝕜`. -/
theorem eq_sum_spdeTreePair_div_monomial {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    (P : MvPolynomial (SpdePopulated L d) 𝕜) :
    P = ∑ f ∈ P.support,
      (spdeTreePair P (monomial f 1) / (spdeTreeSym f : 𝕜)) • monomial f 1 := by
  conv_lhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [spdeTreePair_monomial_right, mul_one, mul_comm (spdeTreeSym f : 𝕜),
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (spdeTreeSym_ne_zero f)),
    smul_monomial, smul_eq_mul, mul_one]

/-- Tensor pairing on
`MvPolynomial (SpdePopulated L d) R ⊗[R] MvPolynomial (L × CanonWord d) R`. -/
noncomputable def spdeEcTensorPair {L R : Type*} [CommSemiring R] {d : ℕ} :
    (MvPolynomial (SpdePopulated L d) R ⊗[R] MvPolynomial (L × CanonWord d) R) →ₗ[R]
      (MvPolynomial (SpdePopulated L d) R ⊗[R] MvPolynomial (L × CanonWord d) R) →ₗ[R] R :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun P₁ q₁ ↦ TensorProduct.lift <| LinearMap.mk₂ R
      (fun P₂ q₂ ↦ spdeTreePair P₁ P₂ * spdePair q₁ q₂)
      (fun _ _ _ ↦ by simp [map_add, add_mul]) (fun _ _ _ ↦ by simp [map_smul, mul_assoc])
      (fun _ _ _ ↦ by simp [map_add, mul_add]) (fun _ _ _ ↦ by simp [map_smul, mul_left_comm]))
    (fun _ _ _ ↦ by apply TensorProduct.ext'; intro _ _; simp [map_add, add_mul])
    (fun _ _ _ ↦ by apply TensorProduct.ext'; intro _ _; simp [map_smul, mul_assoc])
    (fun _ _ _ ↦ by apply TensorProduct.ext'; intro _ _; simp [map_add, mul_add])
    (fun _ _ _ ↦ by apply TensorProduct.ext'; intro _ _; simp [map_smul, mul_left_comm])

/-- Pure-tensor evaluation of `spdeEcTensorPair`. -/
@[simp, grind =] theorem spdeEcTensorPair_tmul {L R : Type*} [CommSemiring R] {d : ℕ}
    (P₁ P₂ : MvPolynomial (SpdePopulated L d) R) (q₁ q₂ : MvPolynomial (L × CanonWord d) R) :
    spdeEcTensorPair (P₁ ⊗ₜ[R] q₁) (P₂ ⊗ₜ[R] q₂) = spdeTreePair P₁ P₂ * spdePair q₁ q₂ := by
  rw [spdeEcTensorPair, TensorProduct.lift.tmul, LinearMap.mk₂_apply, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply]

/-- Symmetry of `spdeEcTensorPair`. -/
theorem spdeEcTensorPair_comm {L R : Type*} [CommSemiring R] {d : ℕ}
    (x y : MvPolynomial (SpdePopulated L d) R ⊗[R] MvPolynomial (L × CanonWord d) R) :
    spdeEcTensorPair x y = spdeEcTensorPair y x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ =>
    induction y using TensorProduct.inductionOn with
    | tmul _ _ => simp [spdeTreePair_comm, spdePair_comm]
    | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

end BaseZeroAndForests

end Papers.arxiv_2405_11314.Spde
