module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dror Chawin, Ishay Haviv, "Nearly
   Orthogonal Sets over Finite Fields", arXiv:2402.08274, https://arxiv.org/abs/2402.08274.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dror Chawin, Ishay Haviv,
"Nearly Orthogonal Sets over Finite Fields", arXiv:2402.08274 (v1),
https://arxiv.org/abs/2402.08274. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2402_08274/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2402_08274.BinarySubspaces
public import Papers.arxiv_2402_08274.TensorProducts

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# Nearly Orthogonal Sets over the Binary Field

This module formalizes the box-collection, double-counting, and main lower-bound arguments from
Section 3 (`\label{sec:F2}`, *Nearly Orthogonal Sets over the Binary Field*) of Dror Chawin and
Ishay Haviv, *Nearly Orthogonal Sets over Finite Fields* (`arXiv:2402.08274v1`), establishing
Theorem 1.1 and its transfer to any field of characteristic `2`. All proofs
use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_08274.nonSelfOrthogonalFinsetZModTwo`,
  `Papers.arxiv_2402_08274.card_nonSelfOrthogonalFinsetZModTwo`,
  `Papers.arxiv_2402_08274.card_finsetVecTensorPow_nonSelfOrthogonalFinsetZModTwo`: the set `V`
  of non-self-orthogonal vectors in `Fin t → ZMod 2` (`|V| = 2 ^ (t - 1)`) and its `m`-th tensor
  power `Q = V^{⊗ m}` (`|Q| = 2 ^ (m * (t - 1))`).
- `Papers.arxiv_2402_08274.boxCollection`,
  `Papers.arxiv_2402_08274.exists_box_collection_zmod_two`: the box collection `\calB`
  satisfying `|\calB| ≤ 2 ^ (m * t ^ 2)`,
  `|B| ≤ 2 ^ (m * ((t + 1) / 2))`, and covering every pairwise
  non-orthogonal subset `G ⊆ Q`.
- `Papers.arxiv_2402_08274.exists_seq_and_isNearlyOrthogonalFinset_of_box_bound`,
  `Papers.arxiv_2402_08274.mul_nearlyOrthogonalMaxCard_zmod_two_ge_of_exp_lt`: the
  probabilistic / double-counting sequence existence bound yielding a
  `k`-nearly orthogonal set `G ⊆ Q` with `n ≤ k * G.card`.
- `Papers.arxiv_2402_08274.exists_const_nearlyOrthogonalMaxCard_zmod_two_ge`,
  `Papers.arxiv_2402_08274.exists_const_nearlyOrthogonalMaxCard_char_two_ge`: Theorem 1.1 over
  `ZMod 2` and over any field `F` of characteristic `2` with a universal constant `δ > 0`.

## Source correspondence

Corresponds to `nearly.tex` (`arXiv:2402.08274v1`), Section 3:

- Equation (4): `nonSelfOrthogonalFinsetZModTwo`,
  `card_nonSelfOrthogonalFinsetZModTwo`, `card_finsetVecTensorPow_nonSelfOrthogonalFinsetZModTwo`.
- Equations (5)–(6): `boxCollection`,
  `card_boxCollection_le_pow_mul`, `card_le_pow_mul_of_mem_boxCollection`,
  `exists_mem_boxCollection_subset_of_forall_dotProduct_ne_zero`,
  `exists_box_collection_zmod_two`.
- Equation (7):
  `exists_seq_and_isNearlyOrthogonalFinset_of_box_bound`,
  `mul_nearlyOrthogonalMaxCard_zmod_two_ge_of_exp_lt`.
- Theorem 1.1:
  `exists_const_nearlyOrthogonalMaxCard_zmod_two_ge`,
  `exists_const_nearlyOrthogonalMaxCard_char_two_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08274

/-! ### 1. Tensor Power `Q = V^{⊗ m}`, Box Collection `\calB`, and Double Counting -/

section BoxesAndDoubleCounting

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact False.elim (hx rfl)
  · rfl

/-- The finset `V = {v ∈ Fin t → ZMod 2 | v ⬝ᵥ v = 1}` of all non-self-orthogonal vectors in
`Fin t → ZMod 2`. -/
def nonSelfOrthogonalFinsetZModTwo (t : ℕ) : Finset (Fin t → ZMod 2) :=
  Finset.univ.filter (fun v ↦ v ⬝ᵥ v = 1)

/-- Definitional unfolding of `nonSelfOrthogonalFinsetZModTwo`. -/
lemma nonSelfOrthogonalFinsetZModTwo_def (t : ℕ) :
    nonSelfOrthogonalFinsetZModTwo t = Finset.univ.filter (fun v ↦ v ⬝ᵥ v = 1) := by
  rfl

/-- Membership characterization for `nonSelfOrthogonalFinsetZModTwo`. -/
@[simp, grind =]
lemma mem_nonSelfOrthogonalFinsetZModTwo_iff {t : ℕ} {v : Fin t → ZMod 2} :
    v ∈ nonSelfOrthogonalFinsetZModTwo t ↔ v ⬝ᵥ v = 1 := by
  simp [nonSelfOrthogonalFinsetZModTwo]

/-- Over `ZMod 2`, a vector belongs to `nonSelfOrthogonalFinsetZModTwo t` if and only if it is
non-self-orthogonal (`IsNonSelfOrthogonalVec v`). -/
lemma mem_nonSelfOrthogonalFinsetZModTwo_iff_isNonSelfOrthogonalVec {t : ℕ}
    {v : Fin t → ZMod 2} :
    v ∈ nonSelfOrthogonalFinsetZModTwo t ↔ IsNonSelfOrthogonalVec v := by
  rw [mem_nonSelfOrthogonalFinsetZModTwo_iff, isNonSelfOrthogonalVec_iff]
  exact ⟨fun h h0 ↦ one_ne_zero (h.symm.trans h0), zmod_two_eq_one_of_ne_zero⟩

/-- Every nonzero vector `v : Fin t → ZMod 2` has first nonzero entry equal to `1`
(`IsFirstNonzeroOne v`). -/
theorem isFirstNonzeroOne_of_ne_zero_zmod_two {t : ℕ} {v : Fin t → ZMod 2} (hv : v ≠ 0) :
    IsFirstNonzeroOne v := by
  classical
  rw [isFirstNonzeroOne_iff]
  have hex : ∃ i : Fin t, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  refine ⟨Fin.find (fun i : Fin t ↦ v i ≠ 0) hex, ?_, ?_⟩
  · exact zmod_two_eq_one_of_ne_zero (Fin.find_spec (p := fun i : Fin t ↦ v i ≠ 0) hex)
  · intro i' hi'
    exact not_not.mp (Fin.find_min (p := fun i : Fin t ↦ v i ≠ 0) hex hi')

/-- Every vector in `nonSelfOrthogonalFinsetZModTwo t` satisfies `IsFirstNonzeroOne`. -/
theorem isFirstNonzeroOne_of_mem_nonSelfOrthogonalFinsetZModTwo {t : ℕ}
    {v : Fin t → ZMod 2} (hv : v ∈ nonSelfOrthogonalFinsetZModTwo t) :
    IsFirstNonzeroOne v :=
  isFirstNonzeroOne_of_ne_zero_zmod_two
    (mem_nonSelfOrthogonalFinsetZModTwo_iff_isNonSelfOrthogonalVec.mp hv).ne_zero

private lemma zmod_two_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private lemma dotProduct_self_zmod_two {t : ℕ} (v : Fin t → ZMod 2) :
    v ⬝ᵥ v = ∑ i : Fin t, v i := by
  simp only [dotProduct, zmod_two_mul_self]

/-- For `1 ≤ t`, the finset `V = nonSelfOrthogonalFinsetZModTwo t` of non-self-orthogonal vectors
in `Fin t → ZMod 2` has cardinality `2 ^ (t - 1)`. -/
theorem card_nonSelfOrthogonalFinsetZModTwo {t : ℕ} (ht : 1 ≤ t) :
    (nonSelfOrthogonalFinsetZModTwo t).card = 2 ^ (t - 1) := by
  classical
  let i₀ : Fin t := ⟨0, ht⟩
  let flip : (Fin t → ZMod 2) → (Fin t → ZMod 2) :=
    fun v ↦ Function.update v i₀ (v i₀ + 1)
  have hflip_invol : ∀ v : Fin t → ZMod 2, flip (flip v) = v := by
    intro v
    ext i
    by_cases hi : i = i₀
    · rw [hi]
      simp only [flip, Function.update_self, add_assoc]
      change v i₀ + (1 + 1 : ZMod 2) = v i₀
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [h11, add_zero]
    · simp [flip, hi]
  have hflip_inj : Function.Injective flip :=
    Function.LeftInverse.injective hflip_invol
  have hflip_dot : ∀ v : Fin t → ZMod 2, flip v ⬝ᵥ flip v = v ⬝ᵥ v + 1 := by
    intro v
    rw [dotProduct_self_zmod_two, dotProduct_self_zmod_two]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have herase : ∑ i ∈ Finset.univ.erase i₀, flip v i =
        ∑ i ∈ Finset.univ.erase i₀, v i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [flip, Finset.ne_of_mem_erase hi]
    rw [herase]
    simp only [flip, Function.update_self]
    ring
  have hcompl : (nonSelfOrthogonalFinsetZModTwo t)ᶜ =
      (nonSelfOrthogonalFinsetZModTwo t).map ⟨flip, hflip_inj⟩ := by
    ext v
    simp only [Finset.mem_compl, mem_nonSelfOrthogonalFinsetZModTwo_iff, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hv
      refine ⟨flip v, ?_, hflip_invol v⟩
      rw [hflip_dot]
      have hv0 : v ⬝ᵥ v = 0 := by
        by_contra hne0
        exact hv (zmod_two_eq_one_of_ne_zero hne0)
      rw [hv0, zero_add]
    · rintro ⟨u, hu, rfl⟩
      rw [hflip_dot, hu]
      decide
  have hsum := Finset.card_add_card_compl (nonSelfOrthogonalFinsetZModTwo t)
  rw [hcompl, Finset.card_map, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hsum
  have hpow : 2 ^ t = 2 ^ (t - 1) + 2 ^ (t - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ', two_mul]
  omega

/-- Every vector `w ∈ finsetVecTensorPow m (nonSelfOrthogonalFinsetZModTwo t)` satisfies
`w ⬝ᵥ w = 1`. -/
theorem dotProduct_self_eq_one_of_mem_finsetVecTensorPow_nonSelfOrthogonalFinsetZModTwo
    {m t : ℕ} {w : Fin (t ^ m) → ZMod 2}
    (hw : w ∈ finsetVecTensorPow m (nonSelfOrthogonalFinsetZModTwo t)) :
    w ⬝ᵥ w = 1 := by
  rw [mem_finsetVecTensorPow_iff] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  rw [dotProduct_piVecTensor]
  exact Finset.prod_eq_one fun j _ ↦ mem_nonSelfOrthogonalFinsetZModTwo_iff.mp (hv j)

/-- Every vector `w ∈ finsetVecTensorPow m (nonSelfOrthogonalFinsetZModTwo t)` is
non-self-orthogonal. -/
theorem isNonSelfOrthogonalVec_of_mem_finsetVecTensorPow_nonSelfOrthogonalFinsetZModTwo
    {m t : ℕ} {w : Fin (t ^ m) → ZMod 2}
    (hw : w ∈ finsetVecTensorPow m (nonSelfOrthogonalFinsetZModTwo t)) :
    IsNonSelfOrthogonalVec w := by
  rw [isNonSelfOrthogonalVec_iff,
    dotProduct_self_eq_one_of_mem_finsetVecTensorPow_nonSelfOrthogonalFinsetZModTwo hw]
  exact one_ne_zero

/-- For `1 ≤ t`, the `m`-th tensor power
`Q = finsetVecTensorPow m (nonSelfOrthogonalFinsetZModTwo t)` has cardinality
`Q.card = 2 ^ (m * (t - 1))`. -/
theorem card_finsetVecTensorPow_nonSelfOrthogonalFinsetZModTwo (m : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (finsetVecTensorPow m (nonSelfOrthogonalFinsetZModTwo t)).card = 2 ^ (m * (t - 1)) := by
  rw [card_finsetVecTensorPow_eq_pow m
      (fun _ hv ↦ isFirstNonzeroOne_of_mem_nonSelfOrthogonalFinsetZModTwo hv),
    card_nonSelfOrthogonalFinsetZModTwo ht, ← pow_mul, mul_comm]

/-- The collection of `m`-fold tensor boxes `{c 0 ⊗ ... ⊗ c (m - 1) | ∀ j, c j ∈ C}` formed from
a collection `C : Finset (Finset (Fin t → F))`. -/
noncomputable def boxCollection {F : Type*} [CommSemiring F] {t : ℕ} (m : ℕ)
    (C : Finset (Finset (Fin t → F))) : Finset (Finset (Fin (t ^ m) → F)) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin m ↦ C)).image finsetVecTensor

/-- Membership characterization for `boxCollection`. -/
@[simp, grind =]
lemma mem_boxCollection_iff {F : Type*} [CommSemiring F] {m t : ℕ}
    {C : Finset (Finset (Fin t → F))} {b : Finset (Fin (t ^ m) → F)} :
    b ∈ boxCollection m C ↔
      ∃ c : Fin m → Finset (Fin t → F), (∀ j, c j ∈ C) ∧ finsetVecTensor c = b := by
  classical
  simp [boxCollection]

/-- The number of boxes in `boxCollection m C` is at most `C.card ^ m`. -/
theorem card_boxCollection_le {F : Type*} [CommSemiring F] {t : ℕ} (m : ℕ)
    (C : Finset (Finset (Fin t → F))) :
    (boxCollection m C).card ≤ C.card ^ m := by
  classical
  calc (boxCollection m C).card
      ≤ (Fintype.piFinset (fun _ : Fin m ↦ C)).card := Finset.card_image_le
    _ = C.card ^ m := by simp [Fintype.card_piFinset]

/-- Exponential cardinality bound for `boxCollection`: if `C.card ≤ p ^ e`, then
`(boxCollection m C).card ≤ p ^ (m * e)`. -/
theorem card_boxCollection_le_pow_mul {F : Type*} [CommSemiring F] {t : ℕ} (m : ℕ)
    {C : Finset (Finset (Fin t → F))} {p e : ℕ} (hC : C.card ≤ p ^ e) :
    (boxCollection m C).card ≤ p ^ (m * e) := by
  calc (boxCollection m C).card ≤ C.card ^ m := card_boxCollection_le m C
    _ ≤ (p ^ e) ^ m := Nat.pow_le_pow_left hC m
    _ = p ^ (m * e) := by rw [← pow_mul, mul_comm]

/-- For any tuple of finsets `c : Fin m → Finset (Fin t → F)`, the tensor box `finsetVecTensor c`
has cardinality at most `∏ j : Fin m, (c j).card`. -/
theorem card_finsetVecTensor_le_prod {F : Type*} [CommSemiring F] {m t : ℕ}
    (c : Fin m → Finset (Fin t → F)) :
    (finsetVecTensor c).card ≤ ∏ j : Fin m, (c j).card := by
  classical
  have hsub : finsetVecTensor c ⊆ (Fintype.piFinset c).image piVecTensor := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_finsetVecTensor_iff.mp hw
    exact Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mpr hv)
  calc (finsetVecTensor c).card
      ≤ ((Fintype.piFinset c).image piVecTensor).card := Finset.card_le_card hsub
    _ ≤ (Fintype.piFinset c).card := Finset.card_image_le
    _ = ∏ j : Fin m, (c j).card := Fintype.card_piFinset c

/-- If every `a ∈ C` satisfies `a.card ≤ M`, then every box `b ∈ boxCollection m C` satisfies
`b.card ≤ M ^ m`. -/
theorem card_le_of_mem_boxCollection {F : Type*} [CommSemiring F] {m t : ℕ}
    {C : Finset (Finset (Fin t → F))} {M : ℕ} (hC : ∀ a ∈ C, a.card ≤ M)
    {b : Finset (Fin (t ^ m) → F)} (hb : b ∈ boxCollection m C) :
    b.card ≤ M ^ m := by
  rw [mem_boxCollection_iff] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  calc (finsetVecTensor c).card
      ≤ ∏ j : Fin m, (c j).card := card_finsetVecTensor_le_prod c
    _ ≤ ∏ _ : Fin m, M := Finset.prod_le_prod fun j _ ↦ hC (c j) (hc j)
    _ = M ^ m := by simp [Finset.prod_const]

/-- Exponential box-size bound: if every `a ∈ C` satisfies `a.card ≤ p ^ e`, then every box
`b ∈ boxCollection m C` satisfies `b.card ≤ p ^ (m * e)`. -/
theorem card_le_pow_mul_of_mem_boxCollection {F : Type*} [CommSemiring F] {m t : ℕ}
    {C : Finset (Finset (Fin t → F))} {p e : ℕ} (hC : ∀ a ∈ C, a.card ≤ p ^ e)
    {b : Finset (Fin (t ^ m) → F)} (hb : b ∈ boxCollection m C) :
    b.card ≤ p ^ (m * e) := by
  calc b.card ≤ (p ^ e) ^ m := card_le_of_mem_boxCollection hC hb
    _ = p ^ (m * e) := by rw [← pow_mul, mul_comm]

/-- Box-covering lemma: if `C` covers every pairwise non-orthogonal subset of `Fin t → F`, then
`boxCollection m C` covers every pairwise non-orthogonal subset
`G ⊆ finsetVecTensorPow m V`. -/
theorem exists_mem_boxCollection_subset_of_forall_dotProduct_ne_zero
    {F : Type*} [CommRing F] {m t : ℕ}
    {V : Finset (Fin t → F)} {C : Finset (Finset (Fin t → F))}
    (hcov : ∀ A : Finset (Fin t → F),
      (∀ v₁ ∈ A, ∀ v₂ ∈ A, v₁ ⬝ᵥ v₂ ≠ 0) → ∃ c ∈ C, A ⊆ c)
    {G : Finset (Fin (t ^ m) → F)} (hGQ : G ⊆ finsetVecTensorPow m V)
    (hG : ∀ u ∈ G, ∀ v ∈ G, u ⬝ᵥ v ≠ 0) :
    ∃ b ∈ boxCollection m C, G ⊆ b := by
  classical
  have hfac : ∀ w : G, ∃ v : Fin m → Fin t → F, (∀ j, v j ∈ V) ∧ piVecTensor v = w.1 :=
    fun w ↦ mem_finsetVecTensorPow_iff.mp (hGQ w.2)
  choose factor _hfactor_mem hfactor_eq using hfac
  let A : Fin m → Finset (Fin t → F) := fun j ↦ Finset.univ.image (fun w : G ↦ factor w j)
  have hA_nonorth : ∀ j : Fin m, ∀ v₁ ∈ A j, ∀ v₂ ∈ A j, v₁ ⬝ᵥ v₂ ≠ 0 := by
    intro j v₁ hv₁ v₂ hv₂
    obtain ⟨w₁, -, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨w₂, -, rfl⟩ := Finset.mem_image.mp hv₂
    have hne : w₁.1 ⬝ᵥ w₂.1 ≠ 0 := hG w₁.1 w₁.2 w₂.1 w₂.2
    rw [← hfactor_eq w₁, ← hfactor_eq w₂, dotProduct_piVecTensor] at hne
    intro h0
    exact hne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  choose c hc_mem hc_sub using fun j ↦ hcov (A j) (hA_nonorth j)
  refine ⟨finsetVecTensor c, mem_boxCollection_iff.mpr ⟨c, hc_mem, rfl⟩, ?_⟩
  intro w hw
  rw [mem_finsetVecTensor_iff]
  let wG : G := ⟨w, hw⟩
  refine ⟨factor wG, fun j ↦ hc_sub j ?_, hfactor_eq wG⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_univ wG)

/-- Binary-field box collection theorem: for all `m t : ℕ`, there exists a collection
`B : Finset (Finset (Fin (t ^ m) → ZMod 2))` of boxes such that `B.card ≤ 2 ^ (m * t ^ 2)`,
every `b ∈ B` satisfies `b.card ≤ 2 ^ (m * ((t + 1) / 2))`, and every pairwise non-orthogonal
subset `G ⊆ finsetVecTensorPow m (nonSelfOrthogonalFinsetZModTwo t)` is contained in some
`b ∈ B`. -/
theorem exists_box_collection_zmod_two (m t : ℕ) :
    ∃ B : Finset (Finset (Fin (t ^ m) → ZMod 2)),
      B.card ≤ 2 ^ (m * t ^ 2) ∧
      (∀ b ∈ B, b.card ≤ 2 ^ (m * ((t + 1) / 2))) ∧
      (∀ G : Finset (Fin (t ^ m) → ZMod 2),
        G ⊆ finsetVecTensorPow m (nonSelfOrthogonalFinsetZModTwo t) →
        (∀ u ∈ G, ∀ v ∈ G, u ⬝ᵥ v ≠ 0) →
        ∃ b ∈ B, G ⊆ b) := by
  obtain ⟨C, hCcard, hcmem, hcov⟩ := exists_subspace_collection_zmod_two t
  refine ⟨boxCollection m C,
    card_boxCollection_le_pow_mul m hCcard,
    fun _ hb ↦ card_le_pow_mul_of_mem_boxCollection hcmem hb,
    fun _ hGQ hG ↦ exists_mem_boxCollection_subset_of_forall_dotProduct_ne_zero hcov hGQ hG⟩

private lemma card_filter_forall_mem_le {α : Type*} [DecidableEq α] {n r : ℕ}
    (Q b : Finset α) {I : Finset (Fin n)} (hI : I.card = r) :
    ((Finset.univ : Finset (Fin n → Q)).filter (fun z ↦ ∀ i ∈ I, (z i).1 ∈ b)).card ≤
      b.card ^ r * Q.card ^ (n - r) := by
  classical
  let bQ : Finset Q := Finset.univ.filter (fun q : Q ↦ q.1 ∈ b)
  have hbQ_card : bQ.card ≤ b.card := by
    have hsub : bQ.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ b := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hq).2
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    exact Finset.card_le_card hsub
  let J : Finset (Fin n) := Iᶜ
  let e : (Fin n → Q) ≃ (↥I → Q) × (↥J → Q) :=
    { toFun := fun z ↦ (fun i ↦ z i.1, fun i ↦ z i.1)
      invFun := fun p i ↦
        if hi : i ∈ I then p.1 ⟨i, hi⟩ else p.2 ⟨i, Finset.mem_compl.mpr hi⟩
      left_inv := fun z ↦ by
        ext i
        dsimp only
        split_ifs <;> rfl
      right_inv := fun p ↦ by
        ext ⟨i, hi⟩
        · simp [hi]
        · simp [Finset.mem_compl.mp hi] }
  let S : Finset (Fin n → Q) :=
    (Finset.univ : Finset (Fin n → Q)).filter (fun z ↦ ∀ i ∈ I, (z i).1 ∈ b)
  let P : Finset ((↥I → Q) × (↥J → Q)) :=
    Fintype.piFinset (fun _ : ↥I ↦ bQ) ×ˢ (Finset.univ : Finset (↥J → Q))
  have hmap_sub : S.map e.toEmbedding ⊆ P := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hp
    have hz' := (Finset.mem_filter.mp hz).2
    rw [Finset.mem_product]
    refine ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, Finset.mem_univ _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz' i.1 i.2⟩
  have hcardP : P.card = bQ.card ^ r * Q.card ^ (n - r) := by
    have hcardJ : J.card = n - r := by
      simp [J, Finset.card_compl, hI]
    simp only [P, Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, hI, Fintype.card_fun, hcardJ]
  calc S.card = (S.map e.toEmbedding).card := (Finset.card_map _).symm
    _ ≤ P.card := Finset.card_le_card hmap_sub
    _ = bQ.card ^ r * Q.card ^ (n - r) := hcardP
    _ ≤ b.card ^ r * Q.card ^ (n - r) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbQ_card r)

/-- Probabilistic / double-counting existence lemma: let `Q : Finset (Fin D → F)` be a nonempty
finset of non-self-orthogonal vectors and `B : Finset (Finset (Fin D → F))` be a box collection
covering all pairwise non-orthogonal subsets of `Q` of size at most `M`. If
`B.card * n.choose (k + 1) * M ^ (k + 1) < Q.card ^ (k + 1)`, then there exists a sequence
`z : Fin n → Fin D → F` in `Q` whose every `(k + 1)`-element index subset contains an orthogonal
pair and whose image finset `G = Finset.univ.image z` satisfies `IsNearlyOrthogonalFinset k G`
and `n ≤ k * G.card`. -/
theorem exists_seq_and_isNearlyOrthogonalFinset_of_box_bound
    {F : Type*} [Semiring F] [DecidableEq F] {D n k M : ℕ}
    {Q : Finset (Fin D → F)} {B : Finset (Finset (Fin D → F))}
    (hQne : Q.Nonempty)
    (hQns : ∀ v ∈ Q, IsNonSelfOrthogonalVec v)
    (hBcard : ∀ b ∈ B, b.card ≤ M)
    (hBcov : ∀ G : Finset (Fin D → F), G ⊆ Q →
      (∀ u ∈ G, ∀ v ∈ G, u ⬝ᵥ v ≠ 0) → ∃ b ∈ B, G ⊆ b)
    (hlt : B.card * n.choose (k + 1) * M ^ (k + 1) < Q.card ^ (k + 1)) :
    ∃ z : Fin n → Fin D → F,
      (∀ i : Fin n, z i ∈ Q) ∧
      (∀ I : Finset (Fin n), I.card = k + 1 → ∃ i ∈ I, ∃ j ∈ I, z i ⬝ᵥ z j = 0) ∧
      IsNearlyOrthogonalFinset k (Finset.univ.image z) ∧
      n ≤ k * (Finset.univ.image z).card := by
  classical
  have hex_z : ∃ z : Fin n → Q,
      ∀ I : Finset (Fin n), I.card = k + 1 →
        ∃ i ∈ I, ∃ j ∈ I, (z i).1 ⬝ᵥ (z j).1 = 0 := by
    by_cases hkn : k + 1 ≤ n
    · let K : Finset (Finset (Fin n)) :=
        (Finset.univ : Finset (Fin n)).powersetCard (k + 1)
      let badFor (b : Finset (Fin D → F)) (I : Finset (Fin n)) : Finset (Fin n → Q) :=
        (Finset.univ : Finset (Fin n → Q)).filter (fun z ↦ ∀ i ∈ I, (z i).1 ∈ b)
      let bad : Finset (Fin n → Q) :=
        B.biUnion (fun b ↦ K.biUnion (fun I ↦ badFor b I))
      have hbad_le : bad.card ≤
          B.card * n.choose (k + 1) * M ^ (k + 1) * Q.card ^ (n - (k + 1)) := by
        calc bad.card
            ≤ ∑ b ∈ B, (K.biUnion (fun I ↦ badFor b I)).card := Finset.card_biUnion_le
          _ ≤ ∑ b ∈ B, ∑ I ∈ K, (badFor b I).card :=
              Finset.sum_le_sum fun b _ ↦ Finset.card_biUnion_le
          _ ≤ ∑ _b ∈ B, ∑ _I ∈ K, (M ^ (k + 1) * Q.card ^ (n - (k + 1))) := by
              refine Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun I hI ↦ ?_
              have hIcard : I.card = k + 1 := (Finset.mem_powersetCard.mp hI).2
              exact (card_filter_forall_mem_le Q b hIcard).trans
                (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hBcard b hb) (k + 1)))
          _ = B.card * n.choose (k + 1) * M ^ (k + 1) * Q.card ^ (n - (k + 1)) := by
              simp only [Finset.sum_const, K, Finset.card_powersetCard, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul]
              ring
      have hQpos : 0 < Q.card ^ (n - (k + 1)) :=
        Nat.pow_pos (Finset.card_pos.mpr hQne)
      have hbad_lt : bad.card < (Finset.univ : Finset (Fin n → Q)).card := by
        calc bad.card
            ≤ B.card * n.choose (k + 1) * M ^ (k + 1) * Q.card ^ (n - (k + 1)) := hbad_le
          _ < Q.card ^ (k + 1) * Q.card ^ (n - (k + 1)) :=
              Nat.mul_lt_mul_of_pos_right hlt hQpos
          _ = Q.card ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
          _ = (Finset.univ : Finset (Fin n → Q)).card := by simp
      obtain ⟨z, -, hz_not_bad⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card hbad_lt
      refine ⟨z, fun I hIcard ↦ ?_⟩
      by_contra hno
      push Not at hno
      let GI : Finset (Fin D → F) := I.image (fun i ↦ (z i).1)
      have hGI_sub : GI ⊆ Q := by
        intro v hv
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
        exact (z i).2
      have hGI_nonorth : ∀ u ∈ GI, ∀ v ∈ GI, u ⬝ᵥ v ≠ 0 := by
        intro u hu v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        exact hno i hi j hj
      obtain ⟨b, hbB, hGI_b⟩ := hBcov GI hGI_sub hGI_nonorth
      apply hz_not_bad
      simp only [bad, badFor, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨b, hbB, I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIcard⟩, ?_⟩
      intro i hi
      exact hGI_b (Finset.mem_image_of_mem _ hi)
    · have : Nonempty Q := hQne.to_subtype
      refine ⟨fun _ ↦ Classical.arbitrary Q, fun I hIcard ↦ ?_⟩
      have hle : I.card ≤ n := by
        simpa using Finset.card_le_univ I
      omega
  obtain ⟨zQ, hzQ⟩ := hex_z
  let z : Fin n → Fin D → F := fun i ↦ (zQ i).1
  let G : Finset (Fin D → F) := Finset.univ.image z
  refine ⟨z, fun i ↦ (zQ i).2, hzQ, ?_, ?_⟩
  · rw [isNearlyOrthogonalFinset_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hQns (z i) (zQ i).2
    · intro S hS hScard
      have hpre : ∀ x : S, ∃ i : Fin n, z i = x.1 := fun x ↦ by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hS x.2)
        exact ⟨i, hi⟩
      choose idx hidx using hpre
      have hidx_inj : Function.Injective idx := by
        intro x y hxy
        apply Subtype.ext
        rw [← hidx x, ← hidx y, hxy]
      let I : Finset (Fin n) := (Finset.univ : Finset S).map ⟨idx, hidx_inj⟩
      have hIcard : I.card = k + 1 := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_coe, hScard]
      obtain ⟨i, hiI, j, hjI, hdot⟩ := hzQ I hIcard
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hiI
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hjI
      change z (idx x) ⬝ᵥ z (idx y) = 0 at hdot
      rw [hidx x, hidx y] at hdot
      refine ⟨x.1, x.2, y.1, y.2, ?_, hdot⟩
      intro hxy
      rw [hxy] at hdot
      obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp (hS y.2)
      rw [← hi₀] at hdot
      exact (isNonSelfOrthogonalVec_iff (z i₀)).mp (hQns (z i₀) (zQ i₀).2) hdot
  · have hfiber : ∀ x ∈ G,
        ((Finset.univ : Finset (Fin n)).filter (fun i ↦ z i = x)).card ≤ k := by
      intro x _hx
      by_contra hgt
      have hge : k + 1 ≤ ((Finset.univ : Finset (Fin n)).filter (fun i ↦ z i = x)).card :=
        Nat.succ_le_of_lt (lt_of_not_ge hgt)
      obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hge
      obtain ⟨i, hiI, j, hjI, hdot⟩ := hzQ I hIcard
      have hi_eq : z i = x := (Finset.mem_filter.mp (hIsub hiI)).2
      have hj_eq : z j = x := (Finset.mem_filter.mp (hIsub hjI)).2
      change z i ⬝ᵥ z j = 0 at hdot
      rw [hi_eq, hj_eq, ← hi_eq] at hdot
      exact (isNonSelfOrthogonalVec_iff (z i)).mp (hQns (z i) (zQ i).2) hdot
    have hcard_le :=
      Finset.card_le_mul_card_image (Finset.univ : Finset (Fin n)) k hfiber
    simpa [G] using hcard_le

private lemma choose_le_pow (n r : ℕ) : n.choose r ≤ n ^ r := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n r)

/-- Binary-field double-counting corollary: if `1 ≤ t`, `t ^ m ≤ d`, and
`2 ^ (m * t ^ 2) * n ^ (k + 1) * (2 ^ (m * ((t + 1) / 2))) ^ (k + 1) <`
`(2 ^ (m * (t - 1))) ^ (k + 1)`, then `n ≤ k * nearlyOrthogonalMaxCard (ZMod 2) d k`. -/
theorem mul_nearlyOrthogonalMaxCard_zmod_two_ge_of_exp_lt
    {m t n k d : ℕ} (ht : 1 ≤ t) (hd : t ^ m ≤ d)
    (hlt : 2 ^ (m * t ^ 2) * n ^ (k + 1) * (2 ^ (m * ((t + 1) / 2))) ^ (k + 1) <
      (2 ^ (m * (t - 1))) ^ (k + 1)) :
    n ≤ k * nearlyOrthogonalMaxCard (ZMod 2) d k := by
  let Q := finsetVecTensorPow m (nonSelfOrthogonalFinsetZModTwo t)
  have hQcard : Q.card = 2 ^ (m * (t - 1)) :=
    card_finsetVecTensorPow_nonSelfOrthogonalFinsetZModTwo m ht
  have hQne : Q.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : Q.card = 0 := by rw [hemp, Finset.card_empty]
    rw [hQcard] at h0
    exact Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide)) h0
  obtain ⟨B, hBcard, hBmem, hBcov⟩ := exists_box_collection_zmod_two m t
  have hlt' : B.card * n.choose (k + 1) * (2 ^ (m * ((t + 1) / 2))) ^ (k + 1) <
      Q.card ^ (k + 1) := by
    rw [hQcard]
    refine lt_of_le_of_lt ?_ hlt
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul hBcard (choose_le_pow n (k + 1)))
  obtain ⟨z, -, -, hG, hnle⟩ :=
    exists_seq_and_isNearlyOrthogonalFinset_of_box_bound hQne
      (fun _ hw ↦
        isNonSelfOrthogonalVec_of_mem_finsetVecTensorPow_nonSelfOrthogonalFinsetZModTwo hw)
      hBmem hBcov hlt'
  have hGmax : (Finset.univ.image z).card ≤ nearlyOrthogonalMaxCard (ZMod 2) d k :=
    (le_nearlyOrthogonalMaxCard_of_isNearlyOrthogonalFinset hG).trans
      (nearlyOrthogonalMaxCard_mono_left (ZMod 2) hd k)
  exact hnle.trans (Nat.mul_le_mul_left k hGmax)

end BoxesAndDoubleCounting

/-! ### 2. Theorem 1.1 and Characteristic-2 Transfer -/

section MainTheoremF2

private lemma exp_ineq_for_large_k {k m : ℕ} (hk : 640 ≤ k) (hm : 1 ≤ m) :
    let t := k / 8
    let n := 2 ^ (m * (t / 4))
    2 ^ (m * t ^ 2) * n ^ (k + 1) * (2 ^ (m * ((t + 1) / 2))) ^ (k + 1) <
      (2 ^ (m * (t - 1))) ^ (k + 1) := by
  intro t n
  have hlhs : 2 ^ (m * t ^ 2) * n ^ (k + 1) * (2 ^ (m * ((t + 1) / 2))) ^ (k + 1) =
      2 ^ (m * (t ^ 2 + (k + 1) * (t / 4 + (t + 1) / 2))) := by
    dsimp only [n]
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  have hrhs : (2 ^ (m * (t - 1))) ^ (k + 1) = 2 ^ (m * ((k + 1) * (t - 1))) := by
    rw [← pow_mul]
    congr 1
    ring
  rw [hlhs, hrhs]
  refine Nat.pow_lt_pow_right (by decide) ?_
  refine Nat.mul_lt_mul_of_pos_left ?_ hm
  have ht80 : 80 ≤ t := by omega
  have htk : 8 * t < k + 1 := by omega
  have hdiv : t / 4 + (t + 1) / 2 + (t / 8 + 1) ≤ t - 1 := by omega
  have ht_le : t ≤ 8 * (t / 8 + 1) := by omega
  have hstrict : t ^ 2 < (k + 1) * (t / 8 + 1) := by
    calc t ^ 2 = t * t := sq t
      _ ≤ t * (8 * (t / 8 + 1)) := Nat.mul_le_mul_left t ht_le
      _ = (8 * t) * (t / 8 + 1) := by ring
      _ < (k + 1) * (t / 8 + 1) :=
          Nat.mul_lt_mul_of_pos_right htk (by omega)
  have h2 : (k + 1) * (t / 8 + 1) + (k + 1) * (t / 4 + (t + 1) / 2) =
      (k + 1) * (t / 4 + (t + 1) / 2 + (t / 8 + 1)) := by ring
  have h3 : (k + 1) * (t / 4 + (t + 1) / 2 + (t / 8 + 1)) ≤ (k + 1) * (t - 1) :=
    Nat.mul_le_mul_left _ hdiv
  omega

private lemma le_two_pow_div_sixty_four {k : ℕ} (hk : 640 ≤ k) :
    k ≤ 2 ^ ((k / 8) / 8) := by
  let r := (k / 8) / 8
  have hr10 : 10 ≤ r := by omega
  have hkr : k ≤ 64 * r + 63 := by omega
  suffices hpow : ∀ n : ℕ, 10 ≤ n → 64 * n + 63 ≤ 2 ^ n from
    hkr.trans (hpow r hr10)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ']
    omega

private lemma two_pow_le_nearlyOrthogonalMaxCard_of_large_k {k d : ℕ}
    (hk : 640 ≤ k) (hkd : k ≤ d) :
    let t := k / 8
    let m := Nat.log t d
    2 ^ (m * (t / 8)) ≤ nearlyOrthogonalMaxCard (ZMod 2) d k := by
  intro t m
  have ht1 : 1 ≤ t := by omega
  have htd : t ≤ d := by omega
  have hm1 : 1 ≤ m :=
    Nat.le_log_of_pow_le (by omega) (by simpa using htd)
  have htm_le : t ^ m ≤ d := Nat.pow_log_le_self t (by omega)
  have hkn : k * 2 ^ (m * (t / 8)) ≤ k * nearlyOrthogonalMaxCard (ZMod 2) d k := by
    have hexp := exp_ineq_for_large_k hk hm1
    have hmul := mul_nearlyOrthogonalMaxCard_zmod_two_ge_of_exp_lt ht1 htm_le hexp
    have hk_pow : k ≤ 2 ^ (m * (t / 8)) := by
      calc k ≤ 2 ^ (t / 8) := le_two_pow_div_sixty_four hk
        _ ≤ 2 ^ (m * (t / 8)) :=
            Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hm1)
    have hadd_le : m * (t / 8) + m * (t / 8) ≤ m * (t / 4) := by
      have : t / 8 + t / 8 ≤ t / 4 := by omega
      nlinarith
    calc k * 2 ^ (m * (t / 8))
        ≤ 2 ^ (m * (t / 8)) * 2 ^ (m * (t / 8)) := Nat.mul_le_mul_right _ hk_pow
      _ = 2 ^ (m * (t / 8) + m * (t / 8)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (m * (t / 4)) := Nat.pow_le_pow_right (by decide) hadd_le
      _ ≤ k * nearlyOrthogonalMaxCard (ZMod 2) d k := hmul
  exact Nat.le_of_mul_le_mul_left hkn (by omega)

/-- Lower bound on the maximum cardinality of a `k`-nearly orthogonal set over `ZMod 2`: there
exists a constant `δ > 0` such that for all integers `d ≥ k ≥ 2`,
`(d : ℝ) ^ (δ * (k : ℝ) / Real.logb 2 (k : ℝ)) ≤ (nearlyOrthogonalMaxCard (ZMod 2) d k : ℝ)`. -/
theorem exists_const_nearlyOrthogonalMaxCard_zmod_two_ge :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ k d : ℕ, 2 ≤ k → k ≤ d →
        (d : ℝ) ^ (δ * (k : ℝ) / Real.logb 2 (k : ℝ)) ≤
          (nearlyOrthogonalMaxCard (ZMod 2) d k : ℝ) := by
  refine ⟨1 / 2048, by norm_num, fun k d hk hkd ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge_two : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by
    have : 1 ≤ d := by omega
    exact_mod_cast this
  have hlog_ge_one : 1 ≤ Real.logb 2 (k : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (k : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) hk_ge_two
  have hlog_pos : 0 < Real.logb 2 (k : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge_one
  by_cases hlarge : 640 ≤ k
  · let t := k / 8
    let m := Nat.log t d
    have ht1 : 1 < t := by omega
    have htd : t ≤ d := by omega
    have hm1 : 1 ≤ m :=
      Nat.le_log_of_pow_le ht1 (by simpa using htd)
    have hd_lt : d < t ^ (m + 1) := Nat.lt_pow_succ_log_self ht1 d
    have hd_le_pow : d ≤ k ^ (2 * m) := by
      calc d ≤ t ^ (m + 1) := hd_lt.le
        _ ≤ t ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ k ^ (2 * m) := Nat.pow_le_pow_left (Nat.div_le_self k 8) (2 * m)
    have hd_le_rpow : (d : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (k : ℝ) * (2 * (m : ℝ))) := by
      have hdR : (d : ℝ) ≤ ((k ^ (2 * m) : ℕ) : ℝ) := by exact_mod_cast hd_le_pow
      rw [Nat.cast_pow, ← Real.rpow_natCast] at hdR
      have hk_eq : (k : ℝ) = (2 : ℝ) ^ Real.logb 2 (k : ℝ) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hk_pos).symm
      calc (d : ℝ) ≤ (k : ℝ) ^ ((2 * m : ℕ) : ℝ) := hdR
        _ = ((2 : ℝ) ^ Real.logb 2 (k : ℝ)) ^ ((2 * m : ℕ) : ℝ) := by rw [← hk_eq]
        _ = (2 : ℝ) ^ (Real.logb 2 (k : ℝ) * (2 * (m : ℝ))) := by
            rw [← Real.rpow_mul (by norm_num)]
            push_cast
            ring_nf
    have hexp_nonneg : 0 ≤ (1 / 2048 : ℝ) * (k : ℝ) / Real.logb 2 (k : ℝ) := by positivity
    have hstep1 :
        (d : ℝ) ^ ((1 / 2048 : ℝ) * (k : ℝ) / Real.logb 2 (k : ℝ)) ≤
          (2 : ℝ) ^ ((m : ℝ) * (k : ℝ) / 1024) := by
      calc (d : ℝ) ^ ((1 / 2048 : ℝ) * (k : ℝ) / Real.logb 2 (k : ℝ))
          ≤ ((2 : ℝ) ^ (Real.logb 2 (k : ℝ) * (2 * (m : ℝ)))) ^
              ((1 / 2048 : ℝ) * (k : ℝ) / Real.logb 2 (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hd_le_rpow hexp_nonneg
        _ = (2 : ℝ) ^ ((m : ℝ) * (k : ℝ) / 1024) := by
            rw [← Real.rpow_mul (by norm_num)]
            congr 1
            have hne : Real.logb 2 (k : ℝ) ≠ 0 := ne_of_gt hlog_pos
            field_simp [hne]
            ring
    have hstep2 :
        (2 : ℝ) ^ ((m : ℝ) * (k : ℝ) / 1024) ≤ (2 : ℝ) ^ ((m * (t / 8) : ℕ) : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hkt : k ≤ 128 * (t / 8) := by omega
      have hktR : (k : ℝ) ≤ 128 * ((t / 8 : ℕ) : ℝ) := by exact_mod_cast hkt
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
      push_cast
      nlinarith
    have hstep3 :
        (2 : ℝ) ^ ((m * (t / 8) : ℕ) : ℝ) ≤ (nearlyOrthogonalMaxCard (ZMod 2) d k : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast two_pow_le_nearlyOrthogonalMaxCard_of_large_k hlarge hkd
    exact hstep1.trans (hstep2.trans hstep3)
  · have hk_lt : (k : ℝ) < 640 := by
      have : k < 640 := lt_of_not_ge hlarge
      exact_mod_cast this
    have hexp_le_one : (1 / 2048 : ℝ) * (k : ℝ) / Real.logb 2 (k : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hlog_pos]
      linarith
    have hd_le_max : d ≤ nearlyOrthogonalMaxCard (ZMod 2) d k := by
      calc d = nearlyOrthogonalMaxCard (ZMod 2) d 1 :=
          (nearlyOrthogonalMaxCard_one (ZMod 2) d).symm
        _ ≤ nearlyOrthogonalMaxCard (ZMod 2) d k :=
          nearlyOrthogonalMaxCard_mono_right (ZMod 2) d (by omega)
    calc (d : ℝ) ^ ((1 / 2048 : ℝ) * (k : ℝ) / Real.logb 2 (k : ℝ))
        ≤ (d : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd_ge_one hexp_le_one
      _ = (d : ℝ) := Real.rpow_one (d : ℝ)
      _ ≤ (nearlyOrthogonalMaxCard (ZMod 2) d k : ℝ) := by exact_mod_cast hd_le_max

/-- Transfer of the binary-field lower bound to every field `F` of characteristic `2` with a
universal constant `δ > 0`: for all fields `F` of characteristic `2` and all integers `d ≥ k ≥ 2`,
`(d : ℝ) ^ (δ * (k : ℝ) / Real.logb 2 (k : ℝ)) ≤ (nearlyOrthogonalMaxCard F d k : ℝ)`. -/
theorem exists_const_nearlyOrthogonalMaxCard_char_two_ge :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (F : Type*) [Field F] [CharP F 2] (k d : ℕ), 2 ≤ k → k ≤ d →
        (d : ℝ) ^ (δ * (k : ℝ) / Real.logb 2 (k : ℝ)) ≤
          (nearlyOrthogonalMaxCard F d k : ℝ) := by
  obtain ⟨δ, hδ, hbound⟩ := exists_const_nearlyOrthogonalMaxCard_zmod_two_ge
  refine ⟨δ, hδ, fun F _ _ k d hk hkd ↦ (hbound k d hk hkd).trans ?_⟩
  exact_mod_cast nearlyOrthogonalMaxCard_zmod_le_of_charP F d k

end MainTheoremF2

end Papers.arxiv_2402_08274
