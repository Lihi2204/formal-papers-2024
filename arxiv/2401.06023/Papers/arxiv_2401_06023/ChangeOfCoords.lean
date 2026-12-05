/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hoon Hong and Ezra Nance, "Almost Bijective Parametrization of 3 x 3 Copositive Matrices",
arXiv:2401.06023v1 (2024-01-11), https://arxiv.org/abs/2401.06023. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06023.Maps

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Desingularizing Change of Coordinates on the Simplex (Lemma 6)

Characterization of the standard $2$-simplex $\Delta_3$, the pairwise-sum simplex
$\mathrm{conv}\{e_1+e_2, e_1+e_3, e_2+e_3\}$ and their intrinsic interiors, together with the
bijectivity of the change-of-coordinates map $\psi$ from Section 4 of Hoon Hong and Ezra Nance,
*Almost Bijective Parametrization of $3 \times 3$ Copositive Matrices* (`arXiv:2401.06023v1`,
2024-01-11):

* Intrinsic interior characterization of `stdSimplex3` (`mem_intrinsicInterior_stdSimplex3_iff`)
  and `pairwiseSumSimplex3` (`mem_intrinsicInterior_pairwiseSumSimplex3_iff`) via
  `AffineIndependent.mem_intrinsicInterior_convexHull_iff`.
* Bijective linear map `pairwiseSumLinearEquiv` identifying `stdSimplex3` with
  `pairwiseSumSimplex3`.
* Lemma 6 (`coordChange3_bijective`): $\psi : \mathrm{int}(\Delta_3) \to
  \mathrm{int}(\mathrm{conv}\{e_1+e_2, e_1+e_3, e_2+e_3\})$ is bijective, proved via an exact
  order-monotone reduction to the product parameter $K = t_1 t_2 t_3$ and the Intermediate Value
  Theorem.
* Symmetric coordinate change `coordChange3Symm` and its bijectivity
  (`coordChange3Symm_bijective`).

## Main declarations

* `Papers.arxiv_2401_06023.stdSimplex3_eq_convexHull`,
  `Papers.arxiv_2401_06023.mem_intrinsicInterior_stdSimplex3_iff`.
* `Papers.arxiv_2401_06023.pairwiseSumLinearEquiv`,
  `Papers.arxiv_2401_06023.pairwiseSumSimplex3_eq_image`,
  `Papers.arxiv_2401_06023.mem_pairwiseSumSimplex3_iff`,
  `Papers.arxiv_2401_06023.mem_intrinsicInterior_pairwiseSumSimplex3_iff`,
  `Papers.arxiv_2401_06023.pos_of_mem_intrinsicInterior_pairwiseSumSimplex3`.
* `Papers.arxiv_2401_06023.coordChange3_mem_intrinsicInterior`,
  `Papers.arxiv_2401_06023.coordChange3_injOn`,
  `Papers.arxiv_2401_06023.coordChange3_surjOn`,
  `Papers.arxiv_2401_06023.coordChange3_bijective`.
* `Papers.arxiv_2401_06023.coordChange3Symm`,
  `Papers.arxiv_2401_06023.coordChange3Symm_mem_intrinsicInterior`,
  `Papers.arxiv_2401_06023.coordChange3Symm_injOn`,
  `Papers.arxiv_2401_06023.coordChange3Symm_surjOn`,
  `Papers.arxiv_2401_06023.coordChange3Symm_bijective`.

## Source correspondence

Read against `paper.tex` (`arXiv:2401.06023v1`, 2024-01-11):

* Section 3 (`paper.tex:453-455`): `pairwiseSumLinearEquiv`,
  `mem_intrinsicInterior_stdSimplex3_iff`, `mem_intrinsicInterior_pairwiseSumSimplex3_iff`.
* Section 4, Lemma 6 (`paper.tex:577-632`): `coordChange3_bijective`, `coordChange3Symm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06023

/-! ### Simplex characterizations -/

/-- `stdSimplex3` equals the convex hull of the three standard basis vectors in `Fin 3 → ℝ`. -/
theorem stdSimplex3_eq_convexHull :
    stdSimplex3 = convexHull ℝ (Set.range fun i : Fin 3 ↦ Pi.single i (1 : ℝ)) := by
  ext x
  have hImg : (Set.range fun i : Fin 3 ↦ Pi.single i (1 : ℝ)) =
      (fun i : Fin 3 ↦ Pi.single i (1 : ℝ)) '' (Set.univ : Set (Fin 3)) := by
    simp
  rw [hImg, TauCeti.mem_convexHull_pi_single_iff, mem_stdSimplex3_iff]
  simp

private lemma affineIndependent_piSingle3 :
    AffineIndependent ℝ (fun i : Fin 3 ↦ Pi.single i (1 : ℝ)) := by
  have hli : LinearIndependent ℝ (fun i : Fin 3 ↦ Pi.single i (1 : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji.symm])
      (fun hi_mem ↦ absurd (Finset.mem_univ i) hi_mem)] at hi
    simpa using hi
  exact hli.affineIndependent

/-- Intrinsic interior of `stdSimplex3`: positive coordinates summing to `1`. -/
theorem mem_intrinsicInterior_stdSimplex3_iff {t : Fin 3 → ℝ} :
    t ∈ intrinsicInterior ℝ stdSimplex3 ↔ (∀ i, 0 < t i) ∧ ∑ i, t i = 1 := by
  rw [stdSimplex3_eq_convexHull, affineIndependent_piSingle3.mem_intrinsicInterior_convexHull_iff]
  constructor
  · rintro ⟨w, hw_pos, hw_sum, rfl⟩
    have heq : Finset.univ.affineCombination ℝ (fun i : Fin 3 ↦ Pi.single i (1 : ℝ)) w = w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji.symm])
        (fun hmem ↦ absurd (Finset.mem_univ i) hmem)]
      simp
    rw [heq]
    exact ⟨hw_pos, hw_sum⟩
  · rintro ⟨ht_pos, ht_sum⟩
    refine ⟨t, ht_pos, ht_sum, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ ht_sum]
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji.symm])
      (fun hmem ↦ absurd (Finset.mem_univ i) hmem)]
    simp

/-- Invertible linear map `g(t₀, t₁, t₂) = (t₁ + t₂, t₀ + t₂, t₀ + t₁)` identifying `stdSimplex3`
with `pairwiseSumSimplex3`. -/
noncomputable def pairwiseSumLinearEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := simplexToPairwiseLinear
  invFun p := fun i ↦ match i with
    | 0 => (-p 0 + p 1 + p 2) / 2
    | 1 => (p 0 - p 1 + p 2) / 2
    | 2 => (p 0 + p 1 - p 2) / 2
  map_add' t r := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c t := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv t := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv p := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Definitional formula for the underlying function of `pairwiseSumLinearEquiv`. -/
theorem pairwiseSumLinearEquiv_def :
    (pairwiseSumLinearEquiv : (Fin 3 → ℝ) → (Fin 3 → ℝ)) = simplexToPairwiseLinear := by rfl

/-- Evaluation of `pairwiseSumLinearEquiv` equals `simplexToPairwiseLinear`. -/
@[simp, grind =] theorem pairwiseSumLinearEquiv_apply (t : Fin 3 → ℝ) :
    pairwiseSumLinearEquiv t = simplexToPairwiseLinear t := by rfl

/-- Evaluation of `pairwiseSumLinearEquiv.symm`. -/
@[simp, grind =] theorem pairwiseSumLinearEquiv_symm_apply (p : Fin 3 → ℝ) (i : Fin 3) :
    pairwiseSumLinearEquiv.symm p i = match i with
      | 0 => (-p 0 + p 1 + p 2) / 2
      | 1 => (p 0 - p 1 + p 2) / 2
      | 2 => (p 0 + p 1 - p 2) / 2 := by rfl

/-- `pairwiseSumBasis` is the image of the standard basis under `pairwiseSumLinearEquiv`. -/
theorem pairwiseSumBasis_eq_equiv (i : Fin 3) :
    pairwiseSumBasis i = pairwiseSumLinearEquiv (Pi.single i (1 : ℝ)) := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [pairwiseSumBasis_apply, simplexToPairwiseLinear_def]

/-- `pairwiseSumSimplex3` is the image of `stdSimplex3` under `pairwiseSumLinearEquiv`. -/
theorem pairwiseSumSimplex3_eq_image :
    pairwiseSumSimplex3 = pairwiseSumLinearEquiv '' stdSimplex3 := by
  rw [pairwiseSumSimplex3_def, stdSimplex3_eq_convexHull,
    show (⇑pairwiseSumLinearEquiv : (Fin 3 → ℝ) → (Fin 3 → ℝ)) =
      ⇑pairwiseSumLinearEquiv.toLinearMap from rfl,
    LinearMap.image_convexHull]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
  exact exists_congr fun i ↦ by rw [pairwiseSumBasis_eq_equiv]; rfl

/-- Coordinate characterization of `pairwiseSumSimplex3`: `p i ≤ 1` for all `i` and
`∑ i, p i = 2`. -/
theorem mem_pairwiseSumSimplex3_iff {p : Fin 3 → ℝ} :
    p ∈ pairwiseSumSimplex3 ↔ (∀ i, p i ≤ 1) ∧ ∑ i, p i = 2 := by
  rw [pairwiseSumSimplex3_eq_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨ht_nn, ht_sum⟩ := mem_stdSimplex3_iff.1 ht
    rw [Fin.sum_univ_three] at ht_sum
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith [ht_nn 0, ht_nn 1, ht_nn 2]
    · simp [Fin.sum_univ_three]
      linarith
  · rintro ⟨hp_le, hp_sum⟩
    refine ⟨pairwiseSumLinearEquiv.symm p, mem_stdSimplex3_iff.2 ⟨fun i ↦ ?_, ?_⟩,
      pairwiseSumLinearEquiv.apply_symm_apply p⟩
    · rw [Fin.sum_univ_three] at hp_sum
      fin_cases i <;> simp <;> linarith [hp_le 0, hp_le 1, hp_le 2]
    · rw [Fin.sum_univ_three] at hp_sum ⊢
      simp
      linarith

/-- Intrinsic interior of `pairwiseSumSimplex3`: `p i < 1` for all `i` and `∑ i, p i = 2`. -/
theorem mem_intrinsicInterior_pairwiseSumSimplex3_iff {p : Fin 3 → ℝ} :
    p ∈ intrinsicInterior ℝ pairwiseSumSimplex3 ↔ (∀ i, p i < 1) ∧ ∑ i, p i = 2 := by
  let e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) :=
    pairwiseSumLinearEquiv.toContinuousLinearEquiv.toContinuousAffineEquiv
  have himg : pairwiseSumSimplex3 = e '' stdSimplex3 := pairwiseSumSimplex3_eq_image
  have hint : intrinsicInterior ℝ pairwiseSumSimplex3 = e '' intrinsicInterior ℝ stdSimplex3 := by
    rw [himg, e.intrinsicInterior_image]
  rw [hint]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨ht_pos, ht_sum⟩ := mem_intrinsicInterior_stdSimplex3_iff.1 ht
    rw [Fin.sum_univ_three] at ht_sum
    have he : e t = simplexToPairwiseLinear t := pairwiseSumLinearEquiv_apply t
    rw [he]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith [ht_pos 0, ht_pos 1, ht_pos 2]
    · simp [Fin.sum_univ_three]
      linarith
  · rintro ⟨hp_lt, hp_sum⟩
    refine ⟨pairwiseSumLinearEquiv.symm p,
      mem_intrinsicInterior_stdSimplex3_iff.2 ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · rw [Fin.sum_univ_three] at hp_sum
      fin_cases i <;> simp <;> linarith [hp_lt 0, hp_lt 1, hp_lt 2]
    · rw [Fin.sum_univ_three] at hp_sum ⊢
      simp
      linarith
    · exact pairwiseSumLinearEquiv.apply_symm_apply p

/-- Every coordinate of a point in `intrinsicInterior ℝ pairwiseSumSimplex3` is strictly
positive. -/
theorem pos_of_mem_intrinsicInterior_pairwiseSumSimplex3 {p : Fin 3 → ℝ}
    (hp : p ∈ intrinsicInterior ℝ pairwiseSumSimplex3) (i : Fin 3) : 0 < p i := by
  obtain ⟨hp_lt, hp_sum⟩ := mem_intrinsicInterior_pairwiseSumSimplex3_iff.1 hp
  rw [Fin.sum_univ_three] at hp_sum
  have h0 : 0 < p 0 := by linarith [hp_lt 1, hp_lt 2]
  have h1 : 0 < p 1 := by linarith [hp_lt 0, hp_lt 2]
  have h2 : 0 < p 2 := by linarith [hp_lt 0, hp_lt 1]
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### Symmetric change-of-coordinates and Lemma 6 (`paper.tex:587-632`) -/

/-- Symmetric coordinate-order variant of `coordChange3`, mapping `t` to
`(coordChange3 t 2, coordChange3 t 1, coordChange3 t 0)` so the `i`-th numerator carries `t i`. -/
noncomputable def coordChange3Symm (t : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i with
  | 0 => t 0 * (1 - t 1 * t 2) / ((1 - t 1) * (1 - t 2))
  | 1 => t 1 * (1 - t 0 * t 2) / ((1 - t 0) * (1 - t 2))
  | 2 => t 2 * (1 - t 0 * t 1) / ((1 - t 0) * (1 - t 1))

/-- Definitional formula for `coordChange3Symm`. -/
theorem coordChange3Symm_def (t : Fin 3 → ℝ) (i : Fin 3) :
    coordChange3Symm t i = match i with
    | 0 => t 0 * (1 - t 1 * t 2) / ((1 - t 1) * (1 - t 2))
    | 1 => t 1 * (1 - t 0 * t 2) / ((1 - t 0) * (1 - t 2))
    | 2 => t 2 * (1 - t 0 * t 1) / ((1 - t 0) * (1 - t 1)) := by rfl

/-- Component `0` of `coordChange3Symm`. -/
@[simp, grind =] theorem coordChange3Symm_zero (t : Fin 3 → ℝ) :
    coordChange3Symm t 0 = t 0 * (1 - t 1 * t 2) / ((1 - t 1) * (1 - t 2)) := by rfl

/-- Component `1` of `coordChange3Symm`. -/
@[simp, grind =] theorem coordChange3Symm_one (t : Fin 3 → ℝ) :
    coordChange3Symm t 1 = t 1 * (1 - t 0 * t 2) / ((1 - t 0) * (1 - t 2)) := by rfl

/-- Component `2` of `coordChange3Symm`. -/
@[simp, grind =] theorem coordChange3Symm_two (t : Fin 3 → ℝ) :
    coordChange3Symm t 2 = t 2 * (1 - t 0 * t 1) / ((1 - t 0) * (1 - t 1)) := by rfl

/-- Relation between `coordChange3` and `coordChange3Symm` via coordinate reversal `Fin.rev`. -/
theorem coordChange3_eq_coordChange3Symm_comp_rev (t : Fin 3 → ℝ) :
    coordChange3 t = coordChange3Symm (t ∘ Fin.rev) := by
  ext i
  fin_cases i <;> simp [coordChange3_zero, coordChange3_one, coordChange3_two, mul_comm]

private lemma denom_prod_eq_add_mul {a b c : ℝ} (hsum : a + b + c = 1) :
    (1 - b) * (1 - c) = a + b * c := by
  have hb : 1 - b = a + c := by linarith
  have hc : 1 - c = a + b := by linarith
  rw [hb, hc]
  linear_combination a * hsum

private lemma coordChange3Symm_formula {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = 1) :
    let K := a * b * c
    a * (1 - b * c) / ((1 - b) * (1 - c)) = (a ^ 2 - K * a) / (a ^ 2 + K) ∧
      (1 - b) * (1 - c) ≠ 0 ∧ a ^ 2 + K ≠ 0 := by
  have hb1 : b < 1 := by linarith
  have hc1 : c < 1 := by linarith
  have hden : (1 - b) * (1 - c) ≠ 0 := mul_ne_zero (sub_pos.2 hb1).ne' (sub_pos.2 hc1).ne'
  have hK : a * b * c > 0 := by positivity
  have hden2 : a ^ 2 + a * b * c ≠ 0 := by positivity
  refine ⟨?_, hden, hden2⟩
  rw [denom_prod_eq_add_mul hsum]
  have hne1 : a + b * c ≠ 0 := by positivity
  field_simp [hne1, hden2]

/-- Image of `coordChange3Symm` on $\mathrm{int}(\Delta_3)$ lies in
$\mathrm{int}(\mathrm{conv}\{e_1+e_2, e_1+e_3, e_2+e_3\})$. -/
theorem coordChange3Symm_mem_intrinsicInterior {t : Fin 3 → ℝ}
    (ht : t ∈ intrinsicInterior ℝ stdSimplex3) :
    coordChange3Symm t ∈ intrinsicInterior ℝ pairwiseSumSimplex3 := by
  obtain ⟨ht_pos, ht_sum⟩ := mem_intrinsicInterior_stdSimplex3_iff.1 ht
  rw [Fin.sum_univ_three] at ht_sum
  have h01 : t 0 < 1 := by linarith [ht_pos 1, ht_pos 2]
  have h11 : t 1 < 1 := by linarith [ht_pos 0, ht_pos 2]
  have h21 : t 2 < 1 := by linarith [ht_pos 0, ht_pos 1]
  have hd0 : 0 < (1 - t 1) * (1 - t 2) := mul_pos (sub_pos.2 h11) (sub_pos.2 h21)
  have hd1 : 0 < (1 - t 0) * (1 - t 2) := mul_pos (sub_pos.2 h01) (sub_pos.2 h21)
  have hd2 : 0 < (1 - t 0) * (1 - t 1) := mul_pos (sub_pos.2 h01) (sub_pos.2 h11)
  rw [mem_intrinsicInterior_pairwiseSumSimplex3_iff]
  have hp0 : coordChange3Symm t 0 < 1 := by
    rw [coordChange3Symm_zero, div_lt_one hd0]
    have hsub : (1 - t 1) * (1 - t 2) - t 0 * (1 - t 1 * t 2) = t 1 * t 2 * (1 + t 0) := by
      rw [show t 2 = 1 - t 0 - t 1 by linarith]; ring
    linarith [mul_pos (mul_pos (ht_pos 1) (ht_pos 2)) (add_pos zero_lt_one (ht_pos 0))]
  have hp1 : coordChange3Symm t 1 < 1 := by
    rw [coordChange3Symm_one, div_lt_one hd1]
    have hsub : (1 - t 0) * (1 - t 2) - t 1 * (1 - t 0 * t 2) = t 0 * t 2 * (1 + t 1) := by
      rw [show t 2 = 1 - t 0 - t 1 by linarith]; ring
    linarith [mul_pos (mul_pos (ht_pos 0) (ht_pos 2)) (add_pos zero_lt_one (ht_pos 1))]
  have hp2 : coordChange3Symm t 2 < 1 := by
    rw [coordChange3Symm_two, div_lt_one hd2]
    have hsub : (1 - t 0) * (1 - t 1) - t 2 * (1 - t 0 * t 1) = t 0 * t 1 * (1 + t 2) := by
      rw [show t 2 = 1 - t 0 - t 1 by linarith]; ring
    linarith [mul_pos (mul_pos (ht_pos 0) (ht_pos 1)) (add_pos zero_lt_one (ht_pos 2))]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hp0
    · exact hp1
    · exact hp2
  · rw [Fin.sum_univ_three]
    simp only [coordChange3Symm_zero, coordChange3Symm_one, coordChange3Symm_two]
    have h0ne : 1 - t 0 ≠ 0 := (sub_pos.2 h01).ne'
    have h1ne : 1 - t 1 ≠ 0 := (sub_pos.2 h11).ne'
    have h2ne : 1 - t 2 ≠ 0 := (sub_pos.2 h21).ne'
    field_simp [h0ne, h1ne, h2ne]
    rw [show t 2 = 1 - t 0 - t 1 by linarith]
    ring

private lemma quad_ratio_elim {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let K := a * b * c
    let q := (a ^ 2 - K * a) / (a ^ 2 + K)
    a ^ 2 * (1 - q) / (a + q) = K := by
  intro K q
  have hK : 0 < K := mul_pos (mul_pos ha hb) hc
  have hden : a ^ 2 + K ≠ 0 := by positivity
  have h1q : 1 - q = K * (a + 1) / (a ^ 2 + K) := by
    dsimp only [q]; field_simp [hden]; ring
  have haq : a + q = a ^ 2 * (a + 1) / (a ^ 2 + K) := by
    dsimp only [q]; field_simp [hden]; ring
  have ha1 : a + 1 ≠ 0 := by positivity
  rw [h1q, haq]
  field_simp [hden, ha.ne', ha1]

private lemma prod_param_eq_of_coordChange3Symm {t : Fin 3 → ℝ}
    (ht : t ∈ intrinsicInterior ℝ stdSimplex3) (i : Fin 3) :
    let p := coordChange3Symm t
    t i ^ 2 * (1 - p i) / (t i + p i) = t 0 * t 1 * t 2 := by
  obtain ⟨ht_pos, ht_sum⟩ := mem_intrinsicInterior_stdSimplex3_iff.1 ht
  rw [Fin.sum_univ_three] at ht_sum
  have h0 : t 0 ^ 2 * (1 - coordChange3Symm t 0) / (t 0 + coordChange3Symm t 0) =
      t 0 * t 1 * t 2 := by
    have ⟨hf, _, _⟩ := coordChange3Symm_formula (ht_pos 0) (ht_pos 1) (ht_pos 2) ht_sum
    have hp0 : coordChange3Symm t 0 =
        (t 0 ^ 2 - t 0 * t 1 * t 2 * t 0) / (t 0 ^ 2 + t 0 * t 1 * t 2) := by
      simpa [coordChange3Symm_zero] using hf
    rw [hp0]
    exact quad_ratio_elim (ht_pos 0) (ht_pos 1) (ht_pos 2)
  have h1 : t 1 ^ 2 * (1 - coordChange3Symm t 1) / (t 1 + coordChange3Symm t 1) =
      t 0 * t 1 * t 2 := by
    have hsum' : t 1 + t 0 + t 2 = 1 := by linarith
    have ⟨hf, _, _⟩ := coordChange3Symm_formula (ht_pos 1) (ht_pos 0) (ht_pos 2) hsum'
    have hp1 : coordChange3Symm t 1 =
        (t 1 ^ 2 - t 1 * t 0 * t 2 * t 1) / (t 1 ^ 2 + t 1 * t 0 * t 2) := by
      simpa [coordChange3Symm_one] using hf
    rw [hp1, quad_ratio_elim (ht_pos 1) (ht_pos 0) (ht_pos 2)]
    ring
  have h2 : t 2 ^ 2 * (1 - coordChange3Symm t 2) / (t 2 + coordChange3Symm t 2) =
      t 0 * t 1 * t 2 := by
    have hsum' : t 2 + t 0 + t 1 = 1 := by linarith
    have ⟨hf, _, _⟩ := coordChange3Symm_formula (ht_pos 2) (ht_pos 0) (ht_pos 1) hsum'
    have hp2 : coordChange3Symm t 2 =
        (t 2 ^ 2 - t 2 * t 0 * t 1 * t 2) / (t 2 ^ 2 + t 2 * t 0 * t 1) := by
      simpa [coordChange3Symm_two] using hf
    rw [hp2, quad_ratio_elim (ht_pos 2) (ht_pos 0) (ht_pos 1)]
    ring
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma strictMono_aux_g {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hlt : x₁ < x₂) :
    x₁ ^ 2 * (1 - q) / (x₁ + q) < x₂ ^ 2 * (1 - q) / (x₂ + q) := by
  have hd1 : 0 < x₁ + q := by linarith
  have hd2 : 0 < x₂ + q := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hdiff : x₂ ^ 2 * (1 - q) * (x₁ + q) - x₁ ^ 2 * (1 - q) * (x₂ + q) =
      (1 - q) * (x₂ - x₁) * (x₁ * x₂ + q * (x₁ + x₂)) := by ring
  nlinarith [mul_pos (mul_pos h1q (sub_pos.2 hlt))
    (by positivity : 0 < x₁ * x₂ + q * (x₁ + x₂))]

/-- Injectivity of `coordChange3Symm` on $\mathrm{int}(\Delta_3)$. -/
theorem coordChange3Symm_injOn :
    Set.InjOn coordChange3Symm (intrinsicInterior ℝ stdSimplex3) := by
  intro t ht r hr htr
  obtain ⟨ht_pos, ht_sum⟩ := mem_intrinsicInterior_stdSimplex3_iff.1 ht
  obtain ⟨hr_pos, hr_sum⟩ := mem_intrinsicInterior_stdSimplex3_iff.1 hr
  have hp_mem := coordChange3Symm_mem_intrinsicInterior ht
  have hp_pos := pos_of_mem_intrinsicInterior_pairwiseSumSimplex3 hp_mem
  have hp_lt := (mem_intrinsicInterior_pairwiseSumSimplex3_iff.1 hp_mem).1
  set Kt := t 0 * t 1 * t 2
  set Kr := r 0 * r 1 * r 2
  have hEq : ∀ i, t i ^ 2 * (1 - coordChange3Symm t i) / (t i + coordChange3Symm t i) = Kt :=
    fun i ↦ prod_param_eq_of_coordChange3Symm ht i
  have hEqr : ∀ i, r i ^ 2 * (1 - coordChange3Symm t i) / (r i + coordChange3Symm t i) = Kr :=
    fun i ↦ by rw [htr]; exact prod_param_eq_of_coordChange3Symm hr i
  have hK : Kt = Kr := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt_i : ∀ i, t i < r i := fun i ↦ by
        by_contra hge
        push Not at hge
        rcases hge.eq_or_lt with heq | hgt_i
        · have : Kt = Kr := by rw [← hEq i, ← hEqr i, heq]
          linarith
        · have hg := strictMono_aux_g (hp_pos i) (hp_lt i) (hr_pos i) (ht_pos i) hgt_i
          rw [hEq i, hEqr i] at hg
          linarith
      have hsum_lt : ∑ i, t i < ∑ i, r i :=
        Finset.sum_lt_sum (fun i _ ↦ (hlt_i i).le) ⟨0, Finset.mem_univ 0, hlt_i 0⟩
      linarith
    · have hlt_i : ∀ i, r i < t i := fun i ↦ by
        by_contra hge
        push Not at hge
        rcases hge.eq_or_lt with heq | hgt_i
        · have : Kt = Kr := by rw [← hEq i, ← hEqr i, heq]
          linarith
        · have hg := strictMono_aux_g (hp_pos i) (hp_lt i) (ht_pos i) (hr_pos i) hgt_i
          rw [hEq i, hEqr i] at hg
          linarith
      have hsum_lt : ∑ i, r i < ∑ i, t i :=
        Finset.sum_lt_sum (fun i _ ↦ (hlt_i i).le) ⟨0, Finset.mem_univ 0, hlt_i 0⟩
      linarith
  ext i
  by_contra hne_i
  rcases lt_or_gt_of_ne hne_i with hlt | hgt
  · have hg := strictMono_aux_g (hp_pos i) (hp_lt i) (ht_pos i) (hr_pos i) hlt
    rw [hEq i, hEqr i, hK] at hg
    exact lt_irrefl _ hg
  · have hg := strictMono_aux_g (hp_pos i) (hp_lt i) (hr_pos i) (ht_pos i) hgt
    rw [hEq i, hEqr i, hK] at hg
    exact lt_irrefl _ hg

private lemma quad_root_inv_formula {q K : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hK : 0 < K) :
    let x := (K + Real.sqrt (K ^ 2 + 4 * K * q * (1 - q))) / (2 * (1 - q))
    0 < x ∧ q = (x ^ 2 - K * x) / (x ^ 2 + K) := by
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hrad : 0 ≤ K ^ 2 + 4 * K * q * (1 - q) := by positivity
  let x := (K + Real.sqrt (K ^ 2 + 4 * K * q * (1 - q))) / (2 * (1 - q))
  have hx_pos : 0 < x :=
    div_pos (add_pos_of_pos_of_nonneg hK (Real.sqrt_nonneg _)) (by positivity)
  refine ⟨hx_pos, ?_⟩
  have hsq : Real.sqrt (K ^ 2 + 4 * K * q * (1 - q)) ^ 2 = K ^ 2 + 4 * K * q * (1 - q) :=
    Real.sq_sqrt hrad
  have hmul : 2 * (1 - q) * x = K + Real.sqrt (K ^ 2 + 4 * K * q * (1 - q)) :=
    mul_div_cancel₀ _ (by positivity)
  have h2 : (2 * (1 - q) * x - K) ^ 2 = K ^ 2 + 4 * K * q * (1 - q) := by
    rw [hmul, show K + Real.sqrt (K ^ 2 + 4 * K * q * (1 - q)) - K =
      Real.sqrt (K ^ 2 + 4 * K * q * (1 - q)) by ring, hsq]
  have hfac : 4 * (1 - q) * ((1 - q) * x ^ 2 - K * x - K * q) = 0 := by linarith
  have hquad : (1 - q) * x ^ 2 - K * x - K * q = 0 :=
    (mul_eq_zero.1 hfac).resolve_left (by positivity)
  have hden : x ^ 2 + K ≠ 0 := by positivity
  rw [eq_div_iff hden]
  linarith

/-- Surjectivity of `coordChange3Symm` onto
$\mathrm{int}(\mathrm{conv}\{e_1+e_2, e_1+e_3, e_2+e_3\})$. -/
theorem coordChange3Symm_surjOn :
    Set.SurjOn coordChange3Symm (intrinsicInterior ℝ stdSimplex3)
      (intrinsicInterior ℝ pairwiseSumSimplex3) := by
  intro p hp
  have hp_pos := pos_of_mem_intrinsicInterior_pairwiseSumSimplex3 hp
  have hp_lt := (mem_intrinsicInterior_pairwiseSumSimplex3_iff.1 hp).1
  have hp_sum := (mem_intrinsicInterior_pairwiseSumSimplex3_iff.1 hp).2
  let x : Fin 3 → ℝ → ℝ := fun i K ↦
    (K + Real.sqrt (K ^ 2 + 4 * K * p i * (1 - p i))) / (2 * (1 - p i))
  let S : ℝ → ℝ := fun K ↦ ∑ i : Fin 3, x i K
  have hS_cont : ContinuousOn S (Set.Icc 0 1) := by
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    refine (Continuous.continuousOn ?_).div_const _
    refine continuous_id.add (Real.continuous_sqrt.comp ?_)
    fun_prop
  have hS0 : S 0 = 0 := by
    simp [S, x]
  have hS1 : 1 ≤ S 1 := by
    have hxi : ∀ i, 1 ≤ x i 1 := fun i ↦ by
      have h1pi : 0 < 1 - p i := sub_pos.2 (hp_lt i)
      have hsq : 1 ≤ Real.sqrt (1 ^ 2 + 4 * 1 * p i * (1 - p i)) :=
        Real.one_le_sqrt.2 (by nlinarith [hp_pos i, h1pi])
      have h2pi : 2 * (1 - p i) ≤ 1 + Real.sqrt (1 ^ 2 + 4 * 1 * p i * (1 - p i)) := by
        linarith [hp_pos i]
      exact (one_le_div (by positivity)).2 h2pi
    calc (1 : ℝ) ≤ 3 := by norm_num
      _ = ∑ _i : Fin 3, (1 : ℝ) := by simp
      _ ≤ S 1 := Finset.sum_le_sum fun i _ ↦ hxi i
  obtain ⟨K, hKI, hSK⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hS_cont
    ⟨hS0.le.trans zero_le_one, hS1⟩
  have hK_pos : 0 < K := by
    rcases hKI.1.eq_or_lt with h0 | hpos
    · rw [← h0, hS0] at hSK
      norm_num at hSK
    · exact hpos
  let t : Fin 3 → ℝ := fun i ↦ x i K
  have ht_pos : ∀ i, 0 < t i := fun i ↦
    (quad_root_inv_formula (hp_pos i) (hp_lt i) hK_pos).1
  have hti_quad : ∀ i, p i = (t i ^ 2 - K * t i) / (t i ^ 2 + K) := fun i ↦
    (quad_root_inv_formula (hp_pos i) (hp_lt i) hK_pos).2
  have ht_sum : ∑ i, t i = 1 := hSK
  have ht_mem : t ∈ intrinsicInterior ℝ stdSimplex3 :=
    mem_intrinsicInterior_stdSimplex3_iff.2 ⟨ht_pos, ht_sum⟩
  set K' : ℝ := t 0 * t 1 * t 2
  have hK'_pos : 0 < K' := mul_pos (mul_pos (ht_pos 0) (ht_pos 1)) (ht_pos 2)
  have ht_sum3 : t 0 + t 1 + t 2 = 1 := by simpa [Fin.sum_univ_three] using ht_sum
  have hqt0 : coordChange3Symm t 0 = (t 0 ^ 2 - K' * t 0) / (t 0 ^ 2 + K') := by
    rw [coordChange3Symm_zero]
    exact (coordChange3Symm_formula (ht_pos 0) (ht_pos 1) (ht_pos 2) ht_sum3).1
  have hqt1 : coordChange3Symm t 1 = (t 1 ^ 2 - K' * t 1) / (t 1 ^ 2 + K') := by
    have hsum1 : t 1 + t 0 + t 2 = 1 := by linarith
    have hK'1 : t 1 * t 0 * t 2 = K' := by ring
    rw [coordChange3Symm_one,
      (coordChange3Symm_formula (ht_pos 1) (ht_pos 0) (ht_pos 2) hsum1).1, hK'1]
  have hqt2 : coordChange3Symm t 2 = (t 2 ^ 2 - K' * t 2) / (t 2 ^ 2 + K') := by
    have hsum2 : t 2 + t 0 + t 1 = 1 := by linarith
    have hK'2 : t 2 * t 0 * t 1 = K' := by ring
    rw [coordChange3Symm_two,
      (coordChange3Symm_formula (ht_pos 2) (ht_pos 0) (ht_pos 1) hsum2).1, hK'2]
  have hqt : ∀ i, coordChange3Symm t i = (t i ^ 2 - K' * t i) / (t i ^ 2 + K') := fun i ↦ by
    fin_cases i
    · exact hqt0
    · exact hqt1
    · exact hqt2
  have hqt_mem := coordChange3Symm_mem_intrinsicInterior ht_mem
  have hqt_sum : ∑ i, coordChange3Symm t i = 2 :=
    (mem_intrinsicInterior_pairwiseSumSimplex3_iff.1 hqt_mem).2
  have hdiff : ∀ i, p i - coordChange3Symm t i =
      (K' - K) * t i ^ 2 * (t i + 1) / ((t i ^ 2 + K) * (t i ^ 2 + K')) := fun i ↦ by
    rw [hti_quad i, hqt i]
    have h1 : t i ^ 2 + K ≠ 0 := by positivity
    have h2 : t i ^ 2 + K' ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  have hKK' : K = K' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos_i : ∀ i, coordChange3Symm t i < p i := fun i ↦ by
        rw [← sub_pos, hdiff i]
        have h1 : 0 < t i ^ 2 + K := by positivity
        have h2 : 0 < t i ^ 2 + K' := by positivity
        exact div_pos (mul_pos (mul_pos (sub_pos.2 hlt) (sq_pos_of_pos (ht_pos i)))
          (by linarith [ht_pos i])) (mul_pos h1 h2)
      have := Finset.sum_lt_sum (fun i _ ↦ (hpos_i i).le) ⟨0, Finset.mem_univ 0, hpos_i 0⟩
      linarith
    · have hpos_i : ∀ i, p i < coordChange3Symm t i := fun i ↦ by
        rw [← sub_pos, ← neg_sub, hdiff i]
        have h1 : 0 < t i ^ 2 + K := by positivity
        have h2 : 0 < t i ^ 2 + K' := by positivity
        have hneg : (K' - K) * t i ^ 2 * (t i + 1) / ((t i ^ 2 + K) * (t i ^ 2 + K')) < 0 :=
          div_neg_of_neg_of_pos
            (mul_neg_of_neg_of_pos
              (mul_neg_of_neg_of_pos (sub_neg.2 hgt) (sq_pos_of_pos (ht_pos i)))
              (by linarith [ht_pos i]))
            (mul_pos h1 h2)
        linarith
      have := Finset.sum_lt_sum (fun i _ ↦ (hpos_i i).le) ⟨0, Finset.mem_univ 0, hpos_i 0⟩
      linarith
  refine ⟨t, ht_mem, funext fun i ↦ ?_⟩
  rw [hqt i, hti_quad i, hKK']

/-- Bijectivity of `coordChange3Symm` from $\mathrm{int}(\Delta_3)$ onto
$\mathrm{int}(\mathrm{conv}\{e_1+e_2, e_1+e_3, e_2+e_3\})$. -/
theorem coordChange3Symm_bijective :
    Set.BijOn coordChange3Symm (intrinsicInterior ℝ stdSimplex3)
      (intrinsicInterior ℝ pairwiseSumSimplex3) :=
  ⟨fun _ ht ↦ coordChange3Symm_mem_intrinsicInterior ht, coordChange3Symm_injOn,
    coordChange3Symm_surjOn⟩

private lemma comp_rev_mem_intrinsicInterior_iff {t : Fin 3 → ℝ} :
    t ∘ Fin.rev ∈ intrinsicInterior ℝ stdSimplex3 ↔ t ∈ intrinsicInterior ℝ stdSimplex3 := by
  simp only [mem_intrinsicInterior_stdSimplex3_iff]
  have hr0 : Fin.rev (0 : Fin 3) = 2 := by decide
  have hr1 : Fin.rev (1 : Fin 3) = 1 := by decide
  have hr2 : Fin.rev (2 : Fin 3) = 0 := by decide
  constructor
  · rintro ⟨hp, hs⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · simpa only [Function.comp_apply, Fin.rev_rev] using hp (Fin.rev i)
    · rw [Fin.sum_univ_three] at hs ⊢
      simp only [Function.comp_apply, hr0, hr1, hr2] at hs
      linarith
  · rintro ⟨hp, hs⟩
    refine ⟨fun i ↦ hp (Fin.rev i), ?_⟩
    rw [Fin.sum_univ_three] at hs ⊢
    simp only [Function.comp_apply, hr0, hr1, hr2]
    linarith

/-- Image of `coordChange3` on $\mathrm{int}(\Delta_3)$ lies in
$\mathrm{int}(\mathrm{conv}\{e_1+e_2, e_1+e_3, e_2+e_3\})$. -/
theorem coordChange3_mem_intrinsicInterior {t : Fin 3 → ℝ}
    (ht : t ∈ intrinsicInterior ℝ stdSimplex3) :
    coordChange3 t ∈ intrinsicInterior ℝ pairwiseSumSimplex3 := by
  rw [coordChange3_eq_coordChange3Symm_comp_rev]
  exact coordChange3Symm_mem_intrinsicInterior (comp_rev_mem_intrinsicInterior_iff.2 ht)

/-- Injectivity of `coordChange3` on $\mathrm{int}(\Delta_3)$. -/
theorem coordChange3_injOn :
    Set.InjOn coordChange3 (intrinsicInterior ℝ stdSimplex3) := by
  intro t ht r hr htr
  simp only [coordChange3_eq_coordChange3Symm_comp_rev] at htr
  have hrev := coordChange3Symm_injOn
    (comp_rev_mem_intrinsicInterior_iff.2 ht)
    (comp_rev_mem_intrinsicInterior_iff.2 hr) htr
  ext i
  simpa using congrFun hrev (Fin.rev i)

/-- Surjectivity of `coordChange3` onto
$\mathrm{int}(\mathrm{conv}\{e_1+e_2, e_1+e_3, e_2+e_3\})$. -/
theorem coordChange3_surjOn :
    Set.SurjOn coordChange3 (intrinsicInterior ℝ stdSimplex3)
      (intrinsicInterior ℝ pairwiseSumSimplex3) := by
  intro p hp
  obtain ⟨u, hu, rfl⟩ := coordChange3Symm_surjOn hp
  refine ⟨u ∘ Fin.rev, comp_rev_mem_intrinsicInterior_iff.2 hu, ?_⟩
  rw [coordChange3_eq_coordChange3Symm_comp_rev]
  have hcomp : (u ∘ Fin.rev) ∘ Fin.rev = u := by
    ext i; simp
  rw [hcomp]

/-- The change-of-coordinates map
$\psi : \mathrm{int}(\Delta_3) \to \mathrm{int}(\mathrm{conv}\{e_1+e_2, e_1+e_3, e_2+e_3\})$
is bijective. -/
theorem coordChange3_bijective :
    Set.BijOn coordChange3 (intrinsicInterior ℝ stdSimplex3)
      (intrinsicInterior ℝ pairwiseSumSimplex3) :=
  ⟨fun _ ht ↦ coordChange3_mem_intrinsicInterior ht, coordChange3_injOn, coordChange3_surjOn⟩

end Papers.arxiv_2401_06023
