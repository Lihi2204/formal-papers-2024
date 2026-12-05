module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michail Fasoulakis, Konstantinos Varsos,
   Apostolos Traganitis, "Revisit the Arimoto-Blahut algorithm: New Analysis with
   Approximation", arXiv:2407.06013 (v1), https://arxiv.org/abs/2407.06013v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06013.FisherContraction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Jacobian Contraction of the Arimoto–Blahut Operator when Type II is Empty

Weighted Fisher-plus-inactive norm `weightedNorm`, one-step Jacobian contraction on the full
simplex tangent space `{h : X → ℝ | ∑ x, h x = 0}` (`weightedNorm_jacobian_le`), and the MVT
local geometric `ℓ₁` and `abError` contraction theorem (`local_l1_contraction_of_typeII_empty`)
when `optimalInputSet W = {p_star}` and `channelTypeIISet W p_star = ∅`:

- `sSum`, `uProj`, `weightedNorm`: Type-I projection and weighted norm splitting active and
  inactive coordinates.
- `weightedNorm_jacobian_le`: strict contraction factor `θ₁ ∈ [0, 1)` of `jacobianLM W p_star`
  on `{h | ∑ x, h x = 0}`.
- `local_l1_contraction_of_typeII_empty`: local exponential `ℓ₁` and `abError` convergence in a
  `pmfL1Dist` neighborhood of `p_star`.

## Source correspondence

In `main.tex`:
- Section `\label{sec:approximate Arimoto Blahut}` (`main.tex:163-185`): analytical machinery
  underlying Theorem `\ref{thm:Unique solution in interior}` and Theorem
  `\ref{thm:Nakagawa2020 m_II empty}`.

## Formalization notes

None in this module (see `Papers/arxiv_2407_06013/README.md`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2407_06013

/-! ### Type-I projection and weighted-norm contraction -/

section WeightedNormContraction

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Sum of inactive coordinates `∑_{x : p_star x = 0} h x`. -/
def sSum (p_star : PMF X) (h : X → ℝ) : ℝ := ∑ x : X, if p_star x = 0 then h x else 0

/-- Definitional unfolding of `sSum`. -/
lemma sSum_def (p_star : PMF X) (h : X → ℝ) :
    sSum p_star h = ∑ x : X, if p_star x = 0 then h x else 0 := by rfl

/-- Projection `uProj p_star h` onto the Type-I tangent subspace `T_I`. -/
def uProj (p_star : PMF X) (h : X → ℝ) (x : X) : ℝ :=
  if p_star x = 0 then 0 else h x + sSum p_star h * (p_star x).toReal

/-- Definitional unfolding of `uProj`. -/
lemma uProj_def (p_star : PMF X) (h : X → ℝ) (x : X) :
    uProj p_star h x = if p_star x = 0 then 0 else h x + sSum p_star h * (p_star x).toReal := by
  rfl

/-- Weighted norm `fisherNorm p_star (uProj p_star h) + M * ∑_{x : p_star x = 0} |h x|`. -/
def weightedNorm (p_star : PMF X) (M : ℝ) (h : X → ℝ) : ℝ :=
  fisherNorm p_star (uProj p_star h) + M * ∑ x : X, if p_star x = 0 then |h x| else 0

/-- Definitional unfolding of `weightedNorm`. -/
lemma weightedNorm_def (p_star : PMF X) (M : ℝ) (h : X → ℝ) :
    weightedNorm p_star M h =
      fisherNorm p_star (uProj p_star h) +
        M * ∑ x : X, if p_star x = 0 then |h x| else 0 := by rfl

/-- Nonnegativity of `weightedNorm` for `0 ≤ M`. -/
theorem weightedNorm_nonneg (p_star : PMF X) {M : ℝ} (hM : 0 ≤ M) (h : X → ℝ) :
    0 ≤ weightedNorm p_star M h := by
  rw [weightedNorm_def]
  exact add_nonneg (fisherNorm_nonneg _ _) (mul_nonneg hM
    (Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact abs_nonneg _; exact le_rfl]))

private lemma uProj_zero {p_star : PMF X} (h : X → ℝ) {x : X} (hx : p_star x = 0) :
    uProj p_star h x = 0 := by simp [uProj_def, hx]

private lemma uProj_sum {p_star : PMF X} {h : X → ℝ} (hh : ∑ x : X, h x = 0) :
    ∑ x : X, uProj p_star h x = 0 := by
  have hp_sum : (∑ x : X, if p_star x = 0 then 0 else (p_star x).toReal) = 1 := by
    rw [← p_star.sum_toReal_eq_one]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs with hx <;> simp [hx]
  have h1 : (∑ x : X, uProj p_star h x) =
      (∑ x : X, if p_star x = 0 then 0 else h x) +
        sSum p_star h * ∑ x : X, if p_star x = 0 then 0 else (p_star x).toReal := by
    simp only [uProj_def, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  have h_split : (∑ x : X, if p_star x = 0 then 0 else h x) + sSum p_star h = ∑ x : X, h x := by
    rw [sSum_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  rw [h1, hp_sum, mul_one, h_split, hh]

private lemma uProj_jacobian_eq {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {h : X → ℝ} (hh : ∑ x : X, h x = 0) :
    let r : X → ℝ := fun x ↦ if p_star x = 0 then h x else -sSum p_star h * (p_star x).toReal
    uProj p_star (jacobianLM W p_star h) =
      jacobianLM W p_star (uProj p_star h) - kOp W p_star r := by
  intro r
  have hr_eq : h = uProj p_star h + r := by
    ext x; by_cases hx : p_star x = 0 <;> simp [uProj_def, r, hx]
  have hu0 : ∀ x, p_star x = 0 → uProj p_star h x = 0 := fun x hx ↦ uProj_zero h hx
  have hus : ∑ x, uProj p_star h x = 0 := uProj_sum hh
  have hrs : ∑ x, r x = 0 := by
    have hsum : ∑ x, h x = (∑ x, uProj p_star h x) + ∑ x, r x := by
      have hr_fun : ∀ x, h x = uProj p_star h x + r x := fun x ↦ by
        simpa [Pi.add_apply] using congrFun hr_eq x
      simp_rw [hr_fun, Finset.sum_add_distrib]
    linarith
  have hJr_zero : ∀ {x : X}, p_star x = 0 → jacobianLM W p_star r x = abAlpha W p_star x * h x :=
    fun hx ↦ by rw [jacobianLM_apply_zero W p_star r hx]; simp [r, hx]
  have hs_Jr : sSum p_star (jacobianLM W p_star r) =
      ∑ x : X, if p_star x = 0 then abAlpha W p_star x * h x else 0 := by
    rw [sSum_def]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs with hx <;> [exact hJr_zero hx; rfl]
  have hs_Jh : sSum p_star (jacobianLM W p_star h) = sSum p_star (jacobianLM W p_star r) := by
    rw [sSum_def, sSum_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rw [jacobianLM_apply_zero W p_star h hx, hJr_zero hx]
    · rfl
  have hsum_ar : (∑ x' : X, abAlpha W p_star x' * r x') =
      sSum p_star (jacobianLM W p_star r) - sSum p_star h := by
    have hp_sum : (∑ x' : X, if p_star x' = 0 then 0 else (p_star x').toReal) = 1 := by
      rw [← p_star.sum_toReal_eq_one]
      exact Finset.sum_congr rfl fun x' _ ↦ by split_ifs with hx' <;> simp [hx']
    have hsplit : (∑ x' : X, abAlpha W p_star x' * r x') =
        (∑ x' : X, if p_star x' = 0 then abAlpha W p_star x' * h x' else 0) +
          (-sSum p_star h * ∑ x' : X, if p_star x' = 0 then 0 else (p_star x').toReal) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      by_cases hx' : p_star x' = 0
      · simp [r, hx']
      · simp [r, hx', abAlpha_eq_one_of_ne_zero hp_opt hx']
    rw [hsplit, hs_Jr, hp_sum, mul_one]; ring
  ext x
  have hJ_lin : jacobianLM W p_star h x =
      jacobianLM W p_star (uProj p_star h) x + jacobianLM W p_star r x := by
    conv_lhs => rw [hr_eq, map_add, Pi.add_apply]
  by_cases hx : p_star x = 0
  · rw [uProj_zero _ hx, jacobianLM_eq_sub_kOp hp_opt hu0 hus, Pi.sub_apply, Pi.sub_apply,
      hu0 x hx, kOp_zero _ hx, kOp_zero _ hx, sub_zero, sub_zero]
  · have hJr_val :
        jacobianLM W p_star r x + sSum p_star (jacobianLM W p_star r) * (p_star x).toReal =
          -kOp W p_star r x := by
      rw [jacobianLM_apply_ne_zero hp_opt hrs hx, hsum_ar]
      have hrx : r x = -sSum p_star h * (p_star x).toReal := by simp [r, hx]
      rw [hrx, kOp_def]; ring
    rw [Pi.sub_apply, uProj_def]; simp only [hx, ↓reduceIte, hJ_lin, hs_Jh]; linarith

private lemma fisherNorm_kOp_le {W : DiscreteChannel X Y} {p_star : PMF X} (r : X → ℝ) :
    fisherNorm p_star (kOp W p_star r) ≤
      (∑ y : Y, if ∀ x' : X, W x' y = 0 then 0 else (channelOutputPMF p_star W y).toReal⁻¹) *
        ∑ x : X, |r x| := by
  set Cy : ℝ :=
    ∑ y : Y, if ∀ x' : X, W x' y = 0 then 0 else (channelOutputPMF p_star W y).toReal⁻¹
  set Sr : ℝ := ∑ x : X, |r x|
  have hCy_nn : 0 ≤ Cy := Finset.sum_nonneg fun y _ ↦ by
    split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr ENNReal.toReal_nonneg]
  have hSr_nn : 0 ≤ Sr := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hq_le : ∀ y : Y, |qExt W r y| ≤ Sr := fun y ↦ by
    rw [qExt_def]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (ENNReal.toReal_mono ENNReal.one_ne_top ((W x).coe_le_one y))
  have hsum_le : ∀ x : X, |∑ y : Y, if ∀ x' : X, W x' y = 0 then 0 else
      ((W x y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W r y| ≤
      Cy * Sr := fun x ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp only [Cy]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun y _ ↦ ?_
    split_ifs
    · simp
    · rw [abs_mul, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      have hdiv : (W x y).toReal / (channelOutputPMF p_star W y).toReal ≤
          (channelOutputPMF p_star W y).toReal⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr ENNReal.toReal_nonneg)
          (ENNReal.toReal_mono ENNReal.one_ne_top ((W x).coe_le_one y))
      exact mul_le_mul hdiv (hq_le y) (abs_nonneg _) (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hnormSq : fisherNormSq p_star (kOp W p_star r) ≤ (Cy * Sr) ^ 2 := by
    rw [fisherNormSq_def, fisherInner_def]
    have hterm : ∀ x ∈ Finset.univ.filter (fun x' : X ↦ p_star x' ≠ 0),
        (kOp W p_star r x * kOp W p_star r x) / (p_star x).toReal ≤
          (p_star x).toReal * (Cy * Sr) ^ 2 := fun x hx ↦ by
      have hpx := ENNReal.toReal_pos (Finset.mem_filter.1 hx).2 (p_star.apply_ne_top x)
      set T := ∑ y : Y, if ∀ x' : X, W x' y = 0 then 0 else
        ((W x y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W r y
      have hT_sq : T ^ 2 ≤ (Cy * Sr) ^ 2 := by
        rw [← sq_abs T]; exact pow_le_pow_left₀ (abs_nonneg _) (hsum_le x) 2
      have hkx : (kOp W p_star r x * kOp W p_star r x) / (p_star x).toReal =
          (p_star x).toReal * T ^ 2 := by
        have hk : kOp W p_star r x = (p_star x).toReal * T := kOp_def W p_star r x
        rw [hk]; field_simp [hpx.ne']
      rw [hkx]; exact mul_le_mul_of_nonneg_left hT_sq hpx.le
    calc (∑ x ∈ Finset.univ.filter (fun x' ↦ p_star x' ≠ 0),
            (kOp W p_star r x * kOp W p_star r x) / (p_star x).toReal)
        ≤ ∑ x ∈ Finset.univ.filter (fun x' ↦ p_star x' ≠ 0),
            (p_star x).toReal * (Cy * Sr) ^ 2 := Finset.sum_le_sum hterm
      _ ≤ ∑ x : X, (p_star x).toReal * (Cy * Sr) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      _ = (Cy * Sr) ^ 2 := by rw [← Finset.sum_mul, p_star.sum_toReal_eq_one, one_mul]
  rw [fisherNorm_def]
  calc √(fisherNormSq p_star (kOp W p_star r))
      ≤ √((Cy * Sr) ^ 2) := Real.sqrt_le_sqrt hnormSq
    _ = Cy * Sr := Real.sqrt_sq (mul_nonneg hCy_nn hSr_nn)

/-- One-step contraction of `weightedNorm p_star M` under `jacobianLM W p_star` on
`{h : X → ℝ | ∑ x, h x = 0}`. -/
theorem weightedNorm_jacobian_le [Nontrivial X] {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) (huniq : optimalInputSet W = {p_star})
    (hII : channelTypeIISet W p_star = ∅) :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ θ₁ : ℝ, 0 ≤ θ₁ ∧ θ₁ < 1 ∧ ∀ h : X → ℝ, ∑ x : X, h x = 0 →
      weightedNorm p_star M (jacobianLM W p_star h) ≤ θ₁ * weightedNorm p_star M h := by
  obtain ⟨β, hβ0, hβ1, hF_contr⟩ := fisherNorm_jacobian_le_of_mem_TI hp_opt huniq hII
  set S_III : Finset X := Finset.univ.filter (fun x ↦ p_star x = 0)
  have hα_lt : ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧ ∀ x : X, p_star x = 0 → abAlpha W p_star x ≤ α₀ := by
    by_cases hne : S_III.Nonempty
    · refine ⟨S_III.sup' hne (abAlpha W p_star), ?_, ?_, fun x hx ↦ ?_⟩
      · obtain ⟨x₀, hx₀⟩ := hne
        exact lt_of_lt_of_le (abAlpha_pos W p_star x₀) (Finset.le_sup' (abAlpha W p_star) hx₀)
      · rw [Finset.sup'_lt_iff]
        exact fun x hx ↦ abAlpha_lt_one_of_typeII_empty hp_opt hII (Finset.mem_filter.1 hx).2
      · exact Finset.le_sup' (abAlpha W p_star) (by simp [S_III, hx])
    · refine ⟨1 / 2, by norm_num, by norm_num, fun x hx ↦ ?_⟩
      exact False.elim (hne ⟨x, by simp [S_III, hx]⟩)
  obtain ⟨α₀, hα0_pos, hα0_lt1, hα_le⟩ := hα_lt
  let m_contr : ℝ := max α₀ β
  have hm0 : 0 ≤ m_contr := le_max_of_le_left hα0_pos.le
  have hm1 : m_contr < 1 := max_lt hα0_lt1 hβ1
  let θ₁ : ℝ := (1 + m_contr) / 2
  have hθ0 : 0 ≤ θ₁ := by dsimp only [θ₁]; linarith
  have hθ1 : θ₁ < 1 := by dsimp only [θ₁]; linarith
  have hβ_le_θ : β ≤ θ₁ := by
    have h1 : β ≤ m_contr := le_max_right α₀ β; dsimp only [θ₁]; linarith
  have hα_lt_θ : α₀ < θ₁ := by
    have h1 : α₀ ≤ m_contr := le_max_left α₀ β; dsimp only [θ₁]; linarith
  set Cy : ℝ :=
    ∑ y : Y, if ∀ x' : X, W x' y = 0 then 0 else (channelOutputPMF p_star W y).toReal⁻¹
  have hCy_nn : 0 ≤ Cy := Finset.sum_nonneg fun y _ ↦ by
    split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr ENNReal.toReal_nonneg]
  let M : ℝ := max 1 ((2 * Cy) / (θ₁ - α₀))
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_key : 2 * Cy + M * α₀ ≤ θ₁ * M := by
    have hdiff_pos : 0 < θ₁ - α₀ := sub_pos.mpr hα_lt_θ
    have h2 := (div_le_iff₀ hdiff_pos).1 (le_max_right (1 : ℝ) ((2 * Cy) / (θ₁ - α₀)))
    dsimp only [M]; linarith
  refine ⟨M, hM_ge1, θ₁, hθ0, hθ1, fun h hh ↦ ?_⟩
  let r : X → ℝ := fun x ↦ if p_star x = 0 then h x else -sSum p_star h * (p_star x).toReal
  have hr_sum_abs : ∑ x : X, |r x| ≤ 2 * ∑ x : X, if p_star x = 0 then |h x| else 0 := by
    have h_split : ∑ x : X, |r x| =
        (∑ x : X, if p_star x = 0 then |h x| else 0) +
          ∑ x : X, if p_star x = 0 then 0 else |-sSum p_star h * (p_star x).toReal| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : p_star x = 0 <;> simp [r, hx]
    have hs_abs : |sSum p_star h| ≤ ∑ x : X, if p_star x = 0 then |h x| else 0 := by
      rw [sSum_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
      split_ifs <;> simp
    have hp_sum : (∑ x : X, if p_star x = 0 then 0 else (p_star x).toReal) = 1 := by
      rw [← p_star.sum_toReal_eq_one]
      exact Finset.sum_congr rfl fun x _ ↦ by split_ifs with hx <;> simp [hx]
    have hsecond : (∑ x : X, if p_star x = 0 then 0 else |-sSum p_star h * (p_star x).toReal|) =
        |sSum p_star h| := by
      calc (∑ x : X, if p_star x = 0 then 0 else |-sSum p_star h * (p_star x).toReal|)
          = ∑ x : X, (if p_star x = 0 then 0 else (p_star x).toReal) * |sSum p_star h| :=
            Finset.sum_congr rfl fun x _ ↦ by
              split_ifs
              · simp
              · rw [abs_mul, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
        _ = |sSum p_star h| := by rw [← Finset.sum_mul, hp_sum, one_mul]
    linarith
  have hF_proj : fisherNorm p_star (uProj p_star (jacobianLM W p_star h)) ≤
      β * fisherNorm p_star (uProj p_star h) +
        2 * Cy * (∑ x : X, if p_star x = 0 then |h x| else 0) := by
    rw [uProj_jacobian_eq hp_opt hh]
    have htri := fisherNorm_sub_le p_star (jacobianLM W p_star (uProj p_star h)) (kOp W p_star r)
    have h1 := hF_contr (uProj p_star h) (fun x hx ↦ uProj_zero h hx) (uProj_sum hh)
    have h2 : fisherNorm p_star (kOp W p_star r) ≤
        2 * Cy * (∑ x : X, if p_star x = 0 then |h x| else 0) := by
      calc fisherNorm p_star (kOp W p_star r) ≤ Cy * ∑ x : X, |r x| := fisherNorm_kOp_le r
        _ ≤ Cy * (2 * ∑ x : X, if p_star x = 0 then |h x| else 0) :=
            mul_le_mul_of_nonneg_left hr_sum_abs hCy_nn
        _ = _ := by ring
    linarith
  have hS_III : (∑ x : X, if p_star x = 0 then |jacobianLM W p_star h x| else 0) ≤
      α₀ * ∑ x : X, if p_star x = 0 then |h x| else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
    split_ifs with hx
    · rw [jacobianLM_apply_zero W p_star h hx, abs_mul, abs_of_pos (abAlpha_pos W p_star x)]
      exact mul_le_mul_of_nonneg_right (hα_le x hx) (abs_nonneg _)
    · simp
  rw [weightedNorm_def, weightedNorm_def]
  have hS_nn : 0 ≤ ∑ x : X, if p_star x = 0 then |h x| else 0 :=
    Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact abs_nonneg _; exact le_rfl]
  have hM_mul := mul_le_mul_of_nonneg_left hS_III (zero_le_one.trans hM_ge1)
  have h1 := mul_le_mul_of_nonneg_right hβ_le_θ (fisherNorm_nonneg p_star (uProj p_star h))
  have h2 := mul_le_mul_of_nonneg_right hM_key hS_nn
  linarith

private lemma weightedNorm_add_le (p_star : PMF X) {M : ℝ} (hM : 0 ≤ M) (h₁ h₂ : X → ℝ) :
    weightedNorm p_star M (h₁ + h₂) ≤ weightedNorm p_star M h₁ + weightedNorm p_star M h₂ := by
  have hu_add : uProj p_star (h₁ + h₂) = uProj p_star h₁ + uProj p_star h₂ := by
    ext x
    have hs : sSum p_star (h₁ + h₂) = sSum p_star h₁ + sSum p_star h₂ := by
      simp only [sSum_def, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x' _ ↦ by split_ifs <;> ring
    simp only [uProj_def, Pi.add_apply, hs]; split_ifs <;> ring
  have hF := fisherNorm_add_le p_star (uProj p_star h₁) (uProj p_star h₂)
  have hS : (∑ x : X, if p_star x = 0 then |(h₁ + h₂) x| else 0) ≤
      (∑ x : X, if p_star x = 0 then |h₁ x| else 0) +
        (∑ x : X, if p_star x = 0 then |h₂ x| else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ ↦ by split_ifs <;> [exact abs_add_le _ _; simp]
  rw [weightedNorm_def, weightedNorm_def, weightedNorm_def, hu_add]; nlinarith

private lemma norm_le_weightedNorm (p_star : PMF X) {M : ℝ} (hM : 1 ≤ M) (h : X → ℝ) :
    ‖h‖ ≤ weightedNorm p_star M h := by
  rw [pi_norm_le_iff_of_nonneg (weightedNorm_nonneg p_star (zero_le_one.trans hM) h)]
  intro x; rw [Real.norm_eq_abs, weightedNorm_def]
  set S_III_abs : ℝ := ∑ x' : X, if p_star x' = 0 then |h x'| else 0
  have hS_nn : 0 ≤ S_III_abs := Finset.sum_nonneg fun x' _ ↦ by
    split_ifs <;> [exact abs_nonneg _; exact le_rfl]
  have hs_le : |sSum p_star h| ≤ S_III_abs := by
    rw [sSum_def]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x' _ ↦ ?_)
    split_ifs <;> simp
  by_cases hx : p_star x = 0
  · have h1 : |h x| ≤ S_III_abs := by
      have hle := Finset.single_le_sum
        (f := fun x' : X ↦ if p_star x' = 0 then |h x'| else 0)
        (fun x' _ ↦ by split_ifs <;> [exact abs_nonneg _; exact le_rfl]) (Finset.mem_univ x)
      simpa [hx] using hle
    have h2 : S_III_abs ≤ M * S_III_abs := le_mul_of_one_le_left hS_nn hM
    linarith [fisherNorm_nonneg p_star (uProj p_star h)]
  · have hpx : 0 < (p_star x).toReal := ENNReal.toReal_pos hx (p_star.apply_ne_top x)
    have hp_le1 : (p_star x).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top (p_star.coe_le_one x)
    have hsq_le : uProj p_star h x ^ 2 / (p_star x).toReal ≤
        fisherNormSq p_star (uProj p_star h) := by
      rw [fisherNormSq_def, fisherInner_def]
      simpa [sq] using Finset.single_le_sum
        (f := fun x' ↦ (uProj p_star h x' * uProj p_star h x') / (p_star x').toReal)
        (fun x' _ ↦ div_nonneg (mul_self_nonneg _) ENNReal.toReal_nonneg) (by simp [hx])
    have hu_sq : uProj p_star h x ^ 2 ≤ fisherNormSq p_star (uProj p_star h) :=
      (((div_le_iff₀ hpx).1 hsq_le).trans_eq (mul_comm _ _)).trans
        (mul_le_of_le_one_left (fisherNormSq_nonneg _ _) hp_le1)
    have hu_abs : |uProj p_star h x| ≤ fisherNorm p_star (uProj p_star h) := by
      rw [← Real.sqrt_sq_eq_abs, fisherNorm_def]; exact Real.sqrt_le_sqrt hu_sq
    have htri : |h x| ≤ |uProj p_star h x| + |sSum p_star h| * (p_star x).toReal := by
      have hhx : h x = uProj p_star h x - sSum p_star h * (p_star x).toReal := by
        simp [uProj_def, hx]
      rw [hhx]; refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg hpx.le]
    have hs_prod : |sSum p_star h| * (p_star x).toReal ≤ M * S_III_abs :=
      (mul_le_mul hs_le hp_le1 hpx.le hS_nn).trans ((mul_one _).trans_le
        (le_mul_of_one_le_left hS_nn hM))
    linarith

private lemma weightedNorm_le_mul_norm (p_star : PMF X) {M : ℝ} (hM : 0 ≤ M) :
    ∃ c_hi : ℝ, 0 < c_hi ∧ ∀ h : X → ℝ, weightedNorm p_star M h ≤ c_hi * ‖h‖ := by
  set S : Finset X := Finset.univ.filter (fun x ↦ p_star x ≠ 0)
  set c_inv : ℝ := ∑ x ∈ S, (p_star x).toReal⁻¹
  have hc_inv_nn : 0 ≤ c_inv := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr ENNReal.toReal_nonneg
  let c_hi : ℝ := 1 + (1 + (Fintype.card X : ℝ)) * √c_inv + M * (Fintype.card X : ℝ)
  have hc_hi_pos : 0 < c_hi := by dsimp only [c_hi]; positivity
  refine ⟨c_hi, hc_hi_pos, fun h ↦ ?_⟩
  have habs_le : ∀ x : X, |h x| ≤ ‖h‖ := fun x ↦ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm h x
  have hs_le : |sSum p_star h| ≤ (Fintype.card X : ℝ) * ‖h‖ := by
    rw [sSum_def]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ x : X, |if p_star x = 0 then h x else 0|)
        ≤ ∑ _x : X, ‖h‖ := Finset.sum_le_sum fun x _ ↦ by
          split_ifs <;> [exact habs_le x; simp]
      _ = (Fintype.card X : ℝ) * ‖h‖ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hu_le : ∀ x : X, |uProj p_star h x| ≤ (1 + (Fintype.card X : ℝ)) * ‖h‖ := fun x ↦ by
    by_cases hx : p_star x = 0
    · simp only [uProj_def, hx, ↓reduceIte, abs_zero]; positivity
    · simp only [uProj_def, hx, ↓reduceIte]
      have hp_le1 : (p_star x).toReal ≤ 1 :=
        ENNReal.toReal_mono ENNReal.one_ne_top (p_star.coe_le_one x)
      calc |h x + sSum p_star h * (p_star x).toReal|
          ≤ |h x| + |sSum p_star h| * (p_star x).toReal := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ ‖h‖ + ((Fintype.card X : ℝ) * ‖h‖) * 1 :=
            add_le_add (habs_le x) (mul_le_mul hs_le hp_le1 ENNReal.toReal_nonneg (by positivity))
        _ = (1 + (Fintype.card X : ℝ)) * ‖h‖ := by ring
  have hF_le :
      fisherNorm p_star (uProj p_star h) ≤ (1 + (Fintype.card X : ℝ)) * √c_inv * ‖h‖ := by
    have hsq : fisherNormSq p_star (uProj p_star h) ≤
        ((1 + (Fintype.card X : ℝ)) * √c_inv * ‖h‖) ^ 2 := by
      rw [fisherNormSq_def, fisherInner_def]
      calc (∑ x ∈ S, (uProj p_star h x * uProj p_star h x) / (p_star x).toReal)
          ≤ ∑ x ∈ S, ((1 + (Fintype.card X : ℝ)) * ‖h‖) ^ 2 * (p_star x).toReal⁻¹ := by
            refine Finset.sum_le_sum fun x _ ↦ ?_; rw [div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
            rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_le x) 2
        _ = ((1 + (Fintype.card X : ℝ)) * ‖h‖) ^ 2 * c_inv := by rw [← Finset.mul_sum]
        _ = ((1 + (Fintype.card X : ℝ)) * √c_inv * ‖h‖) ^ 2 := by
            simp only [mul_pow, Real.sq_sqrt hc_inv_nn]; ring
    rw [fisherNorm_def]
    calc √(fisherNormSq p_star (uProj p_star h))
        ≤ √(((1 + (Fintype.card X : ℝ)) * √c_inv * ‖h‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (1 + (Fintype.card X : ℝ)) * √c_inv * ‖h‖ := Real.sqrt_sq (by positivity)
  have hS_le : (∑ x : X, if p_star x = 0 then |h x| else 0) ≤ (Fintype.card X : ℝ) * ‖h‖ := by
    calc (∑ x : X, if p_star x = 0 then |h x| else 0)
        ≤ ∑ _x : X, ‖h‖ := Finset.sum_le_sum fun x _ ↦ by
          split_ifs <;> [exact habs_le x; simp]
      _ = (Fintype.card X : ℝ) * ‖h‖ := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [weightedNorm_def]; have hM_mul := mul_le_mul_of_nonneg_left hS_le hM
  have hnorm_nn := norm_nonneg h; dsimp only [c_hi]; nlinarith

end WeightedNormContraction

/-! ### Local geometric `ℓ₁` and `abError` contraction when Type II is empty -/

section LocalContraction

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Local geometric contraction when Type II is empty**: if `p_star` is the unique optimal
input distribution (`optimalInputSet W = {p_star}`) and `channelTypeIISet W p_star = ∅`, then
there exist `δ > 0`, `C_l1 > 0`, and `θ ∈ [0, 1)` such that for every initial distribution `p`
with `pmfL1Dist p p_star < δ` and every `t : ℕ`,
`pmfL1Dist (arimotoBlahutSeq W p t) p_star ≤ C_l1 * θ ^ t` and
`abError W (arimotoBlahutSeq W p t) ≤ 2 * C_l1 * θ ^ t`. -/
theorem local_l1_contraction_of_typeII_empty {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) (huniq : optimalInputSet W = {p_star})
    (hII : channelTypeIISet W p_star = ∅) :
    ∃ δ > 0, ∃ C_l1 > 0, ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      (∀ p : PMF X, pmfL1Dist p p_star < δ → ∀ t : ℕ,
        pmfL1Dist (arimotoBlahutSeq W p t) p_star ≤ C_l1 * θ ^ t) ∧
      (∀ p : PMF X, pmfL1Dist p p_star < δ → ∀ t : ℕ,
        abError W (arimotoBlahutSeq W p t) ≤ 2 * C_l1 * θ ^ t) := by
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · have hseq : ∀ p : PMF X, ∀ t : ℕ, arimotoBlahutSeq W p t = p_star := fun p t ↦ by
      have hp_eq : p = p_star := by
        ext x; apply (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (p_star.apply_ne_top x)).1
        have h1 := p.sum_toReal_eq_one; have h2 := p_star.sum_toReal_eq_one
        rw [Fintype.sum_subsingleton _ x] at h1 h2; linarith
      rw [hp_eq]; induction t with
      | zero => simp
      | succ k ih =>
        rw [arimotoBlahutSeq_succ, ih, arimotoBlahutStep_eq_self_of_mem_optimalInputSet hp_opt]
    refine ⟨1, one_pos, 1, one_pos, 1 / 2, by norm_num, by norm_num, fun p _ t ↦ ?_,
        fun p _ t ↦ ?_⟩
    · rw [hseq p t, pmfL1Dist_self]; positivity
    · rw [hseq p t, abError_eq_zero_of_mem_optimalInputSet hp_opt]; positivity
  · set v_star : X → ℝ := fun x ↦ (p_star x).toReal
    obtain ⟨M, hM_ge1, θ₁, hθ₁0, hθ₁1, hJ_contr⟩ := weightedNorm_jacobian_le hp_opt huniq hII
    obtain ⟨c_hi, hc_hi_pos, hw_le⟩ := weightedNorm_le_mul_norm p_star (zero_le_one.trans hM_ge1)
    let ε_op : ℝ := (1 - θ₁) / (2 * c_hi)
    have hε_pos : 0 < ε_op := div_pos (sub_pos.mpr hθ₁1) (by positivity)
    let θ : ℝ := (1 + θ₁) / 2
    have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
    have hθ1 : θ < 1 := by dsimp only [θ]; linarith
    have hU_mem : v_star ∈ abExtDomain W := toReal_mem_abExtDomain_of_mem_optimalInputSet hp_opt
    obtain ⟨δ_U, hδ_U_pos, hU_ball⟩ := Metric.isOpen_iff.1 (isOpen_abExtDomain W) v_star hU_mem
    have hcont_fderiv : ContinuousAt (fderiv ℝ (TExt W)) v_star :=
      ((contDiffOn_TExt W).continuousOn_fderiv_of_isOpen (isOpen_abExtDomain W)
        le_rfl).continuousAt ((isOpen_abExtDomain W).mem_nhds hU_mem)
    obtain ⟨δ_f, hδ_f_pos, hf_ball⟩ := Metric.continuousAt_iff.1 hcont_fderiv ε_op hε_pos
    let δ_ball : ℝ := min δ_U δ_f
    have hδ_ball_pos : 0 < δ_ball := lt_min hδ_U_pos hδ_f_pos
    set S : Finset X := Finset.univ.filter (fun x ↦ p_star x ≠ 0)
    have hS_ne : S.Nonempty := Finset.card_pos.1
      (lt_of_lt_of_le (by norm_num) (card_channelTypeISet_ge_two_of_nontrivial hp_opt hII))
    set m_min : ℝ := S.inf' hS_ne (fun x ↦ (p_star x).toReal)
    have hm_min_pos : 0 < m_min := (Finset.lt_inf'_iff _).2 fun x hx ↦
      ENNReal.toReal_pos (Finset.mem_filter.1 hx).2 (p_star.apply_ne_top x)
    let r_w : ℝ := min δ_ball (m_min / 2)
    have hr_w_pos : 0 < r_w := lt_min hδ_ball_pos (half_pos hm_min_pos)
    let δ : ℝ := r_w / c_hi
    have hδ_pos : 0 < δ := div_pos hr_w_pos hc_hi_pos
    let C_l1 : ℝ := (Fintype.card X : ℝ) * r_w
    have hC_pos : 0 < C_l1 := by
      have hcard : 0 < Fintype.card X := Fintype.card_pos; positivity
    have hstep_contr : ∀ p : PMF X,
        weightedNorm p_star M (fun x ↦ (p x).toReal - v_star x) < r_w →
        weightedNorm p_star M (fun x ↦ (arimotoBlahutStep W p x).toReal - v_star x) ≤
          θ * weightedNorm p_star M (fun x ↦ (p x).toReal - v_star x) := fun p hp_w ↦ by
      set v : X → ℝ := fun x ↦ (p x).toReal
      set h : X → ℝ := v - v_star
      have hp_w' : weightedNorm p_star M h < r_w := hp_w
      have hv_norm : ‖v - v_star‖ < δ_ball :=
        (norm_le_weightedNorm p_star hM_ge1 h).trans_lt (hp_w'.trans_le (min_le_left _ _))
      have hdiff_on : ∀ w ∈ Metric.ball v_star δ_ball, DifferentiableAt ℝ (TExt W) w :=
        fun w hw ↦ ((contDiffOn_TExt W).differentiableOn one_ne_zero).differentiableAt
          ((isOpen_abExtDomain W).mem_nhds
            (hU_ball ((Metric.ball_subset_ball (min_le_left _ _)) hw)))
      have hfderiv_bound : ∀ w ∈ Metric.ball v_star δ_ball,
          ‖fderiv ℝ (TExt W) w - jacobianLM W p_star‖ ≤ ε_op := fun w hw ↦ by
        rw [← fderiv_TExt_eq hp_opt, ← dist_eq_norm]
        exact (hf_ball (lt_of_lt_of_le (Metric.mem_ball.1 hw) (min_le_right _ _))).le
      have hmvt := (convex_ball v_star δ_ball).norm_image_sub_le_of_norm_fderiv_le'
        hdiff_on hfderiv_bound (Metric.mem_ball_self hδ_ball_pos)
        (by simpa [Metric.mem_ball, dist_eq_norm] using hv_norm)
      set h' : X → ℝ := fun x ↦ (arimotoBlahutStep W p x).toReal - v_star x
      have hh_sum : ∑ x : X, h x = 0 := by
        simp only [h, v, v_star, Pi.sub_apply, Finset.sum_sub_distrib,
          p.sum_toReal_eq_one, p_star.sum_toReal_eq_one, sub_self]
      have h_rem : ‖h' - jacobianLM W p_star h‖ ≤ ε_op * ‖h‖ := by
        rw [TExt_toReal_eq W p, TExt_toReal_fixed hp_opt] at hmvt; exact hmvt
      have hsplit : h' = jacobianLM W p_star h + (h' - jacobianLM W p_star h) := by
        ext x; simp
      have hw_add := weightedNorm_add_le p_star (zero_le_one.trans hM_ge1)
        (jacobianLM W p_star h) (h' - jacobianLM W p_star h)
      rw [← hsplit] at hw_add
      have hrem_bound : weightedNorm p_star M (h' - jacobianLM W p_star h) ≤
          (c_hi * ε_op) * weightedNorm p_star M h := by
        calc weightedNorm p_star M (h' - jacobianLM W p_star h)
            ≤ c_hi * ‖h' - jacobianLM W p_star h‖ := hw_le _
          _ ≤ c_hi * (ε_op * ‖h‖) := mul_le_mul_of_nonneg_left h_rem hc_hi_pos.le
          _ ≤ c_hi * (ε_op * weightedNorm p_star M h) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (norm_le_weightedNorm p_star hM_ge1 h) hε_pos.le)
                hc_hi_pos.le
          _ = (c_hi * ε_op) * weightedNorm p_star M h := by ring
      have hrate : θ₁ + c_hi * ε_op = θ := by
        dsimp only [ε_op, θ]; field_simp [hc_hi_pos.ne']; ring
      calc weightedNorm p_star M h'
          ≤ weightedNorm p_star M (jacobianLM W p_star h) +
              weightedNorm p_star M (h' - jacobianLM W p_star h) := hw_add
        _ ≤ θ₁ * weightedNorm p_star M h + (c_hi * ε_op) * weightedNorm p_star M h :=
            add_le_add (hJ_contr h hh_sum) hrem_bound
        _ = θ * weightedNorm p_star M h := by rw [← add_mul, hrate]
    have hseq_w : ∀ p : PMF X, pmfL1Dist p p_star < δ → ∀ t : ℕ,
        weightedNorm p_star M (fun x ↦ (arimotoBlahutSeq W p t x).toReal - v_star x) ≤
          r_w * θ ^ t := fun p hp_l1 t ↦ by
      set w₀ : ℝ := weightedNorm p_star M (fun x ↦ (p x).toReal - v_star x)
      have hw0_nn : 0 ≤ w₀ := weightedNorm_nonneg p_star (zero_le_one.trans hM_ge1) _
      have hw0 : w₀ < r_w := by
        have hnorm_le_l1 : ‖fun x ↦ (p x).toReal - v_star x‖ ≤ pmfL1Dist p p_star := by
          rw [pi_norm_le_iff_of_nonneg (pmfL1Dist_nonneg p p_star)]; intro x
          rw [Real.norm_eq_abs, pmfL1Dist_def]
          exact Finset.single_le_sum (f := fun x' ↦ |(p x').toReal - (p_star x').toReal|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
        calc w₀ ≤ c_hi * ‖fun x ↦ (p x).toReal - v_star x‖ := hw_le _
          _ ≤ c_hi * pmfL1Dist p p_star := mul_le_mul_of_nonneg_left hnorm_le_l1 hc_hi_pos.le
          _ < c_hi * δ := mul_lt_mul_of_pos_left hp_l1 hc_hi_pos
          _ = r_w := mul_div_cancel₀ r_w hc_hi_pos.ne'
      have h_ind : ∀ k : ℕ,
          weightedNorm p_star M (fun x ↦ (arimotoBlahutSeq W p k x).toReal - v_star x) ≤
            w₀ * θ ^ k := fun k ↦ by
        induction k with
        | zero => simp [w₀]
        | succ m ih =>
          have hm_lt : weightedNorm p_star M
              (fun x ↦ (arimotoBlahutSeq W p m x).toReal - v_star x) < r_w :=
            ih.trans_lt ((mul_le_of_le_one_right hw0_nn (pow_le_one₀ hθ0 hθ1.le)).trans_lt hw0)
          rw [arimotoBlahutSeq_succ]
          calc weightedNorm p_star M
                (fun x ↦ (arimotoBlahutStep W (arimotoBlahutSeq W p m) x).toReal - v_star x)
              ≤ θ * weightedNorm p_star M
                  (fun x ↦ (arimotoBlahutSeq W p m x).toReal - v_star x) := hstep_contr _ hm_lt
            _ ≤ θ * (w₀ * θ ^ m) := mul_le_mul_of_nonneg_left ih hθ0
            _ = w₀ * θ ^ (m + 1) := by rw [pow_succ']; ring
      exact (h_ind t).trans (mul_le_mul_of_nonneg_right hw0.le (pow_nonneg hθ0 t))
    have hl1_bound : ∀ p : PMF X, pmfL1Dist p p_star < δ → ∀ t : ℕ,
        pmfL1Dist (arimotoBlahutSeq W p t) p_star ≤ C_l1 * θ ^ t := fun p hp_l1 t ↦ by
      set h_t : X → ℝ := fun x ↦ (arimotoBlahutSeq W p t x).toReal - v_star x
      have h_each : ∀ x : X, |h_t x| ≤ r_w * θ ^ t := fun x ↦ by
        have h1 : |h_t x| ≤ ‖h_t‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h_t x
        exact h1.trans ((norm_le_weightedNorm p_star hM_ge1 h_t).trans (hseq_w p hp_l1 t))
      rw [pmfL1Dist_def]
      calc ∑ x : X, |(arimotoBlahutSeq W p t x).toReal - (p_star x).toReal|
          ≤ ∑ _x : X, (r_w * θ ^ t) := Finset.sum_le_sum fun x _ ↦ h_each x
        _ = C_l1 * θ ^ t := by simp [C_l1, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    refine ⟨δ, hδ_pos, C_l1, hC_pos, θ, hθ0, hθ1, hl1_bound, fun p hp_l1 t ↦ ?_⟩
    have hhalf : ∀ x ∈ p_star.support, (p_star x).toReal / 2 ≤
        (arimotoBlahutSeq W p t x).toReal := fun x hx ↦ by
      set h_t : X → ℝ := fun x' ↦ (arimotoBlahutSeq W p t x').toReal - v_star x'
      have hm_le : m_min ≤ v_star x :=
        Finset.inf'_le _ (by simp [S, (p_star.mem_support_iff x).1 hx])
      have h1 : |h_t x| ≤ ‖h_t‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h_t x
      have h2 := norm_le_weightedNorm p_star hM_ge1 h_t; have h3 := hseq_w p hp_l1 t
      have hr_le : r_w ≤ m_min / 2 := min_le_right _ _
      have hpow : r_w * θ ^ t ≤ r_w := mul_le_of_le_one_right hr_w_pos.le (pow_le_one₀ hθ0 hθ1.le)
      linarith [neg_abs_le (h_t x)]
    exact (abError_le_two_mul_pmfL1Dist_of_half hp_opt hhalf).trans
      ((mul_le_mul_of_nonneg_left (hl1_bound p hp_l1 t) (by norm_num)).trans_eq (by ring))

end LocalContraction

end Papers.arxiv_2407_06013

end
