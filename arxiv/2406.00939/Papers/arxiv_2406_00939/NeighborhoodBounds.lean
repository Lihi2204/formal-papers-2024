module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinchun Yu, Shuangqing Wei, Xiao-Ping
   Zhang, "Bounds on f-Divergences between Distributions within Generalized
   Quasi-$\varepsilon$-Neighborhood", arXiv:2406.00939 (v1), https://arxiv.org/abs/2406.00939.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00939.TaylorBounds

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Section III (Part 2): Reverse Pinsker and $f$-Divergence Ratio Bounds

Formalization of Theorems 1–2, Corollaries 1–2, Remark 4, and the Basu / Sason–Verdú / Binette
comparisons from Section III of Yu–Wei–Zhang (`arXiv:2406.00939v1`), built directly on
`Papers/arxiv-2406.00939/Neighborhood.lean` and `Papers/arxiv-2406.00939/TaylorBounds.lean`.

## Main declarations

* **Theorem 1 (`GUpperBound`, `theorem_one_reverse_pinsker`)**: repaired upper bound on
  `(fDiv g P₁ P₀).toReal`, lower bound on `probTvDist P₁ P₀`, two-sided $\varepsilon$-sandwich
  (restoring `deltaCoeff ε P₁ P₀` in the lower-bound denominator), and reverse Pinsker inequality
  over `IsInGenQuasiEps`, plus tail-nonpositive specialization
  `theorem_one_reverse_pinsker_of_tail_nonpos`.
* **Theorem 2 (`GLowerBound`, `theorem_two_ratio_bounds`, `tendsto_theorem_two_ratio_bounds`)**:
  repaired lower bound factor (dropping the invalid $(1 - \tilde c)$ factor on negative
  $\bar c$ and retaining $\hat c'$ unconditionally), two-sided $f$-divergence ratio sandwich, and
  asymptotic limit `g₁''(1) / g₂''(1)` as `(m, M) → (0⁺, 0⁺)`.
* **Corollaries 1–2 & Remark 4**: `local_reverse_pinsker`, `local_eps_sandwich`,
  `chiSqDivReal_le_two_mul_gamma_mul_eps_mul_probTvDist`, `fDiv_toReal_le_half_mul_chiSqDivReal`,
  `deltaCoeff_div_sq_max_le_one`, `sup'_sub_div_le_sup'_abs_div_inf'`, `local_fDiv_ratio_bounds`,
  `tendsto_local_fDiv_ratio_bounds`, and `exists_isInLocalQuasiEps_of_fintype`.
* **Literature comparisons (Remarks, lines 1254–1304)**: Basu–Verdú linear total-variation upper
  bound `fDiv_le_boundary_sum_mul_probTvDist` and dominance condition
  `local_reverse_pinsker_tighter_than_linear`, Binette's density-ratio upper bound
  `fDiv_toReal_le_binette`, Sason–Verdú generalized $\kappa$-ratio bounds
  `fDiv_ratio_bounds_of_kappa_bounds` and `fDiv_ratio_bounds_of_kappa_monotone`, and joint
  non-vacuity witnesses `exists_theorem_one_two_bool_witness`.

## Source correspondence

* `arXiv:2406.00939`
  `Bounds_on_f-Divergences_between_Distributions_within_Generalized_Quasi--Neighborhood.tex`
  (compiled lines 776–1323): Theorem 1 (`lines 776–806, 913–955`), Theorem 2 (`lines 957–1026`),
  asymptotic Remark (`lines 1030–1040`), Corollary 1 (`lines 1045–1137`), Remark 4
  (`lines 1138–1161, 1305–1323`), Corollary 2 (`lines 1197–1245`), and literature comparison
  Remarks (`lines 1246–1304`).

## Discrepancies and repairs

* `GUpperBound` and `GLowerBound` retain $\hat c$ and $\hat c'$ unconditionally (rather than setting
  them to `0` from `g''' < 0` or `g''' > 0`, which fails because the cubic remainder carries
  $h_\varepsilon^3$ rather than $h_\varepsilon^2$), `GLowerBound` drops the invalid $(1 - \tilde c)$
  multiplier on negative $\bar c_i$, and `theorem_one_reverse_pinsker` includes the missing factor
  `deltaCoeff ε P₁ P₀` in the $\varepsilon$ lower-bound denominator.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2406_00939

/-! ### Theorem 1: Repaired Upper Bound and Reverse Pinsker Inequality -/

section TheoremOne

/-- Repaired upper bound factor $G_g(x_1, x_2) = (1 + x_1) g''(1) + x_2$, retaining $x_2$
unconditionally even when $g''' < 0$. -/
noncomputable def GUpperBound (g : ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  (1 + x₁) * iteratedDeriv 2 g 1 + x₂

/-- Definitional unfolding of `GUpperBound`. -/
theorem GUpperBound_def (g : ℝ → ℝ) (x₁ x₂ : ℝ) :
    GUpperBound g x₁ x₂ = (1 + x₁) * iteratedDeriv 2 g 1 + x₂ := rfl

/-- Specialization of `GUpperBound` at `x₂ = 0`. -/
@[simp, grind =]
theorem GUpperBound_zero (g : ℝ → ℝ) (x₁ : ℝ) :
    GUpperBound g x₁ 0 = (1 + x₁) * iteratedDeriv 2 g 1 := by simp [GUpperBound_def]

/-- In any generalized quasi-$\varepsilon_{(M,m)}$-neighborhood, `0 < deltaCoeff ε P₁ P₀`. -/
theorem IsInGenQuasiEps.deltaCoeff_pos {Ω : Type*} [MeasurableSpace Ω]
    {ε m M cTilde : ℝ} {P₁ P₀ : Measure Ω} {S : Set Ω}
    (h : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) : 0 < deltaCoeff ε P₁ P₀ := by
  rw [deltaCoeff_eq_chiSqDivReal_div h.pos_eps.ne' h.chiSq_ne_top]
  exact div_pos h.chiSqDivReal_pos (sq_pos_of_pos h.pos_eps)

/-- Lower and upper sandwich `(1 - cTilde) * deltaCoeff < deltaPi ≤ deltaCoeff` in any
generalized quasi-$\varepsilon_{(M,m)}$-neighborhood. -/
theorem IsInGenQuasiEps.deltaPi_gt_and_le {Ω : Type*} [MeasurableSpace Ω]
    {ε m M cTilde : ℝ} {P₁ P₀ : Measure Ω} {S : Set Ω}
    (h : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) :
    (1 - cTilde) * deltaCoeff ε P₁ P₀ < deltaPi ε P₁ P₀ S ∧
      deltaPi ε P₁ P₀ S ≤ deltaCoeff ε P₁ P₀ := by
  have hcompl_eq : ∫ x in Sᶜ, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ =
      ε ^ 2 * deltaPiCompl ε P₁ P₀ S := by
    rw [deltaPiCompl_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [relPerturb_def, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h.pos_eps.ne',
      one_pow, one_mul]
  have hcompl_lt : deltaPiCompl ε P₁ P₀ S < cTilde * deltaCoeff ε P₁ P₀ := by
    have hlt := h.tail_lt
    rw [hcompl_eq, ← eps_sq_mul_deltaCoeff_eq_chiSqDivReal h.pos_eps.ne' h.chiSq_ne_top] at hlt
    nlinarith [sq_pos_of_pos h.pos_eps]
  have hsum := deltaPi_add_deltaPiCompl_eq_deltaCoeff ε h.measurable_pi h.chiSq_ne_top
  exact ⟨by linarith, by linarith [deltaPiCompl_nonneg ε P₁ P₀ S]⟩

private noncomputable def cubicRem {Ω : Type*} [MeasurableSpace Ω]
    (g : ℝ → ℝ) (P₁ P₀ : Measure Ω) (x : Ω) : ℝ :=
  g (P₁.rnDeriv P₀ x).toReal - g 1 - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) -
    (1 / 2) * iteratedDeriv 2 g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2

private lemma setIntegral_cubicRem_bounds {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (hmε : 0 < 1 - m * ε) {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (hfin : InformationTheory.fDiv g P₁ P₀ ≠ ⊤)
    (hchi : InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤) (hPQ : P₁ ≪ P₀)
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) ∨ ∀ᵐ x ∂P₀, 0 < (P₁.rnDeriv P₀ x).toReal)
    {S : Set Ω} (hbd : ∀ᵐ x ∂P₀.restrict S, -m ≤ relPerturb ε P₁ P₀ x ∧ relPerturb ε P₁ P₀ x ≤ M) :
    (1 / 6 : ℝ) * ε ^ 3 * gammaInf g ε m M * deltaPi ε P₁ P₀ S ≤
        ∫ x in S, cubicRem g P₁ P₀ x ∂P₀ ∧
      ∫ x in S, cubicRem g P₁ P₀ x ∂P₀ ≤
        (1 / 6 : ℝ) * ε ^ 3 * gammaSup g ε m M * deltaPi ε P₁ P₀ S := by
  have h1 := (integrable_sub_deriv_of_fDiv_ne_top hg hfin hPQ h0).integrableOn (s := S)
  have h2 := ((integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top hchi).2.integrableOn
    (s := S)).const_mul ((1 / 2 : ℝ) * iteratedDeriv 2 g 1)
  have hrem_int : IntegrableOn (cubicRem g P₁ P₀) S P₀ := by
    refine (h1.sub h2).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply, cubicRem]; rw [hg.one]; ring
  have hr_eq (x : Ω) : (P₁.rnDeriv P₀ x).toReal = 1 + ε * relPerturb ε P₁ P₀ x := by
    rw [relPerturb_def, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]; ring
  have hpt : ∀ᵐ x ∂P₀.restrict S,
      (1 / 6 : ℝ) * ε ^ 3 * (relPerturb ε P₁ P₀ x) ^ 2 * gammaInf g ε m M ≤ cubicRem g P₁ P₀ x ∧
        cubicRem g P₁ P₀ x ≤
          (1 / 6 : ℝ) * ε ^ 3 * (relPerturb ε P₁ P₀ x) ^ 2 * gammaSup g ε m M := by
    filter_upwards [hbd] with x hx
    have hrem := cubic_remainder_bounds_of_mem_Icc hg.contDiff hε hm hM hmε ⟨hx.1, hx.2⟩
    dsimp only [cubicRem]; rwa [hr_eq x, add_sub_cancel_left]
  have hint (K : ℝ) :
      IntegrableOn (fun x ↦ (1 / 6 : ℝ) * ε ^ 3 * (relPerturb ε P₁ P₀ x) ^ 2 * K) S P₀ := by
    refine ((integrable_relPerturb_sq_of_chiSqDiv_ne_top ε hchi).const_mul
      ((1 / 6 : ℝ) * ε ^ 3 * K)).integrableOn (s := S) |>.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; ring
  have hS_eq (K : ℝ) :
      (1 / 6 : ℝ) * ε ^ 3 * K * deltaPi ε P₁ P₀ S =
        ∫ x in S, (1 / 6 : ℝ) * ε ^ 3 * (relPerturb ε P₁ P₀ x) ^ 2 * K ∂P₀ := by
    rw [deltaPi_def, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
  exact ⟨(hS_eq _).trans_le (integral_mono_ae (hint _) hrem_int (hpt.mono fun _ h ↦ h.1)),
    (integral_mono_ae hrem_int (hint _) (hpt.mono fun _ h ↦ h.2)).trans_eq (hS_eq _).symm⟩

/-- Repaired upper bound on `(fDiv g P₁ P₀).toReal` in a generalized
quasi-$\varepsilon_{(M,m)}$-neighborhood. -/
theorem fDiv_toReal_le_upper_genQuasiEps {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1)
    {ε m M cTilde cHat c : ℝ} {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] {S : Set Ω}
    (hnb : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) (hmε : 0 < 1 - m * ε)
    (htail : tailTaylorRemainder g ε P₁ P₀ S ≤ cHat * deltaCoeff ε P₁ P₀)
    (hc : ε * gammaSup g ε m M / (3 * iteratedDeriv 2 g 1) ≤ c)
    (hfin : InformationTheory.fDiv g P₁ P₀ ≠ ⊤)
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) ∨ ∀ᵐ x ∂P₀, 0 < (P₁.rnDeriv P₀ x).toReal) :
    (InformationTheory.fDiv g P₁ P₀).toReal ≤
      GUpperBound g c cHat * deltaCoeff ε P₁ P₀ * ε ^ 2 / 2 := by
  have hdecomp := fDiv_toReal_eq_deltaCoeff_add_remainder hg hnb.pos_eps.ne' hfin hnb.chiSq_ne_top
    hnb.ac hnb.measurable_pi h0
  have hS_le := (setIntegral_cubicRem_bounds hg hnb.pos_eps hnb.pos_m hnb.pos_M hmε hfin
    hnb.chiSq_ne_top hnb.ac h0 hnb.ae_bounded).2
  have hc_nn : 0 ≤ c :=
    (div_nonneg (mul_nonneg hnb.pos_eps.le (gammaSup_nonneg g hnb.pos_eps hnb.pos_m hnb.pos_M))
      (by positivity)).trans hc
  have hgamma_le : ε * gammaSup g ε m M ≤ 3 * c * iteratedDeriv 2 g 1 := by
    have := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 3 * iteratedDeriv 2 g 1)
    rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
  have hS_le' : ∫ x in S, cubicRem g P₁ P₀ x ∂P₀ ≤
      (ε ^ 2 / 2) * (c * iteratedDeriv 2 g 1) * deltaCoeff ε P₁ P₀ := by
    have h1 : (1 / 6 : ℝ) * ε ^ 3 * gammaSup g ε m M * deltaPi ε P₁ P₀ S ≤
        (1 / 6 : ℝ) * ε ^ 2 * (3 * c * iteratedDeriv 2 g 1) * deltaPi ε P₁ P₀ S := by
      rw [show (1 / 6 : ℝ) * ε ^ 3 * gammaSup g ε m M =
        (1 / 6 : ℝ) * ε ^ 2 * (ε * gammaSup g ε m M) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgamma_le (by positivity)) (deltaPi_nonneg ε P₁ P₀ S)
    have h2 : (1 / 6 : ℝ) * ε ^ 2 * (3 * c * iteratedDeriv 2 g 1) * deltaPi ε P₁ P₀ S =
        (ε ^ 2 / 2) * (c * iteratedDeriv 2 g 1) * deltaPi ε P₁ P₀ S := by ring
    have h3 : (ε ^ 2 / 2) * (c * iteratedDeriv 2 g 1) * deltaPi ε P₁ P₀ S ≤
        (ε ^ 2 / 2) * (c * iteratedDeriv 2 g 1) * deltaCoeff ε P₁ P₀ :=
      mul_le_mul_of_nonneg_left hnb.deltaPi_gt_and_le.2 (by positivity)
    exact hS_le.trans (h1.trans (h2 ▸ h3))
  have htail_le : (ε ^ 2 / 2) * tailTaylorRemainder g ε P₁ P₀ S ≤
      (ε ^ 2 / 2) * cHat * deltaCoeff ε P₁ P₀ := by
    have := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ ε ^ 2 / 2)
    linarith
  change (InformationTheory.fDiv g P₁ P₀).toReal =
    (ε ^ 2 / 2) * iteratedDeriv 2 g 1 * deltaCoeff ε P₁ P₀ +
      ∫ x in S, cubicRem g P₁ P₀ x ∂P₀ + (ε ^ 2 / 2) * tailTaylorRemainder g ε P₁ P₀ S at hdecomp
  rw [hdecomp, GUpperBound_def]; linarith

/-- Specialization of `fDiv_toReal_le_upper_genQuasiEps` when `tailTaylorRemainder ≤ 0`
(`cHat = 0`), justifying when `(1 + c) * iteratedDeriv 2 g 1` suffices. -/
theorem fDiv_toReal_le_upper_of_tail_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1)
    {ε m M cTilde c : ℝ} {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] {S : Set Ω}
    (hnb : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) (hmε : 0 < 1 - m * ε)
    (htail : tailTaylorRemainder g ε P₁ P₀ S ≤ 0)
    (hc : ε * gammaSup g ε m M / (3 * iteratedDeriv 2 g 1) ≤ c)
    (hfin : InformationTheory.fDiv g P₁ P₀ ≠ ⊤)
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) ∨ ∀ᵐ x ∂P₀, 0 < (P₁.rnDeriv P₀ x).toReal) :
    (InformationTheory.fDiv g P₁ P₀).toReal ≤
      (1 + c) * iteratedDeriv 2 g 1 * deltaCoeff ε P₁ P₀ * ε ^ 2 / 2 := by
  simpa [GUpperBound_zero] using fDiv_toReal_le_upper_genQuasiEps hg hg2 hnb hmε
    (htail.trans_eq (zero_mul _).symm) hc hfin h0

/-- Total-variation lower bound in a generalized quasi-$\varepsilon_{(M,m)}$-neighborhood:
`((1 - cTilde) * deltaCoeff ε P₁ P₀ * ε) / (2 * max m M) ≤ probTvDist P₁ P₀`. -/
theorem lower_probTvDist_genQuasiEps {Ω : Type*} [MeasurableSpace Ω]
    {ε m M cTilde : ℝ} {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] {S : Set Ω}
    (hnb : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) :
    ((1 - cTilde) * deltaCoeff ε P₁ P₀ * ε) / (2 * max m M) ≤
      ProbabilityTheory.probTvDist P₁ P₀ := by
  have htv : ProbabilityTheory.probTvDist P₁ P₀ =
      (1 / 2 : ℝ) * ∫ x, |(P₁.rnDeriv P₀ x).toReal - 1| ∂P₀ := by
    rw [ProbabilityTheory.probTvDist_def,
      MeasureTheory.tvDist_eq_integral_abs_rnDeriv_of_ac hnb.ac]
    congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ abs_sub_comm _ _)
  have hint_abs : Integrable (fun x ↦ |(P₁.rnDeriv P₀ x).toReal - 1|) P₀ :=
    (Measure.integrable_toReal_rnDeriv.sub (integrable_const 1)).abs
  have hS_le_full : ∫ x in S, |(P₁.rnDeriv P₀ x).toReal - 1| ∂P₀ ≤
      ∫ x, |(P₁.rnDeriv P₀ x).toReal - 1| ∂P₀ :=
    setIntegral_le_integral hint_abs (ae_of_all _ fun _ ↦ abs_nonneg _)
  have hγ_pos : 0 < max m M := lt_of_lt_of_le hnb.pos_m (le_max_left m M)
  have hpt : ∀ᵐ x ∂P₀.restrict S,
      (ε / max m M) * (relPerturb ε P₁ P₀ x) ^ 2 ≤ |(P₁.rnDeriv P₀ x).toReal - 1| := by
    filter_upwards [hnb.ae_bounded] with x hx
    have hdiff : |(P₁.rnDeriv P₀ x).toReal - 1| = ε * |relPerturb ε P₁ P₀ x| := by
      rw [relPerturb_def, abs_mul, abs_inv, abs_of_pos hnb.pos_eps, ← mul_assoc,
        mul_inv_cancel₀ hnb.pos_eps.ne', one_mul]
    have habs : |relPerturb ε P₁ P₀ x| ≤ max m M :=
      abs_le.mpr ⟨by linarith [le_max_left m M, hx.1], hx.2.trans (le_max_right m M)⟩
    rw [hdiff, ← sq_abs (relPerturb ε P₁ P₀ x), sq, div_mul_eq_mul_div,
      div_le_iff₀ hγ_pos]
    calc ε * (|relPerturb ε P₁ P₀ x| * |relPerturb ε P₁ P₀ x|)
        ≤ ε * (|relPerturb ε P₁ P₀ x| * max m M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left habs (abs_nonneg _)) hnb.pos_eps.le
      _ = ε * |relPerturb ε P₁ P₀ x| * max m M := by ring
  have hS_int_sq : IntegrableOn (fun x ↦ (ε / max m M) * (relPerturb ε P₁ P₀ x) ^ 2) S P₀ :=
    ((integrable_relPerturb_sq_of_chiSqDiv_ne_top ε hnb.chiSq_ne_top).const_mul _).integrableOn
  have hS_ge : (ε / max m M) * deltaPi ε P₁ P₀ S ≤
      ∫ x in S, |(P₁.rnDeriv P₀ x).toReal - 1| ∂P₀ := by
    rw [deltaPi_def, ← integral_const_mul]
    exact integral_mono_ae hS_int_sq hint_abs.integrableOn hpt
  have hδ_le := hnb.deltaPi_gt_and_le.1.le
  have hcomb : (ε / max m M) * ((1 - cTilde) * deltaCoeff ε P₁ P₀) ≤
      2 * ProbabilityTheory.probTvDist P₁ P₀ := by
    have := (mul_le_mul_of_nonneg_left hδ_le (div_nonneg hnb.pos_eps.le hγ_pos.le)).trans
      (hS_ge.trans hS_le_full)
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb hγ_pos.le
  have heq : (1 - cTilde) * deltaCoeff ε P₁ P₀ * ε =
      (ε / max m M) * ((1 - cTilde) * deltaCoeff ε P₁ P₀) * max m M := by
    field_simp [hγ_pos.ne']
  rw [div_le_iff₀ (by positivity : 0 < 2 * max m M), heq]
  linarith

/-- **Repaired Theorem 1**: two-sided bound on $\varepsilon$ (with `deltaCoeff` in the lower-bound
denominator) and combined reverse Pinsker inequality for $D_2$ generators. -/
theorem theorem_one_reverse_pinsker {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1)
    {ε m M cTilde cHat c : ℝ} {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] {S : Set Ω}
    (hnb : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) (hmε : 0 < 1 - m * ε)
    (htail : tailTaylorRemainder g ε P₁ P₀ S ≤ cHat * deltaCoeff ε P₁ P₀)
    (hc : ε * gammaSup g ε m M / (3 * iteratedDeriv 2 g 1) ≤ c)
    (hfin : InformationTheory.fDiv g P₁ P₀ ≠ ⊤)
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) ∨ ∀ᵐ x ∂P₀, 0 < (P₁.rnDeriv P₀ x).toReal) :
    Real.sqrt (2 * (InformationTheory.fDiv g P₁ P₀).toReal /
        (deltaCoeff ε P₁ P₀ * GUpperBound g c cHat)) ≤ ε ∧
      ε ≤ 2 * max m M * ProbabilityTheory.probTvDist P₁ P₀ /
        ((1 - cTilde) * deltaCoeff ε P₁ P₀) ∧
      Real.sqrt ((1 - cTilde) ^ 2 * deltaCoeff ε P₁ P₀ *
          (InformationTheory.fDiv g P₁ P₀).toReal /
          (2 * (max m M) ^ 2 * GUpperBound g c cHat)) ≤
        ProbabilityTheory.probTvDist P₁ P₀ := by
  have hD_pos : 0 < (InformationTheory.fDiv g P₁ P₀).toReal :=
    fDiv_toReal_pos_of_chiSqDivReal_pos hg hg2 hfin hnb.ac hnb.chiSqDivReal_pos h0
  have hupp := fDiv_toReal_le_upper_genQuasiEps hg hg2 hnb hmε htail hc hfin h0
  have hΔ_pos : 0 < deltaCoeff ε P₁ P₀ := hnb.deltaCoeff_pos
  have hG_pos : 0 < GUpperBound g c cHat := by
    by_contra hle; push Not at hle
    have : GUpperBound g c cHat * deltaCoeff ε P₁ P₀ * ε ^ 2 / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle hΔ_pos.le)
          (sq_nonneg ε)) zero_le_two
    linarith
  have h1 : Real.sqrt (2 * (InformationTheory.fDiv g P₁ P₀).toReal /
      (deltaCoeff ε P₁ P₀ * GUpperBound g c cHat)) ≤ ε := by
    rw [Real.sqrt_le_iff]
    refine ⟨hnb.pos_eps.le, ?_⟩
    rw [div_le_iff₀ (mul_pos hΔ_pos hG_pos)]
    linarith
  have hcT_pos : 0 < 1 - cTilde := sub_pos.mpr hnb.cTilde_lt_one
  have hγ_pos : 0 < max m M := lt_of_lt_of_le hnb.pos_m (le_max_left m M)
  have htv := lower_probTvDist_genQuasiEps hnb
  have h2 : ε ≤ 2 * max m M * ProbabilityTheory.probTvDist P₁ P₀ /
      ((1 - cTilde) * deltaCoeff ε P₁ P₀) := by
    rw [le_div_iff₀ (mul_pos hcT_pos hΔ_pos)]
    have := mul_le_mul_of_nonneg_right htv (by positivity : 0 ≤ 2 * max m M)
    rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
  have h3 : Real.sqrt ((1 - cTilde) ^ 2 * deltaCoeff ε P₁ P₀ *
      (InformationTheory.fDiv g P₁ P₀).toReal /
      (2 * (max m M) ^ 2 * GUpperBound g c cHat)) ≤ ProbabilityTheory.probTvDist P₁ P₀ := by
    rw [Real.sqrt_le_iff]
    refine ⟨probTvDist_nonneg P₁ P₀, ?_⟩
    have hε_le := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1.trans h2) 2
    rw [Real.sq_sqrt (by positivity), div_pow,
      div_le_div_iff₀ (mul_pos hΔ_pos hG_pos) (sq_pos_of_pos (mul_pos hcT_pos hΔ_pos))] at hε_le
    have hfact : (2 * deltaCoeff ε P₁ P₀) *
        ((1 - cTilde) ^ 2 * deltaCoeff ε P₁ P₀ * (InformationTheory.fDiv g P₁ P₀).toReal) ≤
        (2 * deltaCoeff ε P₁ P₀) * (ProbabilityTheory.probTvDist P₁ P₀ ^ 2 *
          (2 * (max m M) ^ 2 * GUpperBound g c cHat)) := by
      linarith
    have hcle := (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * deltaCoeff ε P₁ P₀)).mp hfact
    rwa [div_le_iff₀ (by positivity)]
  exact ⟨h1, h2, h3⟩

/-- Specialization of `theorem_one_reverse_pinsker` when `tailTaylorRemainder ≤ 0` (`cHat = 0`). -/
theorem theorem_one_reverse_pinsker_of_tail_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1)
    {ε m M cTilde c : ℝ} {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] {S : Set Ω}
    (hnb : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) (hmε : 0 < 1 - m * ε)
    (htail : tailTaylorRemainder g ε P₁ P₀ S ≤ 0)
    (hc : ε * gammaSup g ε m M / (3 * iteratedDeriv 2 g 1) ≤ c)
    (hfin : InformationTheory.fDiv g P₁ P₀ ≠ ⊤)
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) ∨ ∀ᵐ x ∂P₀, 0 < (P₁.rnDeriv P₀ x).toReal) :
    Real.sqrt (2 * (InformationTheory.fDiv g P₁ P₀).toReal /
        (deltaCoeff ε P₁ P₀ * ((1 + c) * iteratedDeriv 2 g 1))) ≤ ε ∧
      ε ≤ 2 * max m M * ProbabilityTheory.probTvDist P₁ P₀ /
        ((1 - cTilde) * deltaCoeff ε P₁ P₀) ∧
      Real.sqrt ((1 - cTilde) ^ 2 * deltaCoeff ε P₁ P₀ *
          (InformationTheory.fDiv g P₁ P₀).toReal /
          (2 * (max m M) ^ 2 * ((1 + c) * iteratedDeriv 2 g 1))) ≤
        ProbabilityTheory.probTvDist P₁ P₀ := by
  simpa [GUpperBound_zero] using theorem_one_reverse_pinsker hg hg2 hnb hmε
    (htail.trans_eq (zero_mul _).symm) hc hfin h0

end TheoremOne

/-! ### Theorem 2: Repaired Lower Bound and Ratio Sandwich -/

section TheoremTwo

/-- Repaired lower bound factor $G'_g(x_1, x_3) = (1 + x_1) g''(1) + x_3$ (without the invalid
$(1 - \tilde{c})$ multiplier on negative $x_1$, and retaining $x_3$ unconditionally). -/
noncomputable def GLowerBound (g : ℝ → ℝ) (x₁ x₃ : ℝ) : ℝ :=
  (1 + x₁) * iteratedDeriv 2 g 1 + x₃

/-- Definitional unfolding of `GLowerBound`. -/
theorem GLowerBound_def (g : ℝ → ℝ) (x₁ x₃ : ℝ) :
    GLowerBound g x₁ x₃ = (1 + x₁) * iteratedDeriv 2 g 1 + x₃ := rfl

/-- Specialization of `GLowerBound` at `x₃ = 0`. -/
@[simp, grind =]
theorem GLowerBound_zero (g : ℝ → ℝ) (x₁ : ℝ) :
    GLowerBound g x₁ 0 = (1 + x₁) * iteratedDeriv 2 g 1 := by simp [GLowerBound_def]

/-- Repaired lower bound on `(fDiv g P₁ P₀).toReal` in a generalized
quasi-$\varepsilon_{(M,m)}$-neighborhood. -/
theorem fDiv_toReal_ge_lower_genQuasiEps {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1)
    {ε m M cTilde cHatPrime cBar : ℝ} {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] {S : Set Ω}
    (hnb : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) (hmε : 0 < 1 - m * ε)
    (htail : cHatPrime * deltaCoeff ε P₁ P₀ ≤ tailTaylorRemainder g ε P₁ P₀ S)
    (hc : cBar ≤ ε * gammaInf g ε m M / (3 * iteratedDeriv 2 g 1))
    (hfin : InformationTheory.fDiv g P₁ P₀ ≠ ⊤)
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) ∨ ∀ᵐ x ∂P₀, 0 < (P₁.rnDeriv P₀ x).toReal) :
    GLowerBound g cBar cHatPrime * deltaCoeff ε P₁ P₀ * ε ^ 2 / 2 ≤
      (InformationTheory.fDiv g P₁ P₀).toReal := by
  have hdecomp := fDiv_toReal_eq_deltaCoeff_add_remainder hg hnb.pos_eps.ne' hfin hnb.chiSq_ne_top
    hnb.ac hnb.measurable_pi h0
  have hS_ge := (setIntegral_cubicRem_bounds hg hnb.pos_eps hnb.pos_m hnb.pos_M hmε hfin
    hnb.chiSq_ne_top hnb.ac h0 hnb.ae_bounded).1
  have hc_np : cBar ≤ 0 := hc.trans
    (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hnb.pos_eps.le
        (gammaInf_nonpos g hnb.pos_eps hnb.pos_m hnb.pos_M)) (by positivity))
  have hgamma_ge : 3 * cBar * iteratedDeriv 2 g 1 ≤ ε * gammaInf g ε m M := by
    have := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 3 * iteratedDeriv 2 g 1)
    rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
  have hS_ge' : (ε ^ 2 / 2) * (cBar * iteratedDeriv 2 g 1) * deltaCoeff ε P₁ P₀ ≤
      ∫ x in S, cubicRem g P₁ P₀ x ∂P₀ := by
    have h1 : (1 / 6 : ℝ) * ε ^ 2 * (3 * cBar * iteratedDeriv 2 g 1) * deltaPi ε P₁ P₀ S ≤
        (1 / 6 : ℝ) * ε ^ 3 * gammaInf g ε m M * deltaPi ε P₁ P₀ S := by
      rw [show (1 / 6 : ℝ) * ε ^ 3 * gammaInf g ε m M =
        (1 / 6 : ℝ) * ε ^ 2 * (ε * gammaInf g ε m M) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgamma_ge (by positivity)) (deltaPi_nonneg ε P₁ P₀ S)
    have h2 : (1 / 6 : ℝ) * ε ^ 2 * (3 * cBar * iteratedDeriv 2 g 1) * deltaPi ε P₁ P₀ S =
        (ε ^ 2 / 2) * (cBar * iteratedDeriv 2 g 1) * deltaPi ε P₁ P₀ S := by ring
    have h3 : (ε ^ 2 / 2) * (cBar * iteratedDeriv 2 g 1) * deltaCoeff ε P₁ P₀ ≤
        (ε ^ 2 / 2) * (cBar * iteratedDeriv 2 g 1) * deltaPi ε P₁ P₀ S :=
      mul_le_mul_of_nonpos_left hnb.deltaPi_gt_and_le.2
        (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonpos_of_nonneg hc_np hg2.le))
    exact (h3.trans (h2 ▸ h1)).trans hS_ge
  have htail_ge : (ε ^ 2 / 2) * cHatPrime * deltaCoeff ε P₁ P₀ ≤
      (ε ^ 2 / 2) * tailTaylorRemainder g ε P₁ P₀ S := by
    have := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ ε ^ 2 / 2)
    linarith
  change (InformationTheory.fDiv g P₁ P₀).toReal =
    (ε ^ 2 / 2) * iteratedDeriv 2 g 1 * deltaCoeff ε P₁ P₀ +
      ∫ x in S, cubicRem g P₁ P₀ x ∂P₀ + (ε ^ 2 / 2) * tailTaylorRemainder g ε P₁ P₀ S at hdecomp
  rw [hdecomp, GLowerBound_def]; linarith

/-- Specialization of `fDiv_toReal_ge_lower_genQuasiEps` when `0 ≤ tailTaylorRemainder`
(`cHatPrime = 0`). -/
theorem fDiv_toReal_ge_lower_of_tail_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1)
    {ε m M cTilde cBar : ℝ} {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] {S : Set Ω}
    (hnb : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) (hmε : 0 < 1 - m * ε)
    (htail : 0 ≤ tailTaylorRemainder g ε P₁ P₀ S)
    (hc : cBar ≤ ε * gammaInf g ε m M / (3 * iteratedDeriv 2 g 1))
    (hfin : InformationTheory.fDiv g P₁ P₀ ≠ ⊤)
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) ∨ ∀ᵐ x ∂P₀, 0 < (P₁.rnDeriv P₀ x).toReal) :
    (1 + cBar) * iteratedDeriv 2 g 1 * deltaCoeff ε P₁ P₀ * ε ^ 2 / 2 ≤
      (InformationTheory.fDiv g P₁ P₀).toReal := by
  simpa [GLowerBound_zero] using fDiv_toReal_ge_lower_genQuasiEps hg hg2 hnb hmε
    (cHatPrime := 0) (by simpa using htail) hc hfin h0

/-- **Repaired Theorem 2**: two-sided $f$-divergence ratio sandwich between any two $D_2$ generators
on a generalized quasi-$\varepsilon_{(M,m)}$-neighborhood. -/
theorem theorem_two_ratio_bounds {Ω : Type*} [MeasurableSpace Ω]
    {g₁ g₂ : ℝ → ℝ} (hg₁ : IsD2Generator g₁) (hg₂ : IsD2Generator g₂)
    (hg₁_pos : 0 < iteratedDeriv 2 g₁ 1) (hg₂_pos : 0 < iteratedDeriv 2 g₂ 1)
    {ε m M cTilde cHatPrime₁ cHat₁ cHatPrime₂ cHat₂ cBar₁ c₁ cBar₂ c₂ : ℝ}
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] {S : Set Ω}
    (hnb : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) (hmε : 0 < 1 - m * ε)
    (hrem₁ : GenQuasiEpsRemainderBound g₁ ε cHatPrime₁ cHat₁ P₁ P₀ S)
    (hrem₂ : GenQuasiEpsRemainderBound g₂ ε cHatPrime₂ cHat₂ P₁ P₀ S)
    (hc₁_lo : cBar₁ ≤ ε * gammaInf g₁ ε m M / (3 * iteratedDeriv 2 g₁ 1))
    (hc₁_hi : ε * gammaSup g₁ ε m M / (3 * iteratedDeriv 2 g₁ 1) ≤ c₁)
    (hc₂_lo : cBar₂ ≤ ε * gammaInf g₂ ε m M / (3 * iteratedDeriv 2 g₂ 1))
    (hc₂_hi : ε * gammaSup g₂ ε m M / (3 * iteratedDeriv 2 g₂ 1) ≤ c₂)
    (hL₂ : 0 < GLowerBound g₂ cBar₂ cHatPrime₂)
    (hfin₁ : InformationTheory.fDiv g₁ P₁ P₀ ≠ ⊤)
    (hfin₂ : InformationTheory.fDiv g₂ P₁ P₀ ≠ ⊤)
    (h0₁ : Tendsto g₁ (𝓝[>] 0) (𝓝 (g₁ 0)) ∨ ∀ᵐ x ∂P₀, 0 < (P₁.rnDeriv P₀ x).toReal)
    (h0₂ : Tendsto g₂ (𝓝[>] 0) (𝓝 (g₂ 0)) ∨ ∀ᵐ x ∂P₀, 0 < (P₁.rnDeriv P₀ x).toReal) :
    GLowerBound g₁ cBar₁ cHatPrime₁ / GUpperBound g₂ c₂ cHat₂ ≤
        (InformationTheory.fDiv g₁ P₁ P₀).toReal / (InformationTheory.fDiv g₂ P₁ P₀).toReal ∧
      (InformationTheory.fDiv g₁ P₁ P₀).toReal / (InformationTheory.fDiv g₂ P₁ P₀).toReal ≤
        GUpperBound g₁ c₁ cHat₁ / GLowerBound g₂ cBar₂ cHatPrime₂ := by
  have h1_lo := fDiv_toReal_ge_lower_genQuasiEps hg₁ hg₁_pos hnb hmε hrem₁.lower_le hc₁_lo hfin₁ h0₁
  have h1_hi := fDiv_toReal_le_upper_genQuasiEps hg₁ hg₁_pos hnb hmε hrem₁.le_upper hc₁_hi hfin₁ h0₁
  have h2_lo := fDiv_toReal_ge_lower_genQuasiEps hg₂ hg₂_pos hnb hmε hrem₂.lower_le hc₂_lo hfin₂ h0₂
  have h2_hi := fDiv_toReal_le_upper_genQuasiEps hg₂ hg₂_pos hnb hmε hrem₂.le_upper hc₂_hi hfin₂ h0₂
  set K : ℝ := deltaCoeff ε P₁ P₀ * ε ^ 2 / 2
  have hK_pos : 0 < K := by positivity [hnb.deltaCoeff_pos, hnb.pos_eps]
  have h1_lo' : GLowerBound g₁ cBar₁ cHatPrime₁ * K ≤ (InformationTheory.fDiv g₁ P₁ P₀).toReal := by
    dsimp only [K]; linarith
  have h1_hi' : (InformationTheory.fDiv g₁ P₁ P₀).toReal ≤ GUpperBound g₁ c₁ cHat₁ * K := by
    dsimp only [K]; linarith
  have h2_lo' : GLowerBound g₂ cBar₂ cHatPrime₂ * K ≤ (InformationTheory.fDiv g₂ P₁ P₀).toReal := by
    dsimp only [K]; linarith
  have h2_hi' : (InformationTheory.fDiv g₂ P₁ P₀).toReal ≤ GUpperBound g₂ c₂ cHat₂ * K := by
    dsimp only [K]; linarith
  have hD₂_pos : 0 < (InformationTheory.fDiv g₂ P₁ P₀).toReal :=
    lt_of_lt_of_le (mul_pos hL₂ hK_pos) h2_lo'
  have hG₂_pos : 0 < GUpperBound g₂ c₂ cHat₂ := by
    by_contra hle; push Not at hle
    exact (lt_of_lt_of_le hD₂_pos h2_hi').not_ge (mul_nonpos_of_nonpos_of_nonneg hle hK_pos.le)
  refine ⟨?_, ?_⟩
  · rcases le_total 0 (GLowerBound g₁ cBar₁ cHatPrime₁) with h | h
    · rw [div_le_div_iff₀ hG₂_pos hD₂_pos]
      calc GLowerBound g₁ cBar₁ cHatPrime₁ * (InformationTheory.fDiv g₂ P₁ P₀).toReal
          ≤ GLowerBound g₁ cBar₁ cHatPrime₁ * (GUpperBound g₂ c₂ cHat₂ * K) :=
            mul_le_mul_of_nonneg_left h2_hi' h
        _ = (GLowerBound g₁ cBar₁ cHatPrime₁ * K) * GUpperBound g₂ c₂ cHat₂ := by ring
        _ ≤ (InformationTheory.fDiv g₁ P₁ P₀).toReal * GUpperBound g₂ c₂ cHat₂ :=
            mul_le_mul_of_nonneg_right h1_lo' hG₂_pos.le
    · exact (div_nonpos_of_nonpos_of_nonneg h hG₂_pos.le).trans
        (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  · rw [div_le_div_iff₀ hD₂_pos hL₂]
    have hG₁_nn : 0 ≤ GUpperBound g₁ c₁ cHat₁ := by
      by_contra hlt; push Not at hlt
      have hD₁_nn : 0 ≤ (InformationTheory.fDiv g₁ P₁ P₀).toReal := ENNReal.toReal_nonneg
      have : GUpperBound g₁ c₁ cHat₁ * K < 0 := mul_neg_of_neg_of_pos hlt hK_pos
      linarith
    calc (InformationTheory.fDiv g₁ P₁ P₀).toReal * GLowerBound g₂ cBar₂ cHatPrime₂
        ≤ (GUpperBound g₁ c₁ cHat₁ * K) * GLowerBound g₂ cBar₂ cHatPrime₂ :=
          mul_le_mul_of_nonneg_right h1_hi' hL₂.le
      _ = GUpperBound g₁ c₁ cHat₁ * (GLowerBound g₂ cBar₂ cHatPrime₂ * K) := by ring
      _ ≤ GUpperBound g₁ c₁ cHat₁ * (InformationTheory.fDiv g₂ P₁ P₀).toReal :=
          mul_le_mul_of_nonneg_left h2_lo' hG₁_nn

/-- Asymptotic ratio limit Remark: as `(m, M) → (0⁺, 0⁺)` and the tail parameters vanish, both the
lower and upper bounds in `theorem_two_ratio_bounds` converge to `g₁''(1) / g₂''(1)`. -/
theorem tendsto_theorem_two_ratio_bounds {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiffOn ℝ 3 g₁ (Set.Ioi 0)) (hg₂ : ContDiffOn ℝ 3 g₂ (Set.Ioi 0))
    (hg₂_pos : 0 < iteratedDeriv 2 g₂ 1) {ε : ℝ} (hε : 0 < ε) :
    let F : ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦
      GLowerBound g₁ (ε * gammaInf g₁ ε q.1 q.2.1 / (3 * iteratedDeriv 2 g₁ 1)) q.2.2.1 /
        GUpperBound g₂ (ε * gammaSup g₂ ε q.1 q.2.1 / (3 * iteratedDeriv 2 g₂ 1)) q.2.2.2
    let G : ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦
      GUpperBound g₁ (ε * gammaSup g₁ ε q.1 q.2.1 / (3 * iteratedDeriv 2 g₁ 1)) q.2.2.1 /
        GLowerBound g₂ (ε * gammaInf g₂ ε q.1 q.2.1 / (3 * iteratedDeriv 2 g₂ 1)) q.2.2.2
    let f₀ : Filter (ℝ × ℝ × ℝ × ℝ) := (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 (0 : ℝ) ×ˢ 𝓝 (0 : ℝ)
    Tendsto F f₀ (𝓝 (iteratedDeriv 2 g₁ 1 / iteratedDeriv 2 g₂ 1)) ∧
      Tendsto G f₀ (𝓝 (iteratedDeriv 2 g₁ 1 / iteratedDeriv 2 g₂ 1)) := by
  intro F G f₀
  have h1 := tendsto_gammaSup_and_gammaInf_nhdsGT_zero hg₁ hε
  have h2 := tendsto_gammaSup_and_gammaInf_nhdsGT_zero hg₂ hε
  have hp : Tendsto (fun q : ℝ × ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) f₀
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
    tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)
  have hc₁ : Tendsto (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.1) f₀ (𝓝 0) :=
    tendsto_fst.comp (tendsto_snd.comp tendsto_snd)
  have hc₂ : Tendsto (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2) f₀ (𝓝 0) :=
    tendsto_snd.comp (tendsto_snd.comp tendsto_snd)
  have hl {g : ℝ → ℝ} {H : ℝ × ℝ → ℝ} {T : ℝ × ℝ × ℝ × ℝ → ℝ}
      (hH : Tendsto H ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 0))
      (hT : Tendsto T f₀ (𝓝 0)) :
      Tendsto (fun q : ℝ × ℝ × ℝ × ℝ ↦
        (1 + ε * H (q.1, q.2.1) / (3 * iteratedDeriv 2 g 1)) * iteratedDeriv 2 g 1 + T q)
        f₀ (𝓝 (iteratedDeriv 2 g 1)) := by
    simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_const_nhds (x := ε)).mul (hH.comp hp)).div_const _)).mul_const
      (iteratedDeriv 2 g 1)).add hT)
  have hF := (hl (g := g₁) h1.2 hc₁).div (hl (g := g₂) h2.1 hc₂) hg₂_pos.ne'
  have hG := (hl (g := g₁) h1.1 hc₁).div (hl (g := g₂) h2.2 hc₂) hg₂_pos.ne'
  simpa [F, G, GLowerBound_def, GUpperBound_def] using ⟨hF, hG⟩

end TheoremTwo

/-! ### Corollaries 1 & 2 and Remark 4 (Local Neighborhood) -/

section CorollariesAndRemarks

/-- In a local quasi-$\varepsilon$-neighborhood with `0 < 1 - m * ε`, the density ratio is
strictly positive `P₀`-a.e. -/
theorem IsInLocalQuasiEps.ae_rnDeriv_pos {Ω : Type*} [MeasurableSpace Ω]
    {ε m M : ℝ} {P₁ P₀ : Measure Ω} (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε) :
    ∀ᵐ x ∂P₀, 0 < (P₁.rnDeriv P₀ x).toReal := by
  filter_upwards [h.ae_bounded] with x hx
  have hr : (P₁.rnDeriv P₀ x).toReal = 1 + ε * relPerturb ε P₁ P₀ x := by
    rw [relPerturb_def, ← mul_assoc, mul_inv_cancel₀ h.pos_eps.ne', one_mul]; ring
  rw [hr]; linarith [mul_le_mul_of_nonneg_left hx.1 h.pos_eps.le]

/-- In a local quasi-$\varepsilon$-neighborhood with `0 < 1 - m * ε`, every `IsD2Generator g`
yields a finite `fDiv g P₁ P₀ ≠ ⊤`. -/
theorem IsInLocalQuasiEps.fDiv_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) {ε m M : ℝ} {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε) :
    InformationTheory.fDiv g P₁ P₀ ≠ ⊤ := by
  let φ : ℝ → ℝ := fun t ↦ g t - deriv g 1 * (t - 1)
  have hcont : ContinuousOn φ (Set.Icc (1 - m * ε) (1 + M * ε)) :=
    (hg.contDiff.continuousOn.mono fun t (ht : t ∈ Set.Icc (1 - m * ε) (1 + M * ε)) ↦
      lt_of_lt_of_le hmε ht.1).sub (by fun_prop)
  obtain ⟨B, hB⟩ := (isCompact_Icc.bddAbove_image hcont).mono (Set.Subset.rfl)
  rw [fDiv_eq_lintegral_ofReal_sub_deriv hg h.ac (Or.inr (h.ae_rnDeriv_pos hmε))]
  have hae_le : (fun x ↦ ENNReal.ofReal (φ (P₁.rnDeriv P₀ x).toReal)) ≤ᵐ[P₀]
      fun _ ↦ ENNReal.ofReal B := by
    filter_upwards [h.ae_bounded] with x hx
    have hr : (P₁.rnDeriv P₀ x).toReal = 1 + ε * relPerturb ε P₁ P₀ x := by
      rw [relPerturb_def, ← mul_assoc, mul_inv_cancel₀ h.pos_eps.ne', one_mul]; ring
    have hmem : (P₁.rnDeriv P₀ x).toReal ∈ Set.Icc (1 - m * ε) (1 + M * ε) := by
      rw [hr]
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hx.1 h.pos_eps.le],
        by linarith [mul_le_mul_of_nonneg_left hx.2 h.pos_eps.le]⟩
    exact ENNReal.ofReal_le_ofReal (hB ⟨_, hmem, rfl⟩)
  refine ((lintegral_mono_ae hae_le).trans_lt ?_).ne
  rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top

/-- Two-sided local Taylor bounds under `IsInLocalQuasiEps`. -/
theorem IsInLocalQuasiEps.fDiv_toReal_bounds {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1)
    {ε m M cBar c : ℝ} {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε)
    (hc_lo : cBar ≤ ε * gammaInf g ε m M / (3 * iteratedDeriv 2 g 1))
    (hc_hi : ε * gammaSup g ε m M / (3 * iteratedDeriv 2 g 1) ≤ c) :
    (1 + cBar) * iteratedDeriv 2 g 1 * deltaCoeff ε P₁ P₀ * ε ^ 2 / 2 ≤
        (InformationTheory.fDiv g P₁ P₀).toReal ∧
      (InformationTheory.fDiv g P₁ P₀).toReal ≤
        (1 + c) * iteratedDeriv 2 g 1 * deltaCoeff ε P₁ P₀ * ε ^ 2 / 2 := by
  have hfin := h.fDiv_ne_top hg hmε
  have hpos := h.ae_rnDeriv_pos hmε
  have htot := fDiv_toReal_eq_integral_sub_deriv hg hfin h.ac (Or.inr hpos)
  have hφ_int := integrable_sub_deriv_of_fDiv_ne_top hg hfin h.ac (Or.inr hpos)
  have hq_int : Integrable
      (fun x ↦ (1 / 2 : ℝ) * iteratedDeriv 2 g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2) P₀ :=
    (integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top h.chiSq_ne_top).2.const_mul _
  have hrem_int : Integrable (cubicRem g P₁ P₀) P₀ := by
    refine (hφ_int.sub hq_int).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply, cubicRem]; rw [hg.one]; ring
  have hsplit : (InformationTheory.fDiv g P₁ P₀).toReal =
      (ε ^ 2 / 2) * iteratedDeriv 2 g 1 * deltaCoeff ε P₁ P₀ + ∫ x, cubicRem g P₁ P₀ x ∂P₀ := by
    have heq : (fun x ↦ g (P₁.rnDeriv P₀ x).toReal - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1)) =
        fun x ↦ (1 / 2) * iteratedDeriv 2 g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 +
          cubicRem g P₁ P₀ x := by
      ext x; dsimp only [cubicRem]; rw [hg.one]; ring
    rw [htot, heq, integral_add hq_int hrem_int, integral_const_mul,
      ← chiSqDivReal_eq_integral_of_ac h.chiSq_ne_top,
      ← eps_sq_mul_deltaCoeff_eq_chiSqDivReal h.pos_eps.ne' h.chiSq_ne_top]
    ring
  have hbd := setIntegral_cubicRem_bounds hg h.pos_eps h.pos_m h.pos_M hmε hfin h.chiSq_ne_top
    h.ac (Or.inr hpos) (S := Set.univ) (ae_restrict_of_ae h.ae_bounded)
  have hδ_univ : deltaPi ε P₁ P₀ Set.univ = deltaCoeff ε P₁ P₀ := by
    rw [deltaPi_def, setIntegral_univ, deltaCoeff_def]
  rw [setIntegral_univ, hδ_univ] at hbd
  have hγ_lo : 3 * cBar * iteratedDeriv 2 g 1 ≤ ε * gammaInf g ε m M := by
    have := mul_le_mul_of_nonneg_right hc_lo (by positivity : 0 ≤ 3 * iteratedDeriv 2 g 1)
    rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
  have hγ_hi : ε * gammaSup g ε m M ≤ 3 * c * iteratedDeriv 2 g 1 := by
    have := mul_le_mul_of_nonneg_right hc_hi (by positivity : 0 ≤ 3 * iteratedDeriv 2 g 1)
    rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
  have hΔ_nn : 0 ≤ deltaCoeff ε P₁ P₀ := deltaCoeff_nonneg ε P₁ P₀
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · have hmul : (1 / 6 : ℝ) * ε ^ 2 * (3 * cBar * iteratedDeriv 2 g 1) * deltaCoeff ε P₁ P₀ ≤
        (1 / 6 : ℝ) * ε ^ 3 * gammaInf g ε m M * deltaCoeff ε P₁ P₀ := by
      rw [show (1 / 6 : ℝ) * ε ^ 3 * gammaInf g ε m M =
        (1 / 6 : ℝ) * ε ^ 2 * (ε * gammaInf g ε m M) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_lo (by positivity)) hΔ_nn
    linarith [hbd.1]
  · have hmul : (1 / 6 : ℝ) * ε ^ 3 * gammaSup g ε m M * deltaCoeff ε P₁ P₀ ≤
        (1 / 6 : ℝ) * ε ^ 2 * (3 * c * iteratedDeriv 2 g 1) * deltaCoeff ε P₁ P₀ := by
      rw [show (1 / 6 : ℝ) * ε ^ 3 * gammaSup g ε m M =
        (1 / 6 : ℝ) * ε ^ 2 * (ε * gammaSup g ε m M) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_hi (by positivity)) hΔ_nn
    linarith [hbd.2]

/-- **Corollary 1**: in a local quasi-$\varepsilon$-neighborhood, lower bound on `probTvDist`,
upper bound on `(fDiv g P₁ P₀).toReal`, and reverse Pinsker inequality. -/
theorem local_reverse_pinsker {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1)
    {ε m M c : ℝ} {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε)
    (hc : ε * gammaSup g ε m M / (3 * iteratedDeriv 2 g 1) ≤ c) :
    deltaCoeff ε P₁ P₀ * ε / (2 * max m M) ≤ ProbabilityTheory.probTvDist P₁ P₀ ∧
      (InformationTheory.fDiv g P₁ P₀).toReal ≤
        (1 + c) * iteratedDeriv 2 g 1 * deltaCoeff ε P₁ P₀ * ε ^ 2 / 2 ∧
      Real.sqrt (deltaCoeff ε P₁ P₀ * (InformationTheory.fDiv g P₁ P₀).toReal /
          (2 * (1 + c) * iteratedDeriv 2 g 1 * (max m M) ^ 2)) ≤
        ProbabilityTheory.probTvDist P₁ P₀ := by
  have hγ_pos : 0 < max m M := lt_of_lt_of_le h.pos_m (le_max_left m M)
  have htv_eq : ProbabilityTheory.probTvDist P₁ P₀ =
      (1 / 2 : ℝ) * ∫ x, |(P₁.rnDeriv P₀ x).toReal - 1| ∂P₀ := by
    rw [ProbabilityTheory.probTvDist_def,
      MeasureTheory.tvDist_eq_integral_abs_rnDeriv_of_ac h.ac]
    congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ abs_sub_comm _ _)
  have hint_abs : Integrable (fun x ↦ |(P₁.rnDeriv P₀ x).toReal - 1|) P₀ :=
    (Measure.integrable_toReal_rnDeriv.sub (integrable_const 1)).abs
  have hpt : ∀ᵐ x ∂P₀,
      (ε / max m M) * (relPerturb ε P₁ P₀ x) ^ 2 ≤ |(P₁.rnDeriv P₀ x).toReal - 1| := by
    filter_upwards [h.ae_bounded] with x hx
    have hdiff : |(P₁.rnDeriv P₀ x).toReal - 1| = ε * |relPerturb ε P₁ P₀ x| := by
      rw [relPerturb_def, abs_mul, abs_inv, abs_of_pos h.pos_eps, ← mul_assoc,
        mul_inv_cancel₀ h.pos_eps.ne', one_mul]
    have habs : |relPerturb ε P₁ P₀ x| ≤ max m M :=
      abs_le.mpr ⟨by linarith [le_max_left m M, hx.1], hx.2.trans (le_max_right m M)⟩
    rw [hdiff, ← sq_abs (relPerturb ε P₁ P₀ x), sq, div_mul_eq_mul_div, div_le_iff₀ hγ_pos]
    calc ε * (|relPerturb ε P₁ P₀ x| * |relPerturb ε P₁ P₀ x|)
        ≤ ε * (|relPerturb ε P₁ P₀ x| * max m M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs (abs_nonneg _)) h.pos_eps.le
      _ = ε * |relPerturb ε P₁ P₀ x| * max m M := by ring
  have htv : deltaCoeff ε P₁ P₀ * ε / (2 * max m M) ≤ ProbabilityTheory.probTvDist P₁ P₀ := by
    have hint_sq : Integrable (fun x ↦ (ε / max m M) * (relPerturb ε P₁ P₀ x) ^ 2) P₀ :=
      (integrable_relPerturb_sq_of_chiSqDiv_ne_top ε h.chiSq_ne_top).const_mul _
    have hle := integral_mono_ae hint_sq hint_abs hpt
    rw [integral_const_mul, ← deltaCoeff_def] at hle
    have hcomb : (ε / max m M) * deltaCoeff ε P₁ P₀ ≤ 2 * ProbabilityTheory.probTvDist P₁ P₀ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcomb hγ_pos.le
    have heq : deltaCoeff ε P₁ P₀ * ε = (ε / max m M) * deltaCoeff ε P₁ P₀ * max m M := by
      field_simp [hγ_pos.ne']
    rw [div_le_iff₀ (by positivity : 0 < 2 * max m M), heq]
    linarith
  have hD := (h.fDiv_toReal_bounds hg hg2 hmε le_rfl hc).2
  have hc_nn : 0 ≤ c :=
    (div_nonneg (mul_nonneg h.pos_eps.le (gammaSup_nonneg g h.pos_eps h.pos_m h.pos_M))
      (by positivity)).trans hc
  have hden_pos : 0 < 2 * (1 + c) * iteratedDeriv 2 g 1 * (max m M) ^ 2 := by positivity
  have hrev : Real.sqrt (deltaCoeff ε P₁ P₀ * (InformationTheory.fDiv g P₁ P₀).toReal /
      (2 * (1 + c) * iteratedDeriv 2 g 1 * (max m M) ^ 2)) ≤
      ProbabilityTheory.probTvDist P₁ P₀ := by
    rw [Real.sqrt_le_iff]
    refine ⟨probTvDist_nonneg P₁ P₀, ?_⟩
    rw [div_le_iff₀ hden_pos]
    have h1 := mul_le_mul_of_nonneg_left hD (deltaCoeff_nonneg ε P₁ P₀)
    have h2 : deltaCoeff ε P₁ P₀ *
          ((1 + c) * iteratedDeriv 2 g 1 * deltaCoeff ε P₁ P₀ * ε ^ 2 / 2) =
        ((deltaCoeff ε P₁ P₀ * ε / (2 * max m M)) ^ 2) *
          (2 * (1 + c) * iteratedDeriv 2 g 1 * (max m M) ^ 2) := by
      field_simp [hγ_pos.ne']
    have h3 : (deltaCoeff ε P₁ P₀ * ε / (2 * max m M)) ^ 2 ≤
        ProbabilityTheory.probTvDist P₁ P₀ ^ 2 :=
      pow_le_pow_left₀ (by positivity [deltaCoeff_nonneg ε P₁ P₀, h.pos_eps]) htv 2
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right h3 hden_pos.le)
  exact ⟨htv, hD, hrev⟩

/-- Local $\varepsilon$-sandwich (when `0 < chiSqDivReal P₁ P₀`):
$\sqrt{2 D_g / ((1 + c) g''(1) \Delta)} \le \varepsilon \le 2 \gamma TV / \Delta$. -/
theorem local_eps_sandwich {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1)
    {ε m M c : ℝ} {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε)
    (hchi : 0 < chiSqDivReal P₁ P₀)
    (hc : ε * gammaSup g ε m M / (3 * iteratedDeriv 2 g 1) ≤ c) :
    Real.sqrt (2 * (InformationTheory.fDiv g P₁ P₀).toReal /
        (iteratedDeriv 2 g 1 * deltaCoeff ε P₁ P₀ * (1 + c))) ≤ ε ∧
      ε ≤ 2 * max m M * ProbabilityTheory.probTvDist P₁ P₀ / deltaCoeff ε P₁ P₀ := by
  obtain ⟨htv, hD, _⟩ := local_reverse_pinsker hg hg2 h hmε hc
  have hΔ_pos : 0 < deltaCoeff ε P₁ P₀ := by
    rw [deltaCoeff_eq_chiSqDivReal_div h.pos_eps.ne' h.chiSq_ne_top]
    exact div_pos hchi (sq_pos_of_pos h.pos_eps)
  have hc_nn : 0 ≤ c :=
    (div_nonneg (mul_nonneg h.pos_eps.le (gammaSup_nonneg g h.pos_eps h.pos_m h.pos_M))
      (by positivity)).trans hc
  have hγ_pos : 0 < max m M := lt_of_lt_of_le h.pos_m (le_max_left m M)
  refine ⟨?_, ?_⟩
  · rw [Real.sqrt_le_iff]; refine ⟨h.pos_eps.le, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [le_div_iff₀ hΔ_pos]
    have := mul_le_mul_of_nonneg_right htv (by positivity : 0 ≤ 2 * max m M)
    rw [div_mul_cancel₀ _ (by positivity)] at this; linarith

/-- **Remark 4**: $\chi^2(P_1 \| P_0) \le 2 \gamma \varepsilon TV(P_1, P_0)$ in a local
quasi-$\varepsilon$-neighborhood. -/
theorem chiSqDivReal_le_two_mul_gamma_mul_eps_mul_probTvDist {Ω : Type*} [MeasurableSpace Ω]
    {ε m M : ℝ} {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) :
    chiSqDivReal P₁ P₀ ≤ 2 * max m M * ε * ProbabilityTheory.probTvDist P₁ P₀ := by
  have htv_eq : ProbabilityTheory.probTvDist P₁ P₀ =
      (1 / 2 : ℝ) * ∫ x, |(P₁.rnDeriv P₀ x).toReal - 1| ∂P₀ := by
    rw [ProbabilityTheory.probTvDist_def,
      MeasureTheory.tvDist_eq_integral_abs_rnDeriv_of_ac h.ac]
    congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ abs_sub_comm _ _)
  have hint_abs : Integrable (fun x ↦ |(P₁.rnDeriv P₀ x).toReal - 1|) P₀ :=
    (Measure.integrable_toReal_rnDeriv.sub (integrable_const 1)).abs
  have hint_sq := (integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top h.chiSq_ne_top).2
  have hpt : ∀ᵐ x ∂P₀,
      ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ≤ max m M * ε * |(P₁.rnDeriv P₀ x).toReal - 1| := by
    filter_upwards [h.ae_bounded] with x hx
    have hdiff : |(P₁.rnDeriv P₀ x).toReal - 1| = ε * |relPerturb ε P₁ P₀ x| := by
      rw [relPerturb_def, abs_mul, abs_inv, abs_of_pos h.pos_eps, ← mul_assoc,
        mul_inv_cancel₀ h.pos_eps.ne', one_mul]
    have habs : |relPerturb ε P₁ P₀ x| ≤ max m M :=
      abs_le.mpr ⟨by linarith [le_max_left m M, hx.1], hx.2.trans (le_max_right m M)⟩
    rw [← sq_abs ((P₁.rnDeriv P₀ x).toReal - 1), hdiff, sq]
    have := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left habs h.pos_eps.le).trans_eq (mul_comm _ _))
      (mul_nonneg h.pos_eps.le (abs_nonneg (relPerturb ε P₁ P₀ x)))
    linarith
  have hle := integral_mono_ae hint_sq (hint_abs.const_mul _) hpt
  rw [← chiSqDivReal_eq_integral_of_ac h.chiSq_ne_top, integral_const_mul,
    show ∫ x, |(P₁.rnDeriv P₀ x).toReal - 1| ∂P₀ =
      2 * ProbabilityTheory.probTvDist P₁ P₀ by linarith] at hle
  linarith

/-- **Remark 4**: $D_g(P_1 \| P_0) \le \frac{1 + c}{2} g''(1) \chi^2(P_1 \| P_0)$ in a local
quasi-$\varepsilon$-neighborhood. -/
theorem fDiv_toReal_le_half_mul_chiSqDivReal {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1)
    {ε m M c : ℝ} {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε)
    (hc : ε * gammaSup g ε m M / (3 * iteratedDeriv 2 g 1) ≤ c) :
    (InformationTheory.fDiv g P₁ P₀).toReal ≤
      ((1 + c) / 2) * iteratedDeriv 2 g 1 * chiSqDivReal P₁ P₀ := by
  have hD := (local_reverse_pinsker hg hg2 h hmε hc).2.1
  rw [← eps_sq_mul_deltaCoeff_eq_chiSqDivReal h.pos_eps.ne' h.chiSq_ne_top]
  linarith

/-- **Remark 4**: normalized quadratic coefficient satisfies `deltaCoeff / (max m M) ^ 2 ≤ 1`. -/
theorem deltaCoeff_div_sq_max_le_one {Ω : Type*} [MeasurableSpace Ω]
    {ε m M : ℝ} {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) :
    deltaCoeff ε P₁ P₀ / (max m M) ^ 2 ≤ 1 := by
  have hγ_pos : 0 < max m M := lt_of_lt_of_le h.pos_m (le_max_left m M)
  rw [div_le_one (sq_pos_of_pos hγ_pos),
    deltaCoeff_eq_chiSqDivReal_div h.pos_eps.ne' h.chiSq_ne_top,
    div_le_iff₀ (sq_pos_of_pos h.pos_eps)]
  linarith [h.chiSqDivReal_le]

/-- **Remark 4 (discrete tightness)**: $\max_i \frac{p_i - q_i}{q_i} \le
\frac{\max_i |p_i - q_i|}{\min_i q_i}$ for any finite nonempty alphabet with `∀ i, 0 < q i`. -/
theorem sup'_sub_div_le_sup'_abs_div_inf' {α : Type*} [Fintype α] [Nonempty α]
    (p q : α → ℝ) (hq : ∀ i : α, 0 < q i) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (p i - q i) / q i) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |p i - q i|) /
        Finset.univ.inf' Finset.univ_nonempty q := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty q
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty q := hi₀ ▸ hq i₀
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have h1 : p i - q i ≤ |p i - q i| := le_abs_self _
  have h2 : |p i - q i| ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ |p j - q j| :=
    Finset.le_sup' (fun j ↦ |p j - q j|) (Finset.mem_univ i)
  have h3 : Finset.univ.inf' Finset.univ_nonempty q ≤ q i :=
    Finset.inf'_le q (Finset.mem_univ i)
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ |p j - q j| :=
    (abs_nonneg _).trans h2
  exact (div_le_div_of_nonneg_right (h1.trans h2) (hq i).le).trans
    (div_le_div_of_nonneg_left hsup_nn hinf_pos h3)

/-- **Corollary 2**: two-sided $f$-divergence ratio sandwich in a local
quasi-$\varepsilon$-neighborhood. -/
theorem local_fDiv_ratio_bounds {Ω : Type*} [MeasurableSpace Ω]
    {g₁ g₂ : ℝ → ℝ} (hg₁ : IsD2Generator g₁) (hg₂ : IsD2Generator g₂)
    (hg₁_pos : 0 < iteratedDeriv 2 g₁ 1) (hg₂_pos : 0 < iteratedDeriv 2 g₂ 1)
    {ε m M cBar₁ c₁ cBar₂ c₂ : ℝ} {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε)
    (hchi : 0 < chiSqDivReal P₁ P₀) (hcBar₂ : 0 < 1 + cBar₂)
    (hc₁_lo : cBar₁ ≤ ε * gammaInf g₁ ε m M / (3 * iteratedDeriv 2 g₁ 1))
    (hc₁_hi : ε * gammaSup g₁ ε m M / (3 * iteratedDeriv 2 g₁ 1) ≤ c₁)
    (hc₂_lo : cBar₂ ≤ ε * gammaInf g₂ ε m M / (3 * iteratedDeriv 2 g₂ 1))
    (hc₂_hi : ε * gammaSup g₂ ε m M / (3 * iteratedDeriv 2 g₂ 1) ≤ c₂) :
    (1 + cBar₁) * iteratedDeriv 2 g₁ 1 / ((1 + c₂) * iteratedDeriv 2 g₂ 1) ≤
        (InformationTheory.fDiv g₁ P₁ P₀).toReal / (InformationTheory.fDiv g₂ P₁ P₀).toReal ∧
      (InformationTheory.fDiv g₁ P₁ P₀).toReal / (InformationTheory.fDiv g₂ P₁ P₀).toReal ≤
        (1 + c₁) * iteratedDeriv 2 g₁ 1 / ((1 + cBar₂) * iteratedDeriv 2 g₂ 1) := by
  obtain ⟨h1_lo, h1_hi⟩ := h.fDiv_toReal_bounds hg₁ hg₁_pos hmε hc₁_lo hc₁_hi
  obtain ⟨h2_lo, h2_hi⟩ := h.fDiv_toReal_bounds hg₂ hg₂_pos hmε hc₂_lo hc₂_hi
  have hΔ_pos : 0 < deltaCoeff ε P₁ P₀ := by
    rw [deltaCoeff_eq_chiSqDivReal_div h.pos_eps.ne' h.chiSq_ne_top]
    exact div_pos hchi (sq_pos_of_pos h.pos_eps)
  set K : ℝ := deltaCoeff ε P₁ P₀ * ε ^ 2 / 2
  have hK_pos : 0 < K := by positivity [hΔ_pos, h.pos_eps]
  have h1_lo' : (1 + cBar₁) * iteratedDeriv 2 g₁ 1 * K ≤
      (InformationTheory.fDiv g₁ P₁ P₀).toReal := by dsimp only [K]; linarith
  have h1_hi' : (InformationTheory.fDiv g₁ P₁ P₀).toReal ≤
      (1 + c₁) * iteratedDeriv 2 g₁ 1 * K := by dsimp only [K]; linarith
  have h2_lo' : (1 + cBar₂) * iteratedDeriv 2 g₂ 1 * K ≤
      (InformationTheory.fDiv g₂ P₁ P₀).toReal := by dsimp only [K]; linarith
  have h2_hi' : (InformationTheory.fDiv g₂ P₁ P₀).toReal ≤
      (1 + c₂) * iteratedDeriv 2 g₂ 1 * K := by dsimp only [K]; linarith
  have hc₁_nn : 0 ≤ c₁ :=
    (div_nonneg (mul_nonneg h.pos_eps.le (gammaSup_nonneg g₁ h.pos_eps h.pos_m h.pos_M))
      (by positivity)).trans hc₁_hi
  have hc₂_nn : 0 ≤ c₂ :=
    (div_nonneg (mul_nonneg h.pos_eps.le (gammaSup_nonneg g₂ h.pos_eps h.pos_m h.pos_M))
      (by positivity)).trans hc₂_hi
  have hden1_pos : 0 < (1 + c₂) * iteratedDeriv 2 g₂ 1 := by positivity
  have hden2_pos : 0 < (1 + cBar₂) * iteratedDeriv 2 g₂ 1 := mul_pos hcBar₂ hg₂_pos
  have hD₂_pos : 0 < (InformationTheory.fDiv g₂ P₁ P₀).toReal :=
    lt_of_lt_of_le (mul_pos hden2_pos hK_pos) h2_lo'
  refine ⟨?_, ?_⟩
  · rcases le_total 0 ((1 + cBar₁) * iteratedDeriv 2 g₁ 1) with hpos | hneg
    · rw [div_le_div_iff₀ hden1_pos hD₂_pos]
      calc (1 + cBar₁) * iteratedDeriv 2 g₁ 1 * (InformationTheory.fDiv g₂ P₁ P₀).toReal
          ≤ (1 + cBar₁) * iteratedDeriv 2 g₁ 1 * (((1 + c₂) * iteratedDeriv 2 g₂ 1) * K) :=
            mul_le_mul_of_nonneg_left h2_hi' hpos
        _ = ((1 + cBar₁) * iteratedDeriv 2 g₁ 1 * K) * ((1 + c₂) * iteratedDeriv 2 g₂ 1) := by ring
        _ ≤ (InformationTheory.fDiv g₁ P₁ P₀).toReal * ((1 + c₂) * iteratedDeriv 2 g₂ 1) :=
            mul_le_mul_of_nonneg_right h1_lo' hden1_pos.le
    · exact (div_nonpos_of_nonpos_of_nonneg hneg hden1_pos.le).trans
        (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  · rw [div_le_div_iff₀ hD₂_pos hden2_pos]
    have hG₁_nn : 0 ≤ (1 + c₁) * iteratedDeriv 2 g₁ 1 := by positivity
    calc (InformationTheory.fDiv g₁ P₁ P₀).toReal * ((1 + cBar₂) * iteratedDeriv 2 g₂ 1)
        ≤ (((1 + c₁) * iteratedDeriv 2 g₁ 1) * K) * ((1 + cBar₂) * iteratedDeriv 2 g₂ 1) :=
          mul_le_mul_of_nonneg_right h1_hi' hden2_pos.le
      _ = ((1 + c₁) * iteratedDeriv 2 g₁ 1) * (((1 + cBar₂) * iteratedDeriv 2 g₂ 1) * K) := by ring
      _ ≤ ((1 + c₁) * iteratedDeriv 2 g₁ 1) * (InformationTheory.fDiv g₂ P₁ P₀).toReal :=
          mul_le_mul_of_nonneg_left h2_lo' hG₁_nn

/-- **Remark 4**: asymptotic ratio convergence `(1 + cBar₁) g₁''(1) / ((1 + c₂) g₂''(1)) →
g₁''(1) / g₂''(1)` and `(1 + c₁) g₁''(1) / ((1 + cBar₂) g₂''(1)) → g₁''(1) / g₂''(1)` as
`(m, M) → (0⁺, 0⁺)`. -/
theorem tendsto_local_fDiv_ratio_bounds {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiffOn ℝ 3 g₁ (Set.Ioi 0)) (hg₂ : ContDiffOn ℝ 3 g₂ (Set.Ioi 0))
    (hg₂_pos : 0 < iteratedDeriv 2 g₂ 1) {ε : ℝ} (hε : 0 < ε) :
    let f₀ : Filter (ℝ × ℝ) := (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))
    Tendsto (fun p : ℝ × ℝ ↦
        (1 + ε * gammaInf g₁ ε p.1 p.2 / (3 * iteratedDeriv 2 g₁ 1)) * iteratedDeriv 2 g₁ 1 /
          ((1 + ε * gammaSup g₂ ε p.1 p.2 / (3 * iteratedDeriv 2 g₂ 1)) * iteratedDeriv 2 g₂ 1))
        f₀ (𝓝 (iteratedDeriv 2 g₁ 1 / iteratedDeriv 2 g₂ 1)) ∧
      Tendsto (fun p : ℝ × ℝ ↦
        (1 + ε * gammaSup g₁ ε p.1 p.2 / (3 * iteratedDeriv 2 g₁ 1)) * iteratedDeriv 2 g₁ 1 /
          ((1 + ε * gammaInf g₂ ε p.1 p.2 / (3 * iteratedDeriv 2 g₂ 1)) * iteratedDeriv 2 g₂ 1))
        f₀ (𝓝 (iteratedDeriv 2 g₁ 1 / iteratedDeriv 2 g₂ 1)) := by
  have h1 := tendsto_gammaSup_and_gammaInf_nhdsGT_zero hg₁ hε
  have h2 := tendsto_gammaSup_and_gammaInf_nhdsGT_zero hg₂ hε
  have hl {g : ℝ → ℝ} {F : ℝ × ℝ → ℝ}
      (hF : Tendsto F ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 0)) :
      Tendsto (fun p : ℝ × ℝ ↦
        (1 + ε * F p / (3 * iteratedDeriv 2 g 1)) * iteratedDeriv 2 g 1)
        ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 (iteratedDeriv 2 g 1)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds.mul hF).div_const _)).mul_const (iteratedDeriv 2 g 1))
  exact ⟨(hl h1.2).div (hl h2.1) hg₂_pos.ne', (hl h1.1).div (hl h2.2) hg₂_pos.ne'⟩

/-- Remark (lines 1250–1252): any finite-alphabet pair `(P₁, P₀)` with `P₁ ≪ P₀` and finite `χ²`
(e.g. `∀ x, 0 < P₀.real {x}`) lies in `IsInLocalQuasiEps ε m M P₁ P₀` for any `ε > 0` and
sufficiently large `m, M > 0`. -/
theorem exists_isInLocalQuasiEps_of_fintype {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] (hP₀ : ∀ x : Ω, 0 < P₀.real {x}) {ε : ℝ} (hε : 0 < ε) :
    ∃ m M : ℝ, IsInLocalQuasiEps ε m M P₁ P₀ := by
  let _ := Fintype.ofFinite Ω
  have hPQ : P₁ ≪ P₀ :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun x hx ↦
      (hP₀ x).ne' (by simp [Measure.real, hx])
  have hchi : InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤ := by
    rw [InformationTheory.chiSqDiv_of_ac hPQ, lintegral_fintype]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)
  let s := Finset.univ.image (fun x : Ω ↦ |relPerturb ε P₁ P₀ x|)
  rcases isEmpty_or_nonempty Ω with hE | hNE
  · refine ⟨1, 1, hε, one_pos, one_pos, hPQ, hchi, ae_of_all _ fun x ↦ False.elim (hE.false x)⟩
  · have hs_ne : s.Nonempty := (Finset.univ_nonempty (α := Ω)).image _
    let B : ℝ := max 1 (s.max' hs_ne)
    have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
    refine ⟨B, B, hε, hB_pos, hB_pos, hPQ, hchi, ae_of_all _ fun x ↦ ?_⟩
    have hle : |relPerturb ε P₁ P₀ x| ≤ B :=
      (Finset.le_max' s _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))).trans (le_max_right _ _)
    exact abs_le.mp hle

end CorollariesAndRemarks

/-! ### Basu, Sason–Verdú, and Binette Literature Comparisons -/

section LiteratureComparisons

private lemma integral_max_zero_sub_rnDeriv {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] (hPQ : P₁ ≪ P₀) :
    Integrable (fun x ↦ max 0 (1 - (P₁.rnDeriv P₀ x).toReal)) P₀ ∧
      Integrable (fun x ↦ max 0 ((P₁.rnDeriv P₀ x).toReal - 1)) P₀ ∧
      ∫ x, max 0 (1 - (P₁.rnDeriv P₀ x).toReal) ∂P₀ = probTvDist P₁ P₀ ∧
      ∫ x, max 0 ((P₁.rnDeriv P₀ x).toReal - 1) ∂P₀ = probTvDist P₁ P₀ := by
  have hint1 : Integrable (fun x ↦ max 0 (1 - (P₁.rnDeriv P₀ x).toReal)) P₀ :=
    (integrable_const 0).sup ((integrable_const 1).sub Measure.integrable_toReal_rnDeriv)
  have hint2 : Integrable (fun x ↦ max 0 ((P₁.rnDeriv P₀ x).toReal - 1)) P₀ :=
    (integrable_const 0).sup (Measure.integrable_toReal_rnDeriv.sub (integrable_const 1))
  have hsum : ∫ x, max 0 (1 - (P₁.rnDeriv P₀ x).toReal) ∂P₀ +
      ∫ x, max 0 ((P₁.rnDeriv P₀ x).toReal - 1) ∂P₀ = 2 * probTvDist P₁ P₀ := by
    rw [← integral_add hint1 hint2]
    have heq : (fun x ↦ max 0 (1 - (P₁.rnDeriv P₀ x).toReal) +
        max 0 ((P₁.rnDeriv P₀ x).toReal - 1)) = fun x ↦ |1 - (P₁.rnDeriv P₀ x).toReal| := by
      ext x
      rcases le_total (P₁.rnDeriv P₀ x).toReal 1 with hr1 | hr1
      · rw [max_eq_right (sub_nonneg.mpr hr1), max_eq_left (sub_nonpos.mpr hr1),
          abs_of_nonneg (sub_nonneg.mpr hr1), add_zero]
      · rw [max_eq_left (sub_nonpos.mpr hr1), max_eq_right (sub_nonneg.mpr hr1),
          abs_of_nonpos (sub_nonpos.mpr hr1), zero_add, neg_sub]
    rw [heq, ← MeasureTheory.tvDist_eq_integral_abs_rnDeriv_of_ac hPQ, probTvDist_def]; ring
  have hdiff : ∫ x, max 0 (1 - (P₁.rnDeriv P₀ x).toReal) ∂P₀ -
      ∫ x, max 0 ((P₁.rnDeriv P₀ x).toReal - 1) ∂P₀ = 0 := by
    rw [← integral_sub hint1 hint2]
    have heq : (fun x ↦ max 0 (1 - (P₁.rnDeriv P₀ x).toReal) -
        max 0 ((P₁.rnDeriv P₀ x).toReal - 1)) = fun x ↦ 1 - (P₁.rnDeriv P₀ x).toReal := by
      ext x
      rcases le_total (P₁.rnDeriv P₀ x).toReal 1 with hr1 | hr1
      · rw [max_eq_right (sub_nonneg.mpr hr1), max_eq_left (sub_nonpos.mpr hr1), sub_zero]
      · rw [max_eq_left (sub_nonpos.mpr hr1), max_eq_right (sub_nonneg.mpr hr1), zero_sub, neg_sub]
    rw [heq, integral_sub (integrable_const 1) Measure.integrable_toReal_rnDeriv, integral_const,
      probReal_univ, smul_eq_mul, mul_one,
      (Measure.integral_toReal_rnDeriv hPQ).trans probReal_univ, sub_self]
  exact ⟨hint1, hint2, by linarith, by linarith⟩

/-- **Basu–Verdú linear bound**: for any convex generator `f` on `(0, ∞)` with `f 1 = 0`,
boundary limits `f(0⁺) = f₀`, `f★(0⁺) = fStar0`, and `P₁ ≪ P₀`,
`fDiv f P₁ P₀ ≤ ENNReal.ofReal ((f₀ + fStar0) * probTvDist P₁ P₀)`. -/
theorem fDiv_le_boundary_sum_mul_probTvDist {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {f₀ fStar0 : ℝ}
    (hf₀ : Tendsto f (𝓝[>] 0) (𝓝 f₀))
    (hfStar0 : Tendsto (fun u ↦ f u / u) atTop (𝓝 fStar0))
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] (hPQ : P₁ ≪ P₀) :
    InformationTheory.fDiv f P₁ P₀ ≤ ENNReal.ofReal ((f₀ + fStar0) * probTvDist P₁ P₀) := by
  set a : ℝ := InformationTheory.fDivSubgrad f
  set φ : ℝ → ℝ := affineShift f (-a)
  have hφ_cvx : ConvexOn ℝ (Set.Ioi 0) φ := convexOn_affineShift hf (-a)
  have hφ1 : φ 1 = 0 := by simp [φ, hf1]
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun _ ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
  have hφ_nn : ∀ t > 0, 0 ≤ φ t := fun t ht ↦ by
    dsimp only [φ]; rw [affineShift_def]; linarith [ha t ht]
  set φ₀ : ℝ := f₀ + a
  set φStar0 : ℝ := fStar0 - a
  have hφ_tend0 : Tendsto φ (𝓝[>] 0) (𝓝 φ₀) := by
    have hlin : Continuous (fun t : ℝ ↦ (-a) * (t - 1)) := by fun_prop
    have heq : φ = fun t ↦ f t + (-a) * (t - 1) := by ext t; exact affineShift_def f (-a) t
    rw [heq, show φ₀ = f₀ + (-a) * ((0 : ℝ) - 1) by simp [φ₀]]
    exact hf₀.add ((hlin.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  have hφ_tendInf : Tendsto (fun u ↦ φ u / u) atTop (𝓝 φStar0) := by
    have heq : (fun u ↦ φ u / u) =ᶠ[atTop] fun u ↦ f u / u - a + a / u := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      dsimp only [φ]; rw [affineShift_def]; field_simp [hu.ne']; ring
    have ht1 : Tendsto (fun u ↦ f u / u - a) atTop (𝓝 (fStar0 - a)) :=
      hfStar0.sub tendsto_const_nhds
    have ht2 : Tendsto (fun u ↦ a / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [φStar0] using (ht1.add ht2).congr' heq.symm
  have hφ₀_nn : 0 ≤ φ₀ :=
    ge_of_tendsto hφ_tend0 (eventually_nhdsWithin_of_forall fun t ht ↦ hφ_nn t ht)
  have hφStar0_nn : 0 ≤ φStar0 := ge_of_tendsto hφ_tendInf
    ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ div_nonneg (hφ_nn u hu) hu.le)
  have hleft : ∀ {t : ℝ}, 0 < t → t ≤ 1 → φ t ≤ φ₀ * (1 - t) := by
    intro t ht ht1
    rcases ht1.eq_or_lt with rfl | ht_lt
    · simp [hφ1]
    have htend : Tendsto (fun s : ℝ ↦ ((1 - t) / (1 - s)) * φ s) (𝓝[>] 0) (𝓝 (φ₀ * (1 - t))) := by
      have hc : ContinuousAt (fun s : ℝ ↦ (1 - t) / (1 - s)) 0 :=
        ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
      simpa [mul_comm] using
        ((hc.tendsto.mono_left nhdsWithin_le_nhds).mul hφ_tend0)
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s ⟨hs0, hst⟩
    have h1s : 0 < 1 - s := by linarith
    have hu : 0 ≤ (1 - t) / (1 - s) := div_nonneg (sub_nonneg.mpr ht_lt.le) h1s.le
    have hv : 0 ≤ (t - s) / (1 - s) := div_nonneg (sub_nonneg.mpr hst.le) h1s.le
    have huv : (1 - t) / (1 - s) + (t - s) / (1 - s) = 1 := by
      rw [← add_div, show 1 - t + (t - s) = 1 - s by ring, div_self h1s.ne']
    have hcomb : ((1 - t) / (1 - s)) • s + ((t - s) / (1 - s)) • (1 : ℝ) = t := by
      change ((1 - t) / (1 - s)) * s + ((t - s) / (1 - s)) * 1 = t
      field_simp [h1s.ne']; ring
    have hcv := hφ_cvx.2 hs0 zero_lt_one hu hv huv
    rw [hcomb, hφ1] at hcv
    simpa [smul_eq_mul] using hcv
  have hright : ∀ {t : ℝ}, 1 ≤ t → φ t ≤ φStar0 * (t - 1) := by
    intro t ht1
    rcases ht1.eq_or_lt with rfl | ht_gt
    · simp [hφ1]
    have htend : Tendsto (fun u : ℝ ↦ (t - 1) * (u / (u - 1)) * (φ u / u))
        atTop (𝓝 (φStar0 * (t - 1))) := by
      have hu1 : Tendsto (fun u : ℝ ↦ u / (u - 1)) atTop (𝓝 1) := by
        have heq : (fun u : ℝ ↦ u / (u - 1)) =ᶠ[atTop] fun u ↦ (1 - 1 / u)⁻¹ := by
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
          field_simp [show u ≠ 0 by linarith, show u - 1 ≠ 0 by linarith]
        have hlim : Tendsto (fun u : ℝ ↦ (1 - 1 / u)⁻¹) atTop (𝓝 1) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)).inv₀ (by norm_num)
        exact hlim.congr' heq.symm
      simpa [mul_comm, mul_assoc] using (((tendsto_const_nhds (x := t - 1)).mul hu1).mul hφ_tendInf)
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_gt_atTop t] with u htu
    have hu1 : 0 < u - 1 := by linarith
    have hu_pos : 0 < u := by linarith
    have ha_nn : 0 ≤ (u - t) / (u - 1) := div_nonneg (sub_nonneg.mpr htu.le) hu1.le
    have hb_nn : 0 ≤ (t - 1) / (u - 1) := div_nonneg (sub_nonneg.mpr ht_gt.le) hu1.le
    have hab : (u - t) / (u - 1) + (t - 1) / (u - 1) = 1 := by
      rw [← add_div, show u - t + (t - 1) = u - 1 by ring, div_self hu1.ne']
    have hcomb : ((u - t) / (u - 1)) • (1 : ℝ) + ((t - 1) / (u - 1)) • u = t := by
      change ((u - t) / (u - 1)) * 1 + ((t - 1) / (u - 1)) * u = t
      field_simp [hu1.ne']; ring
    have hcv := hφ_cvx.2 zero_lt_one hu_pos ha_nn hb_nn hab
    rw [hcomb, hφ1] at hcv
    simp only [smul_eq_mul, mul_zero, zero_add] at hcv
    exact hcv.trans_eq (by field_simp [hu_pos.ne', hu1.ne'])
  have hsh0 : InformationTheory.fDivShifted f a 0 ≤ ENNReal.ofReal φ₀ := by
    rw [InformationTheory.fDivShifted_of_nonpos f a le_rfl]
    refine iSup_le fun s ↦ ENNReal.ofReal_le_ofReal ?_
    have hle := hleft s.2.1 s.2.2.le
    have hφs : f s - a * (s - 1) = φ s := by dsimp only [φ]; rw [affineShift_def]; ring
    have h2 : φ₀ * (1 - (s : ℝ)) ≤ φ₀ := mul_le_of_le_one_right hφ₀_nn (by linarith [s.2.1])
    linarith
  have hpt_le : ∀ x : Ω,
      InformationTheory.fDivShifted f a (P₁.rnDeriv P₀ x).toReal ≤
        ENNReal.ofReal (φ₀ * max 0 (1 - (P₁.rnDeriv P₀ x).toReal) +
          φStar0 * max 0 ((P₁.rnDeriv P₀ x).toReal - 1)) := by
    intro x
    set r := (P₁.rnDeriv P₀ x).toReal
    have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
    rcases hr_nn.eq_or_lt with hr0 | hr_pos
    · rw [← hr0]
      refine hsh0.trans (ENNReal.ofReal_le_ofReal ?_)
      simp
    · rw [InformationTheory.fDivShifted_of_pos f a hr_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      have hφ_eq : f r - a * (r - 1) = φ r := by dsimp only [φ]; rw [affineShift_def]; ring
      rw [hφ_eq]
      rcases le_total r 1 with hr1 | hr1
      · have hle := hleft hr_pos hr1
        have hpos_m : max 0 (1 - r) = 1 - r := max_eq_right (sub_nonneg.mpr hr1)
        have hneg_m : max 0 (r - 1) = 0 := max_eq_left (sub_nonpos.mpr hr1)
        rw [hpos_m, hneg_m, mul_zero, add_zero]; exact hle
      · have hle := hright hr1
        have hneg_m : max 0 (1 - r) = 0 := max_eq_left (sub_nonpos.mpr hr1)
        have hpos_m : max 0 (r - 1) = r - 1 := max_eq_right (sub_nonneg.mpr hr1)
        rw [hneg_m, hpos_m, mul_zero, zero_add]; exact hle
  obtain ⟨hint_pos1, hint_pos2, htv1, htv2⟩ := integral_max_zero_sub_rnDeriv hPQ
  have hint_sum : Integrable (fun x ↦
      φ₀ * max 0 (1 - (P₁.rnDeriv P₀ x).toReal) +
        φStar0 * max 0 ((P₁.rnDeriv P₀ x).toReal - 1)) P₀ :=
    (hint_pos1.const_mul φ₀).add (hint_pos2.const_mul φStar0)
  have hint_total : ∫ x, (φ₀ * max 0 (1 - (P₁.rnDeriv P₀ x).toReal) +
      φStar0 * max 0 ((P₁.rnDeriv P₀ x).toReal - 1)) ∂P₀ = (f₀ + fStar0) * probTvDist P₁ P₀ := by
    rw [integral_add (hint_pos1.const_mul φ₀) (hint_pos2.const_mul φStar0), integral_const_mul,
      integral_const_mul, htv1, htv2]
    dsimp only [φ₀, φStar0]; ring
  rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hf hf1 ha hPQ]
  refine (lintegral_mono hpt_le).trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sum
    (ae_of_all _ fun _ ↦ add_nonneg (mul_nonneg hφ₀_nn (le_max_left _ _))
      (mul_nonneg hφStar0_nn (le_max_left _ _))), hint_total]

private lemma boundary_sum_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {f₀ fStar0 : ℝ} (hf₀ : Tendsto f (𝓝[>] 0) (𝓝 f₀))
    (hfStar0 : Tendsto (fun u ↦ f u / u) atTop (𝓝 fStar0)) : 0 ≤ f₀ + fStar0 := by
  set a : ℝ := InformationTheory.fDivSubgrad f
  set φ : ℝ → ℝ := affineShift f (-a)
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun _ ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
  have hφ_nn : ∀ t > 0, 0 ≤ φ t := fun t ht ↦ by
    dsimp only [φ]; rw [affineShift_def]; linarith [ha t ht]
  have hφ_tend0 : Tendsto φ (𝓝[>] 0) (𝓝 (f₀ + a)) := by
    have hlin : Continuous (fun t : ℝ ↦ (-a) * (t - 1)) := by fun_prop
    have heq : φ = fun t ↦ f t + (-a) * (t - 1) := by ext t; exact affineShift_def f (-a) t
    rw [heq, show f₀ + a = f₀ + (-a) * ((0 : ℝ) - 1) by ring]
    exact hf₀.add ((hlin.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  have hφ_tendInf : Tendsto (fun u ↦ φ u / u) atTop (𝓝 (fStar0 - a)) := by
    have heq : (fun u ↦ φ u / u) =ᶠ[atTop] fun u ↦ f u / u - a + a / u := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      dsimp only [φ]; rw [affineShift_def]; field_simp [hu.ne']; ring
    have hlim : Tendsto (fun u ↦ f u / u - a + a / u) atTop (𝓝 (fStar0 - a)) := by
      simpa using (hfStar0.sub (tendsto_const_nhds (x := a))).add
        ((tendsto_const_nhds (x := a)).div_atTop tendsto_id)
    exact hlim.congr' heq.symm
  have h0 : 0 ≤ f₀ + a :=
    ge_of_tendsto hφ_tend0 (eventually_nhdsWithin_of_forall fun t ht ↦ hφ_nn t ht)
  have hInf : 0 ≤ fStar0 - a := ge_of_tendsto hφ_tendInf
    ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ div_nonneg (hφ_nn u hu) hu.le)
  linarith

/-- Real-valued Basu–Verdú linear bound: `(fDiv f P₁ P₀).toReal ≤ (f₀ + fStar0) * probTvDist P₁ P₀`
(and `fDiv f P₁ P₀ ≠ ⊤`). -/
theorem fDiv_toReal_le_boundary_sum_mul_probTvDist {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {f₀ fStar0 : ℝ}
    (hf₀ : Tendsto f (𝓝[>] 0) (𝓝 f₀))
    (hfStar0 : Tendsto (fun u ↦ f u / u) atTop (𝓝 fStar0))
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] (hPQ : P₁ ≪ P₀) :
    InformationTheory.fDiv f P₁ P₀ ≠ ⊤ ∧
      (InformationTheory.fDiv f P₁ P₀).toReal ≤ (f₀ + fStar0) * probTvDist P₁ P₀ := by
  have hle := fDiv_le_boundary_sum_mul_probTvDist hf hf1 hf₀ hfStar0 hPQ
  have hne : InformationTheory.fDiv f P₁ P₀ ≠ ⊤ := (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have hnn : 0 ≤ (f₀ + fStar0) * probTvDist P₁ P₀ :=
    mul_nonneg (boundary_sum_nonneg hf hf1 hf₀ hfStar0) (probTvDist_nonneg P₁ P₀)
  rw [ENNReal.toReal_ofReal hnn] at hreal
  exact ⟨hne, hreal⟩

/-- **Remark (lines 1263–1281)**: when `ε * (1 + c) * g''(1) * max m M ≤ f₀ + fStar0` and
`0 < f₀ + fStar0`, the local reverse Pinsker bound is strictly tighter than (at least as large as)
the Basu–Verdú linear lower bound `D_g / (f₀ + fStar0)`. -/
theorem local_reverse_pinsker_tighter_than_linear {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1) {f₀ fStar0 : ℝ}
    (hsum_pos : 0 < f₀ + fStar0) {ε m M c : ℝ} {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε)
    (hc : ε * gammaSup g ε m M / (3 * iteratedDeriv 2 g 1) ≤ c)
    (hsmall : ε * (1 + c) * iteratedDeriv 2 g 1 * max m M ≤ f₀ + fStar0) :
    (InformationTheory.fDiv g P₁ P₀).toReal / (f₀ + fStar0) ≤
      Real.sqrt (deltaCoeff ε P₁ P₀ * (InformationTheory.fDiv g P₁ P₀).toReal /
        (2 * (1 + c) * iteratedDeriv 2 g 1 * (max m M) ^ 2)) := by
  have hD_nn : 0 ≤ (InformationTheory.fDiv g P₁ P₀).toReal := ENNReal.toReal_nonneg
  have hc_nn : 0 ≤ c :=
    (div_nonneg (mul_nonneg h.pos_eps.le (gammaSup_nonneg g h.pos_eps h.pos_m h.pos_M))
      (by positivity)).trans hc
  have hγ_pos : 0 < max m M := lt_of_lt_of_le h.pos_m (le_max_left m M)
  have hD_bd := (h.fDiv_toReal_bounds hg hg2 hmε le_rfl hc).2
  have hsq_D : (InformationTheory.fDiv g P₁ P₀).toReal ^ 2 / (f₀ + fStar0) ^ 2 ≤
      deltaCoeff ε P₁ P₀ * (InformationTheory.fDiv g P₁ P₀).toReal /
        (2 * (1 + c) * iteratedDeriv 2 g 1 * (max m M) ^ 2) := by
    have hA : (InformationTheory.fDiv g P₁ P₀).toReal *
        (2 * (1 + c) * iteratedDeriv 2 g 1 * (max m M) ^ 2) ≤
        deltaCoeff ε P₁ P₀ * (f₀ + fStar0) ^ 2 := by
      have hsq_sm : (ε * (1 + c) * iteratedDeriv 2 g 1 * max m M) ^ 2 ≤ (f₀ + fStar0) ^ 2 :=
        pow_le_pow_left₀ (by positivity [h.pos_eps]) hsmall 2
      have h1 : (InformationTheory.fDiv g P₁ P₀).toReal *
          (2 * (1 + c) * iteratedDeriv 2 g 1 * (max m M) ^ 2) ≤
          ((1 + c) * iteratedDeriv 2 g 1 * deltaCoeff ε P₁ P₀ * ε ^ 2 / 2) *
            (2 * (1 + c) * iteratedDeriv 2 g 1 * (max m M) ^ 2) :=
        mul_le_mul_of_nonneg_right hD_bd (by positivity)
      have h2 : ((1 + c) * iteratedDeriv 2 g 1 * deltaCoeff ε P₁ P₀ * ε ^ 2 / 2) *
            (2 * (1 + c) * iteratedDeriv 2 g 1 * (max m M) ^ 2) =
          deltaCoeff ε P₁ P₀ * (ε * (1 + c) * iteratedDeriv 2 g 1 * max m M) ^ 2 := by ring
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left hsq_sm (deltaCoeff_nonneg ε P₁ P₀))
    rw [div_le_div_iff₀ (sq_pos_of_pos hsum_pos) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hA hD_nn
    linarith
  exact (Real.le_sqrt_of_sq_le (by simpa [div_pow] using hsq_D))

/-- **Binette upper bound (line 1285)**: for any `IsInLocalQuasiEps ε m M P₁ P₀` with
`0 < 1 - m * ε`, `fDiv g P₁ P₀ ≤ probTvDist P₁ P₀ * (g (1 - m * ε) / (m * ε) +`
`g (1 + M * ε) / (M * ε))`. -/
theorem fDiv_toReal_le_binette {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : IsD2Generator g) {ε m M : ℝ} {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε) :
    (InformationTheory.fDiv g P₁ P₀).toReal ≤
      ProbabilityTheory.probTvDist P₁ P₀ *
        (g (1 - m * ε) / (m * ε) + g (1 + M * ε) / (M * ε)) := by
  have hfin := h.fDiv_ne_top hg hmε
  have hpos := h.ae_rnDeriv_pos hmε
  set φ : ℝ → ℝ := fun t ↦ g t - deriv g 1 * (t - 1)
  have hφ_cvx : ConvexOn ℝ (Set.Ioi 0) φ :=
    (convexOn_affineShift hg.convex (-deriv g 1)).congr fun t _ ↦ by
      dsimp only [φ, affineShift_def]; ring
  have hφ1 : φ 1 = 0 := by simp [φ, hg.one]
  have hm_pos : 0 < m * ε := mul_pos h.pos_m h.pos_eps
  have hM_pos : 0 < M * ε := mul_pos h.pos_M h.pos_eps
  have hpt_le : ∀ᵐ x ∂P₀,
      φ (P₁.rnDeriv P₀ x).toReal ≤
        (φ (1 - m * ε) / (m * ε)) * max 0 (1 - (P₁.rnDeriv P₀ x).toReal) +
          (φ (1 + M * ε) / (M * ε)) * max 0 ((P₁.rnDeriv P₀ x).toReal - 1) := by
    filter_upwards [h.ae_bounded] with x hx
    set r : ℝ := (P₁.rnDeriv P₀ x).toReal
    have hr_mem : r ∈ Set.Icc (1 - m * ε) (1 + M * ε) := by
      have : r = 1 + ε * relPerturb ε P₁ P₀ x := by
        rw [relPerturb_def, ← mul_assoc, mul_inv_cancel₀ h.pos_eps.ne', one_mul]; ring
      rw [this]
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hx.1 h.pos_eps.le],
        by linarith [mul_le_mul_of_nonneg_left hx.2 h.pos_eps.le]⟩
    rcases le_total r 1 with hr1 | hr1
    · have ha : 0 ≤ (1 - r) / (m * ε) := div_nonneg (sub_nonneg.mpr hr1) hm_pos.le
      have hb : 0 ≤ (r - (1 - m * ε)) / (m * ε) := div_nonneg (by linarith [hr_mem.1]) hm_pos.le
      have hab : (1 - r) / (m * ε) + (r - (1 - m * ε)) / (m * ε) = 1 := by
        rw [← add_div, show 1 - r + (r - (1 - m * ε)) = m * ε by ring, div_self hm_pos.ne']
      have hcomb : ((1 - r) / (m * ε)) • (1 - m * ε) +
          ((r - (1 - m * ε)) / (m * ε)) • (1 : ℝ) = r := by
        change ((1 - r) / (m * ε)) * (1 - m * ε) + ((r - (1 - m * ε)) / (m * ε)) * 1 = r
        have hm0 : m ≠ 0 := h.pos_m.ne'; have hε0 : ε ≠ 0 := h.pos_eps.ne'
        field_simp; ring
      have hcv := hφ_cvx.2 hmε zero_lt_one ha hb hab
      rw [hcomb, hφ1, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hcv
      rw [max_eq_right (sub_nonneg.mpr hr1), max_eq_left (sub_nonpos.mpr hr1), mul_zero, add_zero]
      linarith [show ((1 - r) / (m * ε)) * φ (1 - m * ε) =
        (φ (1 - m * ε) / (m * ε)) * (1 - r) by ring]
    · have ha : 0 ≤ (1 + M * ε - r) / (M * ε) := div_nonneg (by linarith [hr_mem.2]) hM_pos.le
      have hb : 0 ≤ (r - 1) / (M * ε) := div_nonneg (sub_nonneg.mpr hr1) hM_pos.le
      have hab : (1 + M * ε - r) / (M * ε) + (r - 1) / (M * ε) = 1 := by
        rw [← add_div, show 1 + M * ε - r + (r - 1) = M * ε by ring, div_self hM_pos.ne']
      have hcomb : ((1 + M * ε - r) / (M * ε)) • (1 : ℝ) +
          ((r - 1) / (M * ε)) • (1 + M * ε) = r := by
        change ((1 + M * ε - r) / (M * ε)) * 1 + ((r - 1) / (M * ε)) * (1 + M * ε) = r
        have hM0 : M ≠ 0 := h.pos_M.ne'; have hε0 : ε ≠ 0 := h.pos_eps.ne'
        field_simp; ring
      have hcv := hφ_cvx.2 zero_lt_one (by linarith : 0 < 1 + M * ε) ha hb hab
      rw [hcomb, hφ1, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hcv
      rw [max_eq_left (sub_nonpos.mpr hr1), max_eq_right (sub_nonneg.mpr hr1), mul_zero, zero_add]
      linarith [show ((r - 1) / (M * ε)) * φ (1 + M * ε) =
        (φ (1 + M * ε) / (M * ε)) * (r - 1) by ring]
  obtain ⟨hint_pos1, hint_pos2, htv1, htv2⟩ := integral_max_zero_sub_rnDeriv h.ac
  have hint_φ := integrable_sub_deriv_of_fDiv_ne_top hg hfin h.ac (Or.inr hpos)
  have hint_rhs := (hint_pos1.const_mul (φ (1 - m * ε) / (m * ε))).add
    (hint_pos2.const_mul (φ (1 + M * ε) / (M * ε)))
  have hle := (integral_mono_ae hint_φ hint_rhs hpt_le).trans_eq
    (integral_add (hint_pos1.const_mul _) (hint_pos2.const_mul _))
  rw [← fDiv_toReal_eq_integral_sub_deriv hg hfin h.ac (Or.inr hpos),
    integral_const_mul, integral_const_mul, htv1, htv2] at hle
  have halg : (φ (1 - m * ε) / (m * ε)) * probTvDist P₁ P₀ +
      (φ (1 + M * ε) / (M * ε)) * probTvDist P₁ P₀ =
      probTvDist P₁ P₀ * (g (1 - m * ε) / (m * ε) + g (1 + M * ε) / (M * ε)) := by
    have hm0 : m ≠ 0 := h.pos_m.ne'
    have hM0 : M ≠ 0 := h.pos_M.ne'
    have hε0 : ε ≠ 0 := h.pos_eps.ne'
    dsimp only [φ]; field_simp; ring
  linarith

/-- **Remark (Sason–Verdú Theorem 5, lines 1290–1297)**: generalized linear `f`-divergence ratio
bounds from pointwise `κ(t)` envelope inequalities on `[1 - m * ε, 1 + M * ε]`. -/
theorem fDiv_ratio_bounds_of_kappa_bounds {Ω : Type*} [MeasurableSpace Ω]
    {g₁ g₂ : ℝ → ℝ} (hg₁ : IsD2Generator g₁) (hg₂ : IsD2Generator g₂)
    {ε m M mκ Mκ : ℝ} {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε)
    (hlo : ∀ t ∈ Set.Icc (1 - m * ε) (1 + M * ε),
      mκ * (g₂ t - deriv g₂ 1 * (t - 1)) ≤ g₁ t - deriv g₁ 1 * (t - 1))
    (hhi : ∀ t ∈ Set.Icc (1 - m * ε) (1 + M * ε),
      g₁ t - deriv g₁ 1 * (t - 1) ≤ Mκ * (g₂ t - deriv g₂ 1 * (t - 1))) :
    mκ * (InformationTheory.fDiv g₂ P₁ P₀).toReal ≤ (InformationTheory.fDiv g₁ P₁ P₀).toReal ∧
      (InformationTheory.fDiv g₁ P₁ P₀).toReal ≤ Mκ * (InformationTheory.fDiv g₂ P₁ P₀).toReal := by
  have hfin₁ := h.fDiv_ne_top hg₁ hmε
  have hfin₂ := h.fDiv_ne_top hg₂ hmε
  have hpos := h.ae_rnDeriv_pos hmε
  have hint₁ := integrable_sub_deriv_of_fDiv_ne_top hg₁ hfin₁ h.ac (Or.inr hpos)
  have hint₂ := integrable_sub_deriv_of_fDiv_ne_top hg₂ hfin₂ h.ac (Or.inr hpos)
  have hmem : ∀ᵐ x ∂P₀, (P₁.rnDeriv P₀ x).toReal ∈ Set.Icc (1 - m * ε) (1 + M * ε) := by
    filter_upwards [h.ae_bounded] with x hx
    have : (P₁.rnDeriv P₀ x).toReal = 1 + ε * relPerturb ε P₁ P₀ x := by
      rw [relPerturb_def, ← mul_assoc, mul_inv_cancel₀ h.pos_eps.ne', one_mul]; ring
    rw [this]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hx.1 h.pos_eps.le],
      by linarith [mul_le_mul_of_nonneg_left hx.2 h.pos_eps.le]⟩
  have h_ae_lo := hmem.mono fun x hx ↦ hlo _ hx
  have h_ae_hi := hmem.mono fun x hx ↦ hhi _ hx
  have hI_lo := integral_mono_ae (hint₂.const_mul mκ) hint₁ h_ae_lo
  have hI_hi := integral_mono_ae hint₁ (hint₂.const_mul Mκ) h_ae_hi
  rw [integral_const_mul] at hI_lo hI_hi
  rw [fDiv_toReal_eq_integral_sub_deriv hg₁ hfin₁ h.ac (Or.inr hpos),
    fDiv_toReal_eq_integral_sub_deriv hg₂ hfin₂ h.ac (Or.inr hpos)]
  exact ⟨hI_lo, hI_hi⟩

/-- **Remark (Sason–Verdú eq. 1301)**: when `κ` is monotone increasing on `(0, ∞)` and satisfies
`g₁ t - g₁'(1)(t-1) = κ t * (g₂ t - g₂'(1)(t-1))`, the ratio sandwich simplifies to
`κ (1 - m * ε) * D_{g₂} ≤ D_{g₁} ≤ κ (1 + M * ε) * D_{g₂}`. -/
theorem fDiv_ratio_bounds_of_kappa_monotone {Ω : Type*} [MeasurableSpace Ω]
    {g₁ g₂ : ℝ → ℝ} (hg₁ : IsD2Generator g₁) (hg₂ : IsD2Generator g₂)
    (κ : ℝ → ℝ) (hκ_mono : MonotoneOn κ (Set.Ioi 0))
    (hκ_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      g₁ t - deriv g₁ 1 * (t - 1) = κ t * (g₂ t - deriv g₂ 1 * (t - 1)))
    {ε m M : ℝ} {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmε : 0 < 1 - m * ε) :
    κ (1 - m * ε) * (InformationTheory.fDiv g₂ P₁ P₀).toReal ≤
        (InformationTheory.fDiv g₁ P₁ P₀).toReal ∧
      (InformationTheory.fDiv g₁ P₁ P₀).toReal ≤
        κ (1 + M * ε) * (InformationTheory.fDiv g₂ P₁ P₀).toReal := by
  refine fDiv_ratio_bounds_of_kappa_bounds hg₁ hg₂ h hmε ?_ ?_
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hmε ht.1
    rw [hκ_eq t ht_pos]
    exact mul_le_mul_of_nonneg_right (hκ_mono hmε ht_pos ht.1)
      (sub_nonneg.mpr (hg₂.deriv_sub_one_le ht_pos))
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hmε ht.1
    rw [hκ_eq t ht_pos]
    exact mul_le_mul_of_nonneg_right
      (hκ_mono ht_pos (by linarith [mul_pos h.pos_M h.pos_eps] : 0 < 1 + M * ε) ht.2)
      (sub_nonneg.mpr (hg₂.deriv_sub_one_le ht_pos))

end LiteratureComparisons

/-! ### Joint Non-Vacuity Witnesses -/

section NonVacuityWitness

private lemma bernoulli_eval_true' (p : unitInterval) :
    (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

private lemma bernoulli_eval_false' (p : unitInterval) :
    (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

/-- Joint non-vacuity witness on `Bool` for Theorems 1–2 and Corollaries 1–2 using quadratic
`g₂(t) = (t - 1)^2` and cubic `g₁(t) = t^3 - 3 t + 2` ($D_2$ generators) on genuine Bernoulli
measures with non-empty tail `Sᶜ = {true}` as well as local Bernoulli measures. -/
theorem exists_theorem_one_two_bool_witness :
    let g₁ : ℝ → ℝ := fun t ↦ t ^ 3 - 3 * t + 2
    let g₂ : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    IsD2Generator g₁ ∧ IsD2Generator g₂ ∧
      0 < iteratedDeriv 2 g₁ 1 ∧ 0 < iteratedDeriv 2 g₂ 1 ∧
      (∃ (P₁ P₀ : Measure Bool) (S : Set Bool),
        IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₀ ∧
        IsInGenQuasiEps (1 / 2) (1 / 2) (1 / 2) (9 / 10) P₁ P₀ S ∧
        (Real.sqrt (2 * (InformationTheory.fDiv g₂ P₁ P₀).toReal /
            (deltaCoeff (1 / 2) P₁ P₀ * GUpperBound g₂ 0 0)) ≤ 1 / 2) ∧
        ((1 / 2 : ℝ) ≤ 2 * max (1 / 2 : ℝ) (1 / 2) * ProbabilityTheory.probTvDist P₁ P₀ /
            ((1 - 9 / 10) * deltaCoeff (1 / 2) P₁ P₀))) ∧
      (∃ (P₁ P₀ : Measure Bool),
        IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₀ ∧
        IsInLocalQuasiEps (1 / 2) 1 1 P₁ P₀ ∧
        (InformationTheory.fDiv g₁ P₁ P₀).toReal / (InformationTheory.fDiv g₂ P₁ P₀).toReal ≤
          (1 + (1 / 2) * gammaSup g₁ (1 / 2) 1 1 / (3 * iteratedDeriv 2 g₁ 1)) *
            iteratedDeriv 2 g₁ 1 / ((1 + 0) * iteratedDeriv 2 g₂ 1)) := by
  let g₁ : ℝ → ℝ := fun t ↦ t ^ 3 - 3 * t + 2
  let g₂ : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  have hg₁_cvx : ConvexOn ℝ (Set.Ioi 0) g₁ := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hpow := (convexOn_pow 3).2 (mem_Ici.mpr hx.le) (mem_Ici.mpr hy.le) ha hb hab
    simp only [smul_eq_mul] at hpow ⊢
    dsimp only [g₁]
    linarith [hpow, show 3 * (a * x + b * y) - 2 = a * (3 * x - 2) + b * (3 * y - 2) by
      linear_combination 2 * hab]
  have hg₂_cvx : ConvexOn ℝ (Set.Ioi 0) g₂ := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hcv := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
      (mem_univ (x - 1)) (mem_univ (y - 1)) ha hb hab
    simp only [smul_eq_mul] at hcv ⊢
    dsimp only [g₂]
    rwa [show a * (x - 1) + b * (y - 1) = a * x + b * y - 1 by linear_combination -1 * hab] at hcv
  have hg₁_d2 : IsD2Generator g₁ :=
    ⟨hg₁_cvx, by norm_num [g₁], (by fun_prop : ContDiff ℝ 3 g₁).contDiffOn⟩
  have hg₂_d2 : IsD2Generator g₂ :=
    ⟨hg₂_cvx, by norm_num [g₂], (by fun_prop : ContDiff ℝ 3 g₂).contDiffOn⟩
  have hd₂_1 : iteratedDeriv 2 g₁ 1 = 6 := by
    have h1 : deriv g₁ = fun t : ℝ ↦ 3 * t ^ 2 - 3 := funext fun t ↦ by
      have h := ((hasDerivAt_pow 3 t).fun_sub
        ((hasDerivAt_const t (3 : ℝ)).fun_mul (hasDerivAt_id t))).fun_add (hasDerivAt_const t 2)
      simpa [g₁] using h.deriv
    have h2 : deriv (deriv g₁) = fun t : ℝ ↦ 6 * t := funext fun t ↦ by
      rw [h1]
      have h := ((hasDerivAt_const t (3 : ℝ)).fun_mul (hasDerivAt_pow 2 t)).fun_sub
        (hasDerivAt_const t 3)
      rw [h.deriv]; simp; ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, h2]; norm_num
  have hd₁_2 : deriv g₂ = fun t : ℝ ↦ 2 * (t - 1) := funext fun t ↦ by
    simp [g₂]
  have hd₂_2_fn : deriv (deriv g₂) = fun _ : ℝ ↦ 2 := funext fun t ↦ by
    rw [hd₁_2]; simp
  have hd₂_2 : iteratedDeriv 2 g₂ 1 = 2 := by rw [iteratedDeriv_succ, iteratedDeriv_one, hd₂_2_fn]
  have hd₃_2 : ∀ θ : ℝ, iteratedDeriv 3 g₂ θ = 0 := fun θ ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd₂_2_fn]; simp
  obtain ⟨P₁, P₀, S, _, _, _, _, hnb⟩ := exists_isInGenQuasiEps_bool_witness
  have hfin₂ : InformationTheory.fDiv g₂ P₁ P₀ ≠ ⊤ := by
    rw [show g₂ = fun t : ℝ ↦ (t - 1) ^ 2 from rfl, InformationTheory.fDiv_sub_one_sq]
    exact hnb.chiSq_ne_top
  have htail2 : tailTaylorRemainder g₂ (1 / 2) P₁ P₀ S = 0 := by
    rw [tailTaylorRemainder_def]
    exact integral_eq_zero_of_ae (ae_of_all _ fun x ↦ by
      simp only [Pi.zero_apply]; rw [hd₂_2_fn, hd₁_2]; dsimp only [g₂]; ring)
  have hγ2 : gammaSup g₂ (1 / 2) (1 / 2) (1 / 2) = 0 :=
    (gammaSup_gammaInf_eq_zero_of_thirdDeriv_eq_zero (by norm_num) (by norm_num) (by norm_num)
      fun θ _ ↦ hd₃_2 θ).1
  have htail2' : tailTaylorRemainder g₂ (1 / 2) P₁ P₀ S ≤ 0 * deltaCoeff (1 / 2) P₁ P₀ := by
    rw [htail2, zero_mul]
  have hc2' : (1 / 2 : ℝ) * gammaSup g₂ (1 / 2) (1 / 2) (1 / 2) /
      (3 * iteratedDeriv 2 g₂ 1) ≤ 0 := by
    rw [hγ2]; simp
  have hthm1 := theorem_one_reverse_pinsker hg₂_d2 (by linarith) hnb (by norm_num)
    htail2' hc2' hfin₂
    (Or.inl (((by fun_prop : Continuous g₂).continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds))
  let q₁ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let Q₁ := bernoulliMeasure true false q₁
  let Q₀ := bernoulliMeasure true false q₀
  have hQ₀_pos : ∀ b : Bool, Q₀ {b} ≠ 0 := fun b h0 ↦ by
    have hr : Q₀.real {b} = 0 := by simp [Measure.real, h0]
    cases b
    · rw [bernoulli_eval_false'] at hr; norm_num [q₀] at hr
    · rw [bernoulli_eval_true'] at hr; norm_num [q₀] at hr
  have hQ_ac : Q₁ ≪ Q₀ := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ₀_pos
  have hQ_chi : InformationTheory.chiSqDiv Q₁ Q₀ ≠ ⊤ := by
    rw [InformationTheory.chiSqDiv_of_ac hQ_ac, lintegral_fintype]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)
  have hQ_rn (b : Bool) : (Q₁.rnDeriv Q₀ b).toReal = Q₁.real {b} / Q₀.real {b} := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hQ₀_pos b) (measure_ne_top _ {b}),
      ENNReal.toReal_div]; rfl
  have hloc : IsInLocalQuasiEps (1 / 2) 1 1 Q₁ Q₀ :=
    ⟨by norm_num, by norm_num, by norm_num, hQ_ac, hQ_chi, ae_of_all _ fun b ↦ by
      cases b <;> rw [relPerturb_def, hQ_rn]
      · rw [bernoulli_eval_false', bernoulli_eval_false']; norm_num [q₁, q₀]
      · rw [bernoulli_eval_true', bernoulli_eval_true']; norm_num [q₁, q₀]⟩
  have hchi_q : 0 < chiSqDivReal Q₁ Q₀ := by
    rw [chiSqDivReal_fintype_eq hQ_ac, Fintype.sum_bool, bernoulli_eval_false',
      bernoulli_eval_false', bernoulli_eval_true', bernoulli_eval_true']
    norm_num [q₁, q₀]
  have hγ_loc := gammaSup_gammaInf_eq_zero_of_thirdDeriv_eq_zero (g := g₂)
    (ε := 1 / 2) (m := 1) (M := 1) (by norm_num) (by norm_num) (by norm_num) fun θ _ ↦ hd₃_2 θ
  have hc₂ : (1 / 2 : ℝ) * gammaSup g₂ (1 / 2) 1 1 / (3 * iteratedDeriv 2 g₂ 1) ≤ 0 := by
    rw [hγ_loc.1]; simp
  have hbar₂ : 0 ≤ (1 / 2 : ℝ) * gammaInf g₂ (1 / 2) 1 1 / (3 * iteratedDeriv 2 g₂ 1) := by
    rw [hγ_loc.2]; simp
  have hloc_rat := (local_fDiv_ratio_bounds hg₁_d2 hg₂_d2 (by linarith) (by linarith) hloc
    (by norm_num) hchi_q (by norm_num) le_rfl le_rfl hbar₂ hc₂).2
  refine ⟨hg₁_d2, hg₂_d2, by linarith, by linarith,
    ⟨P₁, P₀, S, inferInstance, inferInstance, hnb, hthm1.1, hthm1.2.1⟩,
    ⟨Q₁, Q₀, inferInstance, inferInstance, hloc, hloc_rat⟩⟩

end NonVacuityWitness

end Papers.arxiv_2406_00939
