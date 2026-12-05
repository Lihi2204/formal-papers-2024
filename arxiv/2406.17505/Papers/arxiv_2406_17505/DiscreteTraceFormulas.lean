module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2406_17505.Circuits
public import Papers.arxiv_2406_17505.FunctionalCalculus
public import Papers.arxiv_2406_17505.Joukowsky
public import Papers.arxiv_2406_17505.KestenMcKaySpectral
public import Papers.arxiv_2406_17505.NonBacktrackingOp
public import Papers.arxiv_2406_17505.PrimeCircuits
public import Papers.arxiv_2406_17505.SpectralMeasures
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.Combinatorics.SpectralGraph.NonBacktracking.ChebyshevPoly
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2406_17505.StieltjesTransforms

/-!
# Discrete Pre-Trace and Trace Formulas for Regular Graphs

This module formalizes Section 5 (`\section{Discrete pre-trace and trace formulas}`) of Gong, Li,
and Liu (*Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
regular graphs*, `arXiv:2406.17505v3`) together with Lemma 2.5 (`main.tex:284-289`) under
standard Lean axioms:

- **Section 5.1 (Pre-trace formula)**:
  `integral_vertexSpectralMeasure_eq_inner_spectralChebyshevOp` and Theorem 5.1
  (`integral_vertexSpectralMeasure_eq_kestenMcKay_add_tsum`).
- **Lemma 2.5 & Section 5.2 (Empirical eigenvalue measure & circuit trace formula)**:
  `isHermitian_adjMatrix`, `graphSpectralMeasure_eq_empirical_adjMatrix_eigenvalues`,
  `graphSpectralMeasure_eq_empiricalMeasureOfFintype_adjMatrix`,
  `graphSpectralMeasure_eq_sum_dirac_adjMatrix_eigenvalues` (`main.tex:284-289`),
  `sum_h_adjMatrix_eigenvalues_eq`, absolute convergence `summable_norm_circuit_trace_term`, and
  Theorem 5.2 (`sum_eigenvalues_eq_card_mul_integral_add_tsum_circuit`).
- **Section 5.2 (Prime-circuit trace formula)**: cosine coefficient formula
  `chebyshevContourCoeff_one_eq_cos_integral` and Theorem 5.3
  (`sum_eigenvalues_eq_card_mul_integral_add_tsum_primeCircuitClass` and
  `sum_eigenvalues_eq_card_mul_intervalIntegral_add_tsum_primeCircuitClass`).
- **Converse trace formula (`\eqref{convergent}`)**: see
  `Papers.arxiv_2406_17505.ConverseTraceFormula`.
-/

public section

namespace Papers.arxiv_2406_17505

open Complex Filter MeasureTheory Polynomial Set TauCeti TauCeti.SerreGraph Topology
open PaperLib PaperLib.Polynomial
open scoped BigOperators ENNReal InnerProductSpace

/-! ### 0. Shared Growth, Joukowsky, and Coefficient Helpers -/

private lemma summable_linear_geom_dtf {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    Summable (fun r : ℕ ↦ (r + 1 : ℝ) * τ ^ r) := by
  have hnr : ‖τ‖ < 1 := by rwa [Real.norm_of_nonneg hτ0]
  have h1 : Summable (fun r : ℕ ↦ (r : ℝ) * τ ^ r) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnr
  exact (h1.add (summable_geometric_of_lt_one hτ0 hτ1)).congr fun r ↦ by ring

private lemma ofReal_mem_joukowskyEllipse_of_abs_le {x R ρ : ℝ} (hR : 1 ≤ R) (hRρ : R < ρ)
    (hx : |x| ≤ R + R⁻¹) : (x : ℂ) ∈ joukowskyEllipse ρ := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hρ_pos : 0 < ρ := hR_pos.trans hRρ
  have hdiff : (ρ + ρ⁻¹) - (R + R⁻¹) = (ρ - R) * (R * ρ - 1) / (R * ρ) := by
    field_simp [hR_pos.ne', hρ_pos.ne']; ring
  have hlt : R + R⁻¹ < ρ + ρ⁻¹ := by
    have hpos : 0 < (ρ - R) * (R * ρ - 1) / (R * ρ) :=
      div_pos (mul_pos (sub_pos.mpr hRρ) (by nlinarith)) (mul_pos hR_pos hρ_pos)
    linarith
  have hsq : x ^ 2 < (ρ + ρ⁻¹) ^ 2 := by
    have h1 : |x| < ρ + ρ⁻¹ := hx.trans_lt hlt
    have h2 : |x| ^ 2 < (ρ + ρ⁻¹) ^ 2 :=
      pow_lt_pow_left₀ h1 (abs_nonneg x) two_ne_zero
    rwa [sq_abs] at h2
  rw [mem_joukowskyEllipse_iff]
  simp only [Complex.ofReal_re, Complex.ofReal_im, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero]
  exact (div_lt_one (sq_pos_of_pos (by positivity))).mpr hsq

/-- Real inverse image of $[-R - R^{-1}, R + R^{-1}]$ under the Joukowsky map on
$\{1 \le |z| \le R\}$. -/
theorem exists_joukowsky_ofReal_between {x R : ℝ} (hR : 1 ≤ R) (hx : |x| ≤ R + R⁻¹) :
    ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R ∧ z + z⁻¹ = (x : ℂ) := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  by_cases hx2 : |x| ≤ 2
  · have hxh : (x / 2) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx2]
    let z : ℂ := ⟨x / 2, Real.sqrt (1 - (x / 2) ^ 2)⟩
    have hy_sq : Real.sqrt (1 - (x / 2) ^ 2) ^ 2 = 1 - (x / 2) ^ 2 :=
      Real.sq_sqrt (by linarith)
    have hnsq : Complex.normSq z = 1 := by rw [Complex.normSq_apply]; dsimp [z]; nlinarith
    have hnorm : ‖z‖ = 1 := by rw [Complex.norm_def, hnsq, Real.sqrt_one]
    have hsum : z + z⁻¹ = (x : ℂ) := by
      apply Complex.ext <;> simp [z, Complex.inv_re, Complex.inv_im, hnsq]
    exact ⟨z, hnorm.ge, hnorm ▸ hR, hsum⟩
  · push Not at hx2
    have hdisc : 0 < x ^ 2 - 4 := by
      have : (2 : ℝ) ^ 2 < |x| ^ 2 := pow_lt_pow_left₀ hx2 (by positivity) two_ne_zero
      rw [sq_abs] at this; linarith
    let s : ℝ := Real.sqrt (x ^ 2 - 4)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
    have hs_sq : s ^ 2 = x ^ 2 - 4 := Real.sq_sqrt hdisc.le
    let r : ℝ := (|x| + s) / 2
    have hr1 : 1 < r := by change 1 < (|x| + s) / 2; linarith
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hrinv : r⁻¹ = (|x| - s) / 2 := inv_eq_of_mul_eq_one_right
      (by change ((|x| + s) / 2) * ((|x| - s) / 2) = 1; nlinarith [sq_abs x])
    have hr_sum : r + r⁻¹ = |x| := by
      rw [hrinv]; change (|x| + s) / 2 + (|x| - s) / 2 = |x|; ring
    have hr_le : r ≤ R := by
      have hdiff : (R - r) * (r * R - 1) = r * R * ((R + R⁻¹) - (r + r⁻¹)) := by
        field_simp [hr_pos.ne', hR_pos.ne']; ring
      have hnn : 0 ≤ (R - r) * (r * R - 1) :=
        hdiff ▸ mul_nonneg (mul_pos hr_pos hR_pos).le (by linarith [hr_sum, hx])
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hnn
        (sub_pos.mpr (one_lt_mul_of_lt_of_le hr1 hR)))
    rcases le_or_gt 0 x with hx0 | hx0
    · refine ⟨(r : ℂ), ?_, ?_, ?_⟩
      · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] using hr1.le
      · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] using hr_le
      · rw [← Complex.ofReal_inv, ← Complex.ofReal_add, hr_sum, abs_of_nonneg hx0]
    · refine ⟨-(r : ℂ), ?_, ?_, ?_⟩
      · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] using hr1.le
      · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] using hr_le
      · rw [inv_neg, ← neg_add, ← Complex.ofReal_inv, ← Complex.ofReal_add, hr_sum,
          abs_of_neg hx0, Complex.ofReal_neg, neg_neg]

private lemma norm_eval_serreChebyshev_ofReal_le_of_abs_le {q' : ℕ∞} (hq' : q' ≠ 0) {x R : ℝ}
    (hR : 1 ≤ R) (hx : |x| ≤ R + R⁻¹) (r : ℕ) :
    ‖(Polynomial.serreChebyshev ℂ q' r).eval (x : ℂ)‖ ≤ (r + 1 : ℝ) * R ^ r := by
  obtain ⟨z, hz1, hzR, hzx⟩ := exists_joukowsky_ofReal_between hR hx
  rw [← hzx]
  calc ‖(Polynomial.serreChebyshev ℂ q' r).eval (z + z⁻¹)‖
      ≤ (r + 1 : ℝ) * ‖z‖ ^ r := Polynomial.norm_eval_serreChebyshev_add_inv_le hq' r hz1
    _ ≤ (r + 1 : ℝ) * R ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR r) (by positivity)

/-- Cast compatibility between complex and real powers $q^{-r/2}$ for $1 \le q$. -/
theorem cpow_neg_div_two_eq_ofReal {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    (q : ℂ) ^ (-(r : ℂ) / 2) = (((q : ℝ) ^ (-((r : ℝ) / 2)) : ℝ) : ℂ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Complex.ofReal_cpow hq_pos.le]; push_cast; ring_nf

/-- Norm identity $\|q^{-r/2}\|_{\mathbb{C}} = q^{-r/2}$ for $1 \le q$. -/
theorem norm_cpow_neg_div_two {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    ‖(q : ℂ) ^ (-(r : ℂ) / 2)‖ = (q : ℝ) ^ (-((r : ℝ) / 2)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [cpow_neg_div_two_eq_ofReal hq r, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _)]

/-! ### 1. Pre-Trace Formula (`Section 5.1`, Theorem 5.1) -/

/-- Spectral-calculus expectation formula for the normalized vertex spectral measure:
$$\int_{\mathbb{R}} h(x)\,d\mu_G^v(x) =
  \langle \mathrm{1}_v, h(q^{-1/2} A)\mathrm{1}_v \rangle.$$ -/
theorem integral_vertexSpectralMeasure_eq_inner_spectralChebyshevOp {Γ : SerreGraph}
    [DecidableEq Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ))
    (v : Γ.V) :
    ∫ x : ℝ, h x ∂(vertexSpectralMeasure Γ hReg hq v : Measure ℝ) =
      ⟪lp.single 2 v 1, spectralChebyshevOp Γ hReg h (lp.single 2 v 1)⟫_ℂ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_half_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hq) (by norm_num)
  have hρ_gt1 : 1 < ρ := hq_half_ge1.trans_lt hρ
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  have hq'_ne : (q : ℕ∞) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  set R₁ : ℝ := ((q : ℝ) ^ (1 / 2 : ℝ) + ρ) / 2
  have hR₁_gt : (q : ℝ) ^ (1 / 2 : ℝ) < R₁ := by dsimp [R₁]; linarith
  have hR₁_lt : R₁ < ρ := by dsimp [R₁]; linarith
  have hR₁_pos : 0 < R₁ := (Real.rpow_pos_of_pos hq_pos _).trans hR₁_gt
  set τ : ℝ := (ρ⁻¹ + R₁⁻¹) / 2
  have hρinv_lt_R₁inv : ρ⁻¹ < R₁⁻¹ :=
    inv_anti₀ hR₁_pos hR₁_lt.le |>.lt_of_ne (fun h0 ↦ hR₁_lt.ne' (inv_injective h0))
  have hτ : τ ∈ Set.Ioo ρ⁻¹ 1 :=
    ⟨by dsimp [τ]; linarith,
     by dsimp [τ]; linarith [hρinv_lt_R₁inv, inv_lt_one_of_one_lt₀ (hq_half_ge1.trans_lt hR₁_gt)]⟩
  have hτ_pos : 0 < τ := (inv_pos.mpr hρ_pos).trans hτ.1
  have hτ_lt_R₁inv : τ < R₁⁻¹ := by dsimp [τ]; linarith
  obtain ⟨C, hC0, hC⟩ := norm_chebyshevContourCoeff_le_of_mem_Ioo hρ_gt1 hτ hh (q : ℕ∞)
  have hprod_lt1 : τ * (q : ℝ) ^ (1 / 2 : ℝ) < 1 := by
    calc τ * (q : ℝ) ^ (1 / 2 : ℝ) < R₁⁻¹ * R₁ :=
          mul_lt_mul'' hτ_lt_R₁inv hR₁_gt hτ_pos.le (Real.rpow_nonneg hq_pos.le _)
      _ = 1 := inv_mul_cancel₀ hR₁_pos.ne'
  have hsupp_ae : ∀ᵐ x ∂(vertexSpectralMeasure Γ hReg hq v : Measure ℝ),
      |x| ≤ (q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [ae_iff.mpr (vertexSpectralMeasure_Icc_compl Γ hReg hq v)] with x hx
    exact abs_le.mpr hx
  have hq_inv_rpow : ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg hq_pos.le]
  let F : ℕ → ℝ → ℂ := fun r x ↦
    chebyshevContourCoeff (q : ℕ∞) h r * (Polynomial.serreChebyshev ℂ (q : ℕ∞) r).eval (x : ℂ)
  have hdom : HasSum
      (fun r : ℕ ↦ ∫ x : ℝ, F r x ∂(vertexSpectralMeasure Γ hReg hq v : Measure ℝ))
      (∫ x : ℝ, h x ∂(vertexSpectralMeasure Γ hReg hq v : Measure ℝ)) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence (ι := ℕ)
      (μ := (vertexSpectralMeasure Γ hReg hq v : Measure ℝ)) (F := F)
      (fun r _ ↦ C * ((r + 1 : ℝ) * (τ * (q : ℝ) ^ (1 / 2 : ℝ)) ^ r))
      (fun r ↦ aestronglyMeasurable_const.mul
        ((Polynomial.serreChebyshev ℂ (q : ℕ∞) r).continuous.aestronglyMeasurable.comp_aemeasurable
          Complex.continuous_ofReal.aemeasurable))
      (fun r ↦ hsupp_ae.mono fun x hx ↦ by
        have hx' : |x| ≤ (q : ℝ) ^ (1 / 2 : ℝ) + ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
          rwa [hq_inv_rpow]
        dsimp only [F]
        rw [norm_mul]
        calc ‖chebyshevContourCoeff (q : ℕ∞) h r‖ *
              ‖(Polynomial.serreChebyshev ℂ (q : ℕ∞) r).eval (x : ℂ)‖
            ≤ (C * τ ^ r) * ((r + 1 : ℝ) * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ r) :=
              mul_le_mul (hC r)
                (norm_eval_serreChebyshev_ofReal_le_of_abs_le hq'_ne hq_half_ge1 hx' r)
                (norm_nonneg _)
                (mul_nonneg hC0 (pow_nonneg (inv_pos.mpr hρ_pos |>.trans hτ.1).le r))
          _ = C * ((r + 1 : ℝ) * (τ * (q : ℝ) ^ (1 / 2 : ℝ)) ^ r) := by rw [mul_pow]; ring)
      (Filter.Eventually.of_forall fun _ ↦
        (summable_linear_geom_dtf
          (mul_nonneg (inv_pos.mpr hρ_pos |>.trans hτ.1).le (Real.rpow_nonneg hq_pos.le _))
          hprod_lt1).mul_left C)
      (integrable_const _)
      (hsupp_ae.mono fun x hx ↦ by
        have hx' : |x| ≤ (q : ℝ) ^ (1 / 2 : ℝ) + ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
          rwa [hq_inv_rpow]
        exact hasSum_chebyshevContourCoeff_mul_serreChebyshev hρ_pos hρ_gt1.ne' hh (q : ℕ∞)
          (ofReal_mem_joukowskyEllipse_of_abs_le hq_half_ge1 hρ hx'))
  let L : (lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) →L[ℂ] ℂ :=
    (innerSL ℂ (lp.single 2 v 1)).comp (ContinuousLinearMap.apply ℂ _ (lp.single 2 v 1))
  have hOp : HasSum
      (fun r : ℕ ↦ ⟪lp.single 2 v 1, (chebyshevContourCoeff (q : ℕ∞) h r •
        Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg)
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) r)) (lp.single 2 v 1)⟫_ℂ)
      ⟪lp.single 2 v 1, spectralChebyshevOp Γ hReg h (lp.single 2 v 1)⟫_ℂ :=
    (hasSum_spectralChebyshevOp hReg hq hρ hh).map L L.continuous
  have hdom' : HasSum
      (fun r : ℕ ↦ ⟪lp.single 2 v 1, (chebyshevContourCoeff (q : ℕ∞) h r •
        Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg)
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) r)) (lp.single 2 v 1)⟫_ℂ)
      (∫ x : ℝ, h x ∂(vertexSpectralMeasure Γ hReg hq v : Measure ℝ)) := by
    refine hdom.congr_fun fun r ↦ ?_
    dsimp only [F]
    rw [MeasureTheory.integral_const_mul]
    simp_rw [← Polynomial.ofReal_eval_serreChebyshev]
    rw [integral_vertexSpectralMeasure_polynomial_ℂ hReg hq v
      (Polynomial.serreChebyshev ℝ (q : ℕ∞) r)]
    have hmap : Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg)
        (Polynomial.serreChebyshev ℝ (q : ℕ∞) r) =
        Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg)
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) r) := by
      rw [← Polynomial.map_algebraMap_serreChebyshev_real, Polynomial.aeval_map_algebraMap]
    rw [hmap, smul_apply, inner_smul_right]
  exact hdom'.unique hOp

private lemma inner_single_nbwOp_single {Γ : SerreGraph} [DecidableEq Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (r : ℕ) (v : Γ.V) :
    ⟪lp.single 2 v 1, nbwOp Γ hReg r (lp.single 2 v 1)⟫_ℂ = (nbwCount Γ r v v : ℂ) := by
  rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one, nbwOp_apply,
    tsum_eq_single v (fun w hw ↦ by simp [hw])]
  simp [nbwMatrix_def]

/-- Absolute summability of the pre-trace geometric walk series in Theorem 5.1. -/
theorem summable_norm_pretrace_term {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) {ρ : ℝ} (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) (v : Γ.V) :
    Summable (fun r : ℕ ↦ ‖(q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
      chebyshevContourCoeff (q : ℕ∞) h (r + 1) * (nbwCount Γ (r + 1) v v : ℂ)‖) := by
  classical
  have hnbw_le : ∀ r : ℕ, ‖((q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
      chebyshevContourCoeff (q : ℕ∞) h (r + 1)) * (nbwCount Γ (r + 1) v v : ℂ)‖ ≤
      ‖((q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) * chebyshevContourCoeff (q : ℕ∞) h (r + 1)) •
        nbwOp Γ hReg (r + 1)‖ := fun r ↦ by
    have hinner : ((q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) * chebyshevContourCoeff (q : ℕ∞) h (r + 1)) *
        (nbwCount Γ (r + 1) v v : ℂ) =
        ⟪lp.single 2 v 1, (((q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
          chebyshevContourCoeff (q : ℕ∞) h (r + 1)) • nbwOp Γ hReg (r + 1))
            (lp.single 2 v 1)⟫_ℂ := by
      rw [smul_apply, inner_smul_right, inner_single_nbwOp_single]
    rw [hinner]
    set x : lp (fun _ : Γ.V ↦ ℂ) 2 := lp.single 2 v (1 : ℂ)
    set T := ((q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
      chebyshevContourCoeff (q : ℕ∞) h (r + 1)) • nbwOp Γ hReg (r + 1)
    have h1 : ‖x‖ = 1 := by simp [x, lp.norm_single]
    calc ‖⟪x, T x⟫_ℂ‖ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm x (T x)
      _ ≤ 1 * (‖T‖ * 1) := by
        rw [h1, one_mul]; exact (T.le_opNorm x).trans_eq (by rw [h1, mul_one, one_mul])
      _ = ‖T‖ := by simp
  have hsumm_op : Summable (fun r : ℕ ↦ ‖((q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
      chebyshevContourCoeff (q : ℕ∞) h (r + 1)) • nbwOp Γ hReg (r + 1)‖) := by
    have h1 := (summable_norm_spectralChebyshevOp hReg hq hρ hh).comp_injective Nat.succ_injective
    refine h1.congr fun r ↦ ?_
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsc : (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg) =
        ((q : ℂ) ^ (-(1 / 2 : ℂ))) • adjOp Γ hReg := by
      ext f u
      change (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (adjOp Γ hReg f u) =
        ((q : ℂ) ^ (-(1 / 2 : ℂ))) * (adjOp Γ hReg f u)
      have hc : (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (q : ℂ) ^ (-(1 / 2 : ℂ)) := by
        rw [Complex.ofReal_cpow hq_pos.le]; push_cast; ring_nf
      rw [hc]
    have hnbw : ((q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2)) • nbwOp Γ hReg (r + 1) =
        Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg)
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) (r + 1)) := by
      rw [hsc, nbwOp_eq_serreChebyshev hReg hq (r + 1), smul_smul, ← Complex.cpow_add _ _ hq_ne,
        show -((r + 1 : ℕ) : ℂ) / 2 + ((r + 1 : ℕ) : ℂ) / 2 = 0 by ring, Complex.cpow_zero,
        one_smul]
    dsimp only [Function.comp_def]
    rw [← hnbw, smul_smul, mul_comm (chebyshevContourCoeff (q : ℕ∞) h (r + 1))]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnbw_le hsumm_op

/-- `HasSum` version of the discrete pre-trace formula (`Theorem \ref{intropretrace}`). -/
theorem hasSum_integral_vertexSpectralMeasure_eq_kestenMcKay {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ} (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) (v : Γ.V) :
    HasSum
      (fun r : ℕ ↦ (q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
        chebyshevContourCoeff (q : ℕ∞) h (r + 1) * (nbwCount Γ (r + 1) v v : ℂ))
      ((∫ x : ℝ, h x ∂(vertexSpectralMeasure Γ hReg hq v : Measure ℝ)) -
        (∫ x : ℝ, h x ∂kestenMcKayMeasure (q : ℝ))) := by
  classical
  have hs := (summable_norm_pretrace_term hReg hq hρ hh v).of_norm.hasSum
  have hspec := integral_vertexSpectralMeasure_eq_inner_spectralChebyshevOp hReg hq hρ hh v
  rw [spectralChebyshevOp_eq_integral_add_tsum hReg hq hρ hh] at hspec
  have hsum_op : Summable (fun r : ℕ ↦ ((q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
      chebyshevContourCoeff (q : ℕ∞) h (r + 1)) • nbwOp Γ hReg (r + 1)) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 := (summable_norm_spectralChebyshevOp hReg hq hρ hh).of_norm.comp_injective
      Nat.succ_injective
    refine h1.congr fun r ↦ ?_
    have hsc : (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg) =
        ((q : ℂ) ^ (-(1 / 2 : ℂ))) • adjOp Γ hReg := by
      ext f u
      change (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (adjOp Γ hReg f u) =
        ((q : ℂ) ^ (-(1 / 2 : ℂ))) * (adjOp Γ hReg f u)
      have hc : (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (q : ℂ) ^ (-(1 / 2 : ℂ)) := by
        rw [Complex.ofReal_cpow hq_pos.le]; push_cast; ring_nf
      rw [hc]
    have hnbw : ((q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2)) • nbwOp Γ hReg (r + 1) =
        Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg)
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) (r + 1)) := by
      rw [hsc, nbwOp_eq_serreChebyshev hReg hq (r + 1), smul_smul, ← Complex.cpow_add _ _ hq_ne,
        show -((r + 1 : ℕ) : ℂ) / 2 + ((r + 1 : ℕ) : ℂ) / 2 = 0 by ring, Complex.cpow_zero,
        one_smul]
    dsimp only [Function.comp_def]
    rw [← hnbw, smul_smul, mul_comm (chebyshevContourCoeff (q : ℕ∞) h (r + 1))]
  let L : (lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) →L[ℂ] ℂ :=
    (innerSL ℂ (lp.single 2 v 1)).comp (ContinuousLinearMap.apply ℂ _ (lp.single 2 v 1))
  have htsum_inner : HasSum
      (fun r : ℕ ↦ (q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
        chebyshevContourCoeff (q : ℕ∞) h (r + 1) * (nbwCount Γ (r + 1) v v : ℂ))
      ⟪lp.single 2 v 1, (∑' r : ℕ, ((q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
        chebyshevContourCoeff (q : ℕ∞) h (r + 1)) • nbwOp Γ hReg (r + 1))
          (lp.single 2 v 1)⟫_ℂ := by
    refine (hsum_op.hasSum.map L L.continuous).congr_fun fun r ↦ ?_
    dsimp only [L, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, innerSL_apply_apply]
    rw [smul_apply, inner_smul_right, inner_single_nbwOp_single, mul_assoc]
  have hnorm1 : ⟪(lp.single 2 v (1 : ℂ) : lp (fun _ : Γ.V ↦ ℂ) 2),
      (lp.single 2 v (1 : ℂ) : lp (fun _ : Γ.V ↦ ℂ) 2)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]; simp [lp.norm_single]
  rw [add_apply, smul_apply, one_apply_eq_self, inner_add_right, inner_smul_right, hnorm1,
    mul_one] at hspec
  have hdiff : ⟪lp.single 2 v 1, (∑' r : ℕ, ((q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
        chebyshevContourCoeff (q : ℕ∞) h (r + 1)) • nbwOp Γ hReg (r + 1))
          (lp.single 2 v 1)⟫_ℂ =
      (∫ x : ℝ, h x ∂(vertexSpectralMeasure Γ hReg hq v : Measure ℝ)) -
        (∫ x : ℝ, h x ∂kestenMcKayMeasure (q : ℝ)) := by linear_combination -hspec
  rwa [← hdiff]

/-- **Theorem 5.1 (Discrete pre-trace formula, `Theorem \ref{intropretrace}`)**: for any
$(q + 1)$-regular Serre graph $\Gamma$ ($q \ge 1$), $\rho > q^{1/2}$, $h$ holomorphic on
$\Omega(\rho)$, and $v \in V(\Gamma)$,
$$\int_{\mathbb{R}} h(x)\,d\mu_G^v(x) =
  \int_{\mathbb{R}} h(x)\,d\mu_q(x) + \sum_{r=1}^{\infty} q^{-r/2} a_{r, q}(h) f_r(v; G).$$ -/
theorem integral_vertexSpectralMeasure_eq_kestenMcKay_add_tsum {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ} (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) (v : Γ.V) :
    ∫ x : ℝ, h x ∂(vertexSpectralMeasure Γ hReg hq v : Measure ℝ) =
      (∫ x : ℝ, h x ∂kestenMcKayMeasure (q : ℝ)) +
        ∑' r : ℕ, (q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
          chebyshevContourCoeff (q : ℕ∞) h (r + 1) * (nbwCount Γ (r + 1) v v : ℂ) := by
  have hsum := (hasSum_integral_vertexSpectralMeasure_eq_kestenMcKay hReg hq hρ hh v).tsum_eq
  linear_combination -hsum

/-! ### 2. Discrete Trace Formula, Circuit Version (`Section 5.2`, Theorem 5.2) -/

/-- The adjacency matrix `Matrix.of (adjMatrix Γ)` of a Serre graph is Hermitian. -/
theorem isHermitian_adjMatrix (Γ : SerreGraph) :
    (Matrix.of (adjMatrix Γ)).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, adjMatrix_def, nbwMatrix_def]
  rw [nbwCount_symm]; simp

/-- Equality of eigenvalue sums $\sum_{k} h(q^{-1/2} \lambda_k(A))$ and
$\sum_{k} h(\lambda_k(q^{-1/2} A))$ for every function $h : \mathbb{C} \to \mathbb{C}$. -/
theorem sum_h_adjMatrix_eigenvalues_eq {Γ : SerreGraph} [Fintype Γ.V] [DecidableEq Γ.V]
    {q : ℕ} (hq : 1 ≤ q) (h : ℂ → ℂ) :
    ∑ k : Γ.V,
        h ((q : ℂ) ^ (-(1 / 2 : ℂ)) * ((isHermitian_adjMatrix Γ).eigenvalues k : ℂ)) =
      ∑ k : Γ.V, h (((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues k : ℝ) : ℂ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := (q : ℝ) ^ (-(1 / 2 : ℝ))
  have hc_eq : (c : ℂ) = (q : ℂ) ^ (-(1 / 2 : ℂ)) := by
    dsimp [c]; rw [Complex.ofReal_cpow hq_pos.le]; push_cast; ring_nf
  let hA := isHermitian_adjMatrix Γ
  let hS := isHermitian_scaledAdjMatrix Γ (q : ℝ)
  let U : Matrix Γ.V Γ.V ℂ := (hA.eigenvectorUnitary : Matrix Γ.V Γ.V ℂ)
  let D : Matrix Γ.V Γ.V ℂ := Matrix.diagonal fun k ↦ ((c * hA.eigenvalues k : ℝ) : ℂ)
  have hS_eq : scaledAdjMatrix Γ (q : ℝ) = U * (D * star U) := by
    have hsmul : scaledAdjMatrix Γ (q : ℝ) = (c : ℂ) • Matrix.of (adjMatrix Γ) := by
      ext u v; rfl
    rw [hsmul]
    conv_lhs => rhs; rw [hA.spectral_theorem]
    change (c : ℂ) • (U * (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) * star U) =
      U * (D * star U)
    rw [Matrix.mul_assoc, ← Matrix.mul_smul, ← Matrix.smul_mul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [D, hij, Complex.ofReal_mul]
  have hchar : (scaledAdjMatrix Γ (q : ℝ)).charpoly =
      ∏ k : Γ.V, (Polynomial.X - Polynomial.C ((c * hA.eigenvalues k : ℝ) : ℂ)) := by
    have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rw [hS_eq, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one,
      Matrix.charpoly_diagonal]
  have hroots_left : (scaledAdjMatrix Γ (q : ℝ)).charpoly.roots =
      Multiset.map (fun k : Γ.V ↦ ((c * hA.eigenvalues k : ℝ) : ℂ)) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hroots_right : (scaledAdjMatrix Γ (q : ℝ)).charpoly.roots =
      Multiset.map (fun k : Γ.V ↦ (hS.eigenvalues k : ℂ)) Finset.univ.val :=
    hS.roots_charpoly_eq_eigenvalues
  have hmap_sum :=
    congrArg (fun m : Multiset ℂ ↦ (m.map h).sum) (hroots_left.symm.trans hroots_right)
  simp only [Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum] at hmap_sum
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hmap_sum
  rw [← hc_eq, Complex.ofReal_mul]

private lemma multiset_map_eigenvalues_scaledAdjMatrix {Γ : SerreGraph} [Fintype Γ.V]
    [DecidableEq Γ.V] (q : ℝ) :
    Multiset.map (fun k : Γ.V ↦ q ^ (-(1 / 2 : ℝ)) * (isHermitian_adjMatrix Γ).eigenvalues k)
        Finset.univ.val =
      Multiset.map (isHermitian_scaledAdjMatrix Γ q).eigenvalues Finset.univ.val := by
  let c : ℝ := q ^ (-(1 / 2 : ℝ))
  let hA := isHermitian_adjMatrix Γ
  let hS := isHermitian_scaledAdjMatrix Γ q
  let U : Matrix Γ.V Γ.V ℂ := (hA.eigenvectorUnitary : Matrix Γ.V Γ.V ℂ)
  let D : Matrix Γ.V Γ.V ℂ := Matrix.diagonal fun k ↦ ((c * hA.eigenvalues k : ℝ) : ℂ)
  have hS_eq : scaledAdjMatrix Γ q = U * (D * star U) := by
    have hsmul : scaledAdjMatrix Γ q = (c : ℂ) • Matrix.of (adjMatrix Γ) := by
      ext u v; rfl
    rw [hsmul]
    conv_lhs => rhs; rw [hA.spectral_theorem]
    change (c : ℂ) • (U * (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) * star U) =
      U * (D * star U)
    rw [Matrix.mul_assoc, ← Matrix.mul_smul, ← Matrix.smul_mul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [D, hij, Complex.ofReal_mul]
  have hchar : (scaledAdjMatrix Γ q).charpoly =
      ∏ k : Γ.V, (Polynomial.X - Polynomial.C ((c * hA.eigenvalues k : ℝ) : ℂ)) := by
    have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rw [hS_eq, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one,
      Matrix.charpoly_diagonal]
  have hroots_left : (scaledAdjMatrix Γ q).charpoly.roots =
      Multiset.map (fun k : Γ.V ↦ ((c * hA.eigenvalues k : ℝ) : ℂ)) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hroots_right : (scaledAdjMatrix Γ q).charpoly.roots =
      Multiset.map (fun k : Γ.V ↦ (hS.eigenvalues k : ℂ)) Finset.univ.val :=
    hS.roots_charpoly_eq_eigenvalues
  have hmap_C :
      Multiset.map ((↑) : ℝ → ℂ)
          (Multiset.map (fun k : Γ.V ↦ c * hA.eigenvalues k) Finset.univ.val) =
        Multiset.map ((↑) : ℝ → ℂ) (Multiset.map hS.eigenvalues Finset.univ.val) := by
    rw [Multiset.map_map, Multiset.map_map]
    exact hroots_left.symm.trans hroots_right
  exact Multiset.map_injective Complex.ofReal_injective hmap_C

/-- **Lemma 2.5 (`main.tex:284-289`, empirical measure form)**: for any finite nonempty Serre
graph $\Gamma$ and $q \in \mathbb{R}$, the normalized spectral measure $\mu_G$ equals the
empirical measure of the scaled adjacency eigenvalues $q^{-1/2}\lambda_k(A)$. -/
theorem graphSpectralMeasure_eq_empirical_adjMatrix_eigenvalues {Γ : SerreGraph} [Fintype Γ.V]
    [DecidableEq Γ.V] [Nonempty Γ.V] (q : ℝ) :
    (graphSpectralMeasure Γ q : Measure ℝ) =
      (TauCeti.Probability.empiricalMeasureOfFintype
        (fun k : Γ.V ↦ q ^ (-(1 / 2 : ℝ)) * (isHermitian_adjMatrix Γ).eigenvalues k) :
        Measure ℝ) := by
  rw [graphSpectralMeasure_def, Matrix.spectralMeasure_def,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
  have hsum_eq := congrArg
    (fun m : Multiset ℝ ↦
      (m.map (fun x : ℝ ↦ ((Fintype.card Γ.V : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac x)).sum)
    (multiset_map_eigenvalues_scaledAdjMatrix (Γ := Γ) q).symm
  simp only [Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum] at hsum_eq
  exact hsum_eq

/-- **Lemma 2.5 (`main.tex:284-289`, `ProbabilityMeasure` form)**: `graphSpectralMeasure Γ q`
equals `empiricalMeasureOfFintype` of the scaled adjacency eigenvalues. -/
theorem graphSpectralMeasure_eq_empiricalMeasureOfFintype_adjMatrix {Γ : SerreGraph}
    [Fintype Γ.V] [DecidableEq Γ.V] [Nonempty Γ.V] (q : ℝ) :
    graphSpectralMeasure Γ q =
      TauCeti.Probability.empiricalMeasureOfFintype
        (fun k : Γ.V ↦ q ^ (-(1 / 2 : ℝ)) * (isHermitian_adjMatrix Γ).eigenvalues k) :=
  ProbabilityMeasure.toMeasure_injective
    (graphSpectralMeasure_eq_empirical_adjMatrix_eigenvalues q)

/-- **Lemma 2.5 (`main.tex:284-289`, Dirac average form)**:
$$\mu_G = \frac{1}{|V|} \sum_{k \in V} \delta_{q^{-1/2}\lambda_k(A)}.$$ -/
theorem graphSpectralMeasure_eq_sum_dirac_adjMatrix_eigenvalues {Γ : SerreGraph} [Fintype Γ.V]
    [DecidableEq Γ.V] [Nonempty Γ.V] (q : ℝ) :
    (graphSpectralMeasure Γ q : Measure ℝ) =
      ((Fintype.card Γ.V : ℕ) : ℝ≥0∞)⁻¹ •
        ∑ k : Γ.V,
          Measure.dirac (q ^ (-(1 / 2 : ℝ)) * (isHermitian_adjMatrix Γ).eigenvalues k) := by
  rw [graphSpectralMeasure_eq_empirical_adjMatrix_eigenvalues q,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Finset.smul_sum]

/-- Absolute convergence of the circuit series in Theorem 5.2 (`\eqref{absolute}`). -/
theorem summable_norm_circuit_trace_term {Γ : SerreGraph} [Finite Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ} (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) :
    Summable (fun r : ℕ ↦ ‖(q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
      chebyshevContourCoeff 1 h (r + 1) * (circuitCount Γ (r + 1) : ℂ)‖) := by
  have := Fintype.ofFinite Γ.V
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hq_half_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hq_ge1 (by norm_num)
  have hρ_gt1 : 1 < ρ := hq_half_ge1.trans_lt hρ
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  set R₁ : ℝ := ((q : ℝ) ^ (1 / 2 : ℝ) + ρ) / 2
  have hR₁_gt : (q : ℝ) ^ (1 / 2 : ℝ) < R₁ := by dsimp [R₁]; linarith
  have hR₁_lt : R₁ < ρ := by dsimp [R₁]; linarith
  have hR₁_pos : 0 < R₁ := (Real.rpow_pos_of_pos hq_pos _).trans hR₁_gt
  set τ : ℝ := (ρ⁻¹ + R₁⁻¹) / 2
  have hρinv_lt_R₁inv : ρ⁻¹ < R₁⁻¹ :=
    inv_anti₀ hR₁_pos hR₁_lt.le |>.lt_of_ne (fun h0 ↦ hR₁_lt.ne' (inv_injective h0))
  have hτ : τ ∈ Set.Ioo ρ⁻¹ 1 :=
    ⟨by dsimp [τ]; linarith,
     by dsimp [τ]; linarith [hρinv_lt_R₁inv, inv_lt_one_of_one_lt₀ (hq_half_ge1.trans_lt hR₁_gt)]⟩
  have hτ_pos : 0 < τ := (inv_pos.mpr hρ_pos).trans hτ.1
  have hτ_lt_R₁inv : τ < R₁⁻¹ := by dsimp [τ]; linarith
  obtain ⟨C, hC0, hC⟩ := norm_chebyshevContourCoeff_le_of_mem_Ioo hρ_gt1 hτ hh (1 : ℕ∞)
  have hprod_lt1 : τ * (q : ℝ) ^ (1 / 2 : ℝ) < 1 := by
    calc τ * (q : ℝ) ^ (1 / 2 : ℝ) < R₁⁻¹ * R₁ :=
          mul_lt_mul'' hτ_lt_R₁inv hR₁_gt hτ_pos.le (Real.rpow_nonneg hq_pos.le _)
      _ = 1 := inv_mul_cancel₀ hR₁_pos.ne'
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
    (((summable_geometric_of_lt_one (by positivity) hprod_lt1).comp_injective
      Nat.succ_injective).mul_left (C * (Fintype.card Γ.V : ℝ) * (q + 1 : ℝ)))
  have hc_le :
      (circuitCount Γ (r + 1) : ℝ) ≤ (Fintype.card Γ.V : ℝ) * ((q + 1 : ℝ) * (q : ℝ) ^ r) := by
    have h1 := circuitCount_le_closedNbwCount hReg.isLocallyFinite (r + 1)
    have h2 := closedNbwCount_le hReg (r + 1)
    have h12 : circuitCount Γ (r + 1) ≤ Fintype.card Γ.V * ((q + 1) * q ^ r) := by
      simpa using h1.trans h2
    exact_mod_cast h12
  have hq_pow : (q : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) * (q : ℝ) ^ r ≤
      ((q : ℝ) ^ (1 / 2 : ℝ)) ^ (r + 1) := by
    have hle : (q : ℝ) ^ r ≤ (q : ℝ) ^ (r + 1) :=
      pow_le_pow_right₀ hq_ge1 (Nat.le_succ r)
    have hprod : (q : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) * (q : ℝ) ^ (r + 1) =
        ((q : ℝ) ^ (1 / 2 : ℝ)) ^ (r + 1) := by
      rw [← Real.rpow_natCast (q : ℝ) (r + 1), ← Real.rpow_add hq_pos,
        ← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 : ℝ)) (r + 1), ← Real.rpow_mul hq_pos.le]
      congr 1; ring
    exact (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hq_pos.le _)).trans_eq hprod
  rw [norm_mul, norm_mul, norm_cpow_neg_div_two hq (r + 1), Complex.norm_natCast]
  calc (q : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) * ‖chebyshevContourCoeff 1 h (r + 1)‖ *
        (circuitCount Γ (r + 1) : ℝ)
      ≤ (q : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) * (C * τ ^ (r + 1)) *
          ((Fintype.card Γ.V : ℝ) * ((q + 1 : ℝ) * (q : ℝ) ^ r)) := by
        gcongr; exact hC (r + 1)
    _ = (C * (Fintype.card Γ.V : ℝ) * (q + 1 : ℝ)) * (τ ^ (r + 1) *
          ((q : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) * (q : ℝ) ^ r)) := by ring
    _ ≤ (C * (Fintype.card Γ.V : ℝ) * (q + 1 : ℝ)) *
          (τ ^ (r + 1) * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ (r + 1)) := by gcongr
    _ = (C * (Fintype.card Γ.V : ℝ) * (q + 1 : ℝ)) * (τ * (q : ℝ) ^ (1 / 2 : ℝ)) ^ (r + 1) := by
        rw [mul_pow]

/-- `HasSum` version of the discrete trace formula, circuit version
(`Theorem \ref{discretetracecircuit}`). -/
theorem hasSum_sum_eigenvalues_sub_card_mul_integral_circuit {Γ : SerreGraph} [Fintype Γ.V]
    [DecidableEq Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) :
    HasSum
      (fun r : ℕ ↦ (q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
        chebyshevContourCoeff 1 h (r + 1) * (circuitCount Γ (r + 1) : ℂ))
      ((∑ k : Γ.V,
          h ((q : ℂ) ^ (-(1 / 2 : ℂ)) * ((isHermitian_adjMatrix Γ).eigenvalues k : ℂ))) -
        (Fintype.card Γ.V : ℂ) * (∫ x : ℝ, h x ∂kestenMcKayMeasure (q : ℝ))) := by
  by_cases hne : IsEmpty Γ.V
  · have hcirc0 : ∀ r : ℕ, circuitCount Γ (r + 1) = 0 := fun r ↦ by
      have : IsEmpty (Circuit Γ (r + 1)) := ⟨fun γ ↦ hne.false γ.base⟩
      rw [circuitCount_def, Nat.card_eq_zero]; exact Or.inl this
    simp [Fintype.card_eq_zero, hcirc0, hasSum_zero]
  have : Nonempty Γ.V := not_isEmpty_iff.mp hne
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_half_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hq) (by norm_num)
  have hρ_gt1 : 1 < ρ := hq_half_ge1.trans_lt hρ
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  set τ : ℝ := (ρ⁻¹ + 1) / 2
  have hτ : τ ∈ Set.Ioo ρ⁻¹ 1 :=
    ⟨by dsimp [τ]; linarith [inv_lt_one_of_one_lt₀ hρ_gt1],
     by dsimp [τ]; linarith [inv_lt_one_of_one_lt₀ hρ_gt1]⟩
  have hτ_pos : 0 < τ := (inv_pos.mpr hρ_pos).trans hτ.1
  obtain ⟨C, hC0, hC⟩ := norm_chebyshevContourCoeff_le_of_mem_Ioo hρ_gt1 hτ hh (1 : ℕ∞)
  have hsum_meas : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
      (hsupp : μ (Set.Icc (-((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))
        ((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))ᶜ = 0),
      HasSum (fun r : ℕ ↦ chebyshevContourCoeff 1 h r *
          ∫ x : ℝ, (Polynomial.vietaLucas ℂ r).eval (x : ℂ) ∂μ)
        (∫ x : ℝ, h x ∂μ) := by
    intro μ _ hsupp
    set R₁ : ℝ := ((q : ℝ) ^ (1 / 2 : ℝ) + ρ) / 2
    have hR₁_gt : (q : ℝ) ^ (1 / 2 : ℝ) < R₁ := by dsimp [R₁]; linarith
    have hR₁_lt : R₁ < ρ := by dsimp [R₁]; linarith
    have hR₁_pos : 0 < R₁ := (Real.rpow_pos_of_pos hq_pos _).trans hR₁_gt
    set τ₁ : ℝ := (ρ⁻¹ + R₁⁻¹) / 2
    have hρinv_lt_R₁inv : ρ⁻¹ < R₁⁻¹ :=
      inv_anti₀ hR₁_pos hR₁_lt.le |>.lt_of_ne (fun h0 ↦ hR₁_lt.ne' (inv_injective h0))
    have hτ₁ : τ₁ ∈ Set.Ioo ρ⁻¹ 1 :=
      ⟨by dsimp [τ₁]; linarith,
       by
         dsimp [τ₁]
         linarith [hρinv_lt_R₁inv, inv_lt_one_of_one_lt₀ (hq_half_ge1.trans_lt hR₁_gt)]⟩
    have hτ₁_pos : 0 < τ₁ := (inv_pos.mpr hρ_pos).trans hτ₁.1
    have hτ₁_lt_R₁inv : τ₁ < R₁⁻¹ := by dsimp [τ₁]; linarith
    obtain ⟨C₁, hC₁0, hC₁⟩ := norm_chebyshevContourCoeff_le_of_mem_Ioo hρ_gt1 hτ₁ hh (1 : ℕ∞)
    have hprod_lt1 : τ₁ * (q : ℝ) ^ (1 / 2 : ℝ) < 1 := by
      calc τ₁ * (q : ℝ) ^ (1 / 2 : ℝ) < R₁⁻¹ * R₁ :=
            mul_lt_mul'' hτ₁_lt_R₁inv hR₁_gt hτ₁_pos.le (Real.rpow_nonneg hq_pos.le _)
        _ = 1 := inv_mul_cancel₀ hR₁_pos.ne'
    have hsupp_ae : ∀ᵐ x ∂μ, |x| ≤ (q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ)) :=
      (ae_iff.mpr hsupp).mono fun _ hx ↦ abs_le.mpr hx
    have hq_inv_rpow : ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg hq_pos.le]
    let F : ℕ → ℝ → ℂ := fun r x ↦
      chebyshevContourCoeff 1 h r * (Polynomial.vietaLucas ℂ r).eval (x : ℂ)
    have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence (ι := ℕ) (μ := μ) (F := F)
      (fun r _ ↦ C₁ * ((r + 1 : ℝ) * (τ₁ * (q : ℝ) ^ (1 / 2 : ℝ)) ^ r))
      (fun r ↦ aestronglyMeasurable_const.mul
        ((Polynomial.vietaLucas ℂ r).continuous.aestronglyMeasurable.comp_aemeasurable
          Complex.continuous_ofReal.aemeasurable))
      (fun r ↦ hsupp_ae.mono fun x hx ↦ by
        have hx' : |x| ≤ (q : ℝ) ^ (1 / 2 : ℝ) + ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
          rwa [hq_inv_rpow]
        dsimp only [F]; rw [norm_mul, ← Polynomial.serreChebyshev_one_left]
        calc ‖chebyshevContourCoeff 1 h r‖ *
              ‖(Polynomial.serreChebyshev ℂ 1 r).eval (x : ℂ)‖
            ≤ (C₁ * τ₁ ^ r) * ((r + 1 : ℝ) * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ r) :=
              mul_le_mul (hC₁ r)
                (norm_eval_serreChebyshev_ofReal_le_of_abs_le (by decide) hq_half_ge1 hx' r)
                (norm_nonneg _) (mul_nonneg hC₁0 (pow_nonneg hτ₁_pos.le r))
          _ = C₁ * ((r + 1 : ℝ) * (τ₁ * (q : ℝ) ^ (1 / 2 : ℝ)) ^ r) := by rw [mul_pow]; ring)
      (Filter.Eventually.of_forall fun _ ↦
        (summable_linear_geom_dtf
          (mul_nonneg hτ₁_pos.le (Real.rpow_nonneg hq_pos.le _)) hprod_lt1).mul_left C₁)
      (integrable_const _)
      (hsupp_ae.mono fun x hx ↦ by
        have hx' : |x| ≤ (q : ℝ) ^ (1 / 2 : ℝ) + ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
          rwa [hq_inv_rpow]
        simpa only [F, Polynomial.serreChebyshev_one_left] using
          hasSum_chebyshevContourCoeff_mul_serreChebyshev hρ_pos hρ_gt1.ne' hh (1 : ℕ∞)
            (ofReal_mem_joukowskyEllipse_of_abs_le hq_half_ge1 hρ hx'))
    exact hdom.congr_fun fun r ↦ (MeasureTheory.integral_const_mul _ _).symm
  have hG_supp : (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)
      (Set.Icc (-((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))
        ((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))ᶜ = 0 := by
    rw [graphSpectralMeasure_def, Matrix.spectralMeasure_def,
      TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Icc.compl]
    have h0 : ∑ i : Γ.V, (Set.Icc (-((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))
        ((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))ᶜ.indicator (1 : ℝ → ℝ≥0∞)
        ((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
        (fun hm ↦ absurd (abs_le.mp (abs_eigenvalue_scaledAdjMatrix_le_stieltjes hReg hq i)) hm) _
    rw [h0, mul_zero]
  have hkm_prob : IsProbabilityMeasure (kestenMcKayMeasure (q : ℝ)) :=
    isProbabilityMeasure_kestenMcKayMeasure (Nat.one_le_cast.mpr hq)
  have hkm_supp : kestenMcKayMeasure (q : ℝ)
      (Set.Icc (-((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))
        ((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))ᶜ = 0 := by
    have h2le : (2 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hsq : 0 ≤ ((q : ℝ) ^ (1 / 2 : ℝ) - (q : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := sq_nonneg _
      have hprod : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hq_pos]; norm_num
      nlinarith
    exact measure_mono_null (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc (neg_le_neg h2le) h2le))
      (ae_iff.mp (ae_mem_Icc_kestenMcKay_stieltjes hq))
  have hsumG := hsum_meas (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) hG_supp
  have hsumQ := hsum_meas (kestenMcKayMeasure (q : ℝ)) hkm_supp
  have hsub := (hsumG.sub hsumQ).const_smul (Fintype.card Γ.V : ℂ)
  simp_rw [smul_eq_mul] at hsub
  rw [mul_sub] at hsub
  have heig_lhs : (Fintype.card Γ.V : ℂ) *
      (∫ x : ℝ, h x ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) =
      ∑ k : Γ.V, h ((q : ℂ) ^ (-(1 / 2 : ℂ)) * ((isHermitian_adjMatrix Γ).eigenvalues k : ℂ)) := by
    have hint := integral_graphSpectralMeasure (Γ := Γ) (q : ℝ) (fun x : ℝ ↦ h (x : ℂ))
    rw [hint, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_mul,
      sum_h_adjMatrix_eigenvalues_eq hq h]
  rw [heig_lhs] at hsub
  have hshift := (hasSum_nat_add_iff' 1).mpr hsub
  have h0 : (Fintype.card Γ.V : ℂ) * (chebyshevContourCoeff 1 h 0 *
      ∫ x : ℝ, (Polynomial.vietaLucas ℂ 0).eval (x : ℂ)
        ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) -
      chebyshevContourCoeff 1 h 0 *
        ∫ x : ℝ, (Polynomial.vietaLucas ℂ 0).eval (x : ℂ) ∂kestenMcKayMeasure (q : ℝ)) = 0 := by
    simp
  rw [Finset.sum_range_one, h0, sub_zero] at hshift
  refine hshift.congr_fun fun r ↦ ?_
  have hG_r : (∫ x : ℝ, (Polynomial.vietaLucas ℂ (r + 1)).eval (x : ℂ)
        ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) -
      (∫ x : ℝ, (Polynomial.vietaLucas ℂ (r + 1)).eval (x : ℂ) ∂kestenMcKayMeasure (q : ℝ)) =
      (q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
        ((circuitCount Γ (r + 1) : ℂ) / (Fintype.card Γ.V : ℂ)) := by
    have hreal := congrArg (fun y : ℝ ↦ (y : ℂ))
      (integral_vietaLucas_graphSpectralMeasure hReg hq (r + 1))
    simp_rw [← Polynomial.ofReal_eval_vietaLucas]
    have hI1 : (∫ x : ℝ, (((Polynomial.vietaLucas ℝ (r + 1)).eval x : ℝ) : ℂ)
          ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) =
        (((∫ x : ℝ, (Polynomial.vietaLucas ℝ (r + 1)).eval x
          ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) : ℝ) : ℂ)) := integral_ofReal
    have hI2 : (∫ x : ℝ, (((Polynomial.vietaLucas ℝ (r + 1)).eval x : ℝ) : ℂ)
          ∂kestenMcKayMeasure (q : ℝ)) =
        (((∫ x : ℝ, (Polynomial.vietaLucas ℝ (r + 1)).eval x
          ∂kestenMcKayMeasure (q : ℝ) : ℝ) : ℂ)) := integral_ofReal
    rw [hI1, hI2, hreal, Complex.ofReal_add, Complex.ofReal_mul,
      ← cpow_neg_div_two_eq_ofReal hq (r + 1)]
    push_cast
    ring
  have hc0 : (Fintype.card Γ.V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [← mul_sub]
  rw [hG_r]
  field_simp [hc0]

/-- **Theorem 5.2 (Discrete trace formula, circuit version, `Theorem \ref{discretetracecircuit}`)**:
for a finite $(q + 1)$-regular Serre graph $\Gamma$ ($q \ge 1$) and $h$ holomorphic on
$\Omega(\rho)$ ($\rho > q^{1/2}$),
$$\sum_{k=1}^{|V|} h(q^{-1/2} \lambda_k(A)) =
  |V| \int_{\mathbb{R}} h(x)\,d\mu_q(x) + \sum_{r=1}^{\infty} q^{-r/2} a_{r,1}(h) c_r(G).$$ -/
theorem sum_eigenvalues_eq_card_mul_integral_add_tsum_circuit {Γ : SerreGraph} [Fintype Γ.V]
    [DecidableEq Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) :
    ∑ k : Γ.V,
        h ((q : ℂ) ^ (-(1 / 2 : ℂ)) * ((isHermitian_adjMatrix Γ).eigenvalues k : ℂ)) =
      (Fintype.card Γ.V : ℂ) * (∫ x : ℝ, h x ∂kestenMcKayMeasure (q : ℝ)) +
        ∑' r : ℕ, (q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
          chebyshevContourCoeff 1 h (r + 1) * (circuitCount Γ (r + 1) : ℂ) := by
  have hsum := (hasSum_sum_eigenvalues_sub_card_mul_integral_circuit hReg hq hρ hh).tsum_eq
  linear_combination -hsum

/-! ### 3. Cosine Formula and Prime-Circuit Trace Formula (`Section 5.2`, Theorem 5.3) -/

/-- Cosine integral representation of the Chebyshev contour coefficient $a_{n,1}(h)$ for any
function continuous on $[-2, 2]$:
$$a_{n,1}(h) = \frac{1}{\pi} \int_0^\pi h(2\cos\theta) \cos(n\theta)\,d\theta.$$ -/
theorem chebyshevContourCoeff_one_eq_cos_integral_of_continuousOn {h : ℂ → ℂ}
    (hh : ContinuousOn (fun x : ℝ ↦ h (x : ℂ)) (Set.Icc (-2 : ℝ) 2)) (n : ℕ) :
    chebyshevContourCoeff 1 h n =
      (Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, h (2 * Complex.cos (θ : ℂ)) * Complex.cos ((n : ℂ) * θ) := by
  rw [chebyshevContourCoeff_one_eq_circleIntegral, circleIntegral]
  have hcont_cos : ContinuousOn (fun θ : ℝ ↦ h (2 * Complex.cos (θ : ℂ))) Set.univ := by
    have hmap : Set.MapsTo (fun θ : ℝ ↦ 2 * Real.cos θ) Set.univ (Set.Icc (-2 : ℝ) 2) := fun θ _ ↦
      ⟨by linarith [Real.neg_one_le_cos θ], by linarith [Real.cos_le_one θ]⟩
    refine (hh.comp (continuous_const.mul Real.continuous_cos).continuousOn hmap).congr
      fun θ _ ↦ ?_
    simp [Complex.ofReal_cos]
  have heq_integrand : ∀ θ : ℝ,
      deriv (circleMap 0 1) θ •
          (h (joukowsky (circleMap 0 1 θ)) * (circleMap 0 1 θ) ^ ((n : ℤ) - 1)) =
        Complex.I * (h (2 * Complex.cos (θ : ℂ)) * Complex.exp ((n : ℂ) * θ * Complex.I)) := by
    intro θ
    have hc : circleMap 0 1 θ = Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [circleMap_zero, Complex.ofReal_one, one_mul]
    have hderiv : deriv (circleMap 0 1) θ = Complex.exp ((θ : ℂ) * Complex.I) * Complex.I := by
      rw [deriv_circleMap, hc]
    have hj : joukowsky (Complex.exp ((θ : ℂ) * Complex.I)) = 2 * Complex.cos (θ : ℂ) := by
      rw [joukowsky_def, ← Complex.exp_neg,
        show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
        ← Complex.ofReal_cos]
      push_cast; ring
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) ^ ((n : ℤ) - 1) *
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) =
        Complex.I * Complex.exp ((n : ℂ) * θ * Complex.I) := by
      have hz0 : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      calc Complex.exp ((θ : ℂ) * Complex.I) ^ ((n : ℤ) - 1) *
            (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)
          = Complex.I * (Complex.exp ((θ : ℂ) * Complex.I) ^ ((n : ℤ) - 1) *
              Complex.exp ((θ : ℂ) * Complex.I) ^ (1 : ℤ)) := by rw [zpow_one]; ring
        _ = Complex.I * Complex.exp ((θ : ℂ) * Complex.I) ^ (n : ℤ) := by
            rw [← zpow_add₀ hz0]; congr 2; ring
        _ = Complex.I * Complex.exp ((n : ℂ) * θ * Complex.I) := by
            rw [zpow_natCast, ← Complex.exp_nat_mul]; congr 2; ring
    rw [smul_eq_mul, hc, hderiv, hj]
    calc (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
          (h (2 * Complex.cos (θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) ^ ((n : ℤ) - 1))
        = h (2 * Complex.cos (θ : ℂ)) *
            (Complex.exp ((θ : ℂ) * Complex.I) ^ ((n : ℤ) - 1) *
              (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) := by ring
      _ = Complex.I * (h (2 * Complex.cos (θ : ℂ)) * Complex.exp ((n : ℂ) * θ * Complex.I)) := by
          rw [hexp]; ring
  simp_rw [heq_integrand]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc,
    show (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.I = (2 * (Real.pi : ℂ))⁻¹ by
      field_simp [Real.pi_ne_zero, Complex.I_ne_zero]]
  let g₁ : ℝ → ℂ := fun θ ↦ h (2 * Complex.cos (θ : ℂ)) * Complex.exp ((n : ℂ) * θ * Complex.I)
  let g₂ : ℝ → ℂ := fun θ ↦ h (2 * Complex.cos (θ : ℂ)) * Complex.exp (-((n : ℂ) * θ * Complex.I))
  have hg₁ : IntervalIntegrable g₁ volume 0 Real.pi :=
    ((hcont_cos.mono (Set.subset_univ _)).mul
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp ((n : ℂ) * θ * Complex.I)).continuousOn).intervalIntegrable_of_Icc
      Real.pi_pos.le
  have hg₁' : IntervalIntegrable g₁ volume Real.pi (2 * Real.pi) :=
    ((hcont_cos.mono (Set.subset_univ _)).mul
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp ((n : ℂ) * θ * Complex.I)).continuousOn).intervalIntegrable_of_Icc
      (by linarith [Real.pi_pos])
  have hg₂ : IntervalIntegrable g₂ volume 0 Real.pi :=
    ((hcont_cos.mono (Set.subset_univ _)).mul
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (-((n : ℂ) * θ * Complex.I))).continuousOn).intervalIntegrable_of_Icc
      Real.pi_pos.le
  have hsplit : (∫ θ in (0 : ℝ)..2 * Real.pi, g₁ θ) =
      (∫ θ in (0 : ℝ)..Real.pi, g₁ θ) + ∫ θ in Real.pi..2 * Real.pi, g₁ θ :=
    (intervalIntegral.integral_add_adjacent_intervals hg₁ hg₁').symm
  have hrefl : (∫ θ in Real.pi..2 * Real.pi, g₁ θ) = ∫ θ in (0 : ℝ)..Real.pi, g₂ θ := by
    have hcomp := intervalIntegral.integral_comp_sub_left g₁ (2 * Real.pi)
      (a := 0) (b := Real.pi)
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [g₁, g₂]
    have hcos_eq : Complex.cos ((2 * Real.pi - θ : ℝ) : ℂ) = Complex.cos (θ : ℂ) := by
      rw [← Complex.ofReal_cos, Real.cos_two_pi_sub, Complex.ofReal_cos]
    have hexp_eq : Complex.exp ((n : ℂ) * ((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((n : ℂ) * θ * Complex.I)) := by
      calc Complex.exp ((n : ℂ) * ((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I)
          = Complex.exp ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
              (-((n : ℂ) * θ * Complex.I))) := by congr 1; push_cast; ring
        _ = Complex.exp ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) *
              Complex.exp (-((n : ℂ) * θ * Complex.I)) := Complex.exp_add _ _
        _ = Complex.exp (-((n : ℂ) * θ * Complex.I)) := by
            rw [Complex.exp_nat_mul_two_pi_mul_I, one_mul]
    rw [hcos_eq, hexp_eq]
  rw [hsplit, hrefl, ← intervalIntegral.integral_add hg₁ hg₂]
  have hcomb : (∫ θ in (0 : ℝ)..Real.pi, g₁ θ + g₂ θ) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, h (2 * Complex.cos (θ : ℂ)) * Complex.cos ((n : ℂ) * θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [g₁, g₂]
    rw [show (n : ℂ) * (θ : ℂ) * Complex.I = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show -((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) = ((-(n * θ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hcomb, ← mul_assoc]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- Cosine integral representation $\hat{h}(n) = a_{n,1}(h)$ for functions holomorphic on
$\Omega(\rho)$ ($\rho > 1$). -/
theorem chebyshevContourCoeff_one_eq_cos_integral {ρ : ℝ} (hρ : 1 < ρ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) (n : ℕ) :
    chebyshevContourCoeff 1 h n =
      (Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, h (2 * Complex.cos (θ : ℂ)) * Complex.cos ((n : ℂ) * θ) :=
  chebyshevContourCoeff_one_eq_cos_integral_of_continuousOn
    (hh.continuousOn.comp Complex.continuous_ofReal.continuousOn fun _ hx ↦
      ofReal_mem_joukowskyEllipse_of_abs_le le_rfl hρ (abs_le.mpr (by norm_num; exact hx)))
    n

/-- Explicit interval-integral expression for $\int_{\mathbb{R}} h(x)\,d\mu_q(x)$ on $[-2, 2]$. -/
theorem integral_kestenMcKayMeasure_eq_intervalIntegral {q : ℕ} (hq : 1 ≤ q) (h : ℂ → ℂ) :
    ∫ x : ℝ, h (x : ℂ) ∂kestenMcKayMeasure (q : ℝ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ x in (-2 : ℝ)..2,
        h (x : ℂ) * (((((q : ℝ) + 1) * Real.sqrt (4 - x ^ 2) /
          (((q : ℝ) ^ (-(1 / 2 : ℝ)) + (q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2)) : ℝ) : ℂ) := by
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hmeas_pdf : Measurable (kestenMcKayPDFReal (q : ℝ)) := by
    have hpdf : kestenMcKayPDFReal (q : ℝ) = (Set.Icc (-2 : ℝ) 2).indicator (fun x : ℝ ↦
        (1 / (2 * Real.pi)) * (((q : ℝ) + 1) * Real.sqrt (4 - x ^ 2) /
          (((q : ℝ) ^ (-(1 / 2 : ℝ)) + (q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2))) := by
      ext x; by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
      · rw [kestenMcKayPDFReal_of_mem_Icc hx, Set.indicator_of_mem hx]
      · rw [kestenMcKayPDFReal_eq_zero_of_notMem_Icc hx, Set.indicator_of_notMem hx]
    exact hpdf ▸ (by fun_prop : Measurable fun x : ℝ ↦ _).indicator measurableSet_Icc
  rw [kestenMcKayMeasure_def, integral_withDensity_eq_integral_toReal_smul
      hmeas_pdf.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo (-2 : ℝ) 2) fun x hx ↦ by
      by_cases hx_icc : x ∈ Set.Icc (-2 : ℝ) 2
      · simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
        have h4 : 4 - x ^ 2 ≤ 0 := by rcases hx with h1 | h2 <;> nlinarith [hx_icc.1, hx_icc.2]
        simp [kestenMcKayPDFReal_of_mem_Icc hx_icc, Real.sqrt_eq_zero_of_nonpos h4]
      · simp [kestenMcKayPDFReal_eq_zero_of_notMem_Icc hx_icc],
    intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (kestenMcKayPDFReal_nonneg hq_real x), Complex.real_smul,
    kestenMcKayPDFReal_of_mem_Icc (Set.Ioo_subset_Icc_self hx)]
  push_cast; ring

private lemma classLength_pos {Γ : SerreGraph} (c : PrimeCircuitClass Γ) : 1 ≤ classLength c :=
  Quotient.inductionOn c fun γ ↦ γ.circuit.length_pos

private lemma circuitDarts_circuitCast_local {Γ : SerreGraph} {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (γ : Circuit Γ r₁) : circuitDarts (circuitCast h γ) = circuitDarts γ := by
  subst h; rfl

private lemma finite_primeCircuitClass_dvd {Γ : SerreGraph} [Finite Γ.V] (hΓ : IsLocallyFinite Γ)
    {r : ℕ} (hr : 1 ≤ r) :
    Finite {c : PrimeCircuitClass Γ // classLength c ∣ r} := by
  have : Finite (Circuit Γ r) := finite_circuit hΓ r
  let f : {c : PrimeCircuitClass Γ // classLength c ∣ r} → Circuit Γ r := fun c ↦
    let γ : PrimeCircuit Γ := Quotient.out c.1
    have hlen : γ.len = classLength c.1 := by rw [← classLength_mk γ, Quotient.out_eq]
    have hdvd : γ.len ∣ r := hlen ▸ c.2
    circuitCast (Nat.div_mul_cancel hdvd)
      (circuitPow γ.circuit (r / γ.len) (Nat.div_pos (Nat.le_of_dvd hr hdvd) γ.circuit.length_pos))
  refine Finite.of_injective f fun c₁ c₂ heq ↦ ?_
  let γ₁ : PrimeCircuit Γ := Quotient.out c₁.1
  let γ₂ : PrimeCircuit Γ := Quotient.out c₂.1
  have hlen₁ : γ₁.len = classLength c₁.1 := by rw [← classLength_mk γ₁, Quotient.out_eq]
  have hlen₂ : γ₂.len = classLength c₂.1 := by rw [← classLength_mk γ₂, Quotient.out_eq]
  have hdvd₁ : γ₁.len ∣ r := hlen₁ ▸ c₁.2
  have hdvd₂ : γ₂.len ∣ r := hlen₂ ▸ c₂.2
  let k₁ : ℕ := r / γ₁.len
  let k₂ : ℕ := r / γ₂.len
  have hk₁ : 1 ≤ k₁ := Nat.div_pos (Nat.le_of_dvd hr hdvd₁) γ₁.circuit.length_pos
  have hk₂ : 1 ≤ k₂ := Nat.div_pos (Nat.le_of_dvd hr hdvd₂) γ₂.circuit.length_pos
  let p₁ : Σ d : ℕ, {γ : Circuit Γ d // IsPrimeCircuit γ} × {k : ℕ // 1 ≤ k ∧ k * d = r} :=
    ⟨γ₁.len, ⟨γ₁.circuit, γ₁.isPrime⟩, ⟨k₁, hk₁, Nat.div_mul_cancel hdvd₁⟩⟩
  let p₂ : Σ d : ℕ, {γ : Circuit Γ d // IsPrimeCircuit γ} × {k : ℕ // 1 ≤ k ∧ k * d = r} :=
    ⟨γ₂.len, ⟨γ₂.circuit, γ₂.isPrime⟩, ⟨k₂, hk₂, Nat.div_mul_cancel hdvd₂⟩⟩
  have hp₁ : circuitDarts (circuitPow p₁.2.1.1 p₁.2.2.1 p₁.2.2.2.1) = circuitDarts (f c₁) :=
    (circuitDarts_circuitCast_local (Nat.div_mul_cancel hdvd₁) _).symm
  have hp₂ : circuitDarts (circuitPow p₂.2.1.1 p₂.2.2.1 p₂.2.2.2.1) = circuitDarts (f c₁) := by
    rw [heq]; exact (circuitDarts_circuitCast_local (Nat.div_mul_cancel hdvd₂) _).symm
  have hp_eq : p₁ = p₂ := (existsUnique_primeCircuit_pow (f c₁)).unique hp₁ hp₂
  have hd_eq : γ₁.len = γ₂.len := congrArg Sigma.fst hp_eq
  have hγ_eq : γ₁ = γ₂ := by
    rcases γ₁ with ⟨l₁, cir₁, ip₁⟩
    rcases γ₂ with ⟨l₂, cir₂, ip₂⟩
    dsimp only at hd_eq
    subst hd_eq
    have h2' := eq_of_heq (Sigma.mk.inj_iff.mp hp_eq).2
    exact congrArg (fun x ↦ (⟨_, x.1.1, x.1.2⟩ : PrimeCircuit Γ)) h2'
  apply Subtype.ext
  calc c₁.1 = Quotient.mk (circuitSetoid Γ) γ₁ := (Quotient.out_eq c₁.1).symm
    _ = Quotient.mk (circuitSetoid Γ) γ₂ := congrArg _ hγ_eq
    _ = c₂.1 := Quotient.out_eq c₂.1

/-- Rearrangement of an absolutely summable circuit trace series into prime circuit classes. -/
theorem hasSum_primeCircuitClass_of_circuit_summable {Γ : SerreGraph} [Finite Γ.V]
    (hΓ : IsLocallyFinite Γ) {w : ℕ → ℂ}
    (hw : Summable (fun r : ℕ ↦ ‖w (r + 1) * (circuitCount Γ (r + 1) : ℂ)‖))
    {S : ℂ} (hS : HasSum (fun r : ℕ ↦ w (r + 1) * (circuitCount Γ (r + 1) : ℂ)) S) :
    Summable (fun p : PrimeCircuitClass Γ × ℕ ↦
        ‖(classLength p.1 : ℂ) * w ((p.2 + 1) * classLength p.1)‖) ∧
      HasSum (fun p : PrimeCircuitClass Γ × ℕ ↦
        (classLength p.1 : ℂ) * w ((p.2 + 1) * classLength p.1)) S ∧
      (∑' γ : PrimeCircuitClass Γ, ∑' n : ℕ,
        (classLength γ : ℂ) * w ((n + 1) * classLength γ)) = S := by
  classical
  have := Fintype.ofFinite Γ.V
  let A := Σ r : ℕ, {c : PrimeCircuitClass Γ // classLength c ∣ r + 1}
  have hfin : ∀ r : ℕ, Finite {c : PrimeCircuitClass Γ // classLength c ∣ r + 1} := fun r ↦
    finite_primeCircuitClass_dvd hΓ (Nat.succ_pos r)
  let g : A → ℂ := fun p ↦ (classLength p.2.1 : ℂ) * w (p.1 + 1)
  have hnorm_sig : Summable (fun p : A ↦ ‖g p‖) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun r ↦ ?_, ?_⟩
    · let _ := Fintype.ofFinite {c : PrimeCircuitClass Γ // classLength c ∣ r + 1}
      exact (hasSum_fintype fun c ↦ ‖g ⟨r, c⟩‖).summable
    · refine hw.congr fun r ↦ ?_
      let _ := Fintype.ofFinite {c : PrimeCircuitClass Γ // classLength c ∣ r + 1}
      rw [tsum_fintype]
      have hcirc : (circuitCount Γ (r + 1) : ℝ) =
          ∑ c : {c : PrimeCircuitClass Γ // classLength c ∣ r + 1}, (classLength c.1 : ℝ) := by
        exact_mod_cast circuitCount_eq_sum_primeCircuitClass (Nat.succ_pos r)
      rw [norm_mul, Complex.norm_natCast, hcirc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [g]
      rw [norm_mul, Complex.norm_natCast, mul_comm]
  have hg : Summable g := hnorm_sig.of_norm
  have hfib : ∀ r : ℕ, HasSum (fun c : {c : PrimeCircuitClass Γ // classLength c ∣ r + 1} ↦
      g ⟨r, c⟩) (w (r + 1) * (circuitCount Γ (r + 1) : ℂ)) := fun r ↦ by
    let _ := Fintype.ofFinite {c : PrimeCircuitClass Γ // classLength c ∣ r + 1}
    convert hasSum_fintype fun c ↦ g ⟨r, c⟩
    have hcirc : (circuitCount Γ (r + 1) : ℂ) =
        ∑ c : {c : PrimeCircuitClass Γ // classLength c ∣ r + 1}, (classLength c.1 : ℂ) := by
      exact_mod_cast circuitCount_eq_sum_primeCircuitClass (Nat.succ_pos r)
    rw [hcirc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  have hsig_eq : (∑' p : A, g p) = S := (hg.hasSum.sigma hfib).unique hS
  have hsig_sum : HasSum g S := hsig_eq ▸ hg.hasSum
  have hsub_eq : ∀ {r₁ r₂ : ℕ} {c₁ : {c : PrimeCircuitClass Γ // classLength c ∣ r₁ + 1}}
      {c₂ : {c : PrimeCircuitClass Γ // classLength c ∣ r₂ + 1}}, r₁ = r₂ → c₁.1 = c₂.1 →
      (⟨r₁, c₁⟩ : A) = ⟨r₂, c₂⟩ := by
    rintro r₁ r₂ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ rfl hceq
    dsimp only at hceq; subst hceq; rfl
  let e : A ≃ PrimeCircuitClass Γ × ℕ :=
    { toFun := fun p ↦ (p.2.1, (p.1 + 1) / classLength p.2.1 - 1)
      invFun := fun q ↦ ⟨(q.2 + 1) * classLength q.1 - 1,
        ⟨q.1, ⟨q.2 + 1, by
          have hpos := Nat.mul_pos (Nat.succ_pos q.2) (classLength_pos q.1)
          rw [Nat.sub_add_cancel hpos, mul_comm]⟩⟩⟩
      left_inv := fun ⟨r, ⟨c, hc⟩⟩ ↦ by
        have hpos : 1 ≤ (r + 1) / classLength c :=
          Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos r) hc) (classLength_pos c)
        have hlen : ((r + 1) / classLength c - 1 + 1) * classLength c - 1 = r := by
          rw [Nat.sub_add_cancel hpos, Nat.div_mul_cancel hc, Nat.add_sub_cancel]
        exact hsub_eq hlen rfl
      right_inv := fun ⟨c, n⟩ ↦ by
        have hpos : 1 ≤ (n + 1) * classLength c := Nat.mul_pos (Nat.succ_pos n) (classLength_pos c)
        ext
        · rfl
        · dsimp only
          rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel _ (classLength_pos c),
            Nat.add_sub_cancel] }
  have he_norm : Summable (fun q : PrimeCircuitClass Γ × ℕ ↦ ‖g (e.symm q)‖) :=
    (e.symm.summable_iff).mpr hnorm_sig
  have he_sum : HasSum (fun q : PrimeCircuitClass Γ × ℕ ↦ g (e.symm q)) S :=
    (e.symm.hasSum_iff).mpr hsig_sum
  have hcongr_val : ∀ q : PrimeCircuitClass Γ × ℕ,
      g (e.symm q) = (classLength q.1 : ℂ) * w ((q.2 + 1) * classLength q.1) := fun ⟨c, n⟩ ↦ by
    have hpos : 1 ≤ (n + 1) * classLength c := Nat.mul_pos (Nat.succ_pos n) (classLength_pos c)
    change (classLength c : ℂ) * w (((n + 1) * classLength c - 1) + 1) = _
    rw [Nat.sub_add_cancel hpos]
  have he_norm' : Summable (fun q : PrimeCircuitClass Γ × ℕ ↦
      ‖(classLength q.1 : ℂ) * w ((q.2 + 1) * classLength q.1)‖) :=
    he_norm.congr fun q ↦ by rw [hcongr_val]
  have he_sum' : HasSum (fun q : PrimeCircuitClass Γ × ℕ ↦
      (classLength q.1 : ℂ) * w ((q.2 + 1) * classLength q.1)) S :=
    he_sum.congr_fun fun q ↦ (hcongr_val q).symm
  refine ⟨he_norm', he_sum', ?_⟩
  have hiter := he_sum'.summable.tsum_prod' fun γ ↦ he_sum'.summable.prod_factor γ
  exact hiter.symm.trans he_sum'.tsum_eq

/-- Absolute summability over $\mathcal{P}(G) \times \mathbb{N}$ of the prime-circuit trace
series in Theorem 5.3. -/
theorem summable_norm_prime_trace_term {Γ : SerreGraph} [Finite Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ} (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) :
    Summable (fun p : PrimeCircuitClass Γ × ℕ ↦
      ‖(classLength p.1 : ℂ) * chebyshevContourCoeff 1 h ((p.2 + 1) * classLength p.1) *
        (q : ℂ) ^ (-(((p.2 + 1) * classLength p.1 : ℕ) : ℂ) / 2)‖) := by
  classical
  have := Fintype.ofFinite Γ.V
  have hq_half_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hq) (by norm_num)
  have hre := (hasSum_primeCircuitClass_of_circuit_summable hReg.isLocallyFinite
    (w := fun m ↦ (q : ℂ) ^ (-(m : ℂ) / 2) * chebyshevContourCoeff 1 h m)
    ((summable_norm_circuit_trace_term hReg hq hρ hh).congr fun r ↦ by ring_nf)
    ((hasSum_sum_eigenvalues_sub_card_mul_integral_circuit hReg hq hρ hh).congr_fun fun r ↦ by
      ring)).1
  exact hre.congr fun p ↦ congrArg norm (by ring)

/-- **Theorem 5.3 (Discrete trace formula, prime version, measure form)**:
$$\sum_{k=1}^{|V|} h(q^{-1/2} \lambda_k(A)) =
  |V| \int_{\mathbb{R}} h(x)\,d\mu_q(x) +
  \sum_{\gamma \in \mathcal{P}(G)} \sum_{n=1}^{\infty}
    \frac{\ell_\gamma \hat{h}(n \ell_\gamma)}{q^{n \ell_\gamma / 2}}.$$ -/
theorem sum_eigenvalues_eq_card_mul_integral_add_tsum_primeCircuitClass {Γ : SerreGraph}
    [Fintype Γ.V] [DecidableEq Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) :
    ∑ k : Γ.V,
        h ((q : ℂ) ^ (-(1 / 2 : ℂ)) * ((isHermitian_adjMatrix Γ).eigenvalues k : ℂ)) =
      (Fintype.card Γ.V : ℂ) * (∫ x : ℝ, h x ∂kestenMcKayMeasure (q : ℝ)) +
        ∑' γ : PrimeCircuitClass Γ, ∑' n : ℕ,
          (classLength γ : ℂ) *
            ((Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
              h (2 * Complex.cos (θ : ℂ)) *
                Complex.cos ((((n + 1) * classLength γ : ℕ) : ℂ) * θ)) *
            (q : ℂ) ^ (-(((n + 1) * classLength γ : ℕ) : ℂ) / 2) := by
  have hq_half_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hq) (by norm_num)
  have hρ_gt1 : 1 < ρ := hq_half_ge1.trans_lt hρ
  have hre := (hasSum_primeCircuitClass_of_circuit_summable hReg.isLocallyFinite
    (w := fun m ↦ (q : ℂ) ^ (-(m : ℂ) / 2) * chebyshevContourCoeff 1 h m)
    ((summable_norm_circuit_trace_term hReg hq hρ hh).congr fun r ↦ by ring_nf)
    ((hasSum_sum_eigenvalues_sub_card_mul_integral_circuit hReg hq hρ hh).congr_fun fun r ↦ by
      ring)).2.2
  simp_rw [← chebyshevContourCoeff_one_eq_cos_integral hρ_gt1 hh]
  have hre' : (∑' γ : PrimeCircuitClass Γ, ∑' n : ℕ,
      (classLength γ : ℂ) * chebyshevContourCoeff 1 h ((n + 1) * classLength γ) *
        (q : ℂ) ^ (-(((n + 1) * classLength γ : ℕ) : ℂ) / 2)) =
      (∑ k : Γ.V,
          h ((q : ℂ) ^ (-(1 / 2 : ℂ)) * ((isHermitian_adjMatrix Γ).eigenvalues k : ℂ))) -
        (Fintype.card Γ.V : ℂ) * (∫ x : ℝ, h x ∂kestenMcKayMeasure (q : ℝ)) := by
    rw [← hre]
    refine tsum_congr fun γ ↦ tsum_congr fun n ↦ by ring
  linear_combination -hre'

/-- **Theorem 5.3 (Explicit interval-integral prime version,
`Theorem \ref{Discretetraceformulaprime version}`)**:
$$\sum_{k=1}^{|V|} h(q^{-1/2} \lambda_k(A)) =
  \frac{|V|}{2\pi} \int_{-2}^2 h(x)
    \frac{(q+1)\sqrt{4 - x^2}}{(q^{-1/2} + q^{1/2})^2 - x^2}\,dx +
  \sum_{\gamma \in \mathcal{P}(G)} \sum_{n=1}^{\infty}
    \frac{\ell_\gamma \hat{h}(n \ell_\gamma)}{q^{n \ell_\gamma / 2}}.$$ -/
theorem sum_eigenvalues_eq_card_mul_intervalIntegral_add_tsum_primeCircuitClass {Γ : SerreGraph}
    [Fintype Γ.V] [DecidableEq Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) :
    ∑ k : Γ.V,
        h ((q : ℂ) ^ (-(1 / 2 : ℂ)) * ((isHermitian_adjMatrix Γ).eigenvalues k : ℂ)) =
      (Fintype.card Γ.V : ℂ) / (2 * (Real.pi : ℂ)) *
          (∫ x in (-2 : ℝ)..2,
            h (x : ℂ) * (((((q : ℝ) + 1) * Real.sqrt (4 - x ^ 2) /
              (((q : ℝ) ^ (-(1 / 2 : ℝ)) + (q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2)) : ℝ) : ℂ)) +
        ∑' γ : PrimeCircuitClass Γ, ∑' n : ℕ,
          (classLength γ : ℂ) *
            ((Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
              h (2 * Complex.cos (θ : ℂ)) *
                Complex.cos ((((n + 1) * classLength γ : ℕ) : ℂ) * θ)) *
            (q : ℂ) ^ (-(((n + 1) * classLength γ : ℕ) : ℂ) / 2) := by
  rw [sum_eigenvalues_eq_card_mul_integral_add_tsum_primeCircuitClass hReg hq hρ hh,
    integral_kestenMcKayMeasure_eq_intervalIntegral hq h]
  congr 1; rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring

end Papers.arxiv_2406_17505
