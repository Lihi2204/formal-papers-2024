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

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2406_17505.Circuits
public import Papers.arxiv_2406_17505.KestenMcKaySpectral
public import Papers.arxiv_2406_17505.NonBacktrackingWalks
public import TauCeti.Combinatorics.Graph.Serre.Basic

import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Combinatorics.SpectralGraph.NonBacktracking.ChebyshevPoly
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Papers.arxiv_2406_17505.BanachExponentialExpansion
import Papers.arxiv_2406_17505.NonBacktrackingOp
import Papers.arxiv_2406_17505.SpecialFunctionExpansions
import Papers.arxiv_2406_17505.StieltjesTransforms

/-!
# Fourier–Laplace Transform, Girth Order, and Heat Trace Formula

This module formalizes the Fourier–Laplace and heat-trace applications in Section 6.5 of Gong,
Li, and Liu (*Discrete trace formulas and holomorphic functional calculus for the adjacency
matrix of regular graphs*, `arXiv:2406.17505v3`) under standard Lean axioms:

- `fourierLaplaceTransform` and `fourierLaplaceTransform_def`: the Fourier–Laplace transform
  $\hat{\mu}(p) = \int_{\mathbb{R}} e^{i p x}\,d\mu(x)$.
- `hasSum_fourierLaplaceTransform_graphSpectralMeasure` and
  `tendstoUniformlyOn_fourierLaplaceTransform_graphSpectralMeasure` (**Theorem 6.2**):
  Bessel expansion of $\hat{\mu}_G(p)$ and uniform convergence on compact subsets of $\mathbb{C}$.
- `girth_ne_top_of_isRegular`, `exists_girth_eq_natCast_of_isRegular`,
  `iteratedDeriv_fourierLaplaceTransform_sub_eq_zero_of_lt_girth`,
  `iteratedDeriv_girth_fourierLaplaceTransform_sub_eq`, and
  `exists_girth_eq_natCast_of_finite` (**Corollary 6.5**, finite-girth necessity, and
  witness): girth as the exact vanishing order of $\hat{\mu}_G - \hat{\mu}_q$ at $p = 0$.
- `heatTrace_graphSpectralMeasure` (**Corollary 6.6** repaired): discrete heat trace formula,
  together with `heatTrace_printed_no_inv_card_false` and `heatTrace_printed_integrand_false`
  disproving the missing $|V|^{-1}$ factor and printed integrand $e^{-t(q^{1/2}-1)^2 x}$ on $K_4$.
-/

public section

namespace Papers.arxiv_2406_17505

open Complex Filter MeasureTheory Metric Polynomial Set TauCeti TauCeti.SerreGraph Topology
open PaperLib PaperLib.Polynomial
open scoped BigOperators ENNReal Matrix

/-! ### 1. Fourier–Laplace Transform and Theorem 6.2 -/

section FourierLaplaceAndGirth

/-- Fourier–Laplace transform $\hat{\mu}(p) = \int_{\mathbb{R}} e^{i p x}\,d\mu(x)$ of a Borel
measure $\mu$ on $\mathbb{R}$ (`Section 6.5`, `main.tex:1194`). -/
noncomputable def fourierLaplaceTransform (μ : Measure ℝ) (p : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * p * (x : ℂ)) ∂μ

/-- Definitional unfolding of `fourierLaplaceTransform`. -/
theorem fourierLaplaceTransform_def (μ : Measure ℝ) (p : ℂ) :
    fourierLaplaceTransform μ p = ∫ x : ℝ, Complex.exp (Complex.I * p * (x : ℂ)) ∂μ := by
  unfold fourierLaplaceTransform; rfl

private lemma hasSum_real_pow_div_factorial_fl (x : ℝ) :
    HasSum (fun j : ℕ ↦ x ^ j / (j.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

private lemma finset_sum_ite_zero_sub (f₀ : ℂ) (tail : ℕ → ℂ) {N : ℕ} (hN1 : 1 ≤ N) :
    (∑ r ∈ Finset.range N, if r = 0 then f₀ else tail r) =
      f₀ + ∑ r ∈ Finset.range N, if r = 0 then 0 else tail r := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN1
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  ring

private lemma fourierLaplace_norm_term_le {Γ : SerreGraph} [Fintype Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {R : ℝ} (_hR : 0 ≤ R) {p : ℂ} (hp : ‖p‖ ≤ R)
    (r : ℕ) :
    ‖if r = 0 then 0 else (q : ℂ) ^ (-(r : ℂ) / 2) * Complex.I ^ r * Complex.besselJ r (2 * p) *
      ((circuitCount Γ r : ℂ) / (Fintype.card Γ.V : ℂ))‖ ≤
      (((q : ℝ) + 1) / (q : ℝ) * Real.exp (R ^ 2)) *
        (((q : ℝ) ^ ((1 : ℝ) / 2) * R) ^ r / (r.factorial : ℝ)) := by
  by_cases hr0 : r = 0
  · subst hr0; simp only [↓reduceIte, norm_zero]; positivity
  · simp only [hr0, ↓reduceIte]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcc := (circuitCount_le_closedNbwCount hReg.isLocallyFinite r).trans
      (closedNbwCount_le hReg r)
    have hb := norm_besselJ_natCast_le_two r (2 * p)
    rw [show ‖2 * p‖ / 2 = ‖p‖ by
      rw [norm_mul, Complex.norm_ofNat, mul_div_cancel_left₀ _ two_ne_zero]] at hb
    have hbR : ‖Complex.besselJ r (2 * p)‖ ≤ (R ^ r / (r.factorial : ℝ)) * Real.exp (R ^ 2) :=
      hb.trans (mul_le_mul
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp r)
          (Nat.cast_nonneg r.factorial))
        (Real.exp_le_exp.mpr (pow_le_pow_left₀ (norm_nonneg _) hp 2))
        (Real.exp_nonneg _) (by positivity))
    have hq_cpow : ‖(q : ℂ) ^ (-(r : ℂ) / 2)‖ = (q : ℝ) ^ (-((r : ℝ) / 2)) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
      congr 1; simp [neg_div]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, hq_cpow,
      norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hdiv_le : (circuitCount Γ r : ℝ) / (Fintype.card Γ.V : ℝ) ≤
        ((q : ℝ) + 1) * (q : ℝ) ^ (r - 1) := by
      rcases Nat.eq_zero_or_pos (Fintype.card Γ.V) with hv0 | hv_pos
      · simp only [hv0, Nat.cast_zero, div_zero]; positivity
      · rw [div_le_iff₀ (Nat.cast_pos.mpr hv_pos), mul_comm]; exact_mod_cast hcc
    have hq_comb : (q : ℝ) ^ (-((r : ℝ) / 2)) * (q : ℝ) ^ (r - 1) =
        ((q : ℝ) ^ ((1 : ℝ) / 2)) ^ r / (q : ℝ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r)
      simp only [Nat.add_sub_cancel]
      rw [← Real.rpow_natCast (q : ℝ) m, ← Real.rpow_add hq_pos,
        ← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / 2)) (m + 1), ← Real.rpow_mul hq_pos.le]
      conv_rhs => rhs; rw [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_sub hq_pos]
      congr 1; push_cast; ring
    calc (q : ℝ) ^ (-((r : ℝ) / 2)) * ‖Complex.besselJ r (2 * p)‖ *
          ((circuitCount Γ r : ℝ) / (Fintype.card Γ.V : ℝ))
        ≤ (q : ℝ) ^ (-((r : ℝ) / 2)) * ((R ^ r / (r.factorial : ℝ)) * Real.exp (R ^ 2)) *
            (((q : ℝ) + 1) * (q : ℝ) ^ (r - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbR (by positivity)) hdiv_le
            (by positivity) (by positivity)
      _ = ((q : ℝ) + 1) * Real.exp (R ^ 2) *
            ((q : ℝ) ^ (-((r : ℝ) / 2)) * (q : ℝ) ^ (r - 1)) * (R ^ r / (r.factorial : ℝ)) := by
          ring
      _ = ((q : ℝ) + 1) * Real.exp (R ^ 2) * (((q : ℝ) ^ ((1 : ℝ) / 2)) ^ r / (q : ℝ)) *
            (R ^ r / (r.factorial : ℝ)) := by rw [hq_comb]
      _ = (((q : ℝ) + 1) / (q : ℝ) * Real.exp (R ^ 2)) *
            (((q : ℝ) ^ ((1 : ℝ) / 2) * R) ^ r / (r.factorial : ℝ)) := by
          rw [mul_pow]; ring

/-- **Theorem 6.2 (`\ref{thm:fourierlaplace}`, `\ref{Fourier-Laplace}`, pointwise series)**:
for a finite nonempty `(q + 1)`-regular Serre graph (`1 ≤ q`) and any `p ∈ ℂ`,
$$\hat{\mu}_G(p) = \hat{\mu}_q(p) +
  \sum_{r=1}^{\infty} q^{-r/2} i^r J_r(2p) \frac{c_r(G)}{|V|}.$$ -/
theorem hasSum_fourierLaplaceTransform_graphSpectralMeasure {Γ : SerreGraph} [Fintype Γ.V]
    [DecidableEq Γ.V] [Nonempty Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q)
    (p : ℂ) :
    HasSum
      (fun r : ℕ ↦
        if r = 0 then fourierLaplaceTransform (kestenMcKayMeasure (q : ℝ)) p
        else (q : ℂ) ^ (-(r : ℂ) / 2) * Complex.I ^ r * Complex.besselJ r (2 * p) *
          ((circuitCount Γ r : ℂ) / (Fintype.card Γ.V : ℂ)))
      (fourierLaplaceTransform (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) p) := by
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have : IsProbabilityMeasure (kestenMcKayMeasure (q : ℝ)) :=
    isProbabilityMeasure_kestenMcKayMeasure hq_real
  have hkm_summ_int :
      Summable (fun r : ℕ ↦
        ∫ x : ℝ, ‖Complex.I ^ r * Complex.besselJ r (2 * p) *
          (Polynomial.vietaLucas ℂ r).eval (x : ℂ)‖ ∂kestenMcKayMeasure (q : ℝ)) := by
    refine ((hasSum_real_pow_div_factorial_fl (2 * ‖p‖)).summable.mul_left
      (Real.exp (‖p‖ ^ 2))).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun r => ?_
    have hae : ∀ᵐ (x : ℝ) ∂kestenMcKayMeasure (q : ℝ),
        ‖Complex.I ^ r * Complex.besselJ r (2 * p) * (Polynomial.vietaLucas ℂ r).eval (x : ℂ)‖ ≤
        Real.exp (‖p‖ ^ 2) * ((2 * ‖p‖) ^ r / (r.factorial : ℝ)) := by
      filter_upwards [ae_mem_Icc_kestenMcKay_stieltjes hq] with x hx
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      have hb := norm_besselJ_natCast_le_two r (2 * p)
      rw [show ‖2 * p‖ / 2 = ‖p‖ by
        rw [norm_mul, Complex.norm_ofNat, mul_div_cancel_left₀ _ two_ne_zero]] at hb
      have hvl : ‖(Polynomial.vietaLucas ℂ r).eval (x : ℂ)‖ ≤ (r : ℝ) + 1 := by
        simpa [Polynomial.serreChebyshev_one_left] using
          norm_eval_serreChebyshev_le_of_mem_Icc (q := 1) le_rfl r hx
      have hr1 : (r : ℝ) + 1 ≤ (2 : ℝ) ^ r := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := r))
      calc ‖Complex.besselJ r (2 * p)‖ * ‖(Polynomial.vietaLucas ℂ r).eval (x : ℂ)‖
          ≤ ((‖p‖ ^ r / (r.factorial : ℝ)) * Real.exp (‖p‖ ^ 2)) * (2 : ℝ) ^ r :=
            mul_le_mul hb (hvl.trans hr1) (norm_nonneg _) (by positivity)
        _ = Real.exp (‖p‖ ^ 2) * ((2 * ‖p‖) ^ r / (r.factorial : ℝ)) := by rw [mul_pow]; ring
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const _) hae).trans_eq (by simp [MeasureTheory.probReal_univ])
  have hkm_series :
      HasSum (fun r : ℕ ↦
        Complex.I ^ r * Complex.besselJ r (2 * p) *
          ∫ x : ℝ, (Polynomial.vietaLucas ℂ r).eval (x : ℂ) ∂kestenMcKayMeasure (q : ℝ))
        (fourierLaplaceTransform (kestenMcKayMeasure (q : ℝ)) p) := by
    have hint := MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun r => integrable_kestenMcKay_of_continuous hq (by fun_prop)) hkm_summ_int
    have hcongr : (fun x : ℝ ↦ ∑' r : ℕ,
        Complex.I ^ r * Complex.besselJ r (2 * p) * (Polynomial.vietaLucas ℂ r).eval (x : ℂ)) =
        fun x : ℝ ↦ Complex.exp (Complex.I * p * (x : ℂ)) := by
      ext x; exact (hasSum_exp_I_mul_eq_besselJ_vietaLucas p (x : ℂ)).tsum_eq
    rw [hcongr] at hint
    have hsumm_c : Summable (fun r : ℕ ↦
        ∫ x : ℝ, Complex.I ^ r * Complex.besselJ r (2 * p) *
          (Polynomial.vietaLucas ℂ r).eval (x : ℂ) ∂kestenMcKayMeasure (q : ℝ)) :=
      hkm_summ_int.of_norm_bounded fun r => norm_integral_le_integral_norm _
    rw [fourierLaplaceTransform_def, ← hint]
    exact hsumm_c.hasSum.congr_fun fun r => (integral_const_mul _ _).symm
  have hspec_series :
      HasSum (fun r : ℕ ↦
        Complex.I ^ r * Complex.besselJ r (2 * p) *
          ∫ x : ℝ, (Polynomial.vietaLucas ℂ r).eval (x : ℂ)
            ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ))
        (fourierLaplaceTransform (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) p) := by
    let hA := isHermitian_scaledAdjMatrix Γ (q : ℝ)
    have hsum_i := hasSum_sum (s := (Finset.univ : Finset Γ.V)) fun i _ =>
      hasSum_exp_I_mul_eq_besselJ_vietaLucas p ((hA.eigenvalues i : ℝ) : ℂ)
    have hscaled := hsum_i.const_smul (((Fintype.card Γ.V : ℕ) : ℝ)⁻¹)
    rw [fourierLaplaceTransform_def, integral_graphSpectralMeasure (Γ := Γ) (q : ℝ)]
    refine hscaled.congr_fun fun r => ?_
    rw [integral_graphSpectralMeasure (Γ := Γ) (q : ℝ), Complex.real_smul, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm, Finset.mul_sum]
  have hdiff := hspec_series.sub hkm_series
  have hterm_diff : ∀ r : ℕ,
      (Complex.I ^ r * Complex.besselJ r (2 * p) *
          ∫ x : ℝ, (Polynomial.vietaLucas ℂ r).eval (x : ℂ)
            ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) -
        (Complex.I ^ r * Complex.besselJ r (2 * p) *
          ∫ x : ℝ, (Polynomial.vietaLucas ℂ r).eval (x : ℂ) ∂kestenMcKayMeasure (q : ℝ)) =
      if r = 0 then 0 else (q : ℂ) ^ (-(r : ℂ) / 2) * Complex.I ^ r * Complex.besselJ r (2 * p) *
        ((circuitCount Γ r : ℂ) / (Fintype.card Γ.V : ℂ)) := by
    intro r; by_cases hr0 : r = 0
    · subst hr0; simp
    · simp only [hr0, ↓reduceIte]
      have hcast_eq : ∀ μ : Measure ℝ,
          (∫ x : ℝ, (Polynomial.vietaLucas ℂ r).eval (x : ℂ) ∂μ) =
          (((∫ x : ℝ, (Polynomial.vietaLucas ℝ r).eval x ∂μ) : ℝ) : ℂ) := by
        intro μ
        have hev : ∀ x : ℝ, (Polynomial.vietaLucas ℂ r).eval (x : ℂ) =
            (((Polynomial.vietaLucas ℝ r).eval x : ℝ) : ℂ) := fun x =>
          (Polynomial.ofReal_eval_vietaLucas x r).symm
        simp_rw [hev, integral_complex_ofReal]
      rw [hcast_eq, hcast_eq, integral_vietaLucas_graphSpectralMeasure hReg hq r]
      push_cast
      have hq_cpow : (((q : ℝ) ^ (-((r : ℝ) / 2)) : ℝ) : ℂ) = (q : ℂ) ^ (-(r : ℂ) / 2) := by
        rw [Complex.ofReal_cpow (Nat.cast_nonneg q)]; congr 1; push_cast; ring
      rw [hq_cpow]; ring
  rw [funext hterm_diff] at hdiff
  have hzero_term := hasSum_single (0 : ℕ) (f := fun r : ℕ ↦
      if r = 0 then fourierLaplaceTransform (kestenMcKayMeasure (q : ℝ)) p else 0)
    (fun r hr => ite_eq_right_iff.mpr fun h => absurd h hr)
  simpa [sub_add_cancel] using (hdiff.add hzero_term).congr_fun fun r => by
    by_cases hr0 : r = 0 <;> simp [hr0]

/-- **Theorem 6.2 (`\ref{thm:fourierlaplace}`, uniform convergence on compacts)**:
the partial sums of the Fourier–Laplace expansion converge uniformly on every compact subset
`K ⊆ ℂ`. -/
theorem tendstoUniformlyOn_fourierLaplaceTransform_graphSpectralMeasure {Γ : SerreGraph}
    [Fintype Γ.V] [DecidableEq Γ.V] [Nonempty Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun p : ℂ ↦
        ∑ r ∈ Finset.range N,
          if r = 0 then fourierLaplaceTransform (kestenMcKayMeasure (q : ℝ)) p
          else (q : ℂ) ^ (-(r : ℂ) / 2) * Complex.I ^ r * Complex.besselJ r (2 * p) *
            ((circuitCount Γ r : ℂ) / (Fintype.card Γ.V : ℂ)))
      (fourierLaplaceTransform (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ))
      atTop K := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hK_bound : ∀ p ∈ K, ‖p‖ ≤ R := fun p hp => by
    have hmem := hR₀ hp
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  let tail : ℕ → ℂ → ℂ := fun r p =>
    if r = 0 then 0 else (q : ℂ) ^ (-(r : ℂ) / 2) * Complex.I ^ r * Complex.besselJ r (2 * p) *
      ((circuitCount Γ r : ℂ) / (Fintype.card Γ.V : ℂ))
  have hunif_tail := tendstoUniformlyOn_tsum_nat (s := K)
    ((hasSum_real_pow_div_factorial_fl ((q : ℝ) ^ ((1 : ℝ) / 2) * R)).summable.mul_left _)
    (fun r p hp => fourierLaplace_norm_term_le hReg hq hR_nn (hK_bound p hp) r)
  have htsum_eq : (fun p : ℂ ↦ ∑' r : ℕ, tail r p) =
      fun p : ℂ ↦ fourierLaplaceTransform (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) p -
        fourierLaplaceTransform (kestenMcKayMeasure (q : ℝ)) p := by
    ext p
    have hs := hasSum_fourierLaplaceTransform_graphSpectralMeasure hReg hq p
    have h0 := hasSum_single (0 : ℕ) (f := fun r : ℕ ↦
        if r = 0 then fourierLaplaceTransform (kestenMcKayMeasure (q : ℝ)) p else 0)
      (fun r hr => ite_eq_right_iff.mpr fun h => absurd h hr)
    exact ((hs.sub h0).congr_fun fun r => by
      dsimp [tail]; by_cases hr0 : r = 0 <;> simp [hr0]).tsum_eq
  rw [htsum_eq] at hunif_tail
  rw [tendstoUniformlyOn_iff] at hunif_tail ⊢
  intro ε hε
  filter_upwards [hunif_tail ε hε, Filter.eventually_ge_atTop 1] with N hN hN1 p hp
  have hNp := hN p hp
  rw [dist_eq_norm] at hNp ⊢
  rw [finset_sum_ite_zero_sub _ _ hN1]
  rwa [sub_add_eq_sub_sub]

/-! ### 2. Corollary 6.5: Girth as Vanishing Order at $p = 0$ -/

/-- Every finite nonempty `(q + 1)`-regular Serre graph (`1 ≤ q`, i.e., minimum degree `≥ 2`)
contains a circuit, so its girth is not `⊤`. -/
theorem girth_ne_top_of_isRegular {Γ : SerreGraph} [Finite Γ.V] [Nonempty Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) : girth Γ ≠ ⊤ := by
  classical
  have : Fintype Γ.V := Fintype.ofFinite Γ.V
  let v₀ : Γ.V := Classical.arbitrary Γ.V
  have hne0 : (outDarts Γ v₀).Nonempty := by
    rw [← Set.ncard_pos (hReg v₀).1, hReg.ncard_outDarts]
    omega
  let d₀ : Γ.E := hne0.some
  have hstep : ∀ d : Γ.E, ∃ d' : Γ.E, d' ∈ outDarts Γ (Γ.tgt d) ∧ d' ≠ Γ.rev d := by
    intro d
    have hpos : 0 < (outDarts Γ (Γ.tgt d) \ {Γ.rev d}).ncard := by
      by_cases hmem : Γ.rev d ∈ outDarts Γ (Γ.tgt d)
      · have hadd := Set.ncard_sdiff_singleton_add_one hmem (hReg (Γ.tgt d)).1
        rw [hReg.ncard_outDarts] at hadd
        omega
      · rw [Set.sdiff_singleton_eq_self hmem, hReg.ncard_outDarts]
        omega
    exact (Set.ncard_pos ((hReg (Γ.tgt d)).1.sdiff)).mp hpos
  let walkDart : ℕ → Γ.E := Nat.rec d₀ fun _ d => (hstep d).choose
  have hwalk_link : ∀ n : ℕ, Γ.src (walkDart (n + 1)) = Γ.tgt (walkDart n) ∧
      walkDart (n + 1) ≠ Γ.rev (walkDart n) := fun n =>
    (hstep (walkDart n)).choose_spec
  have hfinE : Finite Γ.E := by
    have : ∀ v : Γ.V, Finite (outDarts Γ v) := fun v => (hReg v).1.to_subtype
    exact Finite.of_surjective (fun s : Σ v : Γ.V, outDarts Γ v => s.2.1)
      fun e => ⟨⟨Γ.src e, ⟨e, rfl⟩⟩, rfl⟩
  obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite walkDart
  wlog hij_lt : i < j generalizing i j
  · exact this j i hij.symm hEq.symm (by omega)
  set m : ℕ := j - i
  have hm : 1 ≤ m := by omega
  let L : List Γ.E := (List.range m).map fun k => walkDart (i + k)
  have hlen : L.length = m := by simp [L]
  have hneL : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hchain : L.IsChain (fun a b => Γ.tgt a = Γ.src b ∧ b ≠ Γ.rev a) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    rw [hlen] at hk
    simp only [L, List.getElem_map, List.getElem_range]
    have hk_eq : i + (k + 1) = (i + k) + 1 := by omega
    rw [hk_eq]
    exact ⟨(hwalk_link (i + k)).1.symm, (hwalk_link (i + k)).2⟩
  have hhead : L.head? = some (walkDart i) := by
    rw [List.head?_eq_some_head hneL, List.head_eq_getElem]
    simp [L]
  have hlast : L.getLast? = some (walkDart (i + (m - 1))) := by
    rw [List.getLast?_eq_some_getLast hneL, List.getLast_eq_getElem]
    simp [L, hlen]
  have him_eq : i + (m - 1) + 1 = j := by omega
  have hcl : IsCircuitList Γ L := by
    refine ⟨⟨hneL, hchain, fun e he f hf => ?_⟩, fun e he f hf => ?_⟩
    · rw [hhead, Option.mem_def, Option.some.injEq] at he
      rw [hlast, Option.mem_def, Option.some.injEq] at hf
      subst he hf
      rw [hEq, ← him_eq]
      exact (hwalk_link (i + (m - 1))).1.symm
    · rw [hhead, Option.mem_def, Option.some.injEq] at he
      rw [hlast, Option.mem_def, Option.some.injEq] at hf
      subst he hf
      rw [hEq, ← him_eq]
      exact (hwalk_link (i + (m - 1))).2
  let γ : Circuit Γ m := circuitOfDarts L hlen hcl
  have hle : girth Γ ≤ (m : ℕ∞) := sInf_le ⟨m, γ.base, hm, rfl, ⟨γ.walk⟩⟩
  intro htop
  rw [htop, top_le_iff] at hle
  exact ENat.natCast_ne_top m hle

/-- Every finite nonempty `(q + 1)`-regular Serre graph (`1 ≤ q`) has finite natural-number
girth `g : ℕ`. -/
theorem exists_girth_eq_natCast_of_isRegular {Γ : SerreGraph} [Finite Γ.V] [Nonempty Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) : ∃ g : ℕ, girth Γ = (g : ℕ∞) := by
  obtain ⟨g, hg⟩ := ENat.ne_top_iff_exists.mp (girth_ne_top_of_isRegular hReg hq)
  exact ⟨g, hg.symm⟩

private lemma differentiable_fourierLaplaceTransform_of_ae_mem_Icc {μ : Measure ℝ}
    [IsFiniteMeasure μ] {M : ℝ} (hM : 0 ≤ M) (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc (-M) M) :
    Differentiable ℂ (fourierLaplaceTransform μ) := by
  intro p₀
  let F : ℂ → ℝ → ℂ := fun p x => Complex.exp (Complex.I * p * (x : ℂ))
  let F' : ℂ → ℝ → ℂ := fun p x => Complex.I * (x : ℂ) * Complex.exp (Complex.I * p * (x : ℂ))
  have hF_meas : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (F p) μ :=
    Filter.Eventually.of_forall fun p => (by fun_prop : Continuous (F p)).aestronglyMeasurable
  have hF_int : Integrable (F p₀) μ := by
    refine Integrable.of_bound (by fun_prop : Continuous (F p₀)).aestronglyMeasurable
      (Real.exp (‖p₀‖ * M)) ?_
    filter_upwards [hsupp] with x hx; dsimp [F]; rw [Complex.norm_exp]
    have hre : (Complex.I * p₀ * (x : ℂ)).re ≤ ‖p₀‖ * M := by
      calc (Complex.I * p₀ * (x : ℂ)).re ≤ ‖Complex.I * p₀ * (x : ℂ)‖ := Complex.re_le_norm _
        _ = ‖p₀‖ * |x| := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖p₀‖ * M := mul_le_mul_of_nonneg_left (abs_le.mpr hx) (norm_nonneg _)
    exact Real.exp_le_exp.mpr hre
  have h_bound : ∀ᵐ x ∂μ, ∀ p ∈ Metric.ball p₀ 1,
      ‖F' p x‖ ≤ M * Real.exp ((‖p₀‖ + 1) * M) := by
    filter_upwards [hsupp] with x hx p hp
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have hp_norm : ‖p‖ ≤ ‖p₀‖ + 1 := by have := norm_sub_norm_le p p₀; linarith
    dsimp [F']
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp]
    have hre : (Complex.I * p * (x : ℂ)).re ≤ (‖p₀‖ + 1) * M := by
      calc (Complex.I * p * (x : ℂ)).re ≤ ‖Complex.I * p * (x : ℂ)‖ := Complex.re_le_norm _
        _ = ‖p‖ * |x| := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (‖p₀‖ + 1) * M :=
            mul_le_mul hp_norm (abs_le.mpr hx) (abs_nonneg _) (by positivity)
    exact mul_le_mul (abs_le.mpr hx) (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) hM
  have h_diff : ∀ᵐ x ∂μ, ∀ p ∈ Metric.ball p₀ 1, HasDerivAt (fun z => F z x) (F' p x) p := by
    refine Filter.Eventually.of_forall fun x p _ => ?_
    have h1 : HasDerivAt (fun z : ℂ ↦ Complex.I * z * (x : ℂ)) (Complex.I * (x : ℂ)) p := by
      simpa using ((hasDerivAt_id' p).const_mul Complex.I).mul_const (x : ℂ)
    refine ((Complex.hasDerivAt_exp (Complex.I * p * (x : ℂ))).comp p h1).congr_deriv ?_; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds p₀ one_pos)
    hF_meas hF_int (by fun_prop : Continuous (F' p₀)).aestronglyMeasurable
    h_bound (integrable_const _) h_diff).2.differentiableAt

private lemma hasSum_iteratedDeriv_zero_of_tendstoUniformlyOn {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hf : ∀ r : ℕ, Differentiable ℂ (f r)) (hF : Differentiable ℂ F)
    (hunif : TendstoUniformlyOn (fun N : ℕ ↦ fun z : ℂ ↦ ∑ r ∈ Finset.range N, f r z)
      F atTop (Metric.closedBall (0 : ℂ) 1))
    (k : ℕ) (hsumm : Summable (fun r : ℕ ↦ iteratedDeriv k (f r) 0)) :
    HasSum (fun r : ℕ ↦ iteratedDeriv k (f r) 0) (iteratedDeriv k F 0) := by
  have hpart_diff : ∀ N : ℕ, Differentiable ℂ (fun z : ℂ ↦ ∑ r ∈ Finset.range N, f r z) :=
    fun N => Differentiable.fun_sum fun r _ => hf r
  have hpart_cont : ∀ N : ℕ, ContinuousOn (fun z : ℂ ↦
      (1 / z ^ (k + 1)) * ∑ r ∈ Finset.range N, f r z) (Metric.sphere (0 : ℂ) 1) := by
    intro N
    have h0_not : ∀ z ∈ Metric.sphere (0 : ℂ) 1, z ≠ 0 := fun z hz =>
      norm_ne_zero_iff.mp (mem_sphere_zero_iff_norm.mp hz ▸ one_ne_zero)
    exact (continuousOn_const.div (continuousOn_id.pow _) fun z hz =>
      pow_ne_zero _ (h0_not z hz)).mul (hpart_diff N).continuous.continuousOn
  have hunif_int : TendstoUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦ (1 / z ^ (k + 1)) * ∑ r ∈ Finset.range N, f r z)
      (fun z : ℂ ↦ (1 / z ^ (k + 1)) * F z) atTop (Metric.sphere (0 : ℂ) 1) := by
    rw [tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif ε hε] with N hN z hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    rw [dist_eq_norm, ← mul_sub, norm_mul, norm_div, norm_one, norm_pow, hz1, one_pow, div_one,
      one_mul, ← dist_eq_norm]
    exact hN z (Metric.sphere_subset_closedBall hz)
  have hlim_ci := hunif_int.tendsto_circleIntegral_of_continuousOn zero_le_one
    (Filter.Eventually.of_forall hpart_cont)
  have hcF := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul (c := (0 : ℂ))
    zero_lt_one k (hF.differentiableOn (s := Metric.closedBall 0 1))
  simp only [sub_zero, smul_eq_mul] at hcF
  rw [hcF] at hlim_ci
  have hpart_ci : ∀ N : ℕ,
      (∮ z in C(0, 1), (1 / z ^ (k + 1)) * ∑ r ∈ Finset.range N, f r z) =
      ((2 * Real.pi * Complex.I : ℂ) / (k.factorial : ℂ)) *
        ∑ r ∈ Finset.range N, iteratedDeriv k (f r) 0 := by
    intro N
    have hc := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul (c := (0 : ℂ))
      zero_lt_one k ((hpart_diff N).differentiableOn (s := Metric.closedBall 0 1))
    simp only [sub_zero, smul_eq_mul] at hc
    rw [hc, iteratedDeriv_fun_sum fun r _ => (hf r).contDiff.contDiffAt]
  simp_rw [hpart_ci] at hlim_ci
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hfact_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have heq := tendsto_nhds_unique hlim_ci (hsumm.hasSum.tendsto_sum_nat.const_mul _)
  field_simp [h2piI, hfact_ne] at heq
  exact heq.symm ▸ hsumm.hasSum

private lemma iteratedDeriv_pow_zero (m k : ℕ) :
    iteratedDeriv k (fun z : ℂ ↦ z ^ m) 0 = if k = m then (k.factorial : ℂ) else 0 := by
  induction k generalizing m with
  | zero => rcases m with _ | m <;> simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    rcases m with _ | m
    · simp
    · have hderiv : deriv (fun z : ℂ ↦ z ^ (m + 1)) =
          fun z : ℂ ↦ ((m + 1 : ℕ) : ℂ) * z ^ m := by
        ext z; simp [(hasDerivAt_pow (m + 1) z).deriv]
      rw [hderiv, iteratedDeriv_const_mul (hf := (differentiable_pow m).contDiff.contDiffAt), ih m]
      by_cases hkm : k = m
      · subst hkm; simp [Nat.factorial_succ]
      · simp [hkm]

private lemma differentiable_besselJ_two_mul (n : ℕ) :
    Differentiable ℂ (fun p : ℂ ↦ Complex.besselJ n (2 * p)) := by
  intro p
  have heq : (fun z : ℂ ↦ Complex.besselJ n (2 * z)) = fun z : ℂ ↦ (-Complex.I) ^ n *
      Complex.besselI (n : ℤ) (Complex.I * (2 * z)) := by
    ext z; have hb := besselI_I_mul_natCast n (2 * z); push_cast at hb ⊢
    rw [hb, ← mul_assoc]
    have hphase : (-Complex.I) ^ n * Complex.I ^ n = 1 := by
      rw [← mul_pow, show (-Complex.I) * Complex.I = 1 by linear_combination -Complex.I_sq,
        one_pow]
    rw [hphase, one_mul]
  rw [heq]
  exact (((Complex.differentiable_besselI_int n).comp
    (differentiable_id.const_mul 2 |>.const_mul Complex.I)).const_mul _) p

private lemma iteratedDeriv_besselJ_two_mul_zero {n k : ℕ} (hkn : k ≤ n) :
    iteratedDeriv k (fun p : ℂ ↦ Complex.besselJ n (2 * p)) 0 = if k = n then 1 else 0 := by
  let g : ℕ → ℂ → ℂ := fun j p =>
    ((-1 : ℂ) ^ j / ((j.factorial : ℂ) * ((j + n).factorial : ℂ))) * p ^ (2 * j + n)
  have hdom : Summable (fun j : ℕ ↦
      (1 : ℝ) * ((1 : ℝ) ^ j / ((j.factorial : ℝ) * ((j + n).factorial : ℝ)))) := by
    simp only [one_mul, one_pow]
    refine (hasSum_real_pow_div_factorial_fl 1).summable.of_nonneg_of_le (fun _ ↦ by positivity)
      fun j => ?_
    have hfact : (j.factorial : ℝ) ≤ (j.factorial : ℝ) * ((j + n).factorial : ℝ) := by
      have hpos : (1 : ℝ) ≤ ((j + n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      nlinarith [show (0 : ℝ) < (j.factorial : ℝ) by positivity]
    rw [show (1 : ℝ) ^ j / (j.factorial : ℝ) = 1 / (j.factorial : ℝ) by simp]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hfact
  have hunif := tendstoUniformlyOn_tsum_nat (f := g) (s := Metric.closedBall (0 : ℂ) 1) hdom
    fun j p hp => by
      have hp1 : ‖p‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
      simp only [one_mul, one_pow]
      dsimp [g]
      rw [norm_mul, norm_div, norm_pow, norm_pow, norm_neg, norm_one, one_pow,
        norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hp1)
  have htsum_eq : (fun p : ℂ ↦ ∑' j : ℕ, g j p) = fun p : ℂ ↦ Complex.besselJ n (2 * p) := by
    ext p
    refine ((Complex.hasSum_besselJ_natCast n (2 * p)).congr_fun fun j => ?_).tsum_eq
    dsimp [g]; rw [mul_div_cancel_left₀ _ two_ne_zero]; ring
  rw [htsum_eq] at hunif
  have hterm_deriv : ∀ j : ℕ, iteratedDeriv k (g j) 0 = if j = 0 ∧ k = n then 1 else 0 := by
    intro j; dsimp [g]
    rw [iteratedDeriv_const_mul (hf := (differentiable_pow (2 * j + n)).contDiff.contDiffAt),
      iteratedDeriv_pow_zero]
    by_cases hjn : j = 0 ∧ k = n
    · obtain ⟨rfl, rfl⟩ := hjn; simp [Nat.factorial_ne_zero]
    · have hkne : k ≠ 2 * j + n := by omega
      simp [hkne, hjn]
  have hsumm : Summable (fun j : ℕ ↦ iteratedDeriv k (g j) 0) :=
    summable_of_ne_finset_zero (s := {0}) fun j hj => by
      simp [Finset.notMem_singleton.mp hj, hterm_deriv]
  have hsum := hasSum_iteratedDeriv_zero_of_tendstoUniformlyOn
    (fun j => ((differentiable_pow _).const_mul _)) (differentiable_besselJ_two_mul n) hunif k hsumm
  have hsingle := hasSum_single (0 : ℕ) (f := fun j : ℕ ↦ iteratedDeriv k (g j) 0)
    (fun j hj => by simp [hj, hterm_deriv])
  have heq := hsum.unique hsingle
  rw [hterm_deriv 0] at heq
  simpa using heq

private lemma girth_eq_natCast_spec {Γ : SerreGraph} [Finite Γ.V] (hΓ : IsLocallyFinite Γ)
    {g : ℕ} (hg : girth Γ = (g : ℕ∞)) :
    1 ≤ g ∧ (∀ r : ℕ, r < g → circuitCount Γ r = 0) ∧ 0 < circuitCount Γ g := by
  rw [girth_eq_sInf_circuitCount_pos hΓ] at hg
  set S : Set ℕ∞ := {r : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ (n : ℕ∞) = r ∧ 0 < circuitCount Γ n}
  have h1_le : (1 : ℕ∞) ≤ sInf S := le_sInf fun r ⟨n, hn, hnr, _⟩ => hnr ▸ Nat.cast_le.mpr hn
  rw [hg] at h1_le
  have hg1 : 1 ≤ g := Nat.cast_le.mp h1_le
  have hlt : ∀ r : ℕ, r < g → circuitCount Γ r = 0 := by
    intro r hr; by_contra hne
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simp at hne
    · have hle : sInf S ≤ (r : ℕ∞) := sInf_le ⟨r, hr1, rfl, Nat.pos_of_ne_zero hne⟩
      rw [hg] at hle; exact absurd (Nat.cast_le.mp hle) (by omega)
  have hg_mem : (g : ℕ∞) ∈ S := by
    by_contra hnot
    have hsucc_le : ((g + 1 : ℕ) : ℕ∞) ≤ sInf S := by
      refine le_sInf fun r ⟨n, hn, hnr, hpos⟩ => ?_
      subst hnr
      have hne_g : n ≠ g := fun h => hnot ⟨n, hn, congrArg Nat.cast h, hpos⟩
      have hmem : (n : ℕ∞) ∈ S := ⟨n, hn, rfl, hpos⟩
      have hge_g : g ≤ n := Nat.cast_le.mp (hg ▸ sInf_le hmem)
      exact Nat.cast_le.mpr (by omega)
    rw [hg] at hsucc_le; exact absurd (Nat.cast_le.mp hsucc_le) (by omega)
  obtain ⟨n, _, hng, hpos⟩ := hg_mem
  have hng' : n = g := Nat.cast_injective hng; subst hng'
  exact ⟨hg1, hlt, hpos⟩

private lemma iteratedDeriv_fourierLaplaceTransform_sub_eq {Γ : SerreGraph} [Fintype Γ.V]
    [DecidableEq Γ.V] [Nonempty Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q)
    {g : ℕ} (hg : girth Γ = (g : ℕ∞)) {k : ℕ} (hkg : k ≤ g) :
    iteratedDeriv k
      (fun p : ℂ ↦ fourierLaplaceTransform (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) p -
        fourierLaplaceTransform (kestenMcKayMeasure (q : ℝ)) p) 0 =
      if k = g then
        (q : ℂ) ^ (-(g : ℂ) / 2) * Complex.I ^ g *
          ((circuitCount Γ g : ℂ) / (Fintype.card Γ.V : ℂ))
      else 0 := by
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have : IsProbabilityMeasure (kestenMcKayMeasure (q : ℝ)) :=
    isProbabilityMeasure_kestenMcKayMeasure hq_real
  obtain ⟨hg1, hlt_zero, _⟩ := girth_eq_natCast_spec hReg.isLocallyFinite hg
  let Δ : ℂ → ℂ := fun p =>
    fourierLaplaceTransform (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) p -
      fourierLaplaceTransform (kestenMcKayMeasure (q : ℝ)) p
  have hΔ_diff : Differentiable ℂ Δ := by
    let hA := isHermitian_scaledAdjMatrix Γ (q : ℝ)
    let M : ℝ := (q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))
    have hsupp_spec : ∀ᵐ x ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ), x ∈ Set.Icc (-M) M := by
      rw [ae_iff, graphSpectralMeasure_def, Matrix.spectralMeasure_def]
      change ((TauCeti.Probability.empiricalMeasureOfFintype hA.eigenvalues : Measure ℝ)
        (Set.Icc (-M) M)ᶜ) = 0
      rw [TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Icc.compl]
      have hzero : ∀ i : Γ.V,
          (Set.Icc (-M) M)ᶜ.indicator (1 : ℝ → ℝ≥0∞) (hA.eigenvalues i) = 0 := by
        intro i; refine Set.indicator_of_notMem ?_ _
        simp only [Set.mem_compl_iff, not_not, Set.mem_Icc]
        exact abs_le.mp (abs_eigenvalue_scaledAdjMatrix_le_stieltjes hReg hq i)
      simp [hzero]
    exact (differentiable_fourierLaplaceTransform_of_ae_mem_Icc (by dsimp [M]; positivity)
      hsupp_spec).sub
      (differentiable_fourierLaplaceTransform_of_ae_mem_Icc (by norm_num)
        (ae_mem_Icc_kestenMcKay_stieltjes hq))
  let tail : ℕ → ℂ → ℂ := fun r p =>
    if r = 0 then 0 else (q : ℂ) ^ (-(r : ℂ) / 2) * Complex.I ^ r * Complex.besselJ r (2 * p) *
      ((circuitCount Γ r : ℂ) / (Fintype.card Γ.V : ℂ))
  have hunif := tendstoUniformlyOn_fourierLaplaceTransform_graphSpectralMeasure hReg hq
    (isCompact_closedBall (0 : ℂ) 1)
  have hunif_sub : TendstoUniformlyOn (fun N : ℕ ↦ fun p : ℂ ↦ ∑ r ∈ Finset.range N, tail r p)
      Δ atTop (Metric.closedBall 0 1) := by
    rw [tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif ε hε, Filter.eventually_ge_atTop 1] with N hN hN1 p hp
    have hNp := hN p hp
    have hsplit := finset_sum_ite_zero_sub
      (fourierLaplaceTransform (kestenMcKayMeasure (q : ℝ)) p)
      (fun r => (q : ℂ) ^ (-(r : ℂ) / 2) * Complex.I ^ r * Complex.besselJ r (2 * p) *
        ((circuitCount Γ r : ℂ) / (Fintype.card Γ.V : ℂ))) hN1
    rw [hsplit] at hNp; dsimp [Δ, tail]
    rw [dist_eq_norm] at hNp ⊢
    simpa [sub_sub] using hNp
  have htail_diff : ∀ r : ℕ, Differentiable ℂ (tail r) := fun r => by
    dsimp [tail]; by_cases hr0 : r = 0
    · simp [hr0]
    · simp only [hr0, ↓reduceIte]
      exact ((differentiable_besselJ_two_mul r).const_mul _).mul_const _
  have hterm_deriv : ∀ r : ℕ, iteratedDeriv k (tail r) 0 =
      if r = g ∧ k = g then
        (q : ℂ) ^ (-(g : ℂ) / 2) * Complex.I ^ g *
          ((circuitCount Γ g : ℂ) / (Fintype.card Γ.V : ℂ))
      else 0 := by
    intro r
    by_cases hrg : r < g
    · have h0 : tail r = fun _ => 0 := by
        ext p; dsimp [tail]; by_cases hr0 : r = 0 <;> simp [hr0, hlt_zero r hrg]
      have hnot : ¬ (r = g ∧ k = g) := by omega
      rw [h0, iteratedDeriv_const, ite_eq_right_iff.mpr fun h => absurd h hnot]
      simp
    · have hkr : k ≤ r := by omega
      have hr0 : r ≠ 0 := by omega
      dsimp [tail]; simp only [hr0, ↓reduceIte]
      have hfn : (fun p : ℂ ↦ (q : ℂ) ^ (-(r : ℂ) / 2) * Complex.I ^ r *
          Complex.besselJ r (2 * p) * ((circuitCount Γ r : ℂ) / (Fintype.card Γ.V : ℂ))) =
          fun p : ℂ ↦ ((q : ℂ) ^ (-(r : ℂ) / 2) * Complex.I ^ r *
            ((circuitCount Γ r : ℂ) / (Fintype.card Γ.V : ℂ))) *
            Complex.besselJ r (2 * p) := by ext p; ring
      rw [hfn,
        iteratedDeriv_const_mul (hf := (differentiable_besselJ_two_mul r).contDiff.contDiffAt),
        iteratedDeriv_besselJ_two_mul_zero hkr]
      by_cases hkr_eq : k = r
      · subst hkr_eq
        have hkg_eq : k = g := by omega
        subst hkg_eq; simp
      · have hnot : ¬ (r = g ∧ k = g) := by omega
        simp [hkr_eq, hnot]
  have hsumm : Summable (fun r : ℕ ↦ iteratedDeriv k (tail r) 0) :=
    summable_of_ne_finset_zero (s := {g}) fun r hr => by
      simp [Finset.notMem_singleton.mp hr, hterm_deriv]
  have hsum := hasSum_iteratedDeriv_zero_of_tendstoUniformlyOn htail_diff hΔ_diff hunif_sub k hsumm
  have hsingle := hasSum_single g (f := fun r : ℕ ↦ iteratedDeriv k (tail r) 0)
    (fun r hr => by simp [hr, hterm_deriv])
  have heq := hsum.unique hsingle
  rw [hterm_deriv g] at heq
  simpa using heq

/-- **Corollary 6.5 (vanishing of lower derivatives at `p = 0`)**: when `girth Γ = (g : ℕ∞)`,
all derivatives of $\hat{\mu}_G - \hat{\mu}_q$ at $p = 0$ of order `r < g` vanish. -/
theorem iteratedDeriv_fourierLaplaceTransform_sub_eq_zero_of_lt_girth {Γ : SerreGraph}
    [Fintype Γ.V] [DecidableEq Γ.V] [Nonempty Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) {g : ℕ} (hg : girth Γ = (g : ℕ∞)) {r : ℕ} (hr : r < g) :
    iteratedDeriv r
      (fun p : ℂ ↦ fourierLaplaceTransform (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) p -
        fourierLaplaceTransform (kestenMcKayMeasure (q : ℝ)) p) 0 = 0 := by
  rw [iteratedDeriv_fourierLaplaceTransform_sub_eq hReg hq hg hr.le,
    ite_eq_right_iff.mpr (by omega)]

/-- **Corollary 6.5 (girth as exact vanishing order of $\hat{\mu}_G - \hat{\mu}_q$ at `p = 0`)**:
when `girth Γ = (g : ℕ∞)`, the `g`-th derivative at $p = 0$ equals
$$(\hat{\mu}_G - \hat{\mu}_q)^{(g)}(0) = q^{-g/2} i^g \frac{c_g(G)}{|V|} \neq 0.$$ -/
theorem iteratedDeriv_girth_fourierLaplaceTransform_sub_eq {Γ : SerreGraph} [Fintype Γ.V]
    [DecidableEq Γ.V] [Nonempty Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q)
    {g : ℕ} (hg : girth Γ = (g : ℕ∞)) :
    iteratedDeriv g
      (fun p : ℂ ↦ fourierLaplaceTransform (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) p -
        fourierLaplaceTransform (kestenMcKayMeasure (q : ℝ)) p) 0 =
      (q : ℂ) ^ (-(g : ℂ) / 2) * Complex.I ^ g *
        ((circuitCount Γ g : ℂ) / (Fintype.card Γ.V : ℂ)) ∧
      iteratedDeriv g
        (fun p : ℂ ↦ fourierLaplaceTransform (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) p -
          fourierLaplaceTransform (kestenMcKayMeasure (q : ℝ)) p) 0 ≠ 0 := by
  obtain ⟨_, _, hpos⟩ := girth_eq_natCast_spec hReg.isLocallyFinite hg
  have heq := iteratedDeriv_fourierLaplaceTransform_sub_eq hReg hq hg le_rfl
  simp only [↓reduceIte] at heq
  refine ⟨heq, ?_⟩; rw [heq]
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne)) (pow_ne_zero g Complex.I_ne_zero))
    (div_ne_zero (Nat.cast_ne_zero.mpr hpos.ne')
      (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))

private lemma path_eq_of_length_one {Γ : SerreGraph} {a b : Γ.V} (p : Γ.Path a b)
    (hp : p.length = 1) : ∃ e : Quiver.Hom a b, p = e.toPath := by
  cases p with
  | nil => simp at hp
  | cons q e =>
    cases q with
    | nil => exact ⟨e, rfl⟩
    | cons _ _ => simp at hp

private lemma path_eq_of_length_two {Γ : SerreGraph} {a b : Γ.V} (p : Γ.Path a b)
    (hp : p.length = 2) :
    ∃ (c : Γ.V) (e₁ : Quiver.Hom a c) (e₂ : Quiver.Hom c b), p = e₁.toPath.cons e₂ := by
  cases p with
  | nil => simp at hp
  | cons q e₂ =>
    cases q with
    | nil => simp at hp
    | cons r e₁ =>
      cases r with
      | nil => exact ⟨_, e₁, e₂, rfl⟩
      | cons _ _ => simp at hp

private lemma k4_girth_eq_three :
    girth (⊤ : SimpleGraph (Fin 4)).toSerreGraph = (3 : ℕ∞) := by
  let v0 : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V := (0 : Fin 4)
  let v1 : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V := (1 : Fin 4)
  let v2 : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V := (2 : Fin 4)
  let e₁ : @Quiver.Hom (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V
      (⊤ : SimpleGraph (Fin 4)).toSerreGraph.toQuiver v0 v1 := ⟨⟨(0, 1), by decide⟩, rfl, rfl⟩
  let e₂ : @Quiver.Hom (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V
      (⊤ : SimpleGraph (Fin 4)).toSerreGraph.toQuiver v1 v2 := ⟨⟨(1, 2), by decide⟩, rfl, rfl⟩
  let e₃ : @Quiver.Hom (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V
      (⊤ : SimpleGraph (Fin 4)).toSerreGraph.toQuiver v2 v0 := ⟨⟨(2, 0), by decide⟩, rfl, rfl⟩
  let p : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.Path v0 v0 := (e₁.toPath.cons e₂).cons e₃
  have hred : Path.IsReduced (⊤ : SimpleGraph (Fin 4)).toSerreGraph p := by
    rw [Path.isReduced_iff_isChain, Path.darts_cons, Path.darts_cons, Path.darts_toPath]
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have ht : (2 : Fin 4) = 0 :=
        (e₂.2.2.symm.trans (congrArg (⊤ : SimpleGraph (Fin 4)).toSerreGraph.tgt h)).trans
          (((⊤ : SimpleGraph (Fin 4)).toSerreGraph.tgt_rev _).trans e₁.2.1)
      exact absurd ht (by decide)
    · have ht : (0 : Fin 4) = 1 :=
        (e₃.2.2.symm.trans (congrArg (⊤ : SimpleGraph (Fin 4)).toSerreGraph.tgt h)).trans
          (((⊤ : SimpleGraph (Fin 4)).toSerreGraph.tgt_rev _).trans e₂.2.1)
      exact absurd ht (by decide)
  have hle : girth (⊤ : SimpleGraph (Fin 4)).toSerreGraph ≤ (3 : ℕ∞) :=
    sInf_le ⟨3, v0, by decide, rfl, ⟨⟨p, hred, rfl⟩⟩⟩
  have hge : (3 : ℕ∞) ≤ girth (⊤ : SimpleGraph (Fin 4)).toSerreGraph := by
    refine le_sInf fun r ⟨n, v, hn, hnr, ⟨w⟩⟩ => ?_
    subst hnr; apply Nat.cast_le.mpr; by_contra hlt
    have hn_lt : n < 3 := not_le.mp hlt
    have hn12 : n = 1 ∨ n = 2 := by omega
    rcases hn12 with rfl | rfl
    · obtain ⟨e, _⟩ := path_eq_of_length_one w.path w.length
      exact (⊤ : SimpleGraph (Fin 4)).ne_of_adj e.1.adj (e.2.1.trans e.2.2.symm)
    · obtain ⟨c, f₁, f₂, hpf⟩ := path_eq_of_length_two w.path w.length
      have hred_w := w.isReduced
      rw [hpf, Path.isReduced_iff_isChain, Path.darts_cons, Path.darts_toPath] at hred_w
      simp only [List.singleton_append, List.isChain_cons_cons, List.isChain_singleton,
        and_true] at hred_w
      have hrev_eq : f₂.1 = (⊤ : SimpleGraph (Fin 4)).toSerreGraph.rev f₁.1 := by
        apply SimpleGraph.Dart.ext
        exact Prod.ext (f₂.2.1.trans f₁.2.2.symm) (f₂.2.2.trans f₁.2.1.symm)
      exact hred_w hrev_eq
  exact le_antisymm hle hge

/-- Non-vacuity witness for Corollary 6.5: $K_4$ is a finite nonempty `3`-regular Serre graph
(`q = 2`) with finite girth `3`. -/
theorem exists_girth_eq_natCast_of_finite :
    ∃ (Γ : SerreGraph.{0, 0}) (_ : Fintype Γ.V) (_ : DecidableEq Γ.V) (_ : Nonempty Γ.V)
      (q : ℕ) (_ : IsRegular Γ (q + 1)) (_ : 1 ≤ q) (g : ℕ), girth Γ = (g : ℕ∞) :=
  ⟨(⊤ : SimpleGraph (Fin 4)).toSerreGraph, (inferInstance : Fintype (Fin 4)),
    (inferInstance : DecidableEq (Fin 4)), (inferInstance : Nonempty (Fin 4)), 2,
    SimpleGraph.isRegular_toSerreGraph fun v => by fin_cases v <;> decide,
    by decide, 3, k4_girth_eq_three⟩

end FourierLaplaceAndGirth

/-! ### 3. Corollary 6.6: Discrete Heat Trace Formula and Printed-Formula Discrepancies -/

section HeatTraceDiscrepancies

/-- **Corollary 6.6 (Discrete heat trace formula)**: on a finite nonempty `(q + 1)`-regular
Serre graph (`1 ≤ q`), for every `t ∈ ℂ`,
$$\frac{1}{|V|} \sum_{k=1}^{|V|} e^{-\lambda_k(\Delta) t} =
\int_{\mathbb{R}} e^{-((q + 1) - q^{1/2} x) t}\,d\mu_q(x) +
\sum_{r=1}^{\infty} q^{-r/2} \frac{c_r(G)}{|V|} e^{-(q + 1) t} I_r(2 q^{1/2} t),$$
where $\lambda_k(\Delta) = (q + 1) - q^{1/2} \lambda_k(q^{-1/2} A)$. -/
theorem heatTrace_graphSpectralMeasure {Γ : SerreGraph} [Fintype Γ.V] [DecidableEq Γ.V]
    [Nonempty Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (t : ℂ) :
    ((Fintype.card Γ.V : ℂ))⁻¹ *
        ∑ k : Γ.V, Complex.exp
          (-(((q : ℂ) + 1) - (q : ℂ) ^ ((1 : ℂ) / 2) *
            ((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues k : ℂ)) * t) =
      (∫ x : ℝ, Complex.exp (-(((q : ℂ) + 1) - (q : ℂ) ^ ((1 : ℂ) / 2) * (x : ℂ)) * t)
        ∂kestenMcKayMeasure (q : ℝ)) +
        ∑' r : ℕ, (q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
          ((circuitCount Γ (r + 1) : ℂ) / (Fintype.card Γ.V : ℂ)) *
          Complex.exp (-((q : ℂ) + 1) * t) *
          Complex.besselI (r + 1) (2 * (q : ℂ) ^ ((1 : ℂ) / 2) * t) := by
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have : IsProbabilityMeasure (kestenMcKayMeasure (q : ℝ)) :=
    isProbabilityMeasure_kestenMcKayMeasure hq_real
  let p : ℂ := -Complex.I * (q : ℂ) ^ ((1 : ℂ) / 2) * t
  have hexp_ident : ∀ x : ℂ,
      Complex.exp (-((q : ℂ) + 1) * t) * Complex.exp (Complex.I * p * x) =
        Complex.exp (-(((q : ℂ) + 1) - (q : ℂ) ^ ((1 : ℂ) / 2) * x) * t) := by
    intro x; rw [← Complex.exp_add]; congr 1; dsimp [p]
    linear_combination -(q : ℂ) ^ ((1 : ℂ) / 2) * t * x * Complex.I_sq
  have hshift := (hasSum_nat_add_iff' 1).mpr
    ((hasSum_fourierLaplaceTransform_graphSpectralMeasure hReg hq p).mul_left
      (Complex.exp (-((q : ℂ) + 1) * t)))
  simp only [Finset.sum_range_one, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
    and_false] at hshift
  have hlhs :
      Complex.exp (-((q : ℂ) + 1) * t) *
        fourierLaplaceTransform (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) p =
      ((Fintype.card Γ.V : ℂ))⁻¹ *
        ∑ k : Γ.V, Complex.exp
          (-(((q : ℂ) + 1) - (q : ℂ) ^ ((1 : ℂ) / 2) *
            ((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues k : ℂ)) * t) := by
    rw [fourierLaplaceTransform_def, integral_graphSpectralMeasure (Γ := Γ) (q : ℝ)]
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => hexp_ident _)
  have hr0 :
      Complex.exp (-((q : ℂ) + 1) * t) *
        fourierLaplaceTransform (kestenMcKayMeasure (q : ℝ)) p =
      ∫ x : ℝ, Complex.exp (-(((q : ℂ) + 1) - (q : ℂ) ^ ((1 : ℂ) / 2) * (x : ℂ)) * t)
        ∂kestenMcKayMeasure (q : ℝ) := by
    rw [fourierLaplaceTransform_def, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => hexp_ident (x : ℂ))
  rw [hlhs, hr0] at hshift
  refine eq_add_of_sub_eq' ((hshift.congr_fun fun r => ?_).tsum_eq.symm)
  let w : ℂ := 2 * (q : ℂ) ^ ((1 : ℂ) / 2) * t
  have h2p : 2 * p = -Complex.I * w := by dsimp [p, w]; ring
  have hbI : Complex.I ^ (r + 1) * Complex.besselJ ((r + 1 : ℕ) : ℂ) (2 * p) =
      Complex.besselI ((r + 1 : ℕ) : ℂ) w := by
    rw [h2p]
    have hs1 := (Complex.hasSum_besselJ_natCast (r + 1) (-Complex.I * w)).mul_left
      (Complex.I ^ (r + 1))
    have hs2 := Complex.hasSum_besselI_natCast (r + 1) w
    refine hs1.unique (hs2.congr_fun fun j => ?_)
    have hpow : (-Complex.I * w / 2) ^ (2 * j + (r + 1)) =
        ((-1 : ℂ) ^ j * (-Complex.I) ^ (r + 1)) * (w / 2) ^ (2 * j + (r + 1)) := by
      rw [show -Complex.I * w / 2 = (-Complex.I) * (w / 2) by ring, mul_pow, pow_add, pow_mul,
        show (-Complex.I) ^ 2 = -1 by linear_combination Complex.I_sq]
    have hphase : Complex.I ^ (r + 1) * (-Complex.I) ^ (r + 1) = 1 := by
      rw [← mul_pow, show Complex.I * -Complex.I = 1 by linear_combination -Complex.I_sq,
        one_pow]
    rw [hpow]
    calc Complex.I ^ (r + 1) *
          ((-1 : ℂ) ^ j * (((-1 : ℂ) ^ j * (-Complex.I) ^ (r + 1)) *
            (w / 2) ^ (2 * j + (r + 1))) /
            ((j.factorial : ℂ) * ((j + (r + 1)).factorial : ℂ)))
        = (Complex.I ^ (r + 1) * (-Complex.I) ^ (r + 1)) * (((-1 : ℂ) ^ j) ^ 2) *
            ((w / 2) ^ (2 * j + (r + 1)) /
              ((j.factorial : ℂ) * ((j + (r + 1)).factorial : ℂ))) := by ring
      _ = (w / 2) ^ (2 * j + (r + 1)) /
            ((j.factorial : ℂ) * ((j + (r + 1)).factorial : ℂ)) := by
          rw [hphase, one_mul, ← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have hbi_cast : Complex.besselI (r + 1) (2 * (q : ℂ) ^ ((1 : ℂ) / 2) * t) =
      Complex.besselI ((r + 1 : ℕ) : ℂ) (2 * (q : ℂ) ^ ((1 : ℂ) / 2) * t) := by
    push_cast; rfl
  rw [hbi_cast]
  symm
  calc Complex.exp (-((q : ℂ) + 1) * t) *
        ((q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) * Complex.I ^ (r + 1) *
          Complex.besselJ ((r + 1 : ℕ) : ℂ) (2 * p) *
          ((circuitCount Γ (r + 1) : ℂ) / (Fintype.card Γ.V : ℂ)))
      = (q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
          ((circuitCount Γ (r + 1) : ℂ) / (Fintype.card Γ.V : ℂ)) *
          Complex.exp (-((q : ℂ) + 1) * t) *
          (Complex.I ^ (r + 1) * Complex.besselJ ((r + 1 : ℕ) : ℂ) (2 * p)) := by ring
    _ = (q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
          ((circuitCount Γ (r + 1) : ℂ) / (Fintype.card Γ.V : ℂ)) *
          Complex.exp (-((q : ℂ) + 1) * t) *
          Complex.besselI ((r + 1 : ℕ) : ℂ) (2 * (q : ℂ) ^ ((1 : ℂ) / 2) * t) := by rw [hbI]

private def k4Hom {u v : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V} (h : u ≠ v) :
    @Quiver.Hom (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V
      (⊤ : SimpleGraph (Fin 4)).toSerreGraph.toQuiver u v :=
  ⟨SimpleGraph.Dart.mk (u, v) h, rfl, rfl⟩

private lemma k4_adjMatrix (u v : Fin 4) :
    adjMatrix (⊤ : SimpleGraph (Fin 4)).toSerreGraph u v = if u = v then 0 else 1 := by
  have hdeg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree (2 + 1) := fun x => by
    fin_cases x <;> decide
  have hReg : IsRegular (⊤ : SimpleGraph (Fin 4)).toSerreGraph (2 + 1) :=
    SimpleGraph.isRegular_toSerreGraph hdeg
  let u' : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V := u
  let v' : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V := v
  change adjMatrix (⊤ : SimpleGraph (Fin 4)).toSerreGraph u' v' = if u = v then 0 else 1
  have hfin : Finite (Nbw (⊤ : SimpleGraph (Fin 4)).toSerreGraph 1 u' v') :=
    finite_nbw hReg.isLocallyFinite 1 u' v'
  rw [adjMatrix_def, nbwMatrix_def, nbwCount_def]
  by_cases huv : u = v
  · subst huv
    have hemp : IsEmpty (Nbw (⊤ : SimpleGraph (Fin 4)).toSerreGraph 1 u' u') := ⟨fun w => by
      obtain ⟨e, _⟩ := path_eq_of_length_one w.path w.length
      exact (⊤ : SimpleGraph (Fin 4)).ne_of_adj e.1.adj (e.2.1.trans e.2.2.symm)⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hemp)]
    simp only [Nat.cast_zero, ↓reduceIte]
  · have huv' : u' ≠ v' := huv
    have eqv : Nbw (⊤ : SimpleGraph (Fin 4)).toSerreGraph 1 u' v' ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ =>
          ⟨(@k4Hom u' v' huv').toPath, by
            rw [Path.isReduced_iff_isChain, Path.darts_toPath]
            exact List.isChain_singleton _, Quiver.Path.length_toPath _⟩
        left_inv := fun w => by
          apply Nbw.ext_darts
          obtain ⟨e, hpe⟩ := path_eq_of_length_one w.path w.length
          rw [Nbw.darts_def, Nbw.darts_def, hpe, Path.darts_toPath, Path.darts_toPath]
          congr 1; apply SimpleGraph.Dart.ext; exact Prod.ext e.2.1.symm e.2.2.symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eqv, Nat.card_unique]
    simp only [Nat.cast_one, huv, ↓reduceIte]

/-- Counterexample to the missing $|V|^{-1}$ factor in Corollary 6.6 (`main.tex:1236`):
on $K_4$ ($q = 2$, $|V| = 4$) at $t = 0$, the unnormalized LHS equals $4$ while the RHS equals
$1$. -/
theorem heatTrace_printed_no_inv_card_false :
    ¬ (∀ (Γ : SerreGraph.{0, 0}) [Fintype Γ.V] [DecidableEq Γ.V] [Nonempty Γ.V]
        (q : ℕ) (_hReg : IsRegular Γ (q + 1)) (_hq : 1 ≤ q) (t : ℂ),
        ∑ k : Γ.V, Complex.exp
          (-(((q : ℂ) + 1) - (q : ℂ) ^ ((1 : ℂ) / 2) *
            ((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues k : ℂ)) * t) =
          (∫ x : ℝ, Complex.exp (-t * ((q : ℂ) ^ ((1 : ℂ) / 2) - 1) ^ 2 * (x : ℂ))
            ∂kestenMcKayMeasure (q : ℝ)) +
            ∑' r : ℕ, (q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
              ((circuitCount Γ (r + 1) : ℂ) / (Fintype.card Γ.V : ℂ)) *
              Complex.exp (-((q : ℂ) + 1) * t) *
              Complex.besselI (r + 1) (2 * (q : ℂ) ^ ((1 : ℂ) / 2) * t)) := by
  intro hall
  have hdeg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree (2 + 1) := fun v => by
    fin_cases v <;> decide
  have hReg : IsRegular (⊤ : SimpleGraph (Fin 4)).toSerreGraph (2 + 1) :=
    SimpleGraph.isRegular_toSerreGraph hdeg
  have h0 := @hall (⊤ : SimpleGraph (Fin 4)).toSerreGraph
    (inferInstance : Fintype (Fin 4)) (inferInstance : DecidableEq (Fin 4))
    (inferInstance : Nonempty (Fin 4)) 2 hReg (by decide : 1 ≤ 2) 0
  have : IsProbabilityMeasure (kestenMcKayMeasure (2 : ℝ)) :=
    isProbabilityMeasure_kestenMcKayMeasure (by norm_num)
  have hbes0 : ∀ r : ℕ, Complex.besselI (r + 1 : ℂ) 0 = 0 := fun r => by
    rw [Complex.besselI_zero, ite_eq_right_iff.mpr (fun h => absurd h (Nat.cast_add_one_ne_zero r))]
  simp only [mul_zero, Complex.exp_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one, Nat.cast_ofNat, neg_zero, zero_mul, integral_const,
    MeasureTheory.probReal_univ, one_smul, hbes0, tsum_zero, add_zero] at h0
  change (4 : ℂ) = 1 at h0
  norm_num at h0

/-- Counterexample showing that even with $|V|^{-1}$ restored and $I_n$ corrected to $I_r$, the
printed integrand $e^{-t(q^{1/2} - 1)^2 x}$ in Corollary 6.6 (`main.tex:1236`) fails on $K_4$ at
$q = 2$, $t = 1$: LHS $< 1$ while RHS $\ge 1$. -/
theorem heatTrace_printed_integrand_false :
    ¬ (∀ (Γ : SerreGraph.{0, 0}) [Fintype Γ.V] [DecidableEq Γ.V] [Nonempty Γ.V]
        (q : ℕ) (_hReg : IsRegular Γ (q + 1)) (_hq : 1 ≤ q) (t : ℂ),
        ((Fintype.card Γ.V : ℂ))⁻¹ *
          ∑ k : Γ.V, Complex.exp
            (-(((q : ℂ) + 1) - (q : ℂ) ^ ((1 : ℂ) / 2) *
              ((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues k : ℂ)) * t) =
          (∫ x : ℝ, Complex.exp (-t * ((q : ℂ) ^ ((1 : ℂ) / 2) - 1) ^ 2 * (x : ℂ))
            ∂kestenMcKayMeasure (q : ℝ)) +
            ∑' r : ℕ, (q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
              ((circuitCount Γ (r + 1) : ℂ) / (Fintype.card Γ.V : ℂ)) *
              Complex.exp (-((q : ℂ) + 1) * t) *
              Complex.besselI (r + 1) (2 * (q : ℂ) ^ ((1 : ℂ) / 2) * t)) := by
  intro hall
  have hdeg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree (2 + 1) := fun v => by
    fin_cases v <;> decide
  have hReg : IsRegular (⊤ : SimpleGraph (Fin 4)).toSerreGraph (2 + 1) :=
    SimpleGraph.isRegular_toSerreGraph hdeg
  have heq := congrArg Complex.re (@hall (⊤ : SimpleGraph (Fin 4)).toSerreGraph
    (inferInstance : Fintype (Fin 4)) (inferInstance : DecidableEq (Fin 4))
    (inferInstance : Nonempty (Fin 4)) 2 hReg (by decide : 1 ≤ 2) 1)
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hhalf_eq : (2 : ℂ) ^ ((1 : ℂ) / 2) = (((2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow h2_pos.le]; push_cast; rfl
  let s : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos h2_pos _
  have hs_mul_inv : s * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    dsimp [s]; rw [← Real.rpow_add h2_pos]; norm_num
  let A : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j : Fin 4 => adjMatrix (⊤ : SimpleGraph (Fin 4)).toSerreGraph i j
  have hA_ent : ∀ i j : Fin 4, A i j = if i = j then 0 else 1 := fun i j => k4_adjMatrix i j
  have hA_poly : A * A - (2 : ℂ) • A - (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.zero_apply]
    change (∑ x : Fin 4, A i x * A x j) - 2 * A i j - 3 * (if i = j then 1 else 0) = 0
    rw [Fin.sum_univ_four]
    simp only [hA_ent]
    fin_cases i <;> fin_cases j <;> norm_num
  have hA_trace : A.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    change ∑ x : Fin 4, A x x = 0
    rw [Fin.sum_univ_four]
    simp only [hA_ent, ↓reduceIte, add_zero]
  let S : Matrix (Fin 4) (Fin 4) ℂ := scaledAdjMatrix (⊤ : SimpleGraph (Fin 4)).toSerreGraph (2 : ℝ)
  have hS : S.IsHermitian := isHermitian_scaledAdjMatrix (⊤ : SimpleGraph (Fin 4)).toSerreGraph 2
  let U : Matrix (Fin 4) (Fin 4) ℂ := (hS.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ)
  let D : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.diagonal fun k : Fin 4 ↦ ((s * hS.eigenvalues k : ℝ) : ℂ)
  have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hU_mul' : U * star U = 1 := Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have hS_diag : star U * S * U = Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) := by
    have hsp := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    calc star U * S * U
        = star U * (U * Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) * star U) * U := by
          conv_lhs => rw [hsp]
      _ = (star U * U) * Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) * (star U * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) := by
          rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
  have hA_diag : star U * A * U = D := by
    have hS_smul : S = (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • A := by
      ext i j; rfl
    have hD_smul : (s : ℂ) • (star U * S * U) = star U * A * U := by
      rw [hS_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have h1 : (s : ℂ) * (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
        exact_mod_cast hs_mul_inv
      rw [h1, one_smul]
    rw [← hD_smul, hS_diag]
    ext i j
    by_cases hij : i = j <;> simp [D, hij, Complex.ofReal_mul]
  have hD_poly : D * D - (2 : ℂ) • D - (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0 := by
    have h1 : D * D = star U * (A * A) * U := by
      calc D * D = (star U * A * U) * (star U * A * U) := by rw [hA_diag]
        _ = star U * (A * (U * star U) * A) * U := by simp only [Matrix.mul_assoc]
        _ = star U * (A * A) * U := by rw [hU_mul', Matrix.mul_one]
    have h2 : (2 : ℂ) • D = star U * ((2 : ℂ) • A) * U := by
      rw [← hA_diag, Matrix.mul_smul, Matrix.smul_mul]
    have h3 : (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
        star U * ((3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * U := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    calc D * D - (2 : ℂ) • D - (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
        = star U * (A * A) * U - star U * ((2 : ℂ) • A) * U -
            (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by rw [h1, h2]
      _ = star U * (A * A) * U - star U * ((2 : ℂ) • A) * U -
            star U * ((3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * U := congrArg _ h3
      _ = star U * (A * A - (2 : ℂ) • A - (3 : ℂ) • 1) * U := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]
      _ = 0 := by rw [hA_poly, Matrix.mul_zero, Matrix.zero_mul]
  have heig_mem : ∀ k : Fin 4, s * hS.eigenvalues k = 3 ∨ s * hS.eigenvalues k = -1 := by
    intro k
    have hD_sq : (D * D) k k = (((s * hS.eigenvalues k) ^ 2 : ℝ) : ℂ) := by
      dsimp [D]
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, ← Complex.ofReal_mul, sq]
    have h2d : ((2 : ℂ) • D) k k = (((2 * (s * hS.eigenvalues k) : ℝ) : ℂ)) := by
      simp [D]
    have h3i : ((3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) k k = ((3 : ℝ) : ℂ) := by
      simp
    have hk := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => (M k k).re) hD_poly
    simp only [Matrix.sub_apply, hD_sq, h2d, h3i, Matrix.zero_apply, ← Complex.ofReal_sub,
      Complex.ofReal_re, Complex.zero_re] at hk
    have hfac : (s * hS.eigenvalues k - 3) * (s * hS.eigenvalues k + 1) = 0 := by
      linear_combination hk
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have heig_sum : ∑ k : Fin 4, s * hS.eigenvalues k = 0 := by
    have htr : D.trace = A.trace := by
      calc D.trace = (star U * (A * U)).trace := by rw [← hA_diag, Matrix.mul_assoc]
        _ = ((A * U) * star U).trace := Matrix.trace_mul_comm _ _
        _ = A.trace := by rw [Matrix.mul_assoc, hU_mul', Matrix.mul_one]
    have htr_re := congrArg Complex.re (htr.trans hA_trace)
    simpa [D, Matrix.trace, Complex.zero_re] using htr_re
  have hex_neg : ∃ k₀ : Fin 4, s * hS.eigenvalues k₀ = -1 := by
    by_contra hno
    have hall3 : ∀ k : Fin 4, s * hS.eigenvalues k = 3 := fun k =>
      (heig_mem k).resolve_right fun h => hno ⟨k, h⟩
    simp [hall3] at heig_sum
  have hlhs_lt :
      (((Fintype.card (Fin 4) : ℂ))⁻¹ *
        ∑ k : Fin 4, Complex.exp
          (-(((2 : ℂ) + 1) - (2 : ℂ) ^ ((1 : ℂ) / 2) * (hS.eigenvalues k : ℂ)) * 1)).re < 1 := by
    have hterm_re : ∀ k : Fin 4,
        Complex.exp (-(((2 : ℂ) + 1) - (2 : ℂ) ^ ((1 : ℂ) / 2) * (hS.eigenvalues k : ℂ)) * 1) =
          ((Real.exp (-(3 - s * hS.eigenvalues k)) : ℝ) : ℂ) := fun k => by
      rw [mul_one, hhalf_eq,
        show -(((2 : ℂ) + 1) - (s : ℂ) * (hS.eigenvalues k : ℂ)) =
          (((-(3 - s * hS.eigenvalues k) : ℝ) : ℂ)) by push_cast; ring,
        ← Complex.ofReal_exp]
    simp_rw [hterm_re, ← Complex.ofReal_sum, Fintype.card_fin, Nat.cast_ofNat]
    have hreal : ((4 : ℂ)⁻¹ *
          (((∑ k : Fin 4, Real.exp (-(3 - s * hS.eigenvalues k)) : ℝ) : ℂ))).re =
        4⁻¹ * ∑ k : Fin 4, Real.exp (-(3 - s * hS.eigenvalues k)) := by
      rw [show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [hreal]
    have hle1 : ∀ k : Fin 4, Real.exp (-(3 - s * hS.eigenvalues k)) ≤ 1 := fun k => by
      rcases heig_mem k with hk | hk
      · rw [hk]; norm_num
      · rw [hk]; exact (Real.exp_lt_one_iff.mpr (by norm_num)).le
    obtain ⟨k₀, hk₀⟩ := hex_neg
    have hlt1 : Real.exp (-(3 - s * hS.eigenvalues k₀)) < 1 := by
      rw [hk₀]; exact Real.exp_lt_one_iff.mpr (by norm_num)
    have hsum_lt : ∑ k : Fin 4, Real.exp (-(3 - s * hS.eigenvalues k)) < ∑ _k : Fin 4, (1 : ℝ) :=
      Finset.sum_lt_sum (fun k _ => hle1 k) ⟨k₀, Finset.mem_univ k₀, hlt1⟩
    have hsum4 : ∑ _k : Fin 4, (1 : ℝ) = 4 := by simp
    rw [hsum4] at hsum_lt
    linarith
  have : IsProbabilityMeasure (kestenMcKayMeasure (2 : ℝ)) :=
    isProbabilityMeasure_kestenMcKayMeasure (by norm_num)
  let α : ℝ := (s - 1) ^ 2
  have hint_ge : 1 ≤
      (∫ x : ℝ, Complex.exp (-1 * ((2 : ℂ) ^ ((1 : ℂ) / 2) - 1) ^ 2 * (x : ℂ))
        ∂kestenMcKayMeasure (2 : ℝ)).re := by
    have hfn : (fun x : ℝ ↦ Complex.exp (-1 * ((2 : ℂ) ^ ((1 : ℂ) / 2) - 1) ^ 2 * (x : ℂ))) =
        fun x : ℝ ↦ ((Real.exp (-α * x) : ℝ) : ℂ) := by
      ext x
      rw [hhalf_eq,
        show -1 * (((s : ℂ) - 1) ^ 2) * (x : ℂ) = (((-α * x : ℝ) : ℂ)) by
          dsimp [α]; push_cast; ring,
        ← Complex.ofReal_exp]
    rw [hfn, integral_complex_ofReal, Complex.ofReal_re]
    have hlin_int : Integrable (fun x : ℝ ↦ 1 - α * x) (kestenMcKayMeasure (2 : ℝ)) := by
      have hae : ∀ᵐ x ∂kestenMcKayMeasure (2 : ℝ), |1 - α * x| ≤ 1 + 2 * α := by
        filter_upwards [ae_mem_Icc_kestenMcKay_stieltjes (by decide : 1 ≤ 2)] with x hx
        have hax : |x| ≤ 2 := abs_le.mpr hx
        have hα0 : 0 ≤ α := sq_nonneg _
        calc |1 - α * x| ≤ |1| + |α * x| := abs_sub _ _
          _ = 1 + α * |x| := by rw [abs_one, abs_mul, abs_of_nonneg hα0]
          _ ≤ 1 + α * 2 := by gcongr
          _ = 1 + 2 * α := by ring
      exact Integrable.of_bound
        (by fun_prop : Continuous fun x : ℝ ↦ 1 - α * x).aestronglyMeasurable
        (1 + 2 * α) hae
    have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (-α * x)) (kestenMcKayMeasure (2 : ℝ)) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-α * x)).continuousOn
      exact Integrable.of_bound
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-α * x)).aestronglyMeasurable M
        ((ae_mem_Icc_kestenMcKay_stieltjes (by decide : 1 ≤ 2)).mono fun x hx => hM x hx)
    have hmono := MeasureTheory.integral_mono hlin_int hexp_int fun x => by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-α * x)
    have hx_zero : ∫ x : ℝ, x ∂kestenMcKayMeasure (2 : ℝ) = 0 := by
      have hkm1 := integral_vietaLucas_kestenMcKayMeasure (q := 2) (by decide : 1 ≤ 2) 1
      simpa [Polynomial.vietaLucas_one] using hkm1
    have hid_int : Integrable (fun x : ℝ ↦ x) (kestenMcKayMeasure (2 : ℝ)) :=
      Integrable.of_bound continuous_id.aestronglyMeasurable 2
        ((ae_mem_Icc_kestenMcKay_stieltjes (by decide : 1 ≤ 2)).mono fun x hx => abs_le.mpr hx)
    have hlin_val : ∫ x : ℝ, (1 - α * x) ∂kestenMcKayMeasure (2 : ℝ) = 1 := by
      rw [integral_sub (integrable_const _) (hid_int.const_mul α),
        integral_const, MeasureTheory.probReal_univ, one_smul, integral_const_mul, hx_zero,
        mul_zero, sub_zero]
    exact hlin_val ▸ hmono
  let term : ℕ → ℂ := fun r =>
    (2 : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
      ((circuitCount (⊤ : SimpleGraph (Fin 4)).toSerreGraph (r + 1) : ℂ) /
        (Fintype.card (Fin 4) : ℂ)) *
      Complex.exp (-((2 : ℂ) + 1) * 1) *
      Complex.besselI (r + 1) (2 * (2 : ℂ) ^ ((1 : ℂ) / 2) * 1)
  have hterm_re_nn : ∀ r : ℕ, 0 ≤ (term r).re ∧ term r = ((term r).re : ℂ) := by
    intro r
    have hc1 : (2 : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) =
        (((2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow h2_pos.le]
      push_cast; ring_nf
    have hc2 : Complex.exp (-((2 : ℂ) + 1) * 1) = ((Real.exp (-3) : ℝ) : ℂ) := by
      rw [show -((2 : ℂ) + 1) * 1 = ((-3 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp]
    have hc3 : 2 * (2 : ℂ) ^ ((1 : ℂ) / 2) * 1 = ((2 * s : ℝ) : ℂ) := by
      rw [mul_one, hhalf_eq]; push_cast; rfl
    have hs_b := Complex.hasSum_besselI_natCast (r + 1) ((2 * s : ℝ) : ℂ)
    have hbes_im : (Complex.besselI ((r + 1 : ℕ) : ℂ) ((2 * s : ℝ) : ℂ)).im = 0 := by
      have him : HasSum (fun _ : ℕ ↦ (0 : ℝ))
          (Complex.imCLM (Complex.besselI ((r + 1 : ℕ) : ℂ) ((2 * s : ℝ) : ℂ))) := by
        refine (Complex.imCLM.hasSum hs_b).congr_fun fun j => ?_
        rw [Complex.imCLM_apply]
        have hr_term : (((2 * s : ℝ) : ℂ) / 2) ^ (2 * j + (r + 1)) /
            ((j.factorial : ℂ) * ((j + (r + 1)).factorial : ℂ)) =
            ((((2 * s / 2) ^ (2 * j + (r + 1)) /
              ((j.factorial : ℝ) * ((j + (r + 1)).factorial : ℝ)) : ℝ)) : ℂ) := by
          push_cast; rfl
        rw [hr_term, Complex.ofReal_im]
      simpa [Complex.imCLM_apply] using him.unique hasSum_zero
    have hbes_re : (Complex.besselI ((r + 1 : ℕ) : ℂ) ((2 * s : ℝ) : ℂ)).re =
        Real.besselI ((r + 1 : ℕ) : ℝ) (2 * s) := by
      have h := Complex.besselI_ofReal_re ((r + 1 : ℕ) : ℝ) (2 * s)
      push_cast at h ⊢; exact h
    have hbes_real : Complex.besselI (r + 1) ((2 * s : ℝ) : ℂ) =
        ((Real.besselI ((r + 1 : ℕ) : ℝ) (2 * s) : ℝ) : ℂ) := by
      apply Complex.ext
      · simpa using hbes_re
      · simpa using hbes_im
    have hbes_nn : 0 ≤ Real.besselI ((r + 1 : ℕ) : ℝ) (2 * s) :=
      (Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) (r + 1)]) (by positivity)).le
    have hterm_ofReal : term r =
        (((2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) *
          ((circuitCount (⊤ : SimpleGraph (Fin 4)).toSerreGraph (r + 1) : ℝ) /
            (Fintype.card (Fin 4) : ℝ)) *
          Real.exp (-3) * Real.besselI ((r + 1 : ℕ) : ℝ) (2 * s) : ℝ) : ℂ) := by
      dsimp [term]
      rw [hc1, hc2, hc3, hbes_real]
      push_cast; rfl
    rw [hterm_ofReal, Complex.ofReal_re]
    refine ⟨by positivity, rfl⟩
  have hsumm_term : Summable term := by
    refine Summable.of_norm ?_
    have hmaj : Summable (fun r : ℕ ↦
        (3 * Real.exp (-3) * Real.exp (s ^ 2)) *
          ((2 * s) ^ (r + 1) / ((r + 1).factorial : ℝ))) :=
      ((hasSum_real_pow_div_factorial_fl (2 * s)).summable.comp_injective
        Nat.succ_injective).mul_left (3 * Real.exp (-3) * Real.exp (s ^ 2))
    refine hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) fun r => ?_
    have hc1 : ‖(2 : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2)‖ =
        (2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) := by
      have hpow_c : (2 : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) =
          (((2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow h2_pos.le]
        push_cast; ring_nf
      rw [hpow_c, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h2_pos.le _)]
    have hcc : (circuitCount (⊤ : SimpleGraph (Fin 4)).toSerreGraph (r + 1) : ℝ) /
        (Fintype.card (Fin 4) : ℝ) ≤ 3 * (2 : ℝ) ^ r := by
      have h1 := (@circuitCount_le_closedNbwCount (⊤ : SimpleGraph (Fin 4)).toSerreGraph
        (inferInstance : Fintype (Fin 4)) hReg.isLocallyFinite (r + 1)).trans
        (@closedNbwCount_le (⊤ : SimpleGraph (Fin 4)).toSerreGraph
          (inferInstance : Fintype (Fin 4)) 2 hReg (r + 1))
      have h1r : (circuitCount (⊤ : SimpleGraph (Fin 4)).toSerreGraph (r + 1) : ℝ) ≤
          (Fintype.card (Fin 4) : ℝ) * (3 * (2 : ℝ) ^ r) := by
        exact_mod_cast h1
      rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_comm]; exact h1r
    have hb := norm_besselI_natCast_le_two (r + 1) ((2 * s : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show 2 * s / 2 = s by ring] at hb
    push_cast at hb
    have hpow_comb : (2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) * (2 : ℝ) ^ r * s ^ (r + 1) ≤
        (2 * s) ^ (r + 1) := by
      have h2_le : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (r + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ r)
      have hprod : (2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) * (2 : ℝ) ^ (r + 1) = s ^ (r + 1) := by
        dsimp [s]; rw [← Real.rpow_natCast (2 : ℝ) (r + 1), ← Real.rpow_add h2_pos,
          ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) (r + 1), ← Real.rpow_mul h2_pos.le]
        congr 1; ring
      calc (2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) * (2 : ℝ) ^ r * s ^ (r + 1)
          ≤ ((2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) * (2 : ℝ) ^ (r + 1)) * s ^ (r + 1) := by
            gcongr
        _ = s ^ (r + 1) * s ^ (r + 1) := by rw [hprod]
        _ ≤ 2 ^ (r + 1) * s ^ (r + 1) := by
            have hs_le2 : s ≤ 2 := by
              dsimp [s]; rw [← Real.sqrt_eq_rpow]
              exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            gcongr
        _ = (2 * s) ^ (r + 1) := by rw [mul_pow]
    have hexp_c : ‖Complex.exp (-((2 : ℂ) + 1) * 1)‖ = Real.exp (-3) := by
      rw [show -((2 : ℂ) + 1) * 1 = ((-3 : ℝ) : ℂ) by norm_num, Complex.norm_exp,
        Complex.ofReal_re]
    dsimp [term]
    rw [norm_mul, norm_mul, norm_mul, hc1, norm_div, Complex.norm_natCast,
      Complex.norm_natCast, hexp_c, show 2 * (2 : ℂ) ^ ((1 : ℂ) / 2) * 1 = ((2 * s : ℝ) : ℂ) by
        rw [mul_one, hhalf_eq]; push_cast; rfl]
    calc (2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) *
          ((circuitCount (⊤ : SimpleGraph (Fin 4)).toSerreGraph (r + 1) : ℝ) /
            (Fintype.card (Fin 4) : ℝ)) * Real.exp (-3) *
          ‖Complex.besselI ((r : ℂ) + 1) ((2 * s : ℝ) : ℂ)‖
        ≤ (2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) * (3 * (2 : ℝ) ^ r) * Real.exp (-3) *
            ((s ^ (r + 1) / ((r + 1).factorial : ℝ)) * Real.exp (s ^ 2)) := by
          gcongr
          simpa using hb
      _ = (3 * Real.exp (-3) * Real.exp (s ^ 2)) *
            (((2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) * (2 : ℝ) ^ r * s ^ (r + 1)) /
              ((r + 1).factorial : ℝ)) := by ring
      _ ≤ (3 * Real.exp (-3) * Real.exp (s ^ 2)) *
            ((2 * s) ^ (r + 1) / ((r + 1).factorial : ℝ)) := by gcongr
  have htsum_nn : 0 ≤ (∑' r : ℕ, term r).re := by
    rw [Complex.re_tsum hsumm_term]
    exact tsum_nonneg fun r => (hterm_re_nn r).1
  simp only [Nat.cast_ofNat] at heq
  have hrhs_ge : 1 ≤ ((∫ x : ℝ, Complex.exp (-1 * ((2 : ℂ) ^ ((1 : ℂ) / 2) - 1) ^ 2 * (x : ℂ))
      ∂kestenMcKayMeasure (2 : ℝ)) + ∑' r : ℕ, term r).re := by
    rw [Complex.add_re]
    linarith
  have heq' : (((Fintype.card (Fin 4) : ℂ))⁻¹ *
        ∑ k : Fin 4, Complex.exp
          (-(((2 : ℂ) + 1) - (2 : ℂ) ^ ((1 : ℂ) / 2) * (hS.eigenvalues k : ℂ)) * 1)).re =
      ((∫ x : ℝ, Complex.exp (-1 * ((2 : ℂ) ^ ((1 : ℂ) / 2) - 1) ^ 2 * (x : ℂ))
        ∂kestenMcKayMeasure (2 : ℝ)) + ∑' r : ℕ, term r).re := heq
  linarith

end HeatTraceDiscrepancies

end Papers.arxiv_2406_17505
