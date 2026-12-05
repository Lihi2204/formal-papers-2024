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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2406_17505.Circuits
public import Papers.arxiv_2406_17505.KestenMcKaySpectral
public import Papers.arxiv_2406_17505.NonBacktrackingWalks
public import TauCeti.Combinatorics.Graph.Serre.Basic

import PaperLib.Combinatorics.SpectralGraph.NonBacktracking.ChebyshevPoly
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2406_17505.NonBacktrackingOp
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

/-!
# Stieltjes and Modified Stieltjes Transforms of Regular Graph Spectral Measures

This module formalizes Section 3 of Gong, Li, and Liu
(*Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
regular graphs*, `arXiv:2406.17505v3`) under standard Lean axioms:

- `stieltjesTransform` ($S_\mu$) and `modifiedStieltjesTransform` ($\widetilde{S}_{\mu, q}$).
- `modifiedStieltjesTransform_eq_neg_mul_stieltjesTransform` (`Remark 3.1`,
  `rmk:modifiedStieltjes`).
- `modifiedStieltjesTransform_kestenMcKayMeasure` (`Proposition 3.1`, `prop:modifiedStieltjes`)
  and `stieltjesTransform_kestenMcKayMeasure` (`Corollary 3.1`).
- `hasSum_modifiedStieltjesTransform_graphSpectralMeasure` (`Proposition 3.2`, `stieltjesq`) and
  `hasSum_modifiedStieltjesTransform_one_graphSpectralMeasure` (`Proposition 3.3`, `Iharababy`).
-/

public section

namespace Papers.arxiv_2406_17505

open Complex Filter MeasureTheory Polynomial Set TauCeti Topology
open PaperLib PaperLib.Polynomial
open scoped BigOperators ENNReal Matrix Real

/-! ### Shared Kesten–McKay Support and Moment Helpers -/

private lemma exp_mul_I_add_inv (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      (((2 * Real.cos θ : ℝ)) : ℂ) := by
  have hinv : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      Complex.exp ((-(θ : ℂ)) * Complex.I) := by
    rw [← Complex.exp_neg]; ring_nf
  have h2cos : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [show -(θ : ℂ) * Complex.I = (((-θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hinv, h2cos]

private lemma summable_linear_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n + 1 : ℝ) * r ^ n) := by
  have hnr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnr
  exact (h1.add (summable_geometric_of_lt_one hr0 hr1)).congr fun n => by ring

/-- Almost every point of `kestenMcKayMeasure q` (`1 ≤ q`) lies in `[-2, 2]`. -/
lemma ae_mem_Icc_kestenMcKay_stieltjes {q : ℕ} (hq : 1 ≤ q) :
    ∀ᵐ x ∂kestenMcKayMeasure (q : ℝ), x ∈ Set.Icc (-2 : ℝ) 2 := by
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have : IsProbabilityMeasure (kestenMcKayMeasure (q : ℝ)) :=
    isProbabilityMeasure_kestenMcKayMeasure hq_real
  rw [ae_iff, ← Set.compl_def, kestenMcKayMeasure_def, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl fun x hx => ?_
  simp [kestenMcKayPDFReal_eq_zero_of_notMem_Icc hx]

/-! ### 1. Stieltjes and Modified Stieltjes Transforms (Section 3) -/

section StieltjesTransforms

/-- The Stieltjes transform $S_\mu(z) = \int_{\mathbb{R}} (x - z)^{-1}\,d\mu(x)$ of a Borel
measure $\mu$ on $\mathbb{R}$. -/
@[expose] noncomputable def stieltjesTransform (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ

/-- Unfolding lemma for `stieltjesTransform`. -/
theorem stieltjesTransform_def (μ : Measure ℝ) (z : ℂ) :
    stieltjesTransform μ z = ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ := rfl

/-- The modified Stieltjes transform
$\widetilde{S}_{\mu, q}(t) = \int_{\mathbb{R}} \frac{1 - q^{-1} t^2}{1 - x t + t^2}\,d\mu(x)$. -/
@[expose] noncomputable def modifiedStieltjesTransform (μ : Measure ℝ) (q : ℝ) (t : ℂ) : ℂ :=
  ∫ x : ℝ, (1 - (q : ℂ)⁻¹ * t ^ 2) / (1 - (x : ℂ) * t + t ^ 2) ∂μ

/-- Unfolding lemma for `modifiedStieltjesTransform`. -/
theorem modifiedStieltjesTransform_def (μ : Measure ℝ) (q : ℝ) (t : ℂ) :
    modifiedStieltjesTransform μ q t =
      ∫ x : ℝ, (1 - (q : ℂ)⁻¹ * t ^ 2) / (1 - (x : ℂ) * t + t ^ 2) ∂μ := rfl

/-- **Remark 3.1 (`rmk:modifiedStieltjes`, sign-corrected)**: Relation between the modified and
ordinary Stieltjes transforms:
$\widetilde{S}_{\mu, q}(t) = -(t^{-1} - q^{-1} t)\, S_\mu(t + t^{-1})$
for $t \neq 0$ (correcting the missing minus sign in the printed formula). -/
theorem modifiedStieltjesTransform_eq_neg_mul_stieltjesTransform (μ : Measure ℝ) (q : ℝ)
    {t : ℂ} (ht : t ≠ 0) :
    modifiedStieltjesTransform μ q t =
      -(t⁻¹ - (q : ℂ)⁻¹ * t) * stieltjesTransform μ (t + t⁻¹) := by
  rw [modifiedStieltjesTransform_def, stieltjesTransform_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h1 : (x : ℂ) - (t + t⁻¹) = -(1 - (x : ℂ) * t + t ^ 2) / t := by
    field_simp [ht]; ring
  change (1 - (q : ℂ)⁻¹ * t ^ 2) / (1 - (x : ℂ) * t + t ^ 2) =
      -(t⁻¹ - (q : ℂ)⁻¹ * t) * ((x : ℂ) - (t + t⁻¹))⁻¹
  rw [h1]
  by_cases hden : 1 - (x : ℂ) * t + t ^ 2 = 0
  · rw [hden, neg_zero, zero_div, div_zero, inv_zero, mul_zero]
  · rw [inv_div]
    have hnd : -(1 - (x : ℂ) * t + t ^ 2) ≠ 0 := neg_ne_zero.mpr hden
    field_simp [ht, hden, hnd]

private lemma norm_eval_serreChebyshev_ofReal_le {q : ℕ} (hq : 1 ≤ q) {x : ℝ}
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) (r : ℕ) :
    ‖(((Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x : ℝ) : ℂ)‖ ≤ (r + 1 : ℝ) := by
  rw [Polynomial.ofReal_eval_serreChebyshev]
  have hx_half : x / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set θ : ℝ := Real.arccos (x / 2)
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hz_add_inv : z + z⁻¹ = (x : ℂ) := by
    rw [exp_mul_I_add_inv, Real.cos_arccos hx_half.1 hx_half.2]; push_cast; ring
  have hq0 : (q : ℕ∞) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [← hz_add_inv]
  simpa [hz_norm] using Polynomial.norm_eval_serreChebyshev_add_inv_le hq0 r hz_norm.ge

private lemma hasSum_integral_serreChebyshev_kestenMcKay {q : ℕ} (hq : 1 ≤ q) (q' : ℕ∞)
    (hq' : 1 ≤ q') {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum
      (fun r : ℕ =>
        (∫ x : ℝ, (((Polynomial.serreChebyshev ℝ q' r).eval x : ℝ) : ℂ)
          ∂kestenMcKayMeasure (q : ℝ)) * t ^ r)
      (∫ x : ℝ, (1 - Polynomial.serreParamInv ℂ q' * t ^ 2) / (1 - (x : ℂ) * t + t ^ 2)
        ∂kestenMcKayMeasure (q : ℝ)) := by
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have : IsProbabilityMeasure (kestenMcKayMeasure (q : ℝ)) :=
    isProbabilityMeasure_kestenMcKayMeasure hq_real
  have hbound_q' : ∀ {x : ℝ}, x ∈ Set.Icc (-2 : ℝ) 2 → ∀ r : ℕ,
      ‖(((Polynomial.serreChebyshev ℝ q' r).eval x : ℝ) : ℂ) * t ^ r‖ ≤
        (r + 1 : ℝ) * ‖t‖ ^ r := by
    intro x hx r
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) r)
    induction q' using ENat.recTopCoe with
    | top =>
      rw [Polynomial.serreChebyshev_top_left, Polynomial.ofReal_eval_vietaFibonacci]
      have hx_half : x / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      set z : ℂ := Complex.exp ((Real.arccos (x / 2) : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have hz_add_inv : z + z⁻¹ = (x : ℂ) := by
        rw [exp_mul_I_add_inv, Real.cos_arccos hx_half.1 hx_half.2]; push_cast; ring
      rw [← hz_add_inv]
      simpa [hz_norm] using Polynomial.norm_eval_vietaFibonacci_add_inv_le hz_norm.ge r
    | coe m =>
      exact norm_eval_serreChebyshev_ofReal_le (Nat.one_le_cast.mp hq') hx r
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence (ι := ℕ)
    (μ := kestenMcKayMeasure (q : ℝ))
    (fun r _ => (r + 1 : ℝ) * ‖t‖ ^ r)
    (fun r => (Complex.continuous_ofReal.comp
      (Polynomial.serreChebyshev ℝ q' r).continuous).aestronglyMeasurable.mul
      aestronglyMeasurable_const)
    (fun r => (ae_mem_Icc_kestenMcKay_stieltjes hq).mono fun x hx => hbound_q' hx r)
    (Filter.Eventually.of_forall fun _ => summable_linear_geom (norm_nonneg t) ht)
    (integrable_const _)
    ((ae_mem_Icc_kestenMcKay_stieltjes hq).mono fun x hx =>
      Polynomial.hasSum_eval_serreChebyshev_real_mul_pow_of_abs_le_two q' (abs_le.mpr hx) ht)
  refine hdom.congr_fun fun r => ?_
  dsimp only [Pi.mul_apply, Function.comp_apply]
  rw [MeasureTheory.integral_mul_const]

/-- **Proposition 3.1 (`prop:modifiedStieltjes`)**: For every integer $q \ge 1$ and
$t \in \mathbb{C}$ with $\|t\| < 1$, the modified Stieltjes transform of the Kesten–McKay
distribution $\mu_q$ is identically $1$: $\widetilde{S}_{\mu_q, q}(t) = 1$. -/
theorem modifiedStieltjesTransform_kestenMcKayMeasure {q : ℕ} (hq : 1 ≤ q) {t : ℂ}
    (ht : ‖t‖ < 1) :
    modifiedStieltjesTransform (kestenMcKayMeasure (q : ℝ)) (q : ℝ) t = 1 := by
  have hq' : (1 : ℕ∞) ≤ (q : ℕ∞) := Nat.one_le_cast.mpr hq
  have hsum := hasSum_integral_serreChebyshev_kestenMcKay hq (q : ℕ∞) hq' ht
  simp only [Polynomial.serreParamInv_natCast] at hsum
  rw [modifiedStieltjesTransform_def]
  simp only [Complex.ofReal_natCast]
  rw [← hsum.tsum_eq, tsum_eq_single 0]
  · simp only [Polynomial.serreChebyshev_zero, Polynomial.eval_one, Complex.ofReal_one, pow_zero,
      mul_one]
    have : IsProbabilityMeasure (kestenMcKayMeasure (q : ℝ)) :=
      isProbabilityMeasure_kestenMcKayMeasure (Nat.one_le_cast.mpr hq)
    simp
  · intro r hr
    have horth := integral_serreChebyshev_mul_kestenMcKayMeasure hq r 0
    simp only [Polynomial.serreChebyshev_zero, Polynomial.eval_one, mul_one, ne_eq,
      ↓reduceIte, hr] at horth
    have hint : (∫ x : ℝ, (((Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x : ℝ) : ℂ)
        ∂kestenMcKayMeasure (q : ℝ)) =
        (((∫ x : ℝ, (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x
          ∂kestenMcKayMeasure (q : ℝ) : ℝ) : ℂ)) := integral_ofReal
    have hhorth0 : (if ¬0 = r then (0 : ℝ) else 1 + (q : ℝ)⁻¹) = 0 := by
      simp [Ne.symm hr]
    rw [hint, horth, hhorth0, Complex.ofReal_zero, zero_mul]

/-- **Corollary 3.1**: For $q \ge 1$ and $0 < \|t\| < 1$, the Stieltjes transform of $\mu_q$ at
$z = t + t^{-1} \notin [-2, 2]$ equals $t / (q^{-1} t^2 - 1)$. -/
theorem stieltjesTransform_kestenMcKayMeasure {q : ℕ} (hq : 1 ≤ q) {t : ℂ} (ht0 : t ≠ 0)
    (ht1 : ‖t‖ < 1) :
    stieltjesTransform (kestenMcKayMeasure (q : ℝ)) (t + t⁻¹) =
      t / ((q : ℂ)⁻¹ * t ^ 2 - 1) := by
  have hmod := modifiedStieltjesTransform_kestenMcKayMeasure hq ht1
  rw [modifiedStieltjesTransform_eq_neg_mul_stieltjesTransform _ _ ht0] at hmod
  simp only [Complex.ofReal_natCast] at hmod
  have hden : (q : ℂ)⁻¹ * t ^ 2 - 1 ≠ 0 := by
    intro h0
    have h1 : (q : ℝ)⁻¹ * ‖t‖ ^ 2 = 1 := by
      have heq := congrArg norm (sub_eq_zero.mp h0)
      simpa [norm_mul, norm_pow, norm_inv, Complex.norm_natCast] using heq
    have hinv_le : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hq)
    have h2 : (q : ℝ)⁻¹ * ‖t‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg t]
    linarith
  have hfac : -(t⁻¹ - (q : ℂ)⁻¹ * t) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmod
    exact zero_ne_one hmod
  apply mul_left_cancel₀ hfac
  rw [hmod]
  have hid : -(t⁻¹ - (q : ℂ)⁻¹ * t) * (t / ((q : ℂ)⁻¹ * t ^ 2 - 1)) = 1 := by
    calc -(t⁻¹ - (q : ℂ)⁻¹ * t) * (t / ((q : ℂ)⁻¹ * t ^ 2 - 1))
        = ((-(t⁻¹ - (q : ℂ)⁻¹ * t)) * t) / ((q : ℂ)⁻¹ * t ^ 2 - 1) := by ring
      _ = ((q : ℂ)⁻¹ * t ^ 2 - 1) / ((q : ℂ)⁻¹ * t ^ 2 - 1) := by
          congr 1; field_simp [ht0]; ring
      _ = 1 := div_self hden
  exact hid.symm

/-- Spectral norm / eigenvalue bound for `scaledAdjMatrix`:
`|(isHermitian_scaledAdjMatrix Γ q).eigenvalues k| ≤ q^{1/2} + q^{-1/2}`. -/
lemma abs_eigenvalue_scaledAdjMatrix_le_stieltjes {Γ : SerreGraph} [Fintype Γ.V] [DecidableEq Γ.V]
    [Nonempty Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (k : Γ.V) :
    |(isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues k| ≤
      (q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let hH := isHermitian_scaledAdjMatrix Γ (q : ℝ)
  let b := hH.eigenvectorBasis
  let ψ : Γ.V → ℂ := ⇑(b k)
  have hψ_ne : ψ ≠ 0 := fun h0 => by
    have hbk : b k = 0 := by
      ext u; exact congrFun h0 u
    exact b.orthonormal.ne_zero k hbk
  obtain ⟨u, hu_ne⟩ := Function.ne_iff.mp hψ_ne
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_max_image Finset.univ (fun v => ‖ψ v‖) Finset.univ_nonempty
  have hu₀_pos : 0 < ‖ψ u₀‖ := lt_of_lt_of_le (norm_pos_iff.mpr hu_ne) (hu₀ u (Finset.mem_univ u))
  have heig : (scaledAdjMatrix Γ (q : ℝ)) *ᵥ ψ = (hH.eigenvalues k : ℂ) • ψ :=
    hH.mulVec_eigenvectorBasis k
  have hrow : ∑ v : Γ.V, scaledAdjMatrix Γ (q : ℝ) u₀ v * ψ v =
      (hH.eigenvalues k : ℂ) * ψ u₀ := congrFun heig u₀
  have hnorm_lhs : ‖(hH.eigenvalues k : ℂ) * ψ u₀‖ = |hH.eigenvalues k| * ‖ψ u₀‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hbound : ‖∑ v : Γ.V, scaledAdjMatrix Γ (q : ℝ) u₀ v * ψ v‖ ≤
      ((q : ℝ) ^ (-(1 / 2 : ℝ)) * (q + 1 : ℝ)) * ‖ψ u₀‖ := by
    calc ‖∑ v : Γ.V, scaledAdjMatrix Γ (q : ℝ) u₀ v * ψ v‖
        ≤ ∑ v : Γ.V, ‖scaledAdjMatrix Γ (q : ℝ) u₀ v * ψ v‖ := norm_sum_le _ _
      _ ≤ ∑ v : Γ.V, ((q : ℝ) ^ (-(1 / 2 : ℝ)) * (nbwCount Γ 1 u₀ v : ℝ)) * ‖ψ u₀‖ := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [norm_mul]
          have hent : ‖scaledAdjMatrix Γ (q : ℝ) u₀ v‖ =
              (q : ℝ) ^ (-(1 / 2 : ℝ)) * (nbwCount Γ 1 u₀ v : ℝ) := by
            rw [scaledAdjMatrix_def]
            simp only [Matrix.of_apply, adjMatrix_def, nbwMatrix_def, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
              abs_of_pos (Real.rpow_pos_of_pos hq_pos _)]
          rw [hent]
          exact mul_le_mul_of_nonneg_left (hu₀ v (Finset.mem_univ v)) (by positivity)
      _ = ((q : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ v : Γ.V, (nbwCount Γ 1 u₀ v : ℝ)) * ‖ψ u₀‖ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = ((q : ℝ) ^ (-(1 / 2 : ℝ)) * (q + 1 : ℝ)) * ‖ψ u₀‖ := by
          have hsum := sum_nbwCount hReg 1 u₀
          simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, mul_one] at hsum
          have hcast : (∑ v : Γ.V, (nbwCount Γ 1 u₀ v : ℝ)) = (q + 1 : ℝ) := by exact_mod_cast hsum
          rw [hcast]
  have hrhs_eq : (q : ℝ) ^ (-(1 / 2 : ℝ)) * (q + 1 : ℝ) =
      (q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : (q : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) = (q : ℝ) ^ (1 / 2 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_add hq_pos]; congr 1; norm_num
    linarith [show (q : ℝ) ^ (-(1 / 2 : ℝ)) * (q + 1 : ℝ) =
      (q : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ)) by ring]
  have hnorm_row : ‖∑ v : Γ.V, scaledAdjMatrix Γ (q : ℝ) u₀ v * ψ v‖ =
      |hH.eigenvalues k| * ‖ψ u₀‖ := by
    rw [hrow, hnorm_lhs]
  rw [hnorm_row, hrhs_eq] at hbound
  exact le_of_mul_le_mul_right hbound hu₀_pos

/-- **Proposition 3.2 (`stieltjesq`)**: For a finite $(q + 1)$-regular Serre graph $\Gamma$
($q \ge 1$) and $\|t\| < q^{-1/2}$, the modified Stieltjes transform $\widetilde{S}_{\mu_G, q}(t)$
expands as $\sum_{r=0}^{\infty} q^{-r/2} \frac{f_r(\Gamma)}{|V|} t^r$. -/
theorem hasSum_modifiedStieltjesTransform_graphSpectralMeasure {Γ : SerreGraph} [Fintype Γ.V]
    [DecidableEq Γ.V] [Nonempty Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q)
    {t : ℂ} (ht : ‖t‖ < (q : ℝ) ^ (-(1 / 2 : ℝ))) :
    HasSum
      (fun r : ℕ =>
        (q : ℂ) ^ (-(r : ℂ) / 2) *
          ((closedNbwCount Γ r : ℂ) / (Fintype.card Γ.V : ℂ)) * t ^ r)
      (modifiedStieltjesTransform (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) (q : ℝ) t) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : (0 : ℝ) < (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hq_pos _
  have hR_inv : ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (q : ℝ) ^ (-(1 / 2 : ℝ)) :=
    (Real.rpow_neg hq_pos.le _).symm
  have hmin : min ((q : ℝ) ^ (1 / 2 : ℝ)) (((q : ℝ) ^ (1 / 2 : ℝ))⁻¹) =
      (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hR_inv]
    exact min_eq_right (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq) (by norm_num))
  have ht' : ‖t‖ < min ((q : ℝ) ^ (1 / 2 : ℝ)) (((q : ℝ) ^ (1 / 2 : ℝ))⁻¹) := hmin ▸ ht
  have hsum_eig : ∀ k : Γ.V,
      HasSum
        (fun r : ℕ =>
          (((Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval
            ((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues k) : ℝ) : ℂ) * t ^ r)
        ((1 - (q : ℂ)⁻¹ * t ^ 2) /
          (1 - (((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues k : ℝ) : ℂ) * t + t ^ 2)) := by
    intro k
    have hx := abs_eigenvalue_scaledAdjMatrix_le_stieltjes hReg hq k
    rw [← hR_inv] at hx
    simpa [Polynomial.serreParamInv_natCast] using
      Polynomial.hasSum_eval_serreChebyshev_real_mul_pow_of_abs_le_add_inv
        (q : ℕ∞) hR_pos hx ht'
  have hsum_all := (hasSum_sum fun k (_ : k ∈ Finset.univ) => hsum_eig k).mul_left
    (((Fintype.card Γ.V : ℕ) : ℂ)⁻¹)
  rw [modifiedStieltjesTransform_def, integral_graphSpectralMeasure, Complex.real_smul]
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
  refine hsum_all.congr_fun fun r => ?_
  have hmom := congrArg (fun x : ℝ => (x : ℂ))
    (integral_serreChebyshev_graphSpectralMeasure hReg hq r)
  rw [integral_graphSpectralMeasure, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum] at hmom
  have hcpow : (((q : ℝ) ^ (-((r : ℝ) / 2)) : ℝ) : ℂ) = (q : ℂ) ^ (-(r : ℂ) / 2) := by
    rw [Complex.ofReal_cpow hq_pos.le]; push_cast; ring_nf
  rw [← Finset.sum_mul, ← mul_assoc, hmom, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_natCast, hcpow]

/-- **Proposition 3.3 (`Iharababy`)**: For a finite $(q + 1)$-regular Serre graph $\Gamma$
($q \ge 1$) and $\|t\| < q^{-1/2}$,
$$\widetilde{S}_{\mu_G, 1}(t) - \frac{1 - t^2}{1 - q^{-1} t^2} =
  \sum_{r=1}^{\infty} q^{-r/2} \frac{c_r(\Gamma)}{|V|} t^r.$$ -/
theorem hasSum_modifiedStieltjesTransform_one_graphSpectralMeasure {Γ : SerreGraph} [Fintype Γ.V]
    [DecidableEq Γ.V] [Nonempty Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q)
    {t : ℂ} (ht : ‖t‖ < (q : ℝ) ^ (-(1 / 2 : ℝ))) :
    HasSum
      (fun r : ℕ =>
        if r = 0 then 0
        else (q : ℂ) ^ (-(r : ℂ) / 2) *
          ((circuitCount Γ r : ℂ) / (Fintype.card Γ.V : ℂ)) * t ^ r)
      (modifiedStieltjesTransform (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) 1 t -
        (1 - t ^ 2) / (1 - (q : ℂ)⁻¹ * t ^ 2)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : (0 : ℝ) < (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hq_pos _
  have hR_inv : ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (q : ℝ) ^ (-(1 / 2 : ℝ)) :=
    (Real.rpow_neg hq_pos.le _).symm
  have hmin : min ((q : ℝ) ^ (1 / 2 : ℝ)) (((q : ℝ) ^ (1 / 2 : ℝ))⁻¹) =
      (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hR_inv]
    exact min_eq_right (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq) (by norm_num))
  have ht' : ‖t‖ < min ((q : ℝ) ^ (1 / 2 : ℝ)) (((q : ℝ) ^ (1 / 2 : ℝ))⁻¹) := hmin ▸ ht
  have ht1 : ‖t‖ < 1 := lt_of_lt_of_le ht
    (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hq) (by norm_num))
  have hsum_G : HasSum
      (fun r : ℕ =>
        (∫ x : ℝ, (((Polynomial.vietaLucas ℝ r).eval x : ℝ) : ℂ)
          ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) * t ^ r)
      (modifiedStieltjesTransform (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) 1 t) := by
    have hsum_eig : ∀ k : Γ.V,
        HasSum
          (fun r : ℕ =>
            (((Polynomial.vietaLucas ℝ r).eval
              ((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues k) : ℝ) : ℂ) * t ^ r)
          ((1 - t ^ 2) /
            (1 - (((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues k : ℝ) : ℂ) * t +
              t ^ 2)) := by
      intro k
      have hx := abs_eigenvalue_scaledAdjMatrix_le_stieltjes hReg hq k
      rw [← hR_inv] at hx
      simpa using Polynomial.hasSum_eval_serreChebyshev_real_mul_pow_of_abs_le_add_inv
        1 hR_pos hx ht'
    have hsum_all := (hasSum_sum fun k (_ : k ∈ Finset.univ) => hsum_eig k).mul_left
      (((Fintype.card Γ.V : ℕ) : ℂ)⁻¹)
    rw [modifiedStieltjesTransform_def, integral_graphSpectralMeasure, Complex.real_smul]
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_one, inv_one, one_mul]
    refine hsum_all.congr_fun fun r => ?_
    have hint : (∫ x : ℝ, (((Polynomial.vietaLucas ℝ r).eval x : ℝ) : ℂ)
        ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) =
        (((∫ x : ℝ, (Polynomial.vietaLucas ℝ r).eval x
          ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) : ℝ) : ℂ)) := integral_ofReal
    rw [hint, integral_graphSpectralMeasure, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum, ← Finset.sum_mul, mul_assoc]
  have hsum_q := hasSum_integral_serreChebyshev_kestenMcKay hq 1 le_rfl ht1
  simp only [Polynomial.serreChebyshev_one_left, Polynomial.serreParamInv_one, one_mul] at hsum_q
  have hden_ne : 1 - (q : ℂ)⁻¹ * t ^ 2 ≠ 0 := by
    intro h0
    have h1 : (q : ℝ)⁻¹ * ‖t‖ ^ 2 = 1 := by
      have heq := (congrArg norm (sub_eq_zero.mp h0)).symm
      simpa [norm_mul, norm_pow, norm_inv, Complex.norm_natCast] using heq
    have h2 : (q : ℝ)⁻¹ * ‖t‖ ^ 2 < 1 := by
      have hq_inv_le : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hq)
      nlinarith [norm_nonneg t]
    linarith
  have hmod1_q :
      (∫ x : ℝ, (1 - t ^ 2) / (1 - (x : ℂ) * t + t ^ 2) ∂kestenMcKayMeasure (q : ℝ)) =
        (1 - t ^ 2) / (1 - (q : ℂ)⁻¹ * t ^ 2) := by
    have h1 := modifiedStieltjesTransform_kestenMcKayMeasure hq ht1
    rw [modifiedStieltjesTransform_def] at h1
    simp only [Complex.ofReal_natCast] at h1
    have hcongr : (fun x : ℝ => (1 - t ^ 2) / (1 - (x : ℂ) * t + t ^ 2)) =
        fun x : ℝ => ((1 - t ^ 2) / (1 - (q : ℂ)⁻¹ * t ^ 2)) *
          ((1 - (q : ℂ)⁻¹ * t ^ 2) / (1 - (x : ℂ) * t + t ^ 2)) := by
      ext x; rw [div_mul_div_cancel₀ hden_ne]
    rw [hcongr, MeasureTheory.integral_const_mul, h1, mul_one]
  rw [hmod1_q] at hsum_q
  refine (hsum_G.sub hsum_q).congr_fun fun r => ?_
  rw [← sub_mul]
  have hmom := congrArg (fun x : ℝ => (x : ℂ))
    (integral_vietaLucas_graphSpectralMeasure hReg hq r)
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_natCast] at hmom
  have hcpow : (((q : ℝ) ^ (-((r : ℝ) / 2)) : ℝ) : ℂ) = (q : ℂ) ^ (-(r : ℂ) / 2) := by
    rw [Complex.ofReal_cpow hq_pos.le]; push_cast; ring_nf
  have hint1 : (∫ x : ℝ, (((Polynomial.vietaLucas ℝ r).eval x : ℝ) : ℂ)
      ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) =
      (((∫ x : ℝ, (Polynomial.vietaLucas ℝ r).eval x
        ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) : ℝ) : ℂ)) := integral_ofReal
  have hint2 : (∫ x : ℝ, (((Polynomial.vietaLucas ℝ r).eval x : ℝ) : ℂ)
      ∂kestenMcKayMeasure (q : ℝ)) =
      (((∫ x : ℝ, (Polynomial.vietaLucas ℝ r).eval x
        ∂kestenMcKayMeasure (q : ℝ) : ℝ) : ℂ)) := integral_ofReal
  rw [hint1, hint2, hmom, hcpow, add_sub_cancel_left]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · simp [hr.ne']

/-- Counterexample showing why `Remark 3.1` (`rmk:modifiedStieltjes`) requires a minus sign:
at $q = 1$, $\mu = \mu_1$, $t = 1/2$, Proposition 3.1 gives $\widetilde{S}_{\mu_1, 1}(1/2) = 1$,
whereas the printed un-negated RHS $(t^{-1} - t) S_{\mu_1}(t + t^{-1})$ equals $-1 \ne 1$. -/
theorem modifiedStieltjesTransform_unnegated_counterexample :
    modifiedStieltjesTransform (kestenMcKayMeasure (1 : ℝ)) 1 (1 / 2 : ℂ) ≠
      (((1 / 2 : ℂ)⁻¹ - (1 : ℂ)⁻¹ * (1 / 2 : ℂ)) *
        stieltjesTransform (kestenMcKayMeasure (1 : ℝ)) ((1 / 2 : ℂ) + (1 / 2 : ℂ)⁻¹)) := by
  have hS : modifiedStieltjesTransform (kestenMcKayMeasure (1 : ℝ)) 1 (1 / 2 : ℂ) = 1 := by
    simpa using modifiedStieltjesTransform_kestenMcKayMeasure (q := 1) le_rfl
      (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)
  have hrel := modifiedStieltjesTransform_eq_neg_mul_stieltjesTransform
    (kestenMcKayMeasure (1 : ℝ)) 1 (by norm_num : (1 / 2 : ℂ) ≠ 0)
  simp only [Complex.ofReal_one] at hrel
  rw [hS] at hrel ⊢
  intro hpos
  have hsum : (1 : ℂ) + 1 = 0 := by linear_combination hrel + hpos
  norm_num at hsum

end StieltjesTransforms

end Papers.arxiv_2406_17505
