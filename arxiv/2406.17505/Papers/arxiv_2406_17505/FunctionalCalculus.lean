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

public import PaperLib.Combinatorics.SpectralGraph.NonBacktracking.ChebyshevPoly
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_17505.Joukowsky
public import Papers.arxiv_2406_17505.KestenMcKaySpectral
public import Papers.arxiv_2406_17505.NonBacktrackingOp
public import TauCeti.Combinatorics.Graph.Serre.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Spectrum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2406_17505.StieltjesTransforms

/-!
# Holomorphic Functional Calculus for the Adjacency Operator

This module formalizes Section 4 of Gong, Li, and Liu
(*Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
regular graphs*, `arXiv:2406.17505v3`)
under standard Lean axioms:

- `spectralChebyshevOp`: Cauchy–Chebyshev functional calculus $h(q^{-1/2} A)$ on $\ell^2(V)$.
- `summable_norm_spectralChebyshevOp` and `hasSum_spectralChebyshevOp`: operator-norm
  convergence for $h$ holomorphic on an open Joukowsky ellipse $\Omega(\rho)$ ($\rho > q^{1/2}$).
- `chebyshevContourCoeff_zero_eq_integral_kestenMcKayMeasure`,
  `chebyshevContourCoeff_eq_inv_mul_integral_kestenMcKayMeasure`, and
  `chebyshevContourCoeff_eq_inv_mul_intervalIntegral`: Kesten–McKay integral formulas for the
  coefficients $a_{r,q}(h)$.
- `spectralChebyshevOp_eq_integral_add_tsum` (`Theorem 4.2`, `\ref{kernel}`) and
  `spectralChebyshevOp_eval_polynomial`.
- `spectrum_scaledAdjOp_subset_Icc`, `spectrum_scaledAdjOp_subset_joukowskyEllipse`,
  `cfc_eq_spectralChebyshevOp`, `hasSum_cfc_eq_integral_add_tsum`, and
  `cfc_eq_integral_add_tsum`: identification of `spectralChebyshevOp` with Mathlib's
  canonical C*-algebra continuous functional calculus `cfc` and direct `cfc` statements of
  Theorem A / Theorem 4.2 (`\ref{introexpansion}`, `\ref{kernel}`).
-/

public section

namespace Papers.arxiv_2406_17505

open Complex Filter MeasureTheory Polynomial Set TauCeti Topology
open PaperLib PaperLib.Polynomial
open scoped BigOperators ENNReal InnerProductSpace Real

/-! ### Holomorphic Functional Calculus (Section 4) -/

section FunctionalCalculus

/-- Holomorphic functional calculus operator $h(q^{-1/2} A)$ on $\ell^2(V, \mathbb{C})$
defined via the Cauchy–Chebyshev series (`Theorem \ref{kernel}`). -/
@[expose] noncomputable def spectralChebyshevOp (Γ : SerreGraph) {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (h : ℂ → ℂ) :
    lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2 :=
  ∑' r : ℕ, chebyshevContourCoeff (q : ℕ∞) h r •
    Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg)
      (Polynomial.serreChebyshev ℂ (q : ℕ∞) r)

/-- Unfolding lemma for `spectralChebyshevOp`. -/
theorem spectralChebyshevOp_def (Γ : SerreGraph) {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (h : ℂ → ℂ) :
    spectralChebyshevOp Γ hReg h =
      ∑' r : ℕ, chebyshevContourCoeff (q : ℕ∞) h r •
        Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg)
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) r) := rfl

private lemma exp_mul_I_add_inv_fc (θ : ℝ) :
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

private lemma summable_linear_geom_fc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n + 1 : ℝ) * r ^ n) := by
  have hnr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnr
  exact (h1.add (summable_geometric_of_lt_one hr0 hr1)).congr fun n => by ring

/-- Unit-circle Cauchy integral formula for `chebyshevContourCoeff 1 h r`. -/
lemma chebyshevContourCoeff_one_eq_circleIntegral (h : ℂ → ℂ) (r : ℕ) :
    chebyshevContourCoeff 1 h r =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ ξ in C(0, 1), h (joukowsky ξ) * ξ ^ ((r : ℤ) - 1) := by
  rw [chebyshevContourCoeff_def]
  congr 1
  refine circleIntegral.circleIntegral_congr_codiscreteWithin ?_ one_ne_zero
  rw [abs_of_pos zero_lt_one]
  have hcod : ({(1 : ℂ), -1} : Set ℂ)ᶜ ∈ codiscreteWithin (Metric.sphere (0 : ℂ) 1) := by
    refine mem_codiscreteWithin.mpr fun x _ => Filter.disjoint_iff.mpr ?_
    have hv : {(1 : ℂ), -1} ∈ 𝓟 (Metric.sphere (0 : ℂ) 1 \ ({(1 : ℂ), -1} : Set ℂ)ᶜ) :=
      Filter.mem_principal.mpr fun y hy => by
        simp only [Set.mem_sdiff, mem_compl_iff, not_not] at hy; exact hy.2
    by_cases hx1 : x = 1
    · subst hx1
      have hneg : ({(-1 : ℂ)} : Set ℂ)ᶜ ∈ 𝓝 (1 : ℂ) :=
        isClosed_singleton.isOpen_compl.mem_nhds (by simp; norm_num)
      refine ⟨_, Filter.inter_mem (nhdsWithin_le_nhds hneg) self_mem_nhdsWithin, _, hv, ?_⟩
      rw [Set.disjoint_left]; intro y hy1 hy2
      have hne1 : y ≠ -1 := (by simpa using hy1 : y ≠ -1 ∧ y ≠ 1).1
      rcases (by simpa using hy2 : y = 1 ∨ y = -1) with rfl | rfl
      · norm_num at hy1
      · exact hne1 rfl
    · by_cases hx2 : x = -1
      · subst hx2
        have hpos : ({(1 : ℂ)} : Set ℂ)ᶜ ∈ 𝓝 (-1 : ℂ) :=
          isClosed_singleton.isOpen_compl.mem_nhds (by simp; norm_num)
        refine ⟨_, Filter.inter_mem (nhdsWithin_le_nhds hpos) self_mem_nhdsWithin, _, hv, ?_⟩
        rw [Set.disjoint_left]; intro y hy1 hy2
        have hne1 : y ≠ 1 := (by simpa using hy1 : y ≠ 1 ∧ y ≠ -1).1
        rcases (by simpa using hy2 : y = 1 ∨ y = -1) with rfl | rfl
        · exact hne1 rfl
        · norm_num at hy1
      · have hopen : IsOpen ({(1 : ℂ), -1} : Set ℂ)ᶜ :=
          (isClosed_singleton.union isClosed_singleton).isOpen_compl
        exact ⟨_, nhdsWithin_le_nhds (hopen.mem_nhds (by simp [hx1, hx2])), _, hv,
          disjoint_compl_left⟩
  filter_upwards [hcod] with ξ hξ
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hξ
  have hne : 1 - ξ ^ 2 ≠ 0 := by
    intro h0
    have hsq : (ξ - 1) * (ξ + 1) = 0 := by linear_combination -h0
    rcases mul_eq_zero.mp hsq with h1 | h2
    · exact hξ.1 (sub_eq_zero.mp h1)
    · exact hξ.2 (add_eq_zero_iff_eq_neg.mp h2)
  rw [Polynomial.serreParamInv_one, one_mul, div_self hne, mul_one]

/-- Exponential growth bound `‖chebyshevContourCoeff q' h r‖ ≤ C * τ ^ r` on an open annulus. -/
lemma norm_chebyshevContourCoeff_le_of_mem_Ioo {R τ : ℝ} (hR : 1 < R)
    (hτ : τ ∈ Set.Ioo R⁻¹ 1) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse R))
    (q' : ℕ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, ‖chebyshevContourCoeff q' h r‖ ≤ C * τ ^ r := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hr₁_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
  have hτ_pos : 0 < τ := hr₁_pos.trans hτ.1
  have hcomp_diff : DifferentiableOn ℂ (fun ξ => h (joukowsky ξ))
      {ξ : ℂ | R⁻¹ < ‖ξ‖ ∧ ‖ξ‖ < R} := by
    refine hh.comp (fun ξ hξ => (differentiableAt_joukowsky ?_).differentiableWithinAt) ?_
    · exact norm_ne_zero_iff.mp (hr₁_pos.trans hξ.1).ne'
    · intro ξ hξ
      rw [← surjOn_joukowsky_annulus hR]
      exact mem_image_of_mem joukowsky hξ
  have hden_ne : ∀ {ξ : ℂ}, ‖ξ‖ < 1 → 1 - Polynomial.serreParamInv ℂ q' * ξ ^ 2 ≠ 0 := by
    intro ξ hξ h0
    have h1 : ‖Polynomial.serreParamInv ℂ q' * ξ ^ 2‖ = 1 := by
      simpa [norm_mul] using congrArg norm (sub_eq_zero.mp h0).symm
    have hinv_le : ‖Polynomial.serreParamInv ℂ q'‖ ≤ 1 := by
      induction q' using ENat.recTopCoe with
      | top => simp
      | coe n =>
        simp only [Polynomial.serreParamInv_natCast, norm_inv, Complex.norm_natCast]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn)
    have h2 : ‖Polynomial.serreParamInv ℂ q' * ξ ^ 2‖ < 1 := by
      rw [norm_mul, norm_pow]; nlinarith [norm_nonneg ξ]
    linarith
  let F : ℂ → ℂ := fun ξ =>
    h (joukowsky ξ) * ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ q' * ξ ^ 2))
  have hF_cont : ContinuousOn F (Metric.sphere (0 : ℂ) τ) := by
    have hsub : Metric.sphere (0 : ℂ) τ ⊆ {ξ : ℂ | R⁻¹ < ‖ξ‖ ∧ ‖ξ‖ < R} := fun ξ hξ => by
      rw [mem_sphere_zero_iff_norm] at hξ
      exact ⟨hξ ▸ hτ.1, hξ ▸ hτ.2.trans hR⟩
    refine (hcomp_diff.continuousOn.mono hsub).mul ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun ξ hξ => ?_
    rw [mem_sphere_zero_iff_norm] at hξ
    exact hden_ne (hξ ▸ hτ.2)
  obtain ⟨C₀, hC₀⟩ := (isCompact_sphere (0 : ℂ) τ).exists_bound_of_continuousOn hF_cont
  set C : ℝ := max C₀ 0
  refine ⟨C, le_max_right _ _, fun r => ?_⟩
  have hshift : chebyshevContourCoeff q' h r =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ ξ in C(0, τ), F ξ * ξ ^ ((r : ℤ) - 1) := by
    by_cases hq1 : q' = 1
    · subst hq1
      have h1_mem : (1 : ℝ) ∈ Set.Ioo R⁻¹ R := ⟨inv_lt_one_of_one_lt₀ hR, hR⟩
      have hτ_mem : τ ∈ Set.Ioo R⁻¹ R := ⟨hτ.1, hτ.2.trans hR⟩
      rw [chebyshevContourCoeff_one_eq_circleIntegral]
      congr 1
      rw [circleIntegral_mul_zpow_eq_of_differentiableOn_annulus hr₁_pos h1_mem hτ_mem
        hcomp_diff ((r : ℤ) - 1)]
      refine circleIntegral.integral_congr hτ_pos.le fun ξ hξ => ?_
      rw [mem_sphere_zero_iff_norm] at hξ
      have hd : 1 - Polynomial.serreParamInv ℂ 1 * ξ ^ 2 ≠ 0 := hden_ne (hξ ▸ hτ.2)
      dsimp [F]
      rw [Polynomial.serreParamInv_one, one_mul, div_self (by simpa using hd), mul_one]
    · set R₂ : ℝ := min R (5 / 4)
      have hinv_half : ‖Polynomial.serreParamInv ℂ q'‖ ≤ 1 / 2 := by
        induction q' using ENat.recTopCoe with
        | top => simp
        | coe n =>
          simp only [Polynomial.serreParamInv_natCast, norm_inv, Complex.norm_natCast]
          rcases n with _ | _ | m
          · simp
          · exact absurd rfl hq1
          · have hm : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
            exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) hm).trans_eq (by norm_num)
      have hden_ne' : ∀ {ξ : ℂ}, ‖ξ‖ < 5 / 4 → 1 - Polynomial.serreParamInv ℂ q' * ξ ^ 2 ≠ 0 := by
        intro ξ hξ h0
        have h1 : ‖Polynomial.serreParamInv ℂ q' * ξ ^ 2‖ = 1 := by
          simpa [norm_mul] using congrArg norm (sub_eq_zero.mp h0).symm
        have h2 : ‖Polynomial.serreParamInv ℂ q' * ξ ^ 2‖ < 1 := by
          rw [norm_mul, norm_pow]; nlinarith [norm_nonneg ξ]
        linarith
      have h1_mem' : (1 : ℝ) ∈ Set.Ioo R⁻¹ R₂ := ⟨inv_lt_one_of_one_lt₀ hR, lt_min hR (by norm_num)⟩
      have hτ_mem' : τ ∈ Set.Ioo R⁻¹ R₂ := ⟨hτ.1, lt_min (hτ.2.trans hR) (hτ.2.trans (by norm_num))⟩
      have hF_diff : DifferentiableOn ℂ F {ξ : ℂ | R⁻¹ < ‖ξ‖ ∧ ‖ξ‖ < R₂} := by
        have h1_diff : DifferentiableOn ℂ (fun ξ : ℂ => h (joukowsky ξ))
            {ξ : ℂ | R⁻¹ < ‖ξ‖ ∧ ‖ξ‖ < R₂} :=
          hcomp_diff.mono fun ξ (hξ : R⁻¹ < ‖ξ‖ ∧ ‖ξ‖ < R₂) =>
            ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩
        refine h1_diff.mul ?_
        refine DifferentiableOn.div
          ((differentiableOn_const (𝕜 := ℂ) (1 : ℂ)).sub (differentiableOn_id.pow 2))
          ((differentiableOn_const (𝕜 := ℂ) (1 : ℂ)).sub
            ((differentiableOn_const (𝕜 := ℂ) _).mul (differentiableOn_id.pow 2)))
          fun ξ (hξ : R⁻¹ < ‖ξ‖ ∧ ‖ξ‖ < R₂) => hden_ne' (hξ.2.trans_le (min_le_right _ _))
      rw [chebyshevContourCoeff_def]
      congr 1
      have hcongr2 : (∮ ξ in C(0, 1),
          h (joukowsky ξ) * ξ ^ ((r : ℤ) - 1) *
            ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ q' * ξ ^ 2))) =
          ∮ ξ in C(0, 1), F ξ * ξ ^ ((r : ℤ) - 1) := by
        refine circleIntegral.integral_congr zero_le_one fun ξ _ => ?_
        dsimp [F]; ring
      rw [hcongr2]
      exact circleIntegral_mul_zpow_eq_of_differentiableOn_annulus hr₁_pos h1_mem' hτ_mem' hF_diff
        ((r : ℤ) - 1)
  rw [hshift]
  have hbound := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hτ_pos.le
    (f := fun ξ => F ξ * ξ ^ ((r : ℤ) - 1)) (c := 0) (R := τ) (C := C * τ ^ ((r : ℤ) - 1))
    fun ξ hξ => by
      rw [norm_mul, norm_zpow, mem_sphere_zero_iff_norm.mp hξ]
      exact mul_le_mul_of_nonneg_right ((hC₀ ξ hξ).trans (le_max_left _ _))
        (zpow_nonneg hτ_pos.le _)
  rw [smul_eq_mul] at hbound
  have hpow : τ * (C * τ ^ ((r : ℤ) - 1)) = C * τ ^ r := by
    calc τ * (C * τ ^ ((r : ℤ) - 1)) = C * (τ ^ (1 : ℤ) * τ ^ ((r : ℤ) - 1)) := by
          rw [zpow_one]; ring
      _ = C * τ ^ (1 + ((r : ℤ) - 1)) := by rw [← zpow_add₀ hτ_pos.ne']
      _ = C * τ ^ r := by congr 1; simp [zpow_natCast]
  exact hbound.trans_eq hpow

private lemma aeval_scaledAdjOp_serreChebyshev_eq_smul_nbwOp {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (r : ℕ) :
    Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg)
        (Polynomial.serreChebyshev ℂ (q : ℕ∞) r) =
      ((q : ℂ) ^ (-(r : ℂ) / 2)) • nbwOp Γ hReg r := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsc : (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg) =
      ((q : ℂ) ^ (-(1 / 2 : ℂ))) • adjOp Γ hReg := by
    have hc : (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (q : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [Complex.ofReal_cpow hq_pos.le]; push_cast; ring_nf
    ext f u
    change (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (adjOp Γ hReg f u) =
      ((q : ℂ) ^ (-(1 / 2 : ℂ))) * (adjOp Γ hReg f u)
    rw [hc]
  rw [hsc, nbwOp_eq_serreChebyshev hReg hq r, smul_smul, ← Complex.cpow_add _ _ hq_ne]
  have hexp : -(r : ℂ) / 2 + (r : ℂ) / 2 = 0 := by ring
  rw [hexp, Complex.cpow_zero, one_smul]

private lemma norm_aeval_scaledAdjOp_serreChebyshev_le {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (r : ℕ) :
    ‖Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg)
        (Polynomial.serreChebyshev ℂ (q : ℕ∞) r)‖ ≤
      (q + 1 : ℝ) * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ r := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  rw [aeval_scaledAdjOp_serreChebyshev_eq_smul_nbwOp hReg hq r, norm_smul]
  have hcpow_norm : ‖(q : ℂ) ^ (-(r : ℂ) / 2)‖ = (q : ℝ) ^ (-((r : ℝ) / 2)) := by
    have hc : (q : ℂ) ^ (-(r : ℂ) / 2) = (((q : ℝ) ^ (-((r : ℝ) / 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hq_pos.le]; push_cast; ring_nf
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _)]
  rw [hcpow_norm]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul, nbwOp_zero, pow_zero,
      mul_one]
    exact ContinuousLinearMap.norm_id_le.trans (by linarith [show (0 : ℝ) ≤ (q : ℝ) by positivity])
  · calc (q : ℝ) ^ (-((r : ℝ) / 2)) * ‖nbwOp Γ hReg r‖
        ≤ (q : ℝ) ^ (-((r : ℝ) / 2)) * ((q + 1 : ℝ) * (q : ℝ) ^ (r - 1)) :=
          mul_le_mul_of_nonneg_left (norm_nbwOp_le hReg hr) (Real.rpow_nonneg hq_pos.le _)
      _ = (q + 1 : ℝ) * ((q : ℝ) ^ (-((r : ℝ) / 2)) * (q : ℝ) ^ (r - 1)) := by ring
      _ ≤ (q + 1 : ℝ) * ((q : ℝ) ^ (-((r : ℝ) / 2)) * (q : ℝ) ^ r) := by
          gcongr
          exact Nat.sub_le r 1
      _ = (q + 1 : ℝ) * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ r := by
          congr 1
          rw [← Real.rpow_natCast (q : ℝ) r, ← Real.rpow_add hq_pos,
            ← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 : ℝ)) r, ← Real.rpow_mul hq_pos.le]
          congr 1; ring

/-- Operator-norm summability of the Cauchy–Chebyshev functional calculus series when $h$ is
holomorphic on $\Omega(\rho)$ ($\rho > q^{1/2}$). -/
theorem summable_norm_spectralChebyshevOp {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) :
    Summable (fun r : ℕ =>
      ‖chebyshevContourCoeff (q : ℕ∞) h r •
        Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg)
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) r)‖) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_half_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hq) (by norm_num)
  have hρ_gt1 : 1 < ρ := hq_half_ge1.trans_lt hρ
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  set R₁ : ℝ := ((q : ℝ) ^ (1 / 2 : ℝ) + ρ) / 2
  have hR₁_gt : (q : ℝ) ^ (1 / 2 : ℝ) < R₁ := by dsimp [R₁]; linarith
  have hR₁_lt : R₁ < ρ := by dsimp [R₁]; linarith
  have hR₁_pos : 0 < R₁ := (Real.rpow_pos_of_pos hq_pos _).trans hR₁_gt
  set τ : ℝ := (ρ⁻¹ + R₁⁻¹) / 2
  have hρinv_lt_R₁inv : ρ⁻¹ < R₁⁻¹ :=
    inv_anti₀ hR₁_pos hR₁_lt.le |>.lt_of_ne (fun h => hR₁_lt.ne' (inv_injective h))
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
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
    ((summable_geometric_of_lt_one (by positivity) hprod_lt1).mul_left (C * (q + 1 : ℝ)))
  rw [norm_smul]
  calc ‖chebyshevContourCoeff (q : ℕ∞) h r‖ *
        ‖Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg)
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) r)‖
      ≤ (C * τ ^ r) * ((q + 1 : ℝ) * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ r) :=
        mul_le_mul (hC r) (norm_aeval_scaledAdjOp_serreChebyshev_le hReg hq r)
          (norm_nonneg _) (mul_nonneg hC0 (pow_nonneg hτ_pos.le r))
    _ = (C * (q + 1 : ℝ)) * (τ * (q : ℝ) ^ (1 / 2 : ℝ)) ^ r := by rw [mul_pow]; ring

/-- Operator-norm `HasSum` for `spectralChebyshevOp` when $h$ is holomorphic on $\Omega(\rho)$
for $\rho > q^{1/2}$. -/
theorem hasSum_spectralChebyshevOp {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) :
    HasSum
      (fun r : ℕ => chebyshevContourCoeff (q : ℕ∞) h r •
        Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg)
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) r))
      (spectralChebyshevOp Γ hReg h) :=
  (summable_norm_spectralChebyshevOp hReg hq hρ hh).of_norm.hasSum

private lemma Icc_two_subset_joukowskyEllipse {ρ : ℝ} (hρ : 1 < ρ) :
    (fun x : ℝ => (x : ℂ)) '' Set.Icc (-2 : ℝ) 2 ⊆ joukowskyEllipse ρ := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_joukowskyEllipse_iff]
  simp only [Complex.ofReal_re, Complex.ofReal_im, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero]
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hsum_gt2 : 2 < ρ + ρ⁻¹ := by
    have hsq : 0 < (ρ - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hρ.ne')
    have hdiv : 2 < (ρ ^ 2 + 1) / ρ := (lt_div_iff₀ hρ_pos).mpr (by nlinarith)
    have hid : (ρ ^ 2 + 1) / ρ = ρ + ρ⁻¹ := by field_simp [hρ_pos.ne']
    linarith
  have hx_sq : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
  have hden_gt4 : 4 < (ρ + ρ⁻¹) ^ 2 := by nlinarith
  exact (div_lt_one (by positivity)).mpr (lt_of_le_of_lt hx_sq hden_gt4)

private lemma norm_eval_serreChebyshev_ofReal_le_fc {q : ℕ} (hq : 1 ≤ q) {x : ℝ}
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) (r : ℕ) :
    ‖(((Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x : ℝ) : ℂ)‖ ≤ (r + 1 : ℝ) := by
  rw [Polynomial.ofReal_eval_serreChebyshev]
  have hx_half : x / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set θ : ℝ := Real.arccos (x / 2)
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hz_add_inv : z + z⁻¹ = (x : ℂ) := by
    rw [exp_mul_I_add_inv_fc, Real.cos_arccos hx_half.1 hx_half.2]; push_cast; ring
  have hq0 : (q : ℕ∞) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [← hz_add_inv]
  simpa [hz_norm] using Polynomial.norm_eval_serreChebyshev_add_inv_le hq0 r hz_norm.ge

private lemma hasSum_integral_chebyshevContourCoeff_kestenMcKay {q : ℕ} (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : 1 < ρ) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) (q' : ℕ∞)
    (hq' : 1 ≤ q') (m : ℕ) :
    HasSum
      (fun r : ℕ =>
        chebyshevContourCoeff q' h r *
          ∫ x : ℝ,
            ((Polynomial.serreChebyshev ℂ q' r).eval (x : ℂ)) *
              ((Polynomial.serreChebyshev ℂ q' m).eval (x : ℂ))
            ∂kestenMcKayMeasure (q : ℝ))
      (∫ x : ℝ, h x * ((Polynomial.serreChebyshev ℂ q' m).eval (x : ℂ))
        ∂kestenMcKayMeasure (q : ℝ)) := by
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have : IsProbabilityMeasure (kestenMcKayMeasure (q : ℝ)) :=
    isProbabilityMeasure_kestenMcKayMeasure hq_real
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  set τ : ℝ := (ρ⁻¹ + 1) / 2
  have hτ : τ ∈ Set.Ioo ρ⁻¹ 1 :=
    ⟨by dsimp [τ]; linarith [inv_lt_one_of_one_lt₀ hρ],
     by dsimp [τ]; linarith [inv_lt_one_of_one_lt₀ hρ]⟩
  have hτ_pos : 0 < τ := (inv_pos.mpr hρ_pos).trans hτ.1
  obtain ⟨C, hC0, hC⟩ := norm_chebyshevContourCoeff_le_of_mem_Ioo hρ hτ hh q'
  have hbound_q' : ∀ {x : ℝ}, x ∈ Set.Icc (-2 : ℝ) 2 → ∀ n : ℕ,
      ‖(Polynomial.serreChebyshev ℂ q' n).eval (x : ℂ)‖ ≤ (n + 1 : ℝ) := by
    intro x hx n
    induction q' using ENat.recTopCoe with
    | top =>
      rw [Polynomial.serreChebyshev_top_left]
      have hx_half : x / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      set z : ℂ := Complex.exp ((Real.arccos (x / 2) : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have hz_add_inv : z + z⁻¹ = (x : ℂ) := by
        rw [exp_mul_I_add_inv_fc, Real.cos_arccos hx_half.1 hx_half.2]; push_cast; ring
      rw [← hz_add_inv]
      simpa [hz_norm] using Polynomial.norm_eval_vietaFibonacci_add_inv_le hz_norm.ge n
    | coe k =>
      rw [← Polynomial.ofReal_eval_serreChebyshev]
      exact norm_eval_serreChebyshev_ofReal_le_fc (Nat.one_le_cast.mp hq') hx n
  let fn : ℕ → ℝ → ℂ := fun r x =>
    chebyshevContourCoeff q' h r * (Polynomial.serreChebyshev ℂ q' r).eval (x : ℂ) *
      (Polynomial.serreChebyshev ℂ q' m).eval (x : ℂ)
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence (ι := ℕ)
    (μ := kestenMcKayMeasure (q : ℝ))
    (F := fn)
    (fun r _ => (C * (m + 1 : ℝ)) * ((r + 1 : ℝ) * τ ^ r))
    (fun r =>
      (aestronglyMeasurable_const.mul
        ((Polynomial.serreChebyshev ℂ q' r).continuous.aestronglyMeasurable.comp_aemeasurable
          Complex.continuous_ofReal.aemeasurable)).mul
        ((Polynomial.serreChebyshev ℂ q' m).continuous.aestronglyMeasurable.comp_aemeasurable
          Complex.continuous_ofReal.aemeasurable))
    (fun r => (ae_mem_Icc_kestenMcKay_stieltjes hq).mono fun x hx => by
      dsimp only [fn]
      rw [norm_mul, norm_mul]
      calc ‖chebyshevContourCoeff q' h r‖ *
            ‖(Polynomial.serreChebyshev ℂ q' r).eval (x : ℂ)‖ *
            ‖(Polynomial.serreChebyshev ℂ q' m).eval (x : ℂ)‖
          ≤ (C * τ ^ r) * (r + 1 : ℝ) * (m + 1 : ℝ) := by
            gcongr
            · exact hC r
            · exact hbound_q' hx r
            · exact hbound_q' hx m
        _ = (C * (m + 1 : ℝ)) * ((r + 1 : ℝ) * τ ^ r) := by ring)
    (Filter.Eventually.of_forall fun _ => (summable_linear_geom_fc hτ_pos.le hτ.2).mul_left _)
    (integrable_const _)
    ((ae_mem_Icc_kestenMcKay_stieltjes hq).mono fun x hx => by
      have hx_ell : (x : ℂ) ∈ joukowskyEllipse ρ :=
        Icc_two_subset_joukowskyEllipse hρ ⟨x, hx, rfl⟩
      exact (hasSum_chebyshevContourCoeff_mul_serreChebyshev hρ_pos hρ.ne' hh q'
        hx_ell).mul_right ((Polynomial.serreChebyshev ℂ q' m).eval (x : ℂ)))
  refine hdom.congr_fun fun r => ?_
  dsimp only [fn]
  simp_rw [mul_assoc (chebyshevContourCoeff q' h r)]
  rw [MeasureTheory.integral_const_mul]

/-- Zeroth Chebyshev contour coefficient as the Kesten–McKay expectation:
$a_{0, q}(h) = \int_{\mathbb{R}} h(x)\,d\mu_q(x)$. -/
theorem chebyshevContourCoeff_zero_eq_integral_kestenMcKayMeasure {q : ℕ} (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : 1 < ρ) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) :
    chebyshevContourCoeff (q : ℕ∞) h 0 = ∫ x : ℝ, h x ∂kestenMcKayMeasure (q : ℝ) := by
  have hsum := hasSum_integral_chebyshevContourCoeff_kestenMcKay hq hρ hh (q : ℕ∞)
    (Nat.one_le_cast.mpr hq) 0
  simp only [Polynomial.serreChebyshev_zero, Polynomial.eval_one, mul_one] at hsum
  rw [← hsum.tsum_eq, tsum_eq_single 0]
  · have : IsProbabilityMeasure (kestenMcKayMeasure (q : ℝ)) :=
      isProbabilityMeasure_kestenMcKayMeasure (Nat.one_le_cast.mpr hq)
    simp
  · intro r hr
    have horth := congrArg (fun y : ℝ => (y : ℂ))
      (integral_serreChebyshev_mul_kestenMcKayMeasure hq r 0)
    simp only [Polynomial.serreChebyshev_zero, Polynomial.eval_one, mul_one, ne_eq,
      ↓reduceIte, hr] at horth
    simp_rw [← Polynomial.ofReal_eval_serreChebyshev]
    change chebyshevContourCoeff (↑q) h r *
        (∫ (x : ℝ), (((Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x : ℝ) : ℂ)
          ∂kestenMcKayMeasure (q : ℝ)) = 0
    have hint : (∫ (x : ℝ), (((Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x : ℝ) : ℂ)
          ∂kestenMcKayMeasure (q : ℝ)) =
        (((∫ (x : ℝ), (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x
          ∂kestenMcKayMeasure (q : ℝ) : ℝ) : ℂ)) := integral_ofReal
    have horth0 : (if ¬0 = r then (0 : ℝ) else 1 + (q : ℝ)⁻¹) = 0 := ite_eq_left (Ne.symm hr)
    rw [hint, horth, horth0, Complex.ofReal_zero, mul_zero]

/-- Integral representation of $a_{r, q}(h)$ for $r \ge 1$ (`Theorem \ref{kernel}`):
$$a_{r, q}(h) = (1 + q^{-1})^{-1} \int_{\mathbb{R}} h(x) X_{r, q}(x)\,d\mu_q(x).$$ -/
theorem chebyshevContourCoeff_eq_inv_mul_integral_kestenMcKayMeasure {q : ℕ} (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : 1 < ρ) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ))
    {r : ℕ} (hr : 1 ≤ r) :
    chebyshevContourCoeff (q : ℕ∞) h r =
      (1 + (q : ℂ)⁻¹)⁻¹ *
        ∫ x : ℝ, h x * (Polynomial.serreChebyshev ℂ (q : ℕ∞) r).eval (x : ℂ)
          ∂kestenMcKayMeasure (q : ℝ) := by
  have hsum := hasSum_integral_chebyshevContourCoeff_kestenMcKay hq hρ hh (q : ℕ∞)
    (Nat.one_le_cast.mpr hq) r
  have htsum : (∑' m : ℕ, chebyshevContourCoeff (q : ℕ∞) h m *
      ∫ x : ℝ,
        ((Polynomial.serreChebyshev ℂ (q : ℕ∞) m).eval (x : ℂ)) *
          ((Polynomial.serreChebyshev ℂ (q : ℕ∞) r).eval (x : ℂ))
        ∂kestenMcKayMeasure (q : ℝ)) =
      chebyshevContourCoeff (q : ℕ∞) h r * (1 + (q : ℂ)⁻¹) := by
    rw [tsum_eq_single r]
    · have horth := congrArg (fun y : ℝ => (y : ℂ))
        (integral_serreChebyshev_mul_kestenMcKayMeasure hq r r)
      have hr0 : r ≠ 0 := by omega
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, hr0] at horth
      simp_rw [← Polynomial.ofReal_eval_serreChebyshev, ← Complex.ofReal_mul]
      change chebyshevContourCoeff (↑q) h r *
          (∫ (x : ℝ), (((Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x *
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x : ℝ) : ℂ)
            ∂kestenMcKayMeasure (q : ℝ)) =
          chebyshevContourCoeff (↑q) h r * (1 + (↑q)⁻¹)
      have hint : (∫ (x : ℝ), (((Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x *
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x : ℝ) : ℂ)
            ∂kestenMcKayMeasure (q : ℝ)) =
          (((∫ (x : ℝ), (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x *
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x
            ∂kestenMcKayMeasure (q : ℝ) : ℝ) : ℂ)) := integral_ofReal
      rw [hint, horth]; push_cast; rfl
    · intro m hm
      have horth := congrArg (fun y : ℝ => (y : ℂ))
        (integral_serreChebyshev_mul_kestenMcKayMeasure hq m r)
      simp only [ne_eq, Ne.symm hm, not_false_eq_true, ↓reduceIte, Complex.ofReal_zero] at horth
      simp_rw [← Polynomial.ofReal_eval_serreChebyshev, ← Complex.ofReal_mul]
      change chebyshevContourCoeff (↑q) h m *
          (∫ (x : ℝ), (((Polynomial.serreChebyshev ℝ (q : ℕ∞) m).eval x *
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x : ℝ) : ℂ)
            ∂kestenMcKayMeasure (q : ℝ)) = 0
      have hint : (∫ (x : ℝ), (((Polynomial.serreChebyshev ℝ (q : ℕ∞) m).eval x *
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x : ℝ) : ℂ)
            ∂kestenMcKayMeasure (q : ℝ)) =
          (((∫ (x : ℝ), (Polynomial.serreChebyshev ℝ (q : ℕ∞) m).eval x *
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x
            ∂kestenMcKayMeasure (q : ℝ) : ℝ) : ℂ)) := integral_ofReal
      rw [hint, horth, mul_zero]
  rw [← hsum.tsum_eq, htsum]
  have hne : (1 + (q : ℂ)⁻¹) ≠ 0 := by
    have hre : (1 + (q : ℂ)⁻¹).re = 1 + (q : ℝ)⁻¹ := by simp
    intro h0; rw [h0, Complex.zero_re] at hre
    linarith [show (0 : ℝ) < 1 + (q : ℝ)⁻¹ by positivity]
  rw [mul_comm (chebyshevContourCoeff (q : ℕ∞) h r), inv_mul_cancel_left₀ hne]

private lemma integral_eq_intervalIntegral_kestenMcKayPDFReal {q : ℕ} (hq : 1 ≤ q)
    (g : ℝ → ℝ) :
    ∫ x : ℝ, g x ∂kestenMcKayMeasure (q : ℝ) =
      ∫ x in (-2 : ℝ)..2, g x * kestenMcKayPDFReal (q : ℝ) x := by
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hmeas_pdf : Measurable (kestenMcKayPDFReal (q : ℝ)) := by
    have hpdf_eq : kestenMcKayPDFReal (q : ℝ) =
        (Set.Icc (-2 : ℝ) 2).indicator (fun x : ℝ =>
          (1 / (2 * Real.pi)) * (((q : ℝ) + 1) * Real.sqrt (4 - x ^ 2) /
            (((q : ℝ) ^ (-(1 / 2 : ℝ)) + (q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2))) := by
      ext x; by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
      · rw [kestenMcKayPDFReal_of_mem_Icc hx, Set.indicator_of_mem hx]
      · rw [kestenMcKayPDFReal_eq_zero_of_notMem_Icc hx, Set.indicator_of_notMem hx]
    rw [hpdf_eq]
    exact (by fun_prop : Measurable fun x : ℝ =>
      (1 / (2 * Real.pi)) * (((q : ℝ) + 1) * Real.sqrt (4 - x ^ 2) /
        (((q : ℝ) ^ (-(1 / 2 : ℝ)) + (q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2))).indicator
      measurableSet_Icc
  rw [kestenMcKayMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hmeas_pdf.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-2 : ℝ) 2) fun x hx => by
      by_cases hx_icc : x ∈ Set.Icc (-2 : ℝ) 2
      · have hx_eq : x = -2 := by
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
          rcases hx with hx1 | hx2
          · linarith [hx_icc.1]
          · linarith [hx_icc.2]
        subst hx_eq
        have hk0 : kestenMcKayPDFReal (q : ℝ) (-2) = 0 := by
          rw [kestenMcKayPDFReal_of_mem_Icc (by norm_num)]; norm_num
        simp [hk0]
      · simp [kestenMcKayPDFReal_eq_zero_of_notMem_Icc hx_icc]]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  rw [ENNReal.toReal_ofReal (kestenMcKayPDFReal_nonneg hq_real x), smul_eq_mul, mul_comm]

private lemma intervalIntegrable_mul_kestenMcKayPDFReal {q : ℕ} (hq : 1 ≤ q)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-2 : ℝ) 2)) :
    IntervalIntegrable (fun x : ℝ => g x * kestenMcKayPDFReal (q : ℝ) x) volume (-2) 2 := by
  let gExt : ℝ → ℝ := fun x => g (Set.projIcc (-2) 2 (by norm_num) x)
  have hgExt_cont : Continuous gExt :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x =>
      (Set.projIcc (-2) 2 (by norm_num) x).2
  have hgExt_eq : ∀ x ∈ Set.Icc (-2 : ℝ) 2, gExt x = g x := fun x hx => by
    dsimp [gExt]; rw [projIcc_of_mem (by norm_num) hx]
  have hiExt : IntervalIntegrable
      (fun x : ℝ => gExt x * kestenMcKayPDFReal (q : ℝ) x) volume (-2) 2 := by
    rcases hq.eq_or_lt with rfl | hq2
    · rw [Nat.cast_one, intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),
        IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have himg : (fun θ : ℝ => 2 * Real.cos θ) '' Set.Ioo 0 Real.pi = Set.Ioo (-2 : ℝ) 2 := by
        ext x
        simp only [Set.mem_image, Set.mem_Ioo]
        constructor
        · rintro ⟨θ, ⟨hθ0, hθpi⟩, rfl⟩
          have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθpi.le hθ0
          have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθpi
          rw [Real.cos_zero] at h1; rw [Real.cos_pi] at h2
          exact ⟨by linarith, by linarith⟩
        · intro ⟨hx1, hx2⟩
          refine ⟨Real.arccos (x / 2), ⟨?_, ?_⟩, ?_⟩
          · exact Real.arccos_pos.mpr (by linarith)
          · exact Real.arccos_lt_pi.mpr (by linarith)
          · rw [Real.cos_arccos (by linarith) (by linarith)]; ring
      rw [← himg]
      have hinj : Set.InjOn (fun θ : ℝ => 2 * Real.cos θ) (Set.Ioo 0 Real.pi) := by
        intro θ₁ hθ₁ θ₂ hθ₂ heq
        have hcos : Real.cos θ₁ = Real.cos θ₂ := by linarith
        exact Real.injOn_cos ⟨hθ₁.1.le, hθ₁.2.le⟩ ⟨hθ₂.1.le, hθ₂.2.le⟩ hcos
      have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
          HasDerivWithinAt (fun t : ℝ => 2 * Real.cos t) (-2 * Real.sin θ) (Set.Ioo 0 Real.pi) θ :=
        fun θ _ => by
          simpa [neg_mul] using ((Real.hasDerivAt_cos θ).const_mul (2 : ℝ)).hasDerivWithinAt
      change IntegrableOn (fun x : ℝ => gExt x * kestenMcKayPDFReal 1 x)
        ((fun θ : ℝ => 2 * Real.cos θ) '' Set.Ioo 0 Real.pi) volume
      rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
      have hcont_cos : IntegrableOn (fun θ : ℝ => gExt (2 * Real.cos θ) / Real.pi)
          (Set.Ioo 0 Real.pi) volume :=
        ((hgExt_cont.comp (continuous_const.mul Real.continuous_cos)).div_const
          Real.pi).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      refine hcont_cos.congr_fun (fun θ hθ => ?_) measurableSet_Ioo
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
      have hcos_ioo : 2 * Real.cos θ ∈ Set.Ioo (-2 : ℝ) 2 := by
        rw [← himg]; exact Set.mem_image_of_mem _ hθ
      rw [kestenMcKayPDFReal_one_of_mem_Ioo hcos_ioo, smul_eq_mul]
      have habs : |-2 * Real.sin θ| = 2 * Real.sin θ := by
        rw [abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hsin_pos]
      have hsqrt : Real.sqrt (4 - (2 * Real.cos θ) ^ 2) = 2 * Real.sin θ := by
        have h4 : 4 - (2 * Real.cos θ) ^ 2 = (2 * Real.sin θ) ^ 2 := by
          nlinarith [Real.sin_sq_add_cos_sq θ]
        rw [h4, Real.sqrt_sq (by positivity)]
      rw [habs, hsqrt]
      field_simp [Real.pi_ne_zero, hsin_pos.ne']
    · have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
      have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq_gt1
      have h4_lt : 4 < ((q : ℝ) ^ (-(1 / 2 : ℝ)) + (q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        have hprod : (q : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hq_pos]; norm_num
        have hne : (q : ℝ) ^ (1 / 2 : ℝ) ≠ (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
          intro heq
          have h1 : ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 1 := by
            calc ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2
                = (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [sq, heq]
              _ = 1 := by rw [mul_comm, hprod]
          have hq_half : ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (q : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
          linarith
        nlinarith [hprod, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
      let c₀ : ℝ := ((q : ℝ) ^ (-(1 / 2 : ℝ)) + (q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 - 4
      have hc₀_pos : 0 < c₀ := sub_pos.mpr h4_lt
      let w : ℝ → ℝ := fun x =>
        (1 / (2 * Real.pi)) * (((q : ℝ) + 1) * Real.sqrt (4 - x ^ 2) /
          max (((q : ℝ) ^ (-(1 / 2 : ℝ)) + (q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2) c₀)
      have hw_cont : Continuous w :=
        continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun _ =>
          ne_of_gt (lt_of_lt_of_le hc₀_pos (le_max_right _ _)))
      refine ((hgExt_cont.mul hw_cont).intervalIntegrable (-2) 2).congr fun x hx => ?_
      rw [Set.uIoc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hx
      have hx_icc := Set.Ioc_subset_Icc_self hx
      rw [kestenMcKayPDFReal_of_mem_Icc hx_icc]
      dsimp [w]
      have hx_le : x ^ 2 ≤ 4 := by nlinarith [hx_icc.1, hx_icc.2]
      rw [max_eq_left (by dsimp [c₀]; linarith)]
  exact hiExt.congr fun x hx => by
    rw [Set.uIoc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hx
    exact congrArg (· * kestenMcKayPDFReal (q : ℝ) x) (hgExt_eq x (Set.Ioc_subset_Icc_self hx))

/-- Interval-integral form of $a_{r, q}(h)$ for $r \ge 1$ (`Theorem \ref{kernel}`):
$$a_{r, q}(h) = (1 + q^{-1})^{-1} \int_{-2}^{2} h(x) X_{r, q}(x)\,d\mu_q(x).$$ -/
theorem chebyshevContourCoeff_eq_inv_mul_intervalIntegral {q : ℕ} (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : 1 < ρ) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ))
    {r : ℕ} (hr : 1 ≤ r) :
    chebyshevContourCoeff (q : ℕ∞) h r =
      (1 + (q : ℂ)⁻¹)⁻¹ *
        ∫ x in (-2 : ℝ)..2,
          h x * (Polynomial.serreChebyshev ℂ (q : ℕ∞) r).eval (x : ℂ) *
            (kestenMcKayPDFReal (q : ℝ) x : ℂ) := by
  rw [chebyshevContourCoeff_eq_inv_mul_integral_kestenMcKayMeasure hq hρ hh hr]
  congr 1
  let f : ℝ → ℂ := fun x => h x * (Polynomial.serreChebyshev ℂ (q : ℕ∞) r).eval (x : ℂ)
  have hf_cont : ContinuousOn f (Set.Icc (-2 : ℝ) 2) :=
    (hh.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun x hx => Icc_two_subset_joukowskyEllipse hρ ⟨x, hx, rfl⟩)).mul
      ((Polynomial.serreChebyshev ℂ (q : ℕ∞) r).continuous.comp_continuousOn
        Complex.continuous_ofReal.continuousOn)
  have hre := integral_eq_intervalIntegral_kestenMcKayPDFReal hq (fun x => (f x).re)
  have him := integral_eq_intervalIntegral_kestenMcKayPDFReal hq (fun x => (f x).im)
  have : IsProbabilityMeasure (kestenMcKayMeasure (q : ℝ)) :=
    isProbabilityMeasure_kestenMcKayMeasure (Nat.one_le_cast.mpr hq)
  have hint_part : ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Icc (-2 : ℝ) 2) →
      Integrable g (kestenMcKayMeasure (q : ℝ)) := by
    intro g hg
    let gExt : ℝ → ℝ := fun x => g (Set.projIcc (-2) 2 (by norm_num) x)
    have hgExt_cont : Continuous gExt :=
      hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x =>
      (Set.projIcc (-2) 2 (by norm_num) x).2
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgExt_cont.continuousOn
    refine (Integrable.of_bound hgExt_cont.aestronglyMeasurable M
      ((ae_mem_Icc_kestenMcKay_stieltjes hq).mono fun x hx => hM x hx)).congr ?_
    filter_upwards [ae_mem_Icc_kestenMcKay_stieltjes hq] with x hx
    dsimp [gExt]; rw [projIcc_of_mem (by norm_num) hx]
  have hre_int : Integrable (fun x : ℝ => (f x).re) (kestenMcKayMeasure (q : ℝ)) :=
    hint_part (Complex.continuous_re.comp_continuousOn hf_cont)
  have him_int : Integrable (fun x : ℝ => (f x).im) (kestenMcKayMeasure (q : ℝ)) :=
    hint_part (Complex.continuous_im.comp_continuousOn hf_cont)
  have hre_int_c : Integrable (fun x : ℝ => ((f x).re : ℂ)) (kestenMcKayMeasure (q : ℝ)) := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hre_int
  have him_int_c : Integrable (fun x : ℝ => ((f x).im : ℂ)) (kestenMcKayMeasure (q : ℝ)) := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp him_int
  have hlhs_split : (∫ x : ℝ, f x ∂kestenMcKayMeasure (q : ℝ)) =
      ((∫ x : ℝ, (f x).re ∂kestenMcKayMeasure (q : ℝ) : ℝ) : ℂ) +
        Complex.I * ((∫ x : ℝ, (f x).im ∂kestenMcKayMeasure (q : ℝ) : ℝ) : ℂ) := by
    have hfn : f = fun x : ℝ => (((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)) := by
      ext x; rw [mul_comm Complex.I]; exact (Complex.re_add_im (f x)).symm
    conv_lhs => rw [hfn]
    rw [MeasureTheory.integral_add hre_int_c (him_int_c.const_mul Complex.I),
      MeasureTheory.integral_const_mul]
    congr 1
    · simpa only [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.integral_comp_comm hre_int
    · congr 1
      simpa only [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.integral_comp_comm him_int
  have hi_re : IntervalIntegrable (fun x : ℝ => (f x).re * kestenMcKayPDFReal (q : ℝ) x)
      volume (-2) 2 :=
    intervalIntegrable_mul_kestenMcKayPDFReal hq (Complex.continuous_re.comp_continuousOn hf_cont)
  have hi_im : IntervalIntegrable (fun x : ℝ => (f x).im * kestenMcKayPDFReal (q : ℝ) x)
      volume (-2) 2 :=
    intervalIntegrable_mul_kestenMcKayPDFReal hq (Complex.continuous_im.comp_continuousOn hf_cont)
  have hi_re_c : IntervalIntegrable
      (fun x : ℝ => (((f x).re * kestenMcKayPDFReal (q : ℝ) x : ℝ) : ℂ)) volume (-2) 2 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    change Integrable _ _
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hi_re)
  have hi_im_c : IntervalIntegrable
      (fun x : ℝ => (((f x).im * kestenMcKayPDFReal (q : ℝ) x : ℝ) : ℂ)) volume (-2) 2 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    change Integrable _ _
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hi_im)
  have hrhs_split : (∫ x in (-2 : ℝ)..2, f x * (kestenMcKayPDFReal (q : ℝ) x : ℂ)) =
      ((∫ x in (-2 : ℝ)..2, (f x).re * kestenMcKayPDFReal (q : ℝ) x : ℝ) : ℂ) +
        Complex.I * ((∫ x in (-2 : ℝ)..2, (f x).im * kestenMcKayPDFReal (q : ℝ) x : ℝ) : ℂ) := by
    have hfn : (fun x : ℝ => f x * (kestenMcKayPDFReal (q : ℝ) x : ℂ)) =
        fun x : ℝ => (((f x).re * kestenMcKayPDFReal (q : ℝ) x : ℝ) : ℂ) +
          Complex.I * (((f x).im * kestenMcKayPDFReal (q : ℝ) x : ℝ) : ℂ) := by
      ext x; apply Complex.ext <;> simp
    rw [hfn, intervalIntegral.integral_add hi_re_c (hi_im_c.const_mul Complex.I),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  change (∫ x : ℝ, f x ∂kestenMcKayMeasure (q : ℝ)) =
      ∫ x in (-2 : ℝ)..2, f x * (kestenMcKayPDFReal (q : ℝ) x : ℂ)
  rw [hlhs_split, hrhs_split]
  have hre' : (∫ x : ℝ, (f x).re ∂kestenMcKayMeasure (q : ℝ)) =
      ∫ x in (-2 : ℝ)..2, (f x).re * kestenMcKayPDFReal (q : ℝ) x := hre
  have him' : (∫ x : ℝ, (f x).im ∂kestenMcKayMeasure (q : ℝ)) =
      ∫ x in (-2 : ℝ)..2, (f x).im * kestenMcKayPDFReal (q : ℝ) x := him
  rw [hre', him']

/-- **Theorem 4.2 (`kernel`, eq. `\eqref{eq:functionalcalculus}`)**: For a $(q + 1)$-regular Serre
graph $\Gamma$ ($q \ge 1$) and $h$ holomorphic on $\Omega(\rho)$ with $\rho > q^{1/2}$,
$$h(q^{-1/2} A) = \left(\int_{\mathbb{R}} h(x)\,d\mu_q(x)\right) I +
  \sum_{r=1}^{\infty} q^{-r/2} a_{r, q}(h) A_r.$$ -/
theorem spectralChebyshevOp_eq_integral_add_tsum {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) :
    spectralChebyshevOp Γ hReg h =
      (∫ x : ℝ, h x ∂kestenMcKayMeasure (q : ℝ)) • 1 +
        ∑' r : ℕ,
          ((q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
            chebyshevContourCoeff (q : ℕ∞) h (r + 1)) • nbwOp Γ hReg (r + 1) := by
  have hq_half_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hq) (by norm_num)
  have hρ_gt1 : 1 < ρ := hq_half_ge1.trans_lt hρ
  have hsum := hasSum_spectralChebyshevOp hReg hq hρ hh
  rw [spectralChebyshevOp_def, hsum.summable.tsum_eq_zero_add]
  congr 1
  · simp only [Polynomial.serreChebyshev_zero, map_one,
      chebyshevContourCoeff_zero_eq_integral_kestenMcKayMeasure hq hρ_gt1 hh]
  · refine tsum_congr fun r => ?_
    rw [aeval_scaledAdjOp_serreChebyshev_eq_smul_nbwOp hReg hq (r + 1), smul_smul, mul_comm]

private lemma chebyshevContourCoeff_const_mul (c : ℂ) (f : ℂ → ℂ) (q' : ℕ∞) (r : ℕ) :
    chebyshevContourCoeff q' (fun z => c * f z) r = c * chebyshevContourCoeff q' f r := by
  rw [chebyshevContourCoeff_def, chebyshevContourCoeff_def]
  calc (2 * Real.pi * Complex.I)⁻¹ *
        ∮ ξ in C(0, 1),
          (c * f (joukowsky ξ)) * ξ ^ ((r : ℤ) - 1) *
            ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ q' * ξ ^ 2))
      = (2 * Real.pi * Complex.I)⁻¹ *
          ∮ ξ in C(0, 1),
            c * (f (joukowsky ξ) * ξ ^ ((r : ℤ) - 1) *
              ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ q' * ξ ^ 2))) := by
          congr 1; refine circleIntegral.integral_congr zero_le_one fun ξ _ => by ring
    _ = c * ((2 * Real.pi * Complex.I)⁻¹ *
          ∮ ξ in C(0, 1),
            f (joukowsky ξ) * ξ ^ ((r : ℤ) - 1) *
              ((1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ q' * ξ ^ 2))) := by
          rw [circleIntegral.integral_const_mul]; ring

private lemma chebyshevContourCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, ContinuousOn (fun ξ : ℂ => f i (joukowsky ξ)) (Metric.sphere 0 1))
    {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    chebyshevContourCoeff (q : ℕ∞) (fun z => ∑ i ∈ s, f i z) r =
      ∑ i ∈ s, chebyshevContourCoeff (q : ℕ∞) (f i) r := by
  have hzpow_cont : ContinuousOn (fun ξ : ℂ => ξ ^ ((r : ℤ) - 1)) (Metric.sphere 0 1) :=
    ContinuousOn.zpow₀ continuousOn_id _ fun ξ hξ =>
      Or.inl (norm_ne_zero_iff.mp (mem_sphere_zero_iff_norm.mp hξ ▸ one_ne_zero))
  rcases hq.eq_or_lt with rfl | hq2
  · simp only [Nat.cast_one, chebyshevContourCoeff_one_eq_circleIntegral, Finset.sum_mul,
      ← Finset.mul_sum]
    congr 1
    exact circleIntegral.integral_fun_sum fun i hi =>
      ((hf i hi).mul hzpow_cont).circleIntegrable zero_le_one
  · have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
    have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq_gt1
    have hrat_cont : ContinuousOn
        (fun ξ : ℂ => (1 - ξ ^ 2) / (1 - Polynomial.serreParamInv ℂ (q : ℕ∞) * ξ ^ 2))
        (Metric.sphere 0 1) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun ξ hξ h0 => ?_
      have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
      have h1 : ‖Polynomial.serreParamInv ℂ (q : ℕ∞) * ξ ^ 2‖ = 1 := by
        simpa [norm_mul] using congrArg norm (sub_eq_zero.mp h0).symm
      have h2 : ‖Polynomial.serreParamInv ℂ (q : ℕ∞) * ξ ^ 2‖ < 1 := by
        rw [Polynomial.serreParamInv_natCast, norm_mul, norm_inv, Complex.norm_natCast,
          norm_pow, hξ1, one_pow, mul_one]
        exact inv_lt_one_of_one_lt₀ hq_gt1
      linarith
    simp only [chebyshevContourCoeff_def, Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    exact circleIntegral.integral_fun_sum fun i hi =>
      (((hf i hi).mul hzpow_cont).mul hrat_cont).circleIntegrable zero_le_one

/-- Agreement of `spectralChebyshevOp` with polynomial evaluation `Polynomial.aeval` for every
polynomial $P \in \mathbb{C}[X]$. -/
theorem spectralChebyshevOp_eval_polynomial {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (P : ℂ[X]) :
    spectralChebyshevOp Γ hReg (fun z => P.eval z) =
      Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg) P := by
  have hbasis_coeff : ∀ m r : ℕ,
      chebyshevContourCoeff (q : ℕ∞)
        (fun z => (Polynomial.serreChebyshev ℂ (q : ℕ∞) m).eval z) r =
        if r = m then 1 else 0 := by
    intro m r
    have hdiff : DifferentiableOn ℂ
        (fun z => (Polynomial.serreChebyshev ℂ (q : ℕ∞) m).eval z) (joukowskyEllipse 2) :=
      (Polynomial.serreChebyshev ℂ (q : ℕ∞) m).differentiable.differentiableOn
    have horth := congrArg (fun y : ℝ => (y : ℂ))
      (integral_serreChebyshev_mul_kestenMcKayMeasure hq m r)
    have hsub : (∫ x : ℝ,
          (((Polynomial.serreChebyshev ℝ (q : ℕ∞) m).eval x *
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x : ℝ) : ℂ)
          ∂kestenMcKayMeasure (q : ℝ)) =
        ((∫ x : ℝ, (Polynomial.serreChebyshev ℝ (q : ℕ∞) m).eval x *
          (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x
          ∂kestenMcKayMeasure (q : ℝ) : ℝ) : ℂ) := integral_ofReal
    rw [← hsub] at horth
    simp_rw [Complex.ofReal_mul, Polynomial.ofReal_eval_serreChebyshev] at horth
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [chebyshevContourCoeff_zero_eq_integral_kestenMcKayMeasure hq (by norm_num : (1 : ℝ) < 2)
        hdiff]
      have h0 : (fun x : ℝ => (Polynomial.serreChebyshev ℂ (q : ℕ∞) m).eval (x : ℂ)) =
          fun x : ℝ => (Polynomial.serreChebyshev ℂ (q : ℕ∞) m).eval (x : ℂ) *
            (Polynomial.serreChebyshev ℂ (q : ℕ∞) 0).eval (x : ℂ) := by ext x; simp
      rw [h0, horth]
      by_cases hm0 : m = 0 <;> simp [hm0, eq_comm]
    · rw [chebyshevContourCoeff_eq_inv_mul_integral_kestenMcKayMeasure hq
        (by norm_num : (1 : ℝ) < 2) hdiff hr]
      change (1 + (q : ℂ)⁻¹)⁻¹ *
          (∫ x : ℝ, (Polynomial.serreChebyshev ℂ (q : ℕ∞) m).eval (x : ℂ) *
            (Polynomial.serreChebyshev ℂ (q : ℕ∞) r).eval (x : ℂ)
            ∂kestenMcKayMeasure (q : ℝ)) =
          if r = m then 1 else 0
      rw [horth]
      have hne : (1 + (q : ℂ)⁻¹) ≠ 0 := by
        have hre : (1 + (q : ℂ)⁻¹).re = 1 + (q : ℝ)⁻¹ := by simp
        intro h0; rw [h0, Complex.zero_re] at hre
        linarith [show (0 : ℝ) < 1 + (q : ℝ)⁻¹ by positivity]
      by_cases hmr : m = r
      · subst hmr
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, hr.ne', Complex.ofReal_add,
          Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_natCast]
        exact inv_mul_cancel₀ hne
      · have hrm : r ≠ m := Ne.symm hmr
        simp [hrm]
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ,
      P = ∑ m ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (c m) * Polynomial.serreChebyshev ℂ (q : ℕ∞) m :=
    ⟨_, Polynomial.eq_sum_serreChebyshev ℂ (q : ℕ∞) P⟩
  have hP_eval : (fun z : ℂ => P.eval z) =
      fun z : ℂ => ∑ m ∈ Finset.range (P.natDegree + 1),
        c m * (Polynomial.serreChebyshev ℂ (q : ℕ∞) m).eval z := by
    ext z; conv_lhs => rw [hc]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  have hcoeff_P : ∀ r : ℕ,
      chebyshevContourCoeff (q : ℕ∞) (fun z => P.eval z) r =
        if r ∈ Finset.range (P.natDegree + 1) then c r else 0 := by
    intro r
    have hcont_j : ContinuousOn joukowsky (Metric.sphere (0 : ℂ) 1) := by
      refine continuousOn_id.add (continuousOn_id.inv₀ fun ξ hξ => ?_)
      rw [mem_sphere_zero_iff_norm] at hξ
      exact norm_ne_zero_iff.mp (hξ ▸ one_ne_zero)
    have hcont_m : ∀ m ∈ Finset.range (P.natDegree + 1),
        ContinuousOn (fun ξ : ℂ =>
          c m * (Polynomial.serreChebyshev ℂ (q : ℕ∞) m).eval (joukowsky ξ))
          (Metric.sphere 0 1) :=
      fun m _ => continuousOn_const.mul
        ((Polynomial.serreChebyshev ℂ (q : ℕ∞) m).continuous.comp_continuousOn hcont_j)
    rw [hP_eval, chebyshevContourCoeff_sum (Finset.range (P.natDegree + 1))
      (fun m z => c m * (Polynomial.serreChebyshev ℂ (q : ℕ∞) m).eval z) hcont_m hq r]
    simp_rw [chebyshevContourCoeff_const_mul, hbasis_coeff]
    by_cases hr : r ∈ Finset.range (P.natDegree + 1)
    · rw [ite_eq_left hr, Finset.sum_eq_single r]
      · simp
      · intro m _ hmr; simp [Ne.symm hmr]
      · intro hnot; exact absurd hr hnot
    · rw [ite_eq_right hr, Finset.sum_eq_zero]
      intro m hm
      have hne : r ≠ m := fun heq => hr (heq ▸ hm)
      simp [hne]
  rw [spectralChebyshevOp_def,
    tsum_eq_sum (s := Finset.range (P.natDegree + 1)) fun r hr => by
      rw [hcoeff_P r, ite_eq_right hr]
      ext f u; simp]
  conv_rhs => rw [hc]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [hcoeff_P r, ite_eq_left hr, map_mul, Polynomial.aeval_C]
  ext f u; simp [Algebra.algebraMap_eq_smul_one]

private lemma isSelfAdjoint_scaledAdjOp_fc {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) :
    IsSelfAdjoint (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg) := by
  change IsSelfAdjoint ((((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • adjOp Γ hReg)
  exact IsSelfAdjoint.smul (Complex.conj_ofReal _) (isSelfAdjoint_adjOp hReg)

/-- The complex spectrum of $q^{-1/2} A$ lies in the real interval
$[-(q^{1/2} + q^{-1/2}), q^{1/2} + q^{-1/2}] \subset \mathbb{C}$. -/
theorem spectrum_scaledAdjOp_subset_Icc {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) :
    spectrum ℂ (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg) ⊆
      (fun x : ℝ => (x : ℂ)) ''
        Set.Icc (-((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))
          ((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))) := by
  intro z hz
  have hT_sa : IsSelfAdjoint (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg) :=
    isSelfAdjoint_scaledAdjOp_fc hReg
  have hz_real : z = (z.re : ℂ) :=
    SpectrumRestricts.real_iff.mp hT_sa.spectrumRestricts z hz
  have hz_norm : ‖z‖ ≤ (q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : ‖z‖ ≤
        ‖((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg‖ *
          ‖(1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2)‖ :=
      spectrum.norm_le_norm_mul_of_mem hz
    have h2 :
        ‖((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg‖ *
            ‖(1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2)‖ ≤
          ‖((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg‖ := by
      have hid :
          ‖(1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2)‖ ≤ 1 :=
        ContinuousLinearMap.norm_id_le
      exact mul_le_of_le_one_right (norm_nonneg _) hid
    exact h1.trans (h2.trans (norm_scaled_adjOp_le hReg hq))
  have hre_abs : |z.re| ≤ (q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hnorm_re : ‖z‖ = |z.re| := by
      conv_lhs => rw [hz_real]
      rw [Complex.norm_real, Real.norm_eq_abs]
    exact hnorm_re ▸ hz_norm
  exact ⟨z.re, abs_le.mp hre_abs, hz_real.symm⟩

/-- For `1 ≤ q` and `q ^ (1 / 2 : ℝ) < ρ`, the complex spectrum of $q^{-1/2} A$ is contained in
the open Joukowsky ellipse $\Omega(\rho)$. -/
theorem spectrum_scaledAdjOp_subset_joukowskyEllipse {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ) :
    spectrum ℂ (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg) ⊆ joukowskyEllipse ρ := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := spectrum_scaledAdjOp_subset_Icc hReg hq hz
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hq) (by norm_num)
  have hR_pos : 0 < (q : ℝ) ^ (1 / 2 : ℝ) := zero_lt_one.trans_le hR_ge1
  have hρ_pos : 0 < ρ := hR_pos.trans hρ
  have hR_inv : ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg hq_pos.le]
  have hdiff : (ρ + ρ⁻¹) - ((q : ℝ) ^ (1 / 2 : ℝ) + ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹) =
      (ρ - (q : ℝ) ^ (1 / 2 : ℝ)) * ((q : ℝ) ^ (1 / 2 : ℝ) * ρ - 1) /
        ((q : ℝ) ^ (1 / 2 : ℝ) * ρ) := by
    field_simp [hR_pos.ne', hρ_pos.ne']; ring
  have hpos : 0 < (ρ - (q : ℝ) ^ (1 / 2 : ℝ)) * ((q : ℝ) ^ (1 / 2 : ℝ) * ρ - 1) /
      ((q : ℝ) ^ (1 / 2 : ℝ) * ρ) :=
    div_pos (mul_pos (sub_pos.mpr hρ) (by nlinarith)) (mul_pos hR_pos hρ_pos)
  have hlt : (q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ)) < ρ + ρ⁻¹ := by linarith
  have hx_abs : |x| ≤ (q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ)) := abs_le.mpr hx
  have hx_lt : |x| < ρ + ρ⁻¹ := hx_abs.trans_lt hlt
  have hx_sq : x ^ 2 < (ρ + ρ⁻¹) ^ 2 := by
    have h2 : |x| ^ 2 < (ρ + ρ⁻¹) ^ 2 := pow_lt_pow_left₀ hx_lt (abs_nonneg x) two_ne_zero
    rwa [sq_abs] at h2
  rw [mem_joukowskyEllipse_iff]
  simp only [Complex.ofReal_re, Complex.ofReal_im, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero]
  exact (div_lt_one (sq_pos_of_pos (by positivity))).mpr hx_sq

/-- Identification of Mathlib's canonical C*-algebra continuous functional calculus
`cfc h (q ^ (-1 / 2) • adjOp Γ hReg)` with the Cauchy–Chebyshev series operator
`spectralChebyshevOp Γ hReg h` for any function $h$ holomorphic on $\Omega(\rho)$ with
$\rho > q^{1/2}$ (`Theorem \ref{introexpansion}`, `Theorem \ref{kernel}`). -/
theorem cfc_eq_spectralChebyshevOp {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) :
    cfc h (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg) =
      spectralChebyshevOp Γ hReg h := by
  let T : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2 :=
    ((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg
  have hT_sa : IsSelfAdjoint T := isSelfAdjoint_scaledAdjOp_fc hReg
  have hT_norm : IsStarNormal T := hT_sa.isStarNormal
  have hq_half_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hq) (by norm_num)
  have hρ_gt1 : 1 < ρ := hq_half_ge1.trans_lt hρ
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  have hspec_sub : spectrum ℂ T ⊆ joukowskyEllipse ρ :=
    spectrum_scaledAdjOp_subset_joukowskyEllipse hReg hq hρ
  have hspec_cpt : IsCompact (spectrum ℂ T) := spectrum.isCompact T
  let P : ℕ → ℂ[X] := fun N =>
    ∑ r ∈ Finset.range N,
      Polynomial.C (chebyshevContourCoeff (q : ℕ∞) h r) *
        Polynomial.serreChebyshev ℂ (q : ℕ∞) r
  have hP_eval : (fun N z => (P N).eval z) = fun N z =>
      ∑ r ∈ Finset.range N,
        chebyshevContourCoeff (q : ℕ∞) h r *
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) r).eval z := by
    funext N z
    dsimp only [P]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  have hunif : TendstoUniformlyOn (fun N z => (P N).eval z) h atTop (spectrum ℂ T) := by
    rw [hP_eval]
    exact tendstoUniformlyOn_chebyshevContourCoeff_mul_serreChebyshev
      hρ_pos hρ_gt1.ne' hh (q : ℕ∞) hspec_cpt hspec_sub
  have hcfc_tendsto :
      Tendsto (fun N : ℕ => cfc (fun z => (P N).eval z) T) atTop (𝓝 (cfc h T)) :=
    tendsto_cfc_fun hunif (Eventually.of_forall fun N => (P N).continuous.continuousOn)
  have hcfc_poly : ∀ N : ℕ, cfc (fun z => (P N).eval z) T =
      ∑ r ∈ Finset.range N,
        chebyshevContourCoeff (q : ℕ∞) h r •
          Polynomial.aeval T (Polynomial.serreChebyshev ℂ (q : ℕ∞) r) := by
    intro N
    rw [cfc_polynomial (P N) T hT_norm]
    dsimp only [P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, Polynomial.aeval_C]
    ext f u; simp [Algebra.algebraMap_eq_smul_one]
  have hser_tendsto : Tendsto (fun N : ℕ => ∑ r ∈ Finset.range N,
      chebyshevContourCoeff (q : ℕ∞) h r •
        Polynomial.aeval T (Polynomial.serreChebyshev ℂ (q : ℕ∞) r))
      atTop (𝓝 (spectralChebyshevOp Γ hReg h)) :=
    (hasSum_spectralChebyshevOp hReg hq hρ hh).tendsto_sum_nat
  have hcfc_tendsto' : Tendsto (fun N : ℕ => ∑ r ∈ Finset.range N,
      chebyshevContourCoeff (q : ℕ∞) h r •
        Polynomial.aeval T (Polynomial.serreChebyshev ℂ (q : ℕ∞) r))
      atTop (𝓝 (cfc h T)) :=
    hcfc_tendsto.congr hcfc_poly
  exact tendsto_nhds_unique hcfc_tendsto' hser_tendsto

/-- Operator-norm `HasSum` of the Cauchy–Chebyshev polynomial series to
`cfc h (q ^ (-1 / 2) • adjOp Γ hReg)` for $h$ holomorphic on $\Omega(\rho)$ ($\rho > q^{1/2}$). -/
theorem hasSum_cfc_scaledAdjOp {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) :
    HasSum
      (fun r : ℕ => chebyshevContourCoeff (q : ℕ∞) h r •
        Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg)
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) r))
      (cfc h (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg)) := by
  rw [cfc_eq_spectralChebyshevOp hReg hq hρ hh]
  exact hasSum_spectralChebyshevOp hReg hq hρ hh

/-- Operator-norm `HasSum` expansion of `cfc h (q ^ (-1 / 2) • adjOp Γ hReg)` in terms of
non-backtracking operators `nbwOp Γ hReg r` (`r ≥ 0`). -/
theorem hasSum_cfc_nbwOp {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) :
    HasSum
      (fun r : ℕ =>
        ((q : ℂ) ^ (-(r : ℂ) / 2) * chebyshevContourCoeff (q : ℕ∞) h r) •
          nbwOp Γ hReg r)
      (cfc h (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg)) := by
  refine (hasSum_cfc_scaledAdjOp hReg hq hρ hh).congr_fun fun r => ?_
  rw [aeval_scaledAdjOp_serreChebyshev_eq_smul_nbwOp hReg hq r, smul_smul, mul_comm]

/-- Operator-norm `HasSum` form of **Theorem A / Theorem 4.2 (`kernel`, eq.
`\eqref{eq:functionalcalculus}`)**: for a $(q + 1)$-regular Serre graph $\Gamma$ ($q \ge 1$) and
$h$ holomorphic on $\Omega(\rho)$ with $\rho > q^{1/2}$, the tail series
$\sum_{r=1}^{\infty} q^{-r/2} a_{r, q}(h) A_r$ converges in operator norm to
`cfc h (q ^ (-1 / 2) • adjOp Γ hReg) - (∫ x, h x ∂kestenMcKayMeasure q) • 1`. -/
theorem hasSum_cfc_eq_integral_add_tsum {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) :
    HasSum
      (fun r : ℕ =>
        ((q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
          chebyshevContourCoeff (q : ℕ∞) h (r + 1)) • nbwOp Γ hReg (r + 1))
      (cfc h (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg) -
        (∫ x : ℝ, h x ∂kestenMcKayMeasure (q : ℝ)) • 1) := by
  have hq_half_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hq) (by norm_num)
  have hρ_gt1 : 1 < ρ := hq_half_ge1.trans_lt hρ
  have hsum := hasSum_cfc_nbwOp hReg hq hρ hh
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero, zero_div, Complex.cpow_zero,
    one_mul, nbwOp_zero, chebyshevContourCoeff_zero_eq_integral_kestenMcKayMeasure hq hρ_gt1 hh]
    at hshift
  simpa only [add_comm 1] using hshift

/-- **Theorem A / Theorem 4.2 (`kernel`, eq. `\eqref{eq:functionalcalculus}`)**: for a
$(q + 1)$-regular Serre graph $\Gamma$ ($q \ge 1$) and $h$ holomorphic on $\Omega(\rho)$ with
$\rho > q^{1/2}$,
$$h(q^{-1/2} A) = \left(\int_{\mathbb{R}} h(x)\,d\mu_q(x)\right) I +
  \sum_{r=1}^{\infty} q^{-r/2} a_{r, q}(h) A_r,$$
stated directly for Mathlib's continuous functional calculus `cfc`. -/
theorem cfc_eq_integral_add_tsum {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) :
    cfc h (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg) =
      (∫ x : ℝ, h x ∂kestenMcKayMeasure (q : ℝ)) • 1 +
        ∑' r : ℕ,
          ((q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
            chebyshevContourCoeff (q : ℕ∞) h (r + 1)) • nbwOp Γ hReg (r + 1) := by
  rw [cfc_eq_spectralChebyshevOp hReg hq hρ hh]
  exact spectralChebyshevOp_eq_integral_add_tsum hReg hq hρ hh

/-- **Theorem A / Theorem 4.2 (`kernel`)**, interval-integral coefficient form for `cfc` with
the $(1 + q^{-1})^{-1}$ prefactor for $r \ge 1$. -/
theorem cfc_eq_integral_add_tsum_intervalIntegral {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {ρ : ℝ}
    (hρ : (q : ℝ) ^ (1 / 2 : ℝ) < ρ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ)) :
    cfc h (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • adjOp Γ hReg) =
      (∫ x : ℝ, h x ∂kestenMcKayMeasure (q : ℝ)) • 1 +
        ∑' r : ℕ,
          ((q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
            ((1 + (q : ℂ)⁻¹)⁻¹ *
              ∫ x in (-2 : ℝ)..2,
                h x * (Polynomial.serreChebyshev ℂ (q : ℕ∞) (r + 1)).eval (x : ℂ) *
                  (kestenMcKayPDFReal (q : ℝ) x : ℂ))) •
            nbwOp Γ hReg (r + 1) := by
  have hq_half_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hq) (by norm_num)
  have hρ_gt1 : 1 < ρ := hq_half_ge1.trans_lt hρ
  rw [cfc_eq_integral_add_tsum hReg hq hρ hh]
  congr 1
  refine tsum_congr fun r => ?_
  rw [chebyshevContourCoeff_eq_inv_mul_intervalIntegral hq hρ_gt1 hh (by omega : 1 ≤ r + 1)]

end FunctionalCalculus

end Papers.arxiv_2406_17505

