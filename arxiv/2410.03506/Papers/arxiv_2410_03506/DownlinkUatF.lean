module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa S. Abbas, Zahra Mobini, Hien Quoc
   Ngo, Michail Matthaiou, "Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource
   Allocation", arXiv:2410.03506 (v1), https://arxiv.org/abs/2410.03506v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03506.DownlinkPowerUatF
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stochastic Multicast UatF Derivation and Coherent Gain (Proposition 1)

This module formalizes the stochastic Proposition 1 multicast Use-and-Then-
Forget (UatF) derivation for `arXiv:2410.03506v1` (`Globecom.tex`, Equation (11)) on `CFMIMOOutcome`
and re-exports the outcome-level signal definitions, Equation (7) per-AP transmit power theorems,
and Equation (10) unicast UatF derivation from `DownlinkPowerUatF.lean`:

1. **Coherent multicast desired signal expectation**:
   $\mathbb{E}[\mathrm{DS}_{m,k}] = \sqrt{p_{\mathrm{dl}}} L \sum_{n \in \mathcal{N}}
   \bar{a}_{n,m} \sqrt{\bar{\eta}_{n,m}} \sqrt{\xi_{n,m,k} \zeta_{n,m}}$ and its cross-correlation
   sum expansion over all $t \in \mathcal{K}_m$ sharing pilot $\boldsymbol{\varphi}_m$.
2. **Multicast effective noise moments**: $L^2$ integrability, zero mean, uncorrelatedness with
   the multicast symbol $\bar{q}_m$, and exact second moment matching the Equation (11) denominator.
3. **Recovery of `multicastSINRCoherent` and `Subsingleton` coincidence**: exact recovery of
   `multicastSINRCoherent` and its spectral efficiency, and coincidence with `multicastSINR` /
   `multicastSE` when $|\mathcal{K}_m| = 1$ (`[Subsingleton (K m)]`).
4. **Concrete `cfMIMOStandardMeasure` `Fin 2` witness**: satisfies the Equation (7) per-AP power
   constraint and proves `multicastSINR < sinr_eff`, `sinr_eff = multicastSINRCoherent`,
   `sinr_eff = 4 * multicastSINR`, and strict spectral-efficiency improvement.
-/

public section

namespace Papers.arxiv_2410_03506

open scoped BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### Proposition 1, Equation (11): Multicast UatF & Coherent Gain -/

section MulticastUatF

variable {N U M : Type*} {K : M → Type*} [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
  {L τ : ℕ} [DecidableEq U] [DecidableEq M]
  (μ_q : U → Measure ℂ) (μ_qmc : M → Measure ℂ) (μ_w : U → Measure ℂ)
  (μ_wmc : (Σ m : M, K m) → Measure ℂ) [∀ u, IsProbabilityMeasure (μ_q u)]
  [∀ m, IsProbabilityMeasure (μ_qmc m)] [∀ u, IsProbabilityMeasure (μ_w u)]
  [∀ mk, IsProbabilityMeasure (μ_wmc mk)]
  (p_dl p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
  (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
  (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)

private lemma multicastSelfBilinear_moments
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp_ul : 0 ≤ p_ul)
    (hlam : ∀ n m k, 0 ≤ lam_mc n m k) (n : N) (m : M) (k : K m) :
    MemLp (fun ω : CFMIMOOutcome N U M K L τ ↦
        vecTransposeMul (outcomeMulticastChannel lam_mc ω n m k)
          (fun l ↦ star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l))) 2
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) ∧
    ∫ ω : CFMIMOOutcome N U M K L τ, vecTransposeMul (outcomeMulticastChannel lam_mc ω n m k)
        (fun l ↦ star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l))
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) =
      ((L : ℝ) * Real.sqrt (multicastUserEstVar (τ : ℝ) p_ul (lam_mc n m) k *
        multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m)) : ℂ) ∧
    ∫ ω : CFMIMOOutcome N U M K L τ, Complex.normSq
        (vecTransposeMul (outcomeMulticastChannel lam_mc ω n m k)
          (fun l ↦ star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l)) -
          ((L : ℝ) * Real.sqrt (multicastUserEstVar (τ : ℝ) p_ul (lam_mc n m) k *
            multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m)) : ℂ))
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) =
      (L : ℝ) * lam_mc n m k * multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m) := by
  classical
  let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
  let Z : CFMIMOOutcome N U M K L τ → ℂ := fun ω ↦
    vecTransposeMul (outcomeMulticastChannel lam_mc ω n m k)
      (fun l ↦ star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l))
  let ξ := multicastUserEstVar (τ : ℝ) p_ul (lam_mc n m) k
  let ζ := multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m)
  have htp : 0 ≤ (τ : ℝ) * p_ul := mul_nonneg (Nat.cast_nonneg τ) hp_ul
  have hT := hasLaw_outcomeMulticastChannel_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc
    lam_mc n m k (hlam n m k)
  have hX := hasLaw_outcomeMulticastGroupChannelEst_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
    p_ul β lam_mc φ φ_mc h_orth hp_ul n m (hlam n m)
  have hmem : MemLp Z 2 P := memLp_vecTransposeMul_of_hasLaw_properComplexGaussian hX hT
  let S : ℝ := ∑ t : K m, lam_mc n m t
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun t _ ↦ hlam n m t
  by_cases hS : S = 0
  · have hlam_k : lam_mc n m k = 0 :=
      le_antisymm (hS ▸ Finset.single_le_sum (fun t _ ↦ hlam n m t) (Finset.mem_univ k))
        (hlam n m k)
    have hZ0 (ω : CFMIMOOutcome N U M K L τ) : Z ω = 0 := by
      simp [Z, vecTransposeMul_def, outcomeMulticastChannel_def, hlam_k]
    have hξ0 : ξ = 0 := by simp [ξ, multicastUserEstVar_def, hlam_k]
    refine ⟨hmem, ?_, ?_⟩
    · change ∫ ω, Z ω ∂P = ((L : ℝ) * Real.sqrt (ξ * ζ) : ℂ)
      simp_rw [hZ0, hξ0]
      simp
    · change ∫ ω, Complex.normSq (Z ω - ((L : ℝ) * Real.sqrt (ξ * ζ) : ℂ)) ∂P =
        (L : ℝ) * lam_mc n m k * ζ
      simp_rw [hZ0, hξ0, hlam_k]
      simp
  · let α : ℝ := lam_mc n m k / S
    have hζ_nn : 0 ≤ ζ := multicastGroupEstVar_nonneg (τ : ℝ) p_ul (lam_mc n m) htp hS_nn
    have hres_nn : 0 ≤ lam_mc n m k - ξ :=
      sub_nonneg.mpr (multicastUserEstVar_le (τ : ℝ) p_ul (lam_mc n m) k htp (hlam n m))
    have hE := hasLaw_outcomeMulticastEstResidual_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
      p_ul β lam_mc φ φ_mc h_orth hp_ul n m (hlam n m) k
    have hXE := (indepFun_multicastEstResidual_multicastGroupChannelEst (L := L) μ_q μ_qmc
      μ_w μ_wmc p_ul β lam_mc φ φ_mc h_orth hp_ul hlam n m k).symm
    have hcoll (ω : CFMIMOOutcome N U M K L τ) (l : Fin L) :
        outcomeMulticastUserChannelEst p_ul β lam_mc φ φ_mc ω n m k l =
          (α : ℂ) * outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l := by
      rw [outcomeMulticastUserChannelEst_def, multicastUserChannelEst_apply,
        outcomeMulticastGroupChannelEst_def, multicastGroupChannelEst_apply, ← mul_assoc]
      congr 1; rw [← Complex.ofReal_mul]; congr 1
      have hp := multicastUserChannelEst_proportional (τ : ℝ) p_ul (lam_mc n m) k
      dsimp only [α, S]
      rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hS, mul_comm _ S]
      exact hp.symm
    have hZ_eq : Z = fun ω ↦
        vecTransposeMul
          (fun l ↦ (α : ℂ) * outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l +
            (outcomeMulticastChannel lam_mc ω n m k l -
              outcomeMulticastUserChannelEst p_ul β lam_mc φ φ_mc ω n m k l))
          (fun l ↦ star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l)) := by
      ext ω; simp only [Z]; congr 1; ext l; rw [hcoll ω l]; ring
    have hmul := multicastUserEstVar_mul_groupEstVar (τ : ℝ) p_ul (lam_mc n m) k htp
    have hsqrt_eq : Real.sqrt (ξ * ζ) = α * ζ := by
      have h_sq : ξ * ζ = (α * ζ) ^ 2 := by
        calc
          ξ * ζ = (ξ * S ^ 2) * ζ / S ^ 2 := by field_simp [hS]
          _ = ((lam_mc n m k) ^ 2 * ζ) * ζ / S ^ 2 := by rw [hmul]
          _ = (α * ζ) ^ 2 := by dsimp only [α]; ring
      rw [h_sq, Real.sqrt_sq (mul_nonneg (div_nonneg (hlam n m k) hS_nn) hζ_nn)]
    have hα2_eq : α ^ 2 * ζ = ξ := by
      calc
        α ^ 2 * ζ = ((lam_mc n m k) ^ 2 * ζ) / S ^ 2 := by dsimp only [α]; ring
        _ = (ξ * S ^ 2) / S ^ 2 := by rw [hmul]
        _ = ξ := by field_simp [hS]
    refine ⟨hmem, ?_, ?_⟩
    · change ∫ ω, Z ω ∂P = ((L : ℝ) * Real.sqrt (ξ * ζ) : ℂ)
      rw [hZ_eq, hsqrt_eq, ← Complex.ofReal_mul, show (L : ℝ) * (α * ζ) = α * (L : ℝ) * ζ by ring]
      simpa only [Complex.ofReal_mul] using integral_vecTransposeMul_add_eq hζ_nn hX hE hXE α
    · change ∫ ω, Complex.normSq (Z ω - ((L : ℝ) * Real.sqrt (ξ * ζ) : ℂ)) ∂P =
        (L : ℝ) * lam_mc n m k * ζ
      rw [hZ_eq, hsqrt_eq, ← Complex.ofReal_mul, show (L : ℝ) * (α * ζ) = α * (L : ℝ) * ζ by ring]
      have hvar := integral_normSq_vecTransposeMul_add_sub_eq hζ_nn hres_nn hX hE hXE α
      simp only [← Complex.ofReal_mul] at hvar
      rw [hvar, hα2_eq]; ring

/-- Expectation of the multicast desired beamforming gain under shared-pilot group estimation:
$\mathbb{E}[\mathrm{DS}_{m,k}] = \sqrt{p_{\mathrm{dl}}} L \sum_{n \in \mathcal{N}}
\bar{a}_{n,m} \sqrt{\bar{\eta}_{n,m}} \sqrt{\xi_{n,m,k} \zeta_{n,m}}$. -/
theorem integral_outcomeMulticastDesiredGain_eq_cfMIMOProbMeasure
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp_ul : 0 ≤ p_ul)
    (hlam : ∀ n m' k', 0 ≤ lam_mc n m' k') (m : M) (k : K m) :
    ∫ ω, outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω m k
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) =
      ((Real.sqrt p_dl * (L : ℝ) *
        ∑ n : N, a_mc n m * Real.sqrt (η_mc n m) *
          Real.sqrt (multicastUserEstVar (τ : ℝ) p_ul (lam_mc n m) k *
            multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m)) : ℝ) : ℂ) := by
  let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
  have hpkg (n : N) := multicastSelfBilinear_moments (L := L) μ_q μ_qmc μ_w μ_wmc
    p_ul β lam_mc φ φ_mc h_orth hp_ul hlam n m k
  simp_rw [outcomeMulticastDesiredGain_def]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun n _ ↦ ((hpkg n).1.integrable one_le_two).const_mul _]
  have hterm (n : N) :
      ∫ ω, (a_mc n m * Real.sqrt (η_mc n m) : ℂ) *
          vecTransposeMul (outcomeMulticastChannel lam_mc ω n m k)
            (fun l ↦ star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l)) ∂P =
        ((a_mc n m * Real.sqrt (η_mc n m) * ((L : ℝ) *
          Real.sqrt (multicastUserEstVar (τ : ℝ) p_ul (lam_mc n m) k *
            multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m))) : ℝ) : ℂ) := by
    rw [integral_const_mul, (hpkg n).2.1]
    simp only [Complex.ofReal_mul]
  dsimp only [P] at hterm
  simp_rw [hterm, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Coherent cross-correlation sum expansion of $\mathbb{E}[\mathrm{DS}_{m,k}]$ across all
group members $t \in \mathcal{K}_m$ sharing pilot $\boldsymbol{\varphi}_m$ (Equation (11) retains
only the $t = k$ term $\xi_{n,m,k}$). -/
theorem integral_outcomeMulticastDesiredGain_eq_sum_cfMIMOProbMeasure
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp_ul : 0 ≤ p_ul)
    (hlam : ∀ n m' k', 0 ≤ lam_mc n m' k') (m : M) (k : K m) :
    ∫ ω, outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω m k
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) =
      ((Real.sqrt p_dl * (L : ℝ) *
        ∑ n : N, a_mc n m * Real.sqrt (η_mc n m) *
          ∑ t : K m, ((τ : ℝ) * p_ul * lam_mc n m k * lam_mc n m t /
            ((τ : ℝ) * p_ul * (∑ s : K m, lam_mc n m s) + 1)) : ℝ) : ℂ) := by
  rw [integral_outcomeMulticastDesiredGain_eq_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
    p_dl p_ul β lam_mc φ φ_mc a_mc η_mc h_orth hp_ul hlam m k]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  have hgain := multicastCoherentMeanGain_eq_sum 1 (τ : ℝ) p_ul (lam_mc n m) k
    (mul_nonneg (Nat.cast_nonneg τ) hp_ul) (hlam n m k) (Finset.sum_nonneg fun s _ ↦ hlam n m s)
  simp only [one_mul] at hgain
  rw [hgain]

private lemma multicastSelfTerm_pkg
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp_dl : 0 ≤ p_dl) (hp_ul : 0 ≤ p_ul)
    (hlam : ∀ n m' k', 0 ≤ lam_mc n m' k') (hη_mc : ∀ n m', 0 ≤ η_mc n m')
    (m : M) (k : K m) :
    MemLp (fun ω : CFMIMOOutcome N U M K L τ ↦
        outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω m k -
          ∫ ω', outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω' m k
            ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc)) 2
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) ∧
    (∃ g : ChannelNoiseSpace N U M K L τ → ℂ, Measurable g ∧
      ∀ ω, outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω m k -
        ∫ ω', outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω' m k
          ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) = g ω.1) ∧
    ∫ ω : CFMIMOOutcome N U M K L τ,
        (outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω m k -
          ∫ ω', outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω' m k
            ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc))
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) = 0 ∧
    ∫ ω : CFMIMOOutcome N U M K L τ, Complex.normSq
        (outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω m k -
          ∫ ω', outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω' m k
            ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc))
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) =
      p_dl * ∑ n : N, (a_mc n m) ^ 2 * η_mc n m *
        ((L : ℝ) * lam_mc n m k * multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m)) := by
  let c (n : N) : ℝ := Real.sqrt p_dl * (a_mc n m * Real.sqrt (η_mc n m))
  let μ (n : N) : ℝ := (L : ℝ) * Real.sqrt (multicastUserEstVar (τ : ℝ) p_ul (lam_mc n m) k *
    multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m))
  let f (n : N) (d : (U → Fin L → ℂ) × ((Σ m : M, K m) → Fin L → ℂ) ×
      Matrix (Fin L) (Fin τ) ℂ) : ℂ :=
    (c n : ℂ) * (vecTransposeMul (apMulticastChannel lam_mc n m k d)
      (fun l ↦ star (apMulticastGroupChannelEst p_ul β lam_mc φ φ_mc n m d l)) - (μ n : ℂ))
  have hf_meas (n : N) : Measurable (f n) :=
    measurable_const.mul ((measurable_apVecTransposeMul
      (measurable_apMulticastChannel (U := U) lam_mc n m k)
      (measurable_apMulticastGroupChannelEst p_ul β lam_mc φ φ_mc n m)).sub measurable_const)
  have hpt (n : N) : (fun ω : CFMIMOOutcome N U M K L τ ↦ f n (apChannelData n ω)) =
      fun ω ↦ (c n : ℂ) * (vecTransposeMul (outcomeMulticastChannel lam_mc ω n m k)
        (fun l ↦ star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l)) -
        (μ n : ℂ)) := by
    ext ω; simp only [f, apMulticastChannel_apChannelData,
      apMulticastGroupChannelEst_apChannelData]
  have hf_mom (n : N) := by
    have hsb := multicastSelfBilinear_moments (L := L) μ_q μ_qmc μ_w μ_wmc
      p_ul β lam_mc φ φ_mc h_orth hp_ul hlam n m k
    have hcs := centered_scale_moments (μ := μ n) hsb.1
      (by simpa only [← Complex.ofReal_mul] using hsb.2.1)
      (by simpa only [← Complex.ofReal_mul] using hsb.2.2) (c n)
    have hpt' (ω : CFMIMOOutcome N U M K L τ) := congrFun (hpt n) ω
    simp_rw [← hpt'] at hcs
    exact hcs
  have hsum_pkg := apChannelSum_package hf_meas (fun n ↦ (hf_mom n).1) (fun n ↦ (hf_mom n).2.1)
    (fun n ↦ (c n) ^ 2 *
      ((L : ℝ) * lam_mc n m k * multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m)))
    (fun n ↦ (hf_mom n).2.2)
  have hA_eq :
      (fun ω : CFMIMOOutcome N U M K L τ ↦
        outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω m k -
          ∫ ω', outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω' m k
            ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc)) =
      fun ω ↦ ∑ n : N, f n (apChannelData n ω) := by
    ext ω; dsimp only [f]
    simp_rw [apMulticastChannel_apChannelData, apMulticastGroupChannelEst_apChannelData, mul_sub]
    rw [Finset.sum_sub_distrib,
      integral_outcomeMulticastDesiredGain_eq_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
        p_dl p_ul β lam_mc φ φ_mc a_mc η_mc h_orth hp_ul hlam m k,
      outcomeMulticastDesiredGain_def]
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by
        dsimp only [c]; simp only [Complex.ofReal_mul]; ring
    · dsimp only [c, μ]; simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
      congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hA_pt (ω : CFMIMOOutcome N U M K L τ) :
      outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω m k -
        ∫ ω', outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω' m k
          ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) =
      ∑ n : N, f n (apChannelData n ω) :=
    congrFun hA_eq ω
  simp_rw [hA_pt]
  refine ⟨hsum_pkg.1, hsum_pkg.2.1, hsum_pkg.2.2.1, ?_⟩
  rw [hsum_pkg.2.2.2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [c]; rw [real_coeff_sq hp_dl (hη_mc n m)]; ring

/-- Proposition 1, Equation (11) multicast UatF effective-noise moments:
`outcomeMulticastEffNoise` lies in $L^2$, has zero mean, is uncorrelated with the multicast
symbol $\bar{q}_m$, and has second moment equal to the UatF interference-plus-noise variance. -/
theorem outcomeMulticastEffNoise_moments_cfMIMOProbMeasure
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp_dl : 0 ≤ p_dl) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u, 0 ≤ β n u) (hlam : ∀ n m' k', 0 ≤ lam_mc n m' k')
    (hη : ∀ n u, 0 ≤ η n u) (hη_mc : ∀ n m', 0 ≤ η_mc n m')
    (hq : ∀ u, IsZeroMeanUnitVar (μ_q u)) (hq_mc : ∀ m', IsZeroMeanUnitVar (μ_qmc m'))
    (m : M) (k : K m) (hw_mc : IsZeroMeanUnitVar (μ_wmc ⟨m, k⟩)) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    MemLp (fun ω ↦ outcomeMulticastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω m k)
      2 P ∧
    ∫ ω, outcomeMulticastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω m k ∂P = 0 ∧
    ∫ ω, outcomeMulticastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω m k *
        star (outcomeMulticastSymbol ω m) ∂P = 0 ∧
    ∫ ω, Complex.normSq
        (outcomeMulticastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω m k) ∂P =
      p_dl * (L : ℝ) * ∑ m' : M, ∑ n : N,
        (a_mc n m') ^ 2 * η_mc n m' * lam_mc n m k *
          multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m') +
      p_dl * (L : ℝ) * ∑ u : U, ∑ n : N,
        (a n u) ^ 2 * η n u * lam_mc n m k * unicastEstVar (τ : ℝ) p_ul (β n u) + 1 := by
  intro P
  have htp : 0 ≤ (τ : ℝ) * p_ul := mul_nonneg (Nat.cast_nonneg τ) hp_ul
  let A : Option (M ⊕ U) → CFMIMOOutcome N U M K L τ → ℂ
    | none => fun _ ↦ 1
    | some (.inl m') => if m' = m then
        fun ω ↦ outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω m k -
          ∫ ω', outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω' m k ∂P
      else
        fun ω ↦ (Real.sqrt p_dl : ℂ) * ∑ n : N, (a_mc n m' * Real.sqrt (η_mc n m') : ℂ) *
          vecTransposeMul (outcomeMulticastChannel lam_mc ω n m k)
            (fun l ↦ star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m' l))
    | some (.inr u) =>
        fun ω ↦ (Real.sqrt p_dl : ℂ) * ∑ n : N, (a n u * Real.sqrt (η n u) : ℂ) *
          vecTransposeMul (outcomeMulticastChannel lam_mc ω n m k)
            (fun l ↦ star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l))
  let s : Option (M ⊕ U) → CFMIMOOutcome N U M K L τ → ℂ := fun i ω ↦
    Option.elim i (outcomeMulticastNoise ω m k)
      (Sum.elim (outcomeMulticastSymbol ω) (outcomeUnicastSymbol ω))
  have h_eq (ω : CFMIMOOutcome N U M K L τ) :
      outcomeMulticastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω m k =
        ∑ i : Option (M ⊕ U), A i ω * s i ω := by
    rw [outcomeMulticastEffNoise_def, outcomeMulticastReceivedSignal_def,
      multicastReceivedSignal_decomp, Fintype.sum_option, Fintype.sum_sum_type,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
    have h_self : A (some (.inl m)) ω * s (some (.inl m)) ω =
        (Real.sqrt p_dl : ℂ) *
          (∑ n : N, (a_mc n m * Real.sqrt (η_mc n m) : ℂ) *
            vecTransposeMul (outcomeMulticastChannel lam_mc ω n m k)
              (fun l ↦ star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l)) *
            outcomeMulticastSymbol ω m) -
          (∫ ω', outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω' m k ∂P) *
            outcomeMulticastSymbol ω m := by
      dsimp only [A, s]
      simp only [Option.elim_some, Sum.elim_inl, ↓reduceIte, sub_mul,
        outcomeMulticastDesiredGain_def, mul_assoc, Finset.sum_mul]
    have h_mc :
        (∑ m' ∈ Finset.univ.erase m, A (some (.inl m')) ω * s (some (.inl m')) ω) =
        (Real.sqrt p_dl : ℂ) *
          (∑ m' ∈ Finset.univ.erase m, ∑ n : N, (a_mc n m' * Real.sqrt (η_mc n m') : ℂ) *
            vecTransposeMul (outcomeMulticastChannel lam_mc ω n m k)
              (fun l ↦ star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m' l)) *
            outcomeMulticastSymbol ω m') := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' hm' ↦ ?_
      dsimp only [A, s]
      simp only [Option.elim_some, Sum.elim_inl, Finset.ne_of_mem_erase hm', ↓reduceIte,
        mul_assoc, Finset.sum_mul]
    have h_uc :
        (∑ u : U, A (some (.inr u)) ω * s (some (.inr u)) ω) =
        (Real.sqrt p_dl : ℂ) *
          (∑ u : U, ∑ n : N, (a n u * Real.sqrt (η n u) : ℂ) *
            vecTransposeMul (outcomeMulticastChannel lam_mc ω n m k)
              (fun l ↦ star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l)) *
            outcomeUnicastSymbol ω u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [A, s]
      simp only [Option.elim_some, Sum.elim_inr, mul_assoc, Finset.sum_mul]
    rw [h_self, h_mc, h_uc]; dsimp only [A, s]; simp only [Option.elim_none]; ring
  have hself := multicastSelfTerm_pkg (L := L) μ_q μ_qmc μ_w μ_wmc p_dl p_ul β lam_mc φ φ_mc
    a_mc η_mc h_orth hp_dl hp_ul hlam hη_mc m k
  have hcross (m' : M) (hm' : m' ≠ m) := indepChannelBilinearSum_pkg
    (μ_q := μ_q) (μ_qmc := μ_qmc) (μ_w := μ_w) (μ_wmc := μ_wmc)
    p_dl hp_dl (fun n ↦ a_mc n m') (fun n ↦ η_mc n m')
    (fun n ↦ multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m')) (fun n ↦ lam_mc n m k)
    (fun n ↦ hη_mc n m')
    (fun n ↦ multicastGroupEstVar_nonneg (τ : ℝ) p_ul (lam_mc n m') htp
      (Finset.sum_nonneg fun t _ ↦ hlam n m' t))
    (fun n ↦ hlam n m k)
    (X := fun n ω ↦ outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m')
    (Y := fun n ω ↦ outcomeMulticastChannel lam_mc ω n m k)
    (apX := fun n ↦ apMulticastGroupChannelEst p_ul β lam_mc φ φ_mc n m')
    (apY := fun n ↦ apMulticastChannel lam_mc n m k)
    (fun n ↦ measurable_apMulticastGroupChannelEst p_ul β lam_mc φ φ_mc n m')
    (fun n ↦ measurable_apMulticastChannel (U := U) lam_mc n m k)
    (fun n ω ↦ apMulticastGroupChannelEst_apChannelData p_ul β lam_mc φ φ_mc n m' ω)
    (fun n ω ↦ apMulticastChannel_apChannelData lam_mc n m k ω)
    (fun n ↦ hasLaw_outcomeMulticastGroupChannelEst_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w
      μ_wmc p_ul β lam_mc φ φ_mc h_orth hp_ul n m' (hlam n m'))
    (fun n ↦ hasLaw_outcomeMulticastChannel_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc
      lam_mc n m k (hlam n m k))
    (fun n ↦ (indepFun_multicastChannel_multicastGroupChannelEst_ne μ_q μ_qmc μ_w μ_wmc
      p_ul β lam_mc φ φ_mc h_orth n hm' k).symm)
  have huc (u : U) := indepChannelBilinearSum_pkg
    (μ_q := μ_q) (μ_qmc := μ_qmc) (μ_w := μ_w) (μ_wmc := μ_wmc)
    p_dl hp_dl (fun n ↦ a n u) (fun n ↦ η n u)
    (fun n ↦ unicastEstVar (τ : ℝ) p_ul (β n u)) (fun n ↦ lam_mc n m k)
    (fun n ↦ hη n u)
    (fun n ↦ unicastEstVar_nonneg (τ : ℝ) p_ul (β n u) htp (hβ n u))
    (fun n ↦ hlam n m k)
    (X := fun n ω ↦ outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u)
    (Y := fun n ω ↦ outcomeMulticastChannel lam_mc ω n m k)
    (apX := fun n ↦ apUnicastChannelEst p_ul β lam_mc φ φ_mc n u)
    (apY := fun n ↦ apMulticastChannel lam_mc n m k)
    (fun n ↦ measurable_apUnicastChannelEst p_ul β lam_mc φ φ_mc n u)
    (fun n ↦ measurable_apMulticastChannel (U := U) lam_mc n m k)
    (fun n ω ↦ apUnicastChannelEst_apChannelData p_ul β lam_mc φ φ_mc n u ω)
    (fun n ω ↦ apMulticastChannel_apChannelData lam_mc n m k ω)
    (fun n ↦ hasLaw_outcomeUnicastChannelEst_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
      p_ul β lam_mc φ φ_mc h_orth hp_ul n u (hβ n u))
    (fun n ↦ hasLaw_outcomeMulticastChannel_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc
      lam_mc n m k (hlam n m k))
    (fun n ↦ (indepFun_multicastChannel_unicastChannelEst μ_q μ_qmc μ_w μ_wmc
      p_ul β lam_mc φ φ_mc h_orth n m k u).symm)
  have hA_mem : ∀ i : Option (M ⊕ U), MemLp (A i) 2 P := by
    rintro (_ | (m' | u))
    · exact memLp_const 1
    · by_cases hm' : m' = m
      · subst hm'; simpa only [A, ↓reduceIte] using hself.1
      · simpa only [A, hm', ↓reduceIte] using (hcross m' hm').1
    · exact (huc u).1
  have hA_fst : ∀ i : Option (M ⊕ U),
      ∃ f : ChannelNoiseSpace N U M K L τ → ℂ, Measurable f ∧ ∀ ω, A i ω = f ω.1 := by
    rintro (_ | (m' | u))
    · exact ⟨fun _ ↦ 1, measurable_const, fun _ ↦ rfl⟩
    · by_cases hm' : m' = m
      · subst hm'; simpa only [A, ↓reduceIte] using hself.2.1
      · simpa only [A, hm', ↓reduceIte] using (hcross m' hm').2.1
    · exact (huc u).2.1
  have hs_snd : ∀ i : Option (M ⊕ U),
      ∃ g : DataNoiseSpace U M K → ℂ, Measurable g ∧ ∀ ω, s i ω = g ω.2 := by
    rintro (_ | (m' | u))
    · exact ⟨fun d ↦ d.2.2.2 ⟨m, k⟩,
        (measurable_pi_apply (⟨m, k⟩ : Σ m : M, K m)).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd)),
        fun ω ↦ by dsimp only [s]; simp only [Option.elim_none, outcomeMulticastNoise_apply]⟩
    · exact ⟨fun d ↦ d.2.1 m',
        (measurable_pi_apply m').comp (measurable_fst.comp measurable_snd),
        fun ω ↦ by
          dsimp only [s]; simp only [Option.elim_some, Sum.elim_inl, outcomeMulticastSymbol_apply]⟩
    · exact ⟨fun d ↦ d.1 u, (measurable_pi_apply u).comp measurable_fst,
        fun ω ↦ by
          dsimp only [s]; simp only [Option.elim_some, Sum.elim_inr, outcomeUnicastSymbol_apply]⟩
  have hs_mem : ∀ i : Option (M ⊕ U), MemLp (s i) 2 P :=
    Option.rec (moments_outcomeMulticastNoise μ_q μ_qmc μ_w μ_wmc m k hw_mc).1
      (Sum.rec (fun m' ↦ (moments_outcomeMulticastSymbol μ_q μ_qmc μ_w μ_wmc m' (hq_mc m')).1)
        (fun u ↦ (moments_outcomeUnicastSymbol μ_q μ_qmc μ_w μ_wmc u (hq u)).1))
  have hs_mean : ∀ i : Option (M ⊕ U), ∫ ω, s i ω ∂P = 0 :=
    Option.rec (moments_outcomeMulticastNoise μ_q μ_qmc μ_w μ_wmc m k hw_mc).2.1
      (Sum.rec (fun m' ↦ (moments_outcomeMulticastSymbol μ_q μ_qmc μ_w μ_wmc m' (hq_mc m')).2.1)
        (fun u ↦ (moments_outcomeUnicastSymbol μ_q μ_qmc μ_w μ_wmc u (hq u)).2.1))
  have hs_normSq : ∀ i : Option (M ⊕ U), ∫ ω, Complex.normSq (s i ω) ∂P = 1 :=
    Option.rec (moments_outcomeMulticastNoise μ_q μ_qmc μ_w μ_wmc m k hw_mc).2.2
      (Sum.rec (fun m' ↦ (moments_outcomeMulticastSymbol μ_q μ_qmc μ_w μ_wmc m' (hq_mc m')).2.2)
        (fun u ↦ (moments_outcomeUnicastSymbol μ_q μ_qmc μ_w μ_wmc u (hq u)).2.2))
  have hpkg := integral_dataSymbolSum_package hA_mem hA_fst
    (iIndepFun_multicastDataAndNoise_cfMIMOProbMeasure μ_q μ_qmc μ_w μ_wmc m k)
    hs_mem hs_snd hs_mean hs_normSq
  have h_fun :
      (fun ω ↦ outcomeMulticastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω m k) =
      fun ω ↦ ∑ i : Option (M ⊕ U), A i ω * s i ω := funext h_eq
  have hA_self : A (some (.inl m)) = fun ω ↦
      outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω m k -
        ∫ ω', outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω' m k ∂P := by
    ext ω; dsimp only [A]; simp only [↓reduceIte]
  refine ⟨h_fun ▸ hpkg.1, h_fun ▸ hpkg.2.1, ?_, ?_⟩
  · rw [show (fun ω ↦ outcomeMulticastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω m k *
        star (outcomeMulticastSymbol ω m)) =
      fun ω ↦ (∑ i : Option (M ⊕ U), A i ω * s i ω) * star (s (some (.inl m)) ω) by
        ext ω; rw [h_eq ω]; dsimp only [s]; simp only [Option.elim_some, Sum.elim_inl]]
    rw [hpkg.2.2.2 (some (.inl m)), hA_self, hself.2.2.1]
  · simp_rw [h_eq]
    rw [hpkg.2.2.1, Fintype.sum_option, Fintype.sum_sum_type,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
    have hnone : ∫ ω, Complex.normSq (A none ω) ∂P = 1 := by
      simp [A, integral_const, probReal_univ]
    have hself_var : ∫ ω, Complex.normSq (A (some (.inl m)) ω) ∂P =
        p_dl * ∑ n : N, ((a_mc n m) ^ 2 * η_mc n m * lam_mc n m k *
          multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m)) * (L : ℝ) := by
      rw [hA_self, hself.2.2.2]
      congr 1; exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hcross_var :
        (∑ m' ∈ Finset.univ.erase m, ∫ ω, Complex.normSq (A (some (.inl m')) ω) ∂P) =
        p_dl * ∑ m' ∈ Finset.univ.erase m, ∑ n : N,
          ((a_mc n m') ^ 2 * η_mc n m' * lam_mc n m k *
            multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m')) * (L : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' hm' ↦ ?_
      have hm'_ne : m' ≠ m := Finset.ne_of_mem_erase hm'
      have hA_c : A (some (.inl m')) = fun ω ↦ (Real.sqrt p_dl : ℂ) * ∑ n : N,
          (a_mc n m' * Real.sqrt (η_mc n m') : ℂ) *
            vecTransposeMul (outcomeMulticastChannel lam_mc ω n m k)
              (fun l ↦ star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m' l)) :=
        by ext ω; dsimp only [A]; simp only [hm'_ne, ↓reduceIte]
      rw [hA_c, (hcross m' hm'_ne).2.2]
      congr 1; exact Finset.sum_congr rfl fun n _ ↦ by ring
    have huc_var :
        (∑ u : U, ∫ ω, Complex.normSq (A (some (.inr u)) ω) ∂P) =
        p_dl * ∑ u : U, ∑ n : N,
          ((a n u) ^ 2 * η n u * lam_mc n m k * unicastEstVar (τ : ℝ) p_ul (β n u)) * (L : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [(huc u).2.2]
      congr 1; exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hnone, hself_var, hcross_var, huc_var, add_comm 1]
    exact sum_erase_mul_L_combine p_dl (L : ℝ)
      (fun n ↦ (a_mc n m) ^ 2 * η_mc n m * lam_mc n m k *
        multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m))
      (fun m' n ↦ (a_mc n m') ^ 2 * η_mc n m' * lam_mc n m k *
        multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m'))
      (fun u n ↦ (a n u) ^ 2 * η n u * lam_mc n m k * unicastEstVar (τ : ℝ) p_ul (β n u))
      m (fun _ ↦ rfl)

/-- Under `IsBinaryAssociation`, the second moment of `outcomeMulticastEffNoise` equals the exact
denominator of `multicastSINR` / `multicastSINRCoherent` (Equation (11)). -/
theorem integral_normSq_outcomeMulticastEffNoise_eq_denom_cfMIMOProbMeasure
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (h_bin : IsBinaryAssociation a a_mc)
    (hp_dl : 0 ≤ p_dl) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u, 0 ≤ β n u) (hlam : ∀ n m' k', 0 ≤ lam_mc n m' k')
    (hη : ∀ n u, 0 ≤ η n u) (hη_mc : ∀ n m', 0 ≤ η_mc n m')
    (hq : ∀ u, IsZeroMeanUnitVar (μ_q u)) (hq_mc : ∀ m', IsZeroMeanUnitVar (μ_qmc m'))
    (m : M) (k : K m) (hw_mc : IsZeroMeanUnitVar (μ_wmc ⟨m, k⟩)) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    ∫ ω, Complex.normSq
        (outcomeMulticastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω m k) ∂P =
      p_dl * (L : ℝ) * ∑ m' : M, ∑ n : N,
        a_mc n m' * η_mc n m' * lam_mc n m k *
          multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m') +
      p_dl * (L : ℝ) * ∑ u : U, ∑ n : N,
        a n u * η n u * lam_mc n m k * unicastEstVar (τ : ℝ) p_ul (β n u) + 1 := by
  dsimp only
  have hm := outcomeMulticastEffNoise_moments_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
    p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc h_orth hp_dl hp_ul hβ hlam hη hη_mc hq hq_mc m k
    hw_mc
  rw [hm.2.2.2]
  simp_rw [isBinaryAssociation_sq_unicast h_bin, isBinaryAssociation_sq_multicast h_bin]

/-- Exact stochastic recovery of `multicastSINRCoherent` from the squared magnitude of the shared-
pilot coherent mean gain $\mathbb{E}[\mathrm{DS}_{m,k}]$ over the second moment of
`outcomeMulticastEffNoise`. -/
theorem multicastSINRCoherent_eq_stochasticUatF_cfMIMOProbMeasure
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (h_bin : IsBinaryAssociation a a_mc)
    (hp_dl : 0 ≤ p_dl) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u, 0 ≤ β n u) (hlam : ∀ n m' k', 0 ≤ lam_mc n m' k')
    (hη : ∀ n u, 0 ≤ η n u) (hη_mc : ∀ n m', 0 ≤ η_mc n m')
    (hq : ∀ u, IsZeroMeanUnitVar (μ_q u)) (hq_mc : ∀ m', IsZeroMeanUnitVar (μ_qmc m'))
    (m : M) (k : K m) (hw_mc : IsZeroMeanUnitVar (μ_wmc ⟨m, k⟩)) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    Complex.normSq
        (∫ ω, outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω m k ∂P) /
      ∫ ω, Complex.normSq
        (outcomeMulticastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω m k) ∂P =
      multicastSINRCoherent p_dl (L : ℝ) a a_mc η η_mc lam_mc
        (fun n u ↦ unicastEstVar (τ : ℝ) p_ul (β n u))
        (fun n m' k' ↦ multicastUserEstVar (τ : ℝ) p_ul (lam_mc n m') k')
        (fun n m' ↦ multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m')) m k := by
  dsimp only
  rw [integral_outcomeMulticastDesiredGain_eq_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
      p_dl p_ul β lam_mc φ φ_mc a_mc η_mc h_orth hp_ul hlam m k,
    Complex.normSq_ofReal, ← sq,
    integral_normSq_outcomeMulticastEffNoise_eq_denom_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w
      μ_wmc p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc h_orth h_bin hp_dl hp_ul hβ hlam hη hη_mc
      hq hq_mc m k hw_mc,
    multicastSINRCoherent_def]

/-- Exact stochastic recovery of the coherent multicast spectral efficiency from the UatF effective
SINR. -/
theorem multicastSECoherent_eq_stochasticUatF_cfMIMOProbMeasure (T : ℝ)
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (h_bin : IsBinaryAssociation a a_mc)
    (hp_dl : 0 ≤ p_dl) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u, 0 ≤ β n u) (hlam : ∀ n m' k', 0 ≤ lam_mc n m' k')
    (hη : ∀ n u, 0 ≤ η n u) (hη_mc : ∀ n m', 0 ≤ η_mc n m')
    (hq : ∀ u, IsZeroMeanUnitVar (μ_q u)) (hq_mc : ∀ m', IsZeroMeanUnitVar (μ_qmc m'))
    (m : M) (k : K m) (hw_mc : IsZeroMeanUnitVar (μ_wmc ⟨m, k⟩)) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    spectralEfficiency T (τ : ℝ)
        (Complex.normSq
            (∫ ω, outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω m k ∂P) /
          ∫ ω, Complex.normSq
            (outcomeMulticastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω m k) ∂P) =
      spectralEfficiency T (τ : ℝ)
        (multicastSINRCoherent p_dl (L : ℝ) a a_mc η η_mc lam_mc
          (fun n u ↦ unicastEstVar (τ : ℝ) p_ul (β n u))
          (fun n m' k' ↦ multicastUserEstVar (τ : ℝ) p_ul (lam_mc n m') k')
          (fun n m' ↦ multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m')) m k) := by
  dsimp only
  rw [multicastSINRCoherent_eq_stochasticUatF_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
    p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc h_orth h_bin hp_dl hp_ul hβ hlam hη hη_mc
    hq hq_mc m k hw_mc]

/-- When a multicast group has a single user ($|\mathcal{K}_m| = 1$, modeled by
`[Subsingleton (K m)]`), the stochastic UatF effective SINR coincides with `multicastSINR`
(Equation (11)). -/
theorem multicastSINR_eq_stochasticUatF_of_subsingleton
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (h_bin : IsBinaryAssociation a a_mc)
    (hp_dl : 0 ≤ p_dl) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u, 0 ≤ β n u) (hlam : ∀ n m' k', 0 ≤ lam_mc n m' k')
    (hη : ∀ n u, 0 ≤ η n u) (hη_mc : ∀ n m', 0 ≤ η_mc n m')
    (hq : ∀ u, IsZeroMeanUnitVar (μ_q u)) (hq_mc : ∀ m', IsZeroMeanUnitVar (μ_qmc m'))
    (m : M) [Subsingleton (K m)] (k : K m) (hw_mc : IsZeroMeanUnitVar (μ_wmc ⟨m, k⟩)) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    Complex.normSq
        (∫ ω, outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω m k ∂P) /
      ∫ ω, Complex.normSq
        (outcomeMulticastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω m k) ∂P =
      multicastSINR p_dl (L : ℝ) a a_mc η η_mc lam_mc
        (fun n u ↦ unicastEstVar (τ : ℝ) p_ul (β n u))
        (fun n m' k' ↦ multicastUserEstVar (τ : ℝ) p_ul (lam_mc n m') k')
        (fun n m' ↦ multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m')) m k := by
  dsimp only
  rw [multicastSINRCoherent_eq_stochasticUatF_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
    p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc h_orth h_bin hp_dl hp_ul hβ hlam hη hη_mc
    hq hq_mc m k hw_mc]
  exact multicastSINRCoherent_eq_multicastSINR_of_subsingleton (τ : ℝ) p_ul p_dl (L : ℝ)
    a a_mc η η_mc lam_mc
    (fun n u ↦ unicastEstVar (τ : ℝ) p_ul (β n u))
    (fun n m' k' ↦ multicastUserEstVar (τ : ℝ) p_ul (lam_mc n m') k')
    (fun n m' ↦ multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m'))
    k (mul_nonneg (Nat.cast_nonneg τ) hp_ul) (fun n ↦ hlam n m k)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- When $|\mathcal{K}_m| = 1$ (`[Subsingleton (K m)]`), the stochastic UatF spectral efficiency
coincides with `multicastSE` (Proposition 1). -/
theorem multicastSE_eq_stochasticUatF_of_subsingleton (T : ℝ)
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (h_bin : IsBinaryAssociation a a_mc)
    (hp_dl : 0 ≤ p_dl) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u, 0 ≤ β n u) (hlam : ∀ n m' k', 0 ≤ lam_mc n m' k')
    (hη : ∀ n u, 0 ≤ η n u) (hη_mc : ∀ n m', 0 ≤ η_mc n m')
    (hq : ∀ u, IsZeroMeanUnitVar (μ_q u)) (hq_mc : ∀ m', IsZeroMeanUnitVar (μ_qmc m'))
    (m : M) [Subsingleton (K m)] (k : K m) (hw_mc : IsZeroMeanUnitVar (μ_wmc ⟨m, k⟩)) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    spectralEfficiency T (τ : ℝ)
        (Complex.normSq
            (∫ ω, outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω m k ∂P) /
          ∫ ω, Complex.normSq
            (outcomeMulticastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω m k) ∂P) =
      multicastSE T (τ : ℝ) p_dl (L : ℝ) a a_mc η η_mc lam_mc
        (fun n u ↦ unicastEstVar (τ : ℝ) p_ul (β n u))
        (fun n m' k' ↦ multicastUserEstVar (τ : ℝ) p_ul (lam_mc n m') k')
        (fun n m' ↦ multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m')) m k := by
  dsimp only
  rw [multicastSE_def, multicastSINR_eq_stochasticUatF_of_subsingleton (L := L) μ_q μ_qmc μ_w
    μ_wmc p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc h_orth h_bin hp_dl hp_ul hβ hlam hη hη_mc
    hq hq_mc m k hw_mc]

end MulticastUatF

/-! ### Stochastic Two-User Multicast Witness under `cfMIMOStandardMeasure` -/

section StochasticWitness

/-- Concrete stochastic multi-user witness under `cfMIMOStandardMeasure` with `K 0 = Fin 2`,
feasible per-AP power budget (Equation (7)), orthonormal pilots (`τ = 2`), and positive powers
(`p_dl = 1`, `p_ul = 1 / 2`, `η = η_mc = 1 / 4`, `T = 4`): the stochastic UatF effective SINR
equals `multicastSINRCoherent`, strictly exceeds `multicastSINR` (`sinr_eff = 4 * multicastSINR`),
and yields strictly higher spectral efficiency than Equation (11). -/
theorem stochastic_multicast_uatf_gt_multicastSINR_witness :
    let K_fn : Fin 1 → Type := fun _ ↦ Fin 2
    let P := cfMIMOStandardMeasure (N := Fin 1) (U := Fin 1) (M := Fin 1) (K := K_fn) 1 2
    let φ : Fin 1 → Fin 2 → ℂ := stdUnicastPilot (by decide : 1 + 1 ≤ 2)
    let φ_mc : Fin 1 → Fin 2 → ℂ := stdMulticastPilot (by decide : 1 + 1 ≤ 2)
    let p_dl : ℝ := 1
    let p_ul : ℝ := 1 / 2
    let β : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let lam_mc : ∀ _n : Fin 1, ∀ m : Fin 1, K_fn m → ℝ := fun _ _ _ ↦ 1
    let a : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let a_mc : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let η : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 4
    let η_mc : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 4
    let γ : Fin 1 → Fin 1 → ℝ := fun n u ↦ unicastEstVar ((2 : ℕ) : ℝ) p_ul (β n u)
    let ξ : ∀ _n : Fin 1, ∀ m : Fin 1, K_fn m → ℝ :=
      fun n m k ↦ multicastUserEstVar ((2 : ℕ) : ℝ) p_ul (lam_mc n m) k
    let ζ : Fin 1 → Fin 1 → ℝ :=
      fun n m ↦ multicastGroupEstVar ((2 : ℕ) : ℝ) p_ul (lam_mc n m)
    let sinr_eff :=
      Complex.normSq
          (∫ ω, outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω 0 0 ∂P) /
        ∫ ω, Complex.normSq
          (outcomeMulticastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω 0 0) ∂P
    (∫ ω, ∑ l : Fin 1, Complex.normSq
        (outcomeAPTransmitSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω 0 l) ∂P ≤ p_dl) ∧
    sinr_eff = multicastSINRCoherent p_dl (1 : ℝ) a a_mc η η_mc lam_mc γ ξ ζ 0 0 ∧
    multicastSINR p_dl (1 : ℝ) a a_mc η η_mc lam_mc γ ξ ζ 0 0 < sinr_eff ∧
    sinr_eff = 4 * multicastSINR p_dl (1 : ℝ) a a_mc η η_mc lam_mc γ ξ ζ 0 0 ∧
    multicastSE 4 2 p_dl (1 : ℝ) a a_mc η η_mc lam_mc γ ξ ζ 0 0 <
      spectralEfficiency 4 2 sinr_eff := by
  intro K_fn P φ φ_mc p_dl p_ul β lam_mc a a_mc η η_mc γ ξ ζ sinr_eff
  have h_orth : IsOrthonormalPilotBook φ φ_mc := isOrthonormalPilotBook_std (by decide : 1 + 1 ≤ 2)
  have h_bin : IsBinaryAssociation a a_mc :=
    (isBinaryAssociation_iff a a_mc).mpr ⟨fun _ _ ↦ Or.inr rfl, fun _ _ ↦ Or.inr rfl⟩
  have h_std : IsZeroMeanUnitVar standardComplexGaussian1 :=
    standardComplexGaussian1_isZeroMeanUnitVar
  have hP : P = cfMIMOProbMeasure (N := Fin 1) (U := Fin 1) (M := Fin 1) (K := K_fn) 1 2
      (fun _ ↦ standardComplexGaussian1) (fun _ ↦ standardComplexGaussian1)
      (fun _ ↦ standardComplexGaussian1) (fun _ ↦ standardComplexGaussian1) :=
    cfMIMOStandardMeasure_def 1 2
  have h_sum1 : ∀ f : Fin 1 → ℝ, (∑ i : Fin 1, f i) = f 0 := fun f ↦ by
    simp
  have hγ0 : γ 0 0 = 1 / 2 := by
    simp only [γ, unicastEstVar_def, β, p_ul]
    norm_num
  have hξ0 : ξ 0 0 0 = 1 / 3 := by
    simp only [ξ, multicastUserEstVar_def, lam_mc, p_ul]
    norm_num
  have hζ0 : ζ 0 0 = 4 / 3 := by
    simp only [ζ, multicastGroupEstVar_def, lam_mc, p_ul]
    norm_num [Real.sqrt_one]
  have h_pow : ∫ ω, ∑ l : Fin 1, Complex.normSq
      (outcomeAPTransmitSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω 0 l) ∂P ≤ p_dl := by
    rw [hP, integral_normSq_outcomeAPTransmitSignal_le_iff_cfMIMOProbMeasure
      (fun _ ↦ standardComplexGaussian1) (fun _ ↦ standardComplexGaussian1)
      (fun _ ↦ standardComplexGaussian1) (fun _ ↦ standardComplexGaussian1)
      p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc h_orth (by norm_num) (by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (fun _ ↦ h_std) (fun _ ↦ h_std) 0]
    rw [apNormalizedPowerLHS_def, h_sum1, h_sum1, Nat.cast_one]
    change (1 : ℝ) * ((a 0 0) ^ 2 * η 0 0 * γ 0 0) +
      (1 : ℝ) * ((a_mc 0 0) ^ 2 * η_mc 0 0 * ζ 0 0) ≤ 1
    rw [hγ0, hζ0]
    dsimp only [a, a_mc, η, η_mc]
    norm_num
  have h_sinr_eq : sinr_eff = multicastSINRCoherent p_dl (1 : ℝ) a a_mc η η_mc lam_mc γ ξ ζ 0 0 :=
    by
    dsimp only [sinr_eff]
    rw [hP]
    simpa only [Nat.cast_one] using multicastSINRCoherent_eq_stochasticUatF_cfMIMOProbMeasure
      (L := 1) (fun _ ↦ standardComplexGaussian1) (fun _ ↦ standardComplexGaussian1)
      (fun _ ↦ standardComplexGaussian1) (fun _ ↦ standardComplexGaussian1)
      p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc h_orth h_bin (by norm_num) (by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (fun _ ↦ h_std) (fun _ ↦ h_std) 0 0 h_std
  have hsqrt14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt49 : Real.sqrt ((1 / 3 : ℝ) * (4 / 3)) = 2 / 3 := by
    rw [show (1 / 3 : ℝ) * (4 / 3) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h_val_orig : multicastSINR p_dl (1 : ℝ) a a_mc η η_mc lam_mc γ ξ ζ 0 0 = 2 / 105 := by
    simp only [multicastSINR_def, h_sum1, hγ0, hξ0, hζ0]
    dsimp only [p_dl, a, a_mc, η, η_mc, lam_mc]
    rw [Real.sqrt_one, hsqrt14]
    norm_num
  have h_val_coh :
      multicastSINRCoherent p_dl (1 : ℝ) a a_mc η η_mc lam_mc γ ξ ζ 0 0 = 8 / 105 := by
    simp only [multicastSINRCoherent_def, h_sum1, hγ0, hξ0, hζ0]
    dsimp only [p_dl, a, a_mc, η, η_mc, lam_mc]
    rw [Real.sqrt_one, hsqrt14, hsqrt49]
    norm_num
  have h_lt : multicastSINR p_dl (1 : ℝ) a a_mc η η_mc lam_mc γ ξ ζ 0 0 < sinr_eff := by
    rw [h_sinr_eq, h_val_orig, h_val_coh]
    norm_num
  have h_four : sinr_eff = 4 * multicastSINR p_dl (1 : ℝ) a a_mc η η_mc lam_mc γ ξ ζ 0 0 := by
    rw [h_sinr_eq, h_val_orig, h_val_coh]
    norm_num
  have h_se : multicastSE 4 2 p_dl (1 : ℝ) a a_mc η η_mc lam_mc γ ξ ζ 0 0 <
      spectralEfficiency 4 2 sinr_eff := by
    rw [multicastSE_def]
    exact spectralEfficiency_strictMono (by norm_num) (by norm_num)
      (by rw [h_val_orig]; norm_num) h_lt
  exact ⟨h_pow, h_sinr_eq, h_lt, h_four, h_se⟩

end StochasticWitness

end Papers.arxiv_2410_03506

end
