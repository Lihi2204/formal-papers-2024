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

public import Papers.arxiv_2410_03506.DownlinkSignals
public import Papers.arxiv_2410_03506.StochasticUatFMoments
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

/-!
# Outcome-Level Downlink Signals, Per-AP Transmit Power, and Unicast UatF

This module defines the outcome-level downlink signals on `CFMIMOOutcome` for `arXiv:2410.03506v1`
(`Globecom.tex`, Equations (6)–(10)) and formalizes:

1. **Outcome-level downlink random variables**: `outcomeAPTransmitSignal`,
   `outcomeUnicastReceivedSignal`, `outcomeMulticastReceivedSignal`,
   `outcomeUnicastDesiredGain`, `outcomeUnicastEffNoise`, `outcomeMulticastDesiredGain`, and
   `outcomeMulticastEffNoise`.
2. **Equation (7) stochastic per-AP transmit power**: exact expectation
   $\mathbb{E}[\|\boldsymbol{x}_n\|^2] = p_{\mathrm{dl}} \cdot
   \mathrm{apNormalizedPowerLHS}(L, a_n, \bar{a}_n, \eta_n, \bar{\eta}_n, \gamma_n, \zeta_n)$
   and budget equivalence $\mathbb{E}[\|\boldsymbol{x}_n\|^2] \le p_{\mathrm{dl}} \iff
   \mathrm{apNormalizedPowerLHS} \le 1$ when $p_{\mathrm{dl}} > 0$.
3. **Proposition 1 Unicast UatF derivation (Equation (10))**: exact mean of
   `outcomeUnicastDesiredGain`, $L^2$ integrability, zero mean, symbol-uncorrelatedness, and exact
   second moment of `outcomeUnicastEffNoise`, and recovery of `unicastSINR` and `unicastSE`.
-/

public section

namespace Papers.arxiv_2410_03506

open scoped BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory TauCeti.Probability

section OutcomeSignals

variable {N U M : Type*} {K : M → Type*} [Fintype U] [Fintype M] [∀ m, Fintype (K m)] {L τ : ℕ}

/-- Outcome-level MR-precoded downlink transmitted signal $\boldsymbol{x}_n(\omega) \in
\mathbb{C}^L$ at the $n$-th AP (Equation (6)). -/
noncomputable def outcomeAPTransmitSignal (p_dl p_ul : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) : Fin L → ℂ :=
  apTransmitSignal p_dl (a n) (a_mc n) (η n) (η_mc n)
    (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n)
    (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n)
    (outcomeUnicastSymbol ω) (outcomeMulticastSymbol ω)

lemma outcomeAPTransmitSignal_def (p_dl p_ul : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) :
    outcomeAPTransmitSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω n =
      apTransmitSignal p_dl (a n) (a_mc n) (η n) (η_mc n)
        (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n)
        (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n)
        (outcomeUnicastSymbol ω) (outcomeMulticastSymbol ω) := by rfl

/-- Outcome-level downlink received signal $r_u(\omega)$ at unicast user $u$ (Equation (8)). -/
noncomputable def outcomeUnicastReceivedSignal [Fintype N] (p_dl p_ul : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (ω : CFMIMOOutcome N U M K L τ) (u : U) : ℂ :=
  unicastReceivedSignal p_dl a a_mc η η_mc (outcomeUnicastChannel β ω)
    (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω)
    (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω)
    (outcomeUnicastSymbol ω) (outcomeMulticastSymbol ω) (outcomeUnicastNoise ω u) u

lemma outcomeUnicastReceivedSignal_def [Fintype N] (p_dl p_ul : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (ω : CFMIMOOutcome N U M K L τ) (u : U) :
    outcomeUnicastReceivedSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω u =
      unicastReceivedSignal p_dl a a_mc η η_mc (outcomeUnicastChannel β ω)
        (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω)
        (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω)
        (outcomeUnicastSymbol ω) (outcomeMulticastSymbol ω) (outcomeUnicastNoise ω u) u := by rfl

/-- Outcome-level downlink received signal $r_{m,k}(\omega)$ at multicast user $k \in \mathcal{K}_m$
(Equation (9)). -/
noncomputable def outcomeMulticastReceivedSignal [Fintype N] (p_dl p_ul : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (ω : CFMIMOOutcome N U M K L τ) (m : M) (k : K m) : ℂ :=
  multicastReceivedSignal p_dl a a_mc η η_mc (outcomeMulticastChannel lam_mc ω)
    (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω)
    (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω)
    (outcomeUnicastSymbol ω) (outcomeMulticastSymbol ω) (outcomeMulticastNoise ω m k) m k

lemma outcomeMulticastReceivedSignal_def [Fintype N] (p_dl p_ul : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (ω : CFMIMOOutcome N U M K L τ) (m : M) (k : K m) :
    outcomeMulticastReceivedSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω m k =
      multicastReceivedSignal p_dl a a_mc η η_mc (outcomeMulticastChannel lam_mc ω)
        (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω)
        (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω)
        (outcomeUnicastSymbol ω) (outcomeMulticastSymbol ω) (outcomeMulticastNoise ω m k) m k := by
  rfl

/-- Outcome-level instantaneous unicast desired beamforming gain
$\sqrt{p_{\mathrm{dl}}} \sum_{n \in \mathcal{N}} a_{n,u} \sqrt{\eta_{n,u}}
\mathbf{c}_{n,u}(\omega)^T \mathbf{\hat{c}}_{n,u}(\omega)^*$. -/
noncomputable def outcomeUnicastDesiredGain [Fintype N] (p_dl p_ul : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (a : N → U → ℝ) (η : N → U → ℝ) (ω : CFMIMOOutcome N U M K L τ) (u : U) : ℂ :=
  (Real.sqrt p_dl : ℂ) * ∑ n : N, (a n u * Real.sqrt (η n u) : ℂ) *
    vecTransposeMul (outcomeUnicastChannel β ω n u)
      (fun l ↦ star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l))

lemma outcomeUnicastDesiredGain_def [Fintype N] (p_dl p_ul : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (a : N → U → ℝ) (η : N → U → ℝ) (ω : CFMIMOOutcome N U M K L τ) (u : U) :
    outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω u =
      (Real.sqrt p_dl : ℂ) * ∑ n : N, (a n u * Real.sqrt (η n u) : ℂ) *
        vecTransposeMul (outcomeUnicastChannel β ω n u)
          (fun l ↦ star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l)) := by rfl

/-- Outcome-level UatF effective noise $w_u^{\mathrm{eff}}(\omega) = r_u(\omega) -
\mathbb{E}[\mathrm{DS}_u] q_u(\omega)$ at unicast user $u$. -/
noncomputable def outcomeUnicastEffNoise [Fintype N] (P : Measure (CFMIMOOutcome N U M K L τ))
    (p_dl p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ) (a : N → U → ℝ) (a_mc : N → M → ℝ)
    (η : N → U → ℝ) (η_mc : N → M → ℝ) (ω : CFMIMOOutcome N U M K L τ) (u : U) : ℂ :=
  outcomeUnicastReceivedSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω u -
    (∫ ω', outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω' u ∂P) *
      outcomeUnicastSymbol ω u

lemma outcomeUnicastEffNoise_def [Fintype N] (P : Measure (CFMIMOOutcome N U M K L τ))
    (p_dl p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ) (a : N → U → ℝ) (a_mc : N → M → ℝ)
    (η : N → U → ℝ) (η_mc : N → M → ℝ) (ω : CFMIMOOutcome N U M K L τ) (u : U) :
    outcomeUnicastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω u =
      outcomeUnicastReceivedSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω u -
        (∫ ω', outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω' u ∂P) *
          outcomeUnicastSymbol ω u := by rfl

/-- Outcome-level instantaneous multicast desired beamforming gain
$\sqrt{p_{\mathrm{dl}}} \sum_{n \in \mathcal{N}} \bar{a}_{n,m} \sqrt{\bar{\eta}_{n,m}}
\mathbf{t}_{n,m,k}(\omega)^T \mathbf{\hat{t}}_{n,m}(\omega)^*$. -/
noncomputable def outcomeMulticastDesiredGain [Fintype N] (p_dl p_ul : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (a_mc : N → M → ℝ) (η_mc : N → M → ℝ)
    (ω : CFMIMOOutcome N U M K L τ) (m : M) (k : K m) : ℂ :=
  (Real.sqrt p_dl : ℂ) * ∑ n : N, (a_mc n m * Real.sqrt (η_mc n m) : ℂ) *
    vecTransposeMul (outcomeMulticastChannel lam_mc ω n m k)
      (fun l ↦ star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l))

lemma outcomeMulticastDesiredGain_def [Fintype N] (p_dl p_ul : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (a_mc : N → M → ℝ) (η_mc : N → M → ℝ)
    (ω : CFMIMOOutcome N U M K L τ) (m : M) (k : K m) :
    outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω m k =
      (Real.sqrt p_dl : ℂ) * ∑ n : N, (a_mc n m * Real.sqrt (η_mc n m) : ℂ) *
        vecTransposeMul (outcomeMulticastChannel lam_mc ω n m k)
          (fun l ↦ star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l)) := by rfl

/-- Outcome-level UatF effective noise $w_{m,k}^{\mathrm{eff}}(\omega) = r_{m,k}(\omega) -
\mathbb{E}[\mathrm{DS}_{m,k}] \bar{q}_m(\omega)$ at multicast user $k \in \mathcal{K}_m$. -/
noncomputable def outcomeMulticastEffNoise [Fintype N] (P : Measure (CFMIMOOutcome N U M K L τ))
    (p_dl p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ) (a : N → U → ℝ) (a_mc : N → M → ℝ)
    (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (ω : CFMIMOOutcome N U M K L τ) (m : M) (k : K m) : ℂ :=
  outcomeMulticastReceivedSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω m k -
    (∫ ω', outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω' m k ∂P) *
      outcomeMulticastSymbol ω m

lemma outcomeMulticastEffNoise_def [Fintype N] (P : Measure (CFMIMOOutcome N U M K L τ))
    (p_dl p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ) (a : N → U → ℝ) (a_mc : N → M → ℝ)
    (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (ω : CFMIMOOutcome N U M K L τ) (m : M) (k : K m) :
    outcomeMulticastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω m k =
      outcomeMulticastReceivedSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω m k -
        (∫ ω', outcomeMulticastDesiredGain p_dl p_ul β lam_mc φ φ_mc a_mc η_mc ω' m k ∂P) *
          outcomeMulticastSymbol ω m := by rfl

end OutcomeSignals

section UatFInfrastructure

private def chanAPData {N U M : Type*} {K : M → Type*} {L τ : ℕ} (n : N)
    (c : ChannelNoiseSpace N U M K L τ) :
    (U → Fin L → ℂ) × ((Σ m : M, K m) → Fin L → ℂ) × Matrix (Fin L) (Fin τ) ℂ :=
  (fun u ↦ c.1 (n, u), fun mk ↦ c.2.1 ⟨mk.1, (n, mk.2)⟩, c.2.2 n)

private lemma measurable_chanAPData {N U M : Type*} {K : M → Type*} {L τ : ℕ} (n : N) :
    Measurable (chanAPData (N := N) (U := U) (M := M) (K := K) (L := L) (τ := τ) n) :=
  (Measurable.of_eval fun u ↦ (measurable_pi_apply (n, u)).comp measurable_fst).prodMk
    ((Measurable.of_eval fun mk : Σ m : M, K m ↦
      (measurable_pi_apply (⟨mk.1, (n, mk.2)⟩ : Σ m : M, N × K m)).comp
        (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)))

open scoped ComplexOrder in
private lemma integral_normSq_apply_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} {X : Ω → Fin L → ℂ} {v : ℝ} (hv : 0 ≤ v)
    (hX : HasLaw X (properComplexGaussianMeasure 0 ((v : ℂ) • 1)) P) (l : Fin L) :
    ∫ ω, Complex.normSq (X ω l) ∂P = v := by
  let A : Matrix (Fin L) (Fin L) ℂ := (Real.sqrt v : ℂ) • 1
  have hA : A * 1 * A.conjTranspose = (v : ℂ) • 1 := by
    simp [A, smul_smul, Real.mul_self_sqrt hv]
  have hpsd : ((v : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)).PosSemidef :=
    hA ▸ Matrix.PosSemidef.one.mul_mul_conjTranspose_same A
  have hm : AEStronglyMeasurable (fun z : Fin L → ℂ ↦ ‖z l‖ ^ 2) (Measure.map X P) :=
    ((continuous_norm.comp (continuous_apply l)).pow 2).aestronglyMeasurable
  simp_rw [Complex.normSq_eq_norm_sq]
  rw [← integral_map hX.aemeasurable hm, hX.map_eq]
  simpa using integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin L → ℂ) hpsd l

lemma measurable_apVecTransposeMul {α : Type*} [MeasurableSpace α] {L : ℕ}
    {g h : α → Fin L → ℂ} (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun x ↦ vecTransposeMul (g x) (fun l ↦ star (h x l))) := by
  simp_rw [vecTransposeMul_def]
  exact Finset.measurable_sum Finset.univ fun l _ ↦
    ((measurable_pi_apply l).comp hg).mul
      (continuous_star.measurable.comp ((measurable_pi_apply l).comp hh))

lemma real_coeff_sq {p a η : ℝ} (hp : 0 ≤ p) (hη : 0 ≤ η) :
    (Real.sqrt p * (a * Real.sqrt η)) ^ 2 = p * a ^ 2 * η := by
  rw [mul_pow, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hη]
  ring

lemma centered_scale_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℂ} {μ v : ℝ}
    (hZ_mem : MemLp Z 2 P) (hZ_mean : ∫ ω, Z ω ∂P = (μ : ℂ))
    (hZ_var : ∫ ω, Complex.normSq (Z ω - (μ : ℂ)) ∂P = v) (c : ℝ) :
    MemLp (fun ω ↦ (c : ℂ) * (Z ω - (μ : ℂ))) 2 P ∧
    ∫ ω, (c : ℂ) * (Z ω - (μ : ℂ)) ∂P = 0 ∧
    ∫ ω, Complex.normSq ((c : ℂ) * (Z ω - (μ : ℂ))) ∂P = c ^ 2 * v := by
  have hsub : MemLp (fun ω ↦ Z ω - (μ : ℂ)) 2 P := hZ_mem.sub (memLp_const _)
  refine ⟨hsub.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, integral_sub (hZ_mem.integrable one_le_two) (integrable_const _),
      hZ_mean, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  · simp_rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, integral_const_mul, hZ_var]

private lemma indep_scale_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℂ} {v : ℝ}
    (hZ_mem : MemLp Z 2 P) (hZ_mean : ∫ ω, Z ω ∂P = 0)
    (hZ_var : ∫ ω, Complex.normSq (Z ω) ∂P = v) (c : ℝ) :
    MemLp (fun ω ↦ (c : ℂ) * Z ω) 2 P ∧
    ∫ ω, (c : ℂ) * Z ω ∂P = 0 ∧
    ∫ ω, Complex.normSq ((c : ℂ) * Z ω) ∂P = c ^ 2 * v := by
  simpa using centered_scale_moments (μ := 0) hZ_mem
    (by rw [Complex.ofReal_zero]; exact hZ_mean)
    (by simp only [Complex.ofReal_zero, sub_zero]; exact hZ_var) c

lemma apChannelSum_package {N U M : Type*} {K : M → Type*}
    [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)] {L τ : ℕ}
    {μ_q : U → Measure ℂ} {μ_qmc : M → Measure ℂ} {μ_w : U → Measure ℂ}
    {μ_wmc : (Σ m : M, K m) → Measure ℂ} [∀ u, IsProbabilityMeasure (μ_q u)]
    [∀ m, IsProbabilityMeasure (μ_qmc m)] [∀ u, IsProbabilityMeasure (μ_w u)]
    [∀ mk, IsProbabilityMeasure (μ_wmc mk)]
    {f : N → ((U → Fin L → ℂ) × ((Σ m : M, K m) → Fin L → ℂ) ×
      Matrix (Fin L) (Fin τ) ℂ) → ℂ}
    (hf_meas : ∀ n, Measurable (f n))
    (hf_mem : ∀ n, MemLp (fun ω : CFMIMOOutcome N U M K L τ ↦ f n (apChannelData n ω)) 2
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc))
    (hf_mean : ∀ n, ∫ ω : CFMIMOOutcome N U M K L τ, f n (apChannelData n ω)
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) = 0)
    (v : N → ℝ)
    (hf_var : ∀ n, ∫ ω : CFMIMOOutcome N U M K L τ, Complex.normSq (f n (apChannelData n ω))
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) = v n) :
    MemLp (fun ω : CFMIMOOutcome N U M K L τ ↦ ∑ n : N, f n (apChannelData n ω)) 2
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) ∧
    (∃ g : ChannelNoiseSpace N U M K L τ → ℂ, Measurable g ∧
      ∀ ω, (∑ n : N, f n (apChannelData n ω)) = g ω.1) ∧
    ∫ ω : CFMIMOOutcome N U M K L τ, (∑ n : N, f n (apChannelData n ω))
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) = 0 ∧
    ∫ ω : CFMIMOOutcome N U M K L τ, Complex.normSq (∑ n : N, f n (apChannelData n ω))
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) = ∑ n : N, v n := by
  let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
  have hind : ∀ n₁ n₂ : N, n₁ ≠ n₂ →
      (fun ω : CFMIMOOutcome N U M K L τ ↦ f n₁ (apChannelData n₁ ω)) ⟂ᵢ[P]
        (fun ω ↦ f n₂ (apChannelData n₂ ω)) :=
    fun n₁ n₂ hn ↦ (indepFun_apChannelData_of_ne hn).comp (hf_meas n₁) (hf_meas n₂)
  obtain ⟨hmem, hmean, hvar⟩ := integral_normSq_apSum_eq_sum hf_mem hf_mean hind
  refine ⟨hmem, ⟨fun c ↦ ∑ n : N, f n (chanAPData n c),
    Finset.measurable_sum Finset.univ fun n _ ↦ (hf_meas n).comp (measurable_chanAPData n),
    fun ω ↦ Finset.sum_congr rfl fun n _ ↦ congrArg (f n) (by
      rw [apChannelData_def]; dsimp only [chanAPData]
      exact Prod.ext (funext fun u ↦ outcomeUnicastFading_apply ω n u)
        (Prod.ext (funext fun mk ↦ outcomeMulticastFading_apply ω mk.1 n mk.2)
          (outcomePilotNoise_apply ω n)))⟩,
    hmean, ?_⟩
  rw [hvar]
  exact Finset.sum_congr rfl fun n _ ↦ hf_var n

lemma indepChannelBilinearSum_pkg {N U M : Type*} {K : M → Type*}
    [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)] {L τ : ℕ}
    {μ_q : U → Measure ℂ} {μ_qmc : M → Measure ℂ} {μ_w : U → Measure ℂ}
    {μ_wmc : (Σ m : M, K m) → Measure ℂ} [∀ u, IsProbabilityMeasure (μ_q u)]
    [∀ m, IsProbabilityMeasure (μ_qmc m)] [∀ u, IsProbabilityMeasure (μ_w u)]
    [∀ mk, IsProbabilityMeasure (μ_wmc mk)]
    (p_dl : ℝ) (hp_dl : 0 ≤ p_dl) (c η v w : N → ℝ)
    (hη : ∀ n, 0 ≤ η n) (hv : ∀ n, 0 ≤ v n) (hw : ∀ n, 0 ≤ w n)
    {X Y : N → CFMIMOOutcome N U M K L τ → Fin L → ℂ}
    {apX apY : N → ((U → Fin L → ℂ) × ((Σ m : M, K m) → Fin L → ℂ) ×
      Matrix (Fin L) (Fin τ) ℂ) → Fin L → ℂ}
    (hapX_meas : ∀ n, Measurable (apX n)) (hapY_meas : ∀ n, Measurable (apY n))
    (hapX_eq : ∀ n ω, apX n (apChannelData n ω) = X n ω)
    (hapY_eq : ∀ n ω, apY n (apChannelData n ω) = Y n ω)
    (hX : ∀ n, HasLaw (X n) (properComplexGaussianMeasure 0 ((v n : ℂ) • 1))
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc))
    (hY : ∀ n, HasLaw (Y n) (properComplexGaussianMeasure 0 ((w n : ℂ) • 1))
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc))
    (hXY : ∀ n, (X n) ⟂ᵢ[cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc] (Y n)) :
    MemLp (fun ω : CFMIMOOutcome N U M K L τ ↦ (Real.sqrt p_dl : ℂ) *
        ∑ n : N, (c n * Real.sqrt (η n) : ℂ) *
          vecTransposeMul (Y n ω) (fun l ↦ star (X n ω l))) 2
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) ∧
    (∃ g : ChannelNoiseSpace N U M K L τ → ℂ, Measurable g ∧
      ∀ ω, (Real.sqrt p_dl : ℂ) * ∑ n : N, (c n * Real.sqrt (η n) : ℂ) *
        vecTransposeMul (Y n ω) (fun l ↦ star (X n ω l)) = g ω.1) ∧
    ∫ ω : CFMIMOOutcome N U M K L τ, Complex.normSq ((Real.sqrt p_dl : ℂ) *
        ∑ n : N, (c n * Real.sqrt (η n) : ℂ) *
          vecTransposeMul (Y n ω) (fun l ↦ star (X n ω l)))
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) =
      p_dl * ∑ n : N, (c n) ^ 2 * η n * ((L : ℝ) * w n * v n) := by
  let coeff (n : N) : ℝ := Real.sqrt p_dl * (c n * Real.sqrt (η n))
  let f (n : N) (d : (U → Fin L → ℂ) × ((Σ m : M, K m) → Fin L → ℂ) ×
      Matrix (Fin L) (Fin τ) ℂ) : ℂ :=
    (coeff n : ℂ) * vecTransposeMul (apY n d) (fun l ↦ star (apX n d l))
  have hf_meas (n : N) : Measurable (f n) :=
    measurable_const.mul (measurable_apVecTransposeMul (hapY_meas n) (hapX_meas n))
  have hpt (n : N) : (fun ω : CFMIMOOutcome N U M K L τ ↦ f n (apChannelData n ω)) =
      fun ω ↦ (coeff n : ℂ) * vecTransposeMul (Y n ω) (fun l ↦ star (X n ω l)) := by
    ext ω; simp only [f, hapX_eq, hapY_eq]
  have hf_mom (n : N) := by
    have hcs := indep_scale_moments
      (memLp_vecTransposeMul_of_hasLaw_properComplexGaussian (hX n) (hY n))
      (integral_vecTransposeMul_indep_eq_zero (hv n) (hX n) (hY n) (hXY n))
      (integral_normSq_vecTransposeMul_indep_eq (hv n) (hw n) (hX n) (hY n) (hXY n)) (coeff n)
    have hpt' (ω : CFMIMOOutcome N U M K L τ) := congrFun (hpt n) ω
    simp_rw [← hpt'] at hcs
    exact hcs
  have hsum := apChannelSum_package hf_meas (fun n ↦ (hf_mom n).1) (fun n ↦ (hf_mom n).2.1)
    (fun n ↦ (coeff n) ^ 2 * ((L : ℝ) * w n * v n)) (fun n ↦ (hf_mom n).2.2)
  have hA_eq :
      (fun ω : CFMIMOOutcome N U M K L τ ↦ (Real.sqrt p_dl : ℂ) *
        ∑ n : N, (c n * Real.sqrt (η n) : ℂ) *
          vecTransposeMul (Y n ω) (fun l ↦ star (X n ω l))) =
      fun ω ↦ ∑ n : N, f n (apChannelData n ω) := by
    ext ω; dsimp only [f]; simp_rw [hapX_eq, hapY_eq]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ by
      dsimp only [coeff]; simp only [Complex.ofReal_mul]; ring
  have hA_pt (ω : CFMIMOOutcome N U M K L τ) :
      (Real.sqrt p_dl : ℂ) * ∑ n : N, (c n * Real.sqrt (η n) : ℂ) *
        vecTransposeMul (Y n ω) (fun l ↦ star (X n ω l)) =
      ∑ n : N, f n (apChannelData n ω) :=
    congrFun hA_eq ω
  simp_rw [hA_pt]
  refine ⟨hsum.1, hsum.2.1, ?_⟩
  rw [hsum.2.2.2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ by
    dsimp only [coeff]; rw [real_coeff_sq hp_dl (hη n)]; ring

lemma sum_erase_mul_L_combine {N ι₁ ι₂ : Type*} [Fintype N] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] (p_dl L : ℝ) (w_self : N → ℝ) (w₁ : ι₁ → N → ℝ) (w₂ : ι₂ → N → ℝ)
    (i : ι₁) (hi : ∀ n, w₁ i n = w_self n) :
    p_dl * ∑ n : N, w_self n * L +
      p_dl * ∑ j ∈ Finset.univ.erase i, ∑ n : N, w₁ j n * L +
      p_dl * ∑ k : ι₂, ∑ n : N, w₂ k n * L + 1 =
      p_dl * L * ∑ j : ι₁, ∑ n : N, w₁ j n +
      p_dl * L * ∑ k : ι₂, ∑ n : N, w₂ k n + 1 := by
  have h1 :
      p_dl * ∑ n : N, w_self n * L + p_dl * ∑ j ∈ Finset.univ.erase i, ∑ n : N, w₁ j n * L =
        p_dl * L * ∑ j : ι₁, ∑ n : N, w₁ j n := by
    simp_rw [← hi]
    rw [← mul_add,
      Finset.add_sum_erase Finset.univ (fun j ↦ ∑ n : N, w₁ j n * L) (Finset.mem_univ i),
      mul_assoc]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have h2 :
      p_dl * ∑ k : ι₂, ∑ n : N, w₂ k n * L = p_dl * L * ∑ k : ι₂, ∑ n : N, w₂ k n := by
    rw [mul_assoc]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  linarith

end UatFInfrastructure

/-! ### Equation (7): Stochastic Per-AP Transmit Power -/

section PerAPTransmitPower

variable {N U M : Type*} {K : M → Type*} [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
  {L τ : ℕ} [DecidableEq U] [DecidableEq M]
  (μ_q : U → Measure ℂ) (μ_qmc : M → Measure ℂ) (μ_w : U → Measure ℂ)
  (μ_wmc : (Σ m : M, K m) → Measure ℂ) [∀ u, IsProbabilityMeasure (μ_q u)]
  [∀ m, IsProbabilityMeasure (μ_qmc m)] [∀ u, IsProbabilityMeasure (μ_w u)]
  [∀ mk, IsProbabilityMeasure (μ_wmc mk)]
  (p_dl p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
  (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
  (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)

private lemma apTransmitPower_antenna_basic
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u, 0 ≤ β n u) (hlam : ∀ n m k, 0 ≤ lam_mc n m k)
    (hq : ∀ u, IsZeroMeanUnitVar (μ_q u)) (hq_mc : ∀ m, IsZeroMeanUnitVar (μ_qmc m))
    (n : N) (l : Fin L) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    MemLp (fun ω ↦ outcomeAPTransmitSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω n l) 2 P ∧
    ∫ ω, outcomeAPTransmitSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω n l ∂P = 0 ∧
    ∫ ω, Complex.normSq
        (outcomeAPTransmitSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω n l) ∂P =
      ∑ u : U, (Real.sqrt p_dl * (a n u * Real.sqrt (η n u))) ^ 2 *
          unicastEstVar (τ : ℝ) p_ul (β n u) +
      ∑ m : M, (Real.sqrt p_dl * (a_mc n m * Real.sqrt (η_mc n m))) ^ 2 *
          multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m) := by
  intro P
  let A : U ⊕ M → CFMIMOOutcome N U M K L τ → ℂ
    | .inl u => fun ω ↦ ((Real.sqrt p_dl * (a n u * Real.sqrt (η n u)) : ℝ) : ℂ) *
        star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l)
    | .inr m => fun ω ↦ ((Real.sqrt p_dl * (a_mc n m * Real.sqrt (η_mc n m)) : ℝ) : ℂ) *
        star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l)
  let s : U ⊕ M → CFMIMOOutcome N U M K L τ → ℂ :=
    fun i ω ↦ Sum.elim (outcomeUnicastSymbol ω) (outcomeMulticastSymbol ω) i
  have h_eq (ω : CFMIMOOutcome N U M K L τ) :
      outcomeAPTransmitSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω n l =
        ∑ i : U ⊕ M, A i ω * s i ω := by
    rw [Fintype.sum_sum_type, outcomeAPTransmitSignal_def, apTransmitSignal_apply,
      Finset.mul_sum, Finset.mul_sum]
    dsimp only [A, s, Sum.elim_inl, Sum.elim_inr]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by simp only [Complex.ofReal_mul]; ring
  have hA_mem : ∀ i : U ⊕ M, MemLp (A i) 2 P := by
    rintro (u | m)
    · have hlaw := hasLaw_outcomeUnicastChannelEst_cfMIMOProbMeasure (L := L)
        μ_q μ_qmc μ_w μ_wmc p_ul β lam_mc φ φ_mc h_orth hp_ul n u (hβ n u)
      exact (memLp_apply_of_hasLaw_properComplexGaussian hlaw l 2 (by simp)).star.const_mul _
    · have hlaw := hasLaw_outcomeMulticastGroupChannelEst_cfMIMOProbMeasure (L := L)
        μ_q μ_qmc μ_w μ_wmc p_ul β lam_mc φ φ_mc h_orth hp_ul n m (hlam n m)
      exact (memLp_apply_of_hasLaw_properComplexGaussian hlaw l 2 (by simp)).star.const_mul _
  let d₀ : DataNoiseSpace U M K := (fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0)
  have hA_fst : ∀ i : U ⊕ M,
      ∃ f : ChannelNoiseSpace N U M K L τ → ℂ, Measurable f ∧ ∀ ω, A i ω = f ω.1 := by
    rintro (u | m)
    · refine ⟨fun c ↦ ((Real.sqrt p_dl * (a n u * Real.sqrt (η n u)) : ℝ) : ℂ) *
        star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc (c, d₀) n u l), ?_, fun ω ↦ ?_⟩
      · exact measurable_const.mul (continuous_star.measurable.comp
          ((measurable_pi_apply l).comp
            ((measurable_outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc n u).comp
              (measurable_id.prodMk measurable_const))))
      · dsimp only [A]
        simp only [outcomeUnicastChannelEst_def, unicastChannelEst_apply,
          outcomeUnicastPilotProj_def, projectPilot_apply, outcomeReceivedPilot_def,
          receivedPilotMatrix_apply, outcomeUnicastChannel_def, unicastChannelVec_apply,
          outcomeMulticastChannel_def, multicastChannelVec_apply,
          outcomeUnicastFading_apply, outcomeMulticastFading_apply, outcomePilotNoise_apply]
    · refine ⟨fun c ↦ ((Real.sqrt p_dl * (a_mc n m * Real.sqrt (η_mc n m)) : ℝ) : ℂ) *
        star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc (c, d₀) n m l), ?_, fun ω ↦ ?_⟩
      · exact measurable_const.mul (continuous_star.measurable.comp
          ((measurable_pi_apply l).comp
            ((measurable_outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc n m).comp
              (measurable_id.prodMk measurable_const))))
      · dsimp only [A]
        simp only [outcomeMulticastGroupChannelEst_def, multicastGroupChannelEst_apply,
          outcomeMulticastPilotProj_def, projectPilot_apply, outcomeReceivedPilot_def,
          receivedPilotMatrix_apply, outcomeUnicastChannel_def, unicastChannelVec_apply,
          outcomeMulticastChannel_def, multicastChannelVec_apply,
          outcomeUnicastFading_apply, outcomeMulticastFading_apply, outcomePilotNoise_apply]
  have hs_snd : ∀ i : U ⊕ M,
      ∃ g : DataNoiseSpace U M K → ℂ, Measurable g ∧ ∀ ω, s i ω = g ω.2 := by
    rintro (u | m)
    · exact ⟨fun d ↦ d.1 u, (measurable_pi_apply u).comp measurable_fst,
        fun ω ↦ outcomeUnicastSymbol_apply ω u⟩
    · exact ⟨fun d ↦ d.2.1 m,
        (measurable_pi_apply m).comp (measurable_fst.comp measurable_snd),
        fun ω ↦ outcomeMulticastSymbol_apply ω m⟩
  have hs_mem : ∀ i : U ⊕ M, MemLp (s i) 2 P :=
    Sum.rec (fun u ↦ (moments_outcomeUnicastSymbol μ_q μ_qmc μ_w μ_wmc u (hq u)).1)
      (fun m ↦ (moments_outcomeMulticastSymbol μ_q μ_qmc μ_w μ_wmc m (hq_mc m)).1)
  have hs_mean : ∀ i : U ⊕ M, ∫ ω, s i ω ∂P = 0 :=
    Sum.rec (fun u ↦ (moments_outcomeUnicastSymbol μ_q μ_qmc μ_w μ_wmc u (hq u)).2.1)
      (fun m ↦ (moments_outcomeMulticastSymbol μ_q μ_qmc μ_w μ_wmc m (hq_mc m)).2.1)
  have hs_normSq : ∀ i : U ⊕ M, ∫ ω, Complex.normSq (s i ω) ∂P = 1 :=
    Sum.rec (fun u ↦ (moments_outcomeUnicastSymbol μ_q μ_qmc μ_w μ_wmc u (hq u)).2.2)
      (fun m ↦ (moments_outcomeMulticastSymbol μ_q μ_qmc μ_w μ_wmc m (hq_mc m)).2.2)
  have hpkg := integral_dataSymbolSum_package hA_mem hA_fst
    (iIndepFun_dataSymbols_cfMIMOProbMeasure μ_q μ_qmc μ_w μ_wmc) hs_mem hs_snd hs_mean hs_normSq
  have h_fun : (fun ω ↦ outcomeAPTransmitSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω n l) =
      fun ω ↦ ∑ i : U ⊕ M, A i ω * s i ω := funext h_eq
  have htp : 0 ≤ (τ : ℝ) * p_ul := mul_nonneg (Nat.cast_nonneg τ) hp_ul
  refine ⟨h_fun ▸ hpkg.1, h_fun ▸ hpkg.2.1, ?_⟩
  simp_rw [h_eq]
  rw [hpkg.2.2.1, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hlaw := hasLaw_outcomeUnicastChannelEst_cfMIMOProbMeasure (L := L)
      μ_q μ_qmc μ_w μ_wmc p_ul β lam_mc φ φ_mc h_orth hp_ul n u (hβ n u)
    have hvar := integral_normSq_apply_of_hasLaw
      (unicastEstVar_nonneg (τ : ℝ) p_ul (β n u) htp (hβ n u)) hlaw l
    dsimp only [A]
    simp_rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, Complex.star_def, Complex.normSq_conj,
      integral_const_mul, hvar]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hlaw := hasLaw_outcomeMulticastGroupChannelEst_cfMIMOProbMeasure (L := L)
      μ_q μ_qmc μ_w μ_wmc p_ul β lam_mc φ φ_mc h_orth hp_ul n m (hlam n m)
    have hvar := integral_normSq_apply_of_hasLaw
      (multicastGroupEstVar_nonneg (τ : ℝ) p_ul (lam_mc n m) htp
        (Finset.sum_nonneg fun k _ ↦ hlam n m k))
      hlaw l
    dsimp only [A]
    simp_rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, Complex.star_def, Complex.normSq_conj,
      integral_const_mul, hvar]

/-- Each antenna coordinate of `outcomeAPTransmitSignal` lies in $L^2$ under `cfMIMOProbMeasure`.
-/
theorem memLp_outcomeAPTransmitSignal_cfMIMOProbMeasure
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u, 0 ≤ β n u) (hlam : ∀ n m k, 0 ≤ lam_mc n m k)
    (hq : ∀ u, IsZeroMeanUnitVar (μ_q u)) (hq_mc : ∀ m, IsZeroMeanUnitVar (μ_qmc m))
    (n : N) (l : Fin L) :
    MemLp (fun ω ↦ outcomeAPTransmitSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω n l) 2
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) :=
  (apTransmitPower_antenna_basic μ_q μ_qmc μ_w μ_wmc p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc
    h_orth hp_ul hβ hlam hq hq_mc n l).1

/-- Each antenna coordinate of `outcomeAPTransmitSignal` has zero expectation under
`cfMIMOProbMeasure`. -/
theorem integral_outcomeAPTransmitSignal_eq_zero_cfMIMOProbMeasure
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u, 0 ≤ β n u) (hlam : ∀ n m k, 0 ≤ lam_mc n m k)
    (hq : ∀ u, IsZeroMeanUnitVar (μ_q u)) (hq_mc : ∀ m, IsZeroMeanUnitVar (μ_qmc m))
    (n : N) (l : Fin L) :
    ∫ ω, outcomeAPTransmitSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω n l
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) = 0 :=
  (apTransmitPower_antenna_basic μ_q μ_qmc μ_w μ_wmc p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc
    h_orth hp_ul hβ hlam hq hq_mc n l).2.1

/-- Stochastic Equation (7): under `cfMIMOProbMeasure` with zero-mean
unit-variance data symbols and non-negative power coefficients, the expected squared norm of the
$n$-th AP's MR-precoded signal satisfies
$\mathbb{E}[\|\boldsymbol{x}_n\|^2] = p_{\mathrm{dl}} \cdot
\mathrm{apNormalizedPowerLHS}(L, a_n, \bar{a}_n, \eta_n, \bar{\eta}_n, \gamma_n, \zeta_n)$. -/
theorem integral_normSq_outcomeAPTransmitSignal_eq_cfMIMOProbMeasure
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp_dl : 0 ≤ p_dl) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u, 0 ≤ β n u) (hlam : ∀ n m k, 0 ≤ lam_mc n m k)
    (hη : ∀ n u, 0 ≤ η n u) (hη_mc : ∀ n m, 0 ≤ η_mc n m)
    (hq : ∀ u, IsZeroMeanUnitVar (μ_q u)) (hq_mc : ∀ m, IsZeroMeanUnitVar (μ_qmc m))
    (n : N) :
    ∫ ω, ∑ l : Fin L,
        Complex.normSq (outcomeAPTransmitSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω n l)
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) =
      p_dl * apNormalizedPowerLHS (L : ℝ) (a n) (a_mc n) (η n) (η_mc n)
        (fun u ↦ unicastEstVar (τ : ℝ) p_ul (β n u))
        (fun m ↦ multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m)) := by
  let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
  have hpkg (l : Fin L) := apTransmitPower_antenna_basic μ_q μ_qmc μ_w μ_wmc p_dl p_ul β lam_mc
    φ φ_mc a a_mc η η_mc h_orth hp_ul hβ hlam hq hq_mc n l
  rw [integral_finsetSum Finset.univ fun l _ ↦
    by simpa only [Complex.normSq_eq_norm_sq] using (hpkg l).1.norm.integrable_sq]
  have hterm (l : Fin L) :
      ∫ ω, Complex.normSq
          (outcomeAPTransmitSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω n l) ∂P =
        p_dl * ∑ u : U, (a n u) ^ 2 * η n u * unicastEstVar (τ : ℝ) p_ul (β n u) +
        p_dl * ∑ m : M, (a_mc n m) ^ 2 * η_mc n m *
          multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m) := by
    rw [(hpkg l).2.2, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun u _ ↦ by rw [real_coeff_sq hp_dl (hη n u)]; ring
    · exact Finset.sum_congr rfl fun m _ ↦ by rw [real_coeff_sq hp_dl (hη_mc n m)]; ring
  dsimp only [P] at hterm
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    apNormalizedPowerLHS_def]
  ring

/-- Stochastic Equation (7) budget equivalence: for $p_{\mathrm{dl}} > 0$,
$\mathbb{E}[\|\boldsymbol{x}_n\|^2] \le p_{\mathrm{dl}}$ holds if and only if
$\mathrm{apNormalizedPowerLHS}(L, a_n, \bar{a}_n, \eta_n, \bar{\eta}_n, \gamma_n, \zeta_n)
\le 1$. -/
theorem integral_normSq_outcomeAPTransmitSignal_le_iff_cfMIMOProbMeasure
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp_dl : 0 < p_dl) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u, 0 ≤ β n u) (hlam : ∀ n m k, 0 ≤ lam_mc n m k)
    (hη : ∀ n u, 0 ≤ η n u) (hη_mc : ∀ n m, 0 ≤ η_mc n m)
    (hq : ∀ u, IsZeroMeanUnitVar (μ_q u)) (hq_mc : ∀ m, IsZeroMeanUnitVar (μ_qmc m))
    (n : N) :
    (∫ ω, ∑ l : Fin L,
        Complex.normSq (outcomeAPTransmitSignal p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω n l)
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) ≤ p_dl) ↔
      apNormalizedPowerLHS (L : ℝ) (a n) (a_mc n) (η n) (η_mc n)
        (fun u ↦ unicastEstVar (τ : ℝ) p_ul (β n u))
        (fun m ↦ multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m)) ≤ 1 := by
  rw [integral_normSq_outcomeAPTransmitSignal_eq_cfMIMOProbMeasure μ_q μ_qmc μ_w μ_wmc p_dl p_ul β
    lam_mc φ φ_mc a a_mc η η_mc h_orth (le_of_lt hp_dl) hp_ul hβ hlam hη hη_mc hq hq_mc n]
  exact apTransmitPower_le_iff (L : ℝ) p_dl (a n) (a_mc n) (η n) (η_mc n)
    (fun u ↦ unicastEstVar (τ : ℝ) p_ul (β n u))
    (fun m ↦ multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m)) hp_dl

end PerAPTransmitPower

/-! ### Proposition 1, Equation (10): Unicast UatF Derivation -/

section UnicastUatF

variable {N U M : Type*} {K : M → Type*} [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
  {L τ : ℕ} [DecidableEq U] [DecidableEq M]
  (μ_q : U → Measure ℂ) (μ_qmc : M → Measure ℂ) (μ_w : U → Measure ℂ)
  (μ_wmc : (Σ m : M, K m) → Measure ℂ) [∀ u, IsProbabilityMeasure (μ_q u)]
  [∀ m, IsProbabilityMeasure (μ_qmc m)] [∀ u, IsProbabilityMeasure (μ_w u)]
  [∀ mk, IsProbabilityMeasure (μ_wmc mk)]
  (p_dl p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
  (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
  (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)

private lemma unicastSelfBilinear_moments
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u, 0 ≤ β n u) (n : N) (u : U) :
    MemLp (fun ω : CFMIMOOutcome N U M K L τ ↦ vecTransposeMul (outcomeUnicastChannel β ω n u)
        (fun l ↦ star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l))) 2
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) ∧
    ∫ ω : CFMIMOOutcome N U M K L τ, vecTransposeMul (outcomeUnicastChannel β ω n u)
        (fun l ↦ star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l))
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) =
      ((L : ℝ) * unicastEstVar (τ : ℝ) p_ul (β n u) : ℂ) ∧
    ∫ ω : CFMIMOOutcome N U M K L τ, Complex.normSq
        (vecTransposeMul (outcomeUnicastChannel β ω n u)
          (fun l ↦ star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l)) -
          ((L : ℝ) * unicastEstVar (τ : ℝ) p_ul (β n u) : ℂ))
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) =
      (L : ℝ) * β n u * unicastEstVar (τ : ℝ) p_ul (β n u) := by
  let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
  let γ := unicastEstVar (τ : ℝ) p_ul (β n u)
  have htp : 0 ≤ (τ : ℝ) * p_ul := mul_nonneg (Nat.cast_nonneg τ) hp_ul
  have hγ_nn : 0 ≤ γ := unicastEstVar_nonneg (τ : ℝ) p_ul (β n u) htp (hβ n u)
  have hres_nn : 0 ≤ β n u - γ :=
    sub_nonneg.mpr (unicastEstVar_le (τ : ℝ) p_ul (β n u) htp (hβ n u))
  have hC := hasLaw_outcomeUnicastChannel_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc β n u (hβ n u)
  have hX := hasLaw_outcomeUnicastChannelEst_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
    p_ul β lam_mc φ φ_mc h_orth hp_ul n u (hβ n u)
  have hE := hasLaw_outcomeUnicastEstResidual_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
    p_ul β lam_mc φ φ_mc h_orth hp_ul n u (hβ n u)
  have hXE := (indepFun_unicastEstResidual_unicastChannelEst (L := L) μ_q μ_qmc μ_w μ_wmc
    p_ul β lam_mc φ φ_mc h_orth hp_ul hβ n u).symm
  have hZ_eq :
      (fun ω : CFMIMOOutcome N U M K L τ ↦ vecTransposeMul (outcomeUnicastChannel β ω n u)
        (fun l ↦ star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l))) =
      fun ω ↦ vecTransposeMul
        (fun l ↦ ((1 : ℝ) : ℂ) * outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l +
          (outcomeUnicastChannel β ω n u l -
            outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l))
        (fun l ↦ star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l)) := by
    ext ω; congr 1; ext l; push_cast; ring
  have hZ_pt (ω : CFMIMOOutcome N U M K L τ) := congrFun hZ_eq ω
  refine ⟨memLp_vecTransposeMul_of_hasLaw_properComplexGaussian hX hC, ?_, ?_⟩
  · rw [hZ_eq]
    simpa only [Complex.ofReal_one, one_mul, Complex.ofReal_mul] using
      integral_vecTransposeMul_add_eq hγ_nn hX hE hXE 1
  · have hvar :
        ∫ ω, Complex.normSq
            (vecTransposeMul
              (fun l ↦ ((1 : ℝ) : ℂ) * outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l +
                (outcomeUnicastChannel β ω n u l -
                  outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l))
              (fun l ↦ star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l)) -
              ((L : ℝ) * γ : ℂ)) ∂P =
          (L : ℝ) * (γ + (β n u - γ)) * γ := by
      simpa only [Complex.ofReal_one, one_mul, one_pow, Complex.ofReal_mul] using
        integral_normSq_vecTransposeMul_add_sub_eq hγ_nn hres_nn hX hE hXE 1
    dsimp only [P] at hvar
    simp_rw [hZ_pt]
    exact hvar.trans (by ring)

/-- Expectation of the unicast desired beamforming gain matching the numerator of Equation (10):
$\mathbb{E}[\mathrm{DS}_u] = \sqrt{p_{\mathrm{dl}}} L \sum_{n \in \mathcal{N}} a_{n,u}
\sqrt{\eta_{n,u}} \gamma_{n,u}$. -/
theorem integral_outcomeUnicastDesiredGain_eq_cfMIMOProbMeasure
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u', 0 ≤ β n u') (u : U) :
    ∫ ω, outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω u
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) =
      ((Real.sqrt p_dl * (L : ℝ) *
        ∑ n : N, a n u * Real.sqrt (η n u) * unicastEstVar (τ : ℝ) p_ul (β n u) : ℝ) : ℂ) := by
  let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
  have hpkg (n : N) := unicastSelfBilinear_moments (L := L) μ_q μ_qmc μ_w μ_wmc
    p_ul β lam_mc φ φ_mc h_orth hp_ul hβ n u
  simp_rw [outcomeUnicastDesiredGain_def]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun n _ ↦ ((hpkg n).1.integrable one_le_two).const_mul _]
  have hterm (n : N) :
      ∫ ω, (a n u * Real.sqrt (η n u) : ℂ) *
          vecTransposeMul (outcomeUnicastChannel β ω n u)
            (fun l ↦ star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l)) ∂P =
        ((a n u * Real.sqrt (η n u) * ((L : ℝ) * unicastEstVar (τ : ℝ) p_ul (β n u)) : ℝ) :
          ℂ) := by
    rw [integral_const_mul, (hpkg n).2.1]
    simp only [Complex.ofReal_mul]
  dsimp only [P] at hterm
  simp_rw [hterm, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

private lemma unicastSelfTerm_pkg
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp_dl : 0 ≤ p_dl) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u', 0 ≤ β n u') (hη : ∀ n u', 0 ≤ η n u') (u : U) :
    MemLp (fun ω : CFMIMOOutcome N U M K L τ ↦
        outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω u -
          ∫ ω', outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω' u
            ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc)) 2
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) ∧
    (∃ g : ChannelNoiseSpace N U M K L τ → ℂ, Measurable g ∧
      ∀ ω, outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω u -
        ∫ ω', outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω' u
          ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) = g ω.1) ∧
    ∫ ω : CFMIMOOutcome N U M K L τ,
        (outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω u -
          ∫ ω', outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω' u
            ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc))
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) = 0 ∧
    ∫ ω : CFMIMOOutcome N U M K L τ, Complex.normSq
        (outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω u -
          ∫ ω', outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω' u
            ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc))
      ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) =
      p_dl * ∑ n : N, (a n u) ^ 2 * η n u *
        ((L : ℝ) * β n u * unicastEstVar (τ : ℝ) p_ul (β n u)) := by
  let c (n : N) : ℝ := Real.sqrt p_dl * (a n u * Real.sqrt (η n u))
  let μ (n : N) : ℝ := (L : ℝ) * unicastEstVar (τ : ℝ) p_ul (β n u)
  let f (n : N) (d : (U → Fin L → ℂ) × ((Σ m : M, K m) → Fin L → ℂ) ×
      Matrix (Fin L) (Fin τ) ℂ) : ℂ :=
    (c n : ℂ) * (vecTransposeMul (apUnicastChannel β n u d)
      (fun l ↦ star (apUnicastChannelEst p_ul β lam_mc φ φ_mc n u d l)) - (μ n : ℂ))
  have hf_meas (n : N) : Measurable (f n) :=
    measurable_const.mul ((measurable_apVecTransposeMul (measurable_apUnicastChannel β n u)
      (measurable_apUnicastChannelEst p_ul β lam_mc φ φ_mc n u)).sub measurable_const)
  have hpt (n : N) : (fun ω : CFMIMOOutcome N U M K L τ ↦ f n (apChannelData n ω)) =
      fun ω ↦ (c n : ℂ) * (vecTransposeMul (outcomeUnicastChannel β ω n u)
        (fun l ↦ star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l)) -
        (μ n : ℂ)) := by
    ext ω; simp only [f, apUnicastChannel_apChannelData, apUnicastChannelEst_apChannelData]
  have hf_mom (n : N) := by
    have hsb := unicastSelfBilinear_moments (L := L) μ_q μ_qmc μ_w μ_wmc
      p_ul β lam_mc φ φ_mc h_orth hp_ul hβ n u
    have hcs := centered_scale_moments (μ := μ n) hsb.1
      (by simpa only [← Complex.ofReal_mul] using hsb.2.1)
      (by simpa only [← Complex.ofReal_mul] using hsb.2.2) (c n)
    have hpt' (ω : CFMIMOOutcome N U M K L τ) := congrFun (hpt n) ω
    simp_rw [← hpt'] at hcs
    exact hcs
  have hsum_pkg := apChannelSum_package hf_meas (fun n ↦ (hf_mom n).1) (fun n ↦ (hf_mom n).2.1)
    (fun n ↦ (c n) ^ 2 * ((L : ℝ) * β n u * unicastEstVar (τ : ℝ) p_ul (β n u)))
    (fun n ↦ (hf_mom n).2.2)
  have hA_eq :
      (fun ω : CFMIMOOutcome N U M K L τ ↦
        outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω u -
          ∫ ω', outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω' u
            ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc)) =
      fun ω ↦ ∑ n : N, f n (apChannelData n ω) := by
    ext ω; dsimp only [f]
    simp_rw [apUnicastChannel_apChannelData, apUnicastChannelEst_apChannelData, mul_sub]
    rw [Finset.sum_sub_distrib,
      integral_outcomeUnicastDesiredGain_eq_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
        p_dl p_ul β lam_mc φ φ_mc a η h_orth hp_ul hβ u,
      outcomeUnicastDesiredGain_def]
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by
        dsimp only [c]; simp only [Complex.ofReal_mul]; ring
    · dsimp only [c, μ]; simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
      congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hA_pt (ω : CFMIMOOutcome N U M K L τ) :
      outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω u -
        ∫ ω', outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω' u
          ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) =
      ∑ n : N, f n (apChannelData n ω) :=
    congrFun hA_eq ω
  simp_rw [hA_pt]
  refine ⟨hsum_pkg.1, hsum_pkg.2.1, hsum_pkg.2.2.1, ?_⟩
  rw [hsum_pkg.2.2.2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [c]; rw [real_coeff_sq hp_dl (hη n u)]; ring

/-- Proposition 1, Equation (10) unicast UatF effective-noise moments:
`outcomeUnicastEffNoise` lies in $L^2$, has zero mean, is uncorrelated with the desired symbol
$q_u$, and has second moment equal to the UatF interference-plus-noise variance. -/
theorem outcomeUnicastEffNoise_moments_cfMIMOProbMeasure
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp_dl : 0 ≤ p_dl) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u', 0 ≤ β n u') (hlam : ∀ n m k, 0 ≤ lam_mc n m k)
    (hη : ∀ n u', 0 ≤ η n u') (hη_mc : ∀ n m, 0 ≤ η_mc n m)
    (hq : ∀ u', IsZeroMeanUnitVar (μ_q u')) (hq_mc : ∀ m, IsZeroMeanUnitVar (μ_qmc m))
    (u : U) (hw : IsZeroMeanUnitVar (μ_w u)) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    MemLp (fun ω ↦ outcomeUnicastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω u) 2 P ∧
    ∫ ω, outcomeUnicastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω u ∂P = 0 ∧
    ∫ ω, outcomeUnicastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω u *
        star (outcomeUnicastSymbol ω u) ∂P = 0 ∧
    ∫ ω, Complex.normSq
        (outcomeUnicastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω u) ∂P =
      p_dl * (L : ℝ) * ∑ u' : U, ∑ n : N,
        (a n u') ^ 2 * η n u' * β n u * unicastEstVar (τ : ℝ) p_ul (β n u') +
      p_dl * (L : ℝ) * ∑ m : M, ∑ n : N,
        (a_mc n m) ^ 2 * η_mc n m * β n u * multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m) + 1 := by
  intro P
  have htp : 0 ≤ (τ : ℝ) * p_ul := mul_nonneg (Nat.cast_nonneg τ) hp_ul
  let A : Option (U ⊕ M) → CFMIMOOutcome N U M K L τ → ℂ
    | none => fun _ ↦ 1
    | some (.inl u') => if u' = u then
        fun ω ↦ outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω u -
          ∫ ω', outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω' u ∂P
      else
        fun ω ↦ (Real.sqrt p_dl : ℂ) * ∑ n : N, (a n u' * Real.sqrt (η n u') : ℂ) *
          vecTransposeMul (outcomeUnicastChannel β ω n u)
            (fun l ↦ star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u' l))
    | some (.inr m) =>
        fun ω ↦ (Real.sqrt p_dl : ℂ) * ∑ n : N, (a_mc n m * Real.sqrt (η_mc n m) : ℂ) *
          vecTransposeMul (outcomeUnicastChannel β ω n u)
            (fun l ↦ star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l))
  let s : Option (U ⊕ M) → CFMIMOOutcome N U M K L τ → ℂ := fun i ω ↦
    Option.elim i (outcomeUnicastNoise ω u)
      (Sum.elim (outcomeUnicastSymbol ω) (outcomeMulticastSymbol ω))
  have h_eq (ω : CFMIMOOutcome N U M K L τ) :
      outcomeUnicastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω u =
        ∑ i : Option (U ⊕ M), A i ω * s i ω := by
    rw [outcomeUnicastEffNoise_def, outcomeUnicastReceivedSignal_def, unicastReceivedSignal_decomp,
      Fintype.sum_option, Fintype.sum_sum_type,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    have h_self : A (some (.inl u)) ω * s (some (.inl u)) ω =
        (Real.sqrt p_dl : ℂ) *
          (∑ n : N, (a n u * Real.sqrt (η n u) : ℂ) *
            vecTransposeMul (outcomeUnicastChannel β ω n u)
              (fun l ↦ star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l)) *
            outcomeUnicastSymbol ω u) -
          (∫ ω', outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω' u ∂P) *
            outcomeUnicastSymbol ω u := by
      dsimp only [A, s]
      simp only [Option.elim_some, Sum.elim_inl, ↓reduceIte, sub_mul,
        outcomeUnicastDesiredGain_def, mul_assoc, Finset.sum_mul]
    have h_uc :
        (∑ u' ∈ Finset.univ.erase u, A (some (.inl u')) ω * s (some (.inl u')) ω) =
        (Real.sqrt p_dl : ℂ) *
          (∑ u' ∈ Finset.univ.erase u, ∑ n : N, (a n u' * Real.sqrt (η n u') : ℂ) *
            vecTransposeMul (outcomeUnicastChannel β ω n u)
              (fun l ↦ star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u' l)) *
            outcomeUnicastSymbol ω u') := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' hu' ↦ ?_
      dsimp only [A, s]
      simp only [Option.elim_some, Sum.elim_inl, Finset.ne_of_mem_erase hu', ↓reduceIte,
        mul_assoc, Finset.sum_mul]
    have h_mc :
        (∑ m : M, A (some (.inr m)) ω * s (some (.inr m)) ω) =
        (Real.sqrt p_dl : ℂ) *
          (∑ m : M, ∑ n : N, (a_mc n m * Real.sqrt (η_mc n m) : ℂ) *
            vecTransposeMul (outcomeUnicastChannel β ω n u)
              (fun l ↦ star (outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l)) *
            outcomeMulticastSymbol ω m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [A, s]
      simp only [Option.elim_some, Sum.elim_inr, mul_assoc, Finset.sum_mul]
    rw [h_self, h_uc, h_mc]
    dsimp only [A, s]
    simp only [Option.elim_none]
    ring
  have hself := unicastSelfTerm_pkg (L := L) μ_q μ_qmc μ_w μ_wmc p_dl p_ul β lam_mc φ φ_mc a η
    h_orth hp_dl hp_ul hβ hη u
  have hcross (u' : U) (hu' : u' ≠ u) := indepChannelBilinearSum_pkg
    (μ_q := μ_q) (μ_qmc := μ_qmc) (μ_w := μ_w) (μ_wmc := μ_wmc)
    p_dl hp_dl (fun n ↦ a n u') (fun n ↦ η n u')
    (fun n ↦ unicastEstVar (τ : ℝ) p_ul (β n u')) (fun n ↦ β n u)
    (fun n ↦ hη n u')
    (fun n ↦ unicastEstVar_nonneg (τ : ℝ) p_ul (β n u') htp (hβ n u'))
    (fun n ↦ hβ n u)
    (X := fun n ω ↦ outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u')
    (Y := fun n ω ↦ outcomeUnicastChannel β ω n u)
    (apX := fun n ↦ apUnicastChannelEst p_ul β lam_mc φ φ_mc n u')
    (apY := fun n ↦ apUnicastChannel β n u)
    (fun n ↦ measurable_apUnicastChannelEst p_ul β lam_mc φ φ_mc n u')
    (fun n ↦ measurable_apUnicastChannel β n u)
    (fun n ω ↦ apUnicastChannelEst_apChannelData p_ul β lam_mc φ φ_mc n u' ω)
    (fun n ω ↦ apUnicastChannel_apChannelData β n u ω)
    (fun n ↦ hasLaw_outcomeUnicastChannelEst_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
      p_ul β lam_mc φ φ_mc h_orth hp_ul n u' (hβ n u'))
    (fun n ↦ hasLaw_outcomeUnicastChannel_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc
      β n u (hβ n u))
    (fun n ↦ (indepFun_unicastChannel_unicastChannelEst_ne μ_q μ_qmc μ_w μ_wmc
      p_ul β lam_mc φ φ_mc h_orth n hu').symm)
  have hmc (m : M) := indepChannelBilinearSum_pkg
    (μ_q := μ_q) (μ_qmc := μ_qmc) (μ_w := μ_w) (μ_wmc := μ_wmc)
    p_dl hp_dl (fun n ↦ a_mc n m) (fun n ↦ η_mc n m)
    (fun n ↦ multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m)) (fun n ↦ β n u)
    (fun n ↦ hη_mc n m)
    (fun n ↦ multicastGroupEstVar_nonneg (τ : ℝ) p_ul (lam_mc n m) htp
      (Finset.sum_nonneg fun k _ ↦ hlam n m k))
    (fun n ↦ hβ n u)
    (X := fun n ω ↦ outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m)
    (Y := fun n ω ↦ outcomeUnicastChannel β ω n u)
    (apX := fun n ↦ apMulticastGroupChannelEst p_ul β lam_mc φ φ_mc n m)
    (apY := fun n ↦ apUnicastChannel β n u)
    (fun n ↦ measurable_apMulticastGroupChannelEst p_ul β lam_mc φ φ_mc n m)
    (fun n ↦ measurable_apUnicastChannel β n u)
    (fun n ω ↦ apMulticastGroupChannelEst_apChannelData p_ul β lam_mc φ φ_mc n m ω)
    (fun n ω ↦ apUnicastChannel_apChannelData β n u ω)
    (fun n ↦ hasLaw_outcomeMulticastGroupChannelEst_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
      p_ul β lam_mc φ φ_mc h_orth hp_ul n m (hlam n m))
    (fun n ↦ hasLaw_outcomeUnicastChannel_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc
      β n u (hβ n u))
    (fun n ↦ (indepFun_unicastChannel_multicastGroupChannelEst μ_q μ_qmc μ_w μ_wmc
      p_ul β lam_mc φ φ_mc h_orth n u m).symm)
  have hA_mem : ∀ i : Option (U ⊕ M), MemLp (A i) 2 P := by
    rintro (_ | (u' | m))
    · exact memLp_const 1
    · by_cases hu' : u' = u
      · subst hu'; simpa only [A, ↓reduceIte] using hself.1
      · simpa only [A, hu', ↓reduceIte] using (hcross u' hu').1
    · exact (hmc m).1
  have hA_fst : ∀ i : Option (U ⊕ M),
      ∃ f : ChannelNoiseSpace N U M K L τ → ℂ, Measurable f ∧ ∀ ω, A i ω = f ω.1 := by
    rintro (_ | (u' | m))
    · exact ⟨fun _ ↦ 1, measurable_const, fun _ ↦ rfl⟩
    · by_cases hu' : u' = u
      · subst hu'; simpa only [A, ↓reduceIte] using hself.2.1
      · simpa only [A, hu', ↓reduceIte] using (hcross u' hu').2.1
    · exact (hmc m).2.1
  have hs_snd : ∀ i : Option (U ⊕ M),
      ∃ g : DataNoiseSpace U M K → ℂ, Measurable g ∧ ∀ ω, s i ω = g ω.2 := by
    rintro (_ | (u' | m))
    · exact ⟨fun d ↦ d.2.2.1 u,
        (measurable_pi_apply u).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)),
        fun ω ↦ by dsimp only [s]; simp only [Option.elim_none, outcomeUnicastNoise_apply]⟩
    · exact ⟨fun d ↦ d.1 u', (measurable_pi_apply u').comp measurable_fst,
        fun ω ↦ by
          dsimp only [s]; simp only [Option.elim_some, Sum.elim_inl, outcomeUnicastSymbol_apply]⟩
    · exact ⟨fun d ↦ d.2.1 m,
        (measurable_pi_apply m).comp (measurable_fst.comp measurable_snd),
        fun ω ↦ by
          dsimp only [s]; simp only [Option.elim_some, Sum.elim_inr, outcomeMulticastSymbol_apply]⟩
  have hs_mem : ∀ i : Option (U ⊕ M), MemLp (s i) 2 P :=
    Option.rec (moments_outcomeUnicastNoise μ_q μ_qmc μ_w μ_wmc u hw).1
      (Sum.rec (fun u' ↦ (moments_outcomeUnicastSymbol μ_q μ_qmc μ_w μ_wmc u' (hq u')).1)
        (fun m ↦ (moments_outcomeMulticastSymbol μ_q μ_qmc μ_w μ_wmc m (hq_mc m)).1))
  have hs_mean : ∀ i : Option (U ⊕ M), ∫ ω, s i ω ∂P = 0 :=
    Option.rec (moments_outcomeUnicastNoise μ_q μ_qmc μ_w μ_wmc u hw).2.1
      (Sum.rec (fun u' ↦ (moments_outcomeUnicastSymbol μ_q μ_qmc μ_w μ_wmc u' (hq u')).2.1)
        (fun m ↦ (moments_outcomeMulticastSymbol μ_q μ_qmc μ_w μ_wmc m (hq_mc m)).2.1))
  have hs_normSq : ∀ i : Option (U ⊕ M), ∫ ω, Complex.normSq (s i ω) ∂P = 1 :=
    Option.rec (moments_outcomeUnicastNoise μ_q μ_qmc μ_w μ_wmc u hw).2.2
      (Sum.rec (fun u' ↦ (moments_outcomeUnicastSymbol μ_q μ_qmc μ_w μ_wmc u' (hq u')).2.2)
        (fun m ↦ (moments_outcomeMulticastSymbol μ_q μ_qmc μ_w μ_wmc m (hq_mc m)).2.2))
  have hpkg := integral_dataSymbolSum_package hA_mem hA_fst
    (iIndepFun_unicastDataAndNoise_cfMIMOProbMeasure μ_q μ_qmc μ_w μ_wmc u)
    hs_mem hs_snd hs_mean hs_normSq
  have h_fun : (fun ω ↦ outcomeUnicastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω u) =
      fun ω ↦ ∑ i : Option (U ⊕ M), A i ω * s i ω := funext h_eq
  have hA_self : A (some (.inl u)) = fun ω ↦
      outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω u -
        ∫ ω', outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω' u ∂P := by
    ext ω; dsimp only [A]; simp only [↓reduceIte]
  refine ⟨h_fun ▸ hpkg.1, h_fun ▸ hpkg.2.1, ?_, ?_⟩
  · rw [show (fun ω ↦ outcomeUnicastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω u *
        star (outcomeUnicastSymbol ω u)) =
      fun ω ↦ (∑ i : Option (U ⊕ M), A i ω * s i ω) * star (s (some (.inl u)) ω) by
        ext ω; rw [h_eq ω]; dsimp only [s]; simp only [Option.elim_some, Sum.elim_inl]]
    rw [hpkg.2.2.2 (some (.inl u)), hA_self, hself.2.2.1]
  · simp_rw [h_eq]
    rw [hpkg.2.2.1, Fintype.sum_option, Fintype.sum_sum_type,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    have hnone : ∫ ω, Complex.normSq (A none ω) ∂P = 1 := by
      simp [A, integral_const, probReal_univ]
    have hself_var : ∫ ω, Complex.normSq (A (some (.inl u)) ω) ∂P =
        p_dl * ∑ n : N, ((a n u) ^ 2 * η n u * β n u * unicastEstVar (τ : ℝ) p_ul (β n u)) *
          (L : ℝ) := by
      rw [hA_self, hself.2.2.2]
      congr 1; exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hcross_var :
        (∑ u' ∈ Finset.univ.erase u, ∫ ω, Complex.normSq (A (some (.inl u')) ω) ∂P) =
        p_dl * ∑ u' ∈ Finset.univ.erase u, ∑ n : N,
          ((a n u') ^ 2 * η n u' * β n u * unicastEstVar (τ : ℝ) p_ul (β n u')) * (L : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' hu' ↦ ?_
      have hu'_ne : u' ≠ u := Finset.ne_of_mem_erase hu'
      have hA_c : A (some (.inl u')) = fun ω ↦ (Real.sqrt p_dl : ℂ) * ∑ n : N,
          (a n u' * Real.sqrt (η n u') : ℂ) * vecTransposeMul (outcomeUnicastChannel β ω n u)
            (fun l ↦ star (outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u' l)) := by
        ext ω; dsimp only [A]; simp only [hu'_ne, ↓reduceIte]
      rw [hA_c, (hcross u' hu'_ne).2.2]
      congr 1; exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hmc_var :
        (∑ m : M, ∫ ω, Complex.normSq (A (some (.inr m)) ω) ∂P) =
        p_dl * ∑ m : M, ∑ n : N,
          ((a_mc n m) ^ 2 * η_mc n m * β n u * multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m)) *
            (L : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [(hmc m).2.2]
      congr 1; exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hnone, hself_var, hcross_var, hmc_var, add_comm 1]
    exact sum_erase_mul_L_combine p_dl (L : ℝ)
      (fun n ↦ (a n u) ^ 2 * η n u * β n u * unicastEstVar (τ : ℝ) p_ul (β n u))
      (fun u' n ↦ (a n u') ^ 2 * η n u' * β n u * unicastEstVar (τ : ℝ) p_ul (β n u'))
      (fun m n ↦ (a_mc n m) ^ 2 * η_mc n m * β n u * multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m))
      u (fun _ ↦ rfl)

/-- Under `IsBinaryAssociation`, the second moment of `outcomeUnicastEffNoise` equals the exact
denominator of `unicastSINR` (Equation (10)). -/
theorem integral_normSq_outcomeUnicastEffNoise_eq_denom_cfMIMOProbMeasure
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (h_bin : IsBinaryAssociation a a_mc)
    (hp_dl : 0 ≤ p_dl) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u', 0 ≤ β n u') (hlam : ∀ n m k, 0 ≤ lam_mc n m k)
    (hη : ∀ n u', 0 ≤ η n u') (hη_mc : ∀ n m, 0 ≤ η_mc n m)
    (hq : ∀ u', IsZeroMeanUnitVar (μ_q u')) (hq_mc : ∀ m, IsZeroMeanUnitVar (μ_qmc m))
    (u : U) (hw : IsZeroMeanUnitVar (μ_w u)) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    ∫ ω, Complex.normSq
        (outcomeUnicastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω u) ∂P =
      p_dl * (L : ℝ) * ∑ u' : U, ∑ n : N,
        a n u' * η n u' * β n u * unicastEstVar (τ : ℝ) p_ul (β n u') +
      p_dl * (L : ℝ) * ∑ m : M, ∑ n : N,
        a_mc n m * η_mc n m * β n u * multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m) + 1 := by
  dsimp only
  have hm := outcomeUnicastEffNoise_moments_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
    p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc h_orth hp_dl hp_ul hβ hlam hη hη_mc hq hq_mc u hw
  rw [hm.2.2.2]
  simp_rw [isBinaryAssociation_sq_unicast h_bin, isBinaryAssociation_sq_multicast h_bin]

/-- Exact stochastic recovery of `unicastSINR` (Proposition 1, Equation (10)) from the squared
magnitude of the mean desired gain over the second moment of `outcomeUnicastEffNoise`. -/
theorem unicastSINR_eq_stochasticUatF_cfMIMOProbMeasure
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (h_bin : IsBinaryAssociation a a_mc)
    (hp_dl : 0 ≤ p_dl) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u', 0 ≤ β n u') (hlam : ∀ n m k, 0 ≤ lam_mc n m k)
    (hη : ∀ n u', 0 ≤ η n u') (hη_mc : ∀ n m, 0 ≤ η_mc n m)
    (hq : ∀ u', IsZeroMeanUnitVar (μ_q u')) (hq_mc : ∀ m, IsZeroMeanUnitVar (μ_qmc m))
    (u : U) (hw : IsZeroMeanUnitVar (μ_w u)) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    Complex.normSq
        (∫ ω, outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω u ∂P) /
      ∫ ω, Complex.normSq
        (outcomeUnicastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω u) ∂P =
      unicastSINR p_dl (L : ℝ) a a_mc η η_mc β
        (fun n u' ↦ unicastEstVar (τ : ℝ) p_ul (β n u'))
        (fun n m ↦ multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m)) u := by
  dsimp only
  rw [integral_outcomeUnicastDesiredGain_eq_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
      p_dl p_ul β lam_mc φ φ_mc a η h_orth hp_ul hβ u,
    Complex.normSq_ofReal, ← sq,
    integral_normSq_outcomeUnicastEffNoise_eq_denom_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
      p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc h_orth h_bin hp_dl hp_ul hβ hlam hη hη_mc
      hq hq_mc u hw,
    unicastSINR_def]

/-- Exact stochastic recovery of `unicastSE` (Proposition 1) from the UatF
effective SINR. -/
theorem unicastSE_eq_stochasticUatF_cfMIMOProbMeasure (T : ℝ)
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (h_bin : IsBinaryAssociation a a_mc)
    (hp_dl : 0 ≤ p_dl) (hp_ul : 0 ≤ p_ul)
    (hβ : ∀ n u', 0 ≤ β n u') (hlam : ∀ n m k, 0 ≤ lam_mc n m k)
    (hη : ∀ n u', 0 ≤ η n u') (hη_mc : ∀ n m, 0 ≤ η_mc n m)
    (hq : ∀ u', IsZeroMeanUnitVar (μ_q u')) (hq_mc : ∀ m, IsZeroMeanUnitVar (μ_qmc m))
    (u : U) (hw : IsZeroMeanUnitVar (μ_w u)) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    spectralEfficiency T (τ : ℝ)
        (Complex.normSq
            (∫ ω, outcomeUnicastDesiredGain p_dl p_ul β lam_mc φ φ_mc a η ω u ∂P) /
          ∫ ω, Complex.normSq
            (outcomeUnicastEffNoise P p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc ω u) ∂P) =
      unicastSE T (τ : ℝ) p_dl (L : ℝ) a a_mc η η_mc β
        (fun n u' ↦ unicastEstVar (τ : ℝ) p_ul (β n u'))
        (fun n m ↦ multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m)) u := by
  dsimp only
  rw [unicastSE_def, unicastSINR_eq_stochasticUatF_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w μ_wmc
    p_dl p_ul β lam_mc φ φ_mc a a_mc η η_mc h_orth h_bin hp_dl hp_ul hβ hlam hη hη_mc
    hq hq_mc u hw]

end UnicastUatF

end Papers.arxiv_2410_03506

end
