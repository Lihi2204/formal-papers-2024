module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elfiatoure, Mohammadali Mohammadi,
   Hien Quoc Ngo, Hyundong Shin, Michail Matthaiou, "Multiple-Target Detection in Cell-Free
   Massive MIMO-Assisted ISAC", arXiv:2404.17263 (v1), https://arxiv.org/abs/2404.17263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2404_17263.UplinkGaussianLaws

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Independence.InfinitePi

/-!
# Asymptotic AP Scaling Analysis (Case I: $M_c, M_s \to \infty$, Fixed $N$)

Formalization of equal power control (`Eq. (29)`), Chebyshev weak law of large numbers, and the
Case I asymptotic convergence in probability (`Eqs. (30)–(34)`) from Section III and Section III-A
of the paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Final.tex` (`arXiv:2404.17263v1`), Section III (`L891–965`):
  - Eq. `(29)`: `equalPowerCom`, `equalPowerSen`,
    `isPowerFeasible_equalPower_mr`.
  - Eq. `(30)`: `mrReceivedSignal`, `mrReceivedSignal_equalPower_caseI_eq`.
  - Eqs. `(31)`–`(34)`: `cAPCount`, `sAPCount`, `tendstoInMeasure_caseI_desiredSignal`,
    `tendstoInMeasure_caseI_interUserInterference`, `tendstoInMeasure_caseI_sensingInterference`,
    `tendstoInMeasure_caseI_sensingInterference_with_symbols`,
    `tendstoInMeasure_caseI_sensingInterference_shared_symbol`,
    `tendstoInMeasure_caseI_receivedSignal`, `exists_caseI_schedule`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_17263

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix Topology

/-! ### Section 1: Equal Power Control and MR Power Feasibility (Eq. (29)) -/

/-- Equal communication power control coefficient `η̄^c_{mk} = 1 / (N ∑_{k'} γ_{mk'})` from
Eq. `(29)` (`eq:eta`). -/
noncomputable def equalPowerCom {M K : ℕ} (γ : Fin M → Fin K → ℝ) (N : ℕ) (m : Fin M)
    (_k : Fin K) : ℝ := 1 / ((N : ℝ) * ∑ k' : Fin K, γ m k')

lemma equalPowerCom_def {M K : ℕ} (γ : Fin M → Fin K → ℝ) (N : ℕ) :
    equalPowerCom γ N = fun m _ ↦ 1 / ((N : ℝ) * ∑ k' : Fin K, γ m k') := (rfl)

@[simp] lemma equalPowerCom_apply {M K : ℕ} (γ : Fin M → Fin K → ℝ) (N : ℕ) (m : Fin M)
    (k : Fin K) : equalPowerCom γ N m k = 1 / ((N : ℝ) * ∑ k' : Fin K, γ m k') := (rfl)

theorem equalPowerCom_nonneg {M K : ℕ} {γ : Fin M → Fin K → ℝ} (N : ℕ) (m : Fin M) (k : Fin K)
    (hγ : ∀ k', 0 ≤ γ m k') : 0 ≤ equalPowerCom γ N m k := by
  rw [equalPowerCom_apply]
  have : 0 ≤ ∑ k' : Fin K, γ m k' := Finset.sum_nonneg fun k' _ ↦ hγ k'; positivity

/-- Equal sensing power control coefficient `η̄^s_{ml} = 1 / (N L)` from Eq. `(29)` (`eq:eta`). -/
noncomputable def equalPowerSen (N L : ℕ) : ℝ := 1 / ((N : ℝ) * (L : ℝ))

lemma equalPowerSen_def (N L : ℕ) : equalPowerSen N L = 1 / ((N : ℝ) * (L : ℝ)) := (rfl)

theorem equalPowerSen_nonneg (N L : ℕ) : 0 ≤ equalPowerSen N L := by
  rw [equalPowerSen_def]; positivity

/-- Under MR precoding (`S m = ∅`, `W m = Finset.univ`), `equalPowerCom` saturates the C-AP power
budget (`cAPPowerSum = 1`). -/
theorem cAPPowerSum_equalPowerCom_mr {M K : ℕ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {γ : Fin M → Fin K → ℝ} (m : Fin M) (hS : S m = ∅) (hW : W m = Finset.univ) (hN : 0 < N)
    (hγ : 0 < ∑ k' : Fin K, γ m k') : cAPPowerSum S W N (equalPowerCom γ N) γ m = 1 := by
  rw [cAPPowerSum_def]
  simp_rw [show ∀ k : Fin K, νCoeff S W N m k = (N : ℝ) from fun k ↦ by
      simp [νCoeff_def, hS, hW], equalPowerCom_apply,
    show ∀ k : Fin K, 1 / ((N : ℝ) * ∑ k', γ m k') * γ m k * (N : ℝ) =
      (1 / ((N : ℝ) * ∑ k', γ m k') * (N : ℝ)) * γ m k from fun k ↦ by ring]
  rw [← Finset.mul_sum]; field_simp [(Nat.cast_pos.mpr hN).ne', hγ.ne']

/-- `equalPowerSen` saturates the S-AP power budget (`sAPPowerSum = 1 / N`). -/
theorem sAPPowerSum_equalPowerSen {M L : ℕ} (N : ℕ) (hL : 0 < L) (m : Fin M) :
    sAPPowerSum (fun (_ : Fin M) (_ : Fin L) ↦ equalPowerSen N L) m = 1 / (N : ℝ) := by
  rw [sAPPowerSum_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    equalPowerSen_def]
  rcases eq_or_ne N 0 with rfl | hN <;>
    [simp; field_simp [(Nat.cast_pos.mpr hL).ne', Nat.cast_ne_zero.mpr hN]]

/-- Under MR precoding across all APs (`S m = ∅`, `W m = Finset.univ`), mode-gated equal power
control `(a_m η̄^c_{mk}, (1 - a_m) η̄^s_{ml})` is `IsPowerFeasible`. -/
theorem isPowerFeasible_equalPower_mr {M K L : ℕ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {γ : Fin M → Fin K → ℝ} (a : Fin M → ℝ) (hS : ∀ m, S m = ∅) (hW : ∀ m, W m = Finset.univ)
    (hN : 0 < N) (hL : 0 < L) (hγ : ∀ m, 0 < ∑ k' : Fin K, γ m k') :
    IsPowerFeasible (L := L) S W N γ a (fun m k ↦ a m * equalPowerCom γ N m k)
      (fun m _ ↦ (1 - a m) * equalPowerSen N L) := by
  rw [isPowerFeasible_iff]; refine ⟨fun m ↦ le_of_eq ?_, fun m ↦ le_of_eq ?_⟩
  · simpa only [cAPPowerSum_def, mul_assoc, ← Finset.mul_sum, mul_one] using
      congr_arg (a m * ·) (cAPPowerSum_equalPowerCom_mr m (hS m) (hW m) hN (hγ m))
  · simpa only [sAPPowerSum_def, ← Finset.mul_sum, mul_one_div] using
      congr_arg ((1 - a m) * ·) (sAPPowerSum_equalPowerSen N hL m)

/-- Normalized per-AP effective communication energy `Ē_m = a_m E / ∑_{k'} γ_{mk'}` (`L910`). -/
noncomputable def ebar {K : ℕ} (E : ℝ) (γ : ℕ → Fin K → ℝ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  a m * E / ∑ k' : Fin K, γ m k'

lemma ebar_def {K : ℕ} (E : ℝ) (γ : ℕ → Fin K → ℝ) (a : ℕ → ℝ) (m : ℕ) :
    ebar E γ a m = a m * E / ∑ k' : Fin K, γ m k' := (rfl)

theorem ebar_nonneg {K : ℕ} {E : ℝ} {γ : ℕ → Fin K → ℝ} {a : ℕ → ℝ} {m : ℕ} (hE : 0 ≤ E)
    (ha : 0 ≤ a m) (hγ : ∀ k', 0 ≤ γ m k') : 0 ≤ ebar E γ a m := by
  rw [ebar_def]; have : 0 ≤ ∑ k' : Fin K, γ m k' := Finset.sum_nonneg fun k' _ ↦ hγ k'; positivity

/-! ### Section 2: Chebyshev Weak Law of Large Numbers in Measure -/

/-- Chebyshev weak law helper: any sequence of `L²` complex random variables whose second moments
converge to `0` converges in measure (`TendstoInMeasure`) to `0`. -/
theorem tendstoInMeasure_zero_of_integral_normSq_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf_mem : ∀ n, MemLp (f n) 2 μ)
    (hf_lim : Tendsto (fun n ↦ ∫ ω, ‖f n ω‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop 0 := by
  refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num) ?_
  rw [show (fun n ↦ eLpNorm (f n - 0) 2 μ) =
      fun n ↦ (ENNReal.ofReal (∫ ω, ‖f n ω‖ ^ 2 ∂μ)) ^ (1 / 2 : ℝ) from funext fun n ↦ by
    rw [sub_zero, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hf_mem n).aestronglyMeasurable]; simp only [ENNReal.toReal_ofNat, one_div]; congr 1
    rw [ofReal_integral_eq_lintegral_ofReal ((hf_mem n).integrable_norm_pow two_ne_zero)
      (ae_of_all μ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun ω ↦ by
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]]
  have hlim : Tendsto (fun n ↦ (ENNReal.ofReal (∫ ω, ‖f n ω‖ ^ 2 ∂μ)) ^ (1 / 2 : ℝ))
      atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 / 2 : ℝ))) :=
    (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp
      (by simpa using ENNReal.tendsto_ofReal hf_lim)
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at hlim

/-! ### Section 3: Canonical Expanding-AP Product Space and Measure -/

/-- Canonical probability space of infinitely many independent APs `(h_m, W_{p,m})_{m : ℕ}`. -/
abbrev ExpandingAPPilotSpace (K τt N : ℕ) : Type :=
  ℕ → (Fin K → Fin N → ℂ) × Matrix (Fin N) (Fin τt) ℂ

/-- Canonical product probability measure `Measure.infinitePi` over AP index `m : ℕ`. -/
noncomputable def expandingAPPilotMeasure (K τt N : ℕ) :
    Measure (ExpandingAPPilotSpace K τt N) :=
  Measure.infinitePi fun _ : ℕ ↦
    (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1).prod
      (stdComplexGaussianMatrix N τt)

lemma expandingAPPilotMeasure_def (K τt N : ℕ) :
    expandingAPPilotMeasure K τt N = Measure.infinitePi fun _ : ℕ ↦
      (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1).prod
        (stdComplexGaussianMatrix N τt) := (rfl)

instance isProbabilityMeasure_expandingAPPilotMeasure (K τt N : ℕ) :
    IsProbabilityMeasure (expandingAPPilotMeasure K τt N) := by
  rw [expandingAPPilotMeasure_def]; infer_instance

/-- Canonical expanding-network space including AP pilots, UE symbols `x_{c,k}`, sensing
symbols `x_{r,ml}`, and UE receiver noise `n_k`. -/
abbrev ExpandingAPSpace (K L τt N : ℕ) : Type :=
  ExpandingAPPilotSpace K τt N × (Fin K → ℂ) × (ℕ → Fin L → ℂ) × (Fin K → ℂ)

/-- Product probability measure on `ExpandingAPSpace K L τt N` with symbol measures `μxc`, `μxr`
and `CN(0, I_K)` UE receiver noise. -/
noncomputable def expandingAPMeasure (K L τt N : ℕ) (μxc : Measure (Fin K → ℂ))
    (μxr : Measure (ℕ → Fin L → ℂ)) : Measure (ExpandingAPSpace K L τt N) :=
  (expandingAPPilotMeasure K τt N).prod
    (μxc.prod (μxr.prod (properComplexGaussianMeasure (0 : Fin K → ℂ) 1)))

lemma expandingAPMeasure_def (K L τt N : ℕ) (μxc : Measure (Fin K → ℂ))
    (μxr : Measure (ℕ → Fin L → ℂ)) : expandingAPMeasure K L τt N μxc μxr =
      (expandingAPPilotMeasure K τt N).prod
        (μxc.prod (μxr.prod (properComplexGaussianMeasure (0 : Fin K → ℂ) 1))) := (rfl)

instance isProbabilityMeasure_expandingAPMeasure (K L τt N : ℕ) (μxc : Measure (Fin K → ℂ))
    (μxr : Measure (ℕ → Fin L → ℂ)) [IsProbabilityMeasure μxc] [IsProbabilityMeasure μxr] :
    IsProbabilityMeasure (expandingAPMeasure K L τt N μxc μxr) := by
  rw [expandingAPMeasure_def]; infer_instance

private lemma measurePreserving_apMap {n K τt N : ℕ} (g : Fin n → ℕ) (hg : Function.Injective g) :
    MeasurePreserving (fun (ω : ExpandingAPPilotSpace K τt N) (i : Fin n) ↦ ω (g i))
      (expandingAPPilotMeasure K τt N) (uplinkPilotMeasure n K τt N) := by
  refine ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (g i), ?_⟩
  let μAP := (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1).prod
    (stdComplexGaussianMatrix N τt)
  rw [expandingAPPilotMeasure_def, uplinkPilotMeasure_def,
    ← Measure.infinitePi_eq_pi (μ := fun _ : Fin n ↦ μAP)]
  exact Measure.map_infinitePi_infinitePi_of_inj hg

/-- Finite-prefix projection `ExpandingAPPilotSpace K τt N → UplinkPilotSpace M K τt N`. -/
def truncAP (M : ℕ) {K τt N : ℕ} (ω : ExpandingAPPilotSpace K τt N) :
    UplinkPilotSpace M K τt N := fun m ↦ ω m.val

lemma truncAP_def (M : ℕ) {K τt N : ℕ} (ω : ExpandingAPPilotSpace K τt N) :
    truncAP M ω = fun m ↦ ω m.val := (rfl)

@[fun_prop] lemma measurable_truncAP (M K τt N : ℕ) :
    Measurable (truncAP M : ExpandingAPPilotSpace K τt N → UplinkPilotSpace M K τt N) :=
  measurable_pi_iff.mpr fun m ↦ measurable_pi_apply m.val

theorem measurePreserving_truncAP (M K τt N : ℕ) :
    MeasurePreserving (truncAP M) (expandingAPPilotMeasure K τt N)
      (uplinkPilotMeasure M K τt N) := measurePreserving_apMap Fin.val Fin.val_injective

/-- Single-AP slice embedding `ExpandingAPPilotSpace K τt N → UplinkPilotSpace 1 K τt N`. -/
def apSlice (m : ℕ) {K τt N : ℕ} (ω : ExpandingAPPilotSpace K τt N) :
    UplinkPilotSpace 1 K τt N := fun _ ↦ ω m

lemma apSlice_def (m : ℕ) {K τt N : ℕ} (ω : ExpandingAPPilotSpace K τt N) :
    apSlice m ω = fun _ ↦ ω m := (rfl)

@[fun_prop] lemma measurable_apSlice (m K τt N : ℕ) :
    Measurable (apSlice m : ExpandingAPPilotSpace K τt N → UplinkPilotSpace 1 K τt N) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply m

theorem measurePreserving_apSlice (m K τt N : ℕ) :
    MeasurePreserving (apSlice m) (expandingAPPilotMeasure K τt N)
      (uplinkPilotMeasure 1 K τt N) :=
  measurePreserving_apMap (fun _ ↦ m) fun i j _ ↦ Subsingleton.elim i j

theorem iIndepFun_apSlice (K τt N : ℕ) :
    iIndepFun (fun (m : ℕ) (ω : ExpandingAPPilotSpace K τt N) ↦ apSlice m ω)
      (expandingAPPilotMeasure K τt N) :=
  expandingAPPilotMeasure_def K τt N ▸ (iIndepFun_eval_infinitePi _).comp (fun _ x _ ↦ x)
    fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_id

/-- Physical channel vector `g_{mk}` at AP index `m : ℕ` on `ExpandingAPPilotSpace`. -/
noncomputable def apChannelVec {K τt N : ℕ} (β : ℕ → Fin K → ℝ)
    (ω : ExpandingAPPilotSpace K τt N) (m : ℕ) (k : Fin K) : Fin N → ℂ :=
  channelVec (fun _ : Fin 1 ↦ β m) (apSlice m ω) 0 k

lemma apChannelVec_def {K τt N : ℕ} (β : ℕ → Fin K → ℝ) (ω : ExpandingAPPilotSpace K τt N)
    (m : ℕ) (k : Fin K) :
    apChannelVec β ω m k = channelVec (fun _ : Fin 1 ↦ β m) (apSlice m ω) 0 k := (rfl)

@[fun_prop] lemma measurable_apChannelVec {K τt N : ℕ} (β : ℕ → Fin K → ℝ) (m : ℕ) (k : Fin K) :
    Measurable (fun ω : ExpandingAPPilotSpace K τt N ↦ apChannelVec β ω m k) :=
  (measurable_channelVec (fun _ : Fin 1 ↦ β m) 0 k).comp (measurable_apSlice m K τt N)

/-- MMSE channel estimate `ĝ_{mk}` at AP index `m : ℕ` on `ExpandingAPPilotSpace`. -/
noncomputable def apGHat {K τt N : ℕ} (ρt : ℝ) (β : ℕ → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : ExpandingAPPilotSpace K τt N) (m : ℕ) (k : Fin K) :
    Fin N → ℂ := gHat ρt (fun _ : Fin 1 ↦ β m) Φ (apSlice m ω) 0 k

lemma apGHat_def {K τt N : ℕ} (ρt : ℝ) (β : ℕ → Fin K → ℝ) (Φ : Matrix (Fin τt) (Fin K) ℂ)
    (ω : ExpandingAPPilotSpace K τt N) (m : ℕ) (k : Fin K) :
    apGHat ρt β Φ ω m k = gHat ρt (fun _ : Fin 1 ↦ β m) Φ (apSlice m ω) 0 k := (rfl)

@[fun_prop] lemma measurable_apGHat {K τt N : ℕ} (ρt : ℝ) (β : ℕ → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (m : ℕ) (k : Fin K) :
    Measurable (fun ω : ExpandingAPPilotSpace K τt N ↦ apGHat ρt β Φ ω m k) :=
  (measurable_gHat ρt (fun _ : Fin 1 ↦ β m) Φ 0 k).comp (measurable_apSlice m K τt N)

lemma apChannelVec_eq_truncAP {M K τt N : ℕ} (β : ℕ → Fin K → ℝ)
    (ω : ExpandingAPPilotSpace K τt N) (m : Fin M) (k : Fin K) :
    channelVec (fun i : Fin M ↦ β i.val) (truncAP M ω) m k = apChannelVec β ω m.val k := by
  simp only [apChannelVec_def, channelVec_def, apSlice_def, truncAP_def]

lemma apGHat_eq_truncAP {M K τt N : ℕ} (ρt : ℝ) (β : ℕ → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : ExpandingAPPilotSpace K τt N) (m : Fin M) (k : Fin K) :
    gHat ρt (fun i : Fin M ↦ β i.val) Φ (truncAP M ω) m k = apGHat ρt β Φ ω m.val k := by
  ext n; simp only [apGHat_def, gHat_apply, despreadPilot_apply, pilotReception_def,
    channelMatrix_def, channelVec_apply, apSlice_def, truncAP_def]

/-- Channel estimation error `g̃_{mk}` at AP index `m : ℕ` on `ExpandingAPPilotSpace`. -/
noncomputable def apGTilde {K τt N : ℕ} (ρt : ℝ) (β : ℕ → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : ExpandingAPPilotSpace K τt N) (m : ℕ) (k : Fin K) :
    Fin N → ℂ := gTilde ρt (fun _ : Fin 1 ↦ β m) Φ (apSlice m ω) 0 k

lemma apGTilde_def {K τt N : ℕ} (ρt : ℝ) (β : ℕ → Fin K → ℝ) (Φ : Matrix (Fin τt) (Fin K) ℂ)
    (ω : ExpandingAPPilotSpace K τt N) (m : ℕ) (k : Fin K) :
    apGTilde ρt β Φ ω m k = gTilde ρt (fun _ : Fin 1 ↦ β m) Φ (apSlice m ω) 0 k := (rfl)

@[fun_prop] lemma measurable_apGTilde {K τt N : ℕ} (ρt : ℝ) (β : ℕ → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (m : ℕ) (k : Fin K) :
    Measurable (fun ω : ExpandingAPPilotSpace K τt N ↦ apGTilde ρt β Φ ω m k) :=
  (measurable_gTilde ρt (fun _ : Fin 1 ↦ β m) Φ 0 k).comp (measurable_apSlice m K τt N)

lemma apChannelVec_eq_apGHat_add_apGTilde {K τt N : ℕ} (ρt : ℝ) (β : ℕ → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : ExpandingAPPilotSpace K τt N) (m : ℕ) (k : Fin K) :
    apChannelVec β ω m k = apGHat ρt β Φ ω m k + apGTilde ρt β Φ ω m k :=
  channelVec_eq_gHat_add_gTilde ρt (fun _ : Fin 1 ↦ β m) Φ (apSlice m ω) 0 k

/-! ### Section 4: Moment, Variance, and Inner-Product Second-Moment Identities -/

private lemma memLp_eval_of_hasLaw {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {U : Ω → ι → ℂ} {C : Matrix ι ι ℂ}
    (hU : HasLaw U (properComplexGaussianMeasure 0 C) P) (i : ι) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun ω ↦ U ω i) p P := by
  simpa [Function.comp_def] using
    hU.memLp_comp (memLp_apply_properComplexGaussianMeasure 0 C i p hp)

private lemma integral_eval_hasLaw_zero {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {U : Ω → ι → ℂ} {C : Matrix ι ι ℂ}
    (hU : HasLaw U (properComplexGaussianMeasure 0 C) P) (i : ι) : ∫ ω, U ω i ∂P = 0 := by
  have hc := (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).integral_comp_comm
    (IsGaussian.integrable_id (μ := properComplexGaussianMeasure 0 C))
  exact (hU.integral_comp (Continuous.aestronglyMeasurable
    (by fun_prop : Continuous fun z : ι → ℂ ↦ z i))).trans
    (by simpa [integral_id_properComplexGaussianMeasure] using hc)

private lemma integral_eval_mul_conj_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {N : ℕ} {U : Ω → Fin N → ℂ} {v : ℝ} (hv : 0 ≤ v)
    (hU : HasLaw U (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v : ℂ) • 1)) P)
    (i j : Fin N) : ∫ ω, U ω i * star (U ω j) ∂P = if i = j then (v : ℂ) else 0 := by
  have hc : ∫ ω, U ω i * star (U ω j) ∂P = ∫ z : Fin N → ℂ, z i * star (z j)
      ∂properComplexGaussianMeasure 0 ((v : ℂ) • 1) := by
    simpa [Function.comp_def] using hU.integral_comp (Continuous.aestronglyMeasurable
      (by fun_prop : Continuous fun z : Fin N → ℂ ↦ z i * star (z j)))
  have hij := integral_mul_conj_sub_properComplexGaussianMeasure 0
    (Matrix.PosDef.one.posSemidef.smul (Complex.zero_le_real.mpr hv)) i j
  simp only [Pi.zero_apply, sub_zero, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hij
  exact hc.trans (by simpa using hij)

private lemma cov_complexGaussian_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ℝ}
    (hv : 0 ≤ v) (idx₁ idx₂ : ι ⊕ ι) :
    let ν := properComplexGaussianMeasure (0 : ι → ℂ) ((v : ℂ) • (1 : Matrix ι ι ℂ))
    cov[fun z : ι → ℂ ↦ (complexToRealEuclidean ι z) idx₁,
        fun z : ι → ℂ ↦ (complexToRealEuclidean ι z) idx₂; ν] =
      complexGaussianRealCovariance ((v : ℂ) • (1 : Matrix ι ι ℂ)) idx₁ idx₂ := by
  intro ν
  have hlaw : HasLaw (complexToRealEuclidean ι) (multivariateGaussian (complexToRealEuclidean ι 0)
      (complexGaussianRealCovariance ((v : ℂ) • 1))) ν := by
    simpa only [id_eq] using
      (HasLaw.id (μ := ν)).complexToRealEuclidean_properComplexGaussianMeasure
  rw [hlaw.covariance_fun_comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) idx₁).aemeasurable
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) idx₂).aemeasurable,
    covariance_eval_multivariateGaussian ((posSemidef_complexGaussianRealCovariance_iff
      ((v : ℂ) • (1 : Matrix ι ι ℂ))).2
        (Matrix.PosDef.one.posSemidef.smul (Complex.zero_le_real.mpr hv)))]

/-- Under `CN(0, v I)`, each coordinate's real and imaginary parts are independent
`gaussianReal 0 (v / 2)`. -/
theorem properComplexGaussian_coord_re_im {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ℝ} (hv : 0 ≤ v) (i : ι) :
    let ν := properComplexGaussianMeasure (0 : ι → ℂ) ((v : ℂ) • (1 : Matrix ι ι ℂ))
    (fun z : ι → ℂ ↦ (z i).re) ⟂ᵢ[ν] (fun z : ι → ℂ ↦ (z i).im) ∧
      HasLaw (fun z : ι → ℂ ↦ (z i).re) (gaussianReal 0 (v / 2).toNNReal) ν ∧
      HasLaw (fun z : ι → ℂ ↦ (z i).im) (gaussianReal 0 (v / 2).toNNReal) ν := by
  intro ν
  let L : (ι → ℂ) →L[ℝ] ℝ × ℝ :=
    ((ContinuousLinearMap.proj (Sum.inl i) : (ι ⊕ ι → ℝ) →L[ℝ] ℝ).prod
      (ContinuousLinearMap.proj (Sum.inr i) : (ι ⊕ ι → ℝ) →L[ℝ] ℝ)).comp
      (complexToRealPi ι).toContinuousLinearMap
  have hgauss : HasGaussianLaw (fun z : ι → ℂ ↦ ((z i).re, (z i).im)) ν := by
    have hg := (IsGaussian.hasGaussianLaw_id (μ := ν)).map_fun L
    rwa [show (fun z : ι → ℂ ↦ ((z i).re, (z i).im)) = fun ω ↦ L (id ω) from by
      ext z <;> simp [L, complexToRealPi_apply]]
  have hc_re (z : ι → ℂ) : (z i).re = (complexToRealEuclidean ι z) (Sum.inl i) := by
    rw [complexToRealEuclidean_apply]; rfl
  have hc_im (z : ι → ℂ) : (z i).im = (complexToRealEuclidean ι z) (Sum.inr i) := by
    rw [complexToRealEuclidean_apply]; rfl
  have hm_z : Integrable (fun z : ι → ℂ ↦ z i) ν :=
    (memLp_apply_properComplexGaussianMeasure 0 ((v : ℂ) • 1) i 1 (by simp)).integrable le_rfl
  have hzero : ∫ z : ι → ℂ, z i ∂ν = 0 := integral_eval_hasLaw_zero (HasLaw.id (μ := ν)) i
  have hvar (idx : ι ⊕ ι) : Var[fun z : ι → ℂ ↦ (complexToRealEuclidean ι z) idx; ν] =
      complexGaussianRealCovariance ((v : ℂ) • 1) idx idx := by
    have hae : AEMeasurable (fun z : ι → ℂ ↦ (complexToRealEuclidean ι z) idx) ν :=
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) idx).comp
        (complexToRealEuclidean ι).continuous).aemeasurable
    rw [← covariance_self hae, cov_complexGaussian_coord hv]
  have hm_re : ν[fun z : ι → ℂ ↦ (z i).re] = 0 := by
    simpa [Complex.reCLM_apply, hzero] using Complex.reCLM.integral_comp_comm hm_z
  have hm_im : ν[fun z : ι → ℂ ↦ (z i).im] = 0 := by
    simpa [Complex.imCLM_apply, hzero] using Complex.imCLM.integral_comp_comm hm_z
  refine ⟨hgauss.indepFun_of_covariance_eq_zero ?_,
    ⟨hgauss.fst.aemeasurable, ?_⟩, ⟨hgauss.snd.aemeasurable, ?_⟩⟩
  · simp_rw [hc_re, hc_im]
    rw [cov_complexGaussian_coord hv, complexGaussianRealCovariance_inl_inr]; simp
  · rw [hgauss.fst.map_eq_gaussianReal, hm_re]; simp_rw [hc_re]
    rw [hvar (Sum.inl i), complexGaussianRealCovariance_inl_inl]; simp
  · rw [hgauss.snd.map_eq_gaussianReal, hm_im]; simp_rw [hc_im]
    rw [hvar (Sum.inr i), complexGaussianRealCovariance_inr_inr]; simp

/-- Fourth coordinate moment `E[‖z_i‖^4] = 2 v^2` under `CN(0, v I)`. -/
theorem integral_norm_pow_four_properComplexGaussianMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] {v : ℝ} (hv : 0 ≤ v) (i : ι) :
    ∫ z : ι → ℂ, ‖z i‖ ^ 4
        ∂properComplexGaussianMeasure (0 : ι → ℂ) ((v : ℂ) • (1 : Matrix ι ι ℂ)) = 2 * v ^ 2 := by
  let ν := properComplexGaussianMeasure (0 : ι → ℂ) ((v : ℂ) • (1 : Matrix ι ι ℂ))
  obtain ⟨hind, hre, him⟩ := properComplexGaussian_coord_re_im hv i
  have hcoe : ((v / 2).toNNReal : ℝ) = v / 2 := Real.coe_toNNReal _ (by positivity)
  have hmom {f : (ι → ℂ) → ℝ} (hf : HasLaw f (gaussianReal 0 (v / 2).toNNReal) ν) :
      ∫ z, f z ^ 2 ∂ν = v / 2 ∧ ∫ z, f z ^ 4 ∂ν = 3 * (v / 2) ^ 2 :=
    ⟨by simpa [hcoe] using (hf.integral_comp (Continuous.aestronglyMeasurable (by fun_prop :
        Continuous fun x : ℝ ↦ x ^ 2))).trans (integral_sq_gaussianReal 0 _),
     (hf.integral_comp (Continuous.aestronglyMeasurable (by fun_prop :
        Continuous fun x : ℝ ↦ x ^ 4))).trans (by
        simpa [sub_zero, hcoe] using integral_sub_pow_four_gaussianReal 0 (v / 2).toNNReal)⟩
  have hint_p {f : (ι → ℂ) → ℝ} (hf : MemLp f 4 ν) :
      Integrable (fun z ↦ f z ^ 4) ν ∧ Integrable (fun z ↦ f z ^ 2) ν :=
    ⟨by simpa only [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs] using
        hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0),
      by simpa using (hf.mono_exponent (by norm_num)).integrable_norm_pow two_ne_zero⟩
  obtain ⟨hx2, hx4⟩ := hmom hre; obtain ⟨hy2, hy4⟩ := hmom him
  have hmz := memLp_apply_properComplexGaussianMeasure 0 ((v : ℂ) • 1) i 4 (by simp)
  obtain ⟨hix4, hix2⟩ := hint_p (by simpa [ν, RCLike.re_eq_complex_re] using hmz.re)
  obtain ⟨hiy4, hiy2⟩ := hint_p (by simpa [ν, RCLike.im_eq_complex_im] using hmz.im)
  have hind2 := hind.comp (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).measurable
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).measurable
  have hi_prod : Integrable (fun z : ι → ℂ ↦ (z i).re ^ 2 * (z i).im ^ 2) ν := by
    simpa [ν, Function.comp_def, Pi.mul_def] using hind2.integrable_mul hix2 hiy2
  have hxy : ∫ z : ι → ℂ, (z i).re ^ 2 * (z i).im ^ 2 ∂ν = (v / 2) ^ 2 := by
    have hmul := hind2.integral_fun_mul_eq_mul_integral
      hix2.aestronglyMeasurable hiy2.aestronglyMeasurable
    dsimp only [Function.comp_def] at hmul; rw [hmul, hx2, hy2, sq]
  have ha1 := integral_add (hix4.add (hi_prod.const_mul 2)) hiy4
  have ha2 := integral_add hix4 (hi_prod.const_mul 2)
  simp only [Pi.add_apply] at ha1 ha2
  change ∫ z : ι → ℂ, ‖z i‖ ^ 4 ∂ν = 2 * v ^ 2
  rw [show (fun z : ι → ℂ ↦ ‖z i‖ ^ 4) =
      fun z ↦ (z i).re ^ 4 + 2 * ((z i).re ^ 2 * (z i).im ^ 2) + (z i).im ^ 4 from funext
    fun z ↦ by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.sq_norm,
      Complex.normSq_apply]; ring, ha1, ha2, integral_const_mul, hx4, hxy, hy4]; ring

private lemma integral_sq_sum_of_iIndepFun_mean_zero {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] {Y : ι → Ω → ℝ}
    (hmem : ∀ i, MemLp (Y i) 2 P) (hind : iIndepFun Y P) (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) :
    ∫ ω, (∑ i : ι, Y i ω) ^ 2 ∂P = ∑ i : ι, ∫ ω, (Y i ω) ^ 2 ∂P := by
  have hsum_mean : P[fun ω ↦ ∑ i : ι, Y i ω] = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hmem i).integrable (by norm_num)]; simp [hmean]
  rw [← variance_of_integral_eq_zero (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    (hmem i).aestronglyMeasurable.aemeasurable) hsum_mean, variance_fun_sum hmem]
  refine Finset.sum_congr rfl fun i₁ _ ↦ (Finset.sum_eq_single i₁ (fun i₂ _ h21 ↦
    (hind.indepFun h21.symm).covariance_eq_zero (hmem i₁) (hmem i₂)) (by simp)).trans ?_
  rw [covariance_self (hmem i₁).aestronglyMeasurable.aemeasurable,
    variance_of_integral_eq_zero (hmem i₁).aestronglyMeasurable.aemeasurable (hmean i₁)]

private lemma integral_norm_sq_sum_of_iIndepFun_mean_zero {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] {Z : ι → Ω → ℂ}
    (hmem : ∀ i, MemLp (Z i) 2 P) (hind : iIndepFun Z P) (hmean : ∀ i, ∫ ω, Z i ω ∂P = 0) :
    ∫ ω, ‖∑ i : ι, Z i ω‖ ^ 2 ∂P = ∑ i : ι, ∫ ω, ‖Z i ω‖ ^ 2 ∂P := by
  have hm_re (i : ι) : MemLp (fun ω ↦ (Z i ω).re) 2 P := by
    simpa [RCLike.re_eq_complex_re] using (hmem i).re
  have hm_im (i : ι) : MemLp (fun ω ↦ (Z i ω).im) 2 P := by
    simpa [RCLike.im_eq_complex_im] using (hmem i).im
  have hi_sq {W : Ω → ℝ} (hW : MemLp W 2 P) : Integrable (fun ω ↦ W ω ^ 2) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using hW.integrable_norm_pow two_ne_zero
  have hre := integral_sq_sum_of_iIndepFun_mean_zero hm_re (hind.comp (fun _ z ↦ z.re)
    fun _ ↦ Complex.continuous_re.measurable) fun i ↦ by
      simpa [Complex.reCLM_apply, hmean i] using
        Complex.reCLM.integral_comp_comm ((hmem i).integrable one_le_two)
  have him := integral_sq_sum_of_iIndepFun_mean_zero hm_im (hind.comp (fun _ z ↦ z.im)
    fun _ ↦ Complex.continuous_im.measurable) fun i ↦ by
      simpa [Complex.imCLM_apply, hmean i] using
        Complex.imCLM.integral_comp_comm ((hmem i).integrable one_le_two)
  simp_rw [fun ω : Ω ↦ show ‖∑ i : ι, Z i ω‖ ^ 2 = (∑ i, (Z i ω).re) ^ 2 +
    (∑ i, (Z i ω).im) ^ 2 from by rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum,
      Complex.im_sum, sq, sq]]
  rw [integral_add (hi_sq (memLp_finsetSum Finset.univ fun i _ ↦ hm_re i))
    (hi_sq (memLp_finsetSum Finset.univ fun i _ ↦ hm_im i)), hre, him, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show (fun ω : Ω ↦ ‖Z i ω‖ ^ 2) = fun ω ↦ (Z i ω).re ^ 2 + (Z i ω).im ^ 2 from funext
      fun ω ↦ by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq],
      integral_add (hi_sq (hm_re i)) (hi_sq (hm_im i))]

private lemma iIndepFun_eval_properComplexGaussianMeasure_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {v : ℝ} (hv : 0 ≤ v) :
    iIndepFun (fun (i : ι) (z : ι → ℂ) ↦ z i)
      (properComplexGaussianMeasure (0 : ι → ℂ) ((v : ℂ) • (1 : Matrix ι ι ℂ))) := by
  let ν := properComplexGaussianMeasure (0 : ι → ℂ) ((v : ℂ) • (1 : Matrix ι ι ℂ))
  let X (i : ι) (b : Bool) (z : ι → ℂ) : ℝ := if b then (z i).re else (z i).im
  let L : (ι → ℂ) →L[ℝ] (ι → Bool → ℝ) := ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.pi fun b ↦ if b then (Complex.reCLM.comp (ContinuousLinearMap.proj i))
      else (Complex.imCLM.comp (ContinuousLinearMap.proj i))
  have hX_gauss : HasGaussianLaw (fun z i b ↦ X i b z) ν := by
    have hg := (IsGaussian.hasGaussianLaw_id (μ := ν)).map_fun L
    rwa [show (fun z i b ↦ X i b z) = fun ω ↦ L (id ω) from by ext z i b; cases b <;> simp [L, X]]
  have hcov : ∀ i j : ι, i ≠ j → ∀ b₁ b₂ : Bool, cov[X i b₁, X j b₂; ν] = 0 := by
    intro i j hij b₁ b₂
    have hx (k : ι) (b : Bool) :
        X k b = fun z ↦ (complexToRealEuclidean ι z) (cond b (Sum.inl k) (Sum.inr k)) := by
      ext z; cases b <;> simp [X, complexToRealEuclidean_apply]
    rw [hx i b₁, hx j b₂, cov_complexGaussian_coord hv]; cases b₁ <;> cases b₂ <;> simp [hij]
  have hcomp := (HasGaussianLaw.iIndepFun_of_covariance_eval hX_gauss hcov).comp
    (fun (_ : ι) (p : Bool → ℝ) ↦ (p true : ℂ) + (p false : ℂ) * Complex.I) fun _ ↦ by fun_prop
  convert hcomp using 2; ext z; simp [X, Complex.re_add_im]

private lemma integral_norm_sq_dotProduct_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {N : ℕ} {U : Ω → Fin N → ℂ} {v : ℝ} (hv : 0 ≤ v)
    (hU : HasLaw U (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v : ℂ) • 1)) P)
    (u : Fin N → ℂ) : ∫ ω, ‖star (U ω) ⬝ᵥ u‖ ^ 2 ∂P = v * ∑ n : Fin N, ‖u n‖ ^ 2 := by
  let ν : Measure (Fin N → ℂ) := properComplexGaussianMeasure 0 ((v : ℂ) • 1)
  let Z (n : Fin N) (z : Fin N → ℂ) : ℂ := star (z n) * u n
  have hmem (n : Fin N) : MemLp (Z n) 2 ν :=
    (memLp_apply_properComplexGaussianMeasure 0 ((v : ℂ) • 1) n 2 (by simp)).star.mul_const (u n)
  have hind : iIndepFun Z ν := (iIndepFun_eval_properComplexGaussianMeasure_one hv).comp
    (fun (n : Fin N) (w : ℂ) ↦ star w * u n) fun _ ↦ by fun_prop
  have hmean (n : Fin N) : ∫ z : Fin N → ℂ, Z n z ∂ν = 0 := by
    have h0 : ∫ z : Fin N → ℂ, z n ∂ν = 0 := integral_eval_hasLaw_zero (HasLaw.id (μ := ν)) n
    simp only [Z, Complex.star_def, integral_mul_const, integral_conj, h0, map_zero, zero_mul]
  rw [show ∫ ω, ‖star (U ω) ⬝ᵥ u‖ ^ 2 ∂P = ∫ z : Fin N → ℂ, ‖star z ⬝ᵥ u‖ ^ 2 ∂ν from by
      simpa [Function.comp_def, ν] using hU.integral_comp (Continuous.aestronglyMeasurable
        (by fun_prop : Continuous fun z : Fin N → ℂ ↦ ‖star z ⬝ᵥ u‖ ^ 2)),
    show (fun z : Fin N → ℂ ↦ ‖star z ⬝ᵥ u‖ ^ 2) = fun z ↦ ‖∑ n, Z n z‖ ^ 2 from rfl,
    integral_norm_sq_sum_of_iIndepFun_mean_zero hmem hind hmean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only [Z]; simp_rw [norm_mul, norm_star, mul_pow, integral_mul_const]
  rw [show ∫ z : Fin N → ℂ, ‖z n‖ ^ 2 ∂ν = v from by
    simpa [ν] using integral_norm_sq_sub_eval_properComplexGaussianMeasure 0
      (Matrix.PosDef.one.posSemidef.smul (Complex.zero_le_real.mpr hv)) n, mul_comm]

private lemma integral_norm_sq_dotProduct_of_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {N : ℕ} {U V : Ω → Fin N → ℂ} {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hUV : U ⟂ᵢ[P] V)
    (hU : HasLaw U (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v₁ : ℂ) • 1)) P)
    (hV : HasLaw V (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v₂ : ℂ) • 1)) P) :
    ∫ ω, ‖star (U ω) ⬝ᵥ V ω‖ ^ 2 ∂P = (N : ℝ) * v₁ * v₂ := by
  have hmemU (n : Fin N) := memLp_eval_of_hasLaw hU n 2 (by simp)
  have hmemV (n : Fin N) := memLp_eval_of_hasLaw hV n 2 (by simp)
  have hiU (n₁ n₂ : Fin N) := (hmemU n₁).star.integrable_mul (hmemU n₂)
  have hiV (n₁ n₂ : Fin N) := (hmemV n₁).integrable_mul (hmemV n₂).star
  have hind (n₁ n₂ : Fin N) :
      (fun ω ↦ star (U ω n₁) * U ω n₂) ⟂ᵢ[P] (fun ω ↦ V ω n₁ * star (V ω n₂)) := by
    simpa [Function.comp_def] using hUV.comp
      (by fun_prop : Continuous fun z : Fin N → ℂ ↦ star (z n₁) * z n₂).measurable
      (by fun_prop : Continuous fun z : Fin N → ℂ ↦ z n₁ * star (z n₂)).measurable
  have hsplit (n₁ n₂ : Fin N) (ω : Ω) : (star (U ω n₁) * V ω n₁) *
      star (star (U ω n₂) * V ω n₂) = (star (U ω n₁) * U ω n₂) * (V ω n₁ * star (V ω n₂)) := by
    simp only [star_mul, star_star]; ring
  have hint (n₁ n₂ : Fin N) : Integrable (fun ω ↦
      (star (U ω n₁) * V ω n₁) * star (star (U ω n₂) * V ω n₂)) P := by
    simp_rw [hsplit]; exact (hind n₁ n₂).integrable_mul (hiU n₁ n₂) (hiV n₁ n₂)
  have hterm (n₁ n₂ : Fin N) : ∫ ω, (star (U ω n₁) * V ω n₁) * star (star (U ω n₂) * V ω n₂) ∂P =
      if n₁ = n₂ then (v₁ * v₂ : ℂ) else 0 := by
    simp_rw [hsplit]
    rw [(hind n₁ n₂).integral_fun_mul_eq_mul_integral (hiU n₁ n₂).aestronglyMeasurable
        (hiV n₁ n₂).aestronglyMeasurable,
      show ∫ ω, star (U ω n₁) * U ω n₂ ∂P = if n₂ = n₁ then (v₁ : ℂ) else 0 from by
        simpa [mul_comm] using integral_eval_mul_conj_of_hasLaw hv₁ hU n₂ n₁,
      integral_eval_mul_conj_of_hasLaw hv₂ hV n₁ n₂]
    by_cases h12 : n₁ = n₂ <;> simp [h12, eq_comm]
  have hc : (∫ ω, ((‖star (U ω) ⬝ᵥ V ω‖ ^ 2 : ℝ) : ℂ) ∂P) = ((N : ℝ) * v₁ * v₂ : ℂ) := by
    have hdot (ω : Ω) : ((‖star (U ω) ⬝ᵥ V ω‖ ^ 2 : ℝ) : ℂ) = ∑ n₁ : Fin N, ∑ n₂ : Fin N,
        (star (U ω n₁) * V ω n₁) * star (star (U ω n₂) * V ω n₂) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
      change (∑ n₁, star (U ω n₁) * V ω n₁) * star (∑ n₂, star (U ω n₂) * V ω n₂) = _
      rw [star_sum, Finset.sum_mul_sum]
    simp_rw [hdot]; rw [integral_finsetSum Finset.univ fun n₁ _ ↦
      integrable_finsetSum Finset.univ fun n₂ _ ↦ hint n₁ n₂]
    simp_rw [integral_finsetSum Finset.univ fun n₂ _ ↦ hint _ n₂, hterm]; simp [mul_assoc]
  exact Complex.ofReal_injective
    ((integral_ofReal (f := fun ω ↦ ‖star (U ω) ⬝ᵥ V ω‖ ^ 2)).symm.trans (by simpa using hc))

private lemma integral_norm_sq_dotProduct_self_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {N : ℕ} {U : Ω → Fin N → ℂ} {v : ℝ} (hv : 0 ≤ v)
    (hU : HasLaw U (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v : ℂ) • 1)) P) :
    ∫ ω, ‖star (U ω) ⬝ᵥ U ω - ((N : ℝ) * v : ℂ)‖ ^ 2 ∂P = (N : ℝ) * v ^ 2 := by
  let ν : Measure (Fin N → ℂ) := properComplexGaussianMeasure 0 ((v : ℂ) • 1)
  rw [show ∫ ω, ‖star (U ω) ⬝ᵥ U ω - ((N : ℝ) * v : ℂ)‖ ^ 2 ∂P =
      ∫ z : Fin N → ℂ, ‖star z ⬝ᵥ z - ((N : ℝ) * v : ℂ)‖ ^ 2 ∂ν from by
    simpa [Function.comp_def, ν] using hU.integral_comp (Continuous.aestronglyMeasurable
      (by fun_prop : Continuous fun z : Fin N → ℂ ↦ ‖star z ⬝ᵥ z - ((N : ℝ) * v : ℂ)‖ ^ 2))]
  have hmem4 (n : Fin N) : MemLp (fun z : Fin N → ℂ ↦ z n) 4 ν :=
    memLp_apply_properComplexGaussianMeasure 0 ((v : ℂ) • 1) n 4 (by simp)
  have hi4 (n : Fin N) : Integrable (fun z : Fin N → ℂ ↦ ‖z n‖ ^ 4) ν := by
    simpa using (hmem4 n).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  have hi2 (n : Fin N) : Integrable (fun z : Fin N → ℂ ↦ ‖z n‖ ^ 2) ν := by
    simpa using ((hmem4 n).mono_exponent (by norm_num)).integrable_norm_pow two_ne_zero
  have hsq_eq (n : Fin N) : (fun z : Fin N → ℂ ↦ (‖z n‖ ^ 2 - v) ^ 2) =
      fun z ↦ ‖z n‖ ^ 4 - 2 * v * ‖z n‖ ^ 2 + v ^ 2 := funext fun _ ↦ by ring
  have hval (n : Fin N) : ∫ z : Fin N → ℂ, ‖z n‖ ^ 2 ∂ν = v := by
    simpa [ν] using integral_norm_sq_sub_eval_properComplexGaussianMeasure 0
      (Matrix.PosDef.one.posSemidef.smul (Complex.zero_le_real.mpr hv)) n
  have hdot (z : Fin N → ℂ) :
      ‖star z ⬝ᵥ z - ((N : ℝ) * v : ℂ)‖ ^ 2 = (∑ n : Fin N, (‖z n‖ ^ 2 - v)) ^ 2 := by
    rw [show star z ⬝ᵥ z - ((N : ℝ) * v : ℂ) = ((∑ n : Fin N, (‖z n‖ ^ 2 - v) : ℝ) : ℂ) from by
        simp [dotProduct, Complex.conj_mul', Finset.sum_sub_distrib],
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hterm_int (n : Fin N) : Integrable (fun z : Fin N → ℂ ↦ (‖z n‖ ^ 2 - v) ^ 2) ν := by
    rw [hsq_eq n]; exact ((hi4 n).sub ((hi2 n).const_mul (2 * v))).add (integrable_const _)
  have hmean (n : Fin N) : ∫ z : Fin N → ℂ, (‖z n‖ ^ 2 - v) ∂ν = 0 := by
    rw [integral_sub (hi2 n) (integrable_const _), hval n, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  simp_rw [hdot]
  rw [integral_sq_sum_of_iIndepFun_mean_zero (fun n ↦ (memLp_two_iff_integrable_sq
      (by fun_prop : Continuous _).aestronglyMeasurable).mpr (hterm_int n))
    ((iIndepFun_eval_properComplexGaussianMeasure_one hv).comp (fun _ z ↦ ‖z‖ ^ 2 - v)
      fun _ ↦ by fun_prop) hmean]
  have hsq_term (n : Fin N) : ∫ z : Fin N → ℂ, (‖z n‖ ^ 2 - v) ^ 2 ∂ν = v ^ 2 := by
    have ha1 := integral_add ((hi4 n).sub ((hi2 n).const_mul (2 * v))) (integrable_const (v ^ 2))
    have ha2 := integral_sub (hi4 n) ((hi2 n).const_mul (2 * v))
    simp only [Pi.sub_apply] at ha1 ha2; rw [hsq_eq n, ha1, ha2, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_norm_pow_four_properComplexGaussianMeasure hv n, hval n]; ring
  simp [hsq_term]

private lemma hasLaw_apChannelVec {K τt N : ℕ} {β : ℕ → Fin K → ℝ} (hβ : ∀ m k, 0 ≤ β m k)
    (m : ℕ) (k : Fin K) :
    HasLaw (fun ω : ExpandingAPPilotSpace K τt N ↦ apChannelVec β ω m k)
      (properComplexGaussianMeasure (0 : Fin N → ℂ) ((β m k : ℂ) • 1))
      (expandingAPPilotMeasure K τt N) := by
  let A : Matrix (Fin N) (Fin N) ℂ := (Real.sqrt (β m k) : ℂ) • 1
  have haff := (hasLaw_smallScaleFading (M := 1) (K := K) (τt := τt) (N := N) 0 k)
    |>.affine_properComplexGaussianMeasure Matrix.PosDef.one.posSemidef A 0
  rw [show (fun ω ↦ A *ᵥ smallScaleFading ω 0 k + 0) =
      fun ω ↦ channelVec (fun _ : Fin 1 ↦ β m) ω 0 k from funext fun ω ↦ funext fun n ↦ by
        simp [A, channelVec_apply, smallScaleFading_apply, Matrix.smul_mulVec],
    show A * 1 * Aᴴ = (β m k : ℂ) • 1 from by
      ext i j; by_cases hij : i = j <;>
        simp [A, hij, ← Complex.ofReal_mul, Real.mul_self_sqrt (hβ m k)],
    Matrix.mulVec_zero, add_zero] at haff
  exact haff.comp (measurePreserving_apSlice m K τt N).hasLaw

/-! ### Section 5: Case I Convergence in Probability (Eqs. (30)–(34)) -/

/-- General finite-AP downlink received signal at UE `k` under MR precoding (`S m = ∅`,
`W m = Finset.univ`), specializing Eq. `(13)` (`L613–620`) and Eq. `(30)` (`eq:Myk`). -/
noncomputable def mrReceivedSignal {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (d lam : ℝ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (ω : UplinkPilotSpace M K τt N)
    (xc : Fin K → ℂ) (xr : Fin M → Fin L → ℂ) (nk : ℂ) (k : Fin K) : ℂ :=
  (∑ m : Fin M, ((Real.sqrt (a m * ρ * ηc m k) : ℂ) *
    (star (channelVec β ω m k) ⬝ᵥ gHat ρt β Φ ω m k))) * xc k +
  ∑ k' ∈ Finset.univ.erase k, (∑ m : Fin M, ((Real.sqrt (a m * ρ * ηc m k') : ℂ) *
    (star (channelVec β ω m k) ⬝ᵥ gHat ρt β Φ ω m k'))) * xc k' +
  ∑ m : Fin M, ∑ l : Fin L, ((Real.sqrt ((1 - a m) * ρ * ηs m l) : ℂ) *
    (star (channelVec β ω m k) ⬝ᵥ ulaResponse d lam (θ m l) N)) * xr m l + nk

lemma mrReceivedSignal_def {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (d lam : ℝ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (ω : UplinkPilotSpace M K τt N)
    (xc : Fin K → ℂ) (xr : Fin M → Fin L → ℂ) (nk : ℂ) (k : Fin K) :
    mrReceivedSignal ρ ρt β Φ d lam θ a ηc ηs ω xc xr nk k =
      (∑ m : Fin M, ((Real.sqrt (a m * ρ * ηc m k) : ℂ) *
        (star (channelVec β ω m k) ⬝ᵥ gHat ρt β Φ ω m k))) * xc k +
      ∑ k' ∈ Finset.univ.erase k, (∑ m : Fin M, ((Real.sqrt (a m * ρ * ηc m k') : ℂ) *
        (star (channelVec β ω m k) ⬝ᵥ gHat ρt β Φ ω m k'))) * xc k' +
      ∑ m : Fin M, ∑ l : Fin L, ((Real.sqrt ((1 - a m) * ρ * ηs m l) : ℂ) *
        (star (channelVec β ω m k) ⬝ᵥ ulaResponse d lam (θ m l) N)) * xr m l + nk := (rfl)

/-- Algebraic Eq. `(30)` expansion of `mrReceivedSignal` under Case I power
scaling `ρ = E / M_c^2`, `M_c = c M_s`, and equal power control `(29)`. -/
theorem mrReceivedSignal_equalPower_caseI_eq {M K L τt N : ℕ} {ρt E c Ms : ℝ} {Mc : ℕ}
    (β : ℕ → Fin K → ℝ) (Φ : Matrix (Fin τt) (Fin K) ℂ) (d lam : ℝ) (θ : ℕ → Fin L → ℝ)
    (a : ℕ → ℝ) (ω : UplinkPilotSpace M K τt N) (xc : Fin K → ℂ) (xr : Fin M → Fin L → ℂ)
    (nk : ℂ) (k : Fin K) (hE : 0 ≤ E) (hN : 0 < N) (hL : 0 < L) (hc : 0 < c) (hMs : 0 < Ms)
    (hMc : (Mc : ℝ) = c * Ms) (ha : ∀ m, a m = 0 ∨ a m = 1)
    (hγ : ∀ m k', 0 ≤ mmseGain (τt : ℝ) ρt (β m k')) :
    let γ : ℕ → Fin K → ℝ := fun m k' ↦ mmseGain (τt : ℝ) ρt (β m k')
    mrReceivedSignal (E / (Mc : ℝ) ^ 2) ρt (fun m : Fin M ↦ β m.val) Φ d lam
        (fun m : Fin M ↦ θ m.val) (fun m : Fin M ↦ a m.val)
        (equalPowerCom (fun m : Fin M ↦ γ m.val) N) (fun _ _ ↦ equalPowerSen N L)
        ω xc xr nk k =
      (∑ m : Fin M, ((Real.sqrt (ebar E γ a m.val / (N : ℝ)) / (Mc : ℝ) : ℝ) : ℂ) *
        (star (channelVec (fun m : Fin M ↦ β m.val) ω m k) ⬝ᵥ
          gHat ρt (fun m : Fin M ↦ β m.val) Φ ω m k)) * xc k +
      ∑ k' ∈ Finset.univ.erase k,
        (∑ m : Fin M, ((Real.sqrt (ebar E γ a m.val / (N : ℝ)) / (Mc : ℝ) : ℝ) : ℂ) *
          (star (channelVec (fun m : Fin M ↦ β m.val) ω m k) ⬝ᵥ
            gHat ρt (fun m : Fin M ↦ β m.val) Φ ω m k')) * xc k' +
      ∑ m : Fin M, ∑ l : Fin L,
        ((Real.sqrt ((1 - a m.val) * E / ((N : ℝ) * (L : ℝ))) / (c * Ms) : ℝ) : ℂ) *
          (star (channelVec (fun m : Fin M ↦ β m.val) ω m k) ⬝ᵥ
            ulaResponse d lam (θ m.val l) N) * xr m l + nk := by
  intro γ; have hMc_pos : (0 : ℝ) < (Mc : ℝ) := hMc.symm ▸ mul_pos hc hMs
  have ha01 (m : ℕ) : 0 ≤ a m ∧ 0 ≤ 1 - a m := by rcases ha m with h | h <;> rw [h] <;> norm_num
  have hcom (m : Fin M) (k' : Fin K) : Real.sqrt (a m.val * (E / (Mc : ℝ) ^ 2) *
      equalPowerCom (fun m : Fin M ↦ γ m.val) N m k') =
      Real.sqrt (ebar E γ a m.val / (N : ℝ)) / (Mc : ℝ) := by
    rw [equalPowerCom_apply, ebar_def, show a m.val * (E / (Mc : ℝ) ^ 2) * (1 / ((N : ℝ) *
        ∑ j : Fin K, γ m.val j)) = ((a m.val * E / ∑ j : Fin K, γ m.val j) / (N : ℝ)) /
        (Mc : ℝ) ^ 2 by ring, Real.sqrt_div (div_nonneg (div_nonneg (mul_nonneg (ha01 m.val).1 hE)
        (Finset.sum_nonneg fun j _ ↦ hγ m.val j)) (Nat.cast_nonneg N)), Real.sqrt_sq hMc_pos.le]
  have hsen (m : Fin M) : Real.sqrt ((1 - a m.val) * (E / (Mc : ℝ) ^ 2) * equalPowerSen N L) =
      Real.sqrt ((1 - a m.val) * E / ((N : ℝ) * (L : ℝ))) / (c * Ms) := by
    rw [equalPowerSen_def, hMc, show (1 - a m.val) * (E / (c * Ms) ^ 2) *
        (1 / ((N : ℝ) * (L : ℝ))) = ((1 - a m.val) * E / ((N : ℝ) * (L : ℝ))) / (c * Ms) ^ 2 by
        ring, Real.sqrt_div (div_nonneg (mul_nonneg (ha01 m.val).2 hE) (by positivity)),
      Real.sqrt_sq (mul_pos hc hMs).le]
  rw [mrReceivedSignal_def]; simp_rw [hcom, hsen]

private lemma indepFun_comp_apSlice {K τt N : ℕ} {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (m : ℕ) {f : UplinkPilotSpace 1 K τt N → α}
    {g : UplinkPilotSpace 1 K τt N → β} (hf : Measurable f) (hg : Measurable g)
    (hind : f ⟂ᵢ[uplinkPilotMeasure 1 K τt N] g) :
    (fun ω : ExpandingAPPilotSpace K τt N ↦ f (apSlice m ω)) ⟂ᵢ[expandingAPPilotMeasure K τt N]
      (fun ω : ExpandingAPPilotSpace K τt N ↦ g (apSlice m ω)) := by
  have hmp := measurePreserving_apSlice m K τt N
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable] at hind
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (hf.comp hmp.measurable).aemeasurable (hg.comp hmp.measurable).aemeasurable).mpr ?_
  change Measure.map ((fun y ↦ (f y, g y)) ∘ apSlice m) _ = _
  rwa [← Measure.map_map (hf.prodMk hg) hmp.measurable, ← Measure.map_map hf hmp.measurable,
    ← Measure.map_map hg hmp.measurable, hmp.map_eq]

private lemma indepFun_apChannelVec_apGHat_of_ne {K τt N : ℕ} (ρt : ℝ) (β : ℕ → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (m : ℕ) {k k' : Fin K} (hne : k ≠ k') :
    (fun ω : ExpandingAPPilotSpace K τt N ↦ apChannelVec β ω m k)
      ⟂ᵢ[expandingAPPilotMeasure K τt N]
      (fun ω : ExpandingAPPilotSpace K τt N ↦ apGHat ρt β Φ ω m k') := by
  let S : Finset ((Fin 1 × Fin K) ⊕ (Fin 1 × Fin K)) := {Sum.inl (0, k)}
  let T : Finset ((Fin 1 × Fin K) ⊕ (Fin 1 × Fin K)) := {Sum.inl (0, k'), Sum.inr (0, k')}
  let base (ω : UplinkPilotSpace 1 K τt N) (x : (Fin 1 × Fin K) ⊕ (Fin 1 × Fin K)) : Fin N → ℂ :=
    Sum.elim (fun (p : Fin 1 × Fin K) ω ↦ smallScaleFading ω p.1 p.2)
      (fun (p : Fin 1 × Fin K) ω n ↦ despreadNoise Φ ω p.1 n p.2) x ω
  have hind := (iIndepFun_smallScaleFading_despreadNoise (M := 1) (K := K) (τt := τt)
    (N := N) hΦ).indepFun_finset S T (by simp [S, T, hne]) <| Sum.rec
      (fun p ↦ measurable_smallScaleFading p.1 p.2)
      (fun p ↦ measurable_pi_iff.mpr fun _ ↦
        Matrix.measurable_apply.comp (measurable_despreadNoise Φ p.1))
  let φ (q : ↥S → Fin N → ℂ) := (Real.sqrt (β m k) : ℂ) • q ⟨Sum.inl (0, k), by simp [S]⟩
  let c₁ := mmseWeight (τt : ℝ) ρt (β m k') * Real.sqrt ((τt : ℝ) * ρt) * Real.sqrt (β m k')
  let ψ (q : ↥T → Fin N → ℂ) := (c₁ : ℂ) • q ⟨Sum.inl (0, k'), by simp [T]⟩ +
    (mmseWeight (τt : ℝ) ρt (β m k') : ℂ) • q ⟨Sum.inr (0, k'), by simp [T]⟩
  have hind1 := hind.comp (by fun_prop : Measurable φ) (by fun_prop : Measurable ψ)
  rw [show (φ ∘ fun ω x ↦ base ω x.1) = fun ω ↦ channelVec (fun _ : Fin 1 ↦ β m) ω 0 k from by
      funext ω; ext n; simp [φ, base, channelVec_apply, smallScaleFading_def],
    show (ψ ∘ fun ω x ↦ base ω x.1) = fun ω ↦ gHat ρt (fun _ : Fin 1 ↦ β m) Φ ω 0 k' from by
      funext ω; ext n; rw [gHat_eq_linear ρt (fun _ : Fin 1 ↦ β m) hΦ]
      simp [ψ, c₁, base, smallScaleFading_def, despreadNoise_apply]] at hind1
  exact indepFun_comp_apSlice m (measurable_channelVec _ 0 k) (measurable_gHat _ _ _ 0 k') hind1

private lemma hasLaw_apGHat {K τt N : ℕ} (ρt : ℝ) (β : ℕ → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (hρ : 0 ≤ ρt) {m : ℕ} {k : Fin K}
    (hβ : 0 ≤ β m k) : HasLaw (fun ω : ExpandingAPPilotSpace K τt N ↦ apGHat ρt β Φ ω m k)
      (properComplexGaussianMeasure (0 : Fin N → ℂ)
        ((mmseGain (τt : ℝ) ρt (β m k) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))
      (expandingAPPilotMeasure K τt N) :=
  (hasLaw_gHat (M := 1) (K := K) (τt := τt) (N := N) ρt (fun _ : Fin 1 ↦ β m)
    hΦ hρ (m := 0) hβ).comp (measurePreserving_apSlice m K τt N).hasLaw

private lemma hasLaw_apGTilde {K τt N : ℕ} (ρt : ℝ) (β : ℕ → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (hρ : 0 ≤ ρt) {m : ℕ} {k : Fin K}
    (hβ : 0 ≤ β m k) : HasLaw (fun ω : ExpandingAPPilotSpace K τt N ↦ apGTilde ρt β Φ ω m k)
      (properComplexGaussianMeasure (0 : Fin N → ℂ)
        (((β m k - mmseGain (τt : ℝ) ρt (β m k) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))
      (expandingAPPilotMeasure K τt N) :=
  (hasLaw_gTilde (M := 1) (K := K) (τt := τt) (N := N) ρt (fun _ : Fin 1 ↦ β m)
    hΦ hρ (m := 0) hβ).comp (measurePreserving_apSlice m K τt N).hasLaw

private lemma indepFun_apGHat_apGTilde {K τt N : ℕ} (ρt : ℝ) (β : ℕ → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (hρ : 0 ≤ ρt) (m : ℕ) (k : Fin K)
    (hβ : ∀ j, 0 ≤ β m j) : (fun ω : ExpandingAPPilotSpace K τt N ↦ apGHat ρt β Φ ω m k)
      ⟂ᵢ[expandingAPPilotMeasure K τt N]
      (fun ω : ExpandingAPPilotSpace K τt N ↦ apGTilde ρt β Φ ω m k) :=
  indepFun_comp_apSlice m (measurable_gHat ρt (fun _ : Fin 1 ↦ β m) Φ 0 k)
    (measurable_gTilde ρt (fun _ : Fin 1 ↦ β m) Φ 0 k)
    (indepFun_gHat_gTilde ρt (fun _ : Fin 1 ↦ β m) hΦ hρ (fun _ j ↦ hβ j) 0 k)

private lemma memLp_dotProduct_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {N : ℕ} {U V : Ω → Fin N → ℂ} {v₁ v₂ : ℝ}
    (hU : HasLaw U (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v₁ : ℂ) • 1)) P)
    (hV : HasLaw V (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v₂ : ℂ) • 1)) P) :
    MemLp (fun ω ↦ star (U ω) ⬝ᵥ V ω) 2 P := by
  refine memLp_finsetSum Finset.univ fun n _ ↦ ?_
  have hU4 := memLp_eval_of_hasLaw hU n 4 (by simp)
  have hV4 := memLp_eval_of_hasLaw hV n 4 (by simp)
  have haes : AEStronglyMeasurable (fun ω ↦ star (U ω n) * V ω n) P :=
    hU4.aestronglyMeasurable.star.mul hV4.aestronglyMeasurable
  refine (memLp_norm_iff haes).mp ((memLp_two_iff_integrable_sq haes.norm).mpr
    (((hU4.integrable_norm_pow (by norm_num)).add (hV4.integrable_norm_pow (by norm_num))).mono'
      (haes.norm.pow 2) (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply, norm_mul, norm_star,
          mul_pow]; nlinarith [sq_nonneg (‖U ω n‖ ^ 2 - ‖V ω n‖ ^ 2)])))

private lemma memLp_dotProduct_const_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {N : ℕ} {U : Ω → Fin N → ℂ} {v : ℝ}
    (hU : HasLaw U (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v : ℂ) • 1)) P)
    (u : Fin N → ℂ) : MemLp (fun ω ↦ star (U ω) ⬝ᵥ u) 2 P :=
  memLp_finsetSum Finset.univ fun n _ ↦
    (memLp_eval_of_hasLaw hU n 2 (by simp)).star.mul_const (u n)

private lemma integral_dotProduct_const_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {N : ℕ} {U : Ω → Fin N → ℂ} {C : Matrix (Fin N) (Fin N) ℂ}
    (hU : HasLaw U (properComplexGaussianMeasure 0 C) P) (u : Fin N → ℂ) :
    ∫ ω, star (U ω) ⬝ᵥ u ∂P = 0 := by
  have hint (n : Fin N) : Integrable (fun ω ↦ star (U ω n) * u n) P :=
    ((memLp_eval_of_hasLaw hU n 2 (by simp)).star.mul_const (u n)).integrable one_le_two
  rw [show (fun ω ↦ star (U ω) ⬝ᵥ u) = fun ω ↦ ∑ n : Fin N, star (U ω n) * u n from rfl,
    integral_finsetSum Finset.univ fun n _ ↦ hint n]
  exact Finset.sum_eq_zero fun n _ ↦ by
    simp only [Complex.star_def, integral_mul_const, integral_conj,
      integral_eval_hasLaw_zero hU n, map_zero, zero_mul]

private lemma integral_dotProduct_of_indep_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {N : ℕ} {U V : Ω → Fin N → ℂ} {v₁ v₂ : ℝ}
    (hUV : U ⟂ᵢ[P] V)
    (hU : HasLaw U (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v₁ : ℂ) • 1)) P)
    (hV : HasLaw V (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v₂ : ℂ) • 1)) P) :
    ∫ ω, star (U ω) ⬝ᵥ V ω ∂P = 0 := by
  have hUm (n : Fin N) := memLp_eval_of_hasLaw hU n 2 (by simp)
  have hVm (n : Fin N) := memLp_eval_of_hasLaw hV n 2 (by simp)
  have hind (n : Fin N) : (fun ω ↦ star (U ω n)) ⟂ᵢ[P] (fun ω ↦ V ω n) := by
    simpa [Function.comp_def] using hUV.comp
      (continuous_star.measurable.comp (measurable_pi_apply n)) (measurable_pi_apply n)
  have hint (n : Fin N) : Integrable (fun ω ↦ star (U ω n) * V ω n) P :=
    (hind n).integrable_mul ((hUm n).star.integrable one_le_two) ((hVm n).integrable one_le_two)
  rw [show (fun ω ↦ star (U ω) ⬝ᵥ V ω) = fun ω ↦ ∑ n : Fin N, star (U ω n) * V ω n from rfl,
    integral_finsetSum Finset.univ fun n _ ↦ hint n]
  exact Finset.sum_eq_zero fun n _ ↦ by
    rw [(hind n).integral_fun_mul_eq_mul_integral (hUm n).star.aestronglyMeasurable
      (hVm n).aestronglyMeasurable, integral_eval_hasLaw_zero hV n, mul_zero]

private lemma integral_dotProduct_self_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {N : ℕ} {U : Ω → Fin N → ℂ} {v : ℝ} (hv : 0 ≤ v)
    (hU : HasLaw U (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v : ℂ) • 1)) P) :
    ∫ ω, star (U ω) ⬝ᵥ U ω ∂P = ((N : ℝ) * v : ℂ) := by
  have hint (n : Fin N) : Integrable (fun ω ↦ star (U ω n) * U ω n) P :=
    (memLp_eval_of_hasLaw hU n 2 (by simp)).star.integrable_mul
      (memLp_eval_of_hasLaw hU n 2 (by simp))
  rw [show (fun ω ↦ star (U ω) ⬝ᵥ U ω) = fun ω ↦ ∑ n : Fin N, star (U ω n) * U ω n from rfl,
    integral_finsetSum Finset.univ fun n _ ↦ hint n]
  exact (Finset.sum_congr rfl fun n _ ↦ by
    simpa [mul_comm] using integral_eval_mul_conj_of_hasLaw hv hU n n).trans (by simp)

private lemma norm_add_sq_le (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have := norm_add_le x y; nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x + y)]

private lemma sum_range_le_card_filter_mul (p : ℕ → Prop) (f : ℕ → ℝ) (C : ℝ) (M : ℕ)
    (hf0 : ∀ m, ¬p m → f m = 0) (hf1 : ∀ m, p m → f m ≤ C) :
    ∑ m ∈ Finset.range M, f m ≤
      ((@Finset.filter ℕ p (Classical.decPred _) (Finset.range M)).card : ℝ) * C := by
  classical
  calc ∑ m ∈ Finset.range M, f m ≤ ∑ m ∈ Finset.range M, (if p m then C else 0) :=
        Finset.sum_le_sum fun m _ ↦ by by_cases hm : p m <;> simp [hm, hf0, hf1]
    _ = _ := by rw [← Finset.sum_filter]; simp [Finset.sum_const, nsmul_eq_mul]

private lemma tendstoInMeasure_comp_measurePreserving {Ω₁ Ω₂ E : Type*}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω₁} {ν : Measure Ω₂} {φ : Ω₁ → Ω₂} (hφ : MeasurePreserving φ μ ν)
    {f : ℕ → Ω₂ → E} {g : Ω₂ → E} (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (ht : TendstoInMeasure ν f atTop g) :
    TendstoInMeasure μ (fun n ω ↦ f n (φ ω)) atTop (fun ω ↦ g (φ ω)) := by
  rw [tendstoInMeasure_iff_norm] at ht ⊢; intro ε hε
  have heq (n : ℕ) : μ {ω | ε ≤ ‖f n (φ ω) - g (φ ω)‖} = ν {y | ε ≤ ‖f n y - g y‖} :=
    hφ.measure_preimage (measurableSet_le measurable_const ((hf n).sub hg).norm).nullMeasurableSet
  simp_rw [heq]; exact ht ε hε

private lemma tendstoInMeasure_add_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] {f g : ℕ → Ω → E} (hf : TendstoInMeasure μ f atTop 0)
    (hg : TendstoInMeasure μ g atTop 0) :
    TendstoInMeasure μ (fun n ω ↦ f n ω + g n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε)))
    (fun _ ↦ bot_le) fun n ↦ le_trans (measure_mono fun ω hω ↦ ?_) (measure_union_le _ _)
  simp only [Pi.zero_apply, sub_zero, Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hnot; push Not at hnot; linarith [norm_add_le (f n ω) (g n ω)]

private lemma tendstoInMeasure_finset_sum_zero {Ω ι E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] (s : Finset ι) {f : ι → ℕ → Ω → E}
    (hf : ∀ i ∈ s, TendstoInMeasure μ (f i) atTop 0) :
    TendstoInMeasure μ (fun n ω ↦ ∑ i ∈ s, f i n ω) atTop 0 := by
  classical
  induction s using Finset.induction with
  | empty => rw [tendstoInMeasure_iff_norm]; intro ε hε; simp [hε.not_ge]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; exact tendstoInMeasure_add_zero
        (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendstoInMeasure_mul_right_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℕ → Ω → ℂ} {g : Ω → ℂ}
    (hf : TendstoInMeasure μ f atTop 0) (hg : AEMeasurable g μ) :
    TendstoInMeasure μ (fun n ω ↦ f n ω * g ω) atTop 0 := by
  let g' : Ω → ℂ := hg.mk g
  refine TendstoInMeasure.congr_left (f := fun n ω ↦ f n ω * g' ω)
    (fun _ ↦ hg.ae_eq_mk.mono fun ω hω ↦ by dsimp only [g']; rw [hω]) ?_
  rw [tendstoInMeasure_iff_measureReal_norm] at hf ⊢; intro ε hε; rw [Metric.tendsto_atTop]
  intro δ hδ; let A (M : ℕ) : Set Ω := {ω | (M : ℝ) ≤ ‖g' ω‖}
  have hlim_real : Tendsto (fun M : ℕ ↦ μ.real (A M)) atTop (𝓝 0) := by
    simp_rw [measureReal_def, ENNReal.tendsto_toReal_zero_iff (fun _ ↦ measure_ne_top _ _)]
    have h := tendsto_measure_iInter_atTop (fun M ↦ (measurableSet_le measurable_const
        hg.measurable_mk.norm).nullMeasurableSet)
      (fun _ _ hmn _ hω ↦ le_trans ((Nat.cast_le (α := ℝ)).mpr hmn) hω) ⟨0, measure_ne_top μ _⟩
    rwa [show (⋂ M : ℕ, A M) = ∅ from by ext ω; simp [A, exists_nat_gt ‖g' ω‖],
      measure_empty] at h
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hlim_real) (δ / 2) (half_pos hδ)
  let M : ℕ := max M₀ 1; have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (hf (ε / M) (div_pos hε hM_pos))) _ (half_pos hδ)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hsub : {ω | ε ≤ ‖f n ω * g' ω - 0‖} ⊆
      A M ∪ {ω | ε / (M : ℝ) ≤ ‖f n ω - 0‖} := fun ω hω ↦ by
    simp only [sub_zero, Set.mem_ofPred_eq, Set.mem_union, A] at hω ⊢
    refine (le_or_gt (M : ℝ) ‖g' ω‖).imp_right fun hM ↦ (div_le_iff₀ hM_pos).mpr ?_
    rw [norm_mul] at hω; exact le_trans hω (mul_le_mul_of_nonneg_left hM.le (norm_nonneg _))
  have hm1 := le_trans (measureReal_mono hsub (measure_ne_top μ _)) (measureReal_union_le _ _)
  have hAM := hM₀ M (le_max_left _ _); have hm2 := hN₀ n hn
  simp only [sub_zero, Real.dist_eq, abs_of_nonneg measureReal_nonneg, Pi.zero_apply]
    at hm1 hAM hm2 ⊢; linarith

/-- Number of communication APs (`a_m = 1`) among the first `M` APs (`Finset.range M`). -/
noncomputable def cAPCount (a : ℕ → ℝ) (M : ℕ) : ℕ :=
  (@Finset.filter ℕ (fun m ↦ a m = 1) (Classical.decPred _) (Finset.range M)).card

lemma cAPCount_def (a : ℕ → ℝ) (M : ℕ) : cAPCount a M =
    (@Finset.filter ℕ (fun m ↦ a m = 1) (Classical.decPred _) (Finset.range M)).card := (rfl)

/-- Number of sensing APs (`a_m = 0`) among the first `M` APs (`Finset.range M`). -/
noncomputable def sAPCount (a : ℕ → ℝ) (M : ℕ) : ℕ :=
  (@Finset.filter ℕ (fun m ↦ a m = 0) (Classical.decPred _) (Finset.range M)).card

lemma sAPCount_def (a : ℕ → ℝ) (M : ℕ) : sAPCount a M =
    (@Finset.filter ℕ (fun m ↦ a m = 0) (Classical.decPred _) (Finset.range M)).card := (rfl)

theorem cAPCount_add_sAPCount {a : ℕ → ℝ} (ha : ∀ m, a m = 0 ∨ a m = 1) (M : ℕ) :
    cAPCount a M + sAPCount a M = M := by
  classical
  rw [cAPCount_def, sAPCount_def, Finset.filter_congr (p := fun m ↦ a m = 0)
    (q := fun m ↦ ¬a m = 1) fun m _ ↦ ⟨fun h0 h1 ↦ by norm_num [h0] at h1, (ha m).resolve_right⟩,
    Finset.card_filter_add_card_filter_not, Finset.card_range]

private lemma normSq_sqrt_ofReal_mul {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    ‖((Real.sqrt r : ℝ) : ℂ) * z‖ ^ 2 = r * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr]

private lemma integral_norm_sq_scaled_sum_of_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℂ) (M : ℕ) (d : ℝ)
    (hmem : ∀ m, MemLp (X m) 2 P) (hind : iIndepFun X P) (hmean : ∀ m, ∫ ω, X m ω ∂P = 0) :
    ∫ ω, ‖∑ m ∈ Finset.range M, ((d⁻¹ : ℝ) : ℂ) * X m ω‖ ^ 2 ∂P =
      d⁻¹ ^ 2 * ∑ m ∈ Finset.range M, ∫ ω, ‖X m ω‖ ^ 2 ∂P := by
  let Z (m : Fin M) (ω : Ω) : ℂ := ((d⁻¹ : ℝ) : ℂ) * X m.val ω
  rw [show (fun ω ↦ ‖∑ m ∈ Finset.range M, ((d⁻¹ : ℝ) : ℂ) * X m ω‖ ^ 2) =
      fun ω ↦ ‖∑ m : Fin M, Z m ω‖ ^ 2 from funext fun ω ↦ by rw [Finset.sum_range],
    integral_norm_sq_sum_of_iIndepFun_mean_zero (Z := Z) (fun m ↦ (hmem m.val).const_mul _)
      ((hind.precomp Fin.val_injective).comp (fun _ z ↦ ((d⁻¹ : ℝ) : ℂ) * z) fun _ ↦
        by fun_prop) (fun m ↦ by simp [Z, integral_const_mul, hmean m.val])]
  simp_rw [show ∀ m : Fin M, ∫ ω, ‖Z m ω‖ ^ 2 ∂P = d⁻¹ ^ 2 * ∫ ω, ‖X m.val ω‖ ^ 2 ∂P from
    fun m ↦ by simp [Z, mul_pow, sq_abs, integral_const_mul],
    ← Finset.mul_sum, ← Finset.sum_range (f := fun m ↦ ∫ ω, ‖X m ω‖ ^ 2 ∂P)]

private lemma tendsto_card_mul_div_sq {k : ℕ → ℕ} {r C : ℝ} (hr : 0 < r)
    (hk : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop) :
    Tendsto (fun n ↦ (k n : ℝ) * C / (r * (k n : ℝ)) ^ 2) atTop (𝓝 0) :=
  ((tendsto_const_nhds (x := C / r ^ 2)).div_atTop hk).congr'
    ((hk.eventually (eventually_gt_atTop 0)).mono fun _ (hn : 0 < _) ↦ by
      dsimp only; rw [mul_pow]; field_simp [hr.ne', hn.ne'])

private lemma iIndepFun_comp_apSlice {K τt N : ℕ} {α : Type*} [MeasurableSpace α]
    (F : ℕ → UplinkPilotSpace 1 K τt N → α) (hF : ∀ m, Measurable (F m)) :
    iIndepFun (fun m ω ↦ F m (apSlice m ω)) (expandingAPPilotMeasure K τt N) :=
  (iIndepFun_apSlice K τt N).comp F hF

private lemma ebar_mul_mmseGain_le {K τt : ℕ} {E ρt βMax γMin : ℝ} (hE : 0 ≤ E) (hρt : 0 ≤ ρt)
    (hγMin : 0 < γMin) {β : ℕ → Fin K → ℝ} (hβ0 : ∀ m j, 0 ≤ β m j)
    (hβMax : ∀ m j, β m j ≤ βMax) {a : ℕ → ℝ}
    (hγ : ∀ m, γMin ≤ ∑ j, mmseGain (τt : ℝ) ρt (β m j)) {m : ℕ} (hm : a m = 1) (k k' : Fin K) :
    ebar E (fun i j ↦ mmseGain (τt : ℝ) ρt (β i j)) a m *
        (β m k * mmseGain (τt : ℝ) ρt (β m k')) ≤ (E / γMin) * βMax ^ 2 := by
  have hγ0 : 0 ≤ mmseGain (τt : ℝ) ρt (β m k') :=
    mmseGain_nonneg (Nat.cast_nonneg _) hρt (hβ0 m k')
  exact mul_le_mul
    (by rw [ebar_def, hm, one_mul]; exact div_le_div_of_nonneg_left hE hγMin (hγ m))
    (by rw [sq]; exact mul_le_mul (hβMax m k) (le_trans (mmseGain_le (Nat.cast_nonneg _) hρt
      (hβ0 m k')) (hβMax m k')) hγ0 (le_trans (hβ0 m k) (hβMax m k)))
    (mul_nonneg (hβ0 m k) hγ0) (by positivity)

private lemma tendstoInMeasure_apSlice_scaled_sum {K τt N : ℕ} (p : ℕ → Prop)
    (F : ℕ → UplinkPilotSpace 1 K τt N → ℂ) (M : ℕ → ℕ) {r C : ℝ} (hr : 0 < r)
    (hF : ∀ m, Measurable (F m))
    (hmem : ∀ m, MemLp (fun ω ↦ F m (apSlice m ω)) 2 (expandingAPPilotMeasure K τt N))
    (hmean : ∀ m, ∫ ω, F m (apSlice m ω) ∂expandingAPPilotMeasure K τt N = 0)
    (h0 : ∀ m, ¬p m → ∫ ω, ‖F m (apSlice m ω)‖ ^ 2 ∂expandingAPPilotMeasure K τt N = 0)
    (h1 : ∀ m, p m → ∫ ω, ‖F m (apSlice m ω)‖ ^ 2 ∂expandingAPPilotMeasure K τt N ≤ C)
    (hk : Tendsto (fun n ↦ ((@Finset.filter ℕ p (Classical.decPred _)
      (Finset.range (M n))).card : ℝ)) atTop atTop) :
    TendstoInMeasure (expandingAPPilotMeasure K τt N)
      (fun n ω ↦ ∑ m ∈ Finset.range (M n), (((r * ((@Finset.filter ℕ p (Classical.decPred _)
        (Finset.range (M n))).card : ℝ))⁻¹ : ℝ) : ℂ) * F m (apSlice m ω))
      atTop 0 := by
  refine tendstoInMeasure_zero_of_integral_normSq_tendsto
    (fun n ↦ memLp_finsetSum _ fun m _ ↦ (hmem m).const_mul _)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_card_mul_div_sq
      (C := C) hr hk) (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun n ↦ ?_)
  let d₀ : ℝ := r * ((@Finset.filter ℕ p (Classical.decPred _) (Finset.range (M n))).card : ℝ)
  rw [integral_norm_sq_scaled_sum_of_iIndepFun (fun m ω ↦ F m (apSlice m ω)) (M n) d₀
    hmem (iIndepFun_comp_apSlice F hF) hmean]
  refine (mul_le_mul_of_nonneg_left (sum_range_le_card_filter_mul p
    (fun m ↦ ∫ ω, ‖F m (apSlice m ω)‖ ^ 2 ∂expandingAPPilotMeasure K τt N) C (M n) h0 h1)
    (sq_nonneg d₀⁻¹)).trans_eq <| by dsimp only [d₀]; rw [div_eq_mul_inv, inv_pow]; ring

/-- Eq. `(31)` (`eq:asym1`): Case I desired signal converges in probability to its deterministic
large-`M_c` mean under Chebyshev's weak law of large numbers. -/
theorem tendstoInMeasure_caseI_desiredSignal {K τt N : ℕ} (hN : 0 < N) {E ρt βMax γMin : ℝ}
    (hE : 0 ≤ E) (hρt : 0 ≤ ρt) (hγMin : 0 < γMin) (β : ℕ → Fin K → ℝ)
    (hβ0 : ∀ m k', 0 ≤ β m k') (hβMax : ∀ m k', β m k' ≤ βMax) {Φ : Matrix (Fin τt) (Fin K) ℂ}
    (hΦ : Φᴴ * Φ = 1) (a : ℕ → ℝ) (ha : ∀ m, a m = 0 ∨ a m = 1) (M : ℕ → ℕ)
    (hMc : Tendsto (fun n ↦ (cAPCount a (M n) : ℝ)) atTop atTop)
    (hγ : ∀ m, γMin ≤ ∑ k', mmseGain (τt : ℝ) ρt (β m k')) (k : Fin K) :
    let γ : ℕ → Fin K → ℝ := fun m k' ↦ mmseGain (τt : ℝ) ρt (β m k')
    TendstoInMeasure (expandingAPPilotMeasure K τt N)
      (fun n ω ↦
        (∑ m ∈ Finset.range (M n),
          ((Real.sqrt (ebar E γ a m / (N : ℝ)) / (cAPCount a (M n) : ℝ) : ℝ) : ℂ) *
            (star (apChannelVec β ω m k) ⬝ᵥ apGHat ρt β Φ ω m k)) -
        ∑ m ∈ Finset.range (M n),
          ((Real.sqrt ((N : ℝ) * ebar E γ a m) * (γ m k / (cAPCount a (M n) : ℝ)) : ℝ) : ℂ))
      atTop 0 := by
  intro γ; let P := expandingAPPilotMeasure K τt N
  have hγ0 (m : ℕ) (j : Fin K) : 0 ≤ γ m j := mmseGain_nonneg (Nat.cast_nonneg _) hρt (hβ0 m j)
  have hebar (m : ℕ) : 0 ≤ ebar E γ a m :=
    ebar_nonneg hE (by rcases ha m with h | h <;> linarith) (hγ0 m)
  have hG (m : ℕ) := hasLaw_apGHat (K := K) (τt := τt) (N := N) ρt β hΦ hρt (hβ0 m k)
  have hT (m : ℕ) := hasLaw_apGTilde (K := K) (τt := τt) (N := N) ρt β hΦ hρt (hβ0 m k)
  let F (m : ℕ) (u : UplinkPilotSpace 1 K τt N) : ℂ := ((Real.sqrt (ebar E γ a m / (N : ℝ)) :
    ℝ) : ℂ) * (star (channelVec (fun _ : Fin 1 ↦ β m) u 0 k) ⬝ᵥ gHat ρt (fun _ : Fin 1 ↦ β m)
      Φ u 0 k) - ((Real.sqrt ((N : ℝ) * ebar E γ a m) * γ m k : ℝ) : ℂ)
  have hX_split (m : ℕ) (ω : ExpandingAPPilotSpace K τt N) :
      F m (apSlice m ω) = ((Real.sqrt (ebar E γ a m / (N : ℝ)) : ℝ) : ℂ) *
        ((star (apGHat ρt β Φ ω m k) ⬝ᵥ apGHat ρt β Φ ω m k - ((N : ℝ) * γ m k : ℂ)) +
          star (apGTilde ρt β Φ ω m k) ⬝ᵥ apGHat ρt β Φ ω m k) := by
    have hsq : Real.sqrt (ebar E γ a m / (N : ℝ)) * ((N : ℝ) * γ m k) =
        Real.sqrt ((N : ℝ) * ebar E γ a m) * γ m k := by
      rw [Real.sqrt_div (hebar m), Real.sqrt_mul (Nat.cast_nonneg N)]
      nth_rw 2 [← Real.mul_self_sqrt (Nat.cast_nonneg N)]
      field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne']
    dsimp only [F]; rw [← apChannelVec_def, ← apGHat_def, apChannelVec_eq_apGHat_add_apGTilde ρt β
      Φ ω m k, star_add, add_dotProduct, ← hsq]; push_cast; ring
  have hm1 (m : ℕ) : MemLp (fun ω : ExpandingAPPilotSpace K τt N ↦
      star (apGHat ρt β Φ ω m k) ⬝ᵥ apGHat ρt β Φ ω m k - ((N : ℝ) * γ m k : ℂ)) 2 P :=
    (memLp_dotProduct_of_hasLaw (hG m) (hG m)).sub (memLp_const _)
  have hm2 (m : ℕ) : MemLp (fun ω ↦ star (apGTilde ρt β Φ ω m k) ⬝ᵥ apGHat ρt β Φ ω m k)
    2 P := memLp_dotProduct_of_hasLaw (hT m) (hG m)
  have hmem (m : ℕ) : MemLp (fun ω ↦ F m (apSlice m ω)) 2 P := ((memLp_dotProduct_of_hasLaw
    (hasLaw_apChannelVec hβ0 m k) (hG m)).const_mul _).sub (memLp_const _)
  have hmean (m : ℕ) : ∫ ω, F m (apSlice m ω) ∂P = 0 := by
    simp_rw [hX_split m]
    rw [integral_const_mul, integral_add ((hm1 m).integrable one_le_two) ((hm2 m).integrable
        one_le_two), integral_sub ((memLp_dotProduct_of_hasLaw (hG m) (hG m)).integrable
        one_le_two) (integrable_const _), integral_dotProduct_self_eq (hγ0 m k) (hG m),
      integral_const, probReal_univ, one_smul, sub_self, integral_dotProduct_of_indep_zero
      (indepFun_apGHat_apGTilde ρt β hΦ hρt m k (hβ0 m)).symm (hT m) (hG m), add_zero, mul_zero]
  have h0 (m : ℕ) (hm : a m ≠ 1) : ∫ ω, ‖F m (apSlice m ω)‖ ^ 2 ∂P = 0 := by
    simp [F, ebar_def, (ha m).resolve_right hm]
  have h1 (m : ℕ) (hm : a m = 1) :
      ∫ ω, ‖F m (apSlice m ω)‖ ^ 2 ∂P ≤ 2 * (E / γMin) * βMax ^ 2 := by
    have hi1 := (hm1 m).integrable_norm_pow two_ne_zero
    have hi2 := (hm2 m).integrable_norm_pow two_ne_zero
    have hint := integral_mono ((hmem m).integrable_norm_pow two_ne_zero)
      (((hi1.const_mul 2).add (hi2.const_mul 2)).const_mul _) fun ω ↦ by
        rw [hX_split m ω, normSq_sqrt_ofReal_mul (div_nonneg (hebar m) (Nat.cast_nonneg N))]
        exact mul_le_mul_of_nonneg_left (norm_add_sq_le _ _) (by have := hebar m; positivity)
    simp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul,
      integral_const_mul, integral_norm_sq_dotProduct_self_sub (hγ0 m k) (hG m),
      integral_norm_sq_dotProduct_of_indep (sub_nonneg.mpr (mmseGain_le (Nat.cast_nonneg _) hρt
        (hβ0 m k))) (hγ0 m k) (indepFun_apGHat_apGTilde ρt β hΦ hρt m k (hβ0 m)).symm (hT m)
        (hG m), show (ebar E γ a m / (N : ℝ)) * (2 * ((N : ℝ) * γ m k ^ 2) + 2 * ((N : ℝ) *
        (β m k - γ m k) * γ m k)) = 2 * (ebar E γ a m * (β m k * γ m k)) by
          field_simp [(Nat.cast_pos.mpr hN).ne']; ring] at hint
    simpa [mul_assoc] using hint.trans (mul_le_mul_of_nonneg_left
      (ebar_mul_mmseGain_le hE hρt hγMin hβ0 hβMax hγ hm k k) (by norm_num))
  refine TendstoInMeasure.congr_left (fun n ↦ ae_of_all _ fun ω ↦ ?_) (by
    simpa only [one_mul, ← cAPCount_def] using tendstoInMeasure_apSlice_scaled_sum
      (fun m ↦ a m = 1) F M one_pos (fun _ ↦ by fun_prop) hmem hmean h0 h1
      (by simpa only [cAPCount_def] using hMc))
  dsimp only; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [F]; rw [← apChannelVec_def, ← apGHat_def]; push_cast; ring

/-- Eq. `(32)` (`eq:asym2`): Case I inter-user interference from UE `k' ≠ k` converges in
probability to `0` as `M_c → ∞`. -/
theorem tendstoInMeasure_caseI_interUserInterference {K τt N : ℕ} (hN : 0 < N)
    {E ρt βMax γMin : ℝ} (hE : 0 ≤ E) (hρt : 0 ≤ ρt) (hγMin : 0 < γMin)
    (β : ℕ → Fin K → ℝ) (hβ0 : ∀ m k', 0 ≤ β m k') (hβMax : ∀ m k', β m k' ≤ βMax)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (a : ℕ → ℝ)
    (ha : ∀ m, a m = 0 ∨ a m = 1) (M : ℕ → ℕ)
    (hMc : Tendsto (fun n ↦ (cAPCount a (M n) : ℝ)) atTop atTop)
    (hγ : ∀ m, γMin ≤ ∑ k', mmseGain (τt : ℝ) ρt (β m k')) {k k' : Fin K} (hne : k ≠ k') :
    let γ : ℕ → Fin K → ℝ := fun m j ↦ mmseGain (τt : ℝ) ρt (β m j)
    TendstoInMeasure (expandingAPPilotMeasure K τt N)
      (fun n ω ↦ ∑ m ∈ Finset.range (M n),
        ((Real.sqrt (ebar E γ a m / (N : ℝ)) / (cAPCount a (M n) : ℝ) : ℝ) : ℂ) *
          (star (apChannelVec β ω m k) ⬝ᵥ apGHat ρt β Φ ω m k'))
      atTop 0 := by
  intro γ; let P := expandingAPPilotMeasure K τt N
  have hγ0 (m : ℕ) (j : Fin K) : 0 ≤ γ m j := mmseGain_nonneg (Nat.cast_nonneg _) hρt (hβ0 m j)
  have hC (m : ℕ) := hasLaw_apChannelVec (K := K) (τt := τt) (N := N) hβ0 m k
  have hG (m : ℕ) := hasLaw_apGHat (K := K) (τt := τt) (N := N) ρt β hΦ hρt (hβ0 m k')
  let F (m : ℕ) (u : UplinkPilotSpace 1 K τt N) : ℂ := ((Real.sqrt (ebar E γ a m / (N : ℝ)) :
    ℝ) : ℂ) * (star (channelVec (fun _ : Fin 1 ↦ β m) u 0 k) ⬝ᵥ gHat ρt (fun _ : Fin 1 ↦ β m)
      Φ u 0 k')
  have hmean (m : ℕ) : ∫ ω, F m (apSlice m ω) ∂P = 0 := by
    dsimp only [F]; simp_rw [← apChannelVec_def, ← apGHat_def]
    rw [integral_const_mul, integral_dotProduct_of_indep_zero
      (indepFun_apChannelVec_apGHat_of_ne ρt β hΦ m hne) (hC m) (hG m), mul_zero]
  have h1 (m : ℕ) (hm : a m = 1) : ∫ ω, ‖F m (apSlice m ω)‖ ^ 2 ∂P ≤ (E / γMin) * βMax ^ 2 := by
    have he : 0 ≤ ebar E γ a m := ebar_nonneg hE (by simp [hm]) (hγ0 m)
    simp_rw [fun ω ↦ show ‖F m (apSlice m ω)‖ ^ 2 = (ebar E γ a m / (N : ℝ)) *
        ‖star (apChannelVec β ω m k) ⬝ᵥ apGHat ρt β Φ ω m k'‖ ^ 2 from
      normSq_sqrt_ofReal_mul (div_nonneg he (Nat.cast_nonneg N)) _, integral_const_mul]
    rw [integral_norm_sq_dotProduct_of_indep (hβ0 m k) (hγ0 m k')
      (indepFun_apChannelVec_apGHat_of_ne ρt β hΦ m hne) (hC m) (hG m), show (ebar E γ a m /
      (N : ℝ)) * ((N : ℝ) * β m k * γ m k') = ebar E γ a m * (β m k * γ m k') by
        field_simp [(Nat.cast_pos.mpr hN).ne']]
    exact ebar_mul_mmseGain_le hE hρt hγMin hβ0 hβMax hγ hm k k'
  simpa only [F, one_mul, ← apChannelVec_def, ← apGHat_def, ← cAPCount_def, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_eq_div] using tendstoInMeasure_apSlice_scaled_sum
    (fun m ↦ a m = 1) F M one_pos (fun _ ↦ by fun_prop)
    (fun m ↦ (memLp_dotProduct_of_hasLaw (hC m) (hG m)).const_mul _) hmean
    (fun m hm ↦ by simp [F, ebar_def, (ha m).resolve_right hm]) h1
    (by simpa only [cAPCount_def] using hMc)

/-- Eq. `(33)` (`eq:asym3`): Case I deterministic-ULA sensing interference channel factor
converges in probability to `0` as `M_s → ∞`. -/
theorem tendstoInMeasure_caseI_sensingInterference {K L τt N : ℕ} (hN : 0 < N) (hL : 0 < L)
    {E c βMax : ℝ} (hE : 0 ≤ E) (hc : 0 < c) (β : ℕ → Fin K → ℝ) (hβ0 : ∀ m k', 0 ≤ β m k')
    (hβMax : ∀ m k', β m k' ≤ βMax) (d lam : ℝ) (θ : ℕ → Fin L → ℝ) (a : ℕ → ℝ)
    (ha : ∀ m, a m = 0 ∨ a m = 1) (M : ℕ → ℕ)
    (hMs : Tendsto (fun n ↦ (sAPCount a (M n) : ℝ)) atTop atTop) (k : Fin K) :
    TendstoInMeasure (expandingAPPilotMeasure K τt N)
      (fun n ω ↦ ∑ m ∈ Finset.range (M n), ∑ l : Fin L,
        ((Real.sqrt ((1 - a m) * E / ((N : ℝ) * (L : ℝ))) /
            (c * (sAPCount a (M n) : ℝ)) : ℝ) : ℂ) *
          (star (apChannelVec β ω m k) ⬝ᵥ ulaResponse d lam (θ m l) N))
      atTop 0 := by
  let P := expandingAPPilotMeasure K τt N
  simp_rw [Finset.sum_comm (s := Finset.range (M _)) (t := Finset.univ)]
  refine tendstoInMeasure_finset_sum_zero Finset.univ fun l _ ↦ ?_
  have hC (m : ℕ) := hasLaw_apChannelVec (K := K) (τt := τt) (N := N) hβ0 m k
  let F (m : ℕ) (u : UplinkPilotSpace 1 K τt N) : ℂ := ((Real.sqrt ((1 - a m) * E /
    ((N : ℝ) * (L : ℝ))) : ℝ) : ℂ) * (star (channelVec (fun _ : Fin 1 ↦ β m) u 0 k) ⬝ᵥ
      ulaResponse d lam (θ m l) N)
  have hmean (m : ℕ) : ∫ ω, F m (apSlice m ω) ∂P = 0 := by
    dsimp only [F]; simp_rw [← apChannelVec_def]
    rw [integral_const_mul, integral_dotProduct_const_zero (hC m) _, mul_zero]
  have h1 (m : ℕ) (hm : a m = 0) : ∫ ω, ‖F m (apSlice m ω)‖ ^ 2 ∂P ≤ (E / (L : ℝ)) * βMax := by
    simp_rw [fun ω ↦ show ‖F m (apSlice m ω)‖ ^ 2 = ((1 - a m) * E / ((N : ℝ) * (L : ℝ))) *
        ‖star (apChannelVec β ω m k) ⬝ᵥ ulaResponse d lam (θ m l) N‖ ^ 2 from
      normSq_sqrt_ofReal_mul (by rw [hm]; positivity) _, integral_const_mul]
    rw [integral_norm_sq_dotProduct_const (hβ0 m k) (hC m) _, sum_norm_sq_ulaResponse, hm,
      sub_zero, one_mul, show (E / ((N : ℝ) * (L : ℝ))) * (β m k * (N : ℝ)) =
        (E / (L : ℝ)) * β m k by field_simp [(Nat.cast_pos.mpr hN).ne']]
    exact mul_le_mul_of_nonneg_left (hβMax m k) (div_nonneg hE (Nat.cast_nonneg L))
  simpa only [F, ← apChannelVec_def, ← sAPCount_def, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_eq_div] using tendstoInMeasure_apSlice_scaled_sum (fun m ↦ a m = 0) F M hc
    (fun _ ↦ by fun_prop) (fun m ↦ (memLp_dotProduct_const_of_hasLaw (hC m) _).const_mul _)
    hmean (fun m hm ↦ by simp [F, (ha m).resolve_left hm]) h1
    (by simpa only [sAPCount_def] using hMs)

private lemma integral_norm_sq_sensingAP_sum_le {K L τt N : ℕ} (hN : 0 < N) (hL : 0 < L)
    {E βMax : ℝ} (hE : 0 ≤ E) (β : ℕ → Fin K → ℝ) (hβ0 : ∀ m k', 0 ≤ β m k')
    (hβMax : ∀ m k', β m k' ≤ βMax) (d lam : ℝ) (θ : ℕ → Fin L → ℝ) (a : ℕ → ℝ)
    (ha : ∀ m, a m = 0 ∨ a m = 1) (k : Fin K) (m : ℕ) (x : Fin L → ℂ) :
    ∫ ω₁, ‖∑ l : Fin L, ((Real.sqrt ((1 - a m) * E / ((N : ℝ) * (L : ℝ))) : ℝ) : ℂ) *
      (star (apChannelVec β ω₁ m k) ⬝ᵥ ulaResponse d lam (θ m l) N) * x l‖ ^ 2
        ∂expandingAPPilotMeasure K τt N ≤
      if a m = 0 then E * βMax * ∑ l : Fin L, ‖x l‖ ^ 2 else 0 := by
  let P₁ := expandingAPPilotMeasure K τt N; let q : ℝ := (1 - a m) * E / ((N : ℝ) * (L : ℝ))
  let g (l : Fin L) (ω₁ : ExpandingAPPilotSpace K τt N) : ℂ :=
    star (apChannelVec β ω₁ m k) ⬝ᵥ ulaResponse d lam (θ m l) N
  split_ifs with hm
  · have hC := hasLaw_apChannelVec (K := K) (τt := τt) (N := N) hβ0 m k
    have hm_dot (l : Fin L) : MemLp (g l) 2 P₁ := memLp_dotProduct_const_of_hasLaw hC _
    have hint (l : Fin L) : Integrable (fun ω₁ ↦ q * ‖g l ω₁‖ ^ 2 * ‖x l‖ ^ 2) P₁ :=
      (((hm_dot l).integrable_norm_pow two_ne_zero).const_mul q).mul_const _
    have hq0 : 0 ≤ q := by dsimp only [q]; rw [hm]; positivity
    have hiS := integral_mono ((memLp_finsetSum _ fun l _ ↦
        ((hm_dot l).const_mul _).mul_const _).integrable_norm_pow two_ne_zero)
      ((integrable_finsetSum Finset.univ fun l _ ↦ hint l).const_mul (L : ℝ)) fun ω₁ ↦ by
        have h2 : (∑ l : Fin L, ‖((Real.sqrt q : ℝ) : ℂ) * g l ω₁ * x l‖) ^ 2 ≤
            (L : ℝ) * ∑ l : Fin L, ‖((Real.sqrt q : ℝ) : ℂ) * g l ω₁ * x l‖ ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun l : Fin L ↦ ‖((Real.sqrt q : ℝ) : ℂ) * g l ω₁ * x l‖)
        refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ _) 2).trans
          h2).trans_eq (congr_arg ((L : ℝ) * ·) (Finset.sum_congr rfl fun l _ ↦ by
            rw [norm_mul, mul_pow, normSq_sqrt_ofReal_mul hq0 _]))
    rw [integral_const_mul, integral_finsetSum Finset.univ fun l _ ↦ hint l] at hiS
    simp_rw [fun l : Fin L ↦ show ∫ ω₁, q * ‖g l ω₁‖ ^ 2 * ‖x l‖ ^ 2 ∂P₁ =
        (E / (L : ℝ)) * β m k * ‖x l‖ ^ 2 from by
      rw [integral_mul_const, integral_const_mul, integral_norm_sq_dotProduct_const (hβ0 m k)
        hC _, sum_norm_sq_ulaResponse]
      dsimp only [q]; rw [hm, sub_zero, one_mul]; field_simp [(Nat.cast_pos.mpr hN).ne']] at hiS
    rw [← Finset.mul_sum, ← mul_assoc, show (L : ℝ) * (E / (L : ℝ) * β m k) = E * β m k by
      field_simp [(Nat.cast_pos.mpr hL).ne']] at hiS
    exact hiS.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hβMax m k) hE)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · simp [(ha m).resolve_left hm]

/-- Case I sensing interference with uniformly `L²`-bounded per-`(m, l)` sensing symbols
`x_{r,ml}` converges in probability to `0` on `expandingAPMeasure`. -/
theorem tendstoInMeasure_caseI_sensingInterference_with_symbols {K L τt N : ℕ}
    (hN : 0 < N) (hL : 0 < L) {E c βMax Cr : ℝ} (hE : 0 ≤ E) (hc : 0 < c)
    (β : ℕ → Fin K → ℝ) (hβ0 : ∀ m k', 0 ≤ β m k') (hβMax : ∀ m k', β m k' ≤ βMax)
    (d lam : ℝ) (θ : ℕ → Fin L → ℝ) (a : ℕ → ℝ) (ha : ∀ m, a m = 0 ∨ a m = 1) (M : ℕ → ℕ)
    (hMs : Tendsto (fun n ↦ (sAPCount a (M n) : ℝ)) atTop atTop)
    (μxc : Measure (Fin K → ℂ)) (μxr : Measure (ℕ → Fin L → ℂ))
    [IsProbabilityMeasure μxc] [IsProbabilityMeasure μxr]
    (hxr : ∀ m l, MemLp (fun x : ℕ → Fin L → ℂ ↦ x m l) 2 μxr)
    (hxr_bd : ∀ m l, ∫ x, ‖x m l‖ ^ 2 ∂μxr ≤ Cr) (k : Fin K) :
    TendstoInMeasure (expandingAPMeasure K L τt N μxc μxr)
      (fun n ω ↦ ∑ m ∈ Finset.range (M n), ∑ l : Fin L,
        ((Real.sqrt ((1 - a m) * E / ((N : ℝ) * (L : ℝ))) /
            (c * (sAPCount a (M n) : ℝ)) : ℝ) : ℂ) *
          (star (apChannelVec β ω.1 m k) ⬝ᵥ ulaResponse d lam (θ m l) N) * ω.2.2.1 m l)
      atTop 0 := by
  let P₁ := expandingAPPilotMeasure K τt N; let Q := P₁.prod μxr
  let g (m : ℕ) (l : Fin L) (ω₁ : ExpandingAPPilotSpace K τt N) : ℂ :=
    ((Real.sqrt ((1 - a m) * E / ((N : ℝ) * (L : ℝ))) : ℝ) : ℂ) *
      (star (apChannelVec β ω₁ m k) ⬝ᵥ ulaResponse d lam (θ m l) N)
  let S (m : ℕ) (x : ℕ → Fin L → ℂ) (ω₁) := ∑ l : Fin L, g m l ω₁ * x m l
  let F (n : ℕ) (q : ExpandingAPPilotSpace K τt N × (ℕ → Fin L → ℂ)) : ℂ :=
    ∑ m ∈ Finset.range (M n), (((c * (sAPCount a (M n) : ℝ))⁻¹ : ℝ) : ℂ) * S m q.2 q.1
  have hC (m : ℕ) := hasLaw_apChannelVec (K := K) (τt := τt) (N := N) hβ0 m k
  have hm_g (m : ℕ) (l : Fin L) : MemLp (g m l) 2 P₁ :=
    (memLp_dotProduct_const_of_hasLaw (hC m) _).const_mul _
  have hmemF (n : ℕ) : MemLp (F n) 2 Q := memLp_finsetSum _ fun m _ ↦
    (memLp_finsetSum _ fun l _ ↦ (hm_g m l).mul_prod (hxr m l)).const_mul _
  have hlimQ : Tendsto (fun n ↦ ∫ q, ‖F n q‖ ^ 2 ∂Q) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
        simpa only [sAPCount_def] using tendsto_card_mul_div_sq (C := E * βMax * (L : ℝ) * Cr)
          hc hMs) (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun n ↦ ?_
    rw [integral_prod_symm _ ((hmemF n).integrable_norm_pow two_ne_zero)]
    let d₀ : ℝ := c * (sAPCount a (M n) : ℝ)
    have hinner (x : ℕ → Fin L → ℂ) : ∫ ω₁, ‖F n (ω₁, x)‖ ^ 2 ∂P₁ ≤ d₀⁻¹ ^ 2 *
        ∑ m ∈ Finset.range (M n),
          (if a m = 0 then E * βMax * ∑ l : Fin L, ‖x m l‖ ^ 2 else 0) := by
      have hSmean (m : ℕ) : ∫ ω₁, S m x ω₁ ∂P₁ = 0 := by
        rw [show S m x = fun ω₁ ↦ ∑ l : Fin L, g m l ω₁ * x m l from rfl, integral_finsetSum
          Finset.univ fun l _ ↦ ((hm_g m l).mul_const _).integrable one_le_two]
        exact Finset.sum_eq_zero fun l _ ↦ by rw [integral_mul_const, integral_const_mul,
          integral_dotProduct_const_zero (hC m) _, mul_zero, zero_mul]
      rw [show (fun ω₁ ↦ ‖F n (ω₁, x)‖ ^ 2) = fun ω₁ ↦ ‖∑ m ∈ Finset.range (M n), ((d₀⁻¹ : ℝ) :
            ℂ) * S m x ω₁‖ ^ 2 from rfl, integral_norm_sq_scaled_sum_of_iIndepFun (fun m ↦ S m x)
          (M n) d₀ (fun m ↦ memLp_finsetSum _ fun l _ ↦ (hm_g m l).mul_const _)
          (iIndepFun_comp_apSlice (fun m u ↦ ∑ l : Fin L, ((Real.sqrt ((1 - a m) * E / ((N : ℝ)
            * (L : ℝ))) : ℝ) : ℂ) * (star (channelVec (fun _ : Fin 1 ↦ β m) u 0 k) ⬝ᵥ
            ulaResponse d lam (θ m l) N) * x m l) fun _ ↦ by fun_prop) hSmean]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦
        integral_norm_sq_sensingAP_sum_le hN hL hE β hβ0 hβMax d lam θ a ha k m (x m))
        (sq_nonneg _)
    have hint_m (m : ℕ) : Integrable (fun x : ℕ → Fin L → ℂ ↦
        if a m = 0 then E * βMax * ∑ l : Fin L, ‖x m l‖ ^ 2 else 0) μxr := by
      split_ifs
      exacts [(integrable_finsetSum _ fun l _ ↦
        (hxr m l).integrable_norm_pow two_ne_zero).const_mul _, integrable_zero _ _ _]
    have hm_outer := integral_mono ((hmemF n).integrable_norm_pow two_ne_zero).integral_prod_right
      ((integrable_finsetSum _ fun m _ ↦ hint_m m).const_mul _) hinner
    rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ hint_m m] at hm_outer
    refine (hm_outer.trans (mul_le_mul_of_nonneg_left (sum_range_le_card_filter_mul
      (fun m ↦ a m = 0) _ (E * βMax * (L : ℝ) * Cr) (M n) (fun m hm ↦ by simp [hm])
      fun m hm ↦ ?_) (sq_nonneg _))).trans_eq ?_
    · simp only [hm, ↓reduceIte, integral_const_mul,
        integral_finsetSum _ fun l _ ↦ (hxr m l).integrable_norm_pow two_ne_zero]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
        fun l _ ↦ hxr_bd m l) (mul_nonneg hE (le_trans (hβ0 m k) (hβMax m k)))
    · dsimp only [d₀]; rw [div_eq_mul_inv, inv_pow, mul_comm, sAPCount_def]
  have hmp : MeasurePreserving (fun ω : ExpandingAPSpace K L τt N ↦ (ω.1, ω.2.2.1))
      (expandingAPMeasure K L τt N μxc μxr) Q := by
    rw [expandingAPMeasure_def]
    exact (MeasurePreserving.id P₁).prod ((measurePreserving_fst (ν :=
      properComplexGaussianMeasure (0 : Fin K → ℂ) 1)).comp (measurePreserving_snd (μ := μxc)))
  refine TendstoInMeasure.congr_left (fun n ↦ ae_of_all _ fun ω ↦ ?_)
    (tendstoInMeasure_comp_measurePreserving hmp (fun _ ↦ by dsimp only [F, S, g]; fun_prop)
      measurable_const (tendstoInMeasure_zero_of_integral_normSq_tendsto hmemF hlimQ))
  dsimp only [F, S, g]
  simp only [Finset.mul_sum, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_eq_div]

/-- Case I sensing interference multiplied by an arbitrary a.e.-measurable shared scalar sensing
symbol `x_r` converges in probability to `0` on `expandingAPMeasure`. -/
theorem tendstoInMeasure_caseI_sensingInterference_shared_symbol {K L τt N : ℕ}
    (hN : 0 < N) (hL : 0 < L) {E c βMax : ℝ} (hE : 0 ≤ E) (hc : 0 < c) (β : ℕ → Fin K → ℝ)
    (hβ0 : ∀ m k', 0 ≤ β m k') (hβMax : ∀ m k', β m k' ≤ βMax) (d lam : ℝ)
    (θ : ℕ → Fin L → ℝ) (a : ℕ → ℝ) (ha : ∀ m, a m = 0 ∨ a m = 1) (M : ℕ → ℕ)
    (hMs : Tendsto (fun n ↦ (sAPCount a (M n) : ℝ)) atTop atTop)
    (μxc : Measure (Fin K → ℂ)) (μxr : Measure (ℕ → Fin L → ℂ))
    [IsProbabilityMeasure μxc] [IsProbabilityMeasure μxr]
    {xr : ExpandingAPSpace K L τt N → ℂ}
    (hxr : AEMeasurable xr (expandingAPMeasure K L τt N μxc μxr)) (k : Fin K) :
    TendstoInMeasure (expandingAPMeasure K L τt N μxc μxr)
      (fun n ω ↦ (∑ m ∈ Finset.range (M n), ∑ l : Fin L,
        ((Real.sqrt ((1 - a m) * E / ((N : ℝ) * (L : ℝ))) /
            (c * (sAPCount a (M n) : ℝ)) : ℝ) : ℂ) *
          (star (apChannelVec β ω.1 m k) ⬝ᵥ ulaResponse d lam (θ m l) N)) * xr ω)
      atTop 0 :=
  tendstoInMeasure_mul_right_zero (tendstoInMeasure_comp_measurePreserving
    (measurePreserving_fst (μ := expandingAPPilotMeasure K τt N)
      (ν := μxc.prod (μxr.prod (properComplexGaussianMeasure (0 : Fin K → ℂ) 1))))
    (fun _ ↦ by fun_prop) measurable_const
    (tendstoInMeasure_caseI_sensingInterference hN hL hE hc β hβ0 hβMax d lam θ a ha M hMs k)) hxr

/-- Eq. `(34)` (`eq:M`): under Case I power scaling `ρ = E / M_c^2` and constant ratio
`M_c = c M_s`, the MR downlink received signal minus desired signal mean and noise converges in
probability to `0`. -/
theorem tendstoInMeasure_caseI_receivedSignal {K L τt N : ℕ} (hN : 0 < N) (hL : 0 < L)
    {E ρt c βMax γMin Cr : ℝ} (hE : 0 ≤ E) (hρt : 0 ≤ ρt) (hc : 0 < c) (hγMin : 0 < γMin)
    (β : ℕ → Fin K → ℝ) (hβ0 : ∀ m k', 0 ≤ β m k') (hβMax : ∀ m k', β m k' ≤ βMax)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (d lam : ℝ) (θ : ℕ → Fin L → ℝ)
    (a : ℕ → ℝ) (ha : ∀ m, a m = 0 ∨ a m = 1) (M : ℕ → ℕ)
    (hRatio : ∀ n, (cAPCount a (M n) : ℝ) = c * (sAPCount a (M n) : ℝ))
    (hMs : Tendsto (fun n ↦ (sAPCount a (M n) : ℝ)) atTop atTop)
    (hγ : ∀ m, γMin ≤ ∑ k', mmseGain (τt : ℝ) ρt (β m k'))
    (μxc : Measure (Fin K → ℂ)) (μxr : Measure (ℕ → Fin L → ℂ))
    [IsProbabilityMeasure μxc] [IsProbabilityMeasure μxr]
    (hxr : ∀ m l, MemLp (fun x : ℕ → Fin L → ℂ ↦ x m l) 2 μxr)
    (hxr_bd : ∀ m l, ∫ x, ‖x m l‖ ^ 2 ∂μxr ≤ Cr) (k : Fin K) :
    let γ : ℕ → Fin K → ℝ := fun m j ↦ mmseGain (τt : ℝ) ρt (β m j)
    TendstoInMeasure (expandingAPMeasure K L τt N μxc μxr)
      (fun n ω ↦
        mrReceivedSignal (E / (cAPCount a (M n) : ℝ) ^ 2) ρt
          (fun m : Fin (M n) ↦ β m.val) Φ d lam (fun m : Fin (M n) ↦ θ m.val)
          (fun m : Fin (M n) ↦ a m.val)
          (equalPowerCom (fun m : Fin (M n) ↦ γ m.val) N) (fun _ _ ↦ equalPowerSen N L)
          (truncAP (M n) ω.1) ω.2.1 (fun m : Fin (M n) ↦ ω.2.2.1 m.val) (ω.2.2.2 k) k -
        ((∑ m ∈ Finset.range (M n),
          ((Real.sqrt ((N : ℝ) * ebar E γ a m) * (γ m k / (cAPCount a (M n) : ℝ)) : ℝ) : ℂ)) *
          ω.2.1 k + ω.2.2.2 k))
      atTop 0 := by
  intro γ; let P := expandingAPMeasure K L τt N μxc μxr
  have hMc : Tendsto (fun n ↦ (cAPCount a (M n) : ℝ)) atTop atTop := by
    simpa [hRatio] using hMs.const_mul_atTop hc
  have hxc_meas (j : Fin K) : AEMeasurable (fun ω : ExpandingAPSpace K L τt N ↦ ω.2.1 j) P :=
    ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).aemeasurable
  let mp := measurePreserving_fst (μ := expandingAPPilotMeasure K τt N)
    (ν := μxc.prod (μxr.prod (properComplexGaussianMeasure (0 : Fin K → ℂ) 1)))
  have hds := tendstoInMeasure_mul_right_zero (tendstoInMeasure_comp_measurePreserving mp
    (fun _ ↦ by fun_prop) measurable_const (tendstoInMeasure_caseI_desiredSignal hN hE hρt hγMin
      β hβ0 hβMax hΦ a ha M hMc hγ k)) (hxc_meas k)
  have hiui := tendstoInMeasure_finset_sum_zero (Finset.univ.erase k) fun k' hk' ↦
    tendstoInMeasure_mul_right_zero (tendstoInMeasure_comp_measurePreserving mp
      (fun _ ↦ by fun_prop) measurable_const (tendstoInMeasure_caseI_interUserInterference hN hE
        hρt hγMin β hβ0 hβMax hΦ a ha M hMc hγ (Finset.ne_of_mem_erase hk').symm)) (hxc_meas k')
  have htot := tendstoInMeasure_add_zero (tendstoInMeasure_add_zero hds hiui)
    (tendstoInMeasure_caseI_sensingInterference_with_symbols (τt := τt) hN hL hE hc
      β hβ0 hβMax d lam θ a ha M hMs μxc μxr hxr hxr_bd k)
  rw [tendstoInMeasure_iff_norm] at htot ⊢
  refine fun ε hε ↦ (htot ε hε).congr' ((hMs.eventually (eventually_gt_atTop 0)).mono fun n hn ↦
    congr_arg P (Set.ext fun ω ↦ ?_))
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero]
  rw [mrReceivedSignal_equalPower_caseI_eq β Φ d lam θ a (truncAP (M n) ω.1) ω.2.1 (fun m ↦
      ω.2.2.1 m.val) (ω.2.2.2 k) k hE hN hL hc hn (hRatio n) ha
    (fun m j ↦ mmseGain_nonneg (Nat.cast_nonneg _) hρt (hβ0 m j))]
  simp_rw [apChannelVec_eq_truncAP, apGHat_eq_truncAP]
  let fC (m : ℕ) (k' : Fin K) : ℂ := ((Real.sqrt (ebar E γ a m / (N : ℝ)) /
    (cAPCount a (M n) : ℝ) : ℝ) : ℂ) * (star (apChannelVec β ω.1 m k) ⬝ᵥ apGHat ρt β Φ ω.1 m k')
  let fS (m : ℕ) : ℂ := ∑ l : Fin L, ((Real.sqrt ((1 - a m) * E / ((N : ℝ) * (L : ℝ))) / (c *
    (sAPCount a (M n) : ℝ)) : ℝ) : ℂ) * (star (apChannelVec β ω.1 m k) ⬝ᵥ ulaResponse d lam
    (θ m l) N) * ω.2.2.1 m l
  have h_erase : (∑ k' ∈ Finset.univ.erase k, (∑ m : Fin (M n), fC m.val k') * ω.2.1 k') =
      ∑ k' ∈ Finset.univ.erase k, (∑ m ∈ Finset.range (M n), fC m k') * ω.2.1 k' :=
    Finset.sum_congr rfl fun k' _ ↦ by rw [Fin.sum_univ_eq_sum_range (fun m ↦ fC m k') (M n)]
  refine iff_of_eq (congr_arg (fun z : ℂ ↦ ε ≤ ‖z‖) ?_)
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ fC m k) (M n), h_erase,
    Fin.sum_univ_eq_sum_range fS (M n)]; dsimp only [fC, fS, γ]; ring

/-- Non-vacuity witness: for every positive `K, L, τt, N`, `K ≤ τt`, `ρt > 0`, and positive
rational AP-ratio `c : ℚ`, there exist a periodic `{0, 1}` schedule `a`, nondegenerate channel
gains `β`, orthonormal pilot matrix `Φ`, deterministic ULA angles `θ`, expanding AP count `M`,
positive bounds `E, βMax, γMin, Cr`, and canonical Gaussian symbol laws satisfying all Case I
asymptotic hypotheses and Eq. `(34)`. -/
theorem exists_caseI_schedule {K L τt N : ℕ} (hK : 0 < K) (hL : 0 < L) (hτ : K ≤ τt)
    (hN : 0 < N) {ρt : ℝ} (hρt : 0 < ρt) {c : ℚ} (hc : 0 < c) :
    ∃ (a : ℕ → ℝ) (β : ℕ → Fin K → ℝ) (Φ : Matrix (Fin τt) (Fin K) ℂ)
      (θ : ℕ → Fin L → ℝ) (M : ℕ → ℕ) (E βMax γMin Cr : ℝ)
      (μxc : Measure (Fin K → ℂ)) (μxr : Measure (ℕ → Fin L → ℂ))
      (_ : IsProbabilityMeasure μxc) (_ : IsProbabilityMeasure μxr),
      0 ≤ E ∧ 0 < γMin ∧ 0 ≤ Cr ∧ (∀ m, a m = 0 ∨ a m = 1) ∧
      (∀ m k', 0 ≤ β m k' ∧ β m k' ≤ βMax) ∧ Φᴴ * Φ = 1 ∧
      (∀ n, (cAPCount a (M n) : ℝ) = (c : ℝ) * (sAPCount a (M n) : ℝ)) ∧
      Tendsto (fun n ↦ (sAPCount a (M n) : ℝ)) atTop atTop ∧
      (∀ m, γMin ≤ ∑ k', mmseGain (τt : ℝ) ρt (β m k')) ∧
      (∀ m l, MemLp (fun x : ℕ → Fin L → ℂ ↦ x m l) 2 μxr ∧ ∫ x, ‖x m l‖ ^ 2 ∂μxr ≤ Cr) ∧
      ∀ d lam (k : Fin K),
        let γ : ℕ → Fin K → ℝ := fun m j ↦ mmseGain (τt : ℝ) ρt (β m j)
        TendstoInMeasure (expandingAPMeasure K L τt N μxc μxr)
          (fun n ω ↦
            mrReceivedSignal (E / (cAPCount a (M n) : ℝ) ^ 2) ρt
              (fun m : Fin (M n) ↦ β m.val) Φ d lam (fun m : Fin (M n) ↦ θ m.val)
              (fun m : Fin (M n) ↦ a m.val)
              (equalPowerCom (fun m : Fin (M n) ↦ γ m.val) N) (fun _ _ ↦ equalPowerSen N L)
              (truncAP (M n) ω.1) ω.2.1 (fun m : Fin (M n) ↦ ω.2.2.1 m.val) (ω.2.2.2 k) k -
            ((∑ m ∈ Finset.range (M n),
              ((Real.sqrt ((N : ℝ) * ebar E γ a m) * (γ m k / (cAPCount a (M n) : ℝ)) : ℝ) :
                ℂ)) * ω.2.1 k + ω.2.2.2 k))
          atTop 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_orthonormalPilotMatrix hτ
  let p : ℕ := c.num.natAbs; let q : ℕ := c.den; let B : ℕ := p + q
  let a : ℕ → ℝ := fun m ↦ if m % B < p then 1 else 0
  let M : ℕ → ℕ := fun n ↦ (n + 1) * B; let β : ℕ → Fin K → ℝ := fun _ _ ↦ 1
  let μxc : Measure (Fin K → ℂ) := properComplexGaussianMeasure 0 1
  let μxr : Measure (ℕ → Fin L → ℂ) :=
    Measure.infinitePi fun _ : ℕ ↦ properComplexGaussianMeasure (0 : Fin L → ℂ) 1
  have hq : 0 < q := Nat.pos_of_ne_zero c.den_nz
  have ha : ∀ m, a m = 0 ∨ a m = 1 := fun m ↦ by dsimp only [a]; split_ifs <;> simp
  have ha1 (m : ℕ) : a m = 1 ↔ m % B < p := by dsimp only [a]; split_ifs <;> simp_all
  have hc_count (k : ℕ) : cAPCount a (k * B) = k * p := by
    induction k with
    | zero => simp [cAPCount_def]
    | succ k ih =>
        have hblk : ((Finset.range B).map (addLeftEmbedding (k * B))).filter (fun m ↦ a m = 1) =
            (Finset.range p).map (addLeftEmbedding (k * B)) := by
          rw [Finset.filter_map]; congr 1; ext r
          simp only [Finset.mem_filter, Finset.mem_range, Function.comp_apply,
            addLeftEmbedding_apply, ha1]
          exact ⟨fun ⟨hr, h⟩ ↦ by rwa [add_comm, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt hr] at h, fun hr ↦ ⟨by omega, by rwa [add_comm,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]⟩⟩
        rw [cAPCount_def, Nat.succ_mul, Finset.range_add_eq_union, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map,
              addLeftEmbedding_apply] at h1 h2; rcases h2.1 with ⟨r, _, rfl⟩; omega),
          ← cAPCount_def, ih, hblk, Finset.card_map, Finset.card_range, Nat.succ_mul]
  have hs_count (k : ℕ) : sAPCount a (k * B) = k * q := Nat.add_left_cancel
    ((hc_count k ▸ cAPCount_add_sAPCount ha (k * B)).trans (Nat.mul_add k p q))
  have hRatio (n : ℕ) : (cAPCount a (M n) : ℝ) = (c : ℝ) * (sAPCount a (M n) : ℝ) := by
    simp only [M, hc_count, hs_count, q, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hnat : (p : ℤ) = c.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hc).le
    rw [Rat.cast_def, ← show (p : ℝ) = (c.num : ℝ) from by exact_mod_cast hnat]
    field_simp [Nat.cast_ne_zero.mpr hq.ne']
  have hMs : Tendsto (fun n ↦ (sAPCount a (M n) : ℝ)) atTop atTop := by
    simp_rw [M, hs_count, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
      (Nat.cast_pos.mpr hq)
  have hγMin : 0 < (K : ℝ) * mmseGain (τt : ℝ) ρt 1 := mul_pos (Nat.cast_pos.mpr hK)
    (mmseGain_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hK hτ)) hρt one_pos)
  have hm_law (m : ℕ) : HasLaw (fun x : ℕ → Fin L → ℂ ↦ x m) (properComplexGaussianMeasure
      (0 : Fin L → ℂ) 1) μxr := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦
      properComplexGaussianMeasure (0 : Fin L → ℂ) 1) m).hasLaw
  have hxr (m : ℕ) (l : Fin L) : MemLp (fun x : ℕ → Fin L → ℂ ↦ x m l) 2 μxr := by
    simpa [Function.comp_def] using
      (hm_law m).memLp_comp (memLp_apply_properComplexGaussianMeasure 0 1 l 2 (by simp))
  have hxr_bd (m : ℕ) (l : Fin L) : ∫ x, ‖x m l‖ ^ 2 ∂μxr ≤ 1 := le_of_eq <| by
    have he := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin L → ℂ)
      Matrix.PosDef.one.posSemidef l
    simpa [Function.comp_def] using ((hm_law m).integral_comp (Continuous.aestronglyMeasurable
      (by fun_prop : Continuous fun z : Fin L → ℂ ↦ ‖z l‖ ^ 2))).trans (by simpa using he)
  have hγ_sum (m : ℕ) : (K : ℝ) * mmseGain (τt : ℝ) ρt 1 ≤
      ∑ k' : Fin K, mmseGain (τt : ℝ) ρt (β m k') := by simp [β]
  exact ⟨a, β, Φ, fun _ _ ↦ 0, M, 1, 1, _, 1, μxc, μxr, inferInstance, inferInstance, zero_le_one,
    hγMin, zero_le_one, ha, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, hΦ, hRatio, hMs, hγ_sum,
    fun m l ↦ ⟨hxr m l, hxr_bd m l⟩, fun d lam k ↦ tendstoInMeasure_caseI_receivedSignal hN hL
      zero_le_one hρt.le (Rat.cast_pos.mpr hc) hγMin β (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
      hΦ d lam (fun _ _ ↦ 0) a ha M hRatio hMs hγ_sum μxc μxr hxr hxr_bd k⟩

end Papers.arxiv_2404_17263
