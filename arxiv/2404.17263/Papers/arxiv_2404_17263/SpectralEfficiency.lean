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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2404_17263.ZeroForcingLemma

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Downlink Spectral Efficiency, UatF Decomposition, and Proposition 1

Downlink transmit signal vectors (`Eq. (4)`, `Eq. (5)`, `Eq. (7)`), canonical downlink signal
probability space `DownlinkSignalSpace`, use-and-then-forget (UatF) decomposition
(`Eqs. (14)–(17)`), Appendix B closed-form expectations, Proposition 1,
Remark 1 pure MR and ZF specializations, and an explicit counterexample to the paper's Eq. `(19)`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Final.tex` (`arXiv:2404.17263v1`):
  - Section II-B (`L530`, `L539`), Section II-C (`L565–732`): `txComVec`, `txSenVec`, `txAPVec`,
    `downlinkReceivedSignal`, `uatfDS`, `uatfBU`, `uatfIUI`, `uatfIR`, `uatfSINR`, `uatfSE`,
    `proposition1_uatfSINR_eq_sinrTrue`, `proposition1_uatfSE_eq`, `remark1_sinrTrue_mr`,
    `remark1_sinrTrue_zf`, `remark1_uatfSINR_mr`, `remark1_uatfSINR_zf`.
  - Appendix B (`L1619–1754`): `uatfDS_eq`, `integral_normSq_uatfBU`,
    `integral_normSq_uatfIUI`, `integral_normSq_uatfIR`.

## Formalization Notes

- Section II-C (`L616–618`) and Appendix B (`L1725–1729`) write `m ∈ Z_k, m ∈ M_k` in the
  inter-user interference sum instead of `m ∈ Z_{k'}, m ∈ M_{k'}`; `L648–651` writes `k'` in
  `BU_k` instead of `k`; `L660` writes `g_{mk}^T` instead of `g_{mk}^†`; Eq. `(19)` (`L726`,
  `figure*` float) uses receiver-index indicators `ζ_m^{Z_k}, ζ_m^{M_k}` instead of
  transmitter-index indicators `δ_{k'}^{S_m}, δ_{k'}^{W_m}` (`exists_sinrPaper_counterexample`).
-/

public section

namespace Papers.arxiv_2404_17263

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix

/-! ### Section 1: AP Sets, Downlink Transmit Vectors, and Canonical Signal Space -/

/-- Set `Z_k = {m : k ∈ S m}` of APs applying ZF precoding to UE `k`. -/
def zfAPSet {M K : ℕ} (S : Fin M → Finset (Fin K)) (k : Fin K) : Finset (Fin M) :=
  Finset.univ.filter fun m ↦ k ∈ S m

lemma zfAPSet_def {M K : ℕ} (S : Fin M → Finset (Fin K)) (k : Fin K) :
    zfAPSet S k = Finset.univ.filter fun m ↦ k ∈ S m := (rfl)

@[simp] lemma mem_zfAPSet {M K : ℕ} {S : Fin M → Finset (Fin K)} {k : Fin K} {m : Fin M} :
    m ∈ zfAPSet S k ↔ k ∈ S m := by simp [zfAPSet_def]

/-- Set `M_k = {m : k ∈ W m}` of APs applying MR precoding to UE `k`. -/
def mrAPSet {M K : ℕ} (W : Fin M → Finset (Fin K)) (k : Fin K) : Finset (Fin M) :=
  Finset.univ.filter fun m ↦ k ∈ W m

lemma mrAPSet_def {M K : ℕ} (W : Fin M → Finset (Fin K)) (k : Fin K) :
    mrAPSet W k = Finset.univ.filter fun m ↦ k ∈ W m := (rfl)

@[simp] lemma mem_mrAPSet {M K : ℕ} {W : Fin M → Finset (Fin K)} {k : Fin K} {m : Fin M} :
    m ∈ mrAPSet W k ↔ k ∈ W m := by simp [mrAPSet_def]

theorem IsUEPartition.disjoint_zfAPSet_mrAPSet {M K : ℕ} {S W : Fin M → Finset (Fin K)}
    (hP : IsUEPartition S W) (k : Fin K) : Disjoint (zfAPSet S k) (mrAPSet W k) :=
  Finset.disjoint_left.mpr fun m hmS hmW ↦
    (hP.mem_weak_iff m k).mp (mem_mrAPSet.mp hmW) (mem_zfAPSet.mp hmS)

theorem IsUEPartition.zfAPSet_union_mrAPSet {M K : ℕ} {S W : Fin M → Finset (Fin K)}
    (hP : IsUEPartition S W) (k : Fin K) : zfAPSet S k ∪ mrAPSet W k = Finset.univ := by
  ext m; simp only [Finset.mem_union, mem_zfAPSet, mem_mrAPSet, hP.mem_weak_iff, Finset.mem_univ,
    iff_true]; exact em (k ∈ S m)

/-- Communication transmit vector `x_{c,m}` from C-AP `m` (`Eq. (7)`, `eq:xcm`). -/
noncomputable def txComVec {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (ηc : Fin M → Fin K → ℝ)
    (ω : UplinkPilotSpace M K τt N) (xc : Fin K → ℂ) (m : Fin M) : Fin N → ℂ :=
  ∑ k ∈ S m, (Real.sqrt (ρ * ηc m k) : ℂ) • (xc k • zfPrecoder ρt β Φ S ω m k) +
    ∑ k ∈ W m, (Real.sqrt (ρ * ηc m k) : ℂ) • (xc k • mrPrecoder ρt β Φ ω m k)

lemma txComVec_def {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (ηc : Fin M → Fin K → ℝ)
    (ω : UplinkPilotSpace M K τt N) (xc : Fin K → ℂ) (m : Fin M) :
    txComVec ρ ρt β Φ S W ηc ω xc m =
      ∑ k ∈ S m, (Real.sqrt (ρ * ηc m k) : ℂ) • (xc k • zfPrecoder ρt β Φ S ω m k) +
        ∑ k ∈ W m, (Real.sqrt (ρ * ηc m k) : ℂ) • (xc k • mrPrecoder ρt β Φ ω m k) := (rfl)

/-- Sensing probing transmit vector `x_{r,m}` from S-AP `m` (`Eq. (5)`, `L539`). -/
noncomputable def txSenVec {M L N : ℕ} (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (ηs : Fin M → Fin L → ℝ) (xr : Fin M → Fin L → ℂ) (m : Fin M) : Fin N → ℂ :=
  ∑ l : Fin L, (Real.sqrt (ρ * ηs m l) : ℂ) • (xr m l • ulaResponse d lam (θ m l) N)

lemma txSenVec_def {M L N : ℕ} (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ) (ηs : Fin M → Fin L → ℝ)
    (xr : Fin M → Fin L → ℂ) (m : Fin M) : txSenVec ρ d lam θ ηs xr m =
    ∑ l : Fin L, (Real.sqrt (ρ * ηs m l) : ℂ) • (xr m l • ulaResponse d lam (θ m l) N) := (rfl)

/-- Combined downlink transmit vector `x_m = √a_m x_{c,m} + √(1 - a_m) x_{r,m}`
(`Eq. (4)`, `L530`). -/
noncomputable def txAPVec {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (ω : UplinkPilotSpace M K τt N) (xc : Fin K → ℂ) (xr : Fin M → Fin L → ℂ) (m : Fin M) :
    Fin N → ℂ :=
  (Real.sqrt (a m) : ℂ) • txComVec ρ ρt β Φ S W ηc ω xc m +
    (Real.sqrt (1 - a m) : ℂ) • txSenVec ρ d lam θ ηs xr m

lemma txAPVec_def {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (ω : UplinkPilotSpace M K τt N) (xc : Fin K → ℂ) (xr : Fin M → Fin L → ℂ) (m : Fin M) :
    txAPVec ρ ρt β Φ S W d lam θ a ηc ηs ω xc xr m =
      (Real.sqrt (a m) : ℂ) • txComVec ρ ρt β Φ S W ηc ω xc m +
        (Real.sqrt (1 - a m) : ℂ) • txSenVec ρ d lam θ ηs xr m := (rfl)

/-- Downlink received signal `y_k = ∑_m g_{mk}† x_m + n_k` at UE `k` (`Eq. (13)`, `L613–620`). -/
noncomputable def downlinkReceivedSignal {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (ω : UplinkPilotSpace M K τt N) (xc : Fin K → ℂ) (xr : Fin M → Fin L → ℂ) (nk : Fin K → ℂ)
    (k : Fin K) : ℂ :=
  ∑ m : Fin M, star (channelVec β ω m k) ⬝ᵥ txAPVec ρ ρt β Φ S W d lam θ a ηc ηs ω xc xr m +
    nk k

lemma downlinkReceivedSignal_def {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (ω : UplinkPilotSpace M K τt N) (xc : Fin K → ℂ) (xr : Fin M → Fin L → ℂ) (nk : Fin K → ℂ)
    (k : Fin K) : downlinkReceivedSignal ρ ρt β Φ S W d lam θ a ηc ηs ω xc xr nk k =
    ∑ m : Fin M, star (channelVec β ω m k) ⬝ᵥ
      txAPVec ρ ρt β Φ S W d lam θ a ηc ηs ω xc xr m + nk k := (rfl)

private lemma dotProduct_finset_sum_right {N : ℕ} {α : Type*} (u : Fin N → ℂ) (s : Finset α)
    (f : α → Fin N → ℂ) : u ⬝ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, u ⬝ᵥ f i := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

/-- Repaired expansion of `downlinkReceivedSignal` into desired signal `x_{c,k}`, inter-user
interference `x_{c,k'}` (`m ∈ Z_{k'}` and `m ∈ M_{k'}`), S-AP interference, and noise. -/
theorem downlinkReceivedSignal_eq_expanded {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) {a : Fin M → ℝ} (ha : ∀ m, a m ∈ Set.Icc 0 1)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (ω : UplinkPilotSpace M K τt N)
    (xc : Fin K → ℂ) (xr : Fin M → Fin L → ℂ) (nk : Fin K → ℂ) (k : Fin K) :
    downlinkReceivedSignal ρ ρt β Φ S W d lam θ a ηc ηs ω xc xr nk k =
      (∑ m ∈ zfAPSet S k, (Real.sqrt (a m * ρ * ηc m k) : ℂ) *
          (star (channelVec β ω m k) ⬝ᵥ zfPrecoder ρt β Φ S ω m k) +
        ∑ m ∈ mrAPSet W k, (Real.sqrt (a m * ρ * ηc m k) : ℂ) *
          (star (channelVec β ω m k) ⬝ᵥ mrPrecoder ρt β Φ ω m k)) * xc k +
      ∑ k' ∈ Finset.univ.erase k,
        (∑ m ∈ zfAPSet S k', (Real.sqrt (a m * ρ * ηc m k') : ℂ) *
            (star (channelVec β ω m k) ⬝ᵥ zfPrecoder ρt β Φ S ω m k') +
          ∑ m ∈ mrAPSet W k', (Real.sqrt (a m * ρ * ηc m k') : ℂ) *
            (star (channelVec β ω m k) ⬝ᵥ mrPrecoder ρt β Φ ω m k')) * xc k' +
      ∑ m : Fin M, ∑ l : Fin L, (Real.sqrt ((1 - a m) * ρ * ηs m l) : ℂ) *
        (star (channelVec β ω m k) ⬝ᵥ ulaResponse d lam (θ m l) N) * xr m l + nk k := by
  classical
  have hsqrtC (m k') : Real.sqrt (a m) * Real.sqrt (ρ * ηc m k') =
      Real.sqrt (a m * ρ * ηc m k') := by rw [← Real.sqrt_mul (ha m).1, mul_assoc]
  have hsqrtS (m l) : Real.sqrt (1 - a m) * Real.sqrt (ρ * ηs m l) =
      Real.sqrt ((1 - a m) * ρ * ηs m l) := by
    rw [← Real.sqrt_mul (sub_nonneg.mpr (ha m).2), mul_assoc]
  have hcom (m : Fin M) : (Real.sqrt (a m) : ℂ) *
      (star (channelVec β ω m k) ⬝ᵥ txComVec ρ ρt β Φ S W ηc ω xc m) =
      ∑ k' : Fin K, ((if k' ∈ S m then (Real.sqrt (a m * ρ * ηc m k') : ℂ) *
          (star (channelVec β ω m k) ⬝ᵥ zfPrecoder ρt β Φ S ω m k') else 0) +
        (if k' ∈ W m then (Real.sqrt (a m * ρ * ηc m k') : ℂ) *
          (star (channelVec β ω m k) ⬝ᵥ mrPrecoder ρt β Φ ω m k') else 0)) * xc k' := by
    rw [txComVec_def, dotProduct_add, dotProduct_finset_sum_right, dotProduct_finset_sum_right,
      mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, hsqrtC, add_mul,
      Finset.sum_add_distrib]
    congr 1 <;> · simp_rw [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
                  exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsen (m : Fin M) : (Real.sqrt (1 - a m) : ℂ) *
      (star (channelVec β ω m k) ⬝ᵥ txSenVec ρ d lam θ ηs xr m) =
      ∑ l : Fin L, (Real.sqrt ((1 - a m) * ρ * ηs m l) : ℂ) *
        (star (channelVec β ω m k) ⬝ᵥ ulaResponse d lam (θ m l) N) * xr m l := by
    rw [txSenVec_def, dotProduct_finset_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, hsqrtS]; ring
  rw [downlinkReceivedSignal_def]; simp_rw [txAPVec_def, dotProduct_add, dotProduct_smul,
    smul_eq_mul, Finset.sum_add_distrib, hsen, hcom]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, Finset.sum_add_distrib, zfAPSet_def, mrAPSet_def, Finset.sum_filter]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]

/-- Canonical downlink signal sample space: uplink pilot realization, data symbols `x_c`,
sensing symbols `x_r`, and UE receiver noise `n`. -/
abbrev DownlinkSignalSpace (M K L τt N : ℕ) : Type :=
  UplinkPilotSpace M K τt N × (Fin K → ℂ) × (Fin M → Fin L → ℂ) × (Fin K → ℂ)

/-- Canonical product probability measure on `DownlinkSignalSpace M K L τt N`. -/
noncomputable def downlinkSignalMeasure (M K L τt N : ℕ) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) : Measure (DownlinkSignalSpace M K L τt N) :=
  (uplinkPilotMeasure M K τt N).prod ((Measure.pi μxc).prod
    ((Measure.pi fun m : Fin M ↦ Measure.pi (μxr m)).prod
      (properComplexGaussianMeasure (0 : Fin K → ℂ) 1)))

lemma downlinkSignalMeasure_def (M K L τt N : ℕ) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) : downlinkSignalMeasure M K L τt N μxc μxr =
    (uplinkPilotMeasure M K τt N).prod ((Measure.pi μxc).prod
      ((Measure.pi fun m : Fin M ↦ Measure.pi (μxr m)).prod
        (properComplexGaussianMeasure (0 : Fin K → ℂ) 1))) := (rfl)

instance isProbabilityMeasure_downlinkSignalMeasure (M K L τt N : ℕ)
    (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k, IsProbabilityMeasure (μxc k)] [∀ m l, IsProbabilityMeasure (μxr m l)] :
    IsProbabilityMeasure (downlinkSignalMeasure M K L τt N μxc μxr) := by
  rw [downlinkSignalMeasure_def]; infer_instance

/-! ### Section 2: UatF Decomposition (`Eqs. (14)–(17)`) -/

private lemma measurable_dotProduct_star {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {f g : Ω → Fin N → ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ star (f ω) ⬝ᵥ g ω) :=
  Finset.measurable_sum Finset.univ fun n _ ↦
    (continuous_star.measurable.comp ((measurable_pi_apply n).comp hf)).mul
      ((measurable_pi_apply n).comp hg)

/-- Effective coherent signal gain at UE `k` before expectation (`Eq. (15a)`). -/
noncomputable def uatfEffectiveGain {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ω : UplinkPilotSpace M K τt N) (k : Fin K) : ℂ :=
  ∑ m ∈ zfAPSet S k, (Real.sqrt (a m * ρ * ηc m k) : ℂ) *
      (star (channelVec β ω m k) ⬝ᵥ zfPrecoder ρt β Φ S ω m k) +
    ∑ m ∈ mrAPSet W k, (Real.sqrt (a m * ρ * ηc m k) : ℂ) *
      (star (channelVec β ω m k) ⬝ᵥ mrPrecoder ρt β Φ ω m k)

lemma uatfEffectiveGain_def {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ω : UplinkPilotSpace M K τt N) (k : Fin K) :
    uatfEffectiveGain ρ ρt β Φ S W a ηc ω k =
      ∑ m ∈ zfAPSet S k, (Real.sqrt (a m * ρ * ηc m k) : ℂ) *
          (star (channelVec β ω m k) ⬝ᵥ zfPrecoder ρt β Φ S ω m k) +
        ∑ m ∈ mrAPSet W k, (Real.sqrt (a m * ρ * ηc m k) : ℂ) *
          (star (channelVec β ω m k) ⬝ᵥ mrPrecoder ρt β Φ ω m k) := (rfl)

@[fun_prop]
lemma measurable_uatfEffectiveGain {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (k : Fin K) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ uatfEffectiveGain ρ ρt β Φ S W a ηc ω k) := by
  simp only [uatfEffectiveGain_def]
  exact (Finset.measurable_sum _ fun m _ ↦ measurable_const.mul (measurable_dotProduct_star
      (measurable_channelVec β m k) (measurable_zfPrecoder ρt β Φ S m k))).add
    (Finset.measurable_sum _ fun m _ ↦ measurable_const.mul (measurable_dotProduct_star
      (measurable_channelVec β m k) (measurable_mrPrecoder ρt β Φ m k)))

/-- Desired signal strength `DS_k = 𝔼[uatfEffectiveGain]` (`Eq. (15a)`). -/
noncomputable def uatfDS {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (k : Fin K) : ℂ :=
  ∫ ω : UplinkPilotSpace M K τt N,
    uatfEffectiveGain ρ ρt β Φ S W a ηc ω k ∂uplinkPilotMeasure M K τt N

lemma uatfDS_def {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (k : Fin K) : uatfDS (N := N) ρ ρt β Φ S W a ηc k =
    ∫ ω : UplinkPilotSpace M K τt N,
      uatfEffectiveGain ρ ρt β Φ S W a ηc ω k ∂uplinkPilotMeasure M K τt N := (rfl)

/-- Beamforming gain uncertainty `BU_k` at UE `k` (`Eq. (15b)` with repaired `k`). -/
noncomputable def uatfBU {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ω : UplinkPilotSpace M K τt N) (k : Fin K) : ℂ :=
  uatfEffectiveGain ρ ρt β Φ S W a ηc ω k - uatfDS (N := N) ρ ρt β Φ S W a ηc k

lemma uatfBU_def {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ω : UplinkPilotSpace M K τt N) (k : Fin K) :
    uatfBU ρ ρt β Φ S W a ηc ω k =
      uatfEffectiveGain ρ ρt β Φ S W a ηc ω k - uatfDS (N := N) ρ ρt β Φ S W a ηc k := (rfl)

@[fun_prop]
lemma measurable_uatfBU {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (k : Fin K) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ uatfBU ρ ρt β Φ S W a ηc ω k) :=
  (measurable_uatfEffectiveGain ρ ρt β Φ S W a ηc k).sub measurable_const

/-- Inter-user interference coefficient `IUI_{kk'}` (`Eq. (15c)` with repaired `Z_{k'}, M_{k'}`). -/
noncomputable def uatfIUI {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ω : UplinkPilotSpace M K τt N) (k k' : Fin K) : ℂ :=
  ∑ m ∈ zfAPSet S k', (Real.sqrt (a m * ρ * ηc m k') : ℂ) *
      (star (channelVec β ω m k) ⬝ᵥ zfPrecoder ρt β Φ S ω m k') +
    ∑ m ∈ mrAPSet W k', (Real.sqrt (a m * ρ * ηc m k') : ℂ) *
      (star (channelVec β ω m k) ⬝ᵥ mrPrecoder ρt β Φ ω m k')

lemma uatfIUI_def {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (ω : UplinkPilotSpace M K τt N) (k k' : Fin K) :
    uatfIUI ρ ρt β Φ S W a ηc ω k k' =
      ∑ m ∈ zfAPSet S k', (Real.sqrt (a m * ρ * ηc m k') : ℂ) *
          (star (channelVec β ω m k) ⬝ᵥ zfPrecoder ρt β Φ S ω m k') +
        ∑ m ∈ mrAPSet W k', (Real.sqrt (a m * ρ * ηc m k') : ℂ) *
          (star (channelVec β ω m k) ⬝ᵥ mrPrecoder ρt β Φ ω m k') := (rfl)

@[fun_prop]
lemma measurable_uatfIUI {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (k k' : Fin K) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ uatfIUI ρ ρt β Φ S W a ηc ω k k') := by
  simp only [uatfIUI_def]
  exact (Finset.measurable_sum _ fun m _ ↦ measurable_const.mul (measurable_dotProduct_star
      (measurable_channelVec β m k) (measurable_zfPrecoder ρt β Φ S m k'))).add
    (Finset.measurable_sum _ fun m _ ↦ measurable_const.mul (measurable_dotProduct_star
      (measurable_channelVec β m k) (measurable_mrPrecoder ρt β Φ m k')))

/-- S-AP probing interference `IR_k` at UE `k` (`Eq. (15d)`, `L660` with `g_{mk}†`). -/
noncomputable def uatfIR {M K L τt N : ℕ} (ρ : ℝ) (β : Fin M → Fin K → ℝ) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ)
    (ω : UplinkPilotSpace M K τt N) (xr : Fin M → Fin L → ℂ) (k : Fin K) : ℂ :=
  ∑ m : Fin M, ∑ l : Fin L, (Real.sqrt ((1 - a m) * ρ * ηs m l) : ℂ) *
    (star (channelVec β ω m k) ⬝ᵥ ulaResponse d lam (θ m l) N) * xr m l

lemma uatfIR_def {M K L τt N : ℕ} (ρ : ℝ) (β : Fin M → Fin K → ℝ) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ)
    (ω : UplinkPilotSpace M K τt N) (xr : Fin M → Fin L → ℂ) (k : Fin K) :
    uatfIR ρ β d lam θ a ηs ω xr k = ∑ m : Fin M, ∑ l : Fin L,
      (Real.sqrt ((1 - a m) * ρ * ηs m l) : ℂ) *
        (star (channelVec β ω m k) ⬝ᵥ ulaResponse d lam (θ m l) N) * xr m l := (rfl)

/-- UatF effective downlink SINR (`Eq. (17)`, `eq:dLSE`). -/
noncomputable def uatfSINR {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ) (k : Fin K) : ℝ :=
  let P := downlinkSignalMeasure M K L τt N μxc μxr
  ‖uatfDS (N := N) ρ ρt β Φ S W a ηc k‖ ^ 2 /
    ((∫ z : DownlinkSignalSpace M K L τt N, ‖uatfBU (N := N) ρ ρt β Φ S W a ηc z.1 k‖ ^ 2 ∂P) +
      ∑ k' ∈ Finset.univ.erase k,
        (∫ z : DownlinkSignalSpace M K L τt N, ‖uatfIUI ρ ρt β Φ S W a ηc z.1 k k'‖ ^ 2 ∂P) +
      (∫ z : DownlinkSignalSpace M K L τt N, ‖uatfIR ρ β d lam θ a ηs z.1 z.2.2.1 k‖ ^ 2 ∂P) + 1)

lemma uatfSINR_def {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ) (k : Fin K) :
    uatfSINR (N := N) ρ ρt β Φ S W d lam θ a ηc ηs μxc μxr k =
      let P := downlinkSignalMeasure M K L τt N μxc μxr
      ‖uatfDS (N := N) ρ ρt β Φ S W a ηc k‖ ^ 2 /
        ((∫ z, ‖uatfBU (N := N) ρ ρt β Φ S W a ηc z.1 k‖ ^ 2 ∂P) +
          ∑ k' ∈ Finset.univ.erase k, (∫ z, ‖uatfIUI ρ ρt β Φ S W a ηc z.1 k k'‖ ^ 2 ∂P) +
          (∫ z, ‖uatfIR ρ β d lam θ a ηs z.1 z.2.2.1 k‖ ^ 2 ∂P) + 1) := (rfl)

/-- UatF achievable downlink spectral efficiency (`Eq. (16)`, `eq:SE`). -/
noncomputable def uatfSE {M K L τt N : ℕ} (τ ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ) (k : Fin K) : ℝ :=
  spectralEfficiency τ (τt : ℝ) (uatfSINR (N := N) ρ ρt β Φ S W d lam θ a ηc ηs μxc μxr k)

lemma uatfSE_def {M K L τt N : ℕ} (τ ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ) (k : Fin K) :
    uatfSE (N := N) τ ρ ρt β Φ S W d lam θ a ηc ηs μxc μxr k = spectralEfficiency τ (τt : ℝ)
      (uatfSINR (N := N) ρ ρt β Φ S W d lam θ a ηc ηs μxc μxr k) := (rfl)

/-- UatF decomposition (`Eq. (14)`, `eq:yk:utf`) of the downlink received signal `y_k`. -/
theorem downlinkReceivedSignal_eq_uatf {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) {a : Fin M → ℝ} (ha : ∀ m, a m ∈ Set.Icc 0 1)
    (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (ω : UplinkPilotSpace M K τt N)
    (xc : Fin K → ℂ) (xr : Fin M → Fin L → ℂ) (nk : Fin K → ℂ) (k : Fin K) :
    downlinkReceivedSignal ρ ρt β Φ S W d lam θ a ηc ηs ω xc xr nk k =
      uatfDS (N := N) ρ ρt β Φ S W a ηc k * xc k +
        uatfBU (N := N) ρ ρt β Φ S W a ηc ω k * xc k +
        ∑ k' ∈ Finset.univ.erase k, uatfIUI ρ ρt β Φ S W a ηc ω k k' * xc k' +
        uatfIR ρ β d lam θ a ηs ω xr k + nk k := by
  rw [downlinkReceivedSignal_eq_expanded ρ ρt β Φ S W d lam θ ha ηc ηs ω xc xr nk k,
    uatfBU_def, ← uatfEffectiveGain_def, uatfIR_def]; simp only [uatfIUI_def]; ring

/-! ### Section 3: Appendix B Moment Helpers and Closed-Form Expectations -/

private lemma integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
  have h := integral_ofReal (𝕜 := ℂ) (f := f) (μ := μ); rwa [RCLike.ofReal_eq_complex_ofReal] at h

private lemma hasLaw_sqrt_smul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : ℕ}
    {Z : Ω → Fin N → ℂ} (hZ : HasLaw Z (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) P)
    {v : ℝ} (hv : 0 ≤ v) : HasLaw (fun ω ↦ (Real.sqrt v : ℂ) • Z ω)
      (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v : ℂ) • 1)) P := by
  let L : Matrix (Fin N) (Fin N) ℂ := (Real.sqrt v : ℂ) • 1
  have haff := hZ.affine_properComplexGaussianMeasure Matrix.PosDef.one.posSemidef L 0
  have hcov : L * 1 * Lᴴ = (v : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j; simp only [L, Matrix.mul_one, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.conjTranspose_one, Algebra.smul_mul_assoc,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, ← Complex.ofReal_mul, Real.mul_self_sqrt hv]
  simp only [Matrix.mulVec_zero, add_zero] at haff
  rwa [show (fun ω ↦ L *ᵥ Z ω) = fun ω ↦ (Real.sqrt v : ℂ) • Z ω from
    funext fun ω ↦ by ext n; simp [L, Matrix.smul_mulVec], hcov] at haff

private lemma hasLaw_channelVec {M K τt N : ℕ} (β : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K)
    (hβ : 0 ≤ β m k) : HasLaw (fun ω : UplinkPilotSpace M K τt N ↦ channelVec β ω m k)
      (properComplexGaussianMeasure (0 : Fin N → ℂ) ((β m k : ℂ) • 1))
      (uplinkPilotMeasure M K τt N) := by
  have h := hasLaw_sqrt_smul
    (hasLaw_smallScaleFading (M := M) (K := K) (τt := τt) (N := N) m k) hβ
  rwa [show (fun ω : UplinkPilotSpace M K τt N ↦ (Real.sqrt (β m k) : ℂ) •
      smallScaleFading ω m k) = fun ω ↦ channelVec β ω m k from funext fun ω ↦ by
    ext n; simp [channelVec_apply, smallScaleFading_apply]] at h

private lemma memLp_hasLaw_coord {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : ℕ}
    {U : Ω → Fin N → ℂ} {v : ℝ}
    (hU : HasLaw U (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v : ℂ) • 1)) P)
    (n : Fin N) : MemLp (fun ω ↦ U ω n) 2 P := by
  simpa [Function.comp_def] using
    hU.memLp_comp (memLp_apply_properComplexGaussianMeasure 0 ((v : ℂ) • 1) n 2 (by simp))

private lemma memLp_zfPrecoder_coord {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (S : Fin M → Finset (Fin K))
    (m : Fin M) {k : Fin K} (hk : k ∈ S m) (hcard : (S m).card < N) (hτ : 0 < τt)
    (hρt : 0 < ρt) (hβ : ∀ k' ∈ S m, 0 < β m k') (n : Fin N) :
    MemLp (fun ω : UplinkPilotSpace M K τt N ↦ zfPrecoder ρt β Φ S ω m k n) 2
      (uplinkPilotMeasure M K τt N) := by
  have hm : AEStronglyMeasurable (fun ω : UplinkPilotSpace M K τt N ↦
      zfPrecoder ρt β Φ S ω m k n) (uplinkPilotMeasure M K τt N) :=
    ((measurable_pi_apply n).comp (measurable_zfPrecoder ρt β Φ S m k)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).2 (Integrable.mono'
    (integrable_normSq_zfPrecoder ρt β hΦ S m hk hcard hτ hρt hβ) (hm.norm.pow 2) ?_)
  filter_upwards with ω; rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (fun x _ ↦ sq_nonneg ‖zfPrecoder ρt β Φ S ω m k x‖) (Finset.mem_univ n)

private lemma memLp_mrPrecoder_coord {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (m : Fin M) (k : Fin K)
    (hρt : 0 ≤ ρt) (hβ : 0 ≤ β m k) (n : Fin N) :
    MemLp (fun ω : UplinkPilotSpace M K τt N ↦ mrPrecoder ρt β Φ ω m k n) 2
      (uplinkPilotMeasure M K τt N) := by
  simp_rw [mrPrecoder_apply]; exact memLp_hasLaw_coord (hasLaw_gHat ρt β hΦ hρt hβ) n

private lemma zfPrecoder_eq_comp_estimateMatrix {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K)) (m : Fin M) (k : Fin K) :
    ∃ f : Matrix (Fin N) (Fin (S m).card) ℂ → Fin N → ℂ, Measurable f ∧
      ∀ ω : UplinkPilotSpace M K τt N,
        zfPrecoder ρt β Φ S ω m k = f (estimateMatrix ρt β Φ S ω m) := by
  by_cases hk : k ∈ S m
  · let f : Matrix (Fin N) (Fin (S m).card) ℂ → Fin N → ℂ := fun G ↦ (mmseGain (τt : ℝ) ρt
      (β m k) : ℂ) • (G *ᵥ (((Gᴴ * G)⁻¹) *ᵥ Pi.single (strongIndex (S m) hk) 1))
    have hinv : Measurable (fun W : Matrix (Fin (S m).card) (Fin (S m).card) ℂ ↦ W⁻¹) := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
    have hgram : Measurable (fun G : Matrix (Fin N) (Fin (S m).card) ℂ ↦ Gᴴ * G) :=
      Measurable.of_eval_matrix _ fun _ _ ↦ by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        exact Finset.measurable_sum Finset.univ fun _ _ ↦
          (continuous_star.measurable.comp Matrix.measurable_apply).mul Matrix.measurable_apply
    refine ⟨f, measurable_pi_iff.mpr fun n ↦ measurable_const.mul (Finset.measurable_sum
      Finset.univ fun j _ ↦ Matrix.measurable_apply.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        ((Matrix.measurable_apply (i := j) (j := i)).comp (hinv.comp hgram)).mul measurable_const)),
      fun ω ↦ by simp [f, zfPrecoder_of_mem _ _ _ _ _ _ hk, strongGramMatrix_def]⟩
  · exact ⟨fun _ ↦ 0, measurable_const, fun ω ↦ zfPrecoder_of_not_mem _ _ _ _ _ _ hk⟩

private lemma indepFun_gTilde_zfPrecoder {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (S : Fin M → Finset (Fin K))
    (m : Fin M) (k k' : Fin K) (hρt : 0 ≤ ρt) (hβ : ∀ m' j, 0 ≤ β m' j) :
    (fun ω : UplinkPilotSpace M K τt N ↦ gTilde ρt β Φ ω m k) ⟂ᵢ[uplinkPilotMeasure M K τt N]
      (fun ω : UplinkPilotSpace M K τt N ↦ zfPrecoder ρt β Φ S ω m k') := by
  obtain ⟨f, hf, heq⟩ := zfPrecoder_eq_comp_estimateMatrix (M := M) (K := K) (τt := τt) (N := N)
    ρt β Φ S m k'
  let idx : ↥(((S m).image (fun j : Fin K ↦ (Sum.inl (m, j) : (Fin M × Fin K) ⊕
      (Fin M × Fin K))))ᶜ) := ⟨Sum.inr (m, k), by simp⟩
  convert (indepFun_estimateMatrix_rest (M := M) (K := K) (τt := τt) (N := N)
    ρt β hΦ S m hρt hβ).symm.comp (measurable_pi_apply idx) hf using 1
  · funext ω; simp [idx]
  · exact funext heq

private lemma indepFun_channelVec_zfPrecoder_of_not_mem {M K τt N : ℕ} (ρt : ℝ)
    (β : Fin M → Fin K → ℝ) {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    (S : Fin M → Finset (Fin K)) (m : Fin M) {k k' : Fin K} (hk : k ∉ S m)
    (hρt : 0 ≤ ρt) (hβ : ∀ m' j, 0 ≤ β m' j) :
    (fun ω : UplinkPilotSpace M K τt N ↦ channelVec β ω m k) ⟂ᵢ[uplinkPilotMeasure M K τt N]
      (fun ω : UplinkPilotSpace M K τt N ↦ zfPrecoder ρt β Φ S ω m k') := by
  obtain ⟨f, hf, heq⟩ := zfPrecoder_eq_comp_estimateMatrix (M := M) (K := K) (τt := τt) (N := N)
    ρt β Φ S m k'
  let T := (S m).image (fun j : Fin K ↦ (Sum.inl (m, j) : (Fin M × Fin K) ⊕ (Fin M × Fin K)))
  let i1 : ↥(Tᶜ) := ⟨Sum.inl (m, k), by simp [T, hk]⟩
  let i2 : ↥(Tᶜ) := ⟨Sum.inr (m, k), by simp [T]⟩
  convert (indepFun_estimateMatrix_rest (M := M) (K := K) (τt := τt) (N := N)
    ρt β hΦ S m hρt hβ).symm.comp ((measurable_pi_apply i1).add (measurable_pi_apply i2)) hf using 1
  · funext ω; exact channelVec_eq_gHat_add_gTilde ρt β Φ ω m k
  · funext ω; exact heq ω

private lemma indepFun_channelVec_mrPrecoder_of_ne {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (m : Fin M) {k k' : Fin K}
    (hne : k ≠ k') (hρt : 0 ≤ ρt) (hβ : ∀ m' j, 0 ≤ β m' j) :
    (fun ω : UplinkPilotSpace M K τt N ↦ channelVec β ω m k) ⟂ᵢ[uplinkPilotMeasure M K τt N]
      (fun ω : UplinkPilotSpace M K τt N ↦ mrPrecoder ρt β Φ ω m k') := by
  let A : Finset ((Fin M × Fin K) ⊕ (Fin M × Fin K)) := {Sum.inl (m, k), Sum.inr (m, k)}
  let B : Finset ((Fin M × Fin K) ⊕ (Fin M × Fin K)) := {Sum.inl (m, k')}
  have hm : ∀ idx : (Fin M × Fin K) ⊕ (Fin M × Fin K), Measurable (Sum.elim
      (fun (p : Fin M × Fin K) (ω : UplinkPilotSpace M K τt N) ↦ gHat ρt β Φ ω p.1 p.2)
      (fun (p : Fin M × Fin K) (ω : UplinkPilotSpace M K τt N) ↦ gTilde ρt β Φ ω p.1 p.2) idx)
    | .inl _ => measurable_gHat _ _ _ _ _ | .inr _ => measurable_gTilde _ _ _ _ _
  have hind := (iIndepFun_gHat_gTilde (M := M) (K := K) (τt := τt) (N := N)
    ρt β hΦ hρt hβ).indepFun_finset A B (by simp [A, B, hne.symm]) hm
  let i1 : ↥A := ⟨Sum.inl (m, k), by simp [A]⟩; let i2 : ↥A := ⟨Sum.inr (m, k), by simp [A]⟩
  convert hind.comp ((measurable_pi_apply i1).add (measurable_pi_apply i2))
    (measurable_pi_apply ⟨Sum.inl (m, k'), by simp [B]⟩) using 1
  · funext ω; exact channelVec_eq_gHat_add_gTilde ρt β Φ ω m k
  · funext ω; simp [mrPrecoder_def]

private lemma integral_eval_hasLaw_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Ω → ι → ℂ} {C : Matrix ι ι ℂ}
    (hU : HasLaw U (properComplexGaussianMeasure 0 C) P) (i : ι) : ∫ ω, U ω i ∂P = 0 := by
  have hint : Integrable (id : (ι → ℂ) → ι → ℂ) (properComplexGaussianMeasure 0 C) := by
    rw [show (id : (ι → ℂ) → ι → ℂ) = fun z ↦ ∑ j : ι, z j • Pi.single j (1 : ℂ) from
      funext fun z ↦ by ext j; simp [Finset.sum_apply, Pi.single_apply]]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      ((memLp_apply_properComplexGaussianMeasure 0 C j 1 (by simp)).integrable le_rfl).smul_const _
  have h0 : ∫ z : ι → ℂ, z i ∂properComplexGaussianMeasure 0 C = 0 := by
    simpa [integral_id_properComplexGaussianMeasure] using
      (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).integral_comp_comm hint
  exact (hU.integral_comp (continuous_apply i).aestronglyMeasurable).trans h0

private lemma integral_normSq_sum_mul_orthog {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] (A X : ι → Ω → ℂ) (c : ι → ℝ)
    (hA : ∀ i, MemLp (A i) 2 P) (hX : ∀ i, MemLp (X i) 2 P)
    (hind : ∀ i j, (fun ω ↦ A i ω * star (A j ω)) ⟂ᵢ[P] (fun ω ↦ X i ω * star (X j ω)))
    (horth : ∀ i j, ∫ ω, X i ω * star (X j ω) ∂P = if i = j then (c i : ℂ) else 0) :
    Integrable (fun ω ↦ ‖∑ i : ι, A i ω * X i ω‖ ^ 2) P ∧
      ∫ ω, ‖∑ i : ι, A i ω * X i ω‖ ^ 2 ∂P = ∑ i : ι, c i * ∫ ω, ‖A i ω‖ ^ 2 ∂P := by
  have hfact (i j : ι) (ω : Ω) : (A i ω * X i ω) * star (A j ω * X j ω) =
      (A i ω * star (A j ω)) * (X i ω * star (X j ω)) := by simp only [star_mul]; ring
  have hint_ij (i j : ι) : Integrable (fun ω ↦ (A i ω * X i ω) * star (A j ω * X j ω)) P :=
    funext (hfact i j) ▸ (hind i j).integrable_mul ((hA i).integrable_mul (hA j).star)
      ((hX i).integrable_mul (hX j).star)
  have hterm (i j : ι) : ∫ ω, (A i ω * X i ω) * star (A j ω * X j ω) ∂P =
      if i = j then (c i : ℂ) * ∫ ω, ((‖A i ω‖ ^ 2 : ℝ) : ℂ) ∂P else 0 := by
    simp_rw [hfact i j]; rw [(hind i j).integral_fun_mul_eq_mul_integral
      ((hA i).integrable_mul (hA j).star).aestronglyMeasurable
      ((hX i).integrable_mul (hX j).star).aestronglyMeasurable, horth i j]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_comm]; congr 1
      exact integral_congr_ae (ae_of_all P fun ω ↦ by
        dsimp only; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq])
    · simp [hij]
  have hsq (ω : Ω) : ((‖∑ i : ι, A i ω * X i ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : ι, ∑ j : ι, (A i ω * X i ω) * star (A j ω * X j ω) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, star_sum,
      Finset.sum_mul_sum]
  have hint_sum :
      Integrable (fun ω ↦ ∑ i : ι, ∑ j : ι, (A i ω * X i ω) * star (A j ω * X j ω)) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j
  refine ⟨by simpa only [RCLike.re_eq_complex_re, ← Complex.ofReal_pow, Complex.ofReal_re]
      using (funext hsq ▸ hint_sum : Integrable (fun ω ↦ ((‖∑ i : ι, A i ω * X i ω‖ ^ 2 :
        ℝ) : ℂ)) P).re, Complex.ofReal_injective ((integral_complex_ofReal _).symm.trans ?_)⟩
  simp_rw [hsq]; rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij _ j, hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; simp_rw [integral_complex_ofReal]
  push_cast; rfl

private lemma integrable_and_integral_normSq_dotProduct_indep_gaussian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    {U V : Ω → Fin N → ℂ} {v : ℝ} (hv : 0 ≤ v) (hUV : U ⟂ᵢ[P] V)
    (hU : HasLaw U (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v : ℂ) • 1)) P)
    (hV : ∀ n : Fin N, MemLp (fun ω ↦ V ω n) 2 P) :
    MemLp (fun ω ↦ star (U ω) ⬝ᵥ V ω) 2 P ∧ ∫ ω, star (U ω) ⬝ᵥ V ω ∂P = 0 ∧
      ∫ ω, ‖star (U ω) ⬝ᵥ V ω‖ ^ 2 ∂P = v * ∫ ω, ∑ n : Fin N, ‖V ω n‖ ^ 2 ∂P := by
  have hmemU (n : Fin N) : MemLp (fun ω ↦ U ω n) 2 P := memLp_hasLaw_coord hU n
  have hmean_n (n : Fin N) : ∫ ω, star (U ω n) * V ω n ∂P = 0 := by
    have hind1 : (fun ω ↦ star (U ω n)) ⟂ᵢ[P] (fun ω ↦ V ω n) :=
      hUV.comp (continuous_star.comp (continuous_apply n)).measurable (measurable_pi_apply n)
    have hU0 : ∫ ω, star (U ω n) ∂P = 0 := by
      simpa [integral_eval_hasLaw_zero hU n] using
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm ((hmemU n).integrable (by norm_num))
    rw [hind1.integral_fun_mul_eq_mul_integral
      (hmemU n).star.aestronglyMeasurable (hV n).aestronglyMeasurable, hU0, zero_mul]
  have hind (i j : Fin N) :
      (fun ω ↦ V ω i * star (V ω j)) ⟂ᵢ[P] (fun ω ↦ star (U ω i) * star (star (U ω j))) :=
    hUV.symm.comp (by fun_prop : Continuous fun z : Fin N → ℂ ↦ z i * star (z j)).measurable
      (by fun_prop : Continuous fun z : Fin N → ℂ ↦ star (z i) * star (star (z j))).measurable
  have horth (i j : Fin N) :
      ∫ ω, star (U ω i) * star (star (U ω j)) ∂P = if i = j then (v : ℂ) else 0 := by
    simp_rw [star_star]
    have hc : ∫ ω, star (U ω i) * U ω j ∂P =
        ∫ z : Fin N → ℂ, z j * star (z i) ∂properComplexGaussianMeasure 0 ((v : ℂ) • 1) := by
      simpa [Function.comp_def, mul_comm] using hU.integral_comp
        (by fun_prop : Continuous fun z : Fin N → ℂ ↦ z j * star (z i)).aestronglyMeasurable
    have hij := integral_mul_conj_sub_properComplexGaussianMeasure 0
      (Matrix.PosDef.one.posSemidef.smul (Complex.zero_le_real.mpr hv)) j i
    simp only [Pi.zero_apply, sub_zero, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hij
    exact hc.trans (by simpa [eq_comm] using hij)
  have hres := integral_normSq_sum_mul_orthog (fun n ω ↦ V ω n) (fun n ω ↦ star (U ω n))
    (fun _ ↦ v) hV (fun n ↦ (hmemU n).star) hind horth
  have hsum_eq (ω : Ω) : star (U ω) ⬝ᵥ V ω = ∑ n : Fin N, V ω n * star (U ω n) := by
    change ∑ n : Fin N, star (U ω n) * V ω n = _; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have haesm : AEStronglyMeasurable (fun ω ↦ star (U ω) ⬝ᵥ V ω) P := by
    simp_rw [hsum_eq]; exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun n _ ↦
      (hV n).aestronglyMeasurable.mul (hmemU n).star.aestronglyMeasurable
  have hint_n (n : Fin N) : Integrable (fun ω ↦ star (U ω n) * V ω n) P :=
    (hmemU n).star.integrable_mul (hV n)
  simp_rw [← hsum_eq] at hres
  refine ⟨(memLp_two_iff_integrable_sq_norm haesm).2 hres.1, ?_, ?_⟩
  · rw [show (fun ω ↦ star (U ω) ⬝ᵥ V ω) = fun ω ↦ ∑ n : Fin N, star (U ω n) * V ω n from rfl,
      integral_finsetSum Finset.univ fun n _ ↦ hint_n n]
    exact Finset.sum_eq_zero fun n _ ↦ hmean_n n
  · rw [hres.2, ← Finset.mul_sum,
      ← integral_finsetSum Finset.univ fun n _ ↦ (hV n).integrable_norm_pow two_ne_zero]

private lemma integral_normSq_sum_of_iIndepFun_mean_zero {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] {Z : ι → Ω → ℂ}
    (hmem : ∀ i, MemLp (Z i) 2 P) (hind : iIndepFun Z P) (hmean : ∀ i, ∫ ω, Z i ω ∂P = 0) :
    ∫ ω, ‖∑ i : ι, Z i ω‖ ^ 2 ∂P = ∑ i : ι, ∫ ω, ‖Z i ω‖ ^ 2 ∂P := by
  classical
  have horth (i j : ι) :
      ∫ ω, Z i ω * star (Z j ω) ∂P = if i = j then ((∫ ω, ‖Z i ω‖ ^ 2 ∂P : ℝ) : ℂ) else 0 := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rw [← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all P fun ω ↦ by
        dsimp only; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq])
    · simp only [hij, ↓reduceIte]
      have h1 := (hind.indepFun hij).comp measurable_id continuous_star.measurable
      dsimp only [Function.comp_def, id_eq] at h1
      rw [h1.integral_fun_mul_eq_mul_integral (hmem i).aestronglyMeasurable
        (hmem j).star.aestronglyMeasurable, hmean i, zero_mul]
  simpa using (integral_normSq_sum_mul_orthog (fun _ _ ↦ 1) Z (fun i ↦ ∫ ω, ‖Z i ω‖ ^ 2 ∂P)
    (fun _ ↦ memLp_const _) hmem (fun _ _ ↦ indepFun_const_left _ _) horth).2

private lemma memLp_and_integral_normSq_dotProduct_self_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {N : ℕ} {U : Ω → Fin N → ℂ} {v : ℝ} (hv : 0 ≤ v)
    (hU : HasLaw U (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v : ℂ) • 1)) P) :
    MemLp (fun ω ↦ star (U ω) ⬝ᵥ U ω - ((N : ℝ) * v : ℂ)) 2 P ∧
      ∫ ω, (star (U ω) ⬝ᵥ U ω - ((N : ℝ) * v : ℂ)) ∂P = 0 ∧
      ∫ ω, ‖star (U ω) ⬝ᵥ U ω - ((N : ℝ) * v : ℂ)‖ ^ 2 ∂P = (N : ℝ) * v ^ 2 := by
  by_cases hN : N = 0
  · subst hN; rw [show (fun ω ↦ star (U ω) ⬝ᵥ U ω - (((0 : ℕ) : ℝ) * v : ℂ)) = 0 from
      funext fun _ ↦ by simp]; exact ⟨MemLp.zero, by simp, by simp⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have hNrpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let ν₁ := properComplexGaussianMeasure (0 : Fin N → ℂ) 1
  have hlawL : HasLaw (fun z : Fin N → ℂ ↦ (Real.sqrt v : ℂ) • z)
      (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v : ℂ) • 1)) ν₁ := by
    simpa [id] using hasLaw_sqrt_smul (P := ν₁) (Z := id) ⟨aemeasurable_id, Measure.map_id⟩ hv
  have hL_eq (z : Fin N → ℂ) : star ((Real.sqrt v : ℂ) • z) ⬝ᵥ ((Real.sqrt v : ℂ) • z) -
      ((N : ℝ) * v : ℂ) = ((v * ((star z ⬝ᵥ z).re - (N : ℝ)) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.coe_smul, star_smul, star_trivial, dotProduct_smul, smul_dotProduct,
        Complex.real_smul, Complex.ofReal_natCast, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero,
        Complex.natCast_re, Complex.natCast_im, mul_zero, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.sub_im, sub_self]
      rw [← mul_assoc, Real.mul_self_sqrt hv]; ring
    · simp [dotProduct, Complex.mul_im, mul_comm]
  let μg := gammaMeasure (N : ℝ) 1
  have : IsProbabilityMeasure μg := isProbabilityMeasure_gammaMeasure hNrpos one_pos
  have hid_mem : MemLp (id : ℝ → ℝ) 2 μg := memLp_id_gammaMeasure hNrpos one_pos
  have hid_int : ∫ x : ℝ, x ∂μg = (N : ℝ) := by simpa using integral_id_gammaMeasure hNrpos one_pos
  have hint_gam0 : ∫ x : ℝ, (x - (N : ℝ)) ∂μg = 0 := by
    have hi : Integrable (fun x : ℝ ↦ x) μg := hid_mem.integrable (by norm_num)
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, hid_int,
      sub_self]
  have hint_gam2 : ∫ x : ℝ, (x - (N : ℝ)) ^ 2 ∂μg = (N : ℝ) := by
    have hvar : Var[id; μg] = (N : ℝ) := by simpa [μg] using variance_id_gammaMeasure hNrpos one_pos
    simpa [hid_int, hvar] using (variance_eq_integral (X := id) (μ := μg) aemeasurable_id).symm
  have hlaw_g : HasLaw (fun z : Fin N → ℂ ↦ (star z ⬝ᵥ z).re) μg ν₁ :=
    ⟨(by fun_prop : Continuous fun z : Fin N → ℂ ↦ (star z ⬝ᵥ z).re).aemeasurable, by
      simpa [Fintype.card_fin] using map_re_dotProduct_self_properComplexGaussianMeasure_one
        (ι := Fin N) (by simpa [Fintype.card_fin] using hNpos)⟩
  have hmem_L : MemLp (fun y : Fin N → ℂ ↦ star y ⬝ᵥ y - ((N : ℝ) * v : ℂ)) 2
      (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v : ℂ) • 1)) := by
    rw [← hlawL.map_eq, memLp_map_measure_iff (by fun_prop : Continuous fun y : Fin N → ℂ ↦
        star y ⬝ᵥ y - ((N : ℝ) * v : ℂ)).aestronglyMeasurable hlawL.aemeasurable]
    change MemLp (fun z ↦ star ((Real.sqrt v : ℂ) • z) ⬝ᵥ ((Real.sqrt v : ℂ) • z) -
      ((N : ℝ) * v : ℂ)) 2 ν₁
    simp_rw [hL_eq]
    exact Complex.ofRealCLM.comp_memLp'
      ((hlaw_g.memLp_comp (hid_mem.sub (memLp_const _))).const_mul v)
  have hint_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : (Fin N → ℂ) → E)
      (hφ : Continuous φ) : ∫ ω, φ (U ω) ∂P = ∫ z : Fin N → ℂ, φ ((Real.sqrt v : ℂ) • z) ∂ν₁ :=
    (hU.integral_comp hφ.aestronglyMeasurable).trans
      (hlawL.integral_comp hφ.aestronglyMeasurable).symm
  refine ⟨by simpa [Function.comp_def] using hU.memLp_comp hmem_L, ?_, ?_⟩
  · rw [hint_eq (fun y ↦ star y ⬝ᵥ y - ((N : ℝ) * v : ℂ)) (by fun_prop)]
    simp_rw [hL_eq, integral_complex_ofReal, integral_const_mul]
    rw [show ∫ z : Fin N → ℂ, (star z ⬝ᵥ z).re - (N : ℝ) ∂ν₁ = 0 from by
      simpa [Function.comp_def, hint_gam0] using hlaw_g.integral_comp
        (by fun_prop : Continuous fun x : ℝ ↦ x - (N : ℝ)).aestronglyMeasurable, mul_zero,
      Complex.ofReal_zero]
  · rw [hint_eq (fun y ↦ ‖star y ⬝ᵥ y - ((N : ℝ) * v : ℂ)‖ ^ 2) (by fun_prop)]
    simp_rw [hL_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, integral_const_mul]
    rw [show ∫ z : Fin N → ℂ, ((star z ⬝ᵥ z).re - (N : ℝ)) ^ 2 ∂ν₁ = (N : ℝ) from by
      simpa [Function.comp_def, hint_gam2] using hlaw_g.integral_comp
        (by fun_prop : Continuous fun x : ℝ ↦ (x - (N : ℝ)) ^ 2).aestronglyMeasurable, mul_comm]

private lemma zfSingleTerm_stats {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (S : Fin M → Finset (Fin K))
    (m : Fin M) {k : Fin K} (hk : k ∈ S m) (hcard : (S m).card < N) (hτ : 0 < τt)
    (hρt : 0 < ρt) (hβ : ∀ k' ∈ S m, 0 < β m k') (hβ_all : ∀ m' k', 0 ≤ β m' k') :
    let P := uplinkPilotMeasure M K τt N
    let γ := fun m' k' ↦ mmseGain (τt : ℝ) ρt (β m' k')
    MemLp (fun ω : UplinkPilotSpace M K τt N ↦
        star (channelVec β ω m k) ⬝ᵥ zfPrecoder ρt β Φ S ω m k - (γ m k : ℂ)) 2 P ∧
      ∫ ω, (star (channelVec β ω m k) ⬝ᵥ zfPrecoder ρt β Φ S ω m k - (γ m k : ℂ)) ∂P = 0 ∧
      ∫ ω, ‖star (channelVec β ω m k) ⬝ᵥ zfPrecoder ρt β Φ S ω m k - (γ m k : ℂ)‖ ^ 2 ∂P =
        (β m k - γ m k) * (γ m k / ((N : ℝ) - ((S m).card : ℝ))) := by
  intro P γ
  have hres := integrable_and_integral_normSq_dotProduct_indep_gaussian (P := P)
    (sub_nonneg.mpr (mmseGain_le (Nat.cast_nonneg τt) hρt.le (hβ_all m k)))
    (indepFun_gTilde_zfPrecoder ρt β hΦ S m k k hρt.le hβ_all)
    (hasLaw_gTilde ρt β hΦ hρt.le (hβ_all m k))
    (memLp_zfPrecoder_coord ρt β hΦ S m hk hcard hτ hρt hβ)
  have hae : (fun ω : UplinkPilotSpace M K τt N ↦
        star (channelVec β ω m k) ⬝ᵥ zfPrecoder ρt β Φ S ω m k - (γ m k : ℂ)) =ᵐ[P]
      fun ω ↦ star (gTilde ρt β Φ ω m k) ⬝ᵥ zfPrecoder ρt β Φ S ω m k := by
    filter_upwards [ae_dotProduct_gHat_zfPrecoder ρt β hΦ S m hk hk hcard.le hτ hρt hβ] with ω hω
    rw [channelVec_eq_gHat_add_gTilde ρt β Φ ω m k, star_add, add_dotProduct, hω,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
  refine ⟨hres.1.ae_eq hae.symm, (integral_congr_ae hae).trans hres.2.1, ?_⟩
  rw [integral_congr_ae (hae.mono fun ω hω ↦ congrArg (‖·‖ ^ 2) hω), hres.2.2,
    integral_normSq_zfPrecoder ρt β hΦ S m hk hcard hτ hρt hβ]

private lemma mrSingleTerm_stats {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (m : Fin M) (k : Fin K)
    (hρt : 0 < ρt) (hβ_all : ∀ m' k', 0 ≤ β m' k') :
    let P := uplinkPilotMeasure M K τt N
    let γ := fun m' k' ↦ mmseGain (τt : ℝ) ρt (β m' k')
    MemLp (fun ω : UplinkPilotSpace M K τt N ↦
        star (channelVec β ω m k) ⬝ᵥ mrPrecoder ρt β Φ ω m k - ((N : ℝ) * γ m k : ℂ)) 2 P ∧
      ∫ ω, (star (channelVec β ω m k) ⬝ᵥ mrPrecoder ρt β Φ ω m k -
        ((N : ℝ) * γ m k : ℂ)) ∂P = 0 ∧
      ∫ ω, ‖star (channelVec β ω m k) ⬝ᵥ mrPrecoder ρt β Φ ω m k -
        ((N : ℝ) * γ m k : ℂ)‖ ^ 2 ∂P = (N : ℝ) * γ m k * β m k := by
  intro P γ
  let X₁ : UplinkPilotSpace M K τt N → ℂ := fun ω ↦
    star (gHat ρt β Φ ω m k) ⬝ᵥ gHat ρt β Φ ω m k - ((N : ℝ) * γ m k : ℂ)
  let X₂ : UplinkPilotSpace M K τt N → ℂ := fun ω ↦
    star (gTilde ρt β Φ ω m k) ⬝ᵥ gHat ρt β Φ ω m k
  have hgH := hasLaw_gHat (M := M) (K := K) (τt := τt) (N := N) ρt β hΦ hρt.le (hβ_all m k)
  have hgT := hasLaw_gTilde (M := M) (K := K) (τt := τt) (N := N) ρt β hΦ hρt.le (hβ_all m k)
  have hindHT := indepFun_gHat_gTilde (M := M) (K := K) (τt := τt) (N := N)
    ρt β hΦ hρt.le hβ_all m k
  have h1 := memLp_and_integral_normSq_dotProduct_self_sub
    (mmseGain_nonneg (Nat.cast_nonneg τt) hρt.le (hβ_all m k)) hgH
  have h2 := integrable_and_integral_normSq_dotProduct_indep_gaussian (P := P)
    (sub_nonneg.mpr (mmseGain_le (Nat.cast_nonneg τt) hρt.le (hβ_all m k)))
    hindHT.symm hgT (fun n ↦ memLp_hasLaw_coord hgH n)
  have hX₁ : MemLp X₁ 2 P := h1.1; have hX₂ : MemLp X₂ 2 P := h2.1
  have heq : (fun ω : UplinkPilotSpace M K τt N ↦
        star (channelVec β ω m k) ⬝ᵥ mrPrecoder ρt β Φ ω m k - ((N : ℝ) * γ m k : ℂ)) =
      fun ω ↦ X₁ ω + X₂ ω := funext fun ω ↦ by
    dsimp only [X₁, X₂]
    rw [mrPrecoder_def, channelVec_eq_gHat_add_gTilde, star_add, add_dotProduct]; ring
  have hcross : ∫ ω, (X₁ ω * star (X₂ ω)).re ∂P = 0 := by
    have hind_n (n : Fin N) : (fun ω ↦ X₁ ω * star (gHat ρt β Φ ω m k n)) ⟂ᵢ[P]
        (fun ω ↦ gTilde ρt β Φ ω m k n) :=
      hindHT.comp (by fun_prop : Continuous fun z : Fin N → ℂ ↦
        (star z ⬝ᵥ z - ((N : ℝ) * γ m k : ℂ)) * star (z n)).measurable (measurable_pi_apply n)
    have hterm_int (n : Fin N) :
        Integrable (fun ω ↦ (X₁ ω * star (gHat ρt β Φ ω m k n)) * gTilde ρt β Φ ω m k n) P :=
      (hind_n n).integrable_mul (hX₁.integrable_mul (memLp_hasLaw_coord hgH n).star)
        ((memLp_hasLaw_coord hgT n).integrable (by norm_num))
    have hsum : (fun ω ↦ X₁ ω * star (X₂ ω)) = fun ω ↦
        ∑ n : Fin N, (X₁ ω * star (gHat ρt β Φ ω m k n)) * gTilde ρt β Φ ω m k n :=
      funext fun ω ↦ by simp only [X₂, dotProduct, Pi.star_apply, star_sum, star_mul, star_star,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hc0 : ∫ ω, X₁ ω * star (X₂ ω) ∂P = 0 := by
      rw [hsum, integral_finsetSum Finset.univ fun n _ ↦ hterm_int n]
      exact Finset.sum_eq_zero fun n _ ↦ by
        rw [(hind_n n).integral_fun_mul_eq_mul_integral
          (hX₁.aestronglyMeasurable.mul (memLp_hasLaw_coord hgH n).star.aestronglyMeasurable)
          (memLp_hasLaw_coord hgT n).aestronglyMeasurable,
          integral_eval_hasLaw_zero hgT n, mul_zero]
    have hre := Complex.reCLM.integral_comp_comm
      (hsum ▸ integrable_finsetSum Finset.univ fun n _ ↦ hterm_int n)
    simp only [Complex.reCLM_apply] at hre; rw [hre, hc0, Complex.zero_re]
  have hsplit (ω : UplinkPilotSpace M K τt N) :
      ‖X₁ ω + X₂ ω‖ ^ 2 = ‖X₁ ω‖ ^ 2 + ‖X₂ ω‖ ^ 2 + 2 * (X₁ ω * star (X₂ ω)).re := by
    have h := congrArg Complex.re (show (X₁ ω + X₂ ω) * star (X₁ ω + X₂ ω) = X₁ ω * star (X₁ ω) +
        X₂ ω * star (X₂ ω) + (X₁ ω * star (X₂ ω) + star (X₁ ω * star (X₂ ω))) by
      simp only [star_add, star_mul, star_star]; ring)
    simp only [Complex.add_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, Complex.conj_re] at h; rw [Complex.star_def]; linarith
  have hi1 : Integrable (fun ω ↦ ‖X₁ ω‖ ^ 2) P := hX₁.integrable_norm_pow two_ne_zero
  have hi2 : Integrable (fun ω ↦ ‖X₂ ω‖ ^ 2) P := hX₂.integrable_norm_pow two_ne_zero
  have hi12 : Integrable (fun ω ↦ ‖X₁ ω‖ ^ 2 + ‖X₂ ω‖ ^ 2) P := hi1.add hi2
  have hi3 : Integrable (fun ω ↦ 2 * (X₁ ω * star (X₂ ω)).re) P := by
    simpa [RCLike.re_eq_complex_re] using (hX₁.integrable_mul hX₂.star).re.const_mul 2
  refine ⟨heq ▸ (hX₁.add hX₂), ?_, ?_⟩
  · rw [heq, integral_add (hX₁.integrable (by norm_num)) (hX₂.integrable (by norm_num)),
      h1.2.1, h2.2.1, add_zero]
  · simp_rw [congrFun heq, hsplit]
    rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, hcross, mul_zero,
      add_zero, h1.2.2, h2.2.2]; simp_rw [← mrPrecoder_apply ρt β Φ]
    rw [integral_normSq_mrPrecoder ρt β hΦ m k hρt.le (hβ_all m k)]; ring

private noncomputable def apSingleTerm {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k k' : Fin K) : ℂ :=
  if k' ∈ S m then star (channelVec β ω m k) ⬝ᵥ zfPrecoder ρt β Φ S ω m k'
  else star (channelVec β ω m k) ⬝ᵥ mrPrecoder ρt β Φ ω m k'

private lemma apSingleTerm_eq_comp_eval {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K)) (m : Fin M) (k k' : Fin K) :
    ∃ f : (Fin K → Fin N → ℂ) × Matrix (Fin N) (Fin τt) ℂ → ℂ, Measurable f ∧
      ∀ ω : UplinkPilotSpace M K τt N, apSingleTerm ρt β Φ S ω m k k' = f (ω m) := by
  refine ⟨fun x ↦ apSingleTerm ρt β Φ S (fun _ ↦ x) m k k', ?_, fun ω ↦ ?_⟩
  · have he : Measurable (fun x : (Fin K → Fin N → ℂ) × Matrix (Fin N) (Fin τt) ℂ ↦
        (fun _ : Fin M ↦ x)) := measurable_pi_iff.mpr fun _ ↦ measurable_id
    by_cases hk' : k' ∈ S m <;> simp only [apSingleTerm, hk', ↓reduceIte]
    · exact (measurable_dotProduct_star (measurable_channelVec β m k)
        (measurable_zfPrecoder ρt β Φ S m k')).comp he
    · exact (measurable_dotProduct_star (measurable_channelVec β m k)
        (measurable_mrPrecoder ρt β Φ m k')).comp he
  · have hch : channelVec β ω m k = channelVec β (fun _ ↦ ω m) m k := by
      ext n; simp [channelVec_apply]
    by_cases hk' : k' ∈ S m <;> simp only [apSingleTerm, hk', ↓reduceIte, hch] <;> congr 1
    · simp [zfPrecoder_of_mem _ _ _ _ _ _ hk', strongGramMatrix_def, estimateMatrix_def,
        gHat_def, despreadPilot_def, pilotReception_def, channelMatrix_def, channelVec_def]
    · simp [mrPrecoder_def, gHat_def, despreadPilot_def, pilotReception_def, channelMatrix_def,
        channelVec_def]

private lemma iIndepFun_ap_uplinkPilotMeasure {M K τt N : ℕ} :
    iIndepFun (fun (m : Fin M) (ω : UplinkPilotSpace M K τt N) ↦ ω m)
      (uplinkPilotMeasure M K τt N) := by
  rw [uplinkPilotMeasure_def]; exact iIndepFun_pi fun _ ↦ aemeasurable_id

private lemma sum_zf_add_mr_eq_univ {M K : ℕ} {S W : Fin M → Finset (Fin K)}
    (hP : IsUEPartition S W) (k : Fin K) (fZF fMR : Fin M → ℂ) :
    ∑ m ∈ zfAPSet S k, fZF m + ∑ m ∈ mrAPSet W k, fMR m =
      ∑ m : Fin M, if k ∈ S m then fZF m else fMR m := by
  rw [← hP.zfAPSet_union_mrAPSet k, Finset.sum_union (hP.disjoint_zfAPSet_mrAPSet k)]
  congr 1 <;> refine Finset.sum_congr rfl fun m hm ↦ ?_
  · simp [mem_zfAPSet.mp hm]
  · simp [(hP.mem_weak_iff m k).mp (mem_mrAPSet.mp hm)]

private lemma fCoeff_eq_ite {M K : ℕ} {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W)
    (N : ℕ) (m : Fin M) (k : Fin K) : fCoeff S W N m k = if k ∈ S m then 1 else (N : ℝ) := by
  by_cases hk : k ∈ S m <;> simp [fCoeff_def, hk, hP.mem_weak_iff]

private lemma ϱTrueCoeff_eq_ite {M K : ℕ} {S W : Fin M → Finset (Fin K)}
    (hP : IsUEPartition S W) (N : ℕ) (β γ : Fin M → Fin K → ℝ) (m : Fin M) (k k' : Fin K) :
    ϱTrueCoeff S W N β γ m k k' =
      if k' ∈ S m then (β m k - δStrong S m k * γ m k) / ((N : ℝ) - ((S m).card : ℝ))
      else (N : ℝ) * β m k := by
  by_cases hk' : k' ∈ S m <;> simp [ϱTrueCoeff_def, hk', hP.mem_weak_iff]

private lemma apSingleTerm_diag_stats {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N)
    (m : Fin M) (k : Fin K) (hτ : 0 < τt) (hρt : 0 < ρt) (hβ : ∀ m' j, 0 < β m' j) :
    let P := uplinkPilotMeasure M K τt N
    let γ := fun m' j ↦ mmseGain (τt : ℝ) ρt (β m' j)
    let c := fCoeff S W N m k * γ m k
    MemLp (fun ω ↦ apSingleTerm ρt β Φ S ω m k k - (c : ℂ)) 2 P ∧
      ∫ ω, (apSingleTerm ρt β Φ S ω m k k - (c : ℂ)) ∂P = 0 ∧
      ∫ ω, ‖apSingleTerm ρt β Φ S ω m k k - (c : ℂ)‖ ^ 2 ∂P =
        if k ∈ S m then γ m k * ((β m k - γ m k) / ((N : ℝ) - ((S m).card : ℝ)))
        else (N : ℝ) * γ m k * β m k := by
  intro P γ c; have hβnn : ∀ m' j, 0 ≤ β m' j := fun m' j ↦ (hβ m' j).le
  by_cases hk : k ∈ S m
  · have hs := zfSingleTerm_stats ρt β hΦ S m hk (hN m) hτ hρt (fun j _ ↦ hβ m j) hβnn
    have hap (ω : UplinkPilotSpace M K τt N) : apSingleTerm ρt β Φ S ω m k k - (c : ℂ) =
        star (channelVec β ω m k) ⬝ᵥ zfPrecoder ρt β Φ S ω m k - (γ m k : ℂ) := by
      simp [apSingleTerm, c, hk, fCoeff_eq_ite hP N m k]
    simp_rw [hap]; dsimp only [γ] at hs ⊢
    exact ⟨hs.1, hs.2.1, by rw [hs.2.2]; simp only [hk, ↓reduceIte]; ring⟩
  · have hs := mrSingleTerm_stats (N := N) ρt β hΦ m k hρt hβnn
    have hap (ω : UplinkPilotSpace M K τt N) : apSingleTerm ρt β Φ S ω m k k - (c : ℂ) =
        star (channelVec β ω m k) ⬝ᵥ mrPrecoder ρt β Φ ω m k - ((N : ℝ) * γ m k : ℂ) := by
      simp [apSingleTerm, c, hk, fCoeff_eq_ite hP N m k]
    simp_rw [hap]; dsimp only [γ] at hs ⊢
    exact ⟨hs.1, hs.2.1, by rw [hs.2.2]; simp only [hk, ↓reduceIte]⟩

/-- Appendix B desired signal (`Eq. (65)`, `eq:DS:ap`, `L1626–1633`). -/
theorem uatfDS_eq {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (k : Fin K)
    (hτ : 0 < τt) (hρt : 0 < ρt) (hρ : 0 ≤ ρ) (hβ : ∀ m k', 0 < β m k') :
    uatfDS (N := N) ρ ρt β Φ S W a ηc k =
      ((Real.sqrt ρ * ∑ m : Fin M, Real.sqrt (a m * ηc m k) *
          mmseGain (τt : ℝ) ρt (β m k) * fCoeff S W N m k : ℝ) : ℂ) := by
  let γ := fun m k' ↦ mmseGain (τt : ℝ) ρt (β m k')
  have hterm (m : Fin M) : Integrable (fun ω : UplinkPilotSpace M K τt N ↦
        (Real.sqrt (a m * ρ * ηc m k) : ℂ) * apSingleTerm ρt β Φ S ω m k k)
        (uplinkPilotMeasure M K τt N) ∧
      ∫ ω, (Real.sqrt (a m * ρ * ηc m k) : ℂ) * apSingleTerm ρt β Φ S ω m k k
          ∂uplinkPilotMeasure M K τt N =
        ((Real.sqrt ρ * (Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) : ℝ) : ℂ) := by
    have hs := apSingleTerm_diag_stats ρt β hΦ hP hN m k hτ hρt hβ
    have hint : Integrable (fun ω ↦ apSingleTerm ρt β Φ S ω m k k) (uplinkPilotMeasure M K τt N) :=
      ((hs.1.integrable (by norm_num)).add
        (integrable_const ((fCoeff S W N m k * γ m k : ℝ) : ℂ))).congr
        (ae_of_all _ fun ω ↦ by simp [γ])
    have h0 := hs.2.1
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_eq_zero] at h0
    refine ⟨hint.const_mul _, ?_⟩
    rw [integral_const_mul, h0, show a m * ρ * ηc m k = ρ * (a m * ηc m k) by ring,
      Real.sqrt_mul hρ]; push_cast; ring
  have hgain (ω : UplinkPilotSpace M K τt N) : uatfEffectiveGain ρ ρt β Φ S W a ηc ω k =
      ∑ m : Fin M, (Real.sqrt (a m * ρ * ηc m k) : ℂ) * apSingleTerm ρt β Φ S ω m k k := by
    rw [uatfEffectiveGain_def, sum_zf_add_mr_eq_univ hP k]
    exact Finset.sum_congr rfl fun m _ ↦ by by_cases hk : k ∈ S m <;> simp [apSingleTerm, hk]
  rw [uatfDS_def]; simp_rw [hgain]; rw [integral_finsetSum Finset.univ fun m _ ↦ (hterm m).1,
    Finset.sum_congr rfl fun m _ ↦ (hterm m).2]; push_cast; rw [Finset.mul_sum]

private lemma integral_normSq_apCenteredSum {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K)) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (k j : Fin K) (c t : Fin M → ℝ) (hρ : 0 ≤ ρ)
    (ha : ∀ m, 0 ≤ a m) (hηc : ∀ m, 0 ≤ ηc m j)
    (hstat : ∀ m : Fin M, MemLp (fun ω ↦ apSingleTerm ρt β Φ S ω m k j - (c m : ℂ)) 2
        (uplinkPilotMeasure M K τt N) ∧
      ∫ ω, (apSingleTerm ρt β Φ S ω m k j - (c m : ℂ)) ∂uplinkPilotMeasure M K τt N = 0 ∧
      ∫ ω, ‖apSingleTerm ρt β Φ S ω m k j - (c m : ℂ)‖ ^ 2 ∂uplinkPilotMeasure M K τt N = t m) :
    let P := uplinkPilotMeasure M K τt N
    ∫ ω, ‖∑ m : Fin M, (Real.sqrt (a m * ρ * ηc m j) : ℂ) *
        (apSingleTerm ρt β Φ S ω m k j - (c m : ℂ))‖ ^ 2 ∂P =
      ρ * ∑ m : Fin M, a m * ηc m j * t m := by
  intro P; let Z : Fin M → UplinkPilotSpace M K τt N → ℂ := fun m ω ↦
    (Real.sqrt (a m * ρ * ηc m j) : ℂ) * (apSingleTerm ρt β Φ S ω m k j - (c m : ℂ))
  have hZ_stats (m : Fin M) : MemLp (Z m) 2 P ∧ ∫ ω, Z m ω ∂P = 0 ∧
      ∫ ω, ‖Z m ω‖ ^ 2 ∂P = ρ * (a m * ηc m j * t m) := by
    have hns : ‖(Real.sqrt (a m * ρ * ηc m j) : ℂ)‖ ^ 2 = a m * ρ * ηc m j := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_nonneg (mul_nonneg (ha m) hρ) (hηc m))]
    obtain ⟨hmem, hmean, hsq⟩ := hstat m
    refine ⟨hmem.const_mul _, by simp only [Z, integral_const_mul]; rw [hmean, mul_zero], ?_⟩
    simp only [Z]; simp_rw [norm_mul, mul_pow, hns, integral_const_mul]; rw [hsq]; ring
  choose f hf heq using fun m ↦ apSingleTerm_eq_comp_eval (N := N) ρt β Φ S m k j
  have hZ_ind : iIndepFun Z P := by
    rw [show Z = fun m ω ↦ (Real.sqrt (a m * ρ * ηc m j) : ℂ) * (f m (ω m) - (c m : ℂ)) from
      funext fun m ↦ funext fun ω ↦ by simp only [Z, heq]]
    exact (iIndepFun_ap_uplinkPilotMeasure (M := M) (K := K) (τt := τt) (N := N)).comp
      (fun m x ↦ (Real.sqrt (a m * ρ * ηc m j) : ℂ) * (f m x - (c m : ℂ)))
      fun m ↦ measurable_const.mul ((hf m).sub measurable_const)
  change ∫ ω, ‖∑ m : Fin M, Z m ω‖ ^ 2 ∂P = _
  rw [integral_normSq_sum_of_iIndepFun_mean_zero (fun m ↦ (hZ_stats m).1) hZ_ind
    (fun m ↦ (hZ_stats m).2.1)]; simp_rw [(fun m ↦ (hZ_stats m).2.2), ← Finset.mul_sum]

/-- Appendix B beamforming gain uncertainty variance (`Eq. (71)`, `eq:BU:apf`, `L1715–1719`). -/
theorem integral_normSq_uatfBU {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (k : Fin K)
    (hτ : 0 < τt) (hρt : 0 < ρt) (hρ : 0 ≤ ρ) (hβ : ∀ m k', 0 < β m k')
    (ha : ∀ m, a m ∈ Set.Icc 0 1) (hηc : ∀ m k', 0 ≤ ηc m k') :
    let γ := fun m k' ↦ mmseGain (τt : ℝ) ρt (β m k')
    ∫ ω : UplinkPilotSpace M K τt N,
        ‖uatfBU (N := N) ρ ρt β Φ S W a ηc ω k‖ ^ 2 ∂uplinkPilotMeasure M K τt N =
      ρ * ∑ m ∈ zfAPSet S k, a m * ηc m k * γ m k *
          ((β m k - γ m k) / ((N : ℝ) - ((S m).card : ℝ))) +
        ρ * ∑ m ∈ mrAPSet W k, (N : ℝ) * a m * ηc m k * γ m k * β m k := by
  intro γ; let c : Fin M → ℝ := fun m ↦ fCoeff S W N m k * γ m k
  let t : Fin M → ℝ := fun m ↦ if k ∈ S m then
    γ m k * ((β m k - γ m k) / ((N : ℝ) - ((S m).card : ℝ))) else (N : ℝ) * γ m k * β m k
  have hBU_eq (ω : UplinkPilotSpace M K τt N) : uatfBU (N := N) ρ ρt β Φ S W a ηc ω k =
      ∑ m : Fin M, (Real.sqrt (a m * ρ * ηc m k) : ℂ) *
        (apSingleTerm ρt β Φ S ω m k k - (c m : ℂ)) := by
    rw [uatfBU_def, uatfEffectiveGain_def, sum_zf_add_mr_eq_univ hP k,
      uatfDS_eq (N := N) ρ ρt β hΦ hP hN a ηc k hτ hρt hρ hβ, show ((Real.sqrt ρ *
        ∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k : ℝ) : ℂ) =
      ∑ m : Fin M, (Real.sqrt (a m * ρ * ηc m k) : ℂ) * (c m : ℂ) from by
        push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [show a m * ρ * ηc m k = ρ * (a m * ηc m k) by ring, Real.sqrt_mul hρ]
        simp only [c]; push_cast; ring, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      by_cases hk : k ∈ S m <;> (simp only [apSingleTerm, hk, ↓reduceIte]; ring)
  simp_rw [hBU_eq]
  rw [integral_normSq_apCenteredSum ρ ρt β Φ S a ηc k k c t hρ (fun m ↦ (ha m).1)
      (fun m ↦ hηc m k) (fun m ↦ apSingleTerm_diag_stats ρt β hΦ hP hN m k hτ hρt hβ),
    ← hP.zfAPSet_union_mrAPSet k, Finset.sum_union (hP.disjoint_zfAPSet_mrAPSet k), ← mul_add]
  congr 1; congr 1 <;> refine Finset.sum_congr rfl fun m hm ↦ ?_
  · simp [t, mem_zfAPSet.mp hm]; ring
  · simp [t, (hP.mem_weak_iff m k).mp (mem_mrAPSet.mp hm)]; ring

private lemma iuiSingleTerm_stats {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N)
    (m : Fin M) {k k' : Fin K} (hne : k' ≠ k) (hτ : 0 < τt) (hρt : 0 < ρt)
    (hβ : ∀ m' j, 0 < β m' j) :
    let P := uplinkPilotMeasure M K τt N
    let γ := fun m' j ↦ mmseGain (τt : ℝ) ρt (β m' j)
    MemLp (fun ω ↦ apSingleTerm ρt β Φ S ω m k k') 2 P ∧
      ∫ ω, apSingleTerm ρt β Φ S ω m k k' ∂P = 0 ∧
      ∫ ω, ‖apSingleTerm ρt β Φ S ω m k k'‖ ^ 2 ∂P = γ m k' * ϱTrueCoeff S W N β γ m k k' := by
  intro P γ; have hβnn : ∀ m' j, 0 ≤ β m' j := fun m' j ↦ (hβ m' j).le
  by_cases hk'S : k' ∈ S m
  · have hW' : k' ∉ W m := (hP.mem_weak_iff m k').not.mpr (not_not.mpr hk'S)
    have hmemV := memLp_zfPrecoder_coord ρt β hΦ S m hk'S (hN m) hτ hρt (fun j _ ↦ hβ m j)
    have hinV := integral_normSq_zfPrecoder ρt β hΦ S m hk'S (hN m) hτ hρt (fun j _ ↦ hβ m j)
    by_cases hkS : k ∈ S m
    · have hres := integrable_and_integral_normSq_dotProduct_indep_gaussian (P := P)
        (sub_nonneg.mpr (mmseGain_le (Nat.cast_nonneg τt) hρt.le (hβnn m k)))
        (indepFun_gTilde_zfPrecoder ρt β hΦ S m k k' hρt.le hβnn)
        (hasLaw_gTilde ρt β hΦ hρt.le (hβnn m k)) hmemV
      have hae : (fun ω ↦ apSingleTerm ρt β Φ S ω m k k') =ᵐ[P]
          fun ω ↦ star (gTilde ρt β Φ ω m k) ⬝ᵥ zfPrecoder ρt β Φ S ω m k' := by
        filter_upwards [ae_dotProduct_gHat_zfPrecoder ρt β hΦ S m hk'S hkS (hN m).le hτ hρt
          (fun j _ ↦ hβ m j)] with ω hω
        simp only [apSingleTerm, hk'S, ↓reduceIte]
        rw [channelVec_eq_gHat_add_gTilde ρt β Φ ω m k, star_add, add_dotProduct, hω,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm, zero_add]
      refine ⟨hres.1.ae_eq hae.symm, (integral_congr_ae hae).trans hres.2.1, ?_⟩
      rw [integral_congr_ae (hae.mono fun ω hω ↦ congrArg (‖·‖ ^ 2) hω), hres.2.2, hinV]
      simp [ϱTrueCoeff_def, hk'S, hkS, hW']; ring
    · have hres := integrable_and_integral_normSq_dotProduct_indep_gaussian (P := P) (hβnn m k)
        (indepFun_channelVec_zfPrecoder_of_not_mem ρt β hΦ S m hkS hρt.le hβnn)
        (hasLaw_channelVec β m k (hβnn m k)) hmemV
      have hap (ω : UplinkPilotSpace M K τt N) : apSingleTerm ρt β Φ S ω m k k' =
          star (channelVec β ω m k) ⬝ᵥ zfPrecoder ρt β Φ S ω m k' := by simp [apSingleTerm, hk'S]
      simp_rw [hap]; refine ⟨hres.1, hres.2.1, ?_⟩
      rw [hres.2.2, hinV]; simp [ϱTrueCoeff_def, hk'S, hkS, hW']; ring
  · have hW' : k' ∈ W m := (hP.mem_weak_iff m k').mpr hk'S
    have hres := integrable_and_integral_normSq_dotProduct_indep_gaussian (P := P) (hβnn m k)
      (indepFun_channelVec_mrPrecoder_of_ne ρt β hΦ m hne.symm hρt.le hβnn)
      (hasLaw_channelVec β m k (hβnn m k)) (memLp_mrPrecoder_coord ρt β hΦ m k' hρt.le (hβnn m k'))
    have hap (ω : UplinkPilotSpace M K τt N) : apSingleTerm ρt β Φ S ω m k k' =
        star (channelVec β ω m k) ⬝ᵥ mrPrecoder ρt β Φ ω m k' := by simp [apSingleTerm, hk'S]
    simp_rw [hap]; refine ⟨hres.1, hres.2.1, ?_⟩
    rw [hres.2.2, show ∫ ω, ∑ n : Fin N, ‖mrPrecoder ρt β Φ ω m k' n‖ ^ 2 ∂P = (N : ℝ) * γ m k'
      from integral_normSq_mrPrecoder ρt β hΦ m k' hρt.le (hβnn m k')]
    simp [ϱTrueCoeff_def, hk'S, hW']; ring

/-- Repaired Appendix B inter-user interference variance (`Eq. (72)`, `eq:IR:ap`, `L1725–1730`). -/
theorem integral_normSq_uatfIUI {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) {k k' : Fin K} (hne : k' ≠ k)
    (hτ : 0 < τt) (hρt : 0 < ρt) (hρ : 0 ≤ ρ) (hβ : ∀ m j, 0 < β m j)
    (ha : ∀ m, a m ∈ Set.Icc 0 1) (hηc : ∀ m j, 0 ≤ ηc m j) :
    let γ := fun m j ↦ mmseGain (τt : ℝ) ρt (β m j)
    ∫ ω : UplinkPilotSpace M K τt N,
        ‖uatfIUI ρ ρt β Φ S W a ηc ω k k'‖ ^ 2 ∂uplinkPilotMeasure M K τt N =
      ρ * ∑ m : Fin M, a m * ηc m k' * γ m k' * ϱTrueCoeff S W N β γ m k k' := by
  intro γ; let c : Fin M → ℝ := fun _ ↦ 0
  have hiui (ω : UplinkPilotSpace M K τt N) : uatfIUI ρ ρt β Φ S W a ηc ω k k' =
      ∑ m : Fin M, (Real.sqrt (a m * ρ * ηc m k') : ℂ) *
        (apSingleTerm ρt β Φ S ω m k k' - (c m : ℂ)) := by
    rw [uatfIUI_def, sum_zf_add_mr_eq_univ hP k']
    exact Finset.sum_congr rfl fun m _ ↦ by
      by_cases hk'S : k' ∈ S m <;> simp [apSingleTerm, hk'S, c]
  simp_rw [hiui]; rw [integral_normSq_apCenteredSum ρ ρt β Φ S a ηc k k' c
    (fun m ↦ γ m k' * ϱTrueCoeff S W N β γ m k k') hρ (fun m ↦ (ha m).1) (fun m ↦ hηc m k')
    fun m ↦ by simpa only [c, Complex.ofReal_zero, sub_zero] using
      iuiSingleTerm_stats (N := N) ρt β hΦ hP hN m hne hτ hρt hβ]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma measurePreserving_downlink_pilot (M K L τt N : ℕ) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ k, IsProbabilityMeasure (μxc k)]
    [∀ m l, IsProbabilityMeasure (μxr m l)] :
    MeasurePreserving (Prod.fst : DownlinkSignalSpace M K L τt N → UplinkPilotSpace M K τt N)
      (downlinkSignalMeasure M K L τt N μxc μxr) (uplinkPilotMeasure M K τt N) := by
  rw [downlinkSignalMeasure_def]; exact measurePreserving_fst

private lemma iIndepFun_xr_downlink (M K L τt N : ℕ) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ k, IsProbabilityMeasure (μxc k)]
    [∀ m l, IsProbabilityMeasure (μxr m l)] :
    iIndepFun (fun (p : Fin M × Fin L) (z : DownlinkSignalSpace M K L τt N) ↦ z.2.2.1 p.1 p.2)
      (downlinkSignalMeasure M K L τt N μxc μxr) ∧
      (∀ m l, HasLaw (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.2.1 m l) (μxr m l)
        (downlinkSignalMeasure M K L τt N μxc μxr)) := by
  let μ_xr : Measure (Fin M → Fin L → ℂ) := Measure.pi fun m : Fin M ↦ Measure.pi (μxr m)
  let P := downlinkSignalMeasure M K L τt N μxc μxr
  have hmp : MeasurePreserving (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.2.1) P μ_xr := by
    rw [show P = downlinkSignalMeasure M K L τt N μxc μxr from rfl, downlinkSignalMeasure_def]
    exact measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)
  have hlaw_z (m : Fin M) (l : Fin L) :
      HasLaw (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.2.1 m l) (μxr m l) P :=
    ((measurePreserving_eval (μxr m) l).hasLaw.comp
      (measurePreserving_eval (fun m' : Fin M ↦ Measure.pi (μxr m')) m).hasLaw).comp hmp.hasLaw
  have hm' : Measurable (fun (xr : Fin M → Fin L → ℂ) (p : Fin M × Fin L) ↦ xr p.1 p.2) :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hm_eval (p : Fin M × Fin L) :
      AEMeasurable (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.2.1 p.1 p.2) P :=
    ((measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp hmp.measurable)).aemeasurable
  have hmap_pi : μ_xr.map (fun (xr : Fin M → Fin L → ℂ) (p : Fin M × Fin L) ↦ xr p.1 p.2) =
      Measure.pi fun p : Fin M × Fin L ↦ μxr p.1 p.2 := by
    refine (Measure.pi_eq (μ := fun p : Fin M × Fin L ↦ μxr p.1 p.2) fun s hs ↦ ?_).symm
    rw [Measure.map_apply hm' (.univ_pi hs), show (fun (xr : Fin M → Fin L → ℂ)
        (p : Fin M × Fin L) ↦ xr p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun m ↦ Set.univ.pi fun l ↦ s (m, l) from by ext; simp [Set.mem_pi],
      Measure.pi_pi]; simp_rw [Measure.pi_pi, ← Fintype.prod_prod_type']
  refine ⟨?_, hlaw_z⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map hm_eval,
    show P.map (fun z (p : Fin M × Fin L) ↦ z.2.2.1 p.1 p.2) =
      μ_xr.map (fun (xr : Fin M → Fin L → ℂ) (p : Fin M × Fin L) ↦ xr p.1 p.2) from by
      rw [← hmp.map_eq, Measure.map_map hm' hmp.measurable]; rfl, hmap_pi]
  congr 1; funext p; exact (hlaw_z p.1 p.2).map_eq.symm

private lemma integral_normSq_downlink_pilot {M K L τt N : ℕ} (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ k, IsProbabilityMeasure (μxc k)]
    [∀ m l, IsProbabilityMeasure (μxr m l)] {f : UplinkPilotSpace M K τt N → ℝ}
    (hf : Measurable f) :
    ∫ z : DownlinkSignalSpace M K L τt N, f z.1 ∂downlinkSignalMeasure M K L τt N μxc μxr =
      ∫ ω : UplinkPilotSpace M K τt N, f ω ∂uplinkPilotMeasure M K τt N := by
  simpa [Function.comp_def] using
    (measurePreserving_downlink_pilot M K L τt N μxc μxr).hasLaw.integral_comp
      hf.aestronglyMeasurable

/-- Appendix B S-AP probing interference variance (`Eqs. (73)–(74)`, `eq:IR:ap2`, `L1735–1749`). -/
theorem integral_normSq_uatfIR {M K L τt N : ℕ} (ρ : ℝ) (β : Fin M → Fin K → ℝ)
    (d lam : ℝ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ)
    (k : Fin K) (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k', IsProbabilityMeasure (μxc k')] [∀ m l, IsProbabilityMeasure (μxr m l)]
    (hρ : 0 ≤ ρ) (hβ : ∀ m, 0 ≤ β m k) (ha : ∀ m, a m ∈ Set.Icc 0 1)
    (hηs : ∀ m l, 0 ≤ ηs m l) (hxr_mem : ∀ m l, MemLp (id : ℂ → ℂ) 2 (μxr m l))
    (hxr_mean : ∀ m l, ∫ z : ℂ, z ∂μxr m l = 0)
    (hxr_var : ∀ m l, ∫ z : ℂ, ‖z‖ ^ 2 ∂μxr m l = 1) :
    ∫ z : DownlinkSignalSpace M K L τt N,
        ‖uatfIR ρ β d lam θ a ηs z.1 z.2.2.1 k‖ ^ 2
        ∂downlinkSignalMeasure M K L τt N μxc μxr =
      ρ * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * (1 - a m) * β m k := by
  let P := downlinkSignalMeasure M K L τt N μxc μxr
  obtain ⟨hxr_ind, hxr_law⟩ := iIndepFun_xr_downlink M K L τt N μxc μxr
  have hmp_pil := measurePreserving_downlink_pilot M K L τt N μxc μxr
  let A (p : Fin M × Fin L) (z : DownlinkSignalSpace M K L τt N) : ℂ :=
    (Real.sqrt ((1 - a p.1) * ρ * ηs p.1 p.2) : ℂ) *
      (star (channelVec β z.1 p.1 k) ⬝ᵥ ulaResponse d lam (θ p.1 p.2) N)
  let X (p : Fin M × Fin L) (z : DownlinkSignalSpace M K L τt N) : ℂ := z.2.2.1 p.1 p.2
  have hm_dot (p : Fin M × Fin L) : Measurable (fun ω : UplinkPilotSpace M K τt N ↦
      star (channelVec β ω p.1 k) ⬝ᵥ ulaResponse d lam (θ p.1 p.2) N) :=
    measurable_dotProduct_star (measurable_channelVec β p.1 k) measurable_const
  have hmemA (p : Fin M × Fin L) : MemLp (A p) 2 P :=
    ((memLp_finsetSum Finset.univ fun n _ ↦ ((memLp_hasLaw_coord
      (hasLaw_channelVec β p.1 k (hβ p.1)) n).star).mul_const
      (ulaResponse d lam (θ p.1 p.2) N n)).comp_measurePreserving hmp_pil).const_mul _
  have hmemX (p : Fin M × Fin L) : MemLp (X p) 2 P := by
    simpa [X, Function.comp_def] using (hxr_law p.1 p.2).memLp_comp (hxr_mem p.1 p.2)
  have hindAX (p q : Fin M × Fin L) :
      (fun z ↦ A p z * star (A q z)) ⟂ᵢ[P] (fun z ↦ X p z * star (X q z)) := by
    dsimp only [P]; rw [downlinkSignalMeasure_def]
    exact indepFun_prod ((measurable_const.mul (hm_dot p)).mul
        (continuous_star.measurable.comp (measurable_const.mul (hm_dot q))))
      (by fun_prop : Continuous fun r : (Fin K → ℂ) × (Fin M → Fin L → ℂ) × (Fin K → ℂ) ↦
        r.2.1 p.1 p.2 * star (r.2.1 q.1 q.2)).measurable
  have horthX (p q : Fin M × Fin L) :
      ∫ z, X p z * star (X q z) ∂P = if p = q then ((1 : ℝ) : ℂ) else 0 := by
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte, Complex.ofReal_one]
      have hcomp := (hxr_law p.1 p.2).integral_comp (Continuous.aestronglyMeasurable
        (by fun_prop : Continuous fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)))
      rw [show (fun z ↦ X p z * star (X p z)) = fun z ↦ ((‖X p z‖ ^ 2 : ℝ) : ℂ) from
        funext fun z ↦ by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
      dsimp only [X, Function.comp_def] at hcomp ⊢
      rw [hcomp, integral_complex_ofReal, hxr_var p.1 p.2, Complex.ofReal_one]
    · simp only [hpq, ↓reduceIte]
      have hcomp := (hxr_ind.indepFun hpq).comp measurable_id continuous_star.measurable
      dsimp only [Function.comp_def, id_eq] at hcomp
      rw [hcomp.integral_fun_mul_eq_mul_integral (hmemX p).aestronglyMeasurable
        (hmemX q).star.aestronglyMeasurable, show ∫ z, X p z ∂P = 0 from by
        simpa [X, Function.comp_def] using ((hxr_law p.1 p.2).integral_comp
          continuous_id.aestronglyMeasurable).trans (hxr_mean p.1 p.2), zero_mul]
  have hA_norm (p : Fin M × Fin L) :
      ∫ z, ‖A p z‖ ^ 2 ∂P = ηs p.1 p.2 * (N : ℝ) * (1 - a p.1) * ρ * β p.1 k := by
    have hnn := mul_nonneg (mul_nonneg (sub_nonneg.mpr (ha p.1).2) hρ) (hηs p.1 p.2)
    have hdot := integrable_and_integral_normSq_dotProduct_indep_gaussian
      (P := uplinkPilotMeasure M K τt N) (U := fun ω ↦ channelVec β ω p.1 k)
      (V := fun _ ↦ ulaResponse d lam (θ p.1 p.2) N) (hβ p.1) (indepFun_const_right _ _)
      (hasLaw_channelVec β p.1 k (hβ p.1)) (fun _ ↦ memLp_const _)
    simp_rw [A, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hnn]
    rw [integral_const_mul, integral_normSq_downlink_pilot μxc μxr ((hm_dot p).norm.pow_const 2),
      hdot.2.2, integral_const, probReal_univ, one_smul, sum_norm_sq_ulaResponse]; ring
  change ∫ z, ‖uatfIR ρ β d lam θ a ηs z.1 z.2.2.1 k‖ ^ 2 ∂P = _
  simp_rw [fun z : DownlinkSignalSpace M K L τt N ↦ show uatfIR ρ β d lam θ a ηs z.1 z.2.2.1 k =
    ∑ p : Fin M × Fin L, A p z * X p z from by rw [uatfIR_def, Fintype.sum_prod_type]]
  rw [(integral_normSq_sum_mul_orthog A X (fun _ ↦ 1) hmemA hmemX hindAX horthX).2]
  simp_rw [one_mul, hA_norm, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integral_normSq_pilot_mul_xc {M K L τt N : ℕ} (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ j, IsProbabilityMeasure (μxc j)]
    [∀ m l, IsProbabilityMeasure (μxr m l)] {f : UplinkPilotSpace M K τt N → ℂ} (hf : Measurable f)
    {k : Fin K} (hxc_var : ∫ w : ℂ, ‖w‖ ^ 2 ∂μxc k = 1) :
    ∫ z : DownlinkSignalSpace M K L τt N, ‖f z.1 * z.2.1 k‖ ^ 2
        ∂downlinkSignalMeasure M K L τt N μxc μxr =
      ∫ ω : UplinkPilotSpace M K τt N, ‖f ω‖ ^ 2 ∂uplinkPilotMeasure M K τt N := by
  let P := downlinkSignalMeasure M K L τt N μxc μxr
  have hmp_c : MeasurePreserving (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.1 k) P (μxc k) :=
    (measurePreserving_eval μxc k).comp (measurePreserving_fst.comp measurePreserving_snd)
  have hmf : Measurable (fun ω : UplinkPilotSpace M K τt N ↦ ‖f ω‖ ^ 2) := hf.norm.pow_const 2
  have hmxc : Measurable (fun r : (Fin K → ℂ) × (Fin M → Fin L → ℂ) × (Fin K → ℂ) ↦
      ‖r.1 k‖ ^ 2) := ((measurable_pi_apply k).comp measurable_fst).norm.pow_const 2
  have hind :
      (fun z : DownlinkSignalSpace M K L τt N ↦ ‖f z.1‖ ^ 2) ⟂ᵢ[P] (fun z ↦ ‖z.2.1 k‖ ^ 2) := by
    dsimp only [P]; rw [downlinkSignalMeasure_def]; exact indepFun_prod hmf hmxc
  simp_rw [norm_mul, mul_pow]; rw [hind.integral_fun_mul_eq_mul_integral
    (hmf.comp measurable_fst).aestronglyMeasurable (hmxc.comp measurable_snd).aestronglyMeasurable,
    show ∫ z : DownlinkSignalSpace M K L τt N, ‖z.2.1 k‖ ^ 2 ∂P = 1 from by
      simpa [Function.comp_def, hxc_var] using hmp_c.hasLaw.integral_comp
        (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun w : ℂ ↦ ‖w‖ ^ 2)),
    mul_one, integral_normSq_downlink_pilot μxc μxr hmf]

/-- Squared norm second moment of `BU_k * x_{c,k}` under `downlinkSignalMeasure`. -/
theorem integral_normSq_uatfBU_mul_xc {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (k : Fin K) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ k', IsProbabilityMeasure (μxc k')]
    [∀ m l, IsProbabilityMeasure (μxr m l)] (hxc_var : ∫ w : ℂ, ‖w‖ ^ 2 ∂μxc k = 1) :
    ∫ z : DownlinkSignalSpace M K L τt N, ‖uatfBU (N := N) ρ ρt β Φ S W a ηc z.1 k * z.2.1 k‖ ^ 2
        ∂downlinkSignalMeasure M K L τt N μxc μxr =
      ∫ ω : UplinkPilotSpace M K τt N,
        ‖uatfBU (N := N) ρ ρt β Φ S W a ηc ω k‖ ^ 2 ∂uplinkPilotMeasure M K τt N :=
  integral_normSq_pilot_mul_xc μxc μxr (measurable_uatfBU ρ ρt β Φ S W a ηc k) hxc_var

/-- Squared norm second moment of `IUI_{kk'} * x_{c,k'}` under `downlinkSignalMeasure`. -/
theorem integral_normSq_uatfIUI_mul_xc {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (a : Fin M → ℝ)
    (ηc : Fin M → Fin K → ℝ) (k k' : Fin K) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ j, IsProbabilityMeasure (μxc j)]
    [∀ m l, IsProbabilityMeasure (μxr m l)] (hxc_var : ∫ w : ℂ, ‖w‖ ^ 2 ∂μxc k' = 1) :
    ∫ z : DownlinkSignalSpace M K L τt N, ‖uatfIUI ρ ρt β Φ S W a ηc z.1 k k' * z.2.1 k'‖ ^ 2
        ∂downlinkSignalMeasure M K L τt N μxc μxr =
      ∫ ω : UplinkPilotSpace M K τt N,
        ‖uatfIUI ρ ρt β Φ S W a ηc ω k k'‖ ^ 2 ∂uplinkPilotMeasure M K τt N :=
  integral_normSq_pilot_mul_xc μxc μxr (measurable_uatfIUI ρ ρt β Φ S W a ηc k k') hxc_var

/-- Unit second moment of the UE receiver noise `n_k ~ CN(0, 1)` under `downlinkSignalMeasure`. -/
theorem integral_normSq_receiverNoise (M K L τt N : ℕ) (k : Fin K)
    (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ j, IsProbabilityMeasure (μxc j)] [∀ m l, IsProbabilityMeasure (μxr m l)] :
    ∫ z : DownlinkSignalSpace M K L τt N, ‖z.2.2.2 k‖ ^ 2
        ∂downlinkSignalMeasure M K L τt N μxc μxr = 1 := by
  have hmp_n : MeasurePreserving (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.2.2)
      (downlinkSignalMeasure M K L τt N μxc μxr)
      (properComplexGaussianMeasure (0 : Fin K → ℂ) 1) := by
    rw [downlinkSignalMeasure_def]
    exact measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)
  have hmom := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin K → ℂ)
    Matrix.PosDef.one.posSemidef k
  simp only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re] at hmom
  exact (hmp_n.hasLaw.integral_comp (Continuous.aestronglyMeasurable
    (by fun_prop : Continuous fun n : Fin K → ℂ ↦ ‖n k‖ ^ 2))).trans hmom

/-! ### Section 4: Proposition 1, Remark 1, and Eq. `(19)` Counterexample -/

/-- Exact equivalence between `uatfSINR` (`Eq. (17)`) and the second-moment ratio of the UatF
decomposition terms (`Eq. (14)`) when data symbols have unit variance. -/
theorem uatfSINR_eq_signalTerms {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k', IsProbabilityMeasure (μxc k')] [∀ m l, IsProbabilityMeasure (μxr m l)]
    (hxc_var : ∀ k', ∫ w : ℂ, ‖w‖ ^ 2 ∂μxc k' = 1) (k : Fin K) :
    let P := downlinkSignalMeasure M K L τt N μxc μxr
    uatfSINR (N := N) ρ ρt β Φ S W d lam θ a ηc ηs μxc μxr k =
      (∫ z : DownlinkSignalSpace M K L τt N,
          ‖uatfDS (N := N) ρ ρt β Φ S W a ηc k * z.2.1 k‖ ^ 2 ∂P) /
        ((∫ z : DownlinkSignalSpace M K L τt N,
            ‖uatfBU (N := N) ρ ρt β Φ S W a ηc z.1 k * z.2.1 k‖ ^ 2 ∂P) +
          ∑ k' ∈ Finset.univ.erase k,
            (∫ z : DownlinkSignalSpace M K L τt N,
              ‖uatfIUI ρ ρt β Φ S W a ηc z.1 k k' * z.2.1 k'‖ ^ 2 ∂P) +
          (∫ z : DownlinkSignalSpace M K L τt N,
            ‖uatfIR ρ β d lam θ a ηs z.1 z.2.2.1 k‖ ^ 2 ∂P) +
          (∫ z : DownlinkSignalSpace M K L τt N, ‖z.2.2.2 k‖ ^ 2 ∂P)) := by
  intro P; dsimp only [P]; rw [uatfSINR_def]; dsimp only
  have hds := integral_normSq_pilot_mul_xc (M := M) (K := K) (L := L) (τt := τt) (N := N)
    μxc μxr (f := fun _ ↦ uatfDS (N := N) ρ ρt β Φ S W a ηc k) measurable_const (hxc_var k)
  simp only [integral_const, probReal_univ, one_smul] at hds
  rw [← hds, integral_normSq_uatfBU_mul_xc (N := N) ρ ρt β Φ S W a ηc k μxc μxr (hxc_var k),
    integral_normSq_downlink_pilot μxc μxr ((measurable_uatfBU ρ ρt β Φ S W a ηc k).norm.pow_const
      2), integral_normSq_receiverNoise M K L τt N k μxc μxr]
  simp_rw [fun k' ↦ show ∫ z : DownlinkSignalSpace M K L τt N, ‖uatfIUI ρ ρt β Φ S W a ηc z.1 k k'
        * z.2.1 k'‖ ^ 2 ∂downlinkSignalMeasure M K L τt N μxc μxr =
      ∫ z : DownlinkSignalSpace M K L τt N, ‖uatfIUI ρ ρt β Φ S W a ηc z.1 k k'‖ ^ 2
        ∂downlinkSignalMeasure M K L τt N μxc μxr from by
    rw [integral_normSq_uatfIUI_mul_xc ρ ρt β Φ S W a ηc k k' μxc μxr (hxc_var k'),
      integral_normSq_downlink_pilot μxc μxr
        ((measurable_uatfIUI ρ ρt β Φ S W a ηc k k').norm.pow_const 2)]]

/-- Proposition 1: under the paper's standing assumptions, `uatfSINR`
equals the repaired closed-form expression `sinrTrue`. -/
theorem proposition1_uatfSINR_eq_sinrTrue {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N)
    (d lam : ℝ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k', IsProbabilityMeasure (μxc k')] [∀ m l, IsProbabilityMeasure (μxr m l)]
    (hτ : 0 < τt) (hρt : 0 < ρt) (hρ : 0 ≤ ρ) (hβ : ∀ m k', 0 < β m k')
    (ha : ∀ m, a m ∈ Set.Icc 0 1) (hηc : ∀ m k', 0 ≤ ηc m k') (hηs : ∀ m l, 0 ≤ ηs m l)
    (hxr_mem : ∀ m l, MemLp (id : ℂ → ℂ) 2 (μxr m l))
    (hxr_mean : ∀ m l, ∫ z : ℂ, z ∂μxr m l = 0)
    (hxr_var : ∀ m l, ∫ z : ℂ, ‖z‖ ^ 2 ∂μxr m l = 1) (k : Fin K) :
    uatfSINR (N := N) ρ ρt β Φ S W d lam θ a ηc ηs μxc μxr k =
      sinrTrue S W N ρ β (fun m j ↦ mmseGain (τt : ℝ) ρt (β m j)) a ηc ηs k := by
  let γ := fun m j ↦ mmseGain (τt : ℝ) ρt (β m j)
  have hbu : ∫ z : DownlinkSignalSpace M K L τt N, ‖uatfBU (N := N) ρ ρt β Φ S W a ηc z.1 k‖ ^ 2
        ∂downlinkSignalMeasure M K L τt N μxc μxr =
      ρ * ∑ m : Fin M, a m * ηc m k * γ m k * ϱTrueCoeff S W N β γ m k k := by
    rw [integral_normSq_downlink_pilot μxc μxr
        ((measurable_uatfBU ρ ρt β Φ S W a ηc k).norm.pow_const 2),
      integral_normSq_uatfBU ρ ρt β hΦ hP hN a ηc k hτ hρt hρ hβ ha hηc, ← mul_add,
      ← hP.zfAPSet_union_mrAPSet k, Finset.sum_union (hP.disjoint_zfAPSet_mrAPSet k)]
    congr 1; congr 1 <;> refine Finset.sum_congr rfl fun m hm ↦ ?_
    · simp [γ, ϱTrueCoeff_eq_ite hP N β γ m k k, mem_zfAPSet.mp hm]
    · simp only [γ, ϱTrueCoeff_eq_ite hP N β γ m k k,
        (hP.mem_weak_iff m k).mp (mem_mrAPSet.mp hm), ↓reduceIte]; ring
  have hiui (k' : Fin K) (hk' : k' ∈ Finset.univ.erase k) :
      ∫ z : DownlinkSignalSpace M K L τt N, ‖uatfIUI ρ ρt β Φ S W a ηc z.1 k k'‖ ^ 2
          ∂downlinkSignalMeasure M K L τt N μxc μxr =
        ρ * ∑ m : Fin M, a m * ηc m k' * γ m k' * ϱTrueCoeff S W N β γ m k k' := by
    rw [integral_normSq_downlink_pilot μxc μxr
        ((measurable_uatfIUI ρ ρt β Φ S W a ηc k k').norm.pow_const 2),
      integral_normSq_uatfIUI ρ ρt β hΦ hP hN a ηc (Finset.ne_of_mem_erase hk') hτ hρt hρ hβ ha hηc]
  rw [uatfSINR_def]; dsimp only; rw [sinrTrue_def, sinrFromCoeff_def, show
      ‖uatfDS (N := N) ρ ρt β Φ S W a ηc k‖ ^ 2 =
        ρ * (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2 from by
      rw [uatfDS_eq (N := N) ρ ρt β hΦ hP hN a ηc k hτ hρt hρ hβ, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hρ],
    hbu, Finset.sum_congr rfl hiui, ← Finset.mul_sum, ← mul_add,
    Finset.add_sum_erase Finset.univ (fun k' ↦ ∑ m : Fin M,
      a m * ηc m k' * γ m k' * ϱTrueCoeff S W N β γ m k k') (Finset.mem_univ k),
    Finset.sum_comm, integral_normSq_uatfIR (M := M) (K := K) (L := L) (τt := τt) (N := N)
      ρ β d lam θ a ηs k μxc μxr hρ (fun m ↦ (hβ m k).le) ha hηs hxr_mem hxr_mean hxr_var]

/-- Proposition 1 spectral efficiency corollary (`Eq. (16)` + `Eq. (19)`). -/
theorem proposition1_uatfSE_eq {M K L τt N : ℕ} (τ ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N)
    (d lam : ℝ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k', IsProbabilityMeasure (μxc k')] [∀ m l, IsProbabilityMeasure (μxr m l)]
    (hτ : 0 < τt) (hρt : 0 < ρt) (hρ : 0 ≤ ρ) (hβ : ∀ m k', 0 < β m k')
    (ha : ∀ m, a m ∈ Set.Icc 0 1) (hηc : ∀ m k', 0 ≤ ηc m k') (hηs : ∀ m l, 0 ≤ ηs m l)
    (hxr_mem : ∀ m l, MemLp (id : ℂ → ℂ) 2 (μxr m l))
    (hxr_mean : ∀ m l, ∫ z : ℂ, z ∂μxr m l = 0)
    (hxr_var : ∀ m l, ∫ z : ℂ, ‖z‖ ^ 2 ∂μxr m l = 1) (k : Fin K) :
    uatfSE (N := N) τ ρ ρt β Φ S W d lam θ a ηc ηs μxc μxr k =
      spectralEfficiency τ (τt : ℝ)
        (sinrTrue S W N ρ β (fun m j ↦ mmseGain (τt : ℝ) ρt (β m j)) a ηc ηs k) := by
  rw [uatfSE_def, proposition1_uatfSINR_eq_sinrTrue ρ ρt β hΦ hP hN d lam θ a ηc ηs μxc μxr
    hτ hρt hρ hβ ha hηc hηs hxr_mem hxr_mean hxr_var k]

/-- Remark 1 (`L713–715`): pure MR precoding (`S m = ∅`, `W m = Finset.univ`) reduces `sinrTrue`
to the MR SINR formula and agrees identically with `sinrPaper`. -/
theorem remark1_sinrTrue_mr {M K L : ℕ} {S W : Fin M → Finset (Fin K)} (N : ℕ)
    (hS : ∀ m, S m = ∅) (hW : ∀ m, W m = Finset.univ) (ρ : ℝ) (β γ : Fin M → Fin K → ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (k : Fin K) :
    sinrTrue S W N ρ β γ a ηc ηs k =
      (ρ * (N : ℝ) ^ 2 * (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k) ^ 2) /
        (ρ * (N : ℝ) * ∑ m : Fin M, ∑ k' : Fin K, a m * ηc m k' * γ m k' * β m k +
          ρ * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * (1 - a m) * β m k + 1) ∧
      sinrTrue S W N ρ β γ a ηc ηs k = sinrPaper S W N ρ β γ a ηc ηs k := by
  refine ⟨?_, by simp [sinrTrue_def, sinrPaper_def, sinrFromCoeff_def, ϱTrueCoeff_def,
    ϱPaperCoeff_def, hS, hW]⟩
  simp only [sinrTrue_def, sinrFromCoeff_def, fCoeff_def, ϱTrueCoeff_def, ζZ_def, ζM_def,
    δStrong_def, δWeak_def, hS, hW, Finset.notMem_empty, Finset.mem_univ, ↓reduceIte, zero_mul,
    one_mul, mul_one, zero_add]
  have h1 : ∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * (N : ℝ) =
      (N : ℝ) * ∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ m : Fin M, ∑ k' : Fin K, a m * ηc m k' * γ m k' * ((N : ℝ) * β m k) =
      (N : ℝ) * ∑ m : Fin M, ∑ k' : Fin K, a m * ηc m k' * γ m k' * β m k := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, mul_pow]; ring_nf

/-- Remark 1 (`L714–715`): pure ZF precoding (`S m = Finset.univ`, `W m = ∅`, `K < N`) reduces
`sinrTrue` to the ZF SINR formula with `0 < N - K` and agrees identically with `sinrPaper`. -/
theorem remark1_sinrTrue_zf {M K L : ℕ} {S W : Fin M → Finset (Fin K)} (N : ℕ)
    (hS : ∀ m, S m = Finset.univ) (hW : ∀ m, W m = ∅) (hN : K < N) (ρ : ℝ)
    (β γ : Fin M → Fin K → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (k : Fin K) :
    sinrTrue S W N ρ β γ a ηc ηs k =
      (ρ * (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k) ^ 2) /
        (ρ * ∑ m : Fin M, ∑ k' : Fin K,
            a m * ηc m k' * γ m k' * ((β m k - γ m k) / ((N : ℝ) - (K : ℝ))) +
          ρ * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * (1 - a m) * β m k + 1) ∧
      sinrTrue S W N ρ β γ a ηc ηs k = sinrPaper S W N ρ β γ a ηc ηs k ∧
      (0 : ℝ) < (N : ℝ) - (K : ℝ) :=
  ⟨by simp [sinrTrue_def, sinrFromCoeff_def, fCoeff_def, ϱTrueCoeff_def, hS, hW],
    by simp [sinrTrue_def, sinrPaper_def, sinrFromCoeff_def, ϱTrueCoeff_def, ϱPaperCoeff_def,
      hS, hW], sub_pos.mpr (Nat.cast_lt.mpr hN)⟩

/-- Remark 1 (`L713–715`): operational `uatfSINR` under pure MR (`S m = ∅`, `W m = Finset.univ`). -/
theorem remark1_uatfSINR_mr {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) {S W : Fin M → Finset (Fin K)}
    (hS : ∀ m, S m = ∅) (hW : ∀ m, W m = Finset.univ) (hN : 0 < N) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k', IsProbabilityMeasure (μxc k')] [∀ m l, IsProbabilityMeasure (μxr m l)] (hτ : 0 < τt)
    (hρt : 0 < ρt) (hρ : 0 ≤ ρ) (hβ : ∀ m k', 0 < β m k') (ha : ∀ m, a m ∈ Set.Icc 0 1)
    (hηc : ∀ m k', 0 ≤ ηc m k') (hηs : ∀ m l, 0 ≤ ηs m l)
    (hxr_mem : ∀ m l, MemLp (id : ℂ → ℂ) 2 (μxr m l))
    (hxr_mean : ∀ m l, ∫ z : ℂ, z ∂μxr m l = 0) (hxr_var : ∀ m l, ∫ z : ℂ, ‖z‖ ^ 2 ∂μxr m l = 1)
    (k : Fin K) : let γ := fun m j ↦ mmseGain (τt : ℝ) ρt (β m j)
    uatfSINR (N := N) ρ ρt β Φ S W d lam θ a ηc ηs μxc μxr k =
      (ρ * (N : ℝ) ^ 2 * (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k) ^ 2) /
        (ρ * (N : ℝ) * ∑ m : Fin M, ∑ k' : Fin K, a m * ηc m k' * γ m k' * β m k +
          ρ * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * (1 - a m) * β m k + 1) := by
  rw [proposition1_uatfSINR_eq_sinrTrue ρ ρt β hΦ ((isUEPartition_iff).mpr fun m ↦ by
      simp [hS m, hW m]) (fun m ↦ by simp [hS m, hN]) d lam θ a ηc ηs μxc μxr hτ hρt hρ hβ ha
    hηc hηs hxr_mem hxr_mean hxr_var k]; exact (remark1_sinrTrue_mr N hS hW ρ β _ a ηc ηs k).1

/-- Remark 1 (`L714–715`): operational `uatfSINR` under pure ZF (`S m = Finset.univ`, `K < N`). -/
theorem remark1_uatfSINR_zf {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) {S W : Fin M → Finset (Fin K)}
    (hS : ∀ m, S m = Finset.univ) (hW : ∀ m, W m = ∅) (hN : K < N) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k', IsProbabilityMeasure (μxc k')] [∀ m l, IsProbabilityMeasure (μxr m l)] (hτ : 0 < τt)
    (hρt : 0 < ρt) (hρ : 0 ≤ ρ) (hβ : ∀ m k', 0 < β m k') (ha : ∀ m, a m ∈ Set.Icc 0 1)
    (hηc : ∀ m k', 0 ≤ ηc m k') (hηs : ∀ m l, 0 ≤ ηs m l)
    (hxr_mem : ∀ m l, MemLp (id : ℂ → ℂ) 2 (μxr m l))
    (hxr_mean : ∀ m l, ∫ z : ℂ, z ∂μxr m l = 0) (hxr_var : ∀ m l, ∫ z : ℂ, ‖z‖ ^ 2 ∂μxr m l = 1)
    (k : Fin K) : let γ := fun m j ↦ mmseGain (τt : ℝ) ρt (β m j)
    uatfSINR (N := N) ρ ρt β Φ S W d lam θ a ηc ηs μxc μxr k =
      (ρ * (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k) ^ 2) /
        (ρ * ∑ m : Fin M, ∑ k' : Fin K,
            a m * ηc m k' * γ m k' * ((β m k - γ m k) / ((N : ℝ) - (K : ℝ))) +
          ρ * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * (1 - a m) * β m k + 1) := by
  rw [proposition1_uatfSINR_eq_sinrTrue ρ ρt β hΦ ((isUEPartition_iff).mpr fun m ↦ by
      simp [hS m, hW m]) (fun m ↦ by simp [hS m, hN]) d lam θ a ηc ηs μxc μxr hτ hρt hρ hβ ha
    hηc hηs hxr_mem hxr_mean hxr_var k]; exact (remark1_sinrTrue_zf N hS hW hN ρ β _ a ηc ηs k).1

/-- Genuine `M = 1, K = 2, L = 1, τt = 2, N = 3` counterexample disproving the paper's Eq. `(19)`
(`sinrPaper`) for BOTH the strong UE (`k = 0`) and weak UE (`k = 1`) whenever `0 < |S_0| < K`. -/
theorem exists_sinrPaper_counterexample :
    ∃ (β : Fin 1 → Fin 2 → ℝ) (Φ : Matrix (Fin 2) (Fin 2) ℂ) (S W : Fin 1 → Finset (Fin 2))
      (θ : Fin 1 → Fin 1 → ℝ) (a : Fin 1 → ℝ) (ηc : Fin 1 → Fin 2 → ℝ) (ηs : Fin 1 → Fin 1 → ℝ)
      (μxc : Fin 2 → Measure ℂ) (μxr : Fin 1 → Fin 1 → Measure ℂ),
      IsUEPartition S W ∧ (0 < (S 0).card ∧ (S 0).card < 2) ∧ (∀ m, (S m).card < 3) ∧
      Φᴴ * Φ = 1 ∧ (∀ m k, 0 < β m k) ∧ (∀ m, a m ∈ Set.Icc 0 1) ∧
      (∀ m k, 0 < ηc m k) ∧ (∀ m l, 0 ≤ ηs m l) ∧
      IsPowerFeasible S W 3 (fun m k ↦ mmseGain 2 1 (β m k)) a ηc ηs ∧
      (∀ k, IsProbabilityMeasure (μxc k) ∧ MemLp (id : ℂ → ℂ) 2 (μxc k) ∧
        ∫ z : ℂ, z ∂μxc k = 0 ∧ ∫ z : ℂ, ‖z‖ ^ 2 ∂μxc k = 1) ∧
      (∀ m l, IsProbabilityMeasure (μxr m l) ∧ MemLp (id : ℂ → ℂ) 2 (μxr m l) ∧
        ∫ z : ℂ, z ∂μxr m l = 0 ∧ ∫ z : ℂ, ‖z‖ ^ 2 ∂μxr m l = 1) ∧
      (∀ k : Fin 2, uatfSINR (N := 3) 1 1 β Φ S W 1 2 θ a ηc ηs μxc μxr k ≠
        sinrPaper S W 3 1 β (fun m j ↦ mmseGain 2 1 (β m j)) a ηc ηs k) := by
  let β : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1; let Φ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let S : Fin 1 → Finset (Fin 2) := fun _ ↦ {0}; let W : Fin 1 → Finset (Fin 2) := fun _ ↦ {1}
  let θ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0; let a : Fin 1 → ℝ := fun _ ↦ 1
  let ηc : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 10; let ηs : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let μsym : Measure ℂ :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℂ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℂ)
  have hd {E : Type} [NormedAddCommGroup E] (c : ℂ) (f : ℂ → E) :
      Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac c) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hint_sym {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : ℂ → E) : ∫ z, f z ∂μsym = (2⁻¹ : ℝ) • f 1 + (2⁻¹ : ℝ) • f (-1) := by
    dsimp only [μsym]; rw [integral_add_measure (hd 1 f) (hd (-1) f), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]; simp [ENNReal.toReal_inv]
  have hprob : IsProbabilityMeasure μsym := ⟨by simp [μsym, ENNReal.inv_two_add_inv_two]⟩
  have hmem : MemLp (id : ℂ → ℂ) 2 μsym :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2
      ((hd 1 _).add_measure (hd (-1) _))
  have hmean : ∫ z : ℂ, z ∂μsym = 0 := by rw [hint_sym]; norm_num [Complex.real_smul]
  have hvar : ∫ z : ℂ, ‖z‖ ^ 2 ∂μsym = 1 := by rw [hint_sym]; norm_num
  let μxc : Fin 2 → Measure ℂ := fun _ ↦ μsym; let μxr : Fin 1 → Fin 1 → Measure ℂ := fun _ _ ↦ μsym
  have hP : IsUEPartition S W := by rw [isUEPartition_iff]; intro _; constructor <;> decide
  have hN : ∀ m : Fin 1, (S m).card < 3 := fun _ ↦ by decide
  have hΦ : Φᴴ * Φ = 1 := (by simp [Φ]); have hβ : ∀ m k, 0 < β m k := fun _ _ ↦ zero_lt_one
  have ha : ∀ m, a m ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  refine ⟨β, Φ, S, W, θ, a, ηc, ηs, μxc, μxr, hP, ⟨by decide, by decide⟩, hN, hΦ, hβ, ha,
    fun _ _ ↦ by norm_num [ηc], fun _ _ ↦ le_rfl, ?_, fun _ ↦ ⟨hprob, hmem, hmean, hvar⟩,
    fun _ _ ↦ ⟨hprob, hmem, hmean, hvar⟩, ?_⟩
  · rw [isPowerFeasible_iff]; exact ⟨fun m ↦ by
      simp [cAPPowerSum_def, νCoeff_def, S, W, ηc, β, a, mmseGain_def]; norm_num,
      fun m ↦ by simp [sAPPowerSum_def, ηs, a]⟩
  · intro k
    have : ∀ j : Fin 2, IsProbabilityMeasure (μxc j) := fun _ ↦ hprob
    have : ∀ m l, IsProbabilityMeasure (μxr m l) := fun _ _ ↦ hprob
    rw [proposition1_uatfSINR_eq_sinrTrue (N := 3) 1 1 β hΦ hP hN 1 2 θ a ηc ηs μxc μxr
      (by norm_num) one_pos zero_le_one hβ ha (fun _ _ ↦ by norm_num [ηc]) (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ hmem) (fun _ _ ↦ hmean) (fun _ _ ↦ hvar) k]
    fin_cases k <;>
    · simp only [sinrTrue_def, sinrPaper_def, sinrFromCoeff_def, ϱTrueCoeff_def, ϱPaperCoeff_def,
        fCoeff_def, mmseGain_def, Fin.isValue, Fin.sum_univ_one, Fin.sum_univ_two, S, W, β, a, ηc,
        ηs]; norm_num [mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]

end Papers.arxiv_2404_17263
