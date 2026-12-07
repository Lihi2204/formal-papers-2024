module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianya Li, Yongpeng Wu, Junyuan Gao, Wenjun
   Zhang, Xiang-Gen Xia, Derrick Wing Kwan Ng, Chengshan Xiao, "Asynchronous MIMO-OFDM Massive
   Unsourced Random Access with Codeword Collisions", arXiv:2405.11883 (v2),
   https://arxiv.org/abs/2405.11883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11883.ChiSquaredBounds
public import Papers.arxiv_2405_11883.TreeDecodingAnalysis
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# False-Alarm Analysis and Case-1 Erratum for `main.tex:486`

Section 5.2 GB-CR² false-alarm bounds (`main.tex:486`, `equ-53`, `equ-55`), sound Case-1 repairs,
and Case-1 disproofs for `arXiv:2405.11883v2`, using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section
namespace Papers.arxiv_2405_11883

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Frobenius unitInterval NNReal ENNReal

/-! ### Section 1: Printed Formula (`main.tex:486`) and Eq. (55) Markov Bound -/

/-- Literal printed expected false-alarm count after GB-CR² validation at `main.tex:486`:
`(δ')^{Tp(Tp-1)/2} * E[L^{(Tp)}]`. Refuted below; see `equ53_fa_*_repair` for sound bounds. -/
def expectedFaAfterGbCr2 (K : ℕ) (p : ℕ → ℕ) (Tp : ℕ) (δ' : ℝ) : ℝ :=
  δ' ^ (Tp.choose 2) * expectedTreeErrPaths K p Tp

theorem expectedFaAfterGbCr2_def (K : ℕ) (p : ℕ → ℕ) (Tp : ℕ) (δ' : ℝ) :
    expectedFaAfterGbCr2 K p Tp δ' = δ' ^ (Tp.choose 2) * expectedTreeErrPaths K p Tp := by rfl

@[simp, grind =]
theorem expectedFaAfterGbCr2_apply (K : ℕ) (p : ℕ → ℕ) (Tp : ℕ) (δ' : ℝ) :
    expectedFaAfterGbCr2 K p Tp δ' = δ' ^ (Tp.choose 2) * expectedTreeErrPaths K p Tp := by rfl

theorem expectedFaAfterGbCr2_eq_div_two (K : ℕ) (p : ℕ → ℕ) (Tp : ℕ) (δ' : ℝ) :
    expectedFaAfterGbCr2 K p Tp δ' = δ' ^ (Tp * (Tp - 1) / 2) * expectedTreeErrPaths K p Tp := by
  rw [expectedFaAfterGbCr2_def, Nat.choose_two_right]

theorem expectedFaAfterGbCr2_nonneg {K : ℕ} (hK : 1 ≤ K) (p : ℕ → ℕ) (Tp : ℕ) {δ' : ℝ}
    (hδ' : 0 ≤ δ') : 0 ≤ expectedFaAfterGbCr2 K p Tp δ' :=
  mul_nonneg (pow_nonneg hδ' _) (expectedTreeErrPaths_nonneg hK p Tp)

theorem expectedFaAfterGbCr2_le_expectedTreeErrPaths {K : ℕ} (hK : 1 ≤ K) (p : ℕ → ℕ) (Tp : ℕ)
    {δ' : ℝ} (hδ0 : 0 ≤ δ') (hδ1 : δ' ≤ 1) :
    expectedFaAfterGbCr2 K p Tp δ' ≤ expectedTreeErrPaths K p Tp :=
  mul_le_of_le_one_left (expectedTreeErrPaths_nonneg hK p Tp) (pow_le_one₀ hδ0 hδ1)

/-- Markov inequality for false-alarm probability (`equ-55`, `main.tex:494`):
`P(L_fa ≥ 1) ≤ E[L_fa]`. -/
theorem equ55_falseAlarmProb_le_expected {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Lfa : Ω → ℕ} (hInt : Integrable (fun ω ↦ (Lfa ω : ℝ)) P) :
    P.real {ω | 1 ≤ Lfa ω} ≤ ∫ ω, (Lfa ω : ℝ) ∂P := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg (Lfa ω)) hInt (1 : ℝ)
  rwa [one_mul, show {ω | (1 : ℝ) ≤ (Lfa ω : ℝ)} = {ω | 1 ≤ Lfa ω} by
    ext; simp [Nat.one_le_cast]] at hm

/-- Combining Markov inequality (`equ-55`) with the false-alarm expectation formula (`l. 486`). -/
theorem equ55_falseAlarmProb_le_expectedFaAfterGbCr2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K Tp : ℕ} {p : ℕ → ℕ} {δ' : ℝ} {Lfa : Ω → ℕ}
    (hInt : Integrable (fun ω ↦ (Lfa ω : ℝ)) P)
    (hExp : ∫ ω, (Lfa ω : ℝ) ∂P ≤ expectedFaAfterGbCr2 K p Tp δ') :
    P.real {ω | 1 ≤ Lfa ω} ≤ expectedFaAfterGbCr2 K p Tp δ' :=
  (equ55_falseAlarmProb_le_expected hInt).trans hExp

private theorem card_strictPairsSubtype_eq_choose (Tp : ℕ) :
    Fintype.card {ij : Fin Tp × Fin Tp // ij.1 < ij.2} = Tp.choose 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
  have hrow (j : Fin Tp) : (∑ i : Fin Tp, if i < j then 1 else 0) = (j : ℕ) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hbij : (Finset.univ.filter fun i : Fin Tp ↦ i < j) =
        (Finset.range (j : ℕ)).attach.map
          ⟨fun x ↦ ⟨x.1, lt_trans (Finset.mem_range.mp x.2) j.isLt⟩,
            fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
      ext i; rw [Finset.mem_filter, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨(i : ℕ), Finset.mem_range.mpr hi.2⟩, Finset.mem_attach _ _, Fin.ext rfl⟩,
        fun ⟨⟨_, ha⟩, _, hae⟩ ↦ ⟨Finset.mem_univ i, hae ▸ Finset.mem_range.mp ha⟩⟩
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ j) Tp, Finset.sum_range_id, Nat.choose_two_right]

private abbrev matPairSet {Ω : Type*} {S M : ℕ} (F₁ F₂ : Ω → Matrix (Fin S) (Fin M) ℂ) :
    Set Ω := {ω | ‖F₁ ω - F₂ ω‖ ^ 2 < max (‖F₁ ω‖ ^ 2) (‖F₂ ω‖ ^ 2)}

private theorem measurable_frobenius_norm_sq {Ω S M : Type*} [MeasurableSpace Ω] [Fintype S]
    [Fintype M] {F : Ω → Matrix S M ℂ} (hF : Measurable F) : Measurable fun ω ↦ ‖F ω‖ ^ 2 := by
  rw [show (fun ω ↦ ‖F ω‖ ^ 2) = fun ω ↦ ∑ i : S, ∑ j : M, ‖F ω i j‖ ^ 2 by
    ext ω; simp only [Matrix.frobenius_norm_sq_eq_sum_normSq, Complex.normSq_eq_norm_sq]]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hF)).norm.pow_const 2

private theorem measurableSet_pairSet {Ω : Type*} [MeasurableSpace Ω] {S M : ℕ}
    {F₁ F₂ : Ω → Matrix (Fin S) (Fin M) ℂ} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) :
    MeasurableSet (matPairSet F₁ F₂) :=
  measurableSet_lt (measurable_frobenius_norm_sq (measurable_pi_iff.mpr fun i ↦
    measurable_pi_iff.mpr fun j ↦ ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      hF₁)).sub ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hF₂))))
    ((measurable_frobenius_norm_sq hF₁).max (measurable_frobenius_norm_sq hF₂))

/-- Conditional `l. 486` bound when all `C(Tp, 2)` pairwise GB-CR² validity events and tree
survival are mutually independent (`iIndepSet`); note `iidStagePair_not_indep` proves this
mutual independence fails for i.i.d. Gaussian stage channels when `3 ≤ Tp`. -/
theorem expected_fa_le_of_independent_pairwise_equ53
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {K Tp S M : ℕ} (hS : 0 < S) (hM : 0 < M) (p : ℕ → ℕ)
    (survivesTree : ι → Set Ω) (hSurvMeas : ∀ γ, MeasurableSet (survivesTree γ))
    (H : ι → Fin Tp → Ω → Matrix (Fin S) (Fin M) ℂ)
    (hHMeas : ∀ γ i, Measurable (H γ i))
    (σ₁Sq : ι → Fin Tp → ℝ) (hσ₁ : ∀ γ i, 0 < σ₁Sq γ i)
    (σSq : ι → Fin Tp → Fin Tp → ℝ) (hσ : ∀ γ i j, i < j → 0 < σSq γ i j)
    {δ' : ℝ} (hδ' : δ' ∈ Ioo 0 2)
    (hH : ∀ γ i, HasLaw (fun ω ↦ (H γ i ω).vec)
      (properComplexGaussianMeasure 0 ((σ₁Sq γ i : ℂ) • 1)) P)
    (hDiff : ∀ γ i j, i < j → HasLaw (fun ω ↦ (H γ i ω - H γ j ω).vec)
      (properComplexGaussianMeasure 0 ((σSq γ i j : ℂ) • 1)) P)
    (hRatio : ∀ γ i j, i < j →
      max (σ₁Sq γ i) (σ₁Sq γ j) / σSq γ i j <
        (chiSquaredMeasure (2 * S * M)).quantile (δ' / 2) /
          (chiSquaredMeasure (2 * S * M)).quantile (1 - δ' / 4))
    (hIndep : ∀ γ : ι,
      iIndepSet (fun e : Option {ij : Fin Tp × Fin Tp // ij.1 < ij.2} ↦
        Option.elim e (survivesTree γ) fun ij ↦
          {ω | ‖H γ ij.1.1 ω - H γ ij.1.2 ω‖ ^ 2 <
            max (‖H γ ij.1.1 ω‖ ^ 2) (‖H γ ij.1.2 ω‖ ^ 2)}) P)
    {Lfa : Ω → ℕ}
    (hLfa : ∀ ω, (Lfa ω : ℝ) ≤
      ∑ γ : ι, (survivesTree γ ∩ ⋂ ij : {ij : Fin Tp × Fin Tp // ij.1 < ij.2},
        {ω' | ‖H γ ij.1.1 ω' - H γ ij.1.2 ω'‖ ^ 2 <
          max (‖H γ ij.1.1 ω'‖ ^ 2) (‖H γ ij.1.2 ω'‖ ^ 2)}).indicator (fun _ ↦ (1 : ℝ)) ω)
    (hLfaInt : Integrable (fun ω ↦ (Lfa ω : ℝ)) P)
    (hTreeExp : ∑ γ : ι, P.real (survivesTree γ) = expectedTreeErrPaths K p Tp) :
    ∫ ω, (Lfa ω : ℝ) ∂P ≤ expectedFaAfterGbCr2 K p Tp δ' := by
  let pairSet (γ : ι) (ij : {ij : Fin Tp × Fin Tp // ij.1 < ij.2}) :=
    matPairSet (H γ ij.1.1) (H γ ij.1.2)
  have hPairMeas : ∀ γ ij, MeasurableSet (pairSet γ ij) := fun γ ij ↦
    measurableSet_pairSet (hHMeas γ ij.1.1) (hHMeas γ ij.1.2)
  let passSet (γ : ι) : Set Ω :=
    survivesTree γ ∩ ⋂ ij : {ij : Fin Tp × Fin Tp // ij.1 < ij.2}, pairSet γ ij
  have hPassMeas (γ : ι) : MeasurableSet (passSet γ) :=
    (hSurvMeas γ).inter (MeasurableSet.iInter (hPairMeas γ))
  have hPassBound (γ : ι) :
      P.real (passSet γ) ≤ δ' ^ (Tp.choose 2) * P.real (survivesTree γ) := by
    let f (e : Option {ij : Fin Tp × Fin Tp // ij.1 < ij.2}) :=
      Option.elim e (survivesTree γ) (pairSet γ)
    have hInter : P (⋂ e, f e) = ∏ e, P (f e) :=
      ((iIndepSet_iff_iIndep f P).mp (hIndep γ)).meas_iInter
        fun _ ↦ MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)
    have hEqInter : passSet γ = ⋂ e, f e := by
      ext ω; simp only [passSet, Set.mem_inter_iff, Set.mem_iInter, f]
      exact ⟨fun ⟨h1, h2⟩ e ↦ match e with | none => h1 | some ij => h2 ij,
        fun h ↦ ⟨h none, fun ij ↦ h (some ij)⟩⟩
    have hReal : P.real (passSet γ) = P.real (survivesTree γ) * ∏ ij, P.real (pairSet γ ij) := by
      rw [Measure.real_def, hEqInter, hInter, Fintype.prod_option, ENNReal.toReal_mul,
        ENNReal.toReal_prod]; rfl
    have hProd : ∏ ij : {ij : Fin Tp × Fin Tp // ij.1 < ij.2}, P.real (pairSet γ ij) ≤
        δ' ^ (Tp.choose 2) := by
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun ij _ ↦
        (equ53_invalid_path_false_alarm_lt hS hM (hσ₁ γ ij.1.1) (hσ₁ γ ij.1.2)
          (hσ γ ij.1.1 ij.1.2 ij.2) hδ' (hH γ ij.1.1) (hH γ ij.1.2)
          (hDiff γ ij.1.1 ij.1.2 ij.2) (hRatio γ ij.1.1 ij.1.2 ij.2)).le).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, card_strictPairsSubtype_eq_choose]
    rw [hReal, mul_comm]; exact mul_le_mul_of_nonneg_right hProd measureReal_nonneg
  calc ∫ ω, (Lfa ω : ℝ) ∂P
      ≤ ∫ ω, ∑ γ : ι, (passSet γ).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
        integral_mono hLfaInt
          (integrable_finsetSum _ fun γ _ ↦ (integrable_const (1 : ℝ)).indicator (hPassMeas γ))
          hLfa
    _ = ∑ γ : ι, P.real (passSet γ) := by
        rw [integral_finsetSum _ fun γ _ ↦ (integrable_const (1 : ℝ)).indicator (hPassMeas γ)]
        exact Finset.sum_congr rfl fun γ _ ↦ integral_indicator_one (hPassMeas γ)
    _ ≤ ∑ γ : ι, δ' ^ (Tp.choose 2) * P.real (survivesTree γ) :=
        Finset.sum_le_sum fun γ _ ↦ hPassBound γ
    _ = expectedFaAfterGbCr2 K p Tp δ' := by
        rw [← Finset.mul_sum, hTreeExp, expectedFaAfterGbCr2_def]

/-- Exact `l. 486` identity when the conditional GB-CR² pass probability equals
`(δ')^{C(Tp, 2)}`. -/
theorem expected_fa_eq_of_exact_factor
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P]
    {K Tp : ℕ} (p : ℕ → ℕ) (δ' : ℝ)
    (survivesTree passAll : ι → Set Ω) (hPassMeas : ∀ γ, MeasurableSet (passAll γ))
    {Lfa : Ω → ℕ}
    (hLfa : ∀ ω, (Lfa ω : ℝ) = ∑ γ : ι, (passAll γ).indicator (fun _ ↦ (1 : ℝ)) ω)
    (hFactor : ∀ γ, P.real (passAll γ) = δ' ^ (Tp.choose 2) * P.real (survivesTree γ))
    (hTreeExp : ∑ γ : ι, P.real (survivesTree γ) = expectedTreeErrPaths K p Tp) :
    ∫ ω, (Lfa ω : ℝ) ∂P = expectedFaAfterGbCr2 K p Tp δ' := by
  simp_rw [hLfa]
  rw [integral_finsetSum _ fun γ _ ↦ (integrable_const (1 : ℝ)).indicator (hPassMeas γ)]
  simp_rw [show ∀ γ, ∫ a, (passAll γ).indicator (fun _ ↦ (1 : ℝ)) a ∂P = P.real (passAll γ) from
    fun γ ↦ integral_indicator_one (hPassMeas γ), hFactor, ← Finset.mul_sum, hTreeExp,
    expectedFaAfterGbCr2_def]

private theorem disjointPairs_iIndepSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Tp S M : ℕ} (H : Fin Tp → Ω → Matrix (Fin S) (Fin M) ℂ) (hHMeas : ∀ t, Measurable (H t))
    (hStageIndep : iIndepFun H P) : iIndepSet (fun k : Fin (Tp / 2) ↦
      matPairSet (H ⟨2 * k.1, by omega⟩) (H ⟨2 * k.1 + 1, by omega⟩)) P := by
  let i₁ (k : Fin (Tp / 2)) : Fin Tp := ⟨2 * k.1, by omega⟩
  let i₂ (k : Fin (Tp / 2)) : Fin Tp := ⟨2 * k.1 + 1, by omega⟩
  have : IsProbabilityMeasure P := hStageIndep.isProbabilityMeasure
  rw [iIndepSet_iff_meas_biInter fun k ↦ measurableSet_pairSet (hHMeas (i₁ k)) (hHMeas (i₂ k))]
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert hk, ← ih]
    let S₀ : Finset (Fin Tp) := {i₁ k, i₂ k}; let T₀ := s.biUnion fun m ↦ {i₁ m, i₂ m}
    have hdisj : Disjoint S₀ T₀ := Finset.disjoint_left.mpr fun t htS htT ↦ by
      simp only [S₀, T₀, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at htS htT
      rcases htT with ⟨m, hm, rfl | rfl⟩ <;> rcases htS with h | h <;>
        have hmk : m ≠ k := fun h' ↦ hk (h' ▸ hm) <;>
        have hv := congrArg Fin.val h <;> simp only [i₁, i₂] at hv <;> omega
    let s₁ : Set (∀ t : S₀, Matrix (Fin S) (Fin M) ℂ) :=
      matPairSet (fun f ↦ f ⟨i₁ k, by simp [S₀]⟩) (fun f ↦ f ⟨i₂ k, by simp [S₀]⟩)
    let s₂ : Set (∀ t : T₀, Matrix (Fin S) (Fin M) ℂ) := ⋂ (m : Fin (Tp / 2)) (hm : m ∈ s),
      matPairSet (fun f ↦ f ⟨i₁ m, Finset.mem_biUnion.mpr ⟨m, hm, by simp⟩⟩)
        (fun f ↦ f ⟨i₂ m, Finset.mem_biUnion.mpr ⟨m, hm, by simp⟩⟩)
    have hinter := (hStageIndep.indepFun_finset S₀ T₀ hdisj hHMeas).measure_inter_preimage_eq_mul
      s₁ s₂ (measurableSet_pairSet (measurable_pi_apply _) (measurable_pi_apply _))
      (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_pairSet (measurable_pi_apply _) (measurable_pi_apply _))
    rwa [show (fun ω (t : S₀) ↦ H t.1 ω) ⁻¹' s₁ = matPairSet (H (i₁ k)) (H (i₂ k)) by
        ext; simp [s₁, matPairSet], show (fun ω (t : T₀) ↦ H t.1 ω) ⁻¹' s₂ =
        ⋂ m ∈ s, matPairSet (H (i₁ m)) (H (i₂ m)) by ext; simp [s₂, matPairSet]] at hinter

private theorem sum_passSet_integral_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsFiniteMeasure P] {K Tp : ℕ} (p : ℕ → ℕ) (survivesTree passSet : ι → Set Ω)
    (hPassMeas : ∀ γ, MeasurableSet (passSet γ)) {Lfa : Ω → ℕ}
    (hLfa : ∀ ω, (Lfa ω : ℝ) ≤ ∑ γ : ι, (passSet γ).indicator (fun _ ↦ (1 : ℝ)) ω)
    (hLfaInt : Integrable (fun ω ↦ (Lfa ω : ℝ)) P)
    (hTreeExp : ∑ γ : ι, P.real (survivesTree γ) = expectedTreeErrPaths K p Tp) {b : ℝ}
    (hb : ∀ γ, P.real (passSet γ) ≤ b * P.real (survivesTree γ)) :
    ∫ ω, (Lfa ω : ℝ) ∂P ≤ b * expectedTreeErrPaths K p Tp := by
  have hint (γ) : Integrable ((passSet γ).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hPassMeas γ)
  calc ∫ ω, (Lfa ω : ℝ) ∂P ≤ ∫ ω, ∑ γ : ι, (passSet γ).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
        integral_mono hLfaInt (integrable_finsetSum _ fun γ _ ↦ hint γ) hLfa
    _ = ∑ γ : ι, P.real (passSet γ) := by
        rw [integral_finsetSum _ fun γ _ ↦ hint γ]
        exact Finset.sum_congr rfl fun γ _ ↦ integral_indicator_one (hPassMeas γ)
    _ ≤ ∑ γ : ι, b * P.real (survivesTree γ) := Finset.sum_le_sum fun γ _ ↦ hb γ
    _ = b * expectedTreeErrPaths K p Tp := by rw [← Finset.mul_sum, hTreeExp]

/-! ### Section 2: Sound Case-1 Repairs of `main.tex:486` and `equ-55` -/

/-- **Single-Pair Sound Repair of `main.tex:486`:** `E[L_fa] ≤ δ' * E[L^{(Tp)}]`. -/
theorem equ53_fa_singlePair_repair {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {K Tp S M : ℕ} (hS : 0 < S) (hM : 0 < M) (p : ℕ → ℕ)
    (i₀ j₀ : Fin Tp) (hij : i₀ < j₀) (survivesTree : ι → Set Ω)
    (hSurvMeas : ∀ γ, MeasurableSet (survivesTree γ)) (H : ι → Fin Tp → Ω → Matrix (Fin S)
      (Fin M) ℂ) (hHMeas : ∀ γ t, Measurable (H γ t)) (σ₁Sq : ι → Fin Tp → ℝ)
    (hσ₁ : ∀ γ t, 0 < σ₁Sq γ t) (σSq : ι → Fin Tp → Fin Tp → ℝ) (hσ : ∀ γ, 0 < σSq γ i₀ j₀)
    {δ' : ℝ} (hδ' : δ' ∈ Ioo 0 2) (hH₀ : ∀ γ, HasLaw (fun ω ↦ (H γ i₀ ω).vec)
      (properComplexGaussianMeasure 0 ((σ₁Sq γ i₀ : ℂ) • 1)) P)
    (hH₁ : ∀ γ, HasLaw (fun ω ↦ (H γ j₀ ω).vec)
      (properComplexGaussianMeasure 0 ((σ₁Sq γ j₀ : ℂ) • 1)) P)
    (hDiff : ∀ γ, HasLaw (fun ω ↦ (H γ i₀ ω - H γ j₀ ω).vec)
      (properComplexGaussianMeasure 0 ((σSq γ i₀ j₀ : ℂ) • 1)) P)
    (hRatio : ∀ γ, max (σ₁Sq γ i₀) (σ₁Sq γ j₀) / σSq γ i₀ j₀ <
      (chiSquaredMeasure (2 * S * M)).quantile (δ' / 2) /
        (chiSquaredMeasure (2 * S * M)).quantile (1 - δ' / 4))
    (hIndep : ∀ γ, IndepSet (survivesTree γ) {ω | ‖H γ i₀ ω - H γ j₀ ω‖ ^ 2 <
      max (‖H γ i₀ ω‖ ^ 2) (‖H γ j₀ ω‖ ^ 2)} P) {Lfa : Ω → ℕ}
    (hLfa : ∀ ω, (Lfa ω : ℝ) ≤ ∑ γ : ι, (survivesTree γ ∩
      ⋂ ij : {ij : Fin Tp × Fin Tp // ij.1 < ij.2}, {ω' | ‖H γ ij.1.1 ω' - H γ ij.1.2 ω'‖ ^ 2 <
        max (‖H γ ij.1.1 ω'‖ ^ 2) (‖H γ ij.1.2 ω'‖ ^ 2)}).indicator (fun _ ↦ (1 : ℝ)) ω)
    (hLfaInt : Integrable (fun ω ↦ (Lfa ω : ℝ)) P)
    (hTreeExp : ∑ γ : ι, P.real (survivesTree γ) = expectedTreeErrPaths K p Tp) :
    ∫ ω, (Lfa ω : ℝ) ∂P ≤ δ' * expectedTreeErrPaths K p Tp := by
  let passSet (γ : ι) := survivesTree γ ∩
    ⋂ ij : {ij : Fin Tp × Fin Tp // ij.1 < ij.2}, matPairSet (H γ ij.1.1) (H γ ij.1.2)
  refine sum_passSet_integral_le p survivesTree passSet (fun γ ↦ (hSurvMeas γ).inter
    (MeasurableSet.iInter fun ij ↦ measurableSet_pairSet (hHMeas γ ij.1.1) (hHMeas γ ij.1.2)))
    hLfa hLfaInt hTreeExp fun γ ↦ ?_
  have hinter : P.real (survivesTree γ ∩ matPairSet (H γ i₀) (H γ j₀)) =
      P.real (survivesTree γ) * P.real (matPairSet (H γ i₀) (H γ j₀)) := by
    rw [Measure.real_def, (hIndep γ).measure_inter_eq_mul, ENNReal.toReal_mul]; rfl
  have hlt := equ53_invalid_path_false_alarm_lt hS hM (hσ₁ γ i₀) (hσ₁ γ j₀) (hσ γ) hδ'
    (hH₀ γ) (hH₁ γ) (hDiff γ) (hRatio γ)
  exact ((measureReal_mono (show passSet γ ⊆ survivesTree γ ∩ matPairSet (H γ i₀) (H γ j₀) from
    fun _ ⟨h1, h2⟩ ↦ ⟨h1, Set.mem_iInter.mp h2 ⟨(i₀, j₀), hij⟩⟩)).trans_eq hinter).trans
    ((mul_le_mul_of_nonneg_left hlt.le measureReal_nonneg).trans_eq (mul_comm _ _))

/-- **Single-Pair Sound Repair of `equ-55`:** `P(L_fa ≥ 1) ≤ δ' * E[L^{(Tp)}]`. -/
theorem equ55_fa_singlePair_repair {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {K Tp S M : ℕ} (hS : 0 < S) (hM : 0 < M) (p : ℕ → ℕ)
    (i₀ j₀ : Fin Tp) (hij : i₀ < j₀) (survivesTree : ι → Set Ω)
    (hSurvMeas : ∀ γ, MeasurableSet (survivesTree γ)) (H : ι → Fin Tp → Ω → Matrix (Fin S)
      (Fin M) ℂ) (hHMeas : ∀ γ t, Measurable (H γ t)) (σ₁Sq : ι → Fin Tp → ℝ)
    (hσ₁ : ∀ γ t, 0 < σ₁Sq γ t) (σSq : ι → Fin Tp → Fin Tp → ℝ) (hσ : ∀ γ, 0 < σSq γ i₀ j₀)
    {δ' : ℝ} (hδ' : δ' ∈ Ioo 0 2) (hH₀ : ∀ γ, HasLaw (fun ω ↦ (H γ i₀ ω).vec)
      (properComplexGaussianMeasure 0 ((σ₁Sq γ i₀ : ℂ) • 1)) P)
    (hH₁ : ∀ γ, HasLaw (fun ω ↦ (H γ j₀ ω).vec)
      (properComplexGaussianMeasure 0 ((σ₁Sq γ j₀ : ℂ) • 1)) P)
    (hDiff : ∀ γ, HasLaw (fun ω ↦ (H γ i₀ ω - H γ j₀ ω).vec)
      (properComplexGaussianMeasure 0 ((σSq γ i₀ j₀ : ℂ) • 1)) P)
    (hRatio : ∀ γ, max (σ₁Sq γ i₀) (σ₁Sq γ j₀) / σSq γ i₀ j₀ <
      (chiSquaredMeasure (2 * S * M)).quantile (δ' / 2) /
        (chiSquaredMeasure (2 * S * M)).quantile (1 - δ' / 4))
    (hIndep : ∀ γ, IndepSet (survivesTree γ) {ω | ‖H γ i₀ ω - H γ j₀ ω‖ ^ 2 <
      max (‖H γ i₀ ω‖ ^ 2) (‖H γ j₀ ω‖ ^ 2)} P) {Lfa : Ω → ℕ}
    (hLfa : ∀ ω, (Lfa ω : ℝ) ≤ ∑ γ : ι, (survivesTree γ ∩
      ⋂ ij : {ij : Fin Tp × Fin Tp // ij.1 < ij.2}, {ω' | ‖H γ ij.1.1 ω' - H γ ij.1.2 ω'‖ ^ 2 <
        max (‖H γ ij.1.1 ω'‖ ^ 2) (‖H γ ij.1.2 ω'‖ ^ 2)}).indicator (fun _ ↦ (1 : ℝ)) ω)
    (hLfaInt : Integrable (fun ω ↦ (Lfa ω : ℝ)) P)
    (hTreeExp : ∑ γ : ι, P.real (survivesTree γ) = expectedTreeErrPaths K p Tp) :
    P.real {ω | 1 ≤ Lfa ω} ≤ δ' * expectedTreeErrPaths K p Tp :=
  (equ55_falseAlarmProb_le_expected hLfaInt).trans (equ53_fa_singlePair_repair hS hM p i₀ j₀ hij
    survivesTree hSurvMeas H hHMeas σ₁Sq hσ₁ σSq hσ hδ' hH₀ hH₁ hDiff hRatio hIndep hLfa hLfaInt
    hTreeExp)

private theorem expected_fa_le_disjointPairs_of_pairBound {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {K Tp S M : ℕ} (p : ℕ → ℕ)
    (survivesTree : ι → Set Ω) (hSurvMeas : ∀ γ, MeasurableSet (survivesTree γ))
    [∀ γ, DecidablePred (· ∈ survivesTree γ)] (H : ι → Fin Tp → Ω → Matrix (Fin S) (Fin M) ℂ)
    (hHMeas : ∀ γ t, Measurable (H γ t)) {q : ℝ} (hPairBound : ∀ γ (k : Fin (Tp / 2)),
      P.real (matPairSet (H γ ⟨2 * k.1, by omega⟩) (H γ ⟨2 * k.1 + 1, by omega⟩)) ≤ q)
    (hTreeIndep : ∀ γ, IndepFun (fun ω ↦ decide (ω ∈ survivesTree γ)) (fun ω t ↦ H γ t ω) P)
    (hStageIndep : ∀ γ, iIndepFun (fun t : Fin Tp ↦ H γ t) P) {Lfa : Ω → ℕ}
    (hLfa : ∀ ω, (Lfa ω : ℝ) ≤ ∑ γ : ι, (survivesTree γ ∩ ⋂ ij : {ij : Fin Tp × Fin Tp //
      ij.1 < ij.2}, matPairSet (H γ ij.1.1) (H γ ij.1.2)).indicator (fun _ ↦ (1 : ℝ)) ω)
    (hLfaInt : Integrable (fun ω ↦ (Lfa ω : ℝ)) P)
    (hTreeExp : ∑ γ : ι, P.real (survivesTree γ) = expectedTreeErrPaths K p Tp) :
    ∫ ω, (Lfa ω : ℝ) ∂P ≤ q ^ (Tp / 2) * expectedTreeErrPaths K p Tp := by
  let passSet (γ : ι) := survivesTree γ ∩
    ⋂ ij : {ij : Fin Tp × Fin Tp // ij.1 < ij.2}, matPairSet (H γ ij.1.1) (H γ ij.1.2)
  refine sum_passSet_integral_le p survivesTree passSet (fun γ ↦ (hSurvMeas γ).inter
    (MeasurableSet.iInter fun ij ↦ measurableSet_pairSet (hHMeas γ ij.1.1) (hHMeas γ ij.1.2)))
    hLfa hLfaInt hTreeExp fun γ ↦ ?_
  let disjSet (k : Fin (Tp / 2)) :=
    matPairSet (H γ ⟨2 * k.1, by omega⟩) (H γ ⟨2 * k.1 + 1, by omega⟩)
  let s₂ : Set (Fin Tp → Matrix (Fin S) (Fin M) ℂ) := ⋂ k : Fin (Tp / 2),
    matPairSet (fun f ↦ f ⟨2 * k.1, by omega⟩) (fun f ↦ f ⟨2 * k.1 + 1, by omega⟩)
  have hinter := (hTreeIndep γ).measure_inter_preimage_eq_mul {true} s₂ (measurableSet_singleton _)
    (MeasurableSet.iInter fun _ ↦ measurableSet_pairSet (measurable_pi_apply _)
      (measurable_pi_apply _))
  rw [show (fun ω ↦ decide (ω ∈ survivesTree γ)) ⁻¹' {true} = survivesTree γ by ext; simp,
    show (fun ω t ↦ H γ t ω) ⁻¹' s₂ = ⋂ k : Fin (Tp / 2), disjSet k by
      ext; simp [s₂, disjSet, matPairSet]] at hinter
  have hInterDisj : P (⋂ k : Fin (Tp / 2), disjSet k) = ∏ k : Fin (Tp / 2), P (disjSet k) := by
    simpa [disjSet] using
      (disjointPairs_iIndepSet (H γ) (hHMeas γ) (hStageIndep γ)).meas_biInter Finset.univ
  have hProd : ∏ k : Fin (Tp / 2), P.real (disjSet k) ≤ q ^ (Tp / 2) :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun k _ ↦ hPairBound γ k).trans_eq
      (by rw [Finset.prod_const, Finset.card_fin])
  calc P.real (passSet γ) ≤ P.real (survivesTree γ ∩ ⋂ k : Fin (Tp / 2), disjSet k) :=
        measureReal_mono fun _ ⟨hS, hI⟩ ↦ ⟨hS, Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mp hI
          ⟨(⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩), Fin.mk_lt_mk.mpr (by omega)⟩⟩
    _ = P.real (survivesTree γ) * ∏ k : Fin (Tp / 2), P.real (disjSet k) := by
        rw [Measure.real_def, hinter, hInterDisj, ENNReal.toReal_mul, ENNReal.toReal_prod]; rfl
    _ ≤ q ^ (Tp / 2) * P.real (survivesTree γ) :=
        (mul_le_mul_of_nonneg_left hProd measureReal_nonneg).trans_eq (mul_comm _ _)

/-- **Disjoint-Pairs Sound Repair of `main.tex:486`:** `E[L_fa] ≤ (δ')^{Tp / 2} * E[L^{(Tp)}]`. -/
theorem equ53_fa_disjointPairs_repair {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {K Tp S M : ℕ} (hS : 0 < S) (hM : 0 < M) (p : ℕ → ℕ)
    (survivesTree : ι → Set Ω) (hSurvMeas : ∀ γ, MeasurableSet (survivesTree γ))
    [∀ γ, DecidablePred (· ∈ survivesTree γ)] (H : ι → Fin Tp → Ω → Matrix (Fin S) (Fin M) ℂ)
    (hHMeas : ∀ γ t, Measurable (H γ t)) (σ₁Sq : ι → Fin Tp → ℝ) (hσ₁ : ∀ γ t, 0 < σ₁Sq γ t)
    (σSq : ι → Fin Tp → Fin Tp → ℝ) (hσ : ∀ γ i j, i < j → 0 < σSq γ i j) {δ' : ℝ}
    (hδ' : δ' ∈ Ioo 0 2) (hH : ∀ γ t, HasLaw (fun ω ↦ (H γ t ω).vec)
      (properComplexGaussianMeasure 0 ((σ₁Sq γ t : ℂ) • 1)) P)
    (hDiff : ∀ γ i j, i < j → HasLaw (fun ω ↦ (H γ i ω - H γ j ω).vec)
      (properComplexGaussianMeasure 0 ((σSq γ i j : ℂ) • 1)) P)
    (hRatio : ∀ γ i j, i < j → max (σ₁Sq γ i) (σ₁Sq γ j) / σSq γ i j <
      (chiSquaredMeasure (2 * S * M)).quantile (δ' / 2) /
        (chiSquaredMeasure (2 * S * M)).quantile (1 - δ' / 4))
    (hTreeIndep : ∀ γ, IndepFun (fun ω ↦ decide (ω ∈ survivesTree γ)) (fun ω t ↦ H γ t ω) P)
    (hStageIndep : ∀ γ, iIndepFun (fun t : Fin Tp ↦ H γ t) P) {Lfa : Ω → ℕ}
    (hLfa : ∀ ω, (Lfa ω : ℝ) ≤ ∑ γ : ι, (survivesTree γ ∩
      ⋂ ij : {ij : Fin Tp × Fin Tp // ij.1 < ij.2}, {ω' | ‖H γ ij.1.1 ω' - H γ ij.1.2 ω'‖ ^ 2 <
        max (‖H γ ij.1.1 ω'‖ ^ 2) (‖H γ ij.1.2 ω'‖ ^ 2)}).indicator (fun _ ↦ (1 : ℝ)) ω)
    (hLfaInt : Integrable (fun ω ↦ (Lfa ω : ℝ)) P)
    (hTreeExp : ∑ γ : ι, P.real (survivesTree γ) = expectedTreeErrPaths K p Tp) :
    ∫ ω, (Lfa ω : ℝ) ∂P ≤ δ' ^ (Tp / 2) * expectedTreeErrPaths K p Tp :=
  expected_fa_le_disjointPairs_of_pairBound p survivesTree hSurvMeas H hHMeas
    (fun γ k ↦ (equ53_invalid_path_false_alarm_lt hS hM (hσ₁ γ ⟨2 * k.1, by omega⟩)
      (hσ₁ γ ⟨2 * k.1 + 1, by omega⟩) (hσ γ _ _ (Fin.mk_lt_mk.mpr (by omega))) hδ' (hH γ _)
      (hH γ _) (hDiff γ _ _ (Fin.mk_lt_mk.mpr (by omega)))
      (hRatio γ _ _ (Fin.mk_lt_mk.mpr (by omega)))).le)
    hTreeIndep hStageIndep hLfa hLfaInt hTreeExp

/-- **Disjoint-Pairs Sound Repair of `equ-55`:** `P(L_fa ≥ 1) ≤ (δ')^{Tp / 2} * E[L^{(Tp)}]`. -/
theorem equ55_fa_disjointPairs_repair {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {K Tp S M : ℕ} (hS : 0 < S) (hM : 0 < M) (p : ℕ → ℕ)
    (survivesTree : ι → Set Ω) (hSurvMeas : ∀ γ, MeasurableSet (survivesTree γ))
    [∀ γ, DecidablePred (· ∈ survivesTree γ)] (H : ι → Fin Tp → Ω → Matrix (Fin S) (Fin M) ℂ)
    (hHMeas : ∀ γ t, Measurable (H γ t)) (σ₁Sq : ι → Fin Tp → ℝ) (hσ₁ : ∀ γ t, 0 < σ₁Sq γ t)
    (σSq : ι → Fin Tp → Fin Tp → ℝ) (hσ : ∀ γ i j, i < j → 0 < σSq γ i j) {δ' : ℝ}
    (hδ' : δ' ∈ Ioo 0 2) (hH : ∀ γ t, HasLaw (fun ω ↦ (H γ t ω).vec)
      (properComplexGaussianMeasure 0 ((σ₁Sq γ t : ℂ) • 1)) P)
    (hDiff : ∀ γ i j, i < j → HasLaw (fun ω ↦ (H γ i ω - H γ j ω).vec)
      (properComplexGaussianMeasure 0 ((σSq γ i j : ℂ) • 1)) P)
    (hRatio : ∀ γ i j, i < j → max (σ₁Sq γ i) (σ₁Sq γ j) / σSq γ i j <
      (chiSquaredMeasure (2 * S * M)).quantile (δ' / 2) /
        (chiSquaredMeasure (2 * S * M)).quantile (1 - δ' / 4))
    (hTreeIndep : ∀ γ, IndepFun (fun ω ↦ decide (ω ∈ survivesTree γ)) (fun ω t ↦ H γ t ω) P)
    (hStageIndep : ∀ γ, iIndepFun (fun t : Fin Tp ↦ H γ t) P) {Lfa : Ω → ℕ}
    (hLfa : ∀ ω, (Lfa ω : ℝ) ≤ ∑ γ : ι, (survivesTree γ ∩
      ⋂ ij : {ij : Fin Tp × Fin Tp // ij.1 < ij.2}, {ω' | ‖H γ ij.1.1 ω' - H γ ij.1.2 ω'‖ ^ 2 <
        max (‖H γ ij.1.1 ω'‖ ^ 2) (‖H γ ij.1.2 ω'‖ ^ 2)}).indicator (fun _ ↦ (1 : ℝ)) ω)
    (hLfaInt : Integrable (fun ω ↦ (Lfa ω : ℝ)) P)
    (hTreeExp : ∑ γ : ι, P.real (survivesTree γ) = expectedTreeErrPaths K p Tp) :
    P.real {ω | 1 ≤ Lfa ω} ≤ δ' ^ (Tp / 2) * expectedTreeErrPaths K p Tp :=
  (equ55_falseAlarmProb_le_expected hLfaInt).trans (equ53_fa_disjointPairs_repair hS hM p
    survivesTree hSurvMeas H hHMeas σ₁Sq hσ₁ σSq hσ hδ' hH hDiff hRatio hTreeIndep hStageIndep
    hLfa hLfaInt hTreeExp)

/-! ### Section 3: Case-1 Disproofs of `main.tex:486` -/

/-- **Case-1 Disproof at `Tp = 2`:** strict inequality in Eq. (53) forces
`E[L_fa] < expectedFaAfterGbCr2 K p 2 δ'` whenever `0 < E[L^{(2)}]`. -/
theorem erratum_l486_tp2_strict_lt {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {K S M : ℕ} (hS : 0 < S) (hM : 0 < M) (p : ℕ → ℕ)
    (survivesTree : ι → Set Ω) (hSurvMeas : ∀ γ, MeasurableSet (survivesTree γ))
    (H : ι → Fin 2 → Ω → Matrix (Fin S) (Fin M) ℂ) (hHMeas : ∀ γ t, Measurable (H γ t))
    (σ₁Sq : ι → Fin 2 → ℝ) (hσ₁ : ∀ γ t, 0 < σ₁Sq γ t) (σSq : ι → Fin 2 → Fin 2 → ℝ)
    (hσ : ∀ γ, 0 < σSq γ 0 1) {δ' : ℝ} (hδ' : δ' ∈ Ioo 0 2)
    (hH₀ : ∀ γ, HasLaw (fun ω ↦ (H γ 0 ω).vec)
      (properComplexGaussianMeasure 0 ((σ₁Sq γ 0 : ℂ) • 1)) P)
    (hH₁ : ∀ γ, HasLaw (fun ω ↦ (H γ 1 ω).vec)
      (properComplexGaussianMeasure 0 ((σ₁Sq γ 1 : ℂ) • 1)) P)
    (hDiff : ∀ γ, HasLaw (fun ω ↦ (H γ 0 ω - H γ 1 ω).vec)
      (properComplexGaussianMeasure 0 ((σSq γ 0 1 : ℂ) • 1)) P)
    (hRatio : ∀ γ, max (σ₁Sq γ 0) (σ₁Sq γ 1) / σSq γ 0 1 <
      (chiSquaredMeasure (2 * S * M)).quantile (δ' / 2) /
        (chiSquaredMeasure (2 * S * M)).quantile (1 - δ' / 4))
    (hIndep : ∀ γ, IndepSet (survivesTree γ)
      {ω | ‖H γ 0 ω - H γ 1 ω‖ ^ 2 < max (‖H γ 0 ω‖ ^ 2) (‖H γ 1 ω‖ ^ 2)} P) {Lfa : Ω → ℕ}
    (hLfa : ∀ ω, (Lfa ω : ℝ) ≤ ∑ γ : ι, (survivesTree γ ∩
      ⋂ ij : {ij : Fin 2 × Fin 2 // ij.1 < ij.2}, {ω' | ‖H γ ij.1.1 ω' - H γ ij.1.2 ω'‖ ^ 2 <
        max (‖H γ ij.1.1 ω'‖ ^ 2) (‖H γ ij.1.2 ω'‖ ^ 2)}).indicator (fun _ ↦ (1 : ℝ)) ω)
    (hLfaInt : Integrable (fun ω ↦ (Lfa ω : ℝ)) P)
    (hTreeExp : ∑ γ : ι, P.real (survivesTree γ) = expectedTreeErrPaths K p 2)
    (hPos : 0 < expectedTreeErrPaths K p 2) :
    ∫ ω, (Lfa ω : ℝ) ∂P < expectedFaAfterGbCr2 K p 2 δ' := by
  let passSet (γ : ι) := survivesTree γ ∩
    ⋂ ij : {ij : Fin 2 × Fin 2 // ij.1 < ij.2}, matPairSet (H γ ij.1.1) (H γ ij.1.2)
  have hPassMeas (γ) : MeasurableSet (passSet γ) := (hSurvMeas γ).inter
    (MeasurableSet.iInter fun ij ↦ measurableSet_pairSet (hHMeas γ ij.1.1) (hHMeas γ ij.1.2))
  have hPassLe (γ) : P.real (passSet γ) ≤
      P.real (survivesTree γ) * P.real (matPairSet (H γ 0) (H γ 1)) := by
    have hinter : P.real (survivesTree γ ∩ matPairSet (H γ 0) (H γ 1)) =
        P.real (survivesTree γ) * P.real (matPairSet (H γ 0) (H γ 1)) := by
      rw [Measure.real_def, (hIndep γ).measure_inter_eq_mul, ENNReal.toReal_mul]; rfl
    exact hinter ▸ measureReal_mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, Set.mem_iInter.mp h2 ⟨(0, 1), by decide⟩⟩
  have hPairLt (γ) := equ53_invalid_path_false_alarm_lt hS hM (hσ₁ γ 0) (hσ₁ γ 1) (hσ γ) hδ'
    (hH₀ γ) (hH₁ γ) (hDiff γ) (hRatio γ)
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : ι, 0 < P.real (survivesTree γ₀) := by
    by_contra h; push Not at h
    linarith [Finset.sum_eq_zero fun γ (_ : γ ∈ Finset.univ) ↦ le_antisymm (h γ) measureReal_nonneg]
  have hint (γ) : Integrable ((passSet γ).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hPassMeas γ)
  calc ∫ ω, (Lfa ω : ℝ) ∂P ≤ ∑ γ : ι, P.real (passSet γ) := by
        refine (integral_mono hLfaInt (integrable_finsetSum _ fun γ _ ↦ hint γ) hLfa).trans_eq ?_
        rw [integral_finsetSum _ fun γ _ ↦ hint γ]
        exact Finset.sum_congr rfl fun γ _ ↦ integral_indicator_one (hPassMeas γ)
    _ < ∑ γ : ι, δ' * P.real (survivesTree γ) := Finset.sum_lt_sum (fun γ _ ↦ (hPassLe γ).trans
        ((mul_le_mul_of_nonneg_left (hPairLt γ).le measureReal_nonneg).trans_eq (mul_comm _ _)))
        ⟨γ₀, Finset.mem_univ _, (hPassLe γ₀).trans_lt
          ((mul_lt_mul_of_pos_left (hPairLt γ₀) hγ₀).trans_eq (mul_comm _ _))⟩
    _ = expectedFaAfterGbCr2 K p 2 δ' := by
        rw [← Finset.mul_sum, hTreeExp, expectedFaAfterGbCr2_def,
          show (2 : ℕ).choose 2 = 1 by decide, pow_one]

/-! #### 3A. Canonical Independent-Stage Proper Complex Gaussian Channel (`S = 128, M = 1`) -/

/-- Sample space for one stage of a `128 × 1` standard proper complex Gaussian vector. -/
abbrev StageChannelVec : Type := Fin 128 ⊕ Fin 128 → ℝ

/-- Standard product Gaussian measure `N(0, 1)^{⊗ 256}` on `StageChannelVec`. -/
def stageChannelMeasure : Measure StageChannelVec :=
  Measure.pi fun _ : Fin 128 ⊕ Fin 128 ↦ gaussianReal 0 1

theorem stageChannelMeasure_def :
    stageChannelMeasure = Measure.pi fun _ : Fin 128 ⊕ Fin 128 ↦ gaussianReal 0 1 := by rfl

instance instIsProbabilityMeasureStageChannelMeasure :
    IsProbabilityMeasure stageChannelMeasure := by rw [stageChannelMeasure_def]; infer_instance

/-- Canonical product sample space for `Tp` independent `128 × 1` complex channel stages. -/
abbrev IidStageChannelSpace (Tp : ℕ) : Type := Fin Tp → StageChannelVec

/-- Independent product probability measure across `Tp` stages on `IidStageChannelSpace Tp`. -/
def iidStageChannelMeasure (Tp : ℕ) : Measure (IidStageChannelSpace Tp) :=
  Measure.pi fun _ : Fin Tp ↦ stageChannelMeasure

theorem iidStageChannelMeasure_def (Tp : ℕ) :
    iidStageChannelMeasure Tp = Measure.pi fun _ : Fin Tp ↦ stageChannelMeasure := by rfl

instance instIsProbabilityMeasureIidStageChannelMeasure (Tp : ℕ) :
    IsProbabilityMeasure (iidStageChannelMeasure Tp) := by
  rw [iidStageChannelMeasure_def]; infer_instance

/-- Canonical `128 × 1` complex Gaussian channel matrix `H_t` at stage `t : Fin Tp`. -/
def iidStageChannel {Tp : ℕ} (t : Fin Tp) (ω : IidStageChannelSpace Tp) :
    Matrix (Fin 128) (Fin 1) ℂ :=
  Matrix.of fun s _ ↦ (complexToRealEuclidean (Fin 128)).symm (√(1 / 2 : ℝ) • WithLp.toLp 2 (ω t)) s

theorem iidStageChannel_def {Tp : ℕ} (t : Fin Tp) (ω : IidStageChannelSpace Tp) :
    iidStageChannel t ω = Matrix.of fun s _ ↦
      (complexToRealEuclidean (Fin 128)).symm (√(1 / 2 : ℝ) • WithLp.toLp 2 (ω t)) s := by rfl

@[simp, grind =]
theorem iidStageChannel_apply {Tp : ℕ} (t : Fin Tp) (ω : IidStageChannelSpace Tp)
    (s : Fin 128) (m : Fin 1) : iidStageChannel t ω s m =
      ((√(1 / 2 : ℝ) * ω t (Sum.inl s) : ℝ) : ℂ) +
        ((√(1 / 2 : ℝ) * ω t (Sum.inr s) : ℝ) : ℂ) * Complex.I := by
  rw [iidStageChannel_def, Matrix.of_apply, complexToRealEuclidean_symm_apply]; rfl

theorem iidStageChannel_measurable {Tp : ℕ} (t : Fin Tp) :
    Measurable (iidStageChannel t : IidStageChannelSpace Tp → Matrix (Fin 128) (Fin 1) ℂ) :=
  measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun _ ↦ Continuous.measurable <|
    (continuous_apply s).comp ((complexToRealEuclidean (Fin 128)).symm.continuous.comp
      (((PiLp.continuous_toLp 2 (fun _ ↦ ℝ)).comp (continuous_apply t)).const_smul √(1 / 2 : ℝ)))

private theorem hasLaw_stageChannelToComplex :
    HasLaw (fun x : StageChannelVec ↦
      (complexToRealEuclidean (Fin 128)).symm (√(1 / 2 : ℝ) • WithLp.toLp 2 x))
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin 128) (Fin 128) ℂ)) stageChannelMeasure := by
  have h1 : HasLaw (WithLp.toLp 2 : StageChannelVec → EuclideanSpace ℝ (Fin 128 ⊕ Fin 128))
      (stdGaussian _) stageChannelMeasure := ⟨(PiLp.continuous_toLp 2 _).measurable.aemeasurable,
        by rw [stageChannelMeasure_def, map_pi_eq_stdGaussian]⟩
  have h2 : HasLaw (fun x : EuclideanSpace ℝ (Fin 128 ⊕ Fin 128) ↦ √(1 / 2 : ℝ) • x)
      (multivariateGaussian 0 ((1 / 2 : ℝ) • 1)) (stdGaussian _) := ⟨by fun_prop, by
    simpa [multivariateGaussian_zero_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 128 ⊕ Fin 128))
        (Matrix.PosSemidef.one (n := Fin 128 ⊕ Fin 128) (R := ℝ)) 0 √(1 / 2 : ℝ)⟩
  have hcov : complexGaussianRealCovariance (1 : Matrix (Fin 128) (Fin 128) ℂ) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 128 ⊕ Fin 128) (Fin 128 ⊕ Fin 128) ℝ) := by
    ext a b; rcases a with i | i <;> rcases b with j | j <;> by_cases hij : i = j <;> simp [hij]
  exact (HasLaw.mk (complexToRealEuclidean (Fin 128)).symm.continuous.measurable.aemeasurable
    (by rw [properComplexGaussianMeasure_def, map_zero, hcov])).fun_comp (h2.fun_comp h1)

theorem hasLaw_iidStageChannel {Tp : ℕ} (t : Fin Tp) : HasLaw (fun ω ↦ (iidStageChannel t ω).vec)
    (properComplexGaussianMeasure 0 ((1 : ℂ) • 1)) (iidStageChannelMeasure Tp) := by
  have hev : MeasurePreserving (Function.eval t) (iidStageChannelMeasure Tp) stageChannelMeasure :=
    by rw [iidStageChannelMeasure_def]; exact measurePreserving_eval _ _
  have hsub := (hasLaw_stageChannelToComplex.comp hev.hasLaw).comp_properComplexGaussianMeasure
    Matrix.PosSemidef.one (Prod.snd : Fin 1 × Fin 128 → Fin 128)
  have hmat : (1 : Matrix (Fin 128) (Fin 128) ℂ).submatrix Prod.snd Prod.snd =
      ((1 : ℂ) • 1 : Matrix (Fin 1 × Fin 128) (Fin 1 × Fin 128) ℂ) := by
    ext ⟨m₁, s₁⟩ ⟨m₂, s₂⟩; obtain rfl : m₁ = 0 := Subsingleton.elim _ _
    obtain rfl : m₂ = 0 := Subsingleton.elim _ _; by_cases h : s₁ = s₂ <;> simp [h]
  rw [hmat] at hsub; exact hsub.congr (Filter.Eventually.of_forall fun ω ↦ by ext ⟨m, s⟩; rfl)

theorem hasLaw_iidStageChannel_diff {Tp : ℕ} {i j : Fin Tp} (hij : i ≠ j) :
    HasLaw (fun ω ↦ (iidStageChannel i ω - iidStageChannel j ω).vec)
      (properComplexGaussianMeasure 0 ((2 : ℂ) • 1)) (iidStageChannelMeasure Tp) := by
  have hPi : iIndepFun (fun (t : Fin Tp) (ω : IidStageChannelSpace Tp) ↦ ω t)
      (iidStageChannelMeasure Tp) := by
    rw [iidStageChannelMeasure_def]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  let toVec (x : StageChannelVec) : Fin 1 × Fin 128 → ℂ := (Matrix.of fun s (_ : Fin 1) ↦
    (complexToRealEuclidean (Fin 128)).symm (√(1 / 2 : ℝ) • WithLp.toLp 2 x) s).vec
  have htoVec : Measurable toVec := measurable_pi_iff.mpr fun ⟨_, s⟩ ↦ Continuous.measurable <|
    (continuous_apply s).comp ((complexToRealEuclidean (Fin 128)).symm.continuous.comp
      ((PiLp.continuous_toLp 2 (fun _ ↦ ℝ)).const_smul √(1 / 2 : ℝ)))
  let C₁ : Matrix (Fin 1 × Fin 128) (Fin 1 × Fin 128) ℂ := (1 : ℂ) • 1
  have hrot : (properComplexGaussianMeasure 0 C₁).map (fun z ↦ -z) =
      properComplexGaussianMeasure 0 C₁ := by
    simpa [neg_one_smul] using
      properComplexGaussianMeasure_centered_rotation C₁ (u := (-1 : ℂ)) (by simp)
  have hSum := ((hPi.indepFun hij).comp htoVec htoVec.neg).hasLaw_fun_add (hasLaw_iidStageChannel i)
    ((HasLaw.mk measurable_neg.aemeasurable hrot).fun_comp (hasLaw_iidStageChannel j))
  have hC : (complexGaussianRealCovariance C₁).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C₁).mpr <|
      by simpa [C₁] using Matrix.PosSemidef.one
  have hconv : properComplexGaussianMeasure 0 C₁ ∗ properComplexGaussianMeasure 0 C₁ =
      properComplexGaussianMeasure 0 (C₁ + C₁) := by
    let L := (complexToRealEuclidean (Fin 1 × Fin 128)).symm.toContinuousLinearMap
    have hcov : complexGaussianRealCovariance C₁ + complexGaussianRealCovariance C₁ =
        complexGaussianRealCovariance (C₁ + C₁) := by
      ext a b; rcases a with x | x <;> rcases b with y | y <;>
        simp [complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inl_inr,
          complexGaussianRealCovariance_inr_inl, complexGaussianRealCovariance_inr_inr]
    simp only [properComplexGaussianMeasure_def, map_zero]
    change Measure.map (⇑L) _ ∗ Measure.map (⇑L) _ = Measure.map (⇑L) _
    rw [← Measure.map_conv_continuousLinearMap L,
      multivariateGaussian_conv_multivariateGaussian _ _ hC hC, add_zero, hcov]
  rw [show ((1 : ℂ) • 1 : Matrix (Fin 1 × Fin 128) (Fin 1 × Fin 128) ℂ) = C₁ from rfl, hconv,
    show C₁ + C₁ = (2 : ℂ) • 1 by simp [C₁, two_smul]] at hSum
  exact hSum.congr (Filter.Eventually.of_forall fun ω ↦ by
    ext ⟨m, s⟩; simp [Matrix.vec, sub_eq_add_neg])

private theorem chiSquared256_chebyshev_le {c : ℝ} (hc : 0 < c) :
    (chiSquaredMeasure 256).real {x | c ≤ |x - 256|} ≤ 512 / c ^ 2 := by
  have := isProbabilityMeasure_chiSquaredMeasure (k := 256) (by norm_num)
  have hvar := variance_id_chiSquaredMeasure (k := 256) (by norm_num)
  have hc := meas_ge_le_variance_div_sq
    (memLp_two_of_variance_ne_zero measurable_id.aestronglyMeasurable (by rw [hvar]; norm_num)) hc
  simp only [id_eq, integral_id_chiSquaredMeasure (k := 256) (by norm_num), hvar] at hc
  norm_num at hc; rw [Measure.real_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hc

/-- Eq. (53) holds for `S = 128, M = 1, σ₁² = σ₂² = 1, σ² = 2, δ' = 4 / 5`. -/
theorem equ53_witness_ratio_128 : max (1 : ℝ) 1 / 2 <
    (chiSquaredMeasure (2 * (128 : ℕ) * (1 : ℕ))).quantile ((4 / 5 : ℝ) / 2) /
      (chiSquaredMeasure (2 * (128 : ℕ) * (1 : ℕ))).quantile (1 - (4 / 5 : ℝ) / 4) := by
  rw [show (2 * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) = 256 by norm_num,
    show (4 / 5 : ℝ) / 2 = 2 / 5 by norm_num, show (1 : ℝ) - (4 / 5 : ℝ) / 4 = 4 / 5 by norm_num]
  have := isProbabilityMeasure_chiSquaredMeasure (k := 256) (by norm_num)
  have hq_lo : 192 < (chiSquaredMeasure 256).quantile (2 / 5) := by
    rw [Measure.lt_quantile_iff _ (by norm_num) (by norm_num), cdf_eq_real]
    have hle := (measureReal_mono (show Iic (192 : ℝ) ⊆ {x | 64 ≤ |x - 256|} by
      intro x hx; rw [Set.mem_Iic] at hx; rw [Set.mem_ofPred_eq, abs_of_nonpos (by linarith)]
      linarith)).trans (chiSquared256_chebyshev_le (by norm_num : (0 : ℝ) < 64))
    linarith
  have hq_hi : (chiSquaredMeasure 256).quantile (4 / 5) ≤ 320 := by
    rw [Measure.quantile_le_iff _ (by norm_num) (by norm_num), cdf_eq_real]
    have hle := (measureReal_mono (show Ioi (320 : ℝ) ⊆ {x | 64 ≤ |x - 256|} by
      intro x hx; rw [Set.mem_Ioi] at hx; rw [Set.mem_ofPred_eq, abs_of_nonneg (by linarith)]
      linarith)).trans (chiSquared256_chebyshev_le (by norm_num : (0 : ℝ) < 64))
    rw [show Ioi (320 : ℝ) = (Iic 320)ᶜ by ext; simp, measureReal_compl measurableSet_Iic,
      probReal_univ] at hle; linarith
  have hq_pos : 0 < (chiSquaredMeasure 256).quantile (4 / 5) := lt_of_lt_of_le (by norm_num)
    (hq_lo.le.trans (Measure.monotoneOn_quantile _ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num)))
  rw [max_self, div_lt_div_iff₀ (by norm_num) hq_pos]; nlinarith

/-- Every distinct pair `(i, j)` on `IidStageChannelSpace Tp` satisfies `P(E_{ij}) ≤ 3 / 16`. -/
theorem iidStagePairProb_le_three_sixteenths {Tp : ℕ} {i j : Fin Tp} (hij : i ≠ j) :
    (iidStageChannelMeasure Tp).real {ω | ‖iidStageChannel i ω - iidStageChannel j ω‖ ^ 2 <
      max (‖iidStageChannel i ω‖ ^ 2) (‖iidStageChannel j ω‖ ^ 2)} ≤ 3 / 16 := by
  let P := iidStageChannelMeasure Tp
  have := isProbabilityMeasure_chiSquaredMeasure (k := 256) (by norm_num)
  have hsub : matPairSet (iidStageChannel (Tp := Tp) i) (iidStageChannel j) ⊆
      {ω | ‖iidStageChannel i ω - iidStageChannel j ω‖ ^ 2 < 192} ∪
        ({ω | 192 ≤ ‖iidStageChannel i ω‖ ^ 2} ∪ {ω | 192 ≤ ‖iidStageChannel j ω‖ ^ 2}) := by
    intro ω hω; rcases lt_or_ge (‖iidStageChannel i ω - iidStageChannel j ω‖ ^ 2) 192 with h | h
    · exact Or.inl h
    · exact Or.inr ((lt_max_iff.mp (h.trans_lt hω)).imp le_of_lt le_of_lt)
  have hnorm (t : Fin Tp) : P.real {ω | 192 ≤ ‖iidStageChannel t ω‖ ^ 2} ≤ 1 / 32 := by
    rw [show {ω : IidStageChannelSpace Tp | 192 ≤ ‖iidStageChannel t ω‖ ^ 2} =
        {ω | ‖iidStageChannel t ω‖ ^ 2 < 192}ᶜ by ext; simp,
      measureReal_compl (measurableSet_lt (measurable_frobenius_norm_sq
        (iidStageChannel_measurable t)) measurable_const), probReal_univ,
      measureReal_frobenius_norm_sq_lt (by decide) zero_lt_one one_pos (hasLaw_iidStageChannel t)
        192, show (2 * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) = 256 by norm_num,
      show 2 * (192 : ℝ) / 1 = 384 by norm_num, ← Measure.measureReal_Ioi_eq_one_sub_cdf]
    exact (measureReal_mono (show Ioi (384 : ℝ) ⊆ {x | 128 ≤ |x - 256|} by
      intro x hx; rw [Set.mem_Ioi] at hx; rw [Set.mem_ofPred_eq, abs_of_nonneg (by linarith)]
      linarith)).trans ((chiSquared256_chebyshev_le (by norm_num : (0 : ℝ) < 128)).trans_eq
        (by norm_num))
  have hdiff : P.real {ω | ‖iidStageChannel i ω - iidStageChannel j ω‖ ^ 2 < 192} ≤ 1 / 8 := by
    rw [measureReal_frobenius_norm_sq_lt (by decide) zero_lt_one (by norm_num : (0 : ℝ) < 2)
      (hasLaw_iidStageChannel_diff hij) 192,
      show (2 * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) = 256 by norm_num,
      show 2 * (192 : ℝ) / 2 = 192 by norm_num, cdf_eq_real]
    exact (measureReal_mono (show Iic (192 : ℝ) ⊆ {x | 64 ≤ |x - 256|} by
      intro x hx; rw [Set.mem_Iic] at hx; rw [Set.mem_ofPred_eq, abs_of_nonpos (by linarith)]
      linarith)).trans ((chiSquared256_chebyshev_le (by norm_num : (0 : ℝ) < 64)).trans_eq
        (by norm_num))
  have hU := (measureReal_mono hsub).trans ((measureReal_union_le (μ := P) _ _).trans
    (add_le_add le_rfl (measureReal_union_le (μ := P) _ _)))
  linarith [hdiff, hnorm i, hnorm j]

private def stagePairPred (x y : StageChannelVec) : Prop :=
  ∑ r : Fin 128 ⊕ Fin 128, (x r - y r) ^ 2 < max (∑ r, x r ^ 2) (∑ r, y r ^ 2)

private theorem norm_sq_iidStageChannel {Tp : ℕ} (t : Fin Tp) (ω : IidStageChannelSpace Tp) :
    ‖iidStageChannel t ω‖ ^ 2 = (1 / 2 : ℝ) * ∑ r : Fin 128 ⊕ Fin 128, ω t r ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Fin.sum_univ_one, iidStageChannel_apply, Complex.normSq_add_mul_I,
    Fintype.sum_sum_type, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring

private theorem iidStageChannel_pair_iff {Tp : ℕ} (i j : Fin Tp) (ω : IidStageChannelSpace Tp) :
    ω ∈ matPairSet (iidStageChannel i) (iidStageChannel j) ↔ stagePairPred (ω i) (ω j) := by
  have hsub : ‖iidStageChannel i ω - iidStageChannel j ω‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ r : Fin 128 ⊕ Fin 128, (ω i r - ω j r) ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp only [Fin.sum_univ_one, Matrix.sub_apply, iidStageChannel_apply, Fintype.sum_sum_type,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, zero_add, add_zero, mul_one, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [← mul_sub, ← mul_sub, ← sq, ← sq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  change (‖iidStageChannel i ω - iidStageChannel j ω‖ ^ 2 <
    max (‖iidStageChannel i ω‖ ^ 2) (‖iidStageChannel j ω‖ ^ 2)) ↔ _
  rw [hsub, norm_sq_iidStageChannel, norm_sq_iidStageChannel]
  simp only [stagePairPred, lt_max_iff]
  exact ⟨Or.imp (by intros; linarith) (by intros; linarith),
    Or.imp (by intros; linarith) (by intros; linarith)⟩

private theorem measurableSet_stagePairPredSet :
    MeasurableSet {p : StageChannelVec × StageChannelVec | stagePairPred p.1 p.2} :=
  measurableSet_lt (Finset.measurable_sum _ fun r _ ↦ (((measurable_pi_apply r).comp
    measurable_fst).sub ((measurable_pi_apply r).comp measurable_snd)).pow_const 2)
    ((Finset.measurable_sum _ fun r _ ↦ ((measurable_pi_apply r).comp measurable_fst).pow_const 2
      ).max (Finset.measurable_sum _ fun r _ ↦
        ((measurable_pi_apply r).comp measurable_snd).pow_const 2))

private abbrev eraseInl0 : Finset (Fin 128 ⊕ Fin 128) := Finset.univ.erase (Sum.inl 0)

private theorem card_erase_inl_zero : eraseInl0.card = 255 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin]

private theorem stageChannelMeasure_real_pi (s : Fin 128 ⊕ Fin 128 → Set ℝ) :
    stageChannelMeasure.real (Set.pi Set.univ s) = ∏ r, (gaussianReal 0 1).real (s r) := by
  rw [Measure.real_def, stageChannelMeasure_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [← Measure.real_def]

private theorem inv_sqrt_two_pi_ge : (1 / 3 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := by
  rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]
  exact (Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 3 ^ 2)).trans_eq
    (Real.sqrt_sq (by norm_num))

private theorem gaussianReal_Icc_ge {a b c : ℝ} (hab : a ≤ b)
    (hle : ∀ x ∈ Icc a b, c ≤ gaussianPDFReal 0 1 x) :
    c * (b - a) ≤ (gaussianReal 0 1).real (Icc a b) := by
  have hm := setIntegral_mono_on
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hle
  have hc : ∫ _ in Icc a b, c ∂MeasureTheory.volume = c * (b - a) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_comm]
  rw [Measure.real_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Icc a b),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)]; linarith

private theorem gaussianReal_Icc_quarter {a b : ℝ} (h : a ≤ b ∧ -1 / 2 ≤ a ∧ b ≤ 1 / 2) :
    (1 / 4 : ℝ) * (b - a) ≤ (gaussianReal 0 1).real (Icc a b) :=
  gaussianReal_Icc_ge h.1 fun x hx ↦ by
    rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
    have hexp : (7 / 8 : ℝ) ≤ Real.exp (-x ^ 2 / 2) := by
      have := Real.add_one_le_exp (-x ^ 2 / 2); nlinarith [hx.1, hx.2, h.2.1, h.2.2]
    linarith [mul_le_mul inv_sqrt_two_pi_ge hexp (by norm_num) (by positivity)]

/-- **Failure of Pairwise Independence (`main.tex:486`):** for `3 ≤ Tp`, the pairwise GB-CR²
pass events `E_{01}` and `E_{02}` on `IidStageChannelSpace Tp` are NOT independent. -/
theorem iidStagePair_not_indep {Tp : ℕ} (hTp : 3 ≤ Tp) :
    ¬ IndepSet
      {ω : IidStageChannelSpace Tp |
        ‖iidStageChannel ⟨0, by omega⟩ ω - iidStageChannel ⟨1, by omega⟩ ω‖ ^ 2 <
          max (‖iidStageChannel ⟨0, by omega⟩ ω‖ ^ 2) (‖iidStageChannel ⟨1, by omega⟩ ω‖ ^ 2)}
      {ω : IidStageChannelSpace Tp |
        ‖iidStageChannel ⟨0, by omega⟩ ω - iidStageChannel ⟨2, by omega⟩ ω‖ ^ 2 <
          max (‖iidStageChannel ⟨0, by omega⟩ ω‖ ^ 2) (‖iidStageChannel ⟨2, by omega⟩ ω‖ ^ 2)}
      (iidStageChannelMeasure Tp) := by
  let P := iidStageChannelMeasure Tp; let P₀ := stageChannelMeasure
  let i₀ : Fin Tp := ⟨0, by omega⟩; let i₁ : Fin Tp := ⟨1, by omega⟩
  let i₂ : Fin Tp := ⟨2, by omega⟩
  let E (k : Fin Tp) := matPairSet (iidStageChannel (Tp := Tp) i₀) (iidStageChannel k)
  let S : Set (StageChannelVec × StageChannelVec) := {p | stagePairPred p.1 p.2}
  let T : Set (StageChannelVec × (StageChannelVec × StageChannelVec)) :=
    {p | stagePairPred p.1 p.2.1 ∧ stagePairPred p.1 p.2.2}
  have hSmeas : MeasurableSet S := measurableSet_stagePairPredSet
  have hTmeas : MeasurableSet T := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    hSmeas).inter (measurable_fst.prodMk (measurable_snd.comp measurable_snd) hSmeas)
  have hPi : iIndepFun (fun (t : Fin Tp) (ω : IidStageChannelSpace Tp) ↦ ω t) P := by
    rw [show P = Measure.pi fun _ : Fin Tp ↦ P₀ from rfl]
    exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hev (t : Fin Tp) : HasLaw (fun ω ↦ ω t) P₀ P := by
    rw [show P = Measure.pi fun _ : Fin Tp ↦ P₀ from rfl]
    exact (measurePreserving_eval (fun _ : Fin Tp ↦ P₀) t).hasLaw
  have hLaw3 : HasLaw (fun ω : IidStageChannelSpace Tp ↦ (ω i₀, (ω i₁, ω i₂)))
      (P₀.prod (P₀.prod P₀)) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hev i₀) ((indepFun_iff_hasLaw_prodMk_prod (hev i₁)
      (hev i₂)).mp (hPi.indepFun (by simp [i₁, i₂])))).mp
      ((hPi.indepFun_finset {i₀} {i₁, i₂} (by simp [Finset.disjoint_singleton_left, i₀, i₁, i₂])
        fun _ ↦ measurable_pi_apply _).comp
        (measurable_pi_apply (⟨i₀, by simp⟩ : ({i₀} : Finset (Fin Tp))))
        ((measurable_pi_apply (⟨i₁, by simp⟩ : ({i₁, i₂} : Finset (Fin Tp)))).prodMk
          (measurable_pi_apply (⟨i₂, by simp⟩ : ({i₁, i₂} : Finset (Fin Tp))))))
  let g (x : StageChannelVec) : ℝ := ∫ y, S.indicator (fun _ ↦ (1 : ℝ)) (x, y) ∂P₀
  have hSindInt : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) (P₀.prod P₀) :=
    (integrable_const (1 : ℝ)).indicator hSmeas
  have hE_eq (k : Fin Tp) (hk : i₀ ≠ k) : P.real (E k) = ∫ x, g x ∂P₀ := by
    have hLaw := (indepFun_iff_hasLaw_prodMk_prod (hev i₀) (hev k)).mp (hPi.indepFun hk)
    rw [show E k = (fun ω ↦ (ω i₀, ω k)) ⁻¹' S by ext ω; exact iidStageChannel_pair_iff i₀ k ω,
      Measure.real_def, ← Measure.map_apply (by fun_prop) hSmeas, hLaw.map_eq, ← Measure.real_def,
      ← integral_indicator_one hSmeas]; exact integral_prod _ hSindInt
  have hTindInt : Integrable (T.indicator (fun _ ↦ (1 : ℝ))) (P₀.prod (P₀.prod P₀)) :=
    (integrable_const (1 : ℝ)).indicator hTmeas
  have hT_eq : (fun x : StageChannelVec ↦ ∫ yz : StageChannelVec × StageChannelVec,
      T.indicator (fun _ ↦ (1 : ℝ)) (x, yz) ∂(P₀.prod P₀)) = fun x ↦ g x ^ 2 := by
    ext x
    rw [show (fun yz : StageChannelVec × StageChannelVec ↦
        T.indicator (fun _ ↦ (1 : ℝ)) (x, yz)) = fun yz ↦
        S.indicator (fun _ ↦ (1 : ℝ)) (x, yz.1) * S.indicator (fun _ ↦ (1 : ℝ)) (x, yz.2) by
      ext ⟨y, z⟩; by_cases hy : stagePairPred x y <;> by_cases hz : stagePairPred x z <;>
        simp [T, S, Set.indicator_of_mem, Set.indicator_of_notMem, hy, hz],
      integral_prod_mul (f := fun y ↦ S.indicator (fun _ ↦ (1 : ℝ)) (x, y))
        (g := fun z ↦ S.indicator (fun _ ↦ (1 : ℝ)) (x, z)), sq]
  have hg2Int : Integrable (fun x ↦ g x ^ 2) P₀ := by
    rw [← hT_eq]; exact hTindInt.integral_prod_left
  have hInter_eq : P.real (E i₁ ∩ E i₂) = ∫ x, g x ^ 2 ∂P₀ := by
    have hpre : E i₁ ∩ E i₂ = (fun ω ↦ (ω i₀, (ω i₁, ω i₂))) ⁻¹' T := by
      ext ω; simp only [T, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      exact and_congr (iidStageChannel_pair_iff i₀ i₁ ω) (iidStageChannel_pair_iff i₀ i₂ ω)
    rw [hpre, Measure.real_def, ← Measure.map_apply (by fun_prop) hTmeas, hLaw3.map_eq,
      ← Measure.real_def, ← integral_indicator_one hTmeas]
    exact (integral_prod _ hTindInt).trans (by rw [hT_eq])
  let μ₀ := ∫ x, g x ∂P₀
  have hμ₀_le : μ₀ ≤ 3 / 16 := by
    change ∫ x, g x ∂P₀ ≤ 3 / 16; rw [← hE_eq i₁ (by simp [i₀, i₁])]
    exact iidStagePairProb_le_three_sixteenths (by simp [i₀, i₁])
  have hf1 : Integrable (fun x ↦ g x ^ 2 - 2 * μ₀ * g x) P₀ :=
    hg2Int.sub (hSindInt.integral_prod_left.const_mul (2 * μ₀))
  have hVarInt : Integrable (fun x ↦ (g x - μ₀) ^ 2) P₀ :=
    (hf1.add (integrable_const (μ₀ ^ 2))).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring)
  have hvar_eq :
      ∫ x, (g x - μ₀) ^ 2 ∂P₀ = P.real (E i₁ ∩ E i₂) - P.real (E i₁) * P.real (E i₂) := by
    rw [show (fun x ↦ (g x - μ₀) ^ 2) = fun x ↦ (g x ^ 2 - 2 * μ₀ * g x) + μ₀ ^ 2 by ext; ring,
      integral_add hf1 (integrable_const (μ₀ ^ 2)),
      integral_sub hg2Int (hSindInt.integral_prod_left.const_mul (2 * μ₀)), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul, hInter_eq, hE_eq i₁ (by simp [i₀, i₁]),
      hE_eq i₂ (by simp [i₀, i₂])]
    change (∫ x, g x ^ 2 ∂P₀) - (2 * μ₀) * μ₀ + μ₀ ^ 2 = (∫ x, g x ^ 2 ∂P₀) - μ₀ * μ₀; ring
  let sideB (r : Fin 128 ⊕ Fin 128) : Set ℝ :=
    if r = Sum.inl 0 then Icc (1 / 100 : ℝ) (1 / 50) else Icc (-1 / 100000000 : ℝ) (1 / 100000000)
  let B : Set StageChannelVec := Set.pi Set.univ sideB
  let A : Set StageChannelVec :=
    {y | y (Sum.inl 0) ∈ Icc (1 / 10 : ℝ) 1} ∩ ⋂ r ∈ eraseInl0, {y | |y r| < 200}
  have hBmeas : MeasurableSet B :=
    MeasurableSet.univ_pi fun r ↦ by dsimp only [sideB]; split_ifs <;> exact measurableSet_Icc
  have hBA : ∀ x ∈ B, ∀ y ∈ A, stagePairPred x y := fun x hx y ⟨hy0, hyr⟩ ↦ by
    have hx0 : x (Sum.inl 0) ∈ Icc (1 / 100 : ℝ) (1 / 50) := by
      simpa [B, sideB] using hx (Sum.inl 0) (Set.mem_univ _)
    have h0 : (9 / 5000 : ℝ) ≤ y (Sum.inl 0) ^ 2 - (x (Sum.inl 0) - y (Sum.inl 0)) ^ 2 := by
      rw [show y (Sum.inl 0) ^ 2 - (x (Sum.inl 0) - y (Sum.inl 0)) ^ 2 =
        x (Sum.inl 0) * (2 * y (Sum.inl 0) - x (Sum.inl 0)) by ring]
      nlinarith only [hx0.1, hx0.2, hy0.1, hy0.2]
    have hsum_rem : (255 : ℝ) * -(5 / 1000000 : ℝ) ≤
        ∑ r ∈ eraseInl0, (y r ^ 2 - (x r - y r) ^ 2) := by
      refine (by simp [nsmul_eq_mul] : (255 : ℝ) * -(5 / 1000000 : ℝ) ≤
        ∑ _ ∈ eraseInl0, -(5 / 1000000 : ℝ)).trans (Finset.sum_le_sum fun r hr ↦ ?_)
      have hne : r ≠ Sum.inl 0 := (Finset.mem_erase.mp hr).1
      have hxr : x r ∈ Icc (-1 / 100000000 : ℝ) (1 / 100000000) := by
        simpa [B, sideB, hne] using hx r (Set.mem_univ _)
      have hyb := abs_lt.mp (show |y r| < 200 from Set.mem_iInter.mp (Set.mem_iInter.mp hyr r) hr)
      rw [show y r ^ 2 - (x r - y r) ^ 2 = x r * (2 * y r - x r) by ring]
      nlinarith only [hxr.1, hxr.2, hyb.1, hyb.2]
    have htot : (0 : ℝ) < ∑ r : Fin 128 ⊕ Fin 128, (y r ^ 2 - (x r - y r) ^ 2) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Sum.inl 0))]; linarith
    simp only [Finset.sum_sub_distrib, sub_pos] at htot; exact lt_max_of_lt_right htot
  have hA_prob : (1 / 5 : ℝ) ≤ P₀.real A := by
    have hpi : (100 / 251 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := by
      rw [show (100 / 251 : ℝ) = (251 / 100 : ℝ)⁻¹ by norm_num,
        inv_le_inv₀ (by norm_num) (by positivity)]
      exact (Real.sqrt_le_sqrt (by linarith [Real.pi_lt_d2])).trans_eq (Real.sqrt_sq (by norm_num))
    have hexp_half : (10 / 17 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have hs : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have he : Real.exp (1 / 2 : ℝ) < 17 / 10 := by
        nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9]
      rw [Real.exp_neg, show (10 / 17 : ℝ) = (17 / 10 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (Real.exp_pos _) he.le
    have hIcc : (900 / 4267 : ℝ) ≤ (gaussianReal 0 1).real (Icc (1 / 10 : ℝ) 1) := by
      have hm := gaussianReal_Icc_ge (a := 1 / 10) (b := 1) (c := 1000 / 4267) (by norm_num)
        fun x hx ↦ by
          rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
          have hx_exp : (10 / 17 : ℝ) ≤ Real.exp (-x ^ 2 / 2) :=
            hexp_half.trans (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2]))
          linarith [mul_le_mul hpi hx_exp (by norm_num) (by positivity)]
      linarith
    have hcheb : (gaussianReal 0 1).real {x | 200 ≤ |x|} ≤ 1 / 40000 := by
      have hc := meas_ge_le_variance_div_sq (memLp_id_gaussianReal 2 (μ := 0) (v := 1))
        (by norm_num : (0 : ℝ) < 200)
      simp only [id_eq, integral_id_gaussianReal, sub_zero, variance_id_gaussianReal] at hc
      norm_num at hc; rw [Measure.real_def]
      exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hc).trans_eq (by norm_num)
    have hevP₀ (r : Fin 128 ⊕ Fin 128) :
        MeasurePreserving (Function.eval r) P₀ (gaussianReal 0 1) := by
      rw [show P₀ = Measure.pi fun _ ↦ gaussianReal 0 1 from rfl]; exact measurePreserving_eval _ _
    have hsubA : {y : StageChannelVec | y (Sum.inl 0) ∈ Icc (1 / 10 : ℝ) 1} ⊆
        A ∪ ⋃ r ∈ eraseInl0, {y | 200 ≤ |y r|} := fun y hy ↦ by
      by_cases hyA : y ∈ A
      · exact Or.inl hyA
      · simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
          not_and, not_forall, not_lt] at hyA
        obtain ⟨r, hr, hyr⟩ := hyA hy; exact Or.inr (Set.mem_biUnion hr hyr)
    have h0 : (900 / 4267 : ℝ) ≤ P₀.real {y | y (Sum.inl 0) ∈ Icc (1 / 10 : ℝ) 1} := by
      rw [show {y : StageChannelVec | y (Sum.inl 0) ∈ Icc (1 / 10 : ℝ) 1} =
          Function.eval (Sum.inl 0) ⁻¹' Icc (1 / 10) 1 from rfl,
        (hevP₀ _).measureReal_preimage measurableSet_Icc.nullMeasurableSet]; exact hIcc
    have hunion : P₀.real (⋃ r ∈ eraseInl0, {y | 200 ≤ |y r|}) ≤ 255 / 40000 :=
      (measureReal_biUnion_finset_le _ _).trans <|
        (Finset.sum_le_sum (g := fun _ ↦ (1 / 40000 : ℝ)) fun r _ ↦ by
          rw [show {y : StageChannelVec | 200 ≤ |y r|} = Function.eval r ⁻¹' {x | 200 ≤ |x|}
              from rfl, (hevP₀ r).measureReal_preimage
            (measurableSet_le measurable_const continuous_abs.measurable).nullMeasurableSet]
          exact hcheb).trans_eq
          (by rw [Finset.sum_const, card_erase_inl_zero, nsmul_eq_mul]; norm_num)
    linarith [(measureReal_mono hsubA).trans (measureReal_union_le (μ := P₀) _ _)]
  have hg_ge : ∀ x ∈ B, (1 / 5 : ℝ) ≤ g x := fun x hx ↦ by
    have hm : MeasurableSet {y | stagePairPred x y} :=
      (measurable_const.prodMk measurable_id) hSmeas
    have hgx : P₀.real {y | stagePairPred x y} = g x := by rw [← integral_indicator_one hm]; rfl
    rw [← hgx]; exact hA_prob.trans (measureReal_mono fun y hy ↦ hBA x hx y hy)
  have hB_pos : 0 < P₀.real B := by
    rw [show P₀.real B = ∏ r, (gaussianReal 0 1).real (sideB r) from stageChannelMeasure_real_pi _]
    refine Finset.prod_pos fun r _ ↦ ?_; dsimp only [sideB]; split_ifs <;>
      exact lt_of_lt_of_le (by norm_num) (gaussianReal_Icc_quarter (by norm_num))
  have hset_int : (1 / 5 - 3 / 16 : ℝ) ^ 2 * P₀.real B ≤ ∫ x in B, (g x - μ₀) ^ 2 ∂P₀ := by
    rw [show (1 / 5 - 3 / 16 : ℝ) ^ 2 * P₀.real B =
      ∫ _ in B, (1 / 5 - 3 / 16 : ℝ) ^ 2 ∂P₀ by rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P₀ B))
      hVarInt.integrableOn hBmeas fun x hx ↦ ?_
    have : (1 / 5 - 3 / 16 : ℝ) ≤ g x - μ₀ := by linarith [hg_ge x hx, hμ₀_le]
    nlinarith only [this]
  have hfull_int : ∫ x in B, (g x - μ₀) ^ 2 ∂P₀ ≤ ∫ x, (g x - μ₀) ^ 2 ∂P₀ := by
    rw [← integral_indicator hBmeas]
    exact integral_mono (hVarInt.indicator hBmeas) hVarInt fun x ↦ by
      by_cases hx : x ∈ B <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, sq_nonneg]
  intro hind
  have heq : P.real (E i₁ ∩ E i₂) = P.real (E i₁) * P.real (E i₂) := by
    rw [Measure.real_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul]; rfl
  have : 0 < (1 / 5 - 3 / 16 : ℝ) ^ 2 * P₀.real B := mul_pos (by norm_num) hB_pos
  linarith [hvar_eq, hset_int, hfull_int]

/-! #### 3B. Scheme 1 `Tp = 4` and Large `Tp = 15000` Disproofs (`main.tex:486`) -/

private theorem prod_iidStageChannel_iIndepFun {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (Tp : ℕ) :
    iIndepFun (fun t (ω : α × IidStageChannelSpace Tp) ↦ iidStageChannel t ω.2)
      (μ.prod (iidStageChannelMeasure Tp)) := by
  have hPi : iIndepFun (fun (t : Fin Tp) (ω₂ : IidStageChannelSpace Tp) ↦ iidStageChannel t ω₂)
      (iidStageChannelMeasure Tp) := by
    rw [iidStageChannelMeasure_def]
    exact (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
      (fun _ x ↦ Matrix.of fun s (_ : Fin 1) ↦
        (complexToRealEuclidean (Fin 128)).symm (√(1 / 2 : ℝ) • WithLp.toLp 2 x) s) fun _ ↦
      measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun _ ↦ Continuous.measurable <|
        (continuous_apply s).comp ((complexToRealEuclidean (Fin 128)).symm.continuous.comp
          ((PiLp.continuous_toLp 2 (fun _ ↦ ℝ)).const_smul √(1 / 2 : ℝ)))
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hPi ⊢; intro S sets hsets
  have hm : MeasurableSet (⋂ i ∈ S, (fun ω₂ ↦ iidStageChannel i ω₂) ⁻¹' sets i) :=
    MeasurableSet.biInter (Finset.countable_toSet S) fun t ht ↦
      (iidStageChannel_measurable t) (hsets t ht)
  have hmp₂ : MeasurePreserving (Prod.snd : α × IidStageChannelSpace Tp → IidStageChannelSpace Tp)
      (μ.prod (iidStageChannelMeasure Tp)) (iidStageChannelMeasure Tp) := measurePreserving_snd
  rw [show (⋂ t ∈ S, (fun ω : α × IidStageChannelSpace Tp ↦ iidStageChannel t ω.2) ⁻¹' sets t) =
      Prod.snd ⁻¹' (⋂ i ∈ S, (fun ω₂ ↦ iidStageChannel i ω₂) ⁻¹' sets i) by ext; simp,
    hmp₂.measure_preimage hm.nullMeasurableSet, hPi S hsets]
  exact Finset.prod_congr rfl fun t ht ↦
    (hmp₂.measure_preimage ((iidStageChannel_measurable t) (hsets t ht)).nullMeasurableSet).symm

/-- **Case-1 Disproof of `main.tex:486` on Table 1 Scheme 1 (`Tp = 4, S = 128, M = 1`):**
on `(TreeDecodeSpace 10 4 p₁ × IidStageChannelSpace 4)` with `δ' = 4 / 5`, every stage channel
and difference satisfies Eq. (53), tree survival and stage channels are independent, yet
`¬ iIndepSet` across `{survivesTree u}` and `{E_{ij}}`, and
`E[L_fa] < expectedFaAfterGbCr2 10 p₁ 4 (4 / 5)`. -/
theorem erratum_l486_gaussian_tp4_disproof :
    let p₁ := treeCodeParityLen table1TreeParams; let δ' : ℝ := 4 / 5
    let Ω := TreeDecodeSpace 10 4 p₁ × IidStageChannelSpace 4
    let P : Measure Ω := (treeDecodeMeasure 10 4 p₁).prod (iidStageChannelMeasure 4)
    let ι := {u : Fin 3 → Fin 10 // u ≠ (fun _ ↦ 0)}
    let survivesTree (u : ι) : Set Ω := {ω | treeNodeSurvives (by decide : 0 < 10) ω.1 3 u.1 = true}
    let H (t : Fin 4) (ω : Ω) : Matrix (Fin 128) (Fin 1) ℂ := iidStageChannel t ω.2
    let pairSet (i j : Fin 4) : Set Ω := {ω | ‖H i ω - H j ω‖ ^ 2 < max (‖H i ω‖ ^ 2) (‖H j ω‖ ^ 2)}
    let Lfa (ω : Ω) : ℕ := ∑ u : ι, (survivesTree u ∩
      ⋂ ij : {ij : Fin 4 × Fin 4 // ij.1 < ij.2}, pairSet ij.1.1 ij.1.2).indicator (fun _ ↦ 1) ω
    (∀ t : Fin 4, HasLaw (fun ω ↦ (H t ω).vec) (properComplexGaussianMeasure 0 ((1 : ℂ) • 1)) P) ∧
    (∀ i j : Fin 4, i < j → HasLaw (fun ω ↦ (H i ω - H j ω).vec)
      (properComplexGaussianMeasure 0 ((2 : ℂ) • 1)) P) ∧
    (max (1 : ℝ) 1 / 2 < (chiSquaredMeasure (2 * (128 : ℕ) * (1 : ℕ))).quantile (δ' / 2) /
      (chiSquaredMeasure (2 * (128 : ℕ) * (1 : ℕ))).quantile (1 - δ' / 4)) ∧
    (∀ i j : Fin 4, i < j → P.real (pairSet i j) ≤ 3 / 16 ∧ P.real (pairSet i j) < δ') ∧
    (∀ u : ι, IndepFun (fun ω ↦ decide (ω ∈ survivesTree u)) (fun ω t ↦ H t ω) P) ∧
    iIndepFun H P ∧
    (∀ u : ι, ¬ iIndepSet (fun e : Option {ij : Fin 4 × Fin 4 // ij.1 < ij.2} ↦
      Option.elim e (survivesTree u) fun ij ↦ pairSet ij.1.1 ij.1.2) P) ∧
    ∫ ω, (Lfa ω : ℝ) ∂P < expectedFaAfterGbCr2 10 p₁ 4 δ' := by
  dsimp only
  let p₁ := treeCodeParityLen table1TreeParams
  let Ω := TreeDecodeSpace 10 4 p₁ × IidStageChannelSpace 4
  let P : Measure Ω := (treeDecodeMeasure 10 4 p₁).prod (iidStageChannelMeasure 4)
  let ι := {u : Fin 3 → Fin 10 // u ≠ (fun _ ↦ 0)}
  let surv₁ (u : ι) : Set (TreeDecodeSpace 10 4 p₁) :=
    {ω₁ | treeNodeSurvives (by decide : 0 < 10) ω₁ 3 u.1 = true}
  let survivesTree (u : ι) : Set Ω := {ω | treeNodeSurvives (by decide : 0 < 10) ω.1 3 u.1 = true}
  let H (t : Fin 4) (ω : Ω) : Matrix (Fin 128) (Fin 1) ℂ := iidStageChannel t ω.2
  let pairSet (i j : Fin 4) := matPairSet (H i) (H j)
  let pair₂ (i j : Fin 4) := matPairSet (iidStageChannel (Tp := 4) i) (iidStageChannel j)
  let Lfa (ω : Ω) : ℕ := ∑ u : ι, (survivesTree u ∩
    ⋂ ij : {ij : Fin 4 × Fin 4 // ij.1 < ij.2}, pairSet ij.1.1 ij.1.2).indicator (fun _ ↦ 1) ω
  have hmp₁ : MeasurePreserving (Prod.fst : Ω → TreeDecodeSpace 10 4 p₁) P
      (treeDecodeMeasure 10 4 p₁) := measurePreserving_fst
  have hmp₂ : MeasurePreserving (Prod.snd : Ω → IidStageChannelSpace 4) P
      (iidStageChannelMeasure 4) := measurePreserving_snd
  have hSurvMeas (u : ι) : MeasurableSet (survivesTree u) :=
    measurable_fst (Set.toFinite (surv₁ u)).measurableSet
  have hHMeas (t : Fin 4) : Measurable (H t) := (iidStageChannel_measurable t).comp measurable_snd
  have hPairProb (i j : Fin 4) (hij : i < j) :
      P.real (pairSet i j) ≤ 3 / 16 ∧ P.real (pairSet i j) < 4 / 5 := by
    rw [show pairSet i j = Prod.snd ⁻¹' pair₂ i j from rfl, hmp₂.measureReal_preimage
      (measurableSet_pairSet (iidStageChannel_measurable i)
        (iidStageChannel_measurable j)).nullMeasurableSet]
    exact ⟨iidStagePairProb_le_three_sixteenths hij.ne,
      (iidStagePairProb_le_three_sixteenths hij.ne).trans_lt (by norm_num)⟩
  have hTreeIndep (u : ι) : IndepFun (fun ω ↦ decide (ω ∈ survivesTree u)) (fun ω t ↦ H t ω) P :=
    indepFun_prod (μ := treeDecodeMeasure 10 4 p₁) (ν := iidStageChannelMeasure 4)
      (X := fun ω₁ : TreeDecodeSpace 10 4 p₁ ↦ decide (ω₁ ∈ surv₁ u))
      (Y := fun ω₂ : IidStageChannelSpace 4 ↦ fun t ↦ iidStageChannel t ω₂)
      (fun _ _ ↦ (Set.toFinite _).measurableSet)
      (measurable_pi_iff.mpr fun t ↦ iidStageChannel_measurable t)
  have hStageIndep : iIndepFun H P := prod_iidStageChannel_iIndepFun (treeDecodeMeasure 10 4 p₁) 4
  have hNotIndep (u : ι) : ¬ iIndepSet (fun e : Option {ij : Fin 4 × Fin 4 // ij.1 < ij.2} ↦
      Option.elim e (survivesTree u) fun ij ↦ pairSet ij.1.1 ij.1.2) P := fun hind ↦ by
    let e₁ : Option {ij : Fin 4 × Fin 4 // ij.1 < ij.2} := some ⟨(0, 1), by decide⟩
    let e₂ : Option {ij : Fin 4 × Fin 4 // ij.1 < ij.2} := some ⟨(0, 2), by decide⟩
    have hmeas := hind.meas_biInter ({e₁, e₂} : Finset _)
    rw [Finset.set_biInter_insert, Finset.set_biInter_singleton, Finset.prod_insert
      (Finset.notMem_singleton.mpr (by decide : e₁ ≠ e₂)), Finset.prod_singleton] at hmeas
    dsimp only [e₁, e₂, Option.elim_some] at hmeas
    have hm₁ := measurableSet_pairSet (iidStageChannel_measurable (Tp := 4) 0)
      (iidStageChannel_measurable 1)
    have hm₂ := measurableSet_pairSet (iidStageChannel_measurable (Tp := 4) 0)
      (iidStageChannel_measurable 2)
    rw [show pairSet 0 1 ∩ pairSet 0 2 = Prod.snd ⁻¹' (pair₂ 0 1 ∩ pair₂ 0 2) from rfl,
      show pairSet 0 1 = Prod.snd ⁻¹' pair₂ 0 1 from rfl,
      show pairSet 0 2 = Prod.snd ⁻¹' pair₂ 0 2 from rfl,
      hmp₂.measure_preimage (hm₁.inter hm₂).nullMeasurableSet,
      hmp₂.measure_preimage hm₁.nullMeasurableSet,
      hmp₂.measure_preimage hm₂.nullMeasurableSet] at hmeas
    exact iidStagePair_not_indep (by decide : 3 ≤ 4)
      ((indepSet_iff_measure_inter_eq_mul hm₁ hm₂ _).mpr hmeas)
  have hLfaEq (ω : Ω) : (Lfa ω : ℝ) = ∑ u : ι, (survivesTree u ∩
      ⋂ ij : {ij : Fin 4 × Fin 4 // ij.1 < ij.2}, pairSet ij.1.1 ij.1.2).indicator
      (fun _ ↦ (1 : ℝ)) ω := by
    classical
    simp only [Lfa, Nat.cast_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by
      by_cases hu : ω ∈ survivesTree u ∩ ⋂ ij : {ij : Fin 4 × Fin 4 // ij.1 < ij.2},
        pairSet ij.1.1 ij.1.2 <;> simp [hu]
  have hLfaInt : Integrable (fun ω ↦ (Lfa ω : ℝ)) P := by
    simp_rw [hLfaEq]
    exact integrable_finsetSum _ fun u _ ↦ (integrable_const (1 : ℝ)).indicator ((hSurvMeas u).inter
      (MeasurableSet.iInter fun ij ↦ measurableSet_pairSet (hHMeas ij.1.1) (hHMeas ij.1.2)))
  have hTreeExp : ∑ u : ι, P.real (survivesTree u) = expectedTreeErrPaths 10 p₁ 4 := by
    classical
    have hSurvEq (u : ι) :
        P.real (survivesTree u) = (treeDecodeMeasure 10 4 p₁).real (surv₁ u) := by
      rw [show survivesTree u = (Prod.fst : Ω → TreeDecodeSpace 10 4 p₁) ⁻¹' surv₁ u from rfl]
      exact hmp₁.measureReal_preimage (Set.toFinite (surv₁ u)).measurableSet.nullMeasurableSet
    simp_rw [hSurvEq]
    rw [show (∑ u : ι, (treeDecodeMeasure 10 4 p₁).real (surv₁ u)) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin 3 → Fin 10 ↦ u ≠ fun _ ↦ 0),
          (treeDecodeMeasure 10 4 p₁).real
            {ω₁ | treeNodeSurvives (by decide : 0 < 10) ω₁ 3 u = true} by
        convert (Finset.sum_subtype (Finset.univ.filter fun u : Fin 3 → Fin 10 ↦ u ≠ fun _ ↦ 0)
          (p := fun u ↦ u ≠ fun _ ↦ 0) (fun _ ↦ by simp) fun u ↦ (treeDecodeMeasure 10 4 p₁).real
            {ω₁ | treeNodeSurvives (by decide : 0 < 10) ω₁ 3 u = true}).symm,
      show (fun _ : Fin 3 ↦ (0 : Fin 10)) = fun _ ↦ ⟨0, by decide⟩ from rfl,
      ← treeDecodeErrPaths_expected_eq_sum (by decide : 0 < 10) 3 (by decide : 3 < 4),
      treeDecodeMeasure_expected_errPaths (by decide : 0 < 10) p₁ 4 (by decide) (by decide)]
  have hExpLt : ∫ ω, (Lfa ω : ℝ) ∂P < expectedFaAfterGbCr2 10 p₁ 4 (4 / 5) :=
    (expected_fa_le_disjointPairs_of_pairBound (K := 10) (Tp := 4) p₁ survivesTree hSurvMeas
      (fun _ t ω ↦ H t ω) (fun _ t ↦ hHMeas t) (q := 3 / 16)
      (fun _ k ↦ (hPairProb _ _ (Fin.mk_lt_mk.mpr (by omega))).1) hTreeIndep (fun _ ↦ hStageIndep)
      (fun ω ↦ (hLfaEq ω).le) hLfaInt hTreeExp).trans_lt
      ((mul_lt_mul_of_pos_right (by norm_num [Nat.choose] :
        (3 / 16 : ℝ) ^ (4 / 2) < (4 / 5 : ℝ) ^ (Nat.choose 4 2))
        (expectedTreeErrPaths_pos (by decide) p₁ (by decide))).trans_eq
        (expectedFaAfterGbCr2_def 10 p₁ 4 (4 / 5)).symm)
  exact ⟨fun t ↦ (hasLaw_iidStageChannel t).comp hmp₂.hasLaw,
    fun i j hij ↦ (hasLaw_iidStageChannel_diff hij.ne).comp hmp₂.hasLaw,
    equ53_witness_ratio_128, hPairProb, hTreeIndep, hStageIndep, hNotIndep, hExpLt⟩

private theorem iidStage_box_joint_prob (Tp : ℕ) : ((1 / 2 : ℝ) ^ 1794) ^ Tp ≤
    (iidStageChannelMeasure Tp).real (⋂ ij : {ij : Fin Tp × Fin Tp // ij.1 < ij.2},
      matPairSet (iidStageChannel ij.1.1) (iidStageChannel ij.1.2)) := by
  let side₀ (r : Fin 128 ⊕ Fin 128) : Set ℝ :=
    if r = Sum.inl 0 then Icc (2 : ℝ) (5 / 2) else Icc (-1 / 40 : ℝ) (1 / 40)
  let B₀ : Set StageChannelVec := Set.pi Set.univ side₀
  let bigBox : Set (IidStageChannelSpace Tp) := Set.pi Set.univ fun _ : Fin Tp ↦ B₀
  have hbox_sub : bigBox ⊆ ⋂ ij : {ij : Fin Tp × Fin Tp // ij.1 < ij.2},
      matPairSet (iidStageChannel ij.1.1) (iidStageChannel ij.1.2) := by
    intro ω hω; rw [Set.mem_iInter]; rintro ⟨⟨i, j⟩, _⟩
    have hi := hω i (Set.mem_univ _); have hj := hω j (Set.mem_univ _)
    have hi0 : ω i (Sum.inl 0) ∈ Icc (2 : ℝ) (5 / 2) := by
      simpa [B₀, side₀] using hi (Sum.inl 0) (Set.mem_univ _)
    have hj0 : ω j (Sum.inl 0) ∈ Icc (2 : ℝ) (5 / 2) := by
      simpa [B₀, side₀] using hj (Sum.inl 0) (Set.mem_univ _)
    have hsum_rem : ∑ r ∈ eraseInl0, (ω i r - ω j r) ^ 2 ≤ 255 / 400 :=
      (Finset.sum_le_sum fun r hr ↦ by
        have hne : r ≠ Sum.inl 0 := (Finset.mem_erase.mp hr).1
        have hir : ω i r ∈ Icc (-1 / 40 : ℝ) (1 / 40) := by
          simpa [B₀, side₀, hne] using hi r (Set.mem_univ _)
        have hjr : ω j r ∈ Icc (-1 / 40 : ℝ) (1 / 40) := by
          simpa [B₀, side₀, hne] using hj r (Set.mem_univ _)
        have hd : |ω i r - ω j r| ≤ 1 / 20 := abs_le.mpr
          ⟨by linarith only [hir.1, hjr.2], by linarith only [hir.2, hjr.1]⟩
        simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hd 2).trans
          (by norm_num : (1 / 20 : ℝ) ^ 2 ≤ 1 / 400)).trans_eq
        (by rw [Finset.sum_const, card_erase_inl_zero, nsmul_eq_mul]; norm_num)
    have hsq0 : (ω i (Sum.inl 0) - ω j (Sum.inl 0)) ^ 2 ≤ 1 / 4 := by
      have hd0 : |ω i (Sum.inl 0) - ω j (Sum.inl 0)| ≤ 1 / 2 := abs_le.mpr
        ⟨by linarith only [hi0.1, hj0.2], by linarith only [hi0.2, hj0.1]⟩
      simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hd0 2).trans (by norm_num)
    have hsum_diff : ∑ r : Fin 128 ⊕ Fin 128, (ω i r - ω j r) ^ 2 < 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Sum.inl 0))]; linarith
    have hsum_i : (4 : ℝ) ≤ ∑ r : Fin 128 ⊕ Fin 128, ω i r ^ 2 :=
      (by nlinarith only [hi0.1] : (4 : ℝ) ≤ ω i (Sum.inl 0) ^ 2).trans
        (Finset.single_le_sum (fun r _ ↦ sq_nonneg (ω i r)) (Finset.mem_univ _))
    rw [iidStageChannel_pair_iff]; exact lt_max_of_lt_left (by linarith)
  have hB₀_prob : (1 / 2 : ℝ) ^ 1794 ≤ stageChannelMeasure.real B₀ := by
    rw [stageChannelMeasure_real_pi,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Sum.inl 0))]
    have hexp4 : Real.exp 4 < (81 : ℝ) := by
      have hp := pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3))
        (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp
    have h0 : (1 / 2 : ℝ) ^ 9 ≤ (gaussianReal 0 1).real (side₀ (Sum.inl 0)) := by
      have hm := gaussianReal_Icc_ge (a := 2) (b := 5 / 2) (c := 1 / 243) (by norm_num)
        fun x hx ↦ by
          rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
          have hexp : (1 / 81 : ℝ) ≤ Real.exp (-x ^ 2 / 2) := by
            rw [show (-x ^ 2 / 2 : ℝ) = -(x ^ 2 / 2) by ring, Real.exp_neg, one_div,
              inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
            exact ((Real.exp_le_exp.mpr (by nlinarith only [hx.1, hx.2])).trans_lt hexp4).le
          linarith [mul_le_mul inv_sqrt_two_pi_ge hexp (by norm_num) (by positivity)]
      dsimp only [side₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; linarith
    have hr : ∀ r ∈ eraseInl0, (1 / 2 : ℝ) ^ 7 ≤ (gaussianReal 0 1).real (side₀ r) := fun r hr ↦ by
      have hne : r ≠ Sum.inl 0 := (Finset.mem_erase.mp hr).1
      have hm := gaussianReal_Icc_quarter (a := -1 / 40) (b := 1 / 40) (by norm_num)
      dsimp only [side₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]; linarith
    have hprod_ge : ((1 / 2 : ℝ) ^ 7) ^ 255 ≤ ∏ r ∈ eraseInl0, (gaussianReal 0 1).real (side₀ r) :=
      (by rw [← card_erase_inl_zero, ← Finset.prod_const] :
        ((1 / 2 : ℝ) ^ 7) ^ 255 = ∏ _ ∈ eraseInl0, (1 / 2 : ℝ) ^ 7).trans_le
        (Finset.prod_le_prod₀ (by norm_num) hr)
    rw [show (1 / 2 : ℝ) ^ 1794 = (1 / 2 : ℝ) ^ 9 * ((1 / 2 : ℝ) ^ 7) ^ 255 by
      rw [← pow_mul, ← pow_add, show 9 + 7 * 255 = 1794 by norm_num]]
    exact mul_le_mul h0 hprod_ge (by positivity) (by positivity)
  have hbigBox_prob : ((1 / 2 : ℝ) ^ 1794) ^ Tp ≤ (iidStageChannelMeasure Tp).real bigBox := by
    rw [Measure.real_def, iidStageChannelMeasure_def, Measure.pi_pi, Finset.prod_const,
      Finset.card_fin, ENNReal.toReal_pow, ← Measure.real_def]
    exact pow_le_pow_left₀ (by positivity) hB₀_prob Tp
  exact hbigBox_prob.trans (measureReal_mono hbox_sub)

/-- **Case-1 Upper-Bound Disproof at `Tp = 15000`:** on `IidStageChannelSpace 15000`
(`S = 128, M = 1, δ' = 4 / 5`), every distinct pair `(i, j)` satisfies Eq. (53) and
`P(E_{ij}) < 4 / 5`, yet `(4 / 5)^{C(15000, 2)} < P(⋂_{i < j} E_{ij})`. -/
theorem erratum_l486_gaussian_large_tp_upper_disproof :
    let P := iidStageChannelMeasure 15000
    let H (t : Fin 15000) (ω : IidStageChannelSpace 15000) : Matrix (Fin 128) (Fin 1) ℂ :=
      iidStageChannel t ω
    let pairSet (i j : Fin 15000) : Set (IidStageChannelSpace 15000) :=
      {ω | ‖H i ω - H j ω‖ ^ 2 < max (‖H i ω‖ ^ 2) (‖H j ω‖ ^ 2)}
    (∀ t : Fin 15000,
      HasLaw (fun ω ↦ (H t ω).vec) (properComplexGaussianMeasure 0 ((1 : ℂ) • 1)) P) ∧
    (∀ i j : Fin 15000, i < j → HasLaw (fun ω ↦ (H i ω - H j ω).vec)
      (properComplexGaussianMeasure 0 ((2 : ℂ) • 1)) P) ∧
    (max (1 : ℝ) 1 / 2 < (chiSquaredMeasure (2 * (128 : ℕ) * (1 : ℕ))).quantile ((4 / 5 : ℝ) / 2) /
      (chiSquaredMeasure (2 * (128 : ℕ) * (1 : ℕ))).quantile (1 - (4 / 5 : ℝ) / 4)) ∧
    (∀ i j : Fin 15000, i < j → P.real (pairSet i j) < 4 / 5) ∧
    (4 / 5 : ℝ) ^ (Nat.choose 15000 2) <
      P.real (⋂ ij : {ij : Fin 15000 × Fin 15000 // ij.1 < ij.2}, pairSet ij.1.1 ij.1.2) := by
  dsimp only
  have h45_lt : (4 / 5 : ℝ) ^ (4 * (1794 * 15000)) < ((1 / 2 : ℝ) ^ 1794) ^ 15000 := by
    rw [pow_mul, ← pow_mul (1 / 2 : ℝ)]
    exact pow_lt_pow_left₀ (by norm_num : (4 / 5 : ℝ) ^ 4 < 1 / 2) (by norm_num)
      (Nat.mul_ne_zero (by decide) (by decide))
  have h45_le : (4 / 5 : ℝ) ^ (Nat.choose 15000 2) ≤ (4 / 5 : ℝ) ^ (4 * (1794 * 15000)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [Nat.choose_two_right]; norm_num)
  exact ⟨hasLaw_iidStageChannel, fun _ _ hij ↦ hasLaw_iidStageChannel_diff hij.ne,
    equ53_witness_ratio_128,
    fun _ _ hij ↦ (iidStagePairProb_le_three_sixteenths hij.ne).trans_lt (by norm_num),
    h45_le.trans_lt (h45_lt.trans_le (iidStage_box_joint_prob 15000))⟩

private theorem expectedTreeErrPaths_two_const_two_mem_Ioo (j : ℕ) (hj : 2 ≤ j) :
    expectedTreeErrPaths 2 (fun _ ↦ 2) j ∈ Ioo (0 : ℝ) (1 / 2) := by
  induction j, hj using Nat.le_induction with
  | base => rw [expectedTreeErrPaths_two]; constructor <;> norm_num
  | succ k hk ih =>
    rw [expectedTreeErrPaths_succ 2 (fun _ ↦ 2) (by omega)]
    exact ⟨by nlinarith [ih.1], by nlinarith [ih.2]⟩

/-- **Expectation Corollary of `erratum_l486_gaussian_large_tp_upper_disproof`:**
on `Bool × IidStageChannelSpace 15000` with
`P(survives) = expectedTreeErrPaths 2 (fun _ ↦ 2) 15000`,
`expectedFaAfterGbCr2 2 (fun _ ↦ 2) 15000 (4 / 5) < E[L_fa]`. -/
theorem erratum_l486_gaussian_large_tp_expectation_disproof :
    let q := expectedTreeErrPaths 2 (fun _ ↦ 2) 15000
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (survives : Set Ω) (_ : DecidablePred (· ∈ survives))
      (H : Fin 15000 → Ω → Matrix (Fin 128) (Fin 1) ℂ) (Lfa : Ω → ℕ),
      MeasurableSet survives ∧ P.real survives = q ∧
      (∀ t, HasLaw (fun ω ↦ (H t ω).vec) (properComplexGaussianMeasure 0 ((1 : ℂ) • 1)) P) ∧
      (∀ i j, i < j → HasLaw (fun ω ↦ (H i ω - H j ω).vec)
        (properComplexGaussianMeasure 0 ((2 : ℂ) • 1)) P) ∧
      IndepFun (fun ω ↦ decide (ω ∈ survives)) (fun ω t ↦ H t ω) P ∧ iIndepFun H P ∧
      (∀ ω, (Lfa ω : ℝ) = (survives ∩ ⋂ ij : {ij : Fin 15000 × Fin 15000 // ij.1 < ij.2},
        {ω' | ‖H ij.1.1 ω' - H ij.1.2 ω'‖ ^ 2 <
          max (‖H ij.1.1 ω'‖ ^ 2) (‖H ij.1.2 ω'‖ ^ 2)}).indicator (fun _ ↦ (1 : ℝ)) ω) ∧
      expectedFaAfterGbCr2 2 (fun _ ↦ 2) 15000 (4 / 5) < ∫ ω, (Lfa ω : ℝ) ∂P := by
  dsimp only
  have hq := expectedTreeErrPaths_two_const_two_mem_Ioo 15000 (by decide)
  let qI : I := ⟨expectedTreeErrPaths 2 (fun _ ↦ 2) 15000, hq.1.le, hq.2.le.trans (by norm_num)⟩
  let μB : Measure Bool := bernoulliMeasure true false qI
  let Ω := Bool × IidStageChannelSpace 15000; let P := μB.prod (iidStageChannelMeasure 15000)
  let survives : Set Ω := {ω | ω.1 = true}
  let H (t : Fin 15000) (ω : Ω) := iidStageChannel t ω.2
  let pass : Set Ω :=
    survives ∩ ⋂ ij : {ij : Fin 15000 × Fin 15000 // ij.1 < ij.2}, matPairSet (H ij.1.1) (H ij.1.2)
  let Lfa (ω : Ω) : ℕ := pass.indicator (fun _ ↦ (1 : ℕ)) ω
  have hSurvMeas : MeasurableSet survives := measurable_fst (measurableSet_singleton true)
  have hPassMeas : MeasurableSet pass := hSurvMeas.inter <| MeasurableSet.iInter fun ij ↦
    measurableSet_pairSet ((iidStageChannel_measurable ij.1.1).comp measurable_snd)
      ((iidStageChannel_measurable ij.1.2).comp measurable_snd)
  have hmp₂ : MeasurePreserving (Prod.snd : Ω → IidStageChannelSpace 15000) P
      (iidStageChannelMeasure 15000) := measurePreserving_snd
  have hSurvProb : P.real survives = expectedTreeErrPaths 2 (fun _ ↦ 2) 15000 := by
    rw [show survives = Prod.fst ⁻¹' {true} from rfl,
      (measurePreserving_fst (μ := μB) (ν := iidStageChannelMeasure 15000)).measureReal_preimage
        (measurableSet_singleton true).nullMeasurableSet,
      Measure.real_def, bernoulliMeasure_apply _ (measurableSet_singleton true)]; simp [qI]
  have hLfaEq (ω : Ω) : (Lfa ω : ℝ) = pass.indicator (fun _ ↦ (1 : ℝ)) ω := by
    classical
    by_cases h : ω ∈ pass <;> simp [Lfa, h]
  let pairSet₂ (ij : {ij : Fin 15000 × Fin 15000 // ij.1 < ij.2}) :=
    matPairSet (iidStageChannel ij.1.1) (iidStageChannel ij.1.2)
  have hPassProd : pass = {true} ×ˢ ⋂ ij, pairSet₂ ij := by
    ext ⟨b, ω₂⟩
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Set.mem_iInter.mpr fun ij ↦ Set.mem_iInter.mp h2 ij⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, Set.mem_iInter.mpr fun ij ↦ Set.mem_iInter.mp h2 ij⟩⟩
  have hPassProb : P.real pass = expectedTreeErrPaths 2 (fun _ ↦ 2) 15000 *
      (iidStageChannelMeasure 15000).real (⋂ ij, pairSet₂ ij) := by
    rw [Measure.real_def, hPassProd, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
      ← Measure.real_def, show μB.real {true} = expectedTreeErrPaths 2 (fun _ ↦ 2) 15000 by
        rw [Measure.real_def, bernoulliMeasure_apply _ (measurableSet_singleton true)]; simp [qI]]
  have hLarge := erratum_l486_gaussian_large_tp_upper_disproof
  have hLt : expectedFaAfterGbCr2 2 (fun _ ↦ 2) 15000 (4 / 5) < ∫ ω, (Lfa ω : ℝ) ∂P := by
    rw [show ∫ ω, (Lfa ω : ℝ) ∂P = P.real pass by
        simp_rw [hLfaEq]; exact integral_indicator_one hPassMeas,
      hPassProb, expectedFaAfterGbCr2_def, mul_comm ((4 / 5 : ℝ) ^ (Nat.choose 15000 2))]
    exact mul_lt_mul_of_pos_left hLarge.2.2.2.2 hq.1
  have hIndepS : IndepFun (fun ω ↦ decide (ω ∈ survives)) (fun ω t ↦ H t ω) P :=
    indepFun_prod (μ := μB) (ν := iidStageChannelMeasure 15000)
      (measurable_from_top : Measurable fun b : Bool ↦ decide (b = true))
      (measurable_pi_iff.mpr fun t ↦ iidStageChannel_measurable t)
  exact ⟨Ω, inferInstance, P, inferInstance, survives, inferInstance, H, Lfa, hSurvMeas,
    hSurvProb, fun t ↦ (hLarge.1 t).comp hmp₂.hasLaw,
    fun i j hij ↦ (hLarge.2.1 i j hij).comp hmp₂.hasLaw,
    hIndepS, prod_iidStageChannel_iIndepFun μB 15000, hLfaEq, hLt⟩

end Papers.arxiv_2405_11883
