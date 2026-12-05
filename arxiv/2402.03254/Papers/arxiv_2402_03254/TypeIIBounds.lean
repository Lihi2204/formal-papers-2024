module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimum Description Length and Generalization Guarantees for Representation
   Learning", arXiv:2402.03254 (v1), https://arxiv.org/abs/2402.03254. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03254.Defs
public import Papers.arxiv_2402_03254.BinaryDivergence

import Papers.arxiv_2402_03254.HypergeometricMoments
import Papers.arxiv_2402_03254.HypergeometricBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Type-II Symmetric Prior Generalization Bounds in Expectation and High Probability

Generalization guarantees for $K$-class supervised classification using Type-II symmetric
conditional priors (`typeIIPriorSet`), both in expectation and with high probability, proved in
standard Lean axioms on arbitrary feature and hypothesis measurable spaces without topological
or standard-Borel assumptions.

## Main declarations

* Variational characterization: `symmetrizeTypeII_condPredKernel_mem_typeIIPriorSet`,
  `expectedLabelKL_symmetrizeTypeII_eq_condMutualInfoT`,
  `iInf_typeIIPriorSet_expectedLabelKL_eq_condMutualInfoT`, `condMutualInfoT_le_ofReal_log_card`,
  `condMutualInfoT_ne_top` (in `namespace Papers.arxiv_2402_03254`).
* In-expectation bounds: `label_gen_bound_typeII` ($n \ge 10$), `label_gen_bound_typeII_ge_seven`
  ($n \ge 7$), `label_gen_bound_typeII_hDNats`, `label_gen_bound_typeII_iInf`,
  `label_gen_bound_typeII_prior_ereal`, `label_gen_bound_typeII_prior`,
  `abs_integral_genError_le_typeII`, `populationRisk_le_typeII_of_empiricalRisk_zero`.
* High-probability tail bounds: `label_tail_bound_hD_all` ($n \ge 1$), `label_tail_bound_hD_ge_six`
  ($n \ge 6$), `label_tail_bound_hD_ge_thirtythree` ($n \ge 33$), `label_tail_bound_hDNatsPos`
  ($n \ge 7$), `label_tail_bound_realizable` ($n \ge 7$), and `_real` finite-KL specializations.
* Statement-discrepancy counterexamples: `label_gen_bound_typeII_unscaled_counterexample`,
  `label_tail_bound_hD_unscaled_counterexample`, `label_tail_bound_hDNats_n_eq_one_counterexample`.

## Source correspondence

In `main.tex` (`arXiv:2402.03254v1`): `\label{sec:typeII}`, `\label{eq:equalityT}` (lines 235–260,
973–1023); `\label{th:labelTailhD}`, `\label{pr:labelTailLossyhD}` (lines 432–443, 1206–1236).

## Formalization notes

1. **Logarithm-unit scaling (`main.tex:249–255, 434–443`, `arXiv:2402.03254v1`)**: `hD` is in bits
   ($\log_2$) while Donsker–Varadhan in `\eqref{eq:ExpCompOut2}`–`\eqref{eq:ExpCompOut3}` uses
   nats; omitting $\log 2$ falsifies the expectation, tail, and realizable bounds.
2. **Sample-size threshold (`main.tex:434–438, 1233–1235`, `arXiv:2402.03254v1`)**:
   `\label{th:labelTailhD}` omits a lower bound on $n$; even in nats, $\log(n/\delta)$ fails at
   $n = 1$ (`label_tail_bound_hDNats_n_eq_one_counterexample`) and the two-sided moment exceeds $n$
   at $n = 10$. Two-sided bounds hold with $\log((2n + 2)/\delta)$ ($n \ge 1$), $\log(2n/\delta)$
   ($n \ge 6$), and $\log(n/\delta)$ ($n \ge 33$); one-sided and realizable $\log(n/\delta)$ bounds
   hold for $n \ge 7$.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2402_03254

/-! ### 1. Variational Representation of Type-II Expected Label KL Divergence -/

private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν :=
  le_antisymm (klDiv_map_le μ ν e.measurable) (by
    simpa [MeasurableEquiv.map_symm_map] using klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable)

private lemma nonempty_fin_of_prob {X : Type*} {K : ℕ} [MeasurableSpace X]
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ] : Nonempty (Fin K) := by
  have hne : (Set.univ : Set (X × Fin K)).Nonempty := by
    by_contra h
    have h0 : μ Set.univ = 0 := by rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]
    exact one_ne_zero (measure_univ.symm.trans h0)
  exact ⟨hne.some.2⟩

private lemma klDiv_uniformOn_univ_le_log_card {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (ν : Measure α) [IsProbabilityMeasure ν] :
    klDiv ν (ProbabilityTheory.uniformOn (Set.univ : Set α)) ≤
      ENNReal.ofReal (Real.log (Fintype.card α)) := by
  set u : Measure α := ProbabilityTheory.uniformOn Set.univ
  have hu_sing : ∀ x : α, u {x} = (Fintype.card α : ℝ≥0∞)⁻¹ := fun x ↦ by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton' (measurableSet_singleton x),
      one_div]
  have hu_ne : ∀ x : α, u {x} ≠ 0 := fun x ↦ by
    rw [hu_sing]; exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hu_ne, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ x : α, ν.real {x} * Real.log (ν.real {x} / u.real {x}) ≤
      ν.real {x} * Real.log (Fintype.card α) := fun x ↦ by
    rcases (measureReal_nonneg (μ := ν) (s := {x})).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · have hle1 : ν.real {x} ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hureal : u.real {x} = (Fintype.card α : ℝ)⁻¹ := by
        rw [Measure.real, hu_sing x, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hpos (by rw [hureal]; positivity))
        ?_) hpos.le
      rw [hureal, div_inv_eq_mul]; exact mul_le_of_le_one_left hcard_pos.le hle1
  have hsum1 : ∑ x : α, ν.real {x} = 1 := by
    have h := integral_fintype (μ := ν) (f := fun _ : α ↦ (1 : ℝ)) Integrable.of_finite
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h; exact h.symm
  exact (Finset.sum_le_sum fun x _ ↦ hterm x).trans_eq
    (by rw [← Finset.sum_mul, hsum1, one_mul])

private lemma pi_uniformOn_eq_uniformOn_univ (m K : ℕ) :
    (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin K))) =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin m → Fin K)) := by
  ext s _
  rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hv_pi : ({v} : Set (Fin m → Fin K)) = Set.univ.pi (fun i ↦ {v i}) := by
    ext u; simp [funext_iff]
  rw [hv_pi, Measure.pi_pi]
  have h1 : ∀ i : Fin m,
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin K)) {v i} = (K : ℝ≥0∞)⁻¹ := fun i ↦ by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton' (measurableSet_singleton _),
      Fintype.card_fin, one_div]
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hv_pi, ProbabilityTheory.uniformOn_univ,
    Measure.count_singleton' (measurableSet_singleton v), Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, one_div, ENNReal.inv_pow, Fintype.card_fin]

section VariationalTypeII
variable {X W : Type*} {n K : ℕ} [MeasurableSpace X] [MeasurableSpace W]
  (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
  (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
  (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]

/-- The Type-II symmetrization of `condPredKernel` belongs to `typeIIPriorSet`. -/
theorem symmetrizeTypeII_condPredKernel_mem_typeIIPriorSet :
    symmetrizeTypeII (condPredKernel μ alg pred) ∈ typeIIPriorSet n (Fin K) (Fin K) :=
  mem_typeIIPriorSet.mpr ⟨inferInstance, isTypeIISymmetric_symmetrizeTypeII _⟩

private lemma lintegral_condPredGivenT_klDiv_eq
    {Q : Kernel (Fin (2 * n) → Fin K) (Fin (2 * n) → Fin K)} [IsMarkovKernel Q]
    (hQ : IsTypeIISymmetric Q) :
    ∫⁻ y2n, (∫⁻ t : {f : Fin n → Fin (2 * n) // Function.Injective f},
        klDiv (condPredGivenT μ alg pred ⟨t.1, t.2⟩ y2n) (Q y2n) ∂(uniformTMeasure n))
      ∂(labelVecMeasure μ (2 * n)) =
      ∫⁻ y2n, klDiv (condPredKernel μ alg pred y2n) (Q y2n) ∂(labelVecMeasure μ (2 * n)) := by
  rw [lintegral_lintegral_swap (measurable_of_countable _).aemeasurable]
  have hconst : ∀ t : {f : Fin n → Fin (2 * n) // Function.Injective f},
      ∫⁻ y2n, klDiv (condPredGivenT μ alg pred ⟨t.1, t.2⟩ y2n) (Q y2n)
        ∂(labelVecMeasure μ (2 * n)) =
      ∫⁻ y2n, klDiv (condPredKernel μ alg pred y2n) (Q y2n)
        ∂(labelVecMeasure μ (2 * n)) := fun t ↦ by
    set π := extendEmbeddingPerm ⟨t.1, t.2⟩
    have hpt : ∀ y2n : Fin (2 * n) → Fin K,
        klDiv (condPredGivenT μ alg pred ⟨t.1, t.2⟩ y2n) (Q y2n) =
          klDiv (condPredKernel μ alg pred (permuteVec π y2n)) (Q (permuteVec π y2n)) :=
      fun y2n ↦ by
        rw [condPredGivenT_def]
        have hQmap : (Q (permuteVec π y2n)).map (permuteVec π⁻¹) = Q y2n := by
          rw [isTypeIISymmetric_def] at hQ
          rw [← hQ π y2n, Measure.map_map (measurable_permuteVec _) (measurable_permuteVec _),
            show (permuteVec π⁻¹ : (Fin (2 * n) → Fin K) → Fin (2 * n) → Fin K) ∘ permuteVec π =
              id by ext u k; simp [permuteVec_apply], Measure.map_id]
        have hkl := klDiv_map_measurableEquiv (condPredKernel μ alg pred (permuteVec π y2n))
          (Q (permuteVec π y2n)) (permuteMeasurableEquiv (Fin K) π⁻¹)
        rwa [funext (permuteMeasurableEquiv_apply (Fin K) π⁻¹), hQmap] at hkl
    simp_rw [hpt]
    have hmp : (labelVecMeasure μ (2 * n)).map (permuteVec π) = labelVecMeasure μ (2 * n) := by
      rw [labelVecMeasure_def]; exact map_permuteVec_pi_const (labelMarginal μ) π
    conv_rhs => rw [← hmp]
    rw [lintegral_map (measurable_of_countable _) (measurable_permuteVec π)]
  simp_rw [hconst]; rw [lintegral_const, measure_univ, mul_one]

/-- Every Type-II symmetric conditional prior `Q` upper-bounds `condMutualInfoT`. -/
theorem condMutualInfoT_le_expectedLabelKL_of_mem_typeIIPriorSet
    {Q : Kernel (Fin (2 * n) → Fin K) (Fin (2 * n) → Fin K)}
    (hQ : Q ∈ typeIIPriorSet n (Fin K) (Fin K)) :
    condMutualInfoT μ alg pred ≤
      ∫⁻ y2n, klDiv (condPredKernel μ alg pred y2n) (Q y2n) ∂(labelVecMeasure μ (2 * n)) := by
  rw [mem_typeIIPriorSet] at hQ; let := hQ.1
  rw [condMutualInfoT_def, ← lintegral_condPredGivenT_klDiv_eq μ alg pred hQ.2]
  refine lintegral_mono fun y2n ↦ ?_
  let κ : Kernel {f : Fin n → Fin (2 * n) // Function.Injective f} (Fin (2 * n) → Fin K) :=
    ⟨fun t ↦ condPredGivenT μ alg pred ⟨t.1, t.2⟩ y2n, measurable_of_countable _⟩
  have : IsMarkovKernel κ := ⟨fun t ↦ by
    change IsProbabilityMeasure (condPredGivenT μ alg pred ⟨t.1, t.2⟩ y2n)
    rw [condPredGivenT_def]; exact isProb_map _ (measurable_permuteVec _)⟩
  have hle := InformationTheory.mutualInfo_le_klDiv_fst_prod (uniformTMeasure n ⊗ₘ κ) (Q y2n)
  rwa [Measure.fst_compProd, ← Measure.compProd_const, TauCeti.klDiv_compProd_right] at hle

/-- The symmetrized conditional prediction kernel achieves `condMutualInfoT` exactly. -/
theorem expectedLabelKL_symmetrizeTypeII_eq_condMutualInfoT :
    ∫⁻ y2n, klDiv (condPredKernel μ alg pred y2n)
        (symmetrizeTypeII (condPredKernel μ alg pred) y2n) ∂(labelVecMeasure μ (2 * n)) =
      condMutualInfoT μ alg pred := by
  rw [condMutualInfoT_def, ← lintegral_condPredGivenT_klDiv_eq μ alg pred
    (isTypeIISymmetric_symmetrizeTypeII _)]
  refine lintegral_congr fun y2n ↦ ?_
  let κ : Kernel {f : Fin n → Fin (2 * n) // Function.Injective f} (Fin (2 * n) → Fin K) :=
    ⟨fun t ↦ condPredGivenT μ alg pred ⟨t.1, t.2⟩ y2n, measurable_of_countable _⟩
  have : IsMarkovKernel κ := ⟨fun t ↦ by
    change IsProbabilityMeasure (condPredGivenT μ alg pred ⟨t.1, t.2⟩ y2n)
    rw [condPredGivenT_def]; exact isProb_map _ (measurable_permuteVec _)⟩
  have hsnd : (uniformTMeasure n ⊗ₘ κ).snd =
      symmetrizeTypeII (condPredKernel μ alg pred) y2n := by
    rw [Measure.snd_compProd]; exact bind_uniformTMeasure_condPredGivenT μ alg pred y2n
  rw [InformationTheory.mutualInfo_def, Measure.fst_compProd, hsnd, ← Measure.compProd_const,
    TauCeti.klDiv_compProd_right]; rfl

/-- **Variational characterization of Type-II label compressibility**: the infimum over all
Type-II symmetric conditional priors equals $I(\mathbf{T}; \hat{Y}^{2n} \mid Y^{2n})$. -/
theorem iInf_typeIIPriorSet_expectedLabelKL_eq_condMutualInfoT :
    (⨅ Q ∈ typeIIPriorSet n (Fin K) (Fin K),
        ∫⁻ y2n, klDiv (condPredKernel μ alg pred y2n) (Q y2n) ∂(labelVecMeasure μ (2 * n))) =
      condMutualInfoT μ alg pred :=
  le_antisymm (iInf₂_le_of_le (symmetrizeTypeII (condPredKernel μ alg pred))
    (symmetrizeTypeII_condPredKernel_mem_typeIIPriorSet μ alg pred)
    (expectedLabelKL_symmetrizeTypeII_eq_condMutualInfoT μ alg pred).le)
    (le_iInf₂ fun _ hQ ↦ condMutualInfoT_le_expectedLabelKL_of_mem_typeIIPriorSet μ alg pred hQ)

/-- Uniform cardinality upper bound $I(\mathbf{T}; \hat{Y}^{2n} \mid Y^{2n}) \le \log(K^{2n})$. -/
theorem condMutualInfoT_le_ofReal_log_card :
    condMutualInfoT μ alg pred ≤
      ENNReal.ofReal (Real.log (Fintype.card (Fin (2 * n) → Fin K))) := by
  let := nonempty_fin_of_prob μ
  let u₀ : Measure (Fin K) := ProbabilityTheory.uniformOn Set.univ
  have hQ : constPiPrior n (Fin K) u₀ ∈ typeIIPriorSet n (Fin K) (Fin K) :=
    mem_typeIIPriorSet.mpr ⟨inferInstance, isTypeIISymmetric_constPiPrior u₀⟩
  refine (condMutualInfoT_le_expectedLabelKL_of_mem_typeIIPriorSet μ alg pred hQ).trans ?_
  refine (lintegral_mono fun y2n ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  rw [constPiPrior_apply, pi_uniformOn_eq_uniformOn_univ (2 * n) K]
  exact klDiv_uniformOn_univ_le_log_card _

/-- Finiteness of the conditional mutual information $I(\mathbf{T}; \hat{Y}^{2n} \mid Y^{2n})$. -/
theorem condMutualInfoT_ne_top : condMutualInfoT μ alg pred ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (condMutualInfoT_le_ofReal_log_card μ alg pred)

end VariationalTypeII

/-! ### 2. Empirical Error Rates, Symmetrization, and Type-II In-Expectation Bounds -/

private lemma coe_ennreal_eq_coe_toReal {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    (a : EReal) = (a.toReal : EReal) := by
  rw [← ENNReal.coe_toNNReal ha, ENNReal.coe_toReal]; norm_cast

private lemma measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t) : P.real s ≤ P.real t := by
  have hsub : s \ t ⊆ {ω | ¬(ω ∈ s → ω ∈ t)} := fun _ ⟨h1, h2⟩ h12 ↦ h2 (h12 h1)
  have hnull : P (s \ t) = 0 := measure_mono_null hsub (ae_iff.mp h)
  have hu : s ⊆ t ∪ (s \ t) := fun ω hω ↦ by
    by_cases hωt : ω ∈ t
    · exact Or.inl hωt
    · exact Or.inr ⟨hω, hωt⟩
  exact ENNReal.toReal_mono (measure_ne_top P t)
    ((measure_mono hu).trans ((measure_union_le t (s \ t)).trans_eq (by rw [hnull, add_zero])))

private lemma continuous_hDNatsPos : Continuous (fun p : ℝ × ℝ ↦ hDNatsPos p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ hDNatsPos p.1 p.2) = fun p ↦ if p.2 ≤ p.1 then hDNats p.1 p.2 else 0
    from funext fun p ↦ hDNatsPos_def p.1 p.2]
  exact Continuous.if_le continuous_hDNats continuous_const continuous_snd continuous_fst
    fun p hp ↦ by rw [hp, hDNats_self]

private def errBoolVec {m K : ℕ} (y yhat : Fin m → Fin K) : Fin m → Bool :=
  fun k ↦ decide (y k ≠ yhat k)

private def halfErrBy {n m K : ℕ} (idx : Fin n → Fin m) (ym yhatm : Fin m → Fin K) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, if ym (idx i) ≠ yhatm (idx i) then (1 : ℝ) else 0

private abbrev halfErr₁ (n : ℕ) {K : ℕ} := halfErrBy (K := K) (idx₁ n)
private abbrev halfErr₂ (n : ℕ) {K : ℕ} := halfErrBy (K := K) (idx₂ n)

private lemma halfErrBy_mem_Icc {n m K : ℕ} (idx : Fin n → Fin m) (ym yhatm : Fin m → Fin K) :
    halfErrBy idx ym yhatm ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num), ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [halfErrBy]
  · have hsum : (∑ i : Fin n, if ym (idx i) ≠ yhatm (idx i) then (1 : ℝ) else 0) ≤ n :=
      (Finset.sum_le_sum (g := fun _ : Fin n ↦ (1 : ℝ)) fun _ _ ↦ by
        split_ifs <;> norm_num).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
      (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'))

private lemma halfErr₁_permuteVec_eq_firstHalfTrueCount {n K : ℕ}
    (y2n yhat2n : Fin (2 * n) → Fin K) (π : Equiv.Perm (Fin (2 * n))) :
    halfErr₁ n (permuteVec π y2n) (permuteVec π yhat2n) =
      (firstHalfTrueCount n (errBoolVec y2n yhat2n) π : ℝ) / n := by
  rw [halfErr₁, halfErrBy, firstHalfTrueCount_def, div_eq_inv_mul]; congr 1
  rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (Fin.castLE (by omega) i : Fin (2 * n)) = idx₁ n i from
    Fin.ext (by rw [Fin.val_castLE, val_idx₁])]; simp [errBoolVec, permuteVec_apply]

private lemma halfErr₂_permuteVec_eq_secondHalfTrueCount {n K : ℕ}
    (y2n yhat2n : Fin (2 * n) → Fin K) (π : Equiv.Perm (Fin (2 * n))) :
    halfErr₂ n (permuteVec π y2n) (permuteVec π yhat2n) =
      (secondHalfTrueCount n (errBoolVec y2n yhat2n) π : ℝ) / n := by
  rw [halfErr₂, halfErrBy, secondHalfTrueCount_def, div_eq_inv_mul]; congr 1
  rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show ((Fin.natAdd n i).cast (Nat.two_mul n).symm : Fin (2 * n)) = idx₂ n i from
    Fin.ext (by rw [Fin.val_cast, Fin.val_natAdd, val_idx₂, Nat.add_comm])]
  simp [errBoolVec, permuteVec_apply]

private lemma integral_halfErr_predVecKernel {X W : Type*} {n K : ℕ}
    [MeasurableSpace X] [MeasurableSpace W] (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (s s' : Fin n → X × Fin K) (w : W) :
    (∫ yhat2n, halfErr₁ n (concatVec (fun i ↦ (s i).2) (fun i ↦ (s' i).2)) yhat2n
        ∂(predVecKernel pred (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1), w)) =
      empiricalRisk pred s w) ∧
    (∫ yhat2n, halfErr₂ n (concatVec (fun i ↦ (s i).2) (fun i ↦ (s' i).2)) yhat2n
        ∂(predVecKernel pred (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1), w)) =
      empiricalRisk pred s' w) := by
  let μ2n : Fin (2 * n) → Measure (Fin K) :=
    fun k ↦ pred (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1) k, w)
  have coord (k : Fin (2 * n)) (y₀ : Fin K) :
      ∫ yhat2n, (if y₀ ≠ yhat2n k then (1 : ℝ) else 0) ∂(Measure.pi μ2n) =
        ∫ yhat, (if y₀ ≠ yhat then (1 : ℝ) else 0) ∂(μ2n k) := by
    have hm := integral_map (μ := Measure.pi μ2n) (φ := Function.eval k)
      (f := fun yhat : Fin K ↦ if y₀ ≠ yhat then (1 : ℝ) else 0)
      (measurable_pi_apply _).aemeasurable Integrable.of_finite.aestronglyMeasurable
    rw [(MeasureTheory.measurePreserving_eval μ2n k).map_eq] at hm; exact hm.symm
  constructor <;> {
    rw [predVecKernel_apply]; change ∫ yhat2n, (n : ℝ)⁻¹ * ∑ i : Fin n, _ ∂(Measure.pi μ2n) = _
    rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite,
      empiricalRisk_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coord]; simp [μ2n, predLoss_def] }

private lemma integral_bind_fintype {Ω F : Type*} [MeasurableSpace Ω] [Finite F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (κ : Ω → Measure F) (hκ_prob : ∀ ω, IsProbabilityMeasure (κ ω))
    (hκ : Measurable κ) (g : F → ℝ) :
    ∫ x, g x ∂(ν.bind κ) = ∫ ω, (∫ x, g x ∂(κ ω)) ∂ν := by
  let := Fintype.ofFinite F
  have : IsProbabilityMeasure (ν.bind κ) :=
    isProbabilityMeasure_bind hκ.aemeasurable (Filter.Eventually.of_forall hκ_prob)
  rw [integral_fintype Integrable.of_finite]
  have hsing : ∀ x : F, (ν.bind κ).real {x} • g x = ∫ ω, (κ ω).real {x} * g x ∂ν := fun x ↦ by
    have hm : Measurable fun ω ↦ κ ω {x} :=
      (Measure.measurable_coe (measurableSet_singleton x)).comp hκ
    rw [smul_eq_mul, Measure.real, Measure.bind_apply (measurableSet_singleton x) hκ.aemeasurable,
      integral_mul_const]; congr 1
    exact (integral_toReal hm.aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ measure_lt_top (κ ω) {x})).symm
  simp_rw [hsing]
  rw [← integral_finsetSum Finset.univ fun x _ ↦ by
    have hm : Measurable fun ω ↦ (κ ω).real {x} * g x :=
      (ENNReal.measurable_toReal.comp
        ((Measure.measurable_coe (measurableSet_singleton x)).comp hκ)).mul measurable_const
    exact Integrable.of_bound hm.aestronglyMeasurable |g x|
      (Filter.Eventually.of_forall fun ω ↦ by
        have := hκ_prob ω; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
        exact mul_le_of_le_one_left (abs_nonneg _)
          ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have := hκ_prob ω; dsimp only; rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul]

private lemma integral_halfErr_compProd_condPredKernel {X W : Type*} {n K : ℕ}
    [MeasurableSpace X] [MeasurableSpace W] (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n) :
    (∫ yyhat, halfErr₂ n yyhat.1 yyhat.2
        ∂(labelVecMeasure μ (2 * n) ⊗ₘ condPredKernel μ alg pred) =
      ∫ sw, populationRisk μ pred sw.2 ∂(trainModelMeasure μ alg)) ∧
    (∫ yyhat, halfErr₁ n yyhat.1 yyhat.2
        ∂(labelVecMeasure μ (2 * n) ⊗ₘ condPredKernel μ alg pred) =
      ∫ sw, empiricalRisk pred sw.1 sw.2 ∂(trainModelMeasure μ alg)) := by
  let projX : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) → (Fin (2 * n) → X) × W :=
    fun q ↦ (concatVec (fun i ↦ (q.2.1 i).1) (fun i ↦ (q.1 i).1), q.2.2)
  let projY : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) → Fin (2 * n) → Fin K :=
    fun q ↦ concatVec (fun i ↦ (q.2.1 i).2) (fun i ↦ (q.1 i).2)
  let κ : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) →
      Measure ((Fin (2 * n) → Fin K) × (Fin (2 * n) → Fin K)) :=
    fun q ↦ (predVecKernel pred (projX q)).map (fun yhat2n ↦ (projY q, yhat2n))
  have hκ_prob : ∀ q, IsProbabilityMeasure (κ q) := fun _ ↦ isProb_map _ (by fun_prop)
  have hκ_meas : Measurable κ := by
    let κX := (predVecKernel pred).comap projX (by fun_prop)
    have : IsMarkovKernel κX := ⟨fun _ ↦ by rw [Kernel.comap_apply]; infer_instance⟩
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    rw [show (fun q ↦ κ q S) =
        fun q ↦ ∫⁻ yhat2n, (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (projY q, yhat2n)) ∂(κX q) by
      ext q; have hp : Measurable fun yhat2n : Fin (2 * n) → Fin K ↦ (projY q, yhat2n) := by
        fun_prop
      rw [Measure.map_apply hp hS, Kernel.comap_apply, lintegral_indicator_const_comp hp hS,
        one_mul]]
    exact Measurable.lintegral_kernel_prod_right
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator (hS.preimage (by fun_prop)))
  constructor
  · rw [compProd_condPredKernel_eq,
      integral_bind_fintype (ghostTrainModelMeasure μ alg) κ hκ_prob hκ_meas]
    simp_rw [show ∀ q, ∫ x, halfErr₂ n x.1 x.2 ∂(κ q) = empiricalRisk pred q.1 q.2.2 from fun q ↦
      (integral_map (by fun_prop) Integrable.of_finite.aestronglyMeasurable).trans
        (integral_halfErr_predVecKernel pred q.2.1 q.1 q.2.2).2]
    rw [ghostTrainModelMeasure_def, integral_prod_symm _
      (integrable_empiricalRisk pred measurable_fst measurable_snd.snd)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun sw ↦
      integral_empiricalRisk_eq_populationRisk μ pred hn sw.2)
  · rw [compProd_condPredKernel_eq,
      integral_bind_fintype (ghostTrainModelMeasure μ alg) κ hκ_prob hκ_meas]
    simp_rw [show ∀ q, ∫ x, halfErr₁ n x.1 x.2 ∂(κ q) = empiricalRisk pred q.2.1 q.2.2 from fun q ↦
      (integral_map (by fun_prop) Integrable.of_finite.aestronglyMeasurable).trans
        (integral_halfErr_predVecKernel pred q.2.1 q.1 q.2.2).1]
    rw [ghostTrainModelMeasure_def, integral_prod _
      (integrable_empiricalRisk pred measurable_snd.fst measurable_snd.snd)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma measurable_kernel_fintype_integral {V : Type*} {n K : ℕ} [MeasurableSpace V]
    (Q : Kernel (Fin (2 * n) → V) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (lbl : V → Fin K) (hlbl : Measurable lbl)
    (G : (Fin (2 * n) → Fin K) → (Fin (2 * n) → Fin K) → ℝ) :
    Measurable fun v2n : Fin (2 * n) → V ↦ ∫ yhat2n, G (fun k ↦ lbl (v2n k)) yhat2n ∂(Q v2n) := by
  rw [show (fun v2n : Fin (2 * n) → V ↦ ∫ yhat2n, G (fun k ↦ lbl (v2n k)) yhat2n ∂(Q v2n)) =
      fun v2n ↦ ∑ yhat2n, (Q v2n).real {yhat2n} * G (fun k ↦ lbl (v2n k)) yhat2n by
    ext v2n; rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul]]
  refine Finset.measurable_sum _ fun yhat2n _ ↦
    (ENNReal.measurable_toReal.comp (Q.measurable_coe (measurableSet_singleton yhat2n))).mul ?_
  exact (measurable_of_countable (fun y2n : Fin (2 * n) → Fin K ↦ G y2n yhat2n)).comp
    (measurable_pi_iff.mpr fun k ↦ hlbl.comp (measurable_pi_apply k))

private lemma integral_pi_typeIISymmetric_le_of_permAvg_le {V : Type*} {n K : ℕ}
    [MeasurableSpace V] (ν : Measure V) [IsProbabilityMeasure ν]
    (Q : Kernel (Fin (2 * n) → V) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hQ : IsTypeIISymmetric Q) (lbl : V → Fin K) (hlbl : Measurable lbl)
    (H : (Fin (2 * n) → Fin K) → (Fin (2 * n) → Fin K) → ℝ)
    (C B : ℝ) (hH_nn : ∀ y yhat, 0 ≤ H y yhat) (hH_le : ∀ y yhat, H y yhat ≤ C)
    (hperm : ∀ y yhat : Fin (2 * n) → Fin K,
      (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (2 * n)), H (permuteVec π y) (permuteVec π yhat) ≤ B) :
    ∫ v2n, (∫ yhat2n, H (fun k ↦ lbl (v2n k)) yhat2n ∂(Q v2n))
        ∂(Measure.pi fun _ : Fin (2 * n) ↦ ν) ≤ B := by
  set ν2n : Measure (Fin (2 * n) → V) := Measure.pi fun _ : Fin (2 * n) ↦ ν
  let gπ (π : Equiv.Perm (Fin (2 * n))) (v2n : Fin (2 * n) → V) : ℝ :=
    ∫ yhat2n, H (permuteVec π (fun k ↦ lbl (v2n k))) (permuteVec π yhat2n) ∂(Q v2n)
  have hgπ_meas : ∀ π, Measurable (gπ π) := fun π ↦
    measurable_kernel_fintype_integral Q lbl hlbl (fun y yh ↦ H (permuteVec π y) (permuteVec π yh))
  have hgπ_int : ∀ π, Integrable (gπ π) ν2n := fun π ↦
    Integrable.of_bound (hgπ_meas π).aestronglyMeasurable C (Filter.Eventually.of_forall fun v2n ↦
      by rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ hH_nn _ _)]
         exact (integral_mono Integrable.of_finite (integrable_const C)
           fun _ ↦ hH_le _ _).trans_eq (by simp))
  have hπ_eq : ∀ π : Equiv.Perm (Fin (2 * n)), ∫ v2n, gπ 1 v2n ∂ν2n = ∫ v2n, gπ π v2n ∂ν2n :=
    fun π ↦ by
      have hmp : ν2n.map (permuteVec π) = ν2n := map_permuteVec_pi_const ν π
      conv_lhs => rw [← hmp]
      rw [integral_map (measurable_permuteVec π).aemeasurable (hgπ_meas 1).aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v2n ↦ ?_)
      dsimp [gπ]; rw [isTypeIISymmetric_def] at hQ
      rw [← hQ π v2n, integral_map (measurable_permuteVec π).aemeasurable
        Integrable.of_finite.aestronglyMeasurable]; simp only [permuteVec_def, Equiv.Perm.one_apply]
  let gAvg : (Fin (2 * n) → V) → ℝ := fun v2n ↦
    ∫ yhat2n, ((Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin (2 * n)),
      H (permuteVec π (fun k ↦ lbl (v2n k))) (permuteVec π yhat2n)) ∂(Q v2n)
  have hgAvg_eq : ∀ v2n, gAvg v2n = (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (2 * n)), gπ π v2n := fun v2n ↦ by
    dsimp [gAvg, gπ]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hgAvg_meas : Measurable gAvg := measurable_kernel_fintype_integral Q lbl hlbl
    (fun y yhat ↦ (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (2 * n)), H (permuteVec π y) (permuteVec π yhat))
  have hgAvg_le : ∀ v2n, gAvg v2n ≤ B := fun v2n ↦
    (integral_mono Integrable.of_finite (integrable_const B)
      (hperm (fun k ↦ lbl (v2n k)))).trans_eq (by simp)
  have hgAvg_int : Integrable gAvg ν2n :=
    Integrable.of_bound hgAvg_meas.aestronglyMeasurable (max B 0)
      (Filter.Eventually.of_forall fun v2n ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg
          (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ hH_nn _ _))]
        exact (hgAvg_le v2n).trans (le_max_left B 0))
  have h1 : ∫ v2n, (∫ yhat2n, H (fun k ↦ lbl (v2n k)) yhat2n ∂(Q v2n)) ∂ν2n =
      ∫ v2n, gπ 1 v2n ∂ν2n := integral_congr_ae (Filter.Eventually.of_forall fun v2n ↦ by
    dsimp [gπ]; simp only [permuteVec_def, Equiv.Perm.one_apply])
  rw [h1, show ∫ v2n, gπ 1 v2n ∂ν2n = ∫ v2n, gAvg v2n ∂ν2n by
    simp_rw [hgAvg_eq]; rw [integral_const_mul, integral_finsetSum Finset.univ fun π _ ↦ hgπ_int π]
    simp_rw [← hπ_eq]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]]
  exact (integral_mono hgAvg_int (integrable_const B) hgAvg_le).trans_eq (by simp)

private lemma permAvg_exp_hDNatsPos_swapped_eq {n K : ℕ} (y2n yhat2n : Fin (2 * n) → Fin K) :
    (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin (2 * n)),
        Real.exp ((n : ℝ) * hDNatsPos (halfErr₁ n (permuteVec π y2n) (permuteVec π yhat2n))
          (halfErr₂ n (permuteVec π y2n) (permuteVec π yhat2n))) =
      hypergeomExpHDNatsPos n #{k : Fin (2 * n) | errBoolVec y2n yhat2n k = true} := by
  let σ₀ : Equiv.Perm (Fin (2 * n)) := swapPerm (fun _ : Fin n ↦ true)
  rw [show ∑ π : Equiv.Perm (Fin (2 * n)),
      Real.exp ((n : ℝ) * hDNatsPos (halfErr₁ n (permuteVec π y2n) (permuteVec π yhat2n))
        (halfErr₂ n (permuteVec π y2n) (permuteVec π yhat2n))) =
      ∑ π : Equiv.Perm (Fin (2 * n)),
        Real.exp ((n : ℝ) * hDNatsPos (halfErr₂ n (permuteVec π y2n) (permuteVec π yhat2n))
          (halfErr₁ n (permuteVec π y2n) (permuteVec π yhat2n))) by
    rw [← Equiv.sum_comp (Equiv.mulRight σ₀)]; refine Finset.sum_congr rfl fun π _ ↦ ?_
    dsimp; congr 3 <;> simp [halfErr₁, halfErr₂, halfErrBy, σ₀, permuteVec_apply]]
  simp_rw [halfErr₂_permuteVec_eq_secondHalfTrueCount, halfErr₁_permuteVec_eq_firstHalfTrueCount]
  exact permAvg_exp_hDNatsPos_eq_hypergeomExpHDNatsPos n (errBoolVec y2n yhat2n)

private lemma le_toReal_of_ofReal_le {x : ℝ} {a : ℝ≥0∞} (ha : a ≠ ⊤)
    (h : ENNReal.ofReal x ≤ a) : x ≤ a.toReal := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans ENNReal.toReal_nonneg
  · exact (ENNReal.toReal_ofReal hx.le).symm.trans_le (ENNReal.toReal_mono ha h)

private lemma card_errBoolVec_le (n : ℕ) {K : ℕ} (y2n yhat2n : Fin (2 * n) → Fin K) :
    #{k : Fin (2 * n) | errBoolVec y2n yhat2n k = true} ≤ 2 * n :=
  (Finset.card_filter_le Finset.univ _).trans_eq (by simp)

private lemma jensen_dv_step {n K : ℕ}
    (M_post M_prior : Measure ((Fin (2 * n) → Fin K) × (Fin (2 * n) → Fin K)))
    [IsProbabilityMeasure M_post] [IsProbabilityMeasure M_prior]
    (eA eB : (Fin (2 * n) → Fin K) → (Fin (2 * n) → Fin K) → ℝ)
    (heA : ∀ y yh, eA y yh ∈ Set.Icc (0 : ℝ) 1) (heB : ∀ y yh, eB y yh ∈ Set.Icc (0 : ℝ) 1)
    {pA pB : ℝ} (hpA : ∫ yyh, eA yyh.1 yyh.2 ∂M_post = pA)
    (hpB : ∫ yyh, eB yyh.1 yyh.2 ∂M_post = pB)
    (hkl_fin : klDiv M_post M_prior ≠ ⊤) (hn_pos : (0 : ℝ) < n)
    (hmgf : ∫ yyh, Real.exp ((n : ℝ) * hDNatsPos (eA yyh.1 yyh.2) (eB yyh.1 yyh.2)) ∂M_prior ≤
      (n : ℝ)) :
    (n : ℝ) * hDNatsPos pA pB ≤ (klDiv M_post M_prior).toReal + Real.log (n : ℝ) := by
  have hjensen := convexOn_hDNatsPos.map_integral_le continuous_hDNatsPos.continuousOn
    (isClosed_Icc.prod isClosed_Icc)
    (f := fun yyh : (Fin (2 * n) → Fin K) × (Fin (2 * n) → Fin K) ↦
      (eA yyh.1 yyh.2, eB yyh.1 yyh.2))
    (Filter.Eventually.of_forall fun yyh ↦ ⟨heA yyh.1 yyh.2, heB yyh.1 yyh.2⟩)
    (Integrable.of_finite (μ := M_post)) (Integrable.of_finite (μ := M_post))
  rw [integral_pair Integrable.of_finite Integrable.of_finite, hpA, hpB] at hjensen
  let f : (Fin (2 * n) → Fin K) × (Fin (2 * n) → Fin K) → ℝ :=
    fun yyh ↦ (n : ℝ) * hDNatsPos (eA yyh.1 yyh.2) (eB yyh.1 yyh.2)
  have hj : (n : ℝ) * hDNatsPos pA pB ≤ ∫ yyh, f yyh ∂M_post := by
    have hm := mul_le_mul_of_nonneg_left hjensen hn_pos.le; rwa [← integral_const_mul] at hm
  have hdv := le_toReal_of_ofReal_le hkl_fin
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := M_post) (ν := M_prior)
      (f := f) Integrable.of_finite Integrable.of_finite)
  linarith [Real.log_le_log (integral_exp_pos (μ := M_prior) Integrable.of_finite) hmgf]

section TypeIIExpectationBounds
variable {X W : Type*} {n K : ℕ} [MeasurableSpace X] [MeasurableSpace W]
  (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
  (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
  (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]

/-- **Fixed-prior Type-II in-expectation bound (in `ℝ`, finite KL)** for $n \ge 7$. -/
theorem label_gen_bound_typeII_prior {Q : Kernel (Fin (2 * n) → Fin K) (Fin (2 * n) → Fin K)}
    (hQ : Q ∈ typeIIPriorSet n (Fin K) (Fin K)) (hn : 7 ≤ n)
    (hfin : ∫⁻ y2n, klDiv (condPredKernel μ alg pred y2n) (Q y2n)
      ∂(labelVecMeasure μ (2 * n)) ≠ ⊤) :
    (n : ℝ) * Real.log 2 *
        hD (∫ sw, populationRisk μ pred sw.2 ∂(trainModelMeasure μ alg))
          (∫ sw, empiricalRisk pred sw.1 sw.2 ∂(trainModelMeasure μ alg)) ≤
      (∫⁻ y2n, klDiv (condPredKernel μ alg pred y2n) (Q y2n)
        ∂(labelVecMeasure μ (2 * n))).toReal + Real.log (n : ℝ) := by
  rw [mem_typeIIPriorSet] at hQ; let := hQ.1
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  set p' := ∫ sw, populationRisk μ pred sw.2 ∂(trainModelMeasure μ alg)
  set p := ∫ sw, empiricalRisk pred sw.1 sw.2 ∂(trainModelMeasure μ alg)
  rw [mul_assoc, ← hDNats_eq_log_two_mul_hD]
  set M_post := labelVecMeasure μ (2 * n) ⊗ₘ condPredKernel μ alg pred
  set M_prior := labelVecMeasure μ (2 * n) ⊗ₘ Q
  have hkl_eq : klDiv M_post M_prior =
      ∫⁻ y2n, klDiv (condPredKernel μ alg pred y2n) (Q y2n) ∂(labelVecMeasure μ (2 * n)) :=
    TauCeti.klDiv_compProd_right
  have hexp_eq := integral_halfErr_compProd_condPredKernel μ alg pred hn_pos
  have hexp_bd (idxA idxB : Fin n → Fin (2 * n)) (y yh : Fin (2 * n) → Fin K) :
      Real.exp ((n : ℝ) * hDNatsPos (halfErrBy idxA y yh) (halfErrBy idxB y yh)) ≤
        Real.exp ((n : ℝ) * (2 * Real.log 2)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((hDNatsPos_le_hDNats (halfErrBy_mem_Icc _ y yh) (halfErrBy_mem_Icc _ y yh)).trans
        (hDNats_le_two_mul_log_two (halfErrBy_mem_Icc _ y yh) (halfErrBy_mem_Icc _ y yh)))
      hn_rpos.le)
  rw [← hkl_eq]
  rcases le_total p p' with hle | hle
  · rw [← hDNatsPos_eq_of_le hle]
    refine jensen_dv_step M_post M_prior (halfErr₂ n) (halfErr₁ n) (halfErrBy_mem_Icc _)
      (halfErrBy_mem_Icc _) hexp_eq.1 hexp_eq.2 (hkl_eq.symm ▸ hfin) hn_rpos ?_
    rw [Measure.integral_compProd Integrable.of_finite, labelVecMeasure_def]
    exact integral_pi_typeIISymmetric_le_of_permAvg_le (labelMarginal μ) Q hQ.2 id measurable_id _
      _ (n : ℝ) (fun _ _ ↦ (Real.exp_pos _).le) (hexp_bd _ _) fun y yh ↦ by
        simp_rw [halfErr₂_permuteVec_eq_secondHalfTrueCount,
          halfErr₁_permuteVec_eq_firstHalfTrueCount]
        rw [permAvg_exp_hDNatsPos_eq_hypergeomExpHDNatsPos]
        exact hypergeomExpHDNatsPos_le_nat hn (card_errBoolVec_le n y yh)
  · rw [hDNats_comm p' p, ← hDNatsPos_eq_of_le hle]
    refine jensen_dv_step M_post M_prior (halfErr₁ n) (halfErr₂ n) (halfErrBy_mem_Icc _)
      (halfErrBy_mem_Icc _) hexp_eq.2 hexp_eq.1 (hkl_eq.symm ▸ hfin) hn_rpos ?_
    rw [Measure.integral_compProd Integrable.of_finite, labelVecMeasure_def]
    exact integral_pi_typeIISymmetric_le_of_permAvg_le (labelMarginal μ) Q hQ.2 id measurable_id _
      _ (n : ℝ) (fun _ _ ↦ (Real.exp_pos _).le) (hexp_bd _ _) fun y yh ↦ by
        rw [permAvg_exp_hDNatsPos_swapped_eq]
        exact hypergeomExpHDNatsPos_le_nat hn (card_errBoolVec_le n y yh)

/-- **Fixed-prior Type-II in-expectation bound (in `EReal`, unconditional)** for $n \ge 7$. -/
theorem label_gen_bound_typeII_prior_ereal {Q : Kernel (Fin (2 * n) → Fin K) (Fin (2 * n) → Fin K)}
    (hQ : Q ∈ typeIIPriorSet n (Fin K) (Fin K)) (hn : 7 ≤ n) :
    (((n : ℝ) * Real.log 2 *
        hD (∫ sw, populationRisk μ pred sw.2 ∂(trainModelMeasure μ alg))
          (∫ sw, empiricalRisk pred sw.1 sw.2 ∂(trainModelMeasure μ alg)) : ℝ) : EReal) ≤
      ((∫⁻ y2n, klDiv (condPredKernel μ alg pred y2n) (Q y2n)
        ∂(labelVecMeasure μ (2 * n)) : ℝ≥0∞) : EReal) + (Real.log (n : ℝ) : EReal) := by
  by_cases hfin : ∫⁻ y2n, klDiv (condPredKernel μ alg pred y2n) (Q y2n)
      ∂(labelVecMeasure μ (2 * n)) = ⊤
  · rw [hfin, EReal.coe_ennreal_top, EReal.top_add_coe]; exact le_top
  · rw [coe_ennreal_eq_coe_toReal hfin, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact label_gen_bound_typeII_prior μ alg pred hQ hn hfin

/-- **Sharp Type-II in-expectation generalization bound for $n \ge 7$ (in `hD` with $\log 2$)**. -/
theorem label_gen_bound_typeII_ge_seven (hn : 7 ≤ n) :
    (n : ℝ) * Real.log 2 *
        hD (∫ sw, populationRisk μ pred sw.2 ∂(trainModelMeasure μ alg))
          (∫ sw, empiricalRisk pred sw.1 sw.2 ∂(trainModelMeasure μ alg)) ≤
      (condMutualInfoT μ alg pred).toReal + Real.log (n : ℝ) := by
  have hfin : ∫⁻ y2n, klDiv (condPredKernel μ alg pred y2n)
      (symmetrizeTypeII (condPredKernel μ alg pred) y2n) ∂(labelVecMeasure μ (2 * n)) ≠ ⊤ := by
    rw [expectedLabelKL_symmetrizeTypeII_eq_condMutualInfoT]
    exact condMutualInfoT_ne_top μ alg pred
  have h := label_gen_bound_typeII_prior μ alg pred
    (symmetrizeTypeII_condPredKernel_mem_typeIIPriorSet μ alg pred) hn hfin
  rwa [expectedLabelKL_symmetrizeTypeII_eq_condMutualInfoT] at h

/-- **Repaired Type-II in-expectation generalization bound for $n \ge 10$**:
$n (\log 2) h_D(\mathbb{E}[\mathcal{L}(W)], \mathbb{E}[\hat{\mathcal{L}}(S, W)]) \le
I(\mathbf{T}; \hat{Y}^{2n} \mid Y^{2n}) + \log n$. -/
theorem label_gen_bound_typeII (hn : 10 ≤ n) :
    (n : ℝ) * Real.log 2 *
        hD (∫ sw, populationRisk μ pred sw.2 ∂(trainModelMeasure μ alg))
          (∫ sw, empiricalRisk pred sw.1 sw.2 ∂(trainModelMeasure μ alg)) ≤
      (condMutualInfoT μ alg pred).toReal + Real.log (n : ℝ) :=
  label_gen_bound_typeII_ge_seven μ alg pred (by omega)

/-- **Type-II in-expectation generalization bound in `hDNats` ($n \ge 7$)**. -/
theorem label_gen_bound_typeII_hDNats (hn : 7 ≤ n) :
    (n : ℝ) *
        hDNats (∫ sw, populationRisk μ pred sw.2 ∂(trainModelMeasure μ alg))
          (∫ sw, empiricalRisk pred sw.1 sw.2 ∂(trainModelMeasure μ alg)) ≤
      (condMutualInfoT μ alg pred).toReal + Real.log (n : ℝ) := by
  rw [hDNats_eq_log_two_mul_hD, ← mul_assoc]; exact label_gen_bound_typeII_ge_seven μ alg pred hn

/-- **Type-II in-expectation bound with infimum over `typeIIPriorSet` ($n \ge 7$)**. -/
theorem label_gen_bound_typeII_iInf (hn : 7 ≤ n) :
    (n : ℝ) * Real.log 2 *
        hD (∫ sw, populationRisk μ pred sw.2 ∂(trainModelMeasure μ alg))
          (∫ sw, empiricalRisk pred sw.1 sw.2 ∂(trainModelMeasure μ alg)) ≤
      (⨅ Q ∈ typeIIPriorSet n (Fin K) (Fin K),
        ∫⁻ y2n, klDiv (condPredKernel μ alg pred y2n) (Q y2n)
          ∂(labelVecMeasure μ (2 * n))).toReal + Real.log (n : ℝ) := by
  rw [iInf_typeIIPriorSet_expectedLabelKL_eq_condMutualInfoT]
  exact label_gen_bound_typeII_ge_seven μ alg pred hn

/-- **Quadratic Pinsker corollary for Type-II priors ($n \ge 7$)**. -/
theorem abs_integral_genError_le_typeII (hn : 7 ≤ n) :
    |∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg)| ≤
      √(((condMutualInfoT μ alg pred).toReal + Real.log (n : ℝ)) / (n : ℝ)) := by
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set p' := ∫ sw, populationRisk μ pred sw.2 ∂(trainModelMeasure μ alg)
  set p := ∫ sw, empiricalRisk pred sw.1 sw.2 ∂(trainModelMeasure μ alg)
  have hp' : p' ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨integral_nonneg fun sw ↦ populationRisk_nonneg μ pred sw.2,
      (integral_mono (integrable_populationRisk μ pred measurable_snd) (integrable_const 1)
        fun sw ↦ populationRisk_le_one μ pred sw.2).trans_eq (by simp)⟩
  have hp : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨integral_nonneg fun sw ↦ empiricalRisk_nonneg pred sw.1 sw.2,
      (integral_mono (integrable_empiricalRisk pred measurable_fst measurable_snd)
        (integrable_const 1) fun sw ↦ empiricalRisk_le_one pred sw.1 sw.2).trans_eq (by simp)⟩
  have hgen : ∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) = p' - p := by
    simp_rw [genError_def]
    exact integral_sub (integrable_populationRisk μ pred measurable_snd)
      (integrable_empiricalRisk pred measurable_fst measurable_snd)
  rw [hgen, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ((le_div_iff₀ hn_rpos).mpr ?_)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (sq_sub_le_hDNats hp' hp) hn_rpos.le).trans
    (label_gen_bound_typeII_hDNats μ alg pred hn)

/-- **Realizable-case $\mathcal{O}(1/n)$ expected risk bound ($n \ge 7$)**. -/
theorem populationRisk_le_typeII_of_empiricalRisk_zero (hn : 7 ≤ n)
    (hemp : ∫ sw, empiricalRisk pred sw.1 sw.2 ∂(trainModelMeasure μ alg) = 0) :
    ∫ sw, populationRisk μ pred sw.2 ∂(trainModelMeasure μ alg) ≤
      ((condMutualInfoT μ alg pred).toReal + Real.log (n : ℝ)) / ((n : ℝ) * Real.log 2) := by
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set p' := ∫ sw, populationRisk μ pred sw.2 ∂(trainModelMeasure μ alg)
  have hp' : p' ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨integral_nonneg fun sw ↦ populationRisk_nonneg μ pred sw.2,
      (integral_mono (integrable_populationRisk μ pred measurable_snd) (integrable_const 1)
        fun sw ↦ populationRisk_le_one μ pred sw.2).trans_eq (by simp)⟩
  rw [le_div_iff₀ (mul_pos hn_rpos hlog2), mul_comm p']
  have hbound := label_gen_bound_typeII_ge_seven μ alg pred hn; rw [hemp] at hbound
  exact (mul_le_mul_of_nonneg_left (le_hD_zero_right hp') (mul_pos hn_rpos hlog2).le).trans hbound

end TypeIIExpectationBounds

/-! ### 3. Type-II High-Probability Tail Bounds and Realizable Corollary -/

private lemma map_concatVec_ghostTrainModelMeasure {X W : Type*} {n K : ℕ}
    [MeasurableSpace X] [MeasurableSpace W] (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg] :
    (ghostTrainModelMeasure μ alg).map (fun p ↦ concatVec p.2.1 p.1) =
      Measure.pi fun _ : Fin (2 * n) ↦ μ := by
  have hcomp : (fun p : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) ↦ concatVec p.2.1 p.1) =
      (fun ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K) ↦ concatVec ss'.1 ss'.2) ∘
        Prod.swap ∘ (Prod.map id Prod.fst) := rfl
  rw [hcomp, ← Measure.map_map measurable_concatVec (measurable_swap.comp
      (measurable_id.prodMap measurable_fst)),
    ← Measure.map_map measurable_swap (measurable_id.prodMap measurable_fst),
    ghostTrainModelMeasure_def, ← Measure.map_prod_map _ _ measurable_id measurable_fst,
    Measure.map_id, trainModelMeasure_def, ← Measure.fst, Measure.fst_compProd,
    Measure.prod_swap, sampleMeasure_def, map_concatVec_prod_pi]

private lemma typeII_tail_bound_core {X W : Type*} {n K : ℕ}
    [MeasurableSpace X] [MeasurableSpace W] (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (Q : Kernel (Fin (2 * n) → X × Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hQ : IsTypeIISymmetric Q) (Φ : ℝ → ℝ → ℝ)
    (hΦ_cvx : ConvexOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (fun u ↦ Φ u.1 u.2))
    (hΦ_cont : Continuous (fun u : ℝ × ℝ ↦ Φ u.1 u.2))
    (M : ℝ) (hΦ_le : ∀ x' ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, |Φ x' x| ≤ M)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hperm : ∀ e : Fin (2 * n) → Bool, (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (2 * n)), Real.exp ((n : ℝ) *
        Φ ((secondHalfTrueCount n e π : ℝ) / n) ((firstHalfTrueCount n e π : ℝ) / n)) ≤ B) :
    1 - δ ≤ (ghostTrainModelMeasure μ alg).real
      {p | (((n : ℝ) * Φ (empiricalRisk pred p.1 p.2.2) (empiricalRisk pred p.2.1 p.2.2) : ℝ) :
          EReal) ≤
        (klDiv (predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
          (Q (concatVec p.2.1 p.1)) : EReal) + (Real.log (B / δ) : EReal)} := by
  let Z : (Fin (2 * n) → X × Fin K) → ℝ := fun z2n ↦ ∫ yhat2n,
    Real.exp ((n : ℝ) * Φ (halfErr₂ n (fun k ↦ (z2n k).2) yhat2n)
      (halfErr₁ n (fun k ↦ (z2n k).2) yhat2n)) ∂(Q z2n)
  have hZ_meas : Measurable Z := measurable_kernel_fintype_integral Q Prod.snd measurable_snd
    (fun y yh ↦ Real.exp ((n : ℝ) * Φ (halfErr₂ n y yh) (halfErr₁ n y yh)))
  have hZ_pos : ∀ z2n, 0 < Z z2n := fun _ ↦ integral_exp_pos Integrable.of_finite
  set Cexp := Real.exp ((n : ℝ) * max M 0)
  have hexp_le (y yh : Fin (2 * n) → Fin K) :
      Real.exp ((n : ℝ) * Φ (halfErr₂ n y yh) (halfErr₁ n y yh)) ≤ Cexp :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((hΦ_le _ (halfErrBy_mem_Icc _ y yh) _ (halfErrBy_mem_Icc _ y yh)).trans
        (le_max_left M 0))) (Nat.cast_nonneg n))
  let μ2n : Measure (Fin (2 * n) → X × Fin K) := Measure.pi fun _ : Fin (2 * n) ↦ μ
  have hZ_int : Integrable Z μ2n := Integrable.of_bound hZ_meas.aestronglyMeasurable Cexp
    (Filter.Eventually.of_forall fun z2n ↦ by
      rw [Real.norm_of_nonneg (hZ_pos z2n).le]
      exact (integral_mono Integrable.of_finite (integrable_const Cexp)
        (hexp_le (fun k ↦ (z2n k).2))).trans_eq (by simp))
  have hZ_exp : ∫ z2n, Z z2n ∂μ2n ≤ B :=
    integral_pi_typeIISymmetric_le_of_permAvg_le μ Q hQ Prod.snd measurable_snd _ Cexp B
      (fun _ _ ↦ (Real.exp_pos _).le) hexp_le fun y yh ↦ by
        simp_rw [halfErr₂_permuteVec_eq_secondHalfTrueCount,
          halfErr₁_permuteVec_eq_firstHalfTrueCount]; exact hperm (errBoolVec y yh)
  let A_Z : Set (Fin (2 * n) → X × Fin K) := {z2n | Z z2n ≤ B / δ}
  have hA_Z_meas : MeasurableSet A_Z := measurableSet_le hZ_meas measurable_const
  have hmarkov : μ2n.real A_Zᶜ ≤ δ := by
    rw [show A_Zᶜ = {z2n | B / δ < Z z2n} by ext z2n; simp [A_Z]]
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ2n)
      (Filter.Eventually.of_forall fun z2n ↦ (hZ_pos z2n).le) hZ_int (B / δ)
    have hsub : {z2n | B / δ < Z z2n} ⊆ {z2n | B / δ ≤ Z z2n} := fun z2n hz ↦ by
      change B / δ ≤ Z z2n; exact le_of_lt hz
    have hbd := ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (div_pos hB hδ).le).trans
      hm).trans hZ_exp
    nlinarith [div_mul_cancel₀ B hδ.ne', div_pos hB hδ]
  let hm_concat : Measurable fun p : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) ↦
      concatVec p.2.1 p.1 := measurable_concatVec.comp (measurable_snd.fst.prodMk measurable_fst)
  have hP_good : 1 - δ ≤ (ghostTrainModelMeasure μ alg).real
      ((fun p ↦ concatVec p.2.1 p.1) ⁻¹' A_Z) := by
    have hreal : (ghostTrainModelMeasure μ alg).real ((fun p ↦ concatVec p.2.1 p.1) ⁻¹' A_Z) =
        μ2n.real A_Z := by
      rw [Measure.real, ← Measure.map_apply hm_concat hA_Z_meas,
        map_concatVec_ghostTrainModelMeasure]; rfl
    linarith [measureReal_compl (μ := μ2n) hA_Z_meas, probReal_univ (μ := μ2n)]
  refine hP_good.trans (measureReal_mono fun p hp ↦ ?_)
  set z2n := concatVec p.2.1 p.1
  set y2n : Fin (2 * n) → Fin K := fun k ↦ (z2n k).2
  set Ppred := predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2)
  have hy2n_eq : y2n = concatVec (fun i ↦ (p.2.1 i).2) (fun i ↦ (p.1 i).2) := by
    ext k; rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [y2n, z2n]
  have hp_mem : Z z2n ≤ B / δ := hp
  have hjensen := hΦ_cvx.map_integral_le hΦ_cont.continuousOn (isClosed_Icc.prod isClosed_Icc)
    (f := fun yhat2n : Fin (2 * n) → Fin K ↦ (halfErr₂ n y2n yhat2n, halfErr₁ n y2n yhat2n))
    (Filter.Eventually.of_forall fun yh ↦ ⟨halfErrBy_mem_Icc _ y2n yh, halfErrBy_mem_Icc _ y2n yh⟩)
    (Integrable.of_finite (μ := Ppred)) (Integrable.of_finite (μ := Ppred))
  have hpair : (∫ yh : Fin (2 * n) → Fin K, (halfErr₂ n y2n yh, halfErr₁ n y2n yh) ∂Ppred) =
      (empiricalRisk pred p.1 p.2.2, empiricalRisk pred p.2.1 p.2.2) := by
    rw [integral_pair Integrable.of_finite Integrable.of_finite, hy2n_eq]
    have h := integral_halfErr_predVecKernel pred p.2.1 p.1 p.2.2; exact Prod.ext h.2 h.1
  rw [hpair] at hjensen
  let f : (Fin (2 * n) → Fin K) → ℝ :=
    fun yhat2n ↦ (n : ℝ) * Φ (halfErr₂ n y2n yhat2n) (halfErr₁ n y2n yhat2n)
  have hj : (n : ℝ) * Φ (empiricalRisk pred p.1 p.2.2) (empiricalRisk pred p.2.1 p.2.2) ≤
      ∫ yhat2n, f yhat2n ∂Ppred := by
    have hm := mul_le_mul_of_nonneg_left hjensen (Nat.cast_nonneg n)
    rwa [← integral_const_mul] at hm
  change (((n : ℝ) * Φ _ _ : ℝ) : EReal) ≤
    (klDiv Ppred (Q z2n) : EReal) + (Real.log (B / δ) : EReal)
  by_cases hkl : klDiv Ppred (Q z2n) = ⊤
  · rw [hkl, EReal.coe_ennreal_top, EReal.top_add_coe]; exact le_top
  · have hdv := le_toReal_of_ofReal_le hkl
      (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := Ppred) (ν := Q z2n)
        (f := f) Integrable.of_finite Integrable.of_finite)
    rw [coe_ennreal_eq_coe_toReal hkl, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [Real.log_le_log (hZ_pos z2n) hp_mem]

private lemma ereal_tail_to_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {L : Ω → ℝ} {D : Ω → ℝ≥0∞} {C δ : ℝ}
    (hE : 1 - δ ≤ P.real {ω | (L ω : EReal) ≤ (D ω : EReal) + (C : EReal)})
    (hfin : ∀ᵐ ω ∂P, D ω ≠ ⊤) :
    1 - δ ≤ P.real {ω | L ω ≤ (D ω).toReal + C} := by
  refine hE.trans (measureReal_mono_ae ?_)
  filter_upwards [hfin] with ω hω hmem
  change (L ω : EReal) ≤ (D ω : EReal) + (C : EReal) at hmem
  rwa [coe_ennreal_eq_coe_toReal hω, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmem

private lemma typeII_tail_hD_of_hypergeom {X W : Type*} {n K : ℕ}
    [MeasurableSpace X] [MeasurableSpace W] (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (Q : Kernel (Fin (2 * n) → X × Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hQ : IsTypeIISymmetric Q) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hmom : ∀ {V : ℕ}, V ≤ 2 * n → hypergeomExpHDNats n V ≤ B) :
    1 - δ ≤ (ghostTrainModelMeasure μ alg).real
      {p | (((n : ℝ) * Real.log 2 *
          hD (empiricalRisk pred p.1 p.2.2) (empiricalRisk pred p.2.1 p.2.2) : ℝ) : EReal) ≤
        (klDiv (predVecKernel pred
            (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
          (Q (concatVec p.2.1 p.1)) : EReal) + (Real.log (B / δ) : EReal)} := by
  have h := typeII_tail_bound_core μ alg pred Q hQ hDNats convexOn_hDNats continuous_hDNats
    (2 * Real.log 2) (fun x' hx' x hx ↦ by
      rw [abs_of_nonneg (hDNats_nonneg hx' hx)]; exact hDNats_le_two_mul_log_two hx' hx)
    hB hδ fun e ↦ by
      rw [permAvg_exp_hDNats_eq_hypergeomExpHDNats]
      exact hmom ((Finset.card_filter_le Finset.univ _).trans_eq (by simp))
  refine h.trans (measureReal_mono fun p hp ↦ ?_)
  change (((n : ℝ) * Real.log 2 * hD _ _ : ℝ) : EReal) ≤ _
  rw [mul_assoc, ← hDNats_eq_log_two_mul_hD]; exact hp

section TypeIITailBounds
variable {X W : Type*} {n K : ℕ} [MeasurableSpace X] [MeasurableSpace W]
  (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
  (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
  (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
  (Q : Kernel (Fin (2 * n) → X × Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]

/-- **Universal Type-II tail bound ($n \ge 1$, two-sided `hD`)** with $\log((2n + 2)/\delta)$. -/
theorem label_tail_bound_hD_all (hQ : IsTypeIISymmetric Q) (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (ghostTrainModelMeasure μ alg).real
      {p | (((n : ℝ) * Real.log 2 *
          hD (empiricalRisk pred p.1 p.2.2) (empiricalRisk pred p.2.1 p.2.2) : ℝ) : EReal) ≤
        (klDiv (predVecKernel pred
            (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
          (Q (concatVec p.2.1 p.1)) : EReal) + (Real.log ((2 * (n : ℝ) + 2) / δ) : EReal)} :=
  typeII_tail_hD_of_hypergeom μ alg pred Q hQ (by positivity) hδ
    (hypergeomExpHDNats_le_two_mul_add_two hn)

/-- **Sharp Type-II tail bound for $n \ge 6$ (two-sided `hD`)** with $\log(2n / \delta)$. -/
theorem label_tail_bound_hD_ge_six (hQ : IsTypeIISymmetric Q) (hn : 6 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (ghostTrainModelMeasure μ alg).real
      {p | (((n : ℝ) * Real.log 2 *
          hD (empiricalRisk pred p.1 p.2.2) (empiricalRisk pred p.2.1 p.2.2) : ℝ) : EReal) ≤
        (klDiv (predVecKernel pred
            (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
          (Q (concatVec p.2.1 p.1)) : EReal) + (Real.log ((2 * (n : ℝ)) / δ) : EReal)} :=
  typeII_tail_hD_of_hypergeom μ alg pred Q hQ (by positivity) hδ
    (hypergeomExpHDNats_le_two_mul hn)

/-- Real-valued finite-KL specialization of `label_tail_bound_hD_ge_six` ($n \ge 6$). -/
theorem label_tail_bound_hD_ge_six_real (hQ : IsTypeIISymmetric Q) (hn : 6 ≤ n) {δ : ℝ}
    (hδ : 0 < δ) (hfin : ∀ᵐ p ∂(ghostTrainModelMeasure μ alg),
      klDiv (predVecKernel pred
          (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
        (Q (concatVec p.2.1 p.1)) ≠ ⊤) :
    1 - δ ≤ (ghostTrainModelMeasure μ alg).real
      {p | (n : ℝ) * Real.log 2 *
          hD (empiricalRisk pred p.1 p.2.2) (empiricalRisk pred p.2.1 p.2.2) ≤
        (klDiv (predVecKernel pred
            (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
          (Q (concatVec p.2.1 p.1))).toReal + Real.log ((2 * (n : ℝ)) / δ)} :=
  ereal_tail_to_real _ (label_tail_bound_hD_ge_six μ alg pred Q hQ hn hδ) hfin

/-- **Sharp Type-II tail bound for $n \ge 33$ (two-sided `hD` with exact $\log(n/\delta)$)**. -/
theorem label_tail_bound_hD_ge_thirtythree (hQ : IsTypeIISymmetric Q) (hn : 33 ≤ n) {δ : ℝ}
    (hδ : 0 < δ) :
    1 - δ ≤ (ghostTrainModelMeasure μ alg).real
      {p | (((n : ℝ) * Real.log 2 *
          hD (empiricalRisk pred p.1 p.2.2) (empiricalRisk pred p.2.1 p.2.2) : ℝ) : EReal) ≤
        (klDiv (predVecKernel pred
            (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
          (Q (concatVec p.2.1 p.1)) : EReal) + (Real.log ((n : ℝ) / δ) : EReal)} :=
  typeII_tail_hD_of_hypergeom μ alg pred Q hQ (by positivity) hδ (hypergeomExpHDNats_le_nat hn)

/-- **One-sided Type-II tail bound for $n \ge 7$ (hence $n \ge 10$)** with $\log(n/\delta)$. -/
theorem label_tail_bound_hDNatsPos (hQ : IsTypeIISymmetric Q) (hn : 7 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (ghostTrainModelMeasure μ alg).real
      {p | (((n : ℝ) *
          hDNatsPos (empiricalRisk pred p.1 p.2.2) (empiricalRisk pred p.2.1 p.2.2) : ℝ) :
          EReal) ≤
        (klDiv (predVecKernel pred
            (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
          (Q (concatVec p.2.1 p.1)) : EReal) + (Real.log ((n : ℝ) / δ) : EReal)} :=
  typeII_tail_bound_core μ alg pred Q hQ hDNatsPos convexOn_hDNatsPos continuous_hDNatsPos
    (2 * Real.log 2) (fun x' hx' x hx ↦ by
      rw [abs_of_nonneg (hDNatsPos_nonneg hx' hx)]
      exact (hDNatsPos_le_hDNats hx' hx).trans (hDNats_le_two_mul_log_two hx' hx))
    (B := (n : ℝ)) (δ := δ) (by positivity) hδ fun e ↦ by
      rw [permAvg_exp_hDNatsPos_eq_hypergeomExpHDNatsPos]
      exact hypergeomExpHDNatsPos_le_nat hn
        ((Finset.card_filter_le Finset.univ _).trans_eq (by simp))

/-- Real-valued finite-KL specialization of `label_tail_bound_hDNatsPos` ($n \ge 7$). -/
theorem label_tail_bound_hDNatsPos_real (hQ : IsTypeIISymmetric Q) (hn : 7 ≤ n) {δ : ℝ}
    (hδ : 0 < δ) (hfin : ∀ᵐ p ∂(ghostTrainModelMeasure μ alg),
      klDiv (predVecKernel pred
          (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
        (Q (concatVec p.2.1 p.1)) ≠ ⊤) :
    1 - δ ≤ (ghostTrainModelMeasure μ alg).real
      {p | (n : ℝ) *
          hDNatsPos (empiricalRisk pred p.1 p.2.2) (empiricalRisk pred p.2.1 p.2.2) ≤
        (klDiv (predVecKernel pred
            (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
          (Q (concatVec p.2.1 p.1))).toReal + Real.log ((n : ℝ) / δ)} :=
  ereal_tail_to_real _ (label_tail_bound_hDNatsPos μ alg pred Q hQ hn hδ) hfin

/-- **Repaired realizable-case Type-II tail bound ($n \ge 7$, hence $n \ge 10$)** with
$\log(n / \delta)$. -/
theorem label_tail_bound_realizable (hQ : IsTypeIISymmetric Q) (hn : 7 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hemp : ∀ᵐ p ∂(ghostTrainModelMeasure μ alg), empiricalRisk pred p.2.1 p.2.2 = 0) :
    1 - δ ≤ (ghostTrainModelMeasure μ alg).real
      {p | (((n : ℝ) * Real.log 2 * empiricalRisk pred p.1 p.2.2 : ℝ) : EReal) ≤
        (klDiv (predVecKernel pred
            (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
          (Q (concatVec p.2.1 p.1)) : EReal) + (Real.log ((n : ℝ) / δ) : EReal)} := by
  refine (label_tail_bound_hDNatsPos μ alg pred Q hQ hn hδ).trans (measureReal_mono_ae ?_)
  filter_upwards [hemp] with p hp hmem
  have hnn : empiricalRisk pred p.1 p.2.2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨empiricalRisk_nonneg pred p.1 p.2.2, empiricalRisk_le_one pred p.1 p.2.2⟩
  have hle : (n : ℝ) * Real.log 2 * empiricalRisk pred p.1 p.2.2 ≤
      (n : ℝ) * hDNatsPos (empiricalRisk pred p.1 p.2.2) (empiricalRisk pred p.2.1 p.2.2) := by
    rw [hp, hDNatsPos_eq_of_le hnn.1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (log_two_mul_le_hDNats_zero_right hnn) (Nat.cast_nonneg n)
  exact (EReal.coe_le_coe_iff.mpr hle).trans hmem

/-- Real-valued finite-KL specialization of `label_tail_bound_realizable` ($n \ge 7$). -/
theorem label_tail_bound_realizable_real (hQ : IsTypeIISymmetric Q) (hn : 7 ≤ n) {δ : ℝ}
    (hδ : 0 < δ) (hemp : ∀ᵐ p ∂(ghostTrainModelMeasure μ alg), empiricalRisk pred p.2.1 p.2.2 = 0)
    (hfin : ∀ᵐ p ∂(ghostTrainModelMeasure μ alg),
      klDiv (predVecKernel pred
          (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
        (Q (concatVec p.2.1 p.1)) ≠ ⊤) :
    1 - δ ≤ (ghostTrainModelMeasure μ alg).real
      {p | empiricalRisk pred p.1 p.2.2 ≤
        ((klDiv (predVecKernel pred
            (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
          (Q (concatVec p.2.1 p.1))).toReal + Real.log ((n : ℝ) / δ)) /
            ((n : ℝ) * Real.log 2)} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos one_lt_two)
  refine (ereal_tail_to_real _ (label_tail_bound_realizable μ alg pred Q hQ hn hδ hemp) hfin).trans
    (measureReal_mono fun p hp ↦ ?_)
  change empiricalRisk pred p.1 p.2.2 ≤ _; rw [le_div_iff₀ hn_pos, mul_comm]; exact hp

end TypeIITailBounds

/-! ### 4. Finite-Carrier Counterexamples for Logarithm-Unit and Sample-Size Discrepancies -/

section Counterexamples

private lemma log_ten_lt_bound : Real.log 10 < 24 / 10 := by
  rw [Real.log_ten_eq]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

private lemma hDNats_ninetyNine_hundredths_zero_gt : (13 / 10 : ℝ) < hDNats (99 / 100) 0 := by
  rw [hDNats_def, Real.binEntropy_zero, sub_zero, add_zero,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  rw [show (99 / 100 : ℝ) / 2 = 99 / 200 by norm_num,
    show 1 - (99 / 100 : ℝ) = 1 / 100 by norm_num,
    show 1 - (99 / 200 : ℝ) = 101 / 200 by norm_num]
  have hid : 2 * (-(99 / 200 : ℝ) * Real.log (99 / 200) + -(101 / 200) * Real.log (101 / 200)) -
      (-(99 / 100) * Real.log (99 / 100) + -(1 / 100) * Real.log (1 / 100)) =
      (99 / 100 : ℝ) * Real.log 2 - (101 / 100) * Real.log (101 / 200) +
        (1 / 100) * Real.log (1 / 100) := by
    rw [show (99 / 200 : ℝ) = (99 / 100) / 2 by norm_num, Real.log_div (by norm_num) two_ne_zero]
    ring
  have hlog_101 : Real.log (101 / 200 : ℝ) ≤ -68 / 100 := by
    rw [show (101 / 200 : ℝ) = (101 / 100) / 2 by norm_num, Real.log_div (by norm_num) two_ne_zero]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 101 / 100 by norm_num),
      Real.log_two_gt_d9]
  have hlog_100 : -(5 : ℝ) ≤ Real.log (1 / 100 : ℝ) := by
    rw [show (1 / 100 : ℝ) = (10 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]; norm_num
    linarith [log_ten_lt_bound]
  rw [hid]; nlinarith [Real.log_two_gt_d9]

private def memHit {n m : ℕ} (w : Fin n → Fin m) (x : Fin m) : Bool :=
  (List.finRange n).any fun i ↦ w i == x

private lemma memHit_eq_true {n m : ℕ} {w : Fin n → Fin m} {x : Fin m} :
    memHit w x = true ↔ ∃ i : Fin n, w i = x := by simp [memHit]

private lemma memHit_eq_false {n m : ℕ} {w : Fin n → Fin m} {x : Fin m} :
    memHit w x = false ↔ ∀ i : Fin n, w i ≠ x := by simp [memHit]

private def memMu (m : ℕ) : Measure (Fin (m + 1) × Fin 2) :=
  (ProbabilityTheory.uniformOn (Set.univ : Set (Fin (m + 1)))).map (fun x ↦ (x, (0 : Fin 2)))

private instance (m : ℕ) : IsProbabilityMeasure (memMu m) :=
  isProb_map _ (measurable_of_countable _)

private lemma ae_snd_eq_zero_sampleMeasure (n m : ℕ) :
    ∀ᵐ s ∂sampleMeasure (memMu m) n, ∀ i : Fin n, (s i).2 = 0 := by
  rw [ae_iff, sampleMeasure_def]
  have hsub : {s : Fin n → Fin (m + 1) × Fin 2 | ¬∀ i : Fin n, (s i).2 = 0} ⊆
      ⋃ i : Fin n, Function.eval i ⁻¹' {z : Fin (m + 1) × Fin 2 | z.2 ≠ 0} := fun s hs ↦ by
    dsimp at hs; push Not at hs; rcases hs with ⟨i, hi⟩; exact mem_iUnion.mpr ⟨i, hi⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rw [← Measure.map_apply (measurable_pi_apply i) MeasurableSet.of_discrete,
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ memMu m) i).map_eq, memMu,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    show (fun x : Fin (m + 1) ↦ (x, (0 : Fin 2))) ⁻¹' {z | z.2 ≠ 0} = ∅ by ext; simp,
    measure_empty]

private def memAlg (n m : ℕ) : Kernel (Fin n → Fin (m + 1) × Fin 2) (Fin n → Fin (m + 1)) :=
  Kernel.deterministic (fun s i ↦ (s i).1) (measurable_of_countable _)

private instance (n m : ℕ) : IsMarkovKernel (memAlg n m) := by dsimp [memAlg]; infer_instance

private def memPred (n m : ℕ) : Kernel (Fin (m + 1) × (Fin n → Fin (m + 1))) (Fin 2) :=
  Kernel.deterministic (fun xw ↦ if memHit xw.2 xw.1 then (0 : Fin 2) else 1)
    (measurable_of_countable _)

private instance (n m : ℕ) : IsMarkovKernel (memPred n m) := by dsimp [memPred]; infer_instance

private lemma ae_ghost_memAlg_good (n m : ℕ) :
    ∀ᵐ p ∂ghostTrainModelMeasure (memMu m) (memAlg n m),
      (∀ i : Fin n, (p.1 i).2 = 0) ∧ (∀ i : Fin n, (p.2.1 i).2 = 0) ∧
        p.2.2 = fun j ↦ (p.2.1 j).1 := by
  have h1 : ∀ᵐ p ∂ghostTrainModelMeasure (memMu m) (memAlg n m), ∀ i : Fin n, (p.1 i).2 = 0 := by
    rw [ghostTrainModelMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_snd_eq_zero_sampleMeasure n m)
  have h23 : ∀ᵐ sw ∂trainModelMeasure (memMu m) (memAlg n m),
      (∀ i : Fin n, (sw.1 i).2 = 0) ∧ sw.2 = fun j ↦ (sw.1 j).1 := by
    rw [ae_iff, trainModelMeasure_def, Measure.compProd_apply MeasurableSet.of_discrete]
    have hz : (fun s ↦ memAlg n m s (Prod.mk s ⁻¹'
        {sw : (Fin n → Fin (m + 1) × Fin 2) × (Fin n → Fin (m + 1)) |
          ¬((∀ i : Fin n, (sw.1 i).2 = 0) ∧ sw.2 = fun j ↦ (sw.1 j).1)}))
        =ᵐ[sampleMeasure (memMu m) n] 0 := by
      filter_upwards [ae_snd_eq_zero_sampleMeasure n m] with s hs
      rw [Pi.zero_apply, memAlg, Kernel.deterministic_apply,
        Measure.dirac_apply' _ MeasurableSet.of_discrete]
      exact Set.indicator_of_notMem (by dsimp; push Not; exact ⟨hs, rfl⟩) _
    rw [lintegral_congr_ae hz]; simp
  filter_upwards [h1, (ghostTrainModelMeasure_def (memMu m) (memAlg n m)).symm ▸
    Measure.quasiMeasurePreserving_snd.ae h23] with p hp1 hp23 using ⟨hp1, hp23.1, hp23.2⟩

private lemma prob_ghost_miss_ge {n m : ℕ} (hn : n ≤ m + 1)
    (alg : Kernel (Fin n → Fin (m + 1) × Fin 2) (Fin n → Fin (m + 1))) [IsMarkovKernel alg] :
    (((m + 1 - n : ℕ) : ℝ) / (m + 1 : ℕ)) ^ n ≤
      (ghostTrainModelMeasure (memMu m) alg).real
        {p | ∀ (i j : Fin n), (p.1 i).1 ≠ (p.2.1 j).1} := by
  let S_miss : Set ((Fin n → Fin (m + 1) × Fin 2) ×
      ((Fin n → Fin (m + 1) × Fin 2) × (Fin n → Fin (m + 1)))) :=
    {p | ∀ (i j : Fin n), (p.1 i).1 ≠ (p.2.1 j).1}
  have hslice : ∀ sw : (Fin n → Fin (m + 1) × Fin 2) × (Fin n → Fin (m + 1)),
      ENNReal.ofReal ((((m + 1 - n : ℕ) : ℝ) / (m + 1 : ℕ)) ^ n) ≤
        sampleMeasure (memMu m) n ((fun s' ↦ (s', sw)) ⁻¹' S_miss) := fun sw ↦ by
    let U : Finset (Fin (m + 1)) := (Finset.univ.image (fun j : Fin n ↦ (sw.1 j).1))ᶜ
    have hU_card : m + 1 - n ≤ U.card := by
      have himg : (Finset.univ.image (fun j : Fin n ↦ (sw.1 j).1)).card ≤ n :=
        Finset.card_image_le.trans_eq (by simp)
      rw [Finset.card_compl, Fintype.card_fin]; omega
    rw [show (fun s' : Fin n → Fin (m + 1) × Fin 2 ↦ (s', sw)) ⁻¹' S_miss =
        Set.univ.pi (fun _ : Fin n ↦ Prod.fst ⁻¹' (U : Set (Fin (m + 1)))) by
      ext s'; simp [S_miss, U, ne_comm],
      sampleMeasure_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show memMu m (Prod.fst ⁻¹' (U : Set (Fin (m + 1)))) = (U.card : ℝ≥0∞) / (m + 1 : ℕ) by
        rw [memMu, Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
          show (fun x : Fin (m + 1) ↦ (x, (0 : Fin 2))) ⁻¹'
            (Prod.fst ⁻¹' (U : Set (Fin (m + 1)))) = (U : Set (Fin (m + 1))) by ext; simp,
          ProbabilityTheory.uniformOn_univ, Measure.count_apply_finset, Fintype.card_fin],
      ENNReal.ofReal_pow (by positivity)]
    refine pow_le_pow_left' ?_ n
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr hU_card) _
  have hl : ENNReal.ofReal ((((m + 1 - n : ℕ) : ℝ) / (m + 1 : ℕ)) ^ n) ≤
      ghostTrainModelMeasure (memMu m) alg S_miss := by
    rw [ghostTrainModelMeasure_def, Measure.prod_apply_symm MeasurableSet.of_discrete]
    exact (lintegral_mono hslice).trans_eq' (by rw [lintegral_const, measure_univ, mul_one])
  have hto := ENNReal.toReal_mono (measure_ne_top _ _) hl
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

private lemma popRisk_memPred10_ge (w : Fin 10 → Fin 1000) :
    (99 / 100 : ℝ) ≤ populationRisk (memMu 999) (memPred 10 999) w := by
  rw [populationRisk_def, memMu,
    integral_map (measurable_of_countable _).aemeasurable
      Integrable.of_finite.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  let U : Finset (Fin 1000) := (Finset.univ.image w)ᶜ
  have hU_c : 990 ≤ U.card := by
    have himg : (Finset.univ.image w).card ≤ 10 := Finset.card_image_le.trans_eq (by simp)
    rw [Finset.card_compl, Fintype.card_fin]; omega
  have hU_r : (990 : ℝ) ≤ U.card := by exact_mod_cast hU_c
  have hterm : ∀ x ∈ U,
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 1000))).real {x} •
        predLoss (memPred 10 999) (x, (0 : Fin 2)) w = (1 / 1000 : ℝ) := fun x hx ↦ by
    have hb : memHit w x = false := memHit_eq_false.mpr (by simpa [U] using hx)
    rw [smul_eq_mul, Measure.real, ProbabilityTheory.uniformOn_univ,
      Measure.count_singleton' (measurableSet_singleton x), Fintype.card_fin, one_div,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, predLoss_def, memPred,
      Kernel.deterministic_apply, integral_dirac]; dsimp only; rw [hb]; norm_num
  refine (le_trans (b := (U.card : ℝ) * (1 / 1000 : ℝ)) (by linarith) ?_)
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl hterm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun _ _ _ ↦
    smul_nonneg measureReal_nonneg (predLoss_nonneg _ _ _)

/-- **Finite-carrier counterexample to unscaled base-2 in-expectation bound**: at $n = 10, K = 2$,
there exist $\mu$ on `Fin 1000 × Fin 2`, Markov `alg`, and Markov `pred` with zero expected
training error such that $n h_D(\mathbb{E}[\mathcal{L}(W)], \mathbb{E}[\hat{\mathcal{L}}(S, W)])
\le I(\mathbf{T}; \hat{Y}^{2n} \mid Y^{2n}) + \log n$ fails strictly. -/
theorem label_gen_bound_typeII_unscaled_counterexample :
    ∃ (μ : Measure (Fin 1000 × Fin 2))
      (alg : Kernel (Fin 10 → Fin 1000 × Fin 2) (Fin 10 → Fin 1000))
      (pred : Kernel (Fin 1000 × (Fin 10 → Fin 1000)) (Fin 2))
      (_ : IsProbabilityMeasure μ) (_ : IsMarkovKernel alg) (_ : IsMarkovKernel pred),
      ∫ sw, empiricalRisk pred sw.1 sw.2 ∂(trainModelMeasure μ alg) = 0 ∧
      (condMutualInfoT μ alg pred).toReal + Real.log (10 : ℝ) <
        (10 : ℝ) * hD (∫ sw, populationRisk μ pred sw.2 ∂(trainModelMeasure μ alg))
          (∫ sw, empiricalRisk pred sw.1 sw.2 ∂(trainModelMeasure μ alg)) := by
  have hemp : ∫ sw, empiricalRisk (memPred 10 999) sw.1 sw.2
      ∂(trainModelMeasure (memMu 999) (memAlg 10 999)) = 0 := by
    rw [trainModelMeasure_def, Measure.integral_compProd
      (integrable_empiricalRisk (memPred 10 999) measurable_fst measurable_snd)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_snd_eq_zero_sampleMeasure 10 999] with s hs
    rw [Pi.zero_apply, memAlg, Kernel.deterministic_apply, integral_dirac, empiricalRisk_def]
    have h0 : ∑ i : Fin 10, predLoss (memPred 10 999) (s i) (fun j ↦ (s j).1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rcases hp : s i with ⟨x, y⟩
        have hy : y = 0 := by simpa [hp] using hs i
        subst hy
        have hb : memHit (fun j : Fin 10 ↦ (s j).1) x = true :=
          memHit_eq_true.mpr ⟨i, by simp [hp]⟩
        rw [predLoss_def, memPred, Kernel.deterministic_apply, integral_dirac]; dsimp only
        rw [hb]; simp
    rw [h0, mul_zero]
  refine ⟨memMu 999, memAlg 10 999, memPred 10 999, inferInstance, inferInstance, inferInstance,
    hemp, ?_⟩
  set p' := ∫ sw, populationRisk (memMu 999) (memPred 10 999) sw.2
    ∂(trainModelMeasure (memMu 999) (memAlg 10 999))
  have hp'_ge : (99 / 100 : ℝ) ≤ p' :=
    (by simp : (99 / 100 : ℝ) = ∫ _sw, (99 / 100 : ℝ)
      ∂(trainModelMeasure (memMu 999) (memAlg 10 999))).trans_le
      (integral_mono (integrable_const _)
        (integrable_populationRisk (memMu 999) (memPred 10 999) measurable_snd)
        fun sw ↦ popRisk_memPred10_ge sw.2)
  have hp'_le : p' ≤ 1 :=
    (integral_mono (integrable_populationRisk (memMu 999) (memPred 10 999) measurable_snd)
      (integrable_const 1) fun sw ↦ populationRisk_le_one _ _ sw.2).trans_eq (by simp)
  have hhD : (18 / 10 : ℝ) < hD p' 0 := by
    refine lt_of_lt_of_le ?_ (monotoneOn_hD_left ⟨le_rfl, zero_le_one⟩
      ⟨by norm_num, by norm_num⟩ ⟨by linarith, hp'_le⟩ hp'_ge)
    dsimp only; rw [hD_eq_hDNats_div_log_two, lt_div_iff₀ (Real.log_pos one_lt_two)]
    nlinarith [hDNats_ninetyNine_hundredths_zero_gt, Real.log_two_lt_d9]
  have hmi := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (condMutualInfoT_le_ofReal_log_card (memMu 999) (memAlg 10 999) (memPred 10 999))
  rw [show (Fintype.card (Fin (2 * 10) → Fin 2) : ℝ) = (2 : ℝ) ^ (20 : ℕ) by
    simp [Fintype.card_pi]; norm_num, Real.log_pow, ENNReal.toReal_ofReal (by positivity)] at hmi
  push_cast at hmi; rw [hemp]; nlinarith [Real.log_two_lt_d9, log_ten_lt_bound]

private lemma klDiv_pi_eq_sum :
    ∀ (m : ℕ) {α : Type*} [MeasurableSpace α]
      (μ ν : Fin m → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
      [∀ i, IsProbabilityMeasure (ν i)],
      klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i : Fin m, klDiv (μ i) (ν i)
  | 0, α, _, μ, ν, _, _ => by
    have heq : Measure.pi μ = Measure.pi ν := by
      ext s _; rcases s.eq_empty_or_nonempty with rfl | hne
      · simp
      · rw [Subsingleton.eq_univ_of_nonempty hne, measure_univ, measure_univ]
    rw [heq, klDiv_self, Finset.univ_eq_empty, Finset.sum_empty]
  | m + 1, α, _, μ, ν, hμ, hν => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0
    have : ∀ j : Fin m, IsProbabilityMeasure (μ (Fin.succAbove 0 j)) :=
      fun j ↦ hμ (Fin.succAbove 0 j)
    have : ∀ j : Fin m, IsProbabilityMeasure (ν (Fin.succAbove 0 j)) :=
      fun j ↦ hν (Fin.succAbove 0 j)
    rw [← klDiv_map_measurableEquiv (Measure.pi μ) (Measure.pi ν) e,
      (measurePreserving_piFinSuccAbove μ 0).map_eq,
      (measurePreserving_piFinSuccAbove ν 0).map_eq,
      TauCeti.klDiv_prod_prod, klDiv_pi_eq_sum m, Fin.sum_univ_succAbove _ 0]

/-- **Finite-carrier counterexample to unscaled base-2 tail and realizable bounds**: at $n = 100,
K = 2, \delta = 1/2$, there exist $\mu$ on `Fin 100000 × Fin 2`, Markov `alg` and `pred` with
almost-surely zero training error, and a Type-II symmetric Markov prior `Q` such that **both**
$n h_D(\hat{\mathcal{L}}(S', W), \hat{\mathcal{L}}(S, W)) \le D_{\mathrm{KL}} + \log(n / \delta)$
and $\hat{\mathcal{L}}(S', W) \le (D_{\mathrm{KL}} + \log(n / \delta)) / n$ hold with probability
at most $1/10 < 1 - \delta$. -/
theorem label_tail_bound_hD_unscaled_counterexample :
    ∃ (μ : Measure (Fin 100000 × Fin 2))
      (alg : Kernel (Fin 100 → Fin 100000 × Fin 2) (Fin 100 → Fin 100000))
      (pred : Kernel (Fin 100000 × (Fin 100 → Fin 100000)) (Fin 2))
      (Q : Kernel (Fin (2 * 100) → Fin 100000 × Fin 2) (Fin (2 * 100) → Fin 2))
      (_ : IsProbabilityMeasure μ) (_ : IsMarkovKernel alg) (_ : IsMarkovKernel pred)
      (_ : IsMarkovKernel Q), IsTypeIISymmetric Q ∧
      (∀ p : (Fin 100 → Fin 100000 × Fin 2) ×
          ((Fin 100 → Fin 100000 × Fin 2) × (Fin 100 → Fin 100000)),
        klDiv (predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
          (Q (concatVec p.2.1 p.1)) ≠ ⊤) ∧
      (∀ᵐ p ∂ghostTrainModelMeasure μ alg, empiricalRisk pred p.2.1 p.2.2 = 0) ∧
      (ghostTrainModelMeasure μ alg).real
        {p | (100 : ℝ) * hD (empiricalRisk pred p.1 p.2.2) (empiricalRisk pred p.2.1 p.2.2) ≤
          (klDiv (predVecKernel pred
              (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
            (Q (concatVec p.2.1 p.1))).toReal + Real.log ((100 : ℝ) / (1 / 2))} < 1 - 1 / 2 ∧
      (ghostTrainModelMeasure μ alg).real
        {p | empiricalRisk pred p.1 p.2.2 ≤
          ((klDiv (predVecKernel pred
              (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
            (Q (concatVec p.2.1 p.1))).toReal + Real.log ((100 : ℝ) / (1 / 2))) /
              (100 : ℝ)} < 1 - 1 / 2 := by
  let pHalf : Measure (Fin 2) :=
    (2⁻¹ : ℝ≥0) • Measure.dirac (0 : Fin 2) + (2⁻¹ : ℝ≥0) • Measure.dirac (1 : Fin 2)
  have hpHalf : IsProbabilityMeasure pHalf := ⟨by
    simp only [pHalf, add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
      ← ENNReal.coe_add]; norm_num⟩
  let q₀ : Measure (Fin 2) :=
    (3 / 4 : ℝ≥0) • Measure.dirac (0 : Fin 2) + (1 / 4 : ℝ≥0) • Measure.dirac (1 : Fin 2)
  have hq₀ : IsProbabilityMeasure q₀ := ⟨by
    simp only [q₀, add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
      ← ENNReal.coe_add]; norm_num⟩
  let pred : Kernel (Fin 100000 × (Fin 100 → Fin 100000)) (Fin 2) :=
    ⟨fun xw ↦ if memHit xw.2 xw.1 then Measure.dirac 0 else pHalf, measurable_of_countable _⟩
  have hpredM : IsMarkovKernel pred := ⟨fun xw ↦ by
    change IsProbabilityMeasure (if memHit xw.2 xw.1 then Measure.dirac 0 else pHalf)
    cases memHit xw.2 xw.1 <;> dsimp <;> infer_instance⟩
  let Q := constPiPrior 100 (Fin 100000 × Fin 2) q₀
  have hq₀_ne : ∀ y : Fin 2, q₀ {y} ≠ 0 := fun y ↦ by fin_cases y <;> simp [q₀]
  have hq₀_r0 : q₀.real {0} = 3 / 4 := by simp [Measure.real, q₀]
  have hq₀_r1 : q₀.real {1} = 1 / 4 := by simp [Measure.real, q₀]
  have hkl0 : klDiv (Measure.dirac (0 : Fin 2)) q₀ = ENNReal.ofReal (Real.log (4 / 3)) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hq₀_ne, probReal_univ, probReal_univ,
      add_sub_cancel_right, Fin.sum_univ_two, hq₀_r0, hq₀_r1]; simp [Measure.real]
  have hklHalf : klDiv pHalf q₀ = ENNReal.ofReal ((1 / 2) * Real.log (4 / 3)) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hq₀_ne, probReal_univ, probReal_univ,
      add_sub_cancel_right, Fin.sum_univ_two, show pHalf.real {0} = 1 / 2 by
        simp [Measure.real, pHalf], show pHalf.real {1} = 1 / 2 by simp [Measure.real, pHalf],
      hq₀_r0, hq₀_r1]; congr 1
    rw [show (1 / 2 : ℝ) / (3 / 4) = 2 / 3 by norm_num,
      show (1 / 2 : ℝ) / (1 / 4) = 2 by norm_num,
      show (4 / 3 : ℝ) = (2 / 3) * 2 by norm_num, Real.log_mul (by norm_num) two_ne_zero]; ring
  have hemp_pt : ∀ (s : Fin 100 → Fin 100000 × Fin 2), (∀ i, (s i).2 = 0) →
      empiricalRisk pred s (fun j ↦ (s j).1) = 0 := fun s hs ↦ by
    rw [empiricalRisk_def, Finset.sum_eq_zero fun i _ ↦ by
      rcases hp2 : s i with ⟨x, y⟩
      have hy : y = 0 := by simpa [hp2] using hs i
      subst hy
      have hb : memHit (fun j : Fin 100 ↦ (s j).1) x = true :=
        memHit_eq_true.mpr ⟨i, by simp [hp2]⟩
      rw [predLoss_def]
      change ∫ yhat, _ ∂(if memHit (fun j ↦ (s j).1) x then Measure.dirac 0 else pHalf) = 0
      rw [hb]; simp, mul_zero]
  set P := ghostTrainModelMeasure (memMu 99999) (memAlg 100 99999)
  let E_miss : Set ((Fin 100 → Fin 100000 × Fin 2) ×
      ((Fin 100 → Fin 100000 × Fin 2) × (Fin 100 → Fin 100000))) :=
    {p | ∀ (i j : Fin 100), (p.1 i).1 ≠ (p.2.1 j).1}
  have hcompl_le : P.real E_missᶜ ≤ 1 / 10 := by
    have hp := prob_ghost_miss_ge (n := 100) (m := 99999) (by omega) (memAlg 100 99999)
    have hbern : (9 / 10 : ℝ) ≤ (((99999 + 1 - 100 : ℕ) : ℝ) / (99999 + 1 : ℕ)) ^ 100 := by
      rw [show (((99999 + 1 - 100 : ℕ) : ℝ) / (99999 + 1 : ℕ)) = 1 + (-1 / 1000 : ℝ) by norm_num]
      linarith [one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ -1 / 1000) 100]
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]; linarith
  have hreal_le : P.real
      {p | empiricalRisk pred p.1 p.2.2 ≤
        ((klDiv (predVecKernel pred
            (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
          (Q (concatVec p.2.1 p.1))).toReal + Real.log ((100 : ℝ) / (1 / 2))) /
            (100 : ℝ)} ≤ P.real E_missᶜ := by
    refine measureReal_mono_ae ?_
    filter_upwards [ae_ghost_memAlg_good 100 99999] with p ⟨hs', _, hw⟩ hmem hmiss_p
    have he_half : empiricalRisk pred p.1 p.2.2 = 1 / 2 := by
      rw [hw, empiricalRisk_def]
      have hterm : ∀ i : Fin 100, predLoss pred (p.1 i) (fun j ↦ (p.2.1 j).1) = 1 / 2 := fun i ↦ by
        rcases hp1 : p.1 i with ⟨x, y⟩
        have hy : y = 0 := by simpa [hp1] using hs' i
        subst hy
        have hb : memHit (fun j : Fin 100 ↦ (p.2.1 j).1) x = false :=
          memHit_eq_false.mpr fun j hj ↦ hmiss_p i j (by simp [hp1, hj])
        rw [predLoss_def]
        change ∫ yhat, _ ∂(if memHit (fun j ↦ (p.2.1 j).1) x then _ else pHalf) = 1 / 2
        rw [hb]; dsimp only; rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
        simp [Measure.real, pHalf]
      simp [hterm, Finset.sum_const, nsmul_eq_mul]
    have hkl_val : (klDiv (predVecKernel pred
        (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
        (Q (concatVec p.2.1 p.1))).toReal = 150 * Real.log (4 / 3) := by
      let eSplit : Fin 100 ⊕ Fin 100 ≃ Fin (2 * 100) :=
        finSumFinEquiv.trans (finCongr (Nat.two_mul 100).symm)
      rw [predVecKernel_apply, constPiPrior_apply, klDiv_pi_eq_sum,
        ← eSplit.sum_comp, Fintype.sum_sum_type]
      have hs1 : ∀ i : Fin 100,
          klDiv (pred (concatVec (fun j ↦ (p.2.1 j).1) (fun j ↦ (p.1 j).1)
            (eSplit (Sum.inl i)), p.2.2)) q₀ = ENNReal.ofReal (Real.log (4 / 3)) := fun i ↦ by
        have he1 : eSplit (Sum.inl i) = idx₁ 100 i :=
          Fin.ext (by dsimp [eSplit]; rw [finSumFinEquiv_apply_left, Fin.val_castAdd, val_idx₁])
        have hb : memHit (fun j : Fin 100 ↦ (p.2.1 j).1) (p.2.1 i).1 = true :=
          memHit_eq_true.mpr ⟨i, rfl⟩
        rw [he1, concatVec_idx₁, hw]
        change klDiv (if memHit (fun j ↦ (p.2.1 j).1) (p.2.1 i).1 then _ else _) q₀ = _
        rw [hb]; exact hkl0
      have hs2 : ∀ i : Fin 100,
          klDiv (pred (concatVec (fun j ↦ (p.2.1 j).1) (fun j ↦ (p.1 j).1)
            (eSplit (Sum.inr i)), p.2.2)) q₀ =
            ENNReal.ofReal ((1 / 2) * Real.log (4 / 3)) := fun i ↦ by
        have he2 : eSplit (Sum.inr i) = idx₂ 100 i :=
          Fin.ext (by dsimp [eSplit]; rw [finSumFinEquiv_apply_right, Fin.val_natAdd, val_idx₂,
            Nat.add_comm])
        have hb : memHit (fun j : Fin 100 ↦ (p.2.1 j).1) (p.1 i).1 = false :=
          memHit_eq_false.mpr fun j hj ↦ hmiss_p i j hj.symm
        rw [he2, concatVec_idx₂, hw]
        change klDiv (if memHit (fun j ↦ (p.2.1 j).1) (p.1 i).1 then _ else _) q₀ = _
        rw [hb]; exact hklHalf
      simp_rw [hs1, hs2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hc : 0 ≤ Real.log (4 / 3) := Real.log_nonneg (by norm_num)
      rw [← ENNReal.ofReal_natCast, Nat.cast_ofNat,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.toReal_ofReal (by positivity)]; ring
    have hlog43 : Real.log (4 / 3) < 288 / 1000 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
      linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
    have hlog200 : Real.log ((100 : ℝ) / (1 / 2)) < 55 / 10 := by
      rw [show (100 : ℝ) / (1 / 2) = 2 * 10 ^ 2 by norm_num,
        Real.log_mul two_ne_zero (by norm_num), Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9, log_ten_lt_bound]
    change empiricalRisk pred p.1 p.2.2 ≤ _ at hmem; rw [he_half, hkl_val] at hmem; linarith
  have hhD_le : P.real
      {p | (100 : ℝ) * hD (empiricalRisk pred p.1 p.2.2) (empiricalRisk pred p.2.1 p.2.2) ≤
        (klDiv (predVecKernel pred
            (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
          (Q (concatVec p.2.1 p.1))).toReal + Real.log ((100 : ℝ) / (1 / 2))} ≤
      P.real
        {p | empiricalRisk pred p.1 p.2.2 ≤
          ((klDiv (predVecKernel pred
              (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
            (Q (concatVec p.2.1 p.1))).toReal + Real.log ((100 : ℝ) / (1 / 2))) /
              (100 : ℝ)} := by
    refine measureReal_mono_ae ?_
    filter_upwards [ae_ghost_memAlg_good 100 99999] with p ⟨_, hs, hw⟩ hmem
    have he0 : empiricalRisk pred p.2.1 p.2.2 = 0 := by rw [hw]; exact hemp_pt p.2.1 hs
    have hle := le_hD_zero_right
      ⟨empiricalRisk_nonneg pred p.1 p.2.2, empiricalRisk_le_one pred p.1 p.2.2⟩
    change (100 : ℝ) * hD _ _ ≤ _ at hmem; rw [he0] at hmem
    change empiricalRisk pred p.1 p.2.2 ≤ _; linarith
  refine ⟨memMu 99999, memAlg 100 99999, pred, Q, inferInstance, inferInstance, hpredM,
    inferInstance, isTypeIISymmetric_constPiPrior q₀, fun p ↦ ?_, ?_, by linarith, by linarith⟩
  · rw [predVecKernel_apply, constPiPrior_apply, klDiv_pi_eq_sum]
    refine ENNReal.sum_ne_top.mpr fun k _ ↦ ?_
    change klDiv (if memHit p.2.2 _ then Measure.dirac 0 else pHalf) q₀ ≠ ⊤
    split_ifs <;> [rw [hkl0]; rw [hklHalf]] <;> exact ENNReal.ofReal_ne_top
  · filter_upwards [ae_ghost_memAlg_good 100 99999] with p ⟨_, hs, hw⟩
    rw [hw]; exact hemp_pt p.2.1 hs

private lemma pi_dirac_eq {m : ℕ} {α : Type*} [MeasurableSpace α] (u : Fin m → α) :
    (Measure.pi fun k : Fin m ↦ Measure.dirac (u k)) = Measure.dirac u := by
  refine Measure.pi_eq fun E hE ↦ ?_
  rw [Measure.dirac_apply' u (MeasurableSet.univ_pi hE)]
  by_cases hu : ∀ k : Fin m, u k ∈ E k
  · have hmem : u ∈ Set.univ.pi E := fun k _ ↦ hu k
    have h1 : ∀ k : Fin m, Measure.dirac (u k) (E k) = 1 := fun k ↦ by
      rw [Measure.dirac_apply' _ (hE k), Set.indicator_of_mem (hu k), Pi.one_apply]
    simp [Set.indicator_of_mem hmem, h1]
  · push Not at hu; rcases hu with ⟨k₀, hk₀⟩
    have hnot : u ∉ Set.univ.pi E := fun h ↦ hk₀ (h k₀ (Set.mem_univ k₀))
    rw [Set.indicator_of_notMem hnot]
    exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (by
      rw [Measure.dirac_apply' _ (hE k₀), Set.indicator_of_notMem hk₀])).symm

/-- **Finite-carrier counterexample to small-sample $n = 1$ tail bound even in nats**: at $n = 1,
K = 2, \delta = 2/5$, there exist $\mu$ on `Fin 2 × Fin 2`, Markov `alg` and `pred`, and a Type-II
symmetric Markov prior `Q` with $D_{\mathrm{KL}} = 0$ everywhere such that
$1 \cdot h_{D,\mathrm{nats}}(\hat{\mathcal{L}}(S', W), \hat{\mathcal{L}}(S, W)) \le
D_{\mathrm{KL}} + \log(1 / \delta)$ holds with probability $1/2 < 1 - \delta$. -/
theorem label_tail_bound_hDNats_n_eq_one_counterexample :
    ∃ (μ : Measure (Fin 2 × Fin 2)) (alg : Kernel (Fin 1 → Fin 2 × Fin 2) Unit)
      (pred : Kernel (Fin 2 × Unit) (Fin 2))
      (Q : Kernel (Fin (2 * 1) → Fin 2 × Fin 2) (Fin (2 * 1) → Fin 2))
      (_ : IsProbabilityMeasure μ) (_ : IsMarkovKernel alg) (_ : IsMarkovKernel pred)
      (_ : IsMarkovKernel Q), IsTypeIISymmetric Q ∧
      (∀ p : (Fin 1 → Fin 2 × Fin 2) × ((Fin 1 → Fin 2 × Fin 2) × Unit),
        klDiv (predVecKernel pred
            (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
          (Q (concatVec p.2.1 p.1)) = 0) ∧
      (ghostTrainModelMeasure μ alg).real
        {p | (((1 : ℝ) * hDNats (empiricalRisk pred p.1 p.2.2)
            (empiricalRisk pred p.2.1 p.2.2) : ℝ) : EReal) ≤
          (klDiv (predVecKernel pred
              (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
            (Q (concatVec p.2.1 p.1)) : EReal) +
            (Real.log ((1 : ℝ) / (2 / 5)) : EReal)} < 1 - 2 / 5 := by
  let alg : Kernel (Fin 1 → Fin 2 × Fin 2) Unit := Kernel.const _ (Measure.dirac ())
  let pred : Kernel (Fin 2 × Unit) (Fin 2) := Kernel.deterministic Prod.fst measurable_fst
  let Q : Kernel (Fin (2 * 1) → Fin 2 × Fin 2) (Fin (2 * 1) → Fin 2) :=
    Kernel.deterministic (fun z2 k ↦ (z2 k).1) (measurable_of_countable _)
  have hQsym : IsTypeIISymmetric Q := by
    rw [isTypeIISymmetric_def]; intro π v; simp only [Q, Kernel.deterministic_apply]
    rw [Measure.map_dirac' (measurable_permuteVec π)]; congr 1; ext k; simp [permuteVec_apply]
  have hkl0 : ∀ p : (Fin 1 → Fin 2 × Fin 2) × ((Fin 1 → Fin 2 × Fin 2) × Unit),
      klDiv (predVecKernel pred
          (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
        (Q (concatVec p.2.1 p.1)) = 0 := fun p ↦ by
    set x2 := concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1)
    have h1 : predVecKernel pred (x2, p.2.2) = Measure.dirac x2 := by
      rw [predVecKernel_apply, show (fun k : Fin (2 * 1) ↦ pred (x2 k, p.2.2)) =
        fun k ↦ Measure.dirac (x2 k) by ext k; simp [pred, Kernel.deterministic_apply],
        pi_dirac_eq]
    have h2 : Q (concatVec p.2.1 p.1) = Measure.dirac x2 := by
      simp only [Q, Kernel.deterministic_apply]
      congr 1; ext k; rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [x2]
    rw [h1, h2, klDiv_self]
  refine ⟨memMu 1, alg, pred, Q, inferInstance, inferInstance, inferInstance, inferInstance,
    hQsym, hkl0, ?_⟩
  set P := ghostTrainModelMeasure (memMu 1) alg
  let s₀ : Fin 1 → Fin 2 × Fin 2 := fun _ ↦ (0, 0)
  let s₁ : Fin 1 → Fin 2 × Fin 2 := fun _ ↦ (1, 0)
  let p₁ : (Fin 1 → Fin 2 × Fin 2) × ((Fin 1 → Fin 2 × Fin 2) × Unit) := (s₁, (s₀, ()))
  let p₂ : (Fin 1 → Fin 2 × Fin 2) × ((Fin 1 → Fin 2 × Fin 2) × Unit) := (s₀, (s₁, ()))
  have hs_mass : ∀ x : Fin 2, sampleMeasure (memMu 1) 1 {fun _ : Fin 1 ↦ (x, (0 : Fin 2))} =
      1 / 2 := fun x ↦ by
    rw [show ({fun _ : Fin 1 ↦ (x, (0 : Fin 2))} : Set _) = Set.univ.pi (fun _ ↦ {(x, 0)}) by
      ext f; simp [funext_iff], sampleMeasure_def, Measure.pi_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, pow_one, memMu,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
      show (fun a : Fin 2 ↦ (a, (0 : Fin 2))) ⁻¹' {(x, (0 : Fin 2))} = {x} by ext a; simp,
      ProbabilityTheory.uniformOn_univ, Measure.count_singleton' (measurableSet_singleton x),
      Fintype.card_fin]; norm_num
  have hp_mass : ∀ a b : Fin 2,
      P {(fun _ ↦ (a, (0 : Fin 2)), (fun _ ↦ (b, (0 : Fin 2)), ()))} = 1 / 4 := fun a b ↦ by
    have hP_eq : P = (sampleMeasure (memMu 1) 1).prod ((sampleMeasure (memMu 1) 1).prod
        (Measure.dirac ())) := by
      change ghostTrainModelMeasure (memMu 1) alg = _
      rw [ghostTrainModelMeasure_def, trainModelMeasure_def, Measure.compProd_const]
    rw [hP_eq, show ({(fun _ : Fin 1 ↦ (a, (0 : Fin 2)), (fun _ : Fin 1 ↦ (b, (0 : Fin 2)), ()))} :
        Set _) = {fun _ ↦ (a, (0 : Fin 2))} ×ˢ {(fun _ ↦ (b, (0 : Fin 2)), ())} by
          ext q; simp [Prod.ext_iff], Measure.prod_prod,
      show ({(fun _ : Fin 1 ↦ (b, (0 : Fin 2)), ())} : Set _) =
        {fun _ ↦ (b, (0 : Fin 2))} ×ˢ {()} by ext q; simp [Prod.ext_iff],
      Measure.prod_prod, hs_mass a, hs_mass b,
      Measure.dirac_apply' _ (measurableSet_singleton ()), Set.indicator_of_mem rfl]
    simp only [Pi.one_apply, mul_one, one_div]
    rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
  have hp12_ne : p₁ ≠ p₂ := fun h ↦ by
    have := congrFun (congrArg Prod.fst h) 0; simp [p₁, p₂, s₀, s₁] at this
  have hpair_real : P.real ({p₁, p₂} : Set _) = 1 / 2 := by
    rw [Measure.real, Set.insert_eq,
      measure_union (Set.disjoint_singleton.mpr hp12_ne) (measurableSet_singleton _),
      hp_mass 1 0, hp_mass 0 1, ENNReal.toReal_add (by norm_num) (by norm_num)]; norm_num
  have her0 : empiricalRisk pred s₀ () = 0 := by
    simp [empiricalRisk_def, predLoss_def, pred, s₀, Kernel.deterministic_apply]
  have her1 : empiricalRisk pred s₁ () = 1 := by
    simp [empiricalRisk_def, predLoss_def, pred, s₁, Kernel.deterministic_apply]
  have hlog_lt : Real.log ((1 : ℝ) / (2 / 5)) < 2 * Real.log 2 := by
    rw [← Real.log_four_eq]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have hle : P.real {p | (((1 : ℝ) * hDNats (empiricalRisk pred p.1 p.2.2)
        (empiricalRisk pred p.2.1 p.2.2) : ℝ) : EReal) ≤
      (klDiv (predVecKernel pred
          (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
        (Q (concatVec p.2.1 p.1)) : EReal) + (Real.log ((1 : ℝ) / (2 / 5)) : EReal)} ≤
      P.real ({p₁, p₂} : Set _)ᶜ := measureReal_mono fun p hp hmem ↦ by
    change (((1 : ℝ) * hDNats _ _ : ℝ) : EReal) ≤ _ at hp
    rw [hkl0 p, EReal.coe_ennreal_zero, zero_add, EReal.coe_le_coe_iff, one_mul] at hp
    rcases hmem with rfl | rfl
    · rw [her1, her0, hDNats_one_zero] at hp; linarith
    · rw [her0, her1, hDNats_zero_one] at hp; linarith
  have hc : P.real ({p₁, p₂} : Set _)ᶜ = 1 - P.real ({p₁, p₂} : Set _) := by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  linarith

end Counterexamples

end Papers.arxiv_2402_03254

end
