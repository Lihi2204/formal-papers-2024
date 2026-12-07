module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Pallage, Antoine Lesage-Landry,
   "Wasserstein Distributionally Robust Shallow Convex Neural Networks", arXiv:2407.16800 (v3),
   https://arxiv.org/abs/2407.16800. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16800.Defs
public import PaperLib.Optimization.WassersteinDRO.DualNorm
public import PaperLib.Probability.Independence.IIDSample
public import TauCeti.Analysis.Convex.Conjugate
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic

/-!
# Linear-Regression Decoupling and Wasserstein DRO Reformulations for SCNNs

Formalization of Section 3 (`\label{sec:wdroscnn}`, `main.tex:428–551`) and Appendix A
(`\label{sec:AnnA}`, `main.tex:1065–1116`) of `arXiv:2407.16800v3`: Assumption 1
(`ProbabilityTheory.IsIIDSample`) and measurability of modified-sample maps; Lemma 1,
LASSO/Ridge/separable equivalences, and
`exists_colVec_rowWeightMatrix_ne_scnnPredict`; Lemma 2 and Example 1;
Appendix A (`DualAFeasible`, `DualBFeasible`, Fenchel conjugate, dual-norm regularizer, and
`exists_abs_le_scnnRegWeight_not_bddAbove`); and Proposition 1 establishing
`WDR1-SCNNT` and `WDR2-SCNNT`, convexity, bias-augmented reformulations, and an active witness.
-/

public section

namespace Papers.arxiv_2407_16800

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### 1. Assumption 1 (`ass:z_iid`) and measurability of modified-sample expansions -/

/-- Finite product realization of `ProbabilityTheory.IsIIDSample`: coordinate projections on
`Measure.pi (fun _ : ι ↦ P)` form an i.i.d. sample with common marginal law `P`
(Assumption 1, `main.tex:432–434`). -/
theorem isIIDSample_pi_eval {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] :
    ProbabilityTheory.IsIIDSample (fun i (ω : ι → E) ↦ ω i) P (Measure.pi fun _ : ι ↦ P) :=
  ProbabilityTheory.isIIDSample_iff.mpr
    ⟨iIndepFun_pi fun _ ↦ measurable_id.aemeasurable, fun i ↦ measurable_pi_apply i,
      fun i ↦ (measurePreserving_eval (μ := fun _ : ι ↦ P) i).map_eq⟩

/-- Measurability of the half-space activation indicator `x ↦ actBit x s`. -/
theorem measurable_actBit {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ actBit x s) := by
  rw [funext fun x ↦ actBit_def x s]
  exact Measurable.ite
    (measurableSet_le measurable_const (continuous_id.inner continuous_const).measurable)
    measurable_const measurable_const

private lemma measurable_coord_mul_actBit {d : ℕ} (k : Fin d) (s : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x k * actBit x s) :=
  ((measurable_pi_apply k).comp (WithLp.measurable_ofLp 2 _)).mul (measurable_actBit s)

/-- Measurability of the single-block feature expansion `expandedFeature S`. -/
theorem measurable_expandedFeature {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    Measurable (expandedFeature S) := by
  rw [measurable_pi_iff]; intro idx; obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simpa [expandedFeature_finProdFinEquiv] using measurable_coord_mul_actBit k (S i)

/-- Measurability of the doubled feature expansion `modifiedFeature S`. -/
theorem measurable_modifiedFeature {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    Measurable (modifiedFeature S) := by
  rw [measurable_pi_iff]; intro idx; obtain ⟨s, rfl⟩ := (modFeatureIdxEquiv P d).surjective idx
  rcases s with ⟨i, k⟩ | ⟨i, k⟩ <;>
    simpa [modifiedFeature_inl, modifiedFeature_inr] using measurable_coord_mul_actBit k (S i)

/-- Measurability of `(x, y) ↦ modifiedSample S x y` (`main.tex:478–483`). -/
theorem measurable_modifiedSample {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ modifiedSample S z.1 z.2) := by
  rw [measurable_pi_iff]
  refine Fin.lastCases (by simpa [modifiedSample_last] using measurable_snd) fun idx ↦ ?_
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ modifiedFeature S z.1 idx) :=
    ((measurable_pi_apply idx).comp (measurable_modifiedFeature S)).comp measurable_fst
  simpa only [modifiedSample_castSucc] using hm

/-- Measurability of `(x, y) ↦ modifiedSampleLp p S x y` into `PiLp p`. -/
theorem measurable_modifiedSampleLp (p : ℝ≥0∞) {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ modifiedSampleLp p S z.1 z.2) := by
  rw [funext fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ modifiedSampleLp_def p S z.1 z.2]
  exact (WithLp.measurable_toLp p _).comp (measurable_modifiedSample S)

/-- Bias-augmented modified sample in `PiLp p (fun _ : Fin (2 * (P * d) + 2) ↦ ℝ)`
(`main.tex:550`). -/
def augmentedModifiedSampleLp (p : ℝ≥0∞) {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : PiLp p (fun _ : Fin (2 * (P * d) + 2) ↦ ℝ) :=
  WithLp.toLp p (augmentedModifiedSample S x y)

/-- Coordinate projection of `augmentedModifiedSampleLp`. -/
@[simp] theorem ofLp_augmentedModifiedSampleLp (p : ℝ≥0∞) {P d : ℕ}
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    WithLp.ofLp (augmentedModifiedSampleLp p S x y) = augmentedModifiedSample S x y := by rfl

/-- Measurability of `(x, y) ↦ augmentedModifiedSampleLp p S x y`. -/
theorem measurable_augmentedModifiedSampleLp (p : ℝ≥0∞) {P d : ℕ}
    (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ augmentedModifiedSampleLp p S z.1 z.2) := by
  refine (WithLp.measurable_toLp p _).comp (measurable_pi_iff.mpr ?_)
  refine Fin.lastCases (by simpa [augmentedModifiedSample_last] using measurable_snd)
    (Fin.lastCases (by simp [augmentedModifiedSample_castSucc_last]) fun idx ↦ ?_)
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ modifiedFeature S z.1 idx) :=
    ((measurable_pi_apply idx).comp (measurable_modifiedFeature S)).comp measurable_fst
  simpa only [augmentedModifiedSample_castSucc_castSucc] using hm

/-! ### 2. Lemma 1 (`lem:linreg`), LASSO/Ridge equivalence, and transpose counterexample -/

/-- Dataset `ℓ₁` training loss `∑ j : Fin N, |ŷ j - y j|` (`main.tex:311, 443`). -/
def l1DatasetLoss {N : ℕ} (ŷ y : Fin N → ℝ) : ℝ := ∑ j : Fin N, |ŷ j - y j|

/-- Definitional unfolding of `l1DatasetLoss`. -/
lemma l1DatasetLoss_def {N : ℕ} (ŷ y : Fin N → ℝ) :
    l1DatasetLoss ŷ y = ∑ j : Fin N, |ŷ j - y j| := by rfl

/-- **Lemma 1 objective identity** (`\label{lem:linreg}`, `main.tex:443–450`). -/
theorem l1DatasetLoss_scnnDatasetPredict {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) :
    l1DatasetLoss (scnnDatasetPredict X S ν ω) y =
      ∑ j : Fin N, |dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j))| := by
  rw [l1DatasetLoss_def]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [scnnDatasetPredict_apply, dotProduct_scnnRegWeight_modifiedSample]

/-- **Lemma 1 (`\label{lem:linreg}`, `main.tex:438–457`)**: `ℓ₁`-loss SCNN training has the exact
same optimal value as cone-constrained linear regression over `β = scnnRegWeight ν ω`. -/
theorem scnnOptVal_l1DatasetLoss_eq {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) :
    scnnOptVal X S (fun ŷ ↦ l1DatasetLoss ŷ y) =
      sInf ((fun β : Fin (2 * (P * d) + 1) → ℝ ↦
          ∑ j : Fin N, |dotProduct β (modifiedSample S (X j) (y j))|) ''
        {β | ∃ ν ω : Fin P → EuclideanSpace ℝ (Fin d),
          scnnConeFeasible X S ν ω ∧ β = scnnRegWeight ν ω}) := by
  rw [scnnOptVal_def]; congr 1; ext val; constructor
  · rintro ⟨⟨ν, ω⟩, hfeas, rfl⟩
    exact ⟨scnnRegWeight ν ω, ⟨ν, ω, hfeas, rfl⟩, (l1DatasetLoss_scnnDatasetPredict X S ν ω y).symm⟩
  · rintro ⟨_, ⟨ν, ω, hfeas, rfl⟩, rfl⟩
    exact ⟨⟨ν, ω⟩, hfeas, l1DatasetLoss_scnnDatasetPredict X S ν ω y⟩

/-- **LASSO regularizer identity** (`main.tex:459–464`). -/
theorem lassoNeuronPenalty_eq_norm_scnnFeatureWeight {P d : ℕ}
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin P, (‖WithLp.toLp 1 (WithLp.ofLp (ν i))‖ + ‖WithLp.toLp 1 (WithLp.ofLp (ω i))‖) =
      ‖WithLp.toLp 1 (scnnFeatureWeight ν ω)‖ := by
  rw [PiLp.norm_eq_of_L1, sum_modFeatureIdx]
  simp only [PiLp.norm_eq_of_L1, Real.norm_eq_abs, scnnFeatureWeight_inl, scnnFeatureWeight_inr,
    abs_neg, Finset.sum_add_distrib]

/-- **Ridge regularizer identity** (`main.tex:459–464`). -/
theorem ridgeNeuronPenalty_eq_norm_sq_scnnFeatureWeight {P d : ℕ}
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin P, (‖ν i‖ ^ 2 + ‖ω i‖ ^ 2) = ‖WithLp.toLp 2 (scnnFeatureWeight ν ω)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_modFeatureIdx]
  simp only [EuclideanSpace.real_norm_sq_eq, scnnFeatureWeight_inl, scnnFeatureWeight_inr, neg_sq,
    Finset.sum_add_distrib]

private lemma regScnnOptVal_eq {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (r₁ r₂ : (Fin P → EuclideanSpace ℝ (Fin d)) → (Fin P → EuclideanSpace ℝ (Fin d)) → ℝ)
    (hr : ∀ ν ω, r₁ ν ω = r₂ ν ω) :
    sInf ((fun nw : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
        l1DatasetLoss (scnnDatasetPredict X S nw.1 nw.2) y + r₁ nw.1 nw.2) ''
      {nw | scnnConeFeasible X S nw.1 nw.2}) =
    sInf ((fun nw : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
        (∑ j : Fin N, |y j - dotProduct (scnnFeatureWeight nw.1 nw.2) (modifiedFeature S (X j))|) +
          r₂ nw.1 nw.2) '' {nw | scnnConeFeasible X S nw.1 nw.2}) := by
  congr 1; refine Set.image_congr fun nw _ ↦ ?_; rw [hr, l1DatasetLoss_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [scnnDatasetPredict_apply, ← dotProduct_scnnFeatureWeight_modifiedFeature, abs_sub_comm]

/-- **LASSO-regularized SCNN equivalence** (`main.tex:460–464`). -/
theorem lassoScnnOptVal_eq {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) :
    sInf ((fun nw : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
        l1DatasetLoss (scnnDatasetPredict X S nw.1 nw.2) y +
          ∑ i : Fin P,
            (‖WithLp.toLp 1 (WithLp.ofLp (nw.1 i))‖ + ‖WithLp.toLp 1 (WithLp.ofLp (nw.2 i))‖)) ''
      {nw | scnnConeFeasible X S nw.1 nw.2}) =
    sInf ((fun nw : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
        (∑ j : Fin N, |y j - dotProduct (scnnFeatureWeight nw.1 nw.2) (modifiedFeature S (X j))|) +
          ‖WithLp.toLp 1 (scnnFeatureWeight nw.1 nw.2)‖) ''
      {nw | scnnConeFeasible X S nw.1 nw.2}) :=
  regScnnOptVal_eq X S y _ _ lassoNeuronPenalty_eq_norm_scnnFeatureWeight

/-- **Ridge-regularized SCNN equivalence** (`main.tex:460–464`). -/
theorem ridgeScnnOptVal_eq {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) :
    sInf ((fun nw : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
        l1DatasetLoss (scnnDatasetPredict X S nw.1 nw.2) y +
          ∑ i : Fin P, (‖nw.1 i‖ ^ 2 + ‖nw.2 i‖ ^ 2)) ''
      {nw | scnnConeFeasible X S nw.1 nw.2}) =
    sInf ((fun nw : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
        (∑ j : Fin N, |y j - dotProduct (scnnFeatureWeight nw.1 nw.2) (modifiedFeature S (X j))|) +
          ‖WithLp.toLp 2 (scnnFeatureWeight nw.1 nw.2)‖ ^ 2) ''
      {nw | scnnConeFeasible X S nw.1 nw.2}) :=
  regScnnOptVal_eq X S y _ _ ridgeNeuronPenalty_eq_norm_sq_scnnFeatureWeight

/-- **Separable-loss decoupling** (`main.tex:466`). -/
theorem sum_separableLoss_scnnDatasetPredict {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (φ : Fin N → ℝ → ℝ) :
    ∑ j : Fin N, φ j (scnnDatasetPredict X S ν ω j - y j) =
      ∑ j : Fin N, φ j (dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j))) :=
  Finset.sum_congr rfl fun j _ ↦ by
    rw [scnnDatasetPredict_apply, dotProduct_scnnRegWeight_modifiedSample]

/-- **Transpose counterexample (`main.tex:308, 447`)**: on `P = 2, d = 2`, cone-feasible `(ν, ω)`
exist where untransposed `colVec (rowWeightMatrix (ν - ω))` disagrees with `scnnPredict`. -/
theorem exists_colVec_rowWeightMatrix_ne_scnnPredict :
    ∃ (X : Fin 1 → EuclideanSpace ℝ (Fin 2)) (S ν ω : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      scnnConeFeasible X S ν ω ∧
      dotProduct (colVec (rowWeightMatrix (ν - ω))) (expandedFeature S (X 0)) ≠
        scnnPredict S ν ω (X 0) ∧
      dotProduct (Fin.snoc (colVec (rowWeightMatrix (ν - ω))) (-1))
          (Fin.snoc (expandedFeature S (X 0)) 0) ≠ scnnPredict S ν ω (X 0) - 0 := by
  let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
  let S : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![-1, 0]]
  let ν : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![S 0, 0]
  have h0 : (0 : ℝ) ≤ ⟪X 0, S 0⟫_ℝ := by
    simp [X, S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have h1 : ⟪X 0, S 1⟫_ℝ < 0 := by
    simp [X, S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hfeas : scnnConeFeasible X S ν 0 := scnnConeFeasible_iff.mpr fun i ↦ by
    fin_cases i
    · exact ⟨self_mem_activationCone_actDiag X (S 0), zero_mem_activationCone _ _⟩
    · exact ⟨zero_mem_activationCone _ _, zero_mem_activationCone _ _⟩
  have hpred : scnnPredict S ν 0 (X 0) = 1 := by
    rw [scnnPredict_def, Fin.sum_univ_two, actBit_of_nonneg h0, actBit_of_neg h1]
    simp [X, S, ν, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hbad : dotProduct (colVec (rowWeightMatrix (ν - 0))) (expandedFeature S (X 0)) = 0 := by
    rw [expandedFeature_def, dotProduct_colVec, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, rowWeightMatrix_apply, featureActMatrix_apply]
    rw [actBit_of_nonneg h0, actBit_of_neg h1]
    simp [X, S, ν]
  refine ⟨X, S, ν, 0, hfeas, by rw [hbad, hpred]; norm_num, ?_⟩
  rw [dotProduct, Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
  change dotProduct (colVec (rowWeightMatrix (ν - 0))) (expandedFeature S (X 0)) + (-1) * 0 ≠ _
  rw [hbad, hpred]; norm_num

/-! ### 3. Lemma 2 (`lem:iid`) and Example 1 (`main.tex:469–512`) -/

/-- **Lemma 2 (`\label{lem:iid}`, `main.tex:469–484`)**: `modifiedSample S` preserves
`ProbabilityTheory.IsIIDSample` for any fixed sampling family `S`, pushing the common marginal law
`P₀` forward to `P₀.map (fun z ↦ modifiedSample S z.1 z.2)`. -/
theorem isIIDSample_modifiedSample {ι Ω : Type*} [MeasurableSpace Ω] {P d : ℕ} {μ : Measure Ω}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Z : ι → Ω → EuclideanSpace ℝ (Fin d) × ℝ} (hZ : ProbabilityTheory.IsIIDSample Z P₀ μ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.IsIIDSample (fun j ω ↦ modifiedSample S (Z j ω).1 (Z j ω).2)
      (P₀.map (fun z ↦ modifiedSample S z.1 z.2)) μ :=
  hZ.comp_measurable (measurable_modifiedSample S)

/-- `PiLp p` version of **Lemma 2**: `modifiedSampleLp p S` preserves
`ProbabilityTheory.IsIIDSample`, pushing `P₀` forward along `modifiedSampleLp p S`. -/
theorem isIIDSample_modifiedSampleLp (p : ℝ≥0∞) {ι Ω : Type*} [MeasurableSpace Ω] {P d : ℕ}
    {μ : Measure Ω} {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Z : ι → Ω → EuclideanSpace ℝ (Fin d) × ℝ} (hZ : ProbabilityTheory.IsIIDSample Z P₀ μ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.IsIIDSample (fun j ω ↦ modifiedSampleLp p S (Z j ω).1 (Z j ω).2)
      (P₀.map (fun z ↦ modifiedSampleLp p S z.1 z.2)) μ :=
  hZ.comp_measurable (measurable_modifiedSampleLp p S)

/-- **Product-measure pushforward law (`main.tex:485`)** for `modifiedSampleLp p S`. -/
theorem map_pi_modifiedSampleLp (p : ℝ≥0∞) {N P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin N ↦ μ).map (fun z j ↦ modifiedSampleLp p S (z j).1 (z j).2) =
      Measure.pi fun _ : Fin N ↦ μ.map (fun z ↦ modifiedSampleLp p S z.1 z.2) := by
  have hmeas := measurable_modifiedSampleLp p S
  have : IsProbabilityMeasure (μ.map fun z ↦ modifiedSampleLp p S z.1 z.2) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  exact Measure.pi_map_pi fun _ ↦ hmeas.aemeasurable

/-- **Example 1 feature-block expansion (`main.tex:497–507`)**: for `P = 3` and
`actVec S x = ![1, 0, 1]`, `expandedFeature S x` evaluates blockwise to `(x, 0, x)`. -/
theorem example1_expandedFeature_eq {d : ℕ} (S : Fin 3 → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (hact : actVec S x = ![1, 0, 1]) (i : Fin 3) (k : Fin d) :
    expandedFeature S x (finProdFinEquiv (i, k)) = (![WithLp.ofLp x, 0, WithLp.ofLp x] i) k := by
  have hi := congrFun hact i; rw [actVec_apply] at hi
  rw [expandedFeature_finProdFinEquiv, hi]; fin_cases i <;> simp

/-- **Example 1 modified-sample expansion (`main.tex:509`)**: under `actVec S x = ![1, 0, 1]`,
`modifiedSample S x y` equals `((x, 0, x), (x, 0, x), y)`. -/
theorem example1_modifiedSample_eq {d : ℕ} (S : Fin 3 → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) (hact : actVec S x = ![1, 0, 1]) :
    (∀ (i : Fin 3) (k : Fin d),
        modifiedSample S x y (modFeatureIdxEquiv 3 d (Sum.inl (i, k))).castSucc =
          (![WithLp.ofLp x, 0, WithLp.ofLp x] i) k ∧
        modifiedSample S x y (modFeatureIdxEquiv 3 d (Sum.inr (i, k))).castSucc =
          (![WithLp.ofLp x, 0, WithLp.ofLp x] i) k) ∧
      modifiedSample S x y (Fin.last (2 * (3 * d))) = y := by
  refine ⟨fun i k ↦ ?_, modifiedSample_last S x y⟩
  have hi := congrFun hact i; rw [actVec_apply] at hi
  rw [modifiedSample_castSucc, modifiedSample_castSucc, modifiedFeature_inl, modifiedFeature_inr,
    hi]; fin_cases i <;> simp

/-- Explicit non-degenerate witness on `d = 2` achieving `actVec S x = ![1, 0, 1]`
(`main.tex:491–495`). -/
theorem example1_actVec_witness :
    ∃ (S : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)),
      x ≠ 0 ∧ actVec S x = ![1, 0, 1] := by
  let S : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 1]]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
  refine ⟨S, x, fun hx ↦ by simpa [x] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx,
    funext fun i ↦ ?_⟩
  rw [actVec_apply, actBit_def]; fin_cases i <;>
    simp [S, x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

/-! ### 4. Appendix A (`sec:AnnA`), Proposition 1 (`pr:l1`), convexity, and bias extension -/

/-- Single-sample modified linear-regression absolute loss `|β^\top z|` (`main.tex:478, 1067`). -/
def modAbsLoss {m : ℕ} (β z : Fin m → ℝ) : ℝ := |dotProduct β z|

/-- Evaluation of `modAbsLoss`. -/
@[simp] theorem modAbsLoss_apply {m : ℕ} (β z : Fin m → ℝ) : modAbsLoss β z = |dotProduct β z| := by
  rfl

/-- Single-sample modified linear-regression loss on `PiLp p (fun _ : Fin m ↦ ℝ)`. -/
def modAbsLossLp (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} (β : Fin m → ℝ)
    (z : PiLp p (fun _ : Fin m ↦ ℝ)) : ℝ :=
  |Optimization.piLpDotFunctional p β z|

/-- Evaluation of `modAbsLossLp`. -/
@[simp] theorem modAbsLossLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} (β : Fin m → ℝ)
    (z : PiLp p (fun _ : Fin m ↦ ℝ)) : modAbsLossLp p β z = |dotProduct β (WithLp.ofLp z)| := by rfl

/-- `modAbsLossLp p β` is globally Lipschitz with constant `‖Optimization.piLpDotFunctional p β‖₊`.
-/
theorem lipschitzWith_modAbsLossLp (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} (β : Fin m → ℝ) :
    LipschitzWith ‖Optimization.piLpDotFunctional p β‖₊ (modAbsLossLp p β) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [modAbsLossLp_apply, modAbsLossLp_apply, Real.dist_eq, dist_eq_norm, coe_nnNorm]
  calc |(|dotProduct β (WithLp.ofLp x)| - |dotProduct β (WithLp.ofLp y)|)|
      ≤ |Optimization.piLpDotFunctional p β (x - y)| := by
        simpa [map_sub] using abs_abs_sub_abs_le_abs_sub
          (dotProduct β (WithLp.ofLp x)) (dotProduct β (WithLp.ofLp y))
    _ ≤ ‖Optimization.piLpDotFunctional p β‖ * ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using (Optimization.piLpDotFunctional p β).le_opNorm (x - y)

/-- Dual-A feasibility (`\label{eq:dual-a}`, `main.tex:1071–1072, 1080`). -/
def DualAFeasible {m : ℕ} (β θ : Fin m → ℝ) : Prop := ∃ lamA : ℝ, lamA ≤ 0 ∧ lamA • β = θ - β

/-- Definitional characterization of `DualAFeasible`. -/
@[simp] theorem dualAFeasible_iff {m : ℕ} {β θ : Fin m → ℝ} :
    DualAFeasible β θ ↔ ∃ lamA : ℝ, lamA ≤ 0 ∧ lamA • β = θ - β := by rfl

/-- Dual-B feasibility (`\label{eq:dual-b}`, `main.tex:1074–1075, 1081`). -/
def DualBFeasible {m : ℕ} (β θ : Fin m → ℝ) : Prop := ∃ lamB : ℝ, 0 ≤ lamB ∧ lamB • β = θ + β

/-- Definitional characterization of `DualBFeasible`. -/
@[simp] theorem dualBFeasible_iff {m : ℕ} {β θ : Fin m → ℝ} :
    DualBFeasible β θ ↔ ∃ lamB : ℝ, 0 ≤ lamB ∧ lamB • β = θ + β := by rfl

private lemma dotProduct_self_nonneg' {m : ℕ} (v : Fin m → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (v k)

private lemma halfspace_bddAbove_iff_collinear {m : ℕ} (u v : Fin m → ℝ) :
    BddAbove ((fun z : Fin m → ℝ ↦ dotProduct v z) '' {z | 0 ≤ dotProduct u z}) ↔
      ∃ lam : ℝ, lam ≤ 0 ∧ lam • u = v := by
  constructor
  · rintro ⟨M, hM⟩
    have hnp : ∀ z : Fin m → ℝ, 0 ≤ dotProduct u z → dotProduct v z ≤ 0 := fun z hz ↦ by
      by_contra hpos; push Not at hpos; let t : ℝ := (max M 0 + 1) / dotProduct v z
      have hvz : dotProduct v (t • z) ≤ M := hM ⟨t • z, by
        change 0 ≤ dotProduct u (t • z); rw [dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (div_nonneg (by positivity) hpos.le) hz, rfl⟩
      rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hvz
      linarith [le_max_left M 0]
    by_cases hu : dotProduct u u = 0
    · have hu0 := dotProduct_self_eq_zero.mp hu; subst hu0
      have hv0 := dotProduct_self_eq_zero.mp
        (le_antisymm (hnp v (by simp)) (dotProduct_self_nonneg' v))
      exact ⟨0, le_rfl, hv0.symm ▸ by simp⟩
    · have hu_pos : 0 < dotProduct u u := lt_of_le_of_ne (dotProduct_self_nonneg' u) (Ne.symm hu)
      let lam : ℝ := dotProduct v u / dotProduct u u; let r : Fin m → ℝ := v - lam • u
      have hur : dotProduct u r = 0 := by
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm u v]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ hu).symm
      have hrr : dotProduct r r ≤ 0 := by
        have hrr_eq : dotProduct r r = dotProduct v r - lam * dotProduct u r := by
          change dotProduct (v - lam • u) r = _
          rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
        rw [hrr_eq, hur, mul_zero, sub_zero]
        exact hnp r hur.symm.le
      exact ⟨lam, div_nonpos_of_nonpos_of_nonneg (hnp u hu_pos.le) hu_pos.le,
        (sub_eq_zero.mp (dotProduct_self_eq_zero.mp
          (le_antisymm hrr (dotProduct_self_nonneg' r)))).symm⟩
  · rintro ⟨lam, hlam, rfl⟩; refine ⟨0, ?_⟩; rintro _ ⟨z, hz, rfl⟩
    dsimp only; rw [smul_dotProduct, smul_eq_mul]; exact mul_nonpos_of_nonpos_of_nonneg hlam hz

/-- Half-space conjugate finiteness equivalence (`main.tex:1068–1077`). -/
theorem bddAbove_range_sub_modAbsLoss_iff_dual {m : ℕ} (β θ : Fin m → ℝ) :
    BddAbove (Set.range fun z : Fin m → ℝ ↦ dotProduct θ z - modAbsLoss β z) ↔
      DualAFeasible β θ ∧ DualBFeasible β θ := by
  rw [dualAFeasible_iff, dualBFeasible_iff, ← halfspace_bddAbove_iff_collinear β (θ - β)]
  have hB : (∃ lamB : ℝ, 0 ≤ lamB ∧ lamB • β = θ + β) ↔
      BddAbove ((fun z : Fin m → ℝ ↦ dotProduct (θ + β) z) '' {z | dotProduct β z ≤ 0}) := by
    rw [show {z : Fin m → ℝ | dotProduct β z ≤ 0} = {z | 0 ≤ dotProduct (-β) z} by
      ext z; simp [neg_dotProduct], halfspace_bddAbove_iff_collinear (-β) (θ + β)]
    exact ⟨fun ⟨l, hl, h⟩ ↦ ⟨-l, neg_nonpos.mpr hl, by simpa using h⟩,
      fun ⟨l, hl, h⟩ ↦ ⟨-l, neg_nonneg.mpr hl, by simpa using h⟩⟩
  rw [hB]; constructor
  · rintro ⟨M, hM⟩; refine ⟨⟨M, ?_⟩, ⟨M, ?_⟩⟩ <;> rintro _ ⟨z, hz, rfl⟩ <;> have h := hM ⟨z, rfl⟩
    · dsimp only at h ⊢; rwa [modAbsLoss_apply, abs_of_nonneg hz, ← sub_dotProduct] at h
    · dsimp only at h ⊢; rwa [modAbsLoss_apply, abs_of_nonpos hz, sub_neg_eq_add,
        ← add_dotProduct] at h
  · rintro ⟨⟨MA, hMA⟩, ⟨MB, hMB⟩⟩; refine ⟨max MA MB, ?_⟩; rintro _ ⟨z, rfl⟩; dsimp only
    rcases le_total 0 (dotProduct β z) with hz | hz
    · rw [modAbsLoss_apply, abs_of_nonneg hz, ← sub_dotProduct]
      exact (hMA ⟨z, hz, rfl⟩).trans (le_max_left MA MB)
    · rw [modAbsLoss_apply, abs_of_nonpos hz, sub_neg_eq_add, ← add_dotProduct]
      exact (hMB ⟨z, hz, rfl⟩).trans (le_max_right MA MB)

/-- **Appendix A collinearity characterization (`main.tex:1079–1087`)**. -/
theorem dualAFeasible_and_dualBFeasible_iff {m : ℕ} (β θ : Fin m → ℝ) :
    DualAFeasible β θ ∧ DualBFeasible β θ ↔ ∃ α ∈ Set.Icc (-1 : ℝ) 1, θ = α • β := by
  constructor
  · rintro ⟨⟨lamA, hlamA, hA⟩, ⟨lamB, hlamB, hB⟩⟩
    by_cases hβ : β = 0
    · subst hβ; exact ⟨0, ⟨by norm_num, by norm_num⟩, by simpa using hA.symm⟩
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hβ
      have hθA : θ = (1 + lamA) • β := by ext i; have := congrFun hA i; simp at this ⊢; linarith
      have hθB : θ = (lamB - 1) • β := by ext i; have := congrFun hB i; simp at this ⊢; linarith
      have _ := mul_right_cancel₀ hk (by simpa using congrFun (hθA.symm.trans hθB) k)
      exact ⟨1 + lamA, ⟨by linarith, by linarith⟩, hθA⟩
  · rintro ⟨α, ⟨hα_lo, hα_hi⟩, rfl⟩
    refine ⟨⟨α - 1, by linarith, ?_⟩, ⟨α + 1, by linarith, ?_⟩⟩ <;> (ext i; simp; ring)

/-- Forward coordinatewise bound `|θ k| ≤ |β k|` (`\label{eq:theta_beta}`, `main.tex:1083`). -/
theorem abs_le_of_dualFeasible {m : ℕ} {β θ : Fin m → ℝ}
    (h : DualAFeasible β θ ∧ DualBFeasible β θ) (k : Fin m) : |θ k| ≤ |β k| := by
  obtain ⟨α, ⟨hlo, hhi⟩, rfl⟩ := (dualAFeasible_and_dualBFeasible_iff β θ).mp h
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨hlo, hhi⟩)

/-- Exact finiteness domain of `z ↦ θ ⬝ᵥ z - modAbsLoss β z`. -/
theorem bddAbove_range_sub_modAbsLoss_iff {m : ℕ} (β θ : Fin m → ℝ) :
    BddAbove (Set.range fun z : Fin m → ℝ ↦ dotProduct θ z - modAbsLoss β z) ↔
      ∃ α ∈ Set.Icc (-1 : ℝ) 1, θ = α • β :=
  (bddAbove_range_sub_modAbsLoss_iff_dual β θ).trans (dualAFeasible_and_dualBFeasible_iff β θ)

/-- When `θ = α • β` with `α ∈ [-1, 1]`, the conjugate `sSup` equals `0`. -/
theorem sSup_range_sub_modAbsLoss_eq_zero {m : ℕ} {β θ : Fin m → ℝ}
    (h : ∃ α ∈ Set.Icc (-1 : ℝ) 1, θ = α • β) :
    sSup (Set.range fun z : Fin m → ℝ ↦ dotProduct θ z - modAbsLoss β z) = 0 := by
  obtain ⟨α, ⟨hlo, hhi⟩, rfl⟩ := h
  have hle : ∀ z : Fin m → ℝ, dotProduct (α • β) z - modAbsLoss β z ≤ 0 := fun z ↦ by
    rw [smul_dotProduct, smul_eq_mul, modAbsLoss_apply, sub_nonpos]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨hlo, hhi⟩)))
  refine le_antisymm (csSup_le ⟨0, ⟨0, by simp⟩⟩ ?_) (le_csSup ⟨0, ?_⟩ ⟨0, by simp⟩) <;>
    (rintro _ ⟨z, rfl⟩; exact hle z)

/-- Canonical bilinear dot-product pairing between `PiLp p (fun _ : Fin m ↦ ℝ)` and `Fin m → ℝ`. -/
def piLpDotPairing (p : ℝ≥0∞) {m : ℕ} :
    PiLp p (fun _ : Fin m ↦ ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun z := { toFun := fun θ ↦ dotProduct θ (WithLp.ofLp z)
               map_add' := fun θ₁ θ₂ ↦ add_dotProduct θ₁ θ₂ (WithLp.ofLp z)
               map_smul' := fun c θ ↦ by simp [smul_dotProduct] }
  map_add' z₁ z₂ := LinearMap.ext fun θ ↦ dotProduct_add θ (WithLp.ofLp z₁) (WithLp.ofLp z₂)
  map_smul' c z := LinearMap.ext fun θ ↦ by simp [dotProduct_smul]

/-- Evaluation of `piLpDotPairing`. -/
@[simp] theorem piLpDotPairing_apply (p : ℝ≥0∞) {m : ℕ} (z : PiLp p (fun _ : Fin m ↦ ℝ))
    (θ : Fin m → ℝ) : piLpDotPairing p z θ = dotProduct θ (WithLp.ofLp z) := by rfl

/-- Exact finiteness domain of `TauCeti.fenchelConjugate` for `modAbsLossLp p β`. -/
theorem fenchelConjugate_modAbsLossLp_lt_top_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ}
    (β θ : Fin m → ℝ) :
    TauCeti.fenchelConjugate (piLpDotPairing p) (fun z ↦ (modAbsLossLp p β z : EReal)) θ < ⊤ ↔
      ∃ α ∈ Set.Icc (-1 : ℝ) 1, θ = α • β := by
  let g : PiLp p (fun _ : Fin m ↦ ℝ) → EReal := fun z ↦ (modAbsLossLp p β z : EReal)
  rw [← bddAbove_range_sub_modAbsLoss_iff]; constructor
  · intro hlt; rw [lt_top_iff_ne_top] at hlt
    have h0 : g 0 ≠ ⊤ := EReal.coe_ne_top _
    have hbot := TauCeti.fenchelConjugate_ne_bot (piLpDotPairing p) h0 θ
    refine ⟨(TauCeti.fenchelConjugate (piLpDotPairing p) g θ).toReal, ?_⟩; rintro _ ⟨z, rfl⟩
    have hfy := TauCeti.sub_le_fenchelConjugate (piLpDotPairing p) g (WithLp.toLp p z) θ
    rwa [← EReal.coe_toReal hlt hbot, piLpDotPairing_apply, WithLp.ofLp_toLp,
      show g (WithLp.toLp p z) = (modAbsLoss β z : EReal) from rfl, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hfy
  · rintro ⟨M, hM⟩
    refine lt_of_le_of_lt (b := (M : EReal))
      (TauCeti.fenchelConjugate_le (piLpDotPairing p) fun z ↦ ?_) (EReal.coe_lt_top M)
    rw [piLpDotPairing_apply, modAbsLossLp_apply, ← modAbsLoss_apply, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]; exact hM ⟨WithLp.ofLp z, rfl⟩

/-- **Appendix A dual-norm regularizer identity (`main.tex:388, 1089–1091`)**:
`κ(β) = sup { ‖θ‖_q : BddAbove ... } = ‖WithLp.toLp q β‖`. -/
theorem sSup_dualNorm_bddAbove_eq_norm (q : ℝ≥0∞) [Fact (1 ≤ q)] {m : ℕ} (β : Fin m → ℝ) :
    sSup ((fun θ : Fin m → ℝ ↦ ‖WithLp.toLp q θ‖) ''
        {θ | BddAbove (Set.range fun z : Fin m → ℝ ↦ dotProduct θ z - modAbsLoss β z)}) =
      ‖WithLp.toLp q β‖ := by
  have hmem : β ∈ {θ | BddAbove (Set.range fun z : Fin m → ℝ ↦ dotProduct θ z - modAbsLoss β z)} :=
    (bddAbove_range_sub_modAbsLoss_iff β β).mpr ⟨1, ⟨by norm_num, le_rfl⟩, (one_smul ℝ β).symm⟩
  have hle : ∀ θ ∈ {θ | BddAbove (Set.range fun z : Fin m → ℝ ↦ dotProduct θ z - modAbsLoss β z)},
      ‖WithLp.toLp q θ‖ ≤ ‖WithLp.toLp q β‖ := fun θ hθ ↦ by
    obtain ⟨α, ⟨hlo, hhi⟩, rfl⟩ := (bddAbove_range_sub_modAbsLoss_iff β θ).mp hθ
    change ‖α • WithLp.toLp q β‖ ≤ ‖WithLp.toLp q β‖; rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨hlo, hhi⟩)
  exact le_antisymm (csSup_le ⟨_, ⟨β, hmem, rfl⟩⟩ (Set.forall_mem_image.mpr hle))
    (le_csSup ⟨‖WithLp.toLp q β‖, Set.forall_mem_image.mpr hle⟩ ⟨β, hmem, rfl⟩)

/-- `TauCeti.fenchelConjugate` formulation of `κ(β) = ‖WithLp.toLp q β‖` (`main.tex:388, 1091`). -/
theorem sSup_dualNorm_fenchelConjugate_lt_top_eq_norm {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {m : ℕ} (β : Fin m → ℝ) :
    sSup ((fun θ : Fin m → ℝ ↦ ‖WithLp.toLp q θ‖) ''
        {θ | TauCeti.fenchelConjugate (piLpDotPairing p)
          (fun z ↦ (modAbsLossLp p β z : EReal)) θ < ⊤}) = ‖WithLp.toLp q β‖ := by
  rw [show {θ : Fin m → ℝ | TauCeti.fenchelConjugate (piLpDotPairing p)
        (fun z ↦ (modAbsLossLp p β z : EReal)) θ < ⊤} =
      {θ | BddAbove (Set.range fun z : Fin m → ℝ ↦ dotProduct θ z - modAbsLoss β z)} by
    ext θ; exact (fenchelConjugate_modAbsLossLp_lt_top_iff p β θ).trans
      (bddAbove_range_sub_modAbsLoss_iff β θ).symm, sSup_dualNorm_bddAbove_eq_norm]

/-- **Appendix A sign-typo note (`main.tex:1089`)**: `{θ | ∀ k, |θ k| ≤ scnnRegWeight ν ω k} = ∅`.
-/
theorem scnnRegWeight_coord_upper_set_empty {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) :
    {θ : Fin (2 * (P * d) + 1) → ℝ | ∀ k, |θ k| ≤ scnnRegWeight ν ω k} = ∅ := by
  ext θ; simp only [Set.mem_empty_iff_false, iff_false]; intro h
  have hlast := h (Fin.last (2 * (P * d))); rw [scnnRegWeight_last] at hlast
  linarith [abs_nonneg (θ (Fin.last (2 * (P * d))))]

/-- **Appendix A converse counterexample (`main.tex:1083–1088`)**: on `P = 1, d = 1` with
cone-feasible `β = scnnRegWeight ν ω`, there exists `θ` satisfying `∀ k, |θ k| ≤ |β k|` for which
`z ↦ θ ⬝ᵥ z - |β ⬝ᵥ z|` is NOT bounded above. -/
theorem exists_abs_le_scnnRegWeight_not_bddAbove :
    ∃ (X : Fin 1 → EuclideanSpace ℝ (Fin 1)) (S ν ω : Fin 1 → EuclideanSpace ℝ (Fin 1))
      (θ : Fin (2 * (1 * 1) + 1) → ℝ),
      scnnConeFeasible X S ν ω ∧ (∀ k, |θ k| ≤ |scnnRegWeight ν ω k|) ∧
      ¬ BddAbove (Set.range fun z : Fin (2 * (1 * 1) + 1) → ℝ ↦
          dotProduct θ z - modAbsLoss (scnnRegWeight ν ω) z) := by
  let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
  let S : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
  let θ : Fin (2 * (1 * 1) + 1) → ℝ := Fin.snoc (scnnFeatureWeight S 0) 1
  refine ⟨X, S, S, 0, θ, scnnConeFeasible_iff.mpr fun i ↦
    ⟨self_mem_activationCone_actDiag X (S i), zero_mem_activationCone _ _⟩, fun k ↦ ?_, ?_⟩
  · cases k using Fin.lastCases with
    | last => rw [scnnRegWeight_last]; dsimp only [θ]; rw [Fin.snoc_last]; norm_num
    | cast idx => simp [θ, scnnRegWeight_castSucc]
  · rw [bddAbove_range_sub_modAbsLoss_iff]; rintro ⟨α, _, hα⟩
    have h0 := congrFun hα (modFeatureIdxEquiv 1 1 (Sum.inl (0, 0))).castSucc
    have hlast := congrFun hα (Fin.last (2 * (1 * 1)))
    have hS0 : S 0 0 = 1 := rfl
    simp only [θ, Fin.snoc_castSucc, Fin.snoc_last, scnnRegWeight_castSucc, scnnRegWeight_last,
      scnnFeatureWeight_inl, hS0, Pi.smul_apply, smul_eq_mul] at h0 hlast
    linarith

private lemma empiricalFiniteMeasure_eq_uniform_finiteProbMeasure {E : Type*} [MeasurableSpace E]
    {N : ℕ} (hN : 0 < N) (ξHat : Fin N → E) :
    (TauCeti.Probability.empiricalFiniteMeasure ξHat : Measure E) =
      MeasureTheory.finiteProbMeasure ξHat (fun _ : Fin N ↦ (N : ℝ)⁻¹) := by
  rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure, MeasureTheory.finiteProbMeasure_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Fintype.card_fin, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hN), ENNReal.ofReal_natCast]

private theorem sSup_integral_empiricalWassersteinBall_modAbsLossLp_eq
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] {N m : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε)
    (ξHat : Fin N → PiLp p (fun _ : Fin m ↦ ℝ)) (β : Fin m → ℝ) :
    sSup ((fun Q ↦ ∫ z, |dotProduct β (WithLp.ofLp z)| ∂Q) ''
        ChanceConstrained.empiricalWassersteinBall 1 Set.univ ξHat ε) =
      ε * ‖WithLp.toLp q β‖ + (N : ℝ)⁻¹ * ∑ j : Fin N, |dotProduct β (WithLp.ofLp (ξHat j))| := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have : FiniteDimensional ℝ (PiLp p (fun _ : Fin m ↦ ℝ)) :=
    (WithLp.linearEquiv p ℝ (Fin m → ℝ)).symm.finiteDimensional
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let w : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
  have hw : MeasureTheory.IsWeightVec w := ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg N), by
    simp [w, Finset.sum_const, nsmul_eq_mul, hN0]⟩
  let f : PiLp p (fun _ : Fin m ↦ ℝ) → ℝ := modAbsLossLp p β
  rw [ChanceConstrained.empiricalWassersteinBall_def,
    empiricalFiniteMeasure_eq_uniform_finiteProbMeasure hN ξHat]
  change sSup ((fun Q ↦ ∫ z, f z ∂Q) '' ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ
      (MeasureTheory.finiteProbMeasure ξHat w) ε) = _
  rw [Optimization.sSup_integral_wassersteinAmbiguityBall_eq_sInf_of_lipschitz
    (fun _ ↦ Set.mem_univ _) hw hε (lipschitzWith_modAbsLossLp p β)]
  let L : ℝ := ‖WithLp.toLp q β‖
  have hop : ‖Optimization.piLpDotFunctional p β‖ = L := Optimization.norm_piLpDotFunctional_eq β
  have hsSup_ge : ∀ {lam : ℝ}, L ≤ lam → ∀ j : Fin N,
      BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat j‖) '' Set.univ) ∧
        sSup ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat j‖) '' Set.univ) = f (ξHat j) := by
    intro lam hlam j
    have hub : ∀ ξ, f ξ - lam * ‖ξ - ξHat j‖ ≤ f (ξHat j) := fun ξ ↦ by
      have habs := abs_abs_sub_abs_le_abs_sub (Optimization.piLpDotFunctional p β ξ)
        (Optimization.piLpDotFunctional p β (ξHat j))
      rw [← map_sub] at habs
      have hdiff := (le_abs_self (f ξ - f (ξHat j))).trans habs
      have hop_le : |Optimization.piLpDotFunctional p β (ξ - ξHat j)| ≤ L * ‖ξ - ξHat j‖ := by
        simpa [Real.norm_eq_abs, hop] using
          (Optimization.piLpDotFunctional p β).le_opNorm (ξ - ξHat j)
      linarith [mul_le_mul_of_nonneg_right hlam (norm_nonneg (ξ - ξHat j))]
    have hbdd : BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat j‖) '' Set.univ) :=
      ⟨f (ξHat j), Set.forall_mem_image.mpr fun ξ _ ↦ hub ξ⟩
    exact ⟨hbdd, le_antisymm (csSup_le ⟨_, ⟨ξHat j, Set.mem_univ _, rfl⟩⟩
      (Set.forall_mem_image.mpr fun ξ _ ↦ hub ξ)) (le_csSup hbdd ⟨ξHat j, Set.mem_univ _, by simp⟩)⟩
  have hge_L : ∀ {lam : ℝ}, 0 ≤ lam →
      (∀ j : Fin N, BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat j‖) '' Set.univ)) → L ≤ lam := by
    intro lam hlam hbdd; rw [← hop]
    refine ContinuousLinearMap.opNorm_le_bound _ hlam fun v ↦ ?_
    rw [Real.norm_eq_abs, Optimization.piLpDotFunctional_apply]; by_contra hlt; push Not at hlt
    let j₀ : Fin N := ⟨0, hN⟩; obtain ⟨M, hM⟩ := hbdd j₀
    let δ : ℝ := |dotProduct β (WithLp.ofLp v)| - lam * ‖v‖
    have hδ : 0 < δ := sub_pos.mpr hlt
    let t : ℝ := (max (M + lam * ‖ξHat j₀‖) 0 + 1) / δ
    have ht : 0 ≤ t := div_nonneg (by positivity) hδ.le
    have htri : ‖t • v - ξHat j₀‖ ≤ t * ‖v‖ + ‖ξHat j₀‖ :=
      (norm_sub_le (t • v) (ξHat j₀)).trans (by rw [norm_smul, Real.norm_of_nonneg ht])
    have hfv : f (t • v) = t * |dotProduct β (WithLp.ofLp v)| := by
      simp [f, abs_mul, abs_of_nonneg ht]
    have hval : f (t • v) - lam * ‖t • v - ξHat j₀‖ ≤ M := hM ⟨t • v, Set.mem_univ _, rfl⟩
    have hmul : t * δ ≤ f (t • v) - lam * ‖t • v - ξHat j₀‖ + lam * ‖ξHat j₀‖ := by
      dsimp only [δ]; rw [hfv]; nlinarith [mul_le_mul_of_nonneg_left htri hlam]
    have htd : t * δ = max (M + lam * ‖ξHat j₀‖) 0 + 1 := div_mul_cancel₀ _ hδ.ne'
    linarith [le_max_left (M + lam * ‖ξHat j₀‖) 0]
  have hval : ∀ {lam : ℝ}, L ≤ lam → Optimization.wassersteinDualObj Set.univ ξHat w ε f lam =
      ε * lam + (N : ℝ)⁻¹ * ∑ j : Fin N, |dotProduct β (WithLp.ofLp (ξHat j))| := by
    intro lam hlam; rw [Optimization.wassersteinDualObj_apply]
    have hsum : (∑ j : Fin N, w j * sSup ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat j‖) '' Set.univ)) =
        ∑ j : Fin N, (N : ℝ)⁻¹ * f (ξHat j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [(hsSup_ge hlam j).2]
    rw [hsum, ← Finset.mul_sum, mul_comm lam ε]; rfl
  refine IsLeast.csInf_eq ⟨⟨L, ⟨norm_nonneg _, fun j ↦ (hsSup_ge le_rfl j).1⟩, hval le_rfl⟩, ?_⟩
  rintro _ ⟨lam, ⟨hlam0, hbdd⟩, rfl⟩; have hL := hge_L hlam0 hbdd
  rw [hval hL]; linarith [mul_le_mul_of_nonneg_left hL hε]

/-- Worst-case expected absolute loss of SCNN weights `(ν, ω)` over the 1-Wasserstein ball of
radius `ε` centered at the empirical modified sample distribution on `PiLp p`
(`\label{eq:W-DRO SCNN}`, `main.tex:516–521`). -/
def wdrScnnWorstCaseRisk (p : ℝ≥0∞) [Fact (1 ≤ p)] {N P d : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (S : Fin P → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun Q ↦ ∫ z, |dotProduct (scnnRegWeight ν ω) (WithLp.ofLp z)| ∂Q) ''
    ChanceConstrained.empiricalWassersteinBall 1 Set.univ
      (fun j ↦ modifiedSampleLp p S (X j) (y j)) ε)

/-- Definitional unfolding of `wdrScnnWorstCaseRisk`. -/
lemma wdrScnnWorstCaseRisk_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {N P d : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (S : Fin P → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) :
    wdrScnnWorstCaseRisk p X y S ε ν ω =
      sSup ((fun Q ↦ ∫ z, |dotProduct (scnnRegWeight ν ω) (WithLp.ofLp z)| ∂Q) ''
        ChanceConstrained.empiricalWassersteinBall 1 Set.univ
          (fun j ↦ modifiedSampleLp p S (X j) (y j)) ε) := by rfl

/-- Optimal value of `\label{eq:W-DRO SCNN}` (`main.tex:516–520`). -/
def wdrScnnOptVal (p : ℝ≥0∞) [Fact (1 ≤ p)] {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (S : Fin P → EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℝ :=
  sInf ((fun nw : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
      wdrScnnWorstCaseRisk p X y S ε nw.1 nw.2) '' {nw | scnnConeFeasible X S nw.1 nw.2})

/-- Definitional unfolding of `wdrScnnOptVal`. -/
lemma wdrScnnOptVal_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {N P d : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    wdrScnnOptVal p X y S ε =
      sInf ((fun nw : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
          wdrScnnWorstCaseRisk p X y S ε nw.1 nw.2) ''
        {nw | scnnConeFeasible X S nw.1 nw.2}) := by rfl

/-- **Exact Wasserstein worst-case risk identity (`main.tex:387–388, 1091–1095`)**. -/
theorem wdrScnnWorstCaseRisk_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] {N P d : ℕ}
    (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S ν ω : Fin P → EuclideanSpace ℝ (Fin d)) :
    wdrScnnWorstCaseRisk p X y S ε ν ω =
      ε * ‖WithLp.toLp q (scnnRegWeight ν ω)‖ +
        (N : ℝ)⁻¹ * ∑ j : Fin N, |dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j))| :=
  by
    rw [wdrScnnWorstCaseRisk_def,
      sSup_integral_empiricalWassersteinBall_modAbsLossLp_eq (q := q) hN hε]
    simp only [ofLp_modifiedSampleLp]

/-- Decision tuple `(ν, ω, a, c)` of `WDR1-SCNNT` and `WDR2-SCNNT`. -/
abbrev WDRSlackVars (N P d : ℕ) :=
  (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) × ℝ × (Fin N → ℝ)

/-- Slack-variable objective `ε * a + N⁻¹ * ∑ j, c j` (`main.tex:527, 537`). -/
def wdrSlackObj (N : ℕ) (ε a : ℝ) (c : Fin N → ℝ) : ℝ := ε * a + (N : ℝ)⁻¹ * ∑ j : Fin N, c j

/-- Evaluation of `wdrSlackObj`. -/
@[simp] theorem wdrSlackObj_apply (N : ℕ) (ε a : ℝ) (c : Fin N → ℝ) :
    wdrSlackObj N ε a c = ε * a + (N : ℝ)⁻¹ * ∑ j : Fin N, c j := by rfl

/-- Feasibility predicate for `WDR1-SCNNT` (`\label{eq:WDR1-SCNNT}`, `main.tex:527–533`). -/
def WDR1Feasible {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (a : ℝ) (c : Fin N → ℝ) : Prop :=
  (∀ k : Fin (2 * (P * d) + 1), scnnRegWeight ν ω k ≤ a) ∧
  (∀ k : Fin (2 * (P * d) + 1), -scnnRegWeight ν ω k ≤ a) ∧
  (∀ j : Fin N, dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)) ≤ c j) ∧
  (∀ j : Fin N, -dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)) ≤ c j) ∧
  scnnConeFeasible X S ν ω

/-- Definitional characterization of `WDR1Feasible`. -/
@[simp] theorem wdr1Feasible_iff {N P d : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ}
    {S ν ω : Fin P → EuclideanSpace ℝ (Fin d)} {a : ℝ} {c : Fin N → ℝ} :
    WDR1Feasible X y S ν ω a c ↔
      (∀ k : Fin (2 * (P * d) + 1), scnnRegWeight ν ω k ≤ a) ∧
      (∀ k : Fin (2 * (P * d) + 1), -scnnRegWeight ν ω k ≤ a) ∧
      (∀ j : Fin N, dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)) ≤ c j) ∧
      (∀ j : Fin N, -dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)) ≤ c j) ∧
      scnnConeFeasible X S ν ω := by rfl

/-- Optimal value of `WDR1-SCNNT` (`\label{eq:WDR1-SCNNT}`, `main.tex:527–533`). -/
def wdr1ScnnOptVal {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℝ :=
  sInf ((fun v : WDRSlackVars N P d ↦ wdrSlackObj N ε v.2.2.1 v.2.2.2) ''
    {v | WDR1Feasible X y S v.1 v.2.1 v.2.2.1 v.2.2.2})

/-- Definitional unfolding of `wdr1ScnnOptVal`. -/
lemma wdr1ScnnOptVal_def {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    wdr1ScnnOptVal X y S ε =
      sInf ((fun v : WDRSlackVars N P d ↦ wdrSlackObj N ε v.2.2.1 v.2.2.2) ''
        {v | WDR1Feasible X y S v.1 v.2.1 v.2.2.1 v.2.2.2}) := by rfl

/-- Global optimality predicate for `(ν, ω, a, c)` in `WDR1-SCNNT` (`main.tex:527–533, 571`). -/
def IsWDR1Optimal {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (a : ℝ) (c : Fin N → ℝ) : Prop :=
  WDR1Feasible X y S ν ω a c ∧
    IsLeast ((fun v : WDRSlackVars N P d ↦ wdrSlackObj N ε v.2.2.1 v.2.2.2) ''
      {v | WDR1Feasible X y S v.1 v.2.1 v.2.2.1 v.2.2.2}) (wdrSlackObj N ε a c)

/-- Definitional characterization of `IsWDR1Optimal`. -/
@[simp] theorem isWDR1Optimal_iff {N P d : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ}
    {S : Fin P → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    {ν ω : Fin P → EuclideanSpace ℝ (Fin d)} {a : ℝ} {c : Fin N → ℝ} :
    IsWDR1Optimal X y S ε ν ω a c ↔
      WDR1Feasible X y S ν ω a c ∧
        IsLeast ((fun v : WDRSlackVars N P d ↦ wdrSlackObj N ε v.2.2.1 v.2.2.2) ''
          {v | WDR1Feasible X y S v.1 v.2.1 v.2.2.1 v.2.2.2}) (wdrSlackObj N ε a c) := by rfl

/-- Dual-norm and residual slack bounds implied by `WDR1Feasible`. -/
theorem WDR1Feasible.bounds {N P d : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ}
    {S ν ω : Fin P → EuclideanSpace ℝ (Fin d)} {a : ℝ} {c : Fin N → ℝ}
    (h : WDR1Feasible X y S ν ω a c) :
    1 ≤ a ∧ ‖WithLp.toLp ⊤ (scnnRegWeight ν ω)‖ ≤ a ∧
      ∀ j : Fin N, |dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j))| ≤ c j := by
  have ha1 : 1 ≤ a := by simpa [scnnRegWeight_last] using h.2.1 (Fin.last (2 * (P * d)))
  refine ⟨ha1, ?_, fun j ↦ abs_le.mpr ⟨neg_le.mp (h.2.2.2.1 j), h.2.2.1 j⟩⟩
  rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (zero_le_one.trans ha1)]
  exact fun k ↦ (Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨neg_le.mp (h.2.1 k), h.1 k⟩)

/-- Feasibility predicate for `WDR2-SCNNT` (`\label{eq:WDR2-SCNNT}`, `main.tex:537–543`). -/
def WDR2Feasible {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (a : ℝ) (c : Fin N → ℝ) : Prop :=
  ‖WithLp.toLp 2 (scnnRegWeight ν ω)‖ ^ 2 ≤ a ^ 2 ∧ 0 ≤ a ∧
  (∀ j : Fin N, dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)) ≤ c j) ∧
  (∀ j : Fin N, -dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)) ≤ c j) ∧
  scnnConeFeasible X S ν ω

/-- Definitional characterization of `WDR2Feasible`. -/
@[simp] theorem wdr2Feasible_iff {N P d : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ}
    {S ν ω : Fin P → EuclideanSpace ℝ (Fin d)} {a : ℝ} {c : Fin N → ℝ} :
    WDR2Feasible X y S ν ω a c ↔
      ‖WithLp.toLp 2 (scnnRegWeight ν ω)‖ ^ 2 ≤ a ^ 2 ∧ 0 ≤ a ∧
      (∀ j : Fin N, dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)) ≤ c j) ∧
      (∀ j : Fin N, -dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)) ≤ c j) ∧
      scnnConeFeasible X S ν ω := by rfl

/-- Optimal value of `WDR2-SCNNT` (`\label{eq:WDR2-SCNNT}`, `main.tex:537–543`). -/
def wdr2ScnnOptVal {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℝ :=
  sInf ((fun v : WDRSlackVars N P d ↦ wdrSlackObj N ε v.2.2.1 v.2.2.2) ''
    {v | WDR2Feasible X y S v.1 v.2.1 v.2.2.1 v.2.2.2})

/-- Definitional unfolding of `wdr2ScnnOptVal`. -/
lemma wdr2ScnnOptVal_def {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    wdr2ScnnOptVal X y S ε =
      sInf ((fun v : WDRSlackVars N P d ↦ wdrSlackObj N ε v.2.2.1 v.2.2.2) ''
        {v | WDR2Feasible X y S v.1 v.2.1 v.2.2.1 v.2.2.2}) := by rfl

/-- Global optimality predicate for `(ν, ω, a, c)` in `WDR2-SCNNT` (`main.tex:537–543, 571`). -/
def IsWDR2Optimal {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (a : ℝ) (c : Fin N → ℝ) : Prop :=
  WDR2Feasible X y S ν ω a c ∧
    IsLeast ((fun v : WDRSlackVars N P d ↦ wdrSlackObj N ε v.2.2.1 v.2.2.2) ''
      {v | WDR2Feasible X y S v.1 v.2.1 v.2.2.1 v.2.2.2}) (wdrSlackObj N ε a c)

/-- Definitional characterization of `IsWDR2Optimal`. -/
@[simp] theorem isWDR2Optimal_iff {N P d : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ}
    {S : Fin P → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    {ν ω : Fin P → EuclideanSpace ℝ (Fin d)} {a : ℝ} {c : Fin N → ℝ} :
    IsWDR2Optimal X y S ε ν ω a c ↔
      WDR2Feasible X y S ν ω a c ∧
        IsLeast ((fun v : WDRSlackVars N P d ↦ wdrSlackObj N ε v.2.2.1 v.2.2.2) ''
          {v | WDR2Feasible X y S v.1 v.2.1 v.2.2.1 v.2.2.2}) (wdrSlackObj N ε a c) := by rfl

/-- Dual-norm and residual slack bounds implied by `WDR2Feasible`. -/
theorem WDR2Feasible.bounds {N P d : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ}
    {S ν ω : Fin P → EuclideanSpace ℝ (Fin d)} {a : ℝ} {c : Fin N → ℝ}
    (h : WDR2Feasible X y S ν ω a c) :
    1 ≤ a ∧ ‖WithLp.toLp 2 (scnnRegWeight ν ω)‖ ≤ a ∧
      ∀ j : Fin N, |dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j))| ≤ c j := by
  have hnorm_le : ‖WithLp.toLp 2 (scnnRegWeight ν ω)‖ ≤ a := by
    nlinarith [h.1, h.2.1, norm_nonneg (WithLp.toLp 2 (scnnRegWeight ν ω))]
  have h1 : (1 : ℝ) ≤ ‖WithLp.toLp 2 (scnnRegWeight ν ω)‖ := by
    simpa [Real.norm_eq_abs, scnnRegWeight_last] using
      PiLp.norm_apply_le (WithLp.toLp 2 (scnnRegWeight ν ω)) (Fin.last (2 * (P * d)))
  exact ⟨h1.trans hnorm_le, hnorm_le, fun j ↦ abs_le.mpr ⟨neg_le.mp (h.2.2.2.1 j), h.2.2.1 j⟩⟩

private theorem epigraph_slack_equiv {A B : Type*} {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (Cone : A → B → Prop) {x₀ : A} {y₀ : B} (h0 : Cone x₀ y₀)
    (nrm : A → B → ℝ) (hnrm : ∀ x y, 0 ≤ nrm x y) (res : A → B → Fin N → ℝ)
    (risk : A → B → ℝ) (hrisk : ∀ x y, risk x y = ε * nrm x y + (N : ℝ)⁻¹ * ∑ j, |res x y j|)
    (Feas : A → B → ℝ → (Fin N → ℝ) → Prop)
    (hiff : ∀ x y a c, Feas x y a c ↔ nrm x y ≤ a ∧ (∀ j, |res x y j| ≤ c j) ∧ Cone x y) :
    sInf ((fun xy : A × B ↦ risk xy.1 xy.2) '' {xy | Cone xy.1 xy.2}) =
      sInf ((fun v : A × B × ℝ × (Fin N → ℝ) ↦ wdrSlackObj N ε v.2.2.1 v.2.2.2) ''
        {v | Feas v.1 v.2.1 v.2.2.1 v.2.2.2}) ∧
    (∀ x y, (Cone x y ∧ IsLeast ((fun xy : A × B ↦ risk xy.1 xy.2) '' {xy | Cone xy.1 xy.2})
        (risk x y)) ↔
      (Feas x y (nrm x y) (fun j ↦ |res x y j|) ∧
        IsLeast ((fun v : A × B × ℝ × (Fin N → ℝ) ↦ wdrSlackObj N ε v.2.2.1 v.2.2.2) ''
          {v | Feas v.1 v.2.1 v.2.2.1 v.2.2.2}) (wdrSlackObj N ε (nrm x y) fun j ↦ |res x y j|))) ∧
    (∀ x y a c, Feas x y a c →
      IsLeast ((fun v : A × B × ℝ × (Fin N → ℝ) ↦ wdrSlackObj N ε v.2.2.1 v.2.2.2) ''
        {v | Feas v.1 v.2.1 v.2.2.1 v.2.2.2}) (wdrSlackObj N ε a c) →
      Cone x y ∧ IsLeast ((fun xy : A × B ↦ risk xy.1 xy.2) '' {xy | Cone xy.1 xy.2})
        (risk x y)) := by
  have htight : ∀ {x y}, Cone x y → Feas x y (nrm x y) (fun j ↦ |res x y j|) :=
    fun hf ↦ (hiff _ _ _ _).mpr ⟨le_rfl, fun _ ↦ le_rfl, hf⟩
  have hle : ∀ {x y a c}, Feas x y a c → risk x y ≤ wdrSlackObj N ε a c := by
    intro x y a c hf; obtain ⟨ha, hc, _⟩ := (hiff _ _ _ _).mp hf; rw [hrisk, wdrSlackObj_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left ha hε)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hc j)
        (inv_nonneg.mpr (Nat.cast_nonneg N)))
  have hnn : ∀ x y, 0 ≤ risk x y := fun x y ↦ by
    rw [hrisk]; exact add_nonneg (mul_nonneg hε (hnrm x y))
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hbddC : BddBelow ((fun xy : A × B ↦ risk xy.1 xy.2) '' {xy | Cone xy.1 xy.2}) :=
    ⟨0, Set.forall_mem_image.mpr fun xy _ ↦ hnn xy.1 xy.2⟩
  have hbddF : BddBelow ((fun v : A × B × ℝ × (Fin N → ℝ) ↦ wdrSlackObj N ε v.2.2.1 v.2.2.2) ''
      {v | Feas v.1 v.2.1 v.2.2.1 v.2.2.2}) :=
    ⟨0, Set.forall_mem_image.mpr fun v hv ↦ (hnn v.1 v.2.1).trans (hle hv)⟩
  refine ⟨le_antisymm ?_ ?_, fun x y ↦ ⟨?_, ?_⟩, fun x y a c hf hleast ↦ ?_⟩
  · refine le_csInf ⟨_, ⟨(x₀, y₀, _, _), htight h0, rfl⟩⟩ ?_
    rintro _ ⟨⟨x, y, a, c⟩, hv, rfl⟩
    exact (csInf_le hbddC ⟨(x, y), ((hiff _ _ _ _).mp hv).2.2, rfl⟩).trans (hle hv)
  · refine le_csInf ⟨_, ⟨(x₀, y₀), h0, rfl⟩⟩ ?_; rintro _ ⟨⟨x, y⟩, hf, rfl⟩
    dsimp only; rw [hrisk]; exact csInf_le hbddF ⟨(x, y, _, _), htight hf, rfl⟩
  · rintro ⟨hf, _, hlb⟩; refine ⟨htight hf, ⟨(x, y, _, _), htight hf, rfl⟩, ?_⟩
    rintro _ ⟨⟨x', y', a', c'⟩, hv', rfl⟩; rw [wdrSlackObj_apply, ← hrisk]
    exact (hlb ⟨(x', y'), ((hiff _ _ _ _).mp hv').2.2, rfl⟩).trans (hle hv')
  · rintro ⟨hf, _, hlb⟩; have hcone := ((hiff _ _ _ _).mp hf).2.2
    refine ⟨hcone, ⟨(x, y), hcone, rfl⟩, ?_⟩; rintro _ ⟨⟨x', y'⟩, hcone', rfl⟩
    dsimp only; rw [hrisk, hrisk]; exact hlb ⟨(x', y', _, _), htight hcone', rfl⟩
  · have hcone := ((hiff _ _ _ _).mp hf).2.2; refine ⟨hcone, ⟨(x, y), hcone, rfl⟩, ?_⟩
    rintro _ ⟨⟨x', y'⟩, hcone', rfl⟩; dsimp only; rw [hrisk x' y']
    exact (hle hf).trans (hleast.2 ⟨(x', y', _, _), htight hcone', rfl⟩)

private lemma wdr1Feasible_equiv {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (a : ℝ) (c : Fin N → ℝ) :
    WDR1Feasible X y S ν ω a c ↔ ‖WithLp.toLp ⊤ (scnnRegWeight ν ω)‖ ≤ a ∧
      (∀ j, |dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j))| ≤ c j) ∧
      scnnConeFeasible X S ν ω := by
  refine ⟨fun h ↦ ⟨h.bounds.2.1, h.bounds.2.2, h.2.2.2.2⟩, fun ⟨ha, hc, hf⟩ ↦ ?_⟩
  have hk : ∀ k, |scnnRegWeight ν ω k| ≤ a := fun k ↦
    le_trans (by simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (WithLp.toLp ⊤ (scnnRegWeight ν ω)) k) ha
  exact ⟨fun k ↦ (le_abs_self _).trans (hk k), fun k ↦ (neg_le_abs _).trans (hk k),
    fun j ↦ (le_abs_self _).trans (hc j), fun j ↦ (neg_le_abs _).trans (hc j), hf⟩

private lemma wdr2Feasible_equiv {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (a : ℝ) (c : Fin N → ℝ) :
    WDR2Feasible X y S ν ω a c ↔ ‖WithLp.toLp 2 (scnnRegWeight ν ω)‖ ≤ a ∧
      (∀ j, |dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j))| ≤ c j) ∧
      scnnConeFeasible X S ν ω :=
  ⟨fun h ↦ ⟨h.bounds.2.1, h.bounds.2.2, h.2.2.2.2⟩, fun ⟨ha, hc, hf⟩ ↦
    ⟨pow_le_pow_left₀ (norm_nonneg _) ha 2, (norm_nonneg _).trans ha,
      fun j ↦ (le_abs_self _).trans (hc j), fun j ↦ (neg_le_abs _).trans (hc j), hf⟩⟩

/-- **Proposition 1(i) (`\label{pr:l1}`, `main.tex:525–534`)**. -/
theorem wdrScnnOptVal_one_eq_wdr1ScnnOptVal {N P d : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    wdrScnnOptVal 1 X y S ε = wdr1ScnnOptVal X y S ε := by
  rw [wdrScnnOptVal_def, wdr1ScnnOptVal_def]
  exact (epigraph_slack_equiv hε (scnnConeFeasible X S) (scnnConeFeasible_zero X S)
    (fun ν ω ↦ ‖WithLp.toLp ⊤ (scnnRegWeight ν ω)‖) (fun _ _ ↦ norm_nonneg _)
    (fun ν ω j ↦ dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)))
    (wdrScnnWorstCaseRisk 1 X y S ε)
    (wdrScnnWorstCaseRisk_eq (p := 1) (q := ⊤) hN hε X y S) _ (wdr1Feasible_equiv X y S)).1

/-- Minimizer equivalence for Proposition 1(i) (`WDR1-SCNNT`). -/
theorem isWDR1Optimal_projection_iff {N P d : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S ν ω : Fin P → EuclideanSpace ℝ (Fin d)) :
    (scnnConeFeasible X S ν ω ∧
      IsLeast ((fun nw : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
          wdrScnnWorstCaseRisk 1 X y S ε nw.1 nw.2) '' {nw | scnnConeFeasible X S nw.1 nw.2})
        (wdrScnnWorstCaseRisk 1 X y S ε ν ω)) ↔
    IsWDR1Optimal X y S ε ν ω ‖WithLp.toLp ⊤ (scnnRegWeight ν ω)‖
      (fun j ↦ |dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j))|) := by
  rw [isWDR1Optimal_iff]
  exact (epigraph_slack_equiv hε (scnnConeFeasible X S) (scnnConeFeasible_zero X S)
    (fun ν ω ↦ ‖WithLp.toLp ⊤ (scnnRegWeight ν ω)‖) (fun _ _ ↦ norm_nonneg _)
    (fun ν ω j ↦ dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)))
    (wdrScnnWorstCaseRisk 1 X y S ε)
    (wdrScnnWorstCaseRisk_eq (p := 1) (q := ⊤) hN hε X y S) _ (wdr1Feasible_equiv X y S)).2.1 ν ω

/-- Projecting any `IsWDR1Optimal` solution yields a minimizer of `wdrScnnWorstCaseRisk 1`. -/
theorem IsWDR1Optimal.isLeast_wdrScnn {N P d : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε)
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ}
    {S ν ω : Fin P → EuclideanSpace ℝ (Fin d)} {a : ℝ} {c : Fin N → ℝ}
    (hopt : IsWDR1Optimal X y S ε ν ω a c) :
    scnnConeFeasible X S ν ω ∧
      IsLeast ((fun nw : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
          wdrScnnWorstCaseRisk 1 X y S ε nw.1 nw.2) '' {nw | scnnConeFeasible X S nw.1 nw.2})
        (wdrScnnWorstCaseRisk 1 X y S ε ν ω) :=
  (epigraph_slack_equiv hε (scnnConeFeasible X S) (scnnConeFeasible_zero X S)
    (fun ν ω ↦ ‖WithLp.toLp ⊤ (scnnRegWeight ν ω)‖) (fun _ _ ↦ norm_nonneg _)
    (fun ν ω j ↦ dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)))
    (wdrScnnWorstCaseRisk 1 X y S ε)
    (wdrScnnWorstCaseRisk_eq (p := 1) (q := ⊤) hN hε X y S) _ (wdr1Feasible_equiv X y S)).2.2
    ν ω a c hopt.1 hopt.2

/-- **Proposition 1(ii) (`\label{pr:l1}`, `main.tex:535–544`)**. -/
theorem wdrScnnOptVal_two_eq_wdr2ScnnOptVal {N P d : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    wdrScnnOptVal 2 X y S ε = wdr2ScnnOptVal X y S ε := by
  have : ENNReal.HolderConjugate 2 2 := ENNReal.holderConjugate_iff.mpr ENNReal.inv_two_add_inv_two
  rw [wdrScnnOptVal_def, wdr2ScnnOptVal_def]
  exact (epigraph_slack_equiv hε (scnnConeFeasible X S) (scnnConeFeasible_zero X S)
    (fun ν ω ↦ ‖WithLp.toLp 2 (scnnRegWeight ν ω)‖) (fun _ _ ↦ norm_nonneg _)
    (fun ν ω j ↦ dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)))
    (wdrScnnWorstCaseRisk 2 X y S ε)
    (wdrScnnWorstCaseRisk_eq (p := 2) (q := 2) hN hε X y S) _ (wdr2Feasible_equiv X y S)).1

/-- Minimizer equivalence for Proposition 1(ii) (`WDR2-SCNNT`). -/
theorem isWDR2Optimal_projection_iff {N P d : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S ν ω : Fin P → EuclideanSpace ℝ (Fin d)) :
    (scnnConeFeasible X S ν ω ∧
      IsLeast ((fun nw : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
          wdrScnnWorstCaseRisk 2 X y S ε nw.1 nw.2) '' {nw | scnnConeFeasible X S nw.1 nw.2})
        (wdrScnnWorstCaseRisk 2 X y S ε ν ω)) ↔
    IsWDR2Optimal X y S ε ν ω ‖WithLp.toLp 2 (scnnRegWeight ν ω)‖
      (fun j ↦ |dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j))|) := by
  have : ENNReal.HolderConjugate 2 2 := ENNReal.holderConjugate_iff.mpr ENNReal.inv_two_add_inv_two
  rw [isWDR2Optimal_iff]
  exact (epigraph_slack_equiv hε (scnnConeFeasible X S) (scnnConeFeasible_zero X S)
    (fun ν ω ↦ ‖WithLp.toLp 2 (scnnRegWeight ν ω)‖) (fun _ _ ↦ norm_nonneg _)
    (fun ν ω j ↦ dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)))
    (wdrScnnWorstCaseRisk 2 X y S ε)
    (wdrScnnWorstCaseRisk_eq (p := 2) (q := 2) hN hε X y S) _ (wdr2Feasible_equiv X y S)).2.1 ν ω

/-- Projecting any `IsWDR2Optimal` solution yields a minimizer of `wdrScnnWorstCaseRisk 2`. -/
theorem IsWDR2Optimal.isLeast_wdrScnn {N P d : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε)
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ}
    {S ν ω : Fin P → EuclideanSpace ℝ (Fin d)} {a : ℝ} {c : Fin N → ℝ}
    (hopt : IsWDR2Optimal X y S ε ν ω a c) :
    scnnConeFeasible X S ν ω ∧
      IsLeast ((fun nw : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
          wdrScnnWorstCaseRisk 2 X y S ε nw.1 nw.2) '' {nw | scnnConeFeasible X S nw.1 nw.2})
        (wdrScnnWorstCaseRisk 2 X y S ε ν ω) := by
  have : ENNReal.HolderConjugate 2 2 := ENNReal.holderConjugate_iff.mpr ENNReal.inv_two_add_inv_two
  exact (epigraph_slack_equiv hε (scnnConeFeasible X S) (scnnConeFeasible_zero X S)
    (fun ν ω ↦ ‖WithLp.toLp 2 (scnnRegWeight ν ω)‖) (fun _ _ ↦ norm_nonneg _)
    (fun ν ω j ↦ dotProduct (scnnRegWeight ν ω) (modifiedSample S (X j) (y j)))
    (wdrScnnWorstCaseRisk 2 X y S ε)
    (wdrScnnWorstCaseRisk_eq (p := 2) (q := 2) hN hε X y S) _ (wdr2Feasible_equiv X y S)).2.2
    ν ω a c hopt.1 hopt.2

private lemma scnnRegWeight_affine_combo {P d : ℕ}
    (ν₁ ω₁ ν₂ ω₂ : Fin P → EuclideanSpace ℝ (Fin d)) {t₁ t₂ : ℝ} (ht : t₁ + t₂ = 1) :
    scnnRegWeight (t₁ • ν₁ + t₂ • ν₂) (t₁ • ω₁ + t₂ • ω₂) =
      t₁ • scnnRegWeight ν₁ ω₁ + t₂ • scnnRegWeight ν₂ ω₂ := by
  funext idx; refine Fin.lastCases ?_ (fun idx₀ ↦ ?_) idx
  · simp only [scnnRegWeight_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · simp only [scnnRegWeight_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    obtain ⟨s, rfl⟩ := (modFeatureIdxEquiv P d).surjective idx₀
    rcases s with ⟨i, k⟩ | ⟨i, k⟩
    · simp
    · simp; ring

private lemma convex_wdrqFeasibleSet (q : ℝ≥0∞) [Fact (1 ≤ q)] {N P d : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    Convex ℝ {v : WDRSlackVars N P d | ‖WithLp.toLp q (scnnRegWeight v.1 v.2.1)‖ ≤ v.2.2.1 ∧
      (∀ j, |dotProduct (scnnRegWeight v.1 v.2.1) (modifiedSample S (X j) (y j))| ≤ v.2.2.2 j) ∧
      scnnConeFeasible X S v.1 v.2.1} := by
  rintro ⟨ν₁, ω₁, a₁, c₁⟩ ⟨ha₁, hj₁, hc₁⟩ ⟨ν₂, ω₂, a₂, c₂⟩ ⟨ha₂, hj₂, hc₂⟩ t₁ t₂ ht₁ ht₂ ht
  have hc₁' := scnnConeFeasible_iff.mp hc₁
  have hc₂' := scnnConeFeasible_iff.mp hc₂
  have hcomb := scnnRegWeight_affine_combo ν₁ ω₁ ν₂ ω₂ ht
  refine ⟨?_, fun j ↦ ?_, scnnConeFeasible_iff.mpr fun i ↦
    ⟨convex_activationCone X _ (hc₁' i).1 (hc₂' i).1 ht₁ ht₂ ht,
      convex_activationCone X _ (hc₁' i).2 (hc₂' i).2 ht₁ ht₂ ht⟩⟩
  · dsimp; rw [hcomb]
    refine (norm_add_le (t₁ • WithLp.toLp q (scnnRegWeight ν₁ ω₁))
      (t₂ • WithLp.toLp q (scnnRegWeight ν₂ ω₂))).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁, Real.norm_of_nonneg ht₂]
    exact add_le_add (mul_le_mul_of_nonneg_left ha₁ ht₁) (mul_le_mul_of_nonneg_left ha₂ ht₂)
  · dsimp; rw [hcomb, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg ht₁, abs_of_nonneg ht₂]
      exact add_le_add (mul_le_mul_of_nonneg_left (hj₁ j) ht₁)
        (mul_le_mul_of_nonneg_left (hj₂ j) ht₂))

/-- Convexity of the `WDR1-SCNNT` feasible set (`main.tex:527–533, 547`). -/
theorem convex_wdr1FeasibleSet {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    Convex ℝ {v : WDRSlackVars N P d | WDR1Feasible X y S v.1 v.2.1 v.2.2.1 v.2.2.2} := by
  simp_rw [wdr1Feasible_equiv]; exact convex_wdrqFeasibleSet ⊤ X y S

/-- Convexity of the `WDR2-SCNNT` feasible set (`main.tex:537–543, 547`). -/
theorem convex_wdr2FeasibleSet {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    Convex ℝ {v : WDRSlackVars N P d | WDR2Feasible X y S v.1 v.2.1 v.2.2.1 v.2.2.2} := by
  simp_rw [wdr2Feasible_equiv]; exact convex_wdrqFeasibleSet 2 X y S

/-- Linear (hence convex) objective map of `WDR1-SCNNT` and `WDR2-SCNNT`. -/
theorem convexOn_wdrSlackObj (N P d : ℕ) (ε : ℝ) :
    ConvexOn ℝ Set.univ (fun v : WDRSlackVars N P d ↦ wdrSlackObj N ε v.2.2.1 v.2.2.2) :=
  LinearMap.convexOn
    { toFun := fun v : WDRSlackVars N P d ↦ wdrSlackObj N ε v.2.2.1 v.2.2.2
      map_add' := fun v₁ v₂ ↦ by simp [wdrSlackObj, Finset.sum_add_distrib]; ring
      map_smul' := fun c v ↦ by
        simp only [wdrSlackObj_apply, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [← Finset.mul_sum]; ring } convex_univ

/-- Hidden-bias feature extension `(x, 1) ∈ ℝ^{d+1}` (`main.tex:550`, step `(i)`). -/
def extendFeatureOne {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x) 1)

/-- Homogeneous inner-product representation of affine hidden hyperplanes (`main.tex:550`). -/
theorem inner_extendFeatureOne {d : ℕ} (x s : EuclideanSpace ℝ (Fin d)) (b_h : ℝ) :
    ⟪extendFeatureOne x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp s) b_h)⟫_ℝ = ⟪x, s⟫_ℝ + b_h := by
  simp [extendFeatureOne, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_castSucc, mul_comm]

/-- Output-bias-augmented Wasserstein worst-case risk (`main.tex:550`, step `(ii)`). -/
def augWdrScnnWorstCaseRisk (p : ℝ≥0∞) [Fact (1 ≤ p)] {N P d : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (S : Fin P → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (b : ℝ) : ℝ :=
  sSup ((fun Q ↦ ∫ z, |dotProduct (augmentedRegWeight ν ω b) (WithLp.ofLp z)| ∂Q) ''
    ChanceConstrained.empiricalWassersteinBall 1 Set.univ
      (fun j ↦ augmentedModifiedSampleLp p S (X j) (y j)) ε)

/-- Optimal value of the output-bias-augmented Wasserstein DRO SCNN problem (`main.tex:550`). -/
def augWdrScnnOptVal (p : ℝ≥0∞) [Fact (1 ≤ p)] {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (S : Fin P → EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℝ :=
  sInf ((fun nwb : (Fin P → EuclideanSpace ℝ (Fin d)) ×
      ((Fin P → EuclideanSpace ℝ (Fin d)) × ℝ) ↦
      augWdrScnnWorstCaseRisk p X y S ε nwb.1 nwb.2.1 nwb.2.2) ''
    {nwb | scnnConeFeasible X S nwb.1 nwb.2.1})

/-- Exact evaluation of the bias-augmented Wasserstein worst-case risk (`main.tex:550`). -/
theorem augWdrScnnWorstCaseRisk_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] {N P d : ℕ}
    (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    augWdrScnnWorstCaseRisk p X y S ε ν ω b =
      ε * ‖WithLp.toLp q (augmentedRegWeight ν ω b)‖ +
        (N : ℝ)⁻¹ * ∑ j : Fin N, |scnnPredict S ν ω (X j) + b - y j| := by
  rw [augWdrScnnWorstCaseRisk,
    sSup_integral_empiricalWassersteinBall_modAbsLossLp_eq (q := q) hN hε]
  simp only [ofLp_augmentedModifiedSampleLp, dotProduct_augmentedRegWeight_sample]

/-- Tractable slack-variable reformulation of bias-augmented `WDR1-SCNNT` and `WDR2-SCNNT`
(`main.tex:550`). -/
theorem augWdrScnnOptVal_eq_slack {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] {N P d : ℕ}
    (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    augWdrScnnOptVal p X y S ε =
      sInf ((fun v : (Fin P → EuclideanSpace ℝ (Fin d)) ×
          ((Fin P → EuclideanSpace ℝ (Fin d)) × ℝ) × ℝ × (Fin N → ℝ) ↦
          wdrSlackObj N ε v.2.2.1 v.2.2.2) ''
        {v | ‖WithLp.toLp q (augmentedRegWeight v.1 v.2.1.1 v.2.1.2)‖ ≤ v.2.2.1 ∧
          (∀ j, |scnnPredict S v.1 v.2.1.1 (X j) + v.2.1.2 - y j| ≤ v.2.2.2 j) ∧
          scnnConeFeasible X S v.1 v.2.1.1}) := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  rw [augWdrScnnOptVal]
  exact (epigraph_slack_equiv hε (fun ν ωb ↦ scnnConeFeasible X S ν ωb.1)
    (x₀ := 0) (y₀ := (0, 0)) (scnnConeFeasible_zero X S)
    (fun ν ωb ↦ ‖WithLp.toLp q (augmentedRegWeight ν ωb.1 ωb.2)‖) (fun _ _ ↦ norm_nonneg _)
    (fun ν ωb j ↦ scnnPredict S ν ωb.1 (X j) + ωb.2 - y j)
    (fun ν ωb ↦ augWdrScnnWorstCaseRisk p X y S ε ν ωb.1 ωb.2)
    (fun ν ωb ↦ augWdrScnnWorstCaseRisk_eq (p := p) (q := q) hN hε X y S ν ωb.1 ωb.2) _
    (fun _ _ _ _ ↦ Iff.rfl)).1

/-- Non-degenerate intended-domain witness (`N = 2, P = 2, d = 2, ε = 1 / 2 > 0`) achieving exact
global optimum `wdrScnnOptVal 1 X y S (1 / 2) = wdr1ScnnOptVal X y S (1 / 2) = 1 / 2`. -/
theorem wdr1Scnn_nondegenerate_witness :
    ∃ (X : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℝ)
      (S ν ω : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      X 0 ≠ X 1 ∧ ν ≠ 0 ∧ ω ≠ 0 ∧ IsWDR1Optimal X y S (1 / 2) ν ω 1 0 ∧
      wdrScnnOptVal 1 X y S (1 / 2) = 1 / 2 ∧ wdr1ScnnOptVal X y S (1 / 2) = 1 / 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀]
  let y : Fin 2 → ℝ := ![1, -1]
  let ν : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![X 0, 0]
  let ω : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, X 1]
  have hcone : scnnConeFeasible X X ν ω := scnnConeFeasible_iff.mpr fun i ↦ by
    fin_cases i
    · exact ⟨self_mem_activationCone_actDiag X (X 0), zero_mem_activationCone _ _⟩
    · exact ⟨zero_mem_activationCone _ _, self_mem_activationCone_actDiag X (X 1)⟩
  have hres : ∀ j : Fin 2, dotProduct (scnnRegWeight ν ω) (modifiedSample X (X j) (y j)) = 0 := by
    intro j; rw [dotProduct_scnnRegWeight_modifiedSample, scnnPredict_def, Fin.sum_univ_two,
      actBit_def, actBit_def]
    fin_cases j <;>
    · simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, X, y, ν, ω, e₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        WithLp.ofLp_neg, Pi.neg_apply]
      norm_num
  have hβ_abs : ∀ k : Fin (2 * (2 * 2) + 1), |scnnRegWeight ν ω k| ≤ 1 := by
    refine Fin.lastCases (by rw [scnnRegWeight_last]; norm_num) fun idx ↦ ?_
    rw [scnnRegWeight_castSucc]; obtain ⟨s, rfl⟩ := (modFeatureIdxEquiv 2 2).surjective idx
    rcases s with ⟨i, k⟩ | ⟨i, k⟩
    · rw [scnnFeatureWeight_inl]; fin_cases i <;> fin_cases k <;> simp [ν, X, e₀]
    · rw [scnnFeatureWeight_inr]; fin_cases i <;> fin_cases k <;> simp [ω, X, e₀]
  have hfeas1 : WDR1Feasible X y X ν ω 1 0 :=
    ⟨fun k ↦ (le_abs_self _).trans (hβ_abs k), fun k ↦ (neg_le_abs _).trans (hβ_abs k),
      fun j ↦ by simp [hres j], fun j ↦ by simp [hres j], hcone⟩
  have hopt : IsWDR1Optimal X y X (1 / 2) ν ω 1 0 := by
    refine ⟨hfeas1, ⟨(ν, ω, 1, 0), hfeas1, rfl⟩, ?_⟩
    rintro _ ⟨⟨ν', ω', a', c'⟩, hv', rfl⟩; obtain ⟨ha', _, hc'⟩ := hv'.bounds
    have hc_sum : 0 ≤ ∑ j : Fin 2, c' j := Finset.sum_nonneg fun j _ ↦ (abs_nonneg _).trans (hc' j)
    simp only [wdrSlackObj_apply, Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero]
    linarith
  have hval1 : wdr1ScnnOptVal X y X (1 / 2) = 1 / 2 := by
    rw [wdr1ScnnOptVal_def, hopt.2.csInf_eq]; simp [wdrSlackObj]
  have hx01 : X 0 ≠ X 1 := fun h ↦ by
    have hc := congr_fun (congrArg WithLp.ofLp h) 0; norm_num [X, e₀] at hc
  have hν0 : ν ≠ 0 := fun h ↦ by
    have hc := congr_fun (congrArg WithLp.ofLp (congr_fun h 0)) 0; norm_num [ν, X, e₀] at hc
  have hω0 : ω ≠ 0 := fun h ↦ by
    have hc := congr_fun (congrArg WithLp.ofLp (congr_fun h 1)) 0; norm_num [ω, X, e₀] at hc
  refine ⟨X, y, X, ν, ω, hx01, hν0, hω0, hopt, ?_, hval1⟩
  rw [wdrScnnOptVal_one_eq_wdr1ScnnOptVal (by decide) (by norm_num), hval1]

end

end Papers.arxiv_2407_16800
