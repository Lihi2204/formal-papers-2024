module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrad Ghoukasian, Shahab Asoodeh,
   "Differentially Private Fair Binary Classifications", arXiv:2402.15603 (v2),
   https://arxiv.org/abs/2402.15603v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Papers.arxiv_2402_15603.AlgorithmDefs

/-!
# Sequential-Composition Mechanism and Structural Equivalences for Algorithm 2

Formalizes Algorithm 2 (`\label{algorithm2}`, `second_version_arXiv_new_template.tex`, lines
349–440) of Hrad Ghoukasian and Shahab Asoodeh, *Differentially Private Fair Binary
Classifications* (`arXiv:2402.15603v2`): subgroup extraction (`subdatasetOfEmb`), projected
Laplace rate kernels (`noisyPosRateMeasure`, `noisyPosRateKernel`, `ratePairKernel`), single-`M`
composition laws (`algorithm2ParamMeasure`, `algorithm2ClassifierMeasure`, `algorithm2EvalMeasure`,
`measurable_postProcessFair_single_pi`), pushforward/`bind` equivalences, and the attribute-filtered
Line 1 formulation (`empiricalPosRateByAttr`, `noisyPosRateByAttrMeasure`,
`noisyPosRateByAttrKernel`, `ratePairByAttrKernel`, `algorithm2ByAttrParamMeasure`,
`algorithm2ByAttrClassifierMeasure`) with subgroup-bijection bridges
(`empiricalPosRateByAttr_eq_empiricalPosRate_of_emb`,
`algorithm2ByAttrClassifierMeasure_eq_algorithm2ClassifierMeasure`).

## Main declarations

- `Papers.arxiv_2402_15603.subdatasetOfEmb`,
  `Papers.arxiv_2402_15603.noisyPosRateMeasure`,
  `Papers.arxiv_2402_15603.map_noisyPosRate_laplaceMeasure`,
  `Papers.arxiv_2402_15603.isProbabilityMeasure_noisyPosRateMeasure`,
  `Papers.arxiv_2402_15603.noisyPosRateKernel`,
  `Papers.arxiv_2402_15603.isMarkovKernel_noisyPosRateKernel`,
  `Papers.arxiv_2402_15603.ratePairKernel`,
  `Papers.arxiv_2402_15603.isMarkovKernel_ratePairKernel`: subgroup feature extraction and
  projected Laplace rate kernels.
- `Papers.arxiv_2402_15603.algorithm2ParamMeasure`,
  `Papers.arxiv_2402_15603.algorithm2ClassifierMeasure`,
  `Papers.arxiv_2402_15603.algorithm2EvalMeasure`,
  `Papers.arxiv_2402_15603.measurable_postProcessFair_single_joint`,
  `Papers.arxiv_2402_15603.measurable_postProcessFair_single_pi`,
  `Papers.arxiv_2402_15603.algorithm2ParamMeasure_eq_map_prod`,
  `Papers.arxiv_2402_15603.algorithm2ClassifierMeasure_eq_map_prod`,
  `Papers.arxiv_2402_15603.algorithm2ClassifierMeasure_eq_bind`: single-$M$ sequential
  composition and pushforward/`bind` structural equivalences.
- `Papers.arxiv_2402_15603.empiricalPosRateByAttr`,
  `Papers.arxiv_2402_15603.measurable_empiricalPosRateByAttr`,
  `Papers.arxiv_2402_15603.noisyPosRateByAttrMeasure`,
  `Papers.arxiv_2402_15603.isProbabilityMeasure_noisyPosRateByAttrMeasure`,
  `Papers.arxiv_2402_15603.noisyPosRateByAttrKernel`,
  `Papers.arxiv_2402_15603.ratePairByAttrKernel`,
  `Papers.arxiv_2402_15603.isMarkovKernel_ratePairByAttrKernel`,
  `Papers.arxiv_2402_15603.algorithm2ByAttrParamMeasure`,
  `Papers.arxiv_2402_15603.algorithm2ByAttrClassifierMeasure`,
  `Papers.arxiv_2402_15603.empiricalPosRateByAttr_eq_empiricalPosRate_of_emb`,
  `Papers.arxiv_2402_15603.algorithm2ByAttrClassifierMeasure_eq_algorithm2ClassifierMeasure`:
  attribute-filtered Algorithm 2 Line 1 mechanism and subgroup-bijection bridges.

## Source correspondence

- `second_version_arXiv_new_template.tex`:
  - Section III-B and Algorithm 2 (`\label{algorithm2}`,
    lines 349–440): `subdatasetOfEmb`, `noisyPosRateMeasure`, `noisyPosRateKernel`,
    `ratePairKernel`, `algorithm2ParamMeasure`, `algorithm2ClassifierMeasure`,
    `algorithm2EvalMeasure`, `algorithm2ParamMeasure_eq_map_prod`,
    `algorithm2ClassifierMeasure_eq_map_prod`, `algorithm2ClassifierMeasure_eq_bind`,
    `empiricalPosRateByAttr`, `noisyPosRateByAttrMeasure`, `noisyPosRateByAttrKernel`,
    `ratePairByAttrKernel`, `algorithm2ByAttrParamMeasure`, `algorithm2ByAttrClassifierMeasure`,
    `empiricalPosRateByAttr_eq_empiricalPosRate_of_emb`,
    `algorithm2ByAttrClassifierMeasure_eq_algorithm2ClassifierMeasure`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2402_15603

section Algorithm2Mechanism

/-- Extract a subgroup feature dataset of size $m$ from $D : \mathrm{Fin}\,n \to Z$ via embedding
$\iota : \mathrm{Fin}\,m \hookrightarrow \mathrm{Fin}\,n$ and $\mathrm{feat}
  : Z \to \mathcal{X}$. -/
def subdatasetOfEmb {Z X : Type*} {n m : ℕ} (feat : Z → X) (ι : Fin m ↪ Fin n)
    (D : Fin n → Z) : Fin m → X :=
  fun i ↦ feat (D (ι i))

/-- Unfolding formula for `subdatasetOfEmb`. -/
lemma subdatasetOfEmb_def {Z X : Type*} {n m : ℕ} (feat : Z → X) (ι : Fin m ↪ Fin n)
    (D : Fin n → Z) : subdatasetOfEmb feat ι D = fun i ↦ feat (D (ι i)) := by rfl

/-- Pointwise evaluation of `subdatasetOfEmb`. -/
@[simp, grind =]
lemma subdatasetOfEmb_apply {Z X : Type*} {n m : ℕ} (feat : Z → X) (ι : Fin m ↪ Fin n)
    (D : Fin n → Z) (i : Fin m) : subdatasetOfEmb feat ι D i = feat (D (ι i)) := by rfl

/-- Projected Laplace rate distribution $[\bar{\alpha}(D) + L]_0^1$ with $L \sim
\mathrm{Lap}\bigl(\frac{1}{n \varepsilon}\bigr)$ (Algorithm 2, Line 2). -/
noncomputable def noisyPosRateMeasure {X : Type*} {n : ℕ} (D : Fin n → X) (h : X → Bool)
    (ε : ℝ) : Measure ℝ :=
  (TauCeti.Probability.laplaceMeasure (empiricalPosRate D h) (1 / ((n : ℝ) * ε))).map projUnit

/-- Unfolding formula for `noisyPosRateMeasure`. -/
lemma noisyPosRateMeasure_def {X : Type*} {n : ℕ} (D : Fin n → X) (h : X → Bool) (ε : ℝ) :
    noisyPosRateMeasure D h ε =
      (TauCeti.Probability.laplaceMeasure (empiricalPosRate D h) (1 / ((n : ℝ) * ε))).map
        projUnit := by
  rfl

/-- Pushing centered Laplace noise $L \sim \mathrm{Lap}\bigl(\frac{1}{n \varepsilon}\bigr)$
forward along `noisyPosRate D h` produces `noisyPosRateMeasure D h ε`. -/
theorem map_noisyPosRate_laplaceMeasure {X : Type*} {n : ℕ} (D : Fin n → X) (h : X → Bool)
    (ε : ℝ) :
    (TauCeti.Probability.laplaceMeasure 0 (1 / ((n : ℝ) * ε))).map (noisyPosRate D h) =
      noisyPosRateMeasure D h ε := by
  rw [noisyPosRateMeasure_def]
  have hshift :=
    TauCeti.Probability.laplaceMeasure_map_add_const 0 (empiricalPosRate D h)
      (1 / ((n : ℝ) * ε))
  rw [zero_add] at hshift
  rw [← hshift, Measure.map_map measurable_projUnit (measurable_add_const _)]
  congr 1
  ext l
  simp [noisyPosRate_def, add_comm]

/-- For $n > 0$ and $\varepsilon > 0$, `noisyPosRateMeasure D h ε` is a probability measure. -/
theorem isProbabilityMeasure_noisyPosRateMeasure {X : Type*} {n : ℕ} [NeZero n] (D : Fin n → X)
    (h : X → Bool) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (noisyPosRateMeasure D h ε) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have _ : IsProbabilityMeasure
      (TauCeti.Probability.laplaceMeasure (empiricalPosRate D h) (1 / ((n : ℝ) * ε))) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (one_div_pos.mpr (mul_pos hn hε)) _
  rw [noisyPosRateMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_projUnit.aemeasurable).mpr inferInstance

/-- Markov kernel mapping $\theta \in \Theta$ to `noisyPosRateMeasure D (eval θ) ε`. -/
noncomputable def noisyPosRateKernel {Θ X : Type*} [MeasurableSpace Θ] {n : ℕ}
    (eval : Θ → X → Bool) (heval : ∀ x : X, Measurable (fun θ ↦ eval θ x))
    (D : Fin n → X) (ε : ℝ) : ProbabilityTheory.Kernel Θ ℝ where
  toFun θ := noisyPosRateMeasure D (eval θ) ε
  measurable' := by
    simp_rw [noisyPosRateMeasure_def]
    have hL : Measurable (fun θ : Θ ↦ TauCeti.Probability.laplaceMeasure
        (empiricalPosRate D (eval θ)) (1 / ((n : ℝ) * ε))) :=
      (TauCeti.Probability.measurable_laplaceMeasure).comp
        ((measurable_empiricalPosRate D fun i ↦ heval (D i)).prodMk measurable_const)
    exact (Measure.measurable_map projUnit measurable_projUnit).comp hL

/-- Evaluation formula for `noisyPosRateKernel`. -/
@[simp, grind =]
lemma noisyPosRateKernel_apply {Θ X : Type*} [MeasurableSpace Θ] {n : ℕ}
    (eval : Θ → X → Bool) (heval : ∀ x : X, Measurable (fun θ ↦ eval θ x))
    (D : Fin n → X) (ε : ℝ) (θ : Θ) :
    noisyPosRateKernel eval heval D ε θ = noisyPosRateMeasure D (eval θ) ε := by rfl

/-- For $n > 0$ and $\varepsilon > 0$, `noisyPosRateKernel` is a Markov kernel. -/
lemma isMarkovKernel_noisyPosRateKernel {Θ X : Type*} [MeasurableSpace Θ] {n : ℕ} [NeZero n]
    (eval : Θ → X → Bool) (heval : ∀ x : X, Measurable (fun θ ↦ eval θ x))
    (D : Fin n → X) {ε : ℝ} (hε : 0 < ε) :
    ProbabilityTheory.IsMarkovKernel (noisyPosRateKernel eval heval D ε) :=
  ⟨fun θ ↦ by simpa using isProbabilityMeasure_noisyPosRateMeasure D (eval θ) hε⟩

/-- Conditional joint distribution of $(\tilde{\alpha}, \tilde{\beta})$ given the all-feature
classifier parameter $\theta \in \Theta$ via parallel composition along $\theta \mapsto (\theta,
\theta)$ on the subgroup restrictions of `eval`. -/
noncomputable def ratePairKernel {Θ X : Type*} [MeasurableSpace Θ] {n₀ n₁ : ℕ}
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X) (ε₀ ε₁ : ℝ) :
    ProbabilityTheory.Kernel Θ (ℝ × ℝ) :=
  ((noisyPosRateKernel (fun θ x ↦ eval θ (x, false)) (fun x ↦ heval x false) D₀ ε₀) ∥ₖ
    (noisyPosRateKernel (fun θ x ↦ eval θ (x, true)) (fun x ↦ heval x true) D₁ ε₁)).comap
      (fun θ : Θ ↦ (θ, θ)) (measurable_id.prodMk measurable_id)

/-- Evaluation formula for `ratePairKernel`. -/
lemma ratePairKernel_apply {Θ X : Type*} [MeasurableSpace Θ] {n₀ n₁ : ℕ}
    [NeZero n₀] [NeZero n₁] (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X) {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (θ : Θ) :
    ratePairKernel eval heval D₀ D₁ ε₀ ε₁ θ =
      (noisyPosRateMeasure D₀ (restrictGroup (eval θ) false) ε₀).prod
        (noisyPosRateMeasure D₁ (restrictGroup (eval θ) true) ε₁) := by
  have _ := isMarkovKernel_noisyPosRateKernel
    (fun θ x ↦ eval θ (x, false)) (fun x ↦ heval x false) D₀ hε₀
  have _ := isMarkovKernel_noisyPosRateKernel
    (fun θ x ↦ eval θ (x, true)) (fun x ↦ heval x true) D₁ hε₁
  rw [ratePairKernel, Kernel.comap_apply, Kernel.parallelComp_apply]
  simp_rw [noisyPosRateKernel_apply, restrictGroup_def]

/-- For positive sample sizes and privacy parameters, `ratePairKernel` is a Markov kernel. -/
theorem isMarkovKernel_ratePairKernel {Θ X : Type*} [MeasurableSpace Θ] {n₀ n₁ : ℕ}
    [NeZero n₀] [NeZero n₁] (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X) {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ProbabilityTheory.IsMarkovKernel (ratePairKernel eval heval D₀ D₁ ε₀ ε₁) := by
  refine ⟨fun θ ↦ ?_⟩
  rw [ratePairKernel_apply eval heval D₀ D₁ hε₀ hε₁ θ]
  have _ := isProbabilityMeasure_noisyPosRateMeasure D₀ (restrictGroup (eval θ) false) hε₀
  have _ := isProbabilityMeasure_noisyPosRateMeasure D₁ (restrictGroup (eval θ) true) hε₁
  infer_instance

/-- Joint parameter-and-rate distribution of Algorithm 2 over $(\theta, (\tilde{\alpha},
\tilde{\beta}))$ as the composition-product of $M(D)$ with `ratePairKernel`. -/
noncomputable def algorithm2ParamMeasure {Z X Θ : Type*} [MeasurableSpace Θ] {n n₀ n₁ : ℕ}
    (M : (Fin n → Z) → Measure Θ) (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n)
    (ι₁ : Fin n₁ ↪ Fin n) (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    (ε₀ ε₁ : ℝ) (D : Fin n → Z) : Measure (Θ × (ℝ × ℝ)) :=
  (M D) ⊗ₘ
    ratePairKernel eval heval (subdatasetOfEmb feat ι₀ D) (subdatasetOfEmb feat ι₁ D) ε₀ ε₁

/-- Unfolding formula for `algorithm2ParamMeasure`. -/
lemma algorithm2ParamMeasure_def {Z X Θ : Type*} [MeasurableSpace Θ] {n n₀ n₁ : ℕ}
    (M : (Fin n → Z) → Measure Θ) (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n)
    (ι₁ : Fin n₁ ↪ Fin n) (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    (ε₀ ε₁ : ℝ) (D : Fin n → Z) :
    algorithm2ParamMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ D = (M D) ⊗ₘ
      ratePairKernel eval heval (subdatasetOfEmb feat ι₀ D)
        (subdatasetOfEmb feat ι₁ D) ε₀ ε₁ := by
  rfl

/-- Classifier-valued output distribution of Algorithm 2 via
`postProcessFair`. -/
noncomputable def algorithm2ClassifierMeasure {Z X Θ : Type*} [MeasurableSpace Θ] {n n₀ n₁ : ℕ}
    (M : (Fin n → Z) → Measure Θ) (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n)
    (ι₁ : Fin n₁ ↪ Fin n) (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    (ε₀ ε₁ : ℝ) (D : Fin n → Z) : Measure (ℝ → X × Bool → Bool) :=
  (algorithm2ParamMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ D).map
    (fun p ↦ postProcessFair (restrictGroup (eval p.1) false)
      (restrictGroup (eval p.1) true) p.2.1 p.2.2)

/-- Unfolding formula for `algorithm2ClassifierMeasure`. -/
lemma algorithm2ClassifierMeasure_def {Z X Θ : Type*} [MeasurableSpace Θ] {n n₀ n₁ : ℕ}
    (M : (Fin n → Z) → Measure Θ) (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n)
    (ι₁ : Fin n₁ ↪ Fin n) (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    (ε₀ ε₁ : ℝ) (D : Fin n → Z) :
    algorithm2ClassifierMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ D =
      (algorithm2ParamMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ D).map
        (fun p ↦ postProcessFair (restrictGroup (eval p.1) false)
          (restrictGroup (eval p.1) true) p.2.1 p.2.2) := by
  rfl

/-- Prediction distribution of Algorithm 2 at query $(x, a) \in \mathcal{X} \times \mathrm{Bool}$
paired with uniform randomization $S \sim U(0, 1)$. -/
noncomputable def algorithm2EvalMeasure {Z X Θ : Type*} [MeasurableSpace Θ] {n n₀ n₁ : ℕ}
    (M : (Fin n → Z) → Measure Θ) (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n)
    (ι₁ : Fin n₁ ↪ Fin n) (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    (ε₀ ε₁ : ℝ) (x : X) (a : Bool) (D : Fin n → Z) : Measure Bool :=
  ((algorithm2ParamMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ D).prod
      (TauCeti.Probability.uniformMeasure 0 1)).map
    (fun q ↦ postProcessFair (restrictGroup (eval q.1.1) false)
      (restrictGroup (eval q.1.1) true) q.1.2.1 q.1.2.2 q.2 (x, a))

/-- Unfolding formula for `algorithm2EvalMeasure`. -/
lemma algorithm2EvalMeasure_def {Z X Θ : Type*} [MeasurableSpace Θ] {n n₀ n₁ : ℕ}
    (M : (Fin n → Z) → Measure Θ) (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n)
    (ι₁ : Fin n₁ ↪ Fin n) (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    (ε₀ ε₁ : ℝ) (x : X) (a : Bool) (D : Fin n → Z) :
    algorithm2EvalMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ x a D =
      ((algorithm2ParamMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ D).prod
          (TauCeti.Probability.uniformMeasure 0 1)).map
        (fun q ↦ postProcessFair (restrictGroup (eval q.1.1) false)
          (restrictGroup (eval q.1.1) true) q.1.2.1 q.1.2.2 q.2 (x, a)) := by
  rfl

/-- Joint measurability of `postProcessFair` for a single classifier family `eval` at `(x, a)`. -/
lemma measurable_postProcessFair_single_joint {Θ X : Type*} [MeasurableSpace Θ]
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a))) (x : X) (a : Bool) :
    Measurable (fun q : (Θ × (ℝ × ℝ)) × ℝ ↦
      postProcessFair (restrictGroup (eval q.1.1) false)
        (restrictGroup (eval q.1.1) true) q.1.2.1 q.1.2.2 q.2 (x, a)) := by
  have hm := measurable_postProcessFair_joint
    (fun θ ↦ restrictGroup (eval θ) false) (fun θ ↦ restrictGroup (eval θ) true)
    (fun y ↦ by simpa only [restrictGroup_apply] using heval y false)
    (fun y ↦ by simpa only [restrictGroup_apply] using heval y true) x a
  exact hm.comp ((((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk
      measurable_snd)

/-- Measurability of `postProcessFair` from `Θ × (ℝ × ℝ)` into `ℝ → X × Bool → Bool`. -/
lemma measurable_postProcessFair_single_pi {Θ X : Type*} [MeasurableSpace Θ]
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a))) :
    Measurable (fun p : Θ × (ℝ × ℝ) ↦
      postProcessFair (restrictGroup (eval p.1) false)
        (restrictGroup (eval p.1) true) p.2.1 p.2.2) := by
  have hm := measurable_postProcessFair_pi
    (fun θ ↦ restrictGroup (eval θ) false) (fun θ ↦ restrictGroup (eval θ) true)
    (fun x ↦ by simpa only [restrictGroup_apply] using heval x false)
    (fun x ↦ by simpa only [restrictGroup_apply] using heval x true)
  exact hm.comp ((measurable_fst.prodMk measurable_fst).prodMk measurable_snd)

private lemma measurable_paramStep {Θ X : Type*} [MeasurableSpace Θ] {n₀ n₁ : ℕ}
    (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X) (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a))) :
    Measurable (fun q : Θ × (ℝ × ℝ) ↦
      (q.1, (noisyPosRate D₀ (restrictGroup (eval q.1) false) q.2.1,
        noisyPosRate D₁ (restrictGroup (eval q.1) true) q.2.2))) := by
  have hn₀ : Measurable (fun q : Θ × (ℝ × ℝ) ↦
      noisyPosRate D₀ (restrictGroup (eval q.1) false) q.2.1) :=
    (measurable_noisyPosRate D₀ (eval := fun θ ↦ restrictGroup (eval θ) false) fun i ↦ by
      simpa only [restrictGroup_apply] using heval (D₀ i) false).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hn₁ : Measurable (fun q : Θ × (ℝ × ℝ) ↦
      noisyPosRate D₁ (restrictGroup (eval q.1) true) q.2.2) :=
    (measurable_noisyPosRate D₁ (eval := fun θ ↦ restrictGroup (eval θ) true) fun i ↦ by
      simpa only [restrictGroup_apply] using heval (D₁ i) true).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact measurable_fst.prodMk (hn₀.prodMk hn₁)

private lemma measurable_noisyPosRate_const {X : Type*} {n : ℕ} (D : Fin n → X) (h : X → Bool) :
    Measurable (noisyPosRate D h) := by
  change Measurable fun l ↦ noisyPosRate D h l
  simp_rw [noisyPosRate_def]
  exact measurable_projUnit.comp (measurable_const.add measurable_id)

/-- Pushing $(M(D) \otimes \mathrm{laplacePairMeasure})$ forward through the noisy
empirical-rate map recovers `algorithm2ParamMeasure`. -/
theorem algorithm2ParamMeasure_eq_map_prod {Z X Θ : Type*} [MeasurableSpace Θ]
    {n n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (M : (Fin n → Z) → Measure Θ) [∀ D, IsProbabilityMeasure (M D)]
    (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n) (ι₁ : Fin n₁ ↪ Fin n)
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (D : Fin n → Z) :
    algorithm2ParamMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ D =
      ((M D).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)).map
        (fun q ↦ (q.1,
          (noisyPosRate (subdatasetOfEmb feat ι₀ D) (restrictGroup (eval q.1) false) q.2.1,
            noisyPosRate (subdatasetOfEmb feat ι₁ D) (restrictGroup (eval q.1) true) q.2.2))) := by
  let D₀ := subdatasetOfEmb feat ι₀ D
  let D₁ := subdatasetOfEmb feat ι₁ D
  let νL : Measure (ℝ × ℝ) := laplacePairMeasure n₀ n₁ ε₀ ε₁
  let κ := ratePairKernel eval heval D₀ D₁ ε₀ ε₁
  let Φ : Θ × (ℝ × ℝ) → Θ × (ℝ × ℝ) := fun q ↦
    (q.1, (noisyPosRate D₀ (restrictGroup (eval q.1) false) q.2.1,
      noisyPosRate D₁ (restrictGroup (eval q.1) true) q.2.2))
  have hΦ : Measurable Φ := measurable_paramStep D₀ D₁ eval heval
  have _ : IsProbabilityMeasure νL := isProbabilityMeasure_laplacePairMeasure hε₀ hε₁
  have _ : IsProbabilityMeasure (((M D).prod νL).map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
  have _ : IsMarkovKernel κ := isMarkovKernel_ratePairKernel eval heval D₀ D₁ hε₀ hε₁
  rw [algorithm2ParamMeasure_def]
  change (M D) ⊗ₘ κ = ((M D).prod νL).map Φ
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.compProd_apply (hA.prod hB), Measure.map_apply hΦ (hA.prod hB),
    Measure.prod_apply (hΦ (hA.prod hB))]
  refine lintegral_congr fun θ ↦ ?_
  by_cases hθ : θ ∈ A
  · have hpre₁ : Prod.mk θ ⁻¹' (A ×ˢ B) = B := by ext r; simp [hθ]
    have hpre₂ : Prod.mk θ ⁻¹' (Φ ⁻¹' (A ×ˢ B)) =
        (fun l : ℝ × ℝ ↦ (noisyPosRate D₀ (restrictGroup (eval θ) false) l.1,
          noisyPosRate D₁ (restrictGroup (eval θ) true) l.2)) ⁻¹' B := by ext l; simp [Φ, hθ]
    have hm₀ := measurable_noisyPosRate_const D₀ (restrictGroup (eval θ) false)
    have hm₁ := measurable_noisyPosRate_const D₁ (restrictGroup (eval θ) true)
    have hmap : (νL.map fun l : ℝ × ℝ ↦ (noisyPosRate D₀ (restrictGroup (eval θ) false) l.1,
        noisyPosRate D₁ (restrictGroup (eval θ) true) l.2)) = κ θ := by
      have _ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure
        (one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos n₀)) hε₀)) 0
      have _ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure
        (one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos n₁)) hε₁)) 0
      dsimp [κ, νL]
      rw [ratePairKernel_apply eval heval D₀ D₁ hε₀ hε₁ θ,
        ← map_noisyPosRate_laplaceMeasure D₀ (restrictGroup (eval θ) false) ε₀,
        ← map_noisyPosRate_laplaceMeasure D₁ (restrictGroup (eval θ) true) ε₁,
        laplacePairMeasure_def, Measure.map_prod_map _ _ hm₀ hm₁]
      rfl
    have hmap' : Measurable (fun l : ℝ × ℝ ↦
        (noisyPosRate D₀ (restrictGroup (eval θ) false) l.1,
          noisyPosRate D₁ (restrictGroup (eval θ) true) l.2)) :=
      (hm₀.comp measurable_fst).prodMk (hm₁.comp measurable_snd)
    rw [hpre₁, hpre₂, ← Measure.map_apply hmap' hB, hmap]
  · have hpre₁ : Prod.mk θ ⁻¹' (A ×ˢ B) = ∅ := by ext r; simp [hθ]
    have hpre₂ : Prod.mk θ ⁻¹' (Φ ⁻¹' (A ×ˢ B)) = ∅ := by ext l; simp [Φ, hθ]
    rw [hpre₁, hpre₂, measure_empty, measure_empty]

/-- Pushforward characterization of `algorithm2ClassifierMeasure` under $(M(D) \otimes
\mathrm{laplacePairMeasure})$. -/
theorem algorithm2ClassifierMeasure_eq_map_prod {Z X Θ : Type*} [MeasurableSpace Θ]
    {n n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (M : (Fin n → Z) → Measure Θ) [∀ D, IsProbabilityMeasure (M D)]
    (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n) (ι₁ : Fin n₁ ↪ Fin n)
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (D : Fin n → Z) :
    algorithm2ClassifierMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ D =
      ((M D).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)).map
        (fun q ↦ privateFairClassifier (subdatasetOfEmb feat ι₀ D)
          (subdatasetOfEmb feat ι₁ D)
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2) := by
  let D₀ := subdatasetOfEmb feat ι₀ D
  let D₁ := subdatasetOfEmb feat ι₁ D
  rw [algorithm2ClassifierMeasure_def,
    algorithm2ParamMeasure_eq_map_prod M feat ι₀ ι₁ eval heval hε₀ hε₁ D,
    Measure.map_map (measurable_postProcessFair_single_pi eval heval)
      (measurable_paramStep D₀ D₁ eval heval)]
  congr 1
  ext q s xa
  dsimp only [D₀, D₁]
  simp [privateFairClassifier_def]

private lemma map_prod_eq_bind {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν]
    {f : α × β → γ} (hf : Measurable f) :
    (μ.prod ν).map f = μ.bind fun a ↦ ν.map fun b ↦ f (a, b) := by
  refine Measure.ext fun E hE ↦ ?_
  have hfa : ∀ a, Measurable (fun b ↦ f (a, b)) :=
    fun a ↦ hf.comp (measurable_const.prodMk measurable_id)
  have hmeas_map : Measurable (fun a ↦ ν.map fun b ↦ f (a, b)) :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      have hset : (fun a ↦ (ν.map fun b ↦ f (a, b)) s) =
          fun a ↦ ν (Prod.mk a ⁻¹' (f ⁻¹' s)) := funext fun a ↦ Measure.map_apply (hfa a) hs
      rw [hset]
      exact measurable_measure_prodMk_left (hf hs)
  rw [Measure.map_apply hf hE, Measure.prod_apply (hf hE),
    Measure.bind_apply hE hmeas_map.aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  rw [Measure.map_apply (hfa a) hE]
  rfl

/-- Adaptive sequential `bind` characterization of `algorithm2ClassifierMeasure`. -/
theorem algorithm2ClassifierMeasure_eq_bind {Z X Θ : Type*} [MeasurableSpace Θ]
    {n n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (M : (Fin n → Z) → Measure Θ) [∀ D, IsProbabilityMeasure (M D)]
    (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n) (ι₁ : Fin n₁ ↪ Fin n)
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (D : Fin n → Z) :
    algorithm2ClassifierMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ D =
      (M D).bind fun θ ↦
        (laplacePairMeasure n₀ n₁ ε₀ ε₁).map fun l ↦
          privateFairClassifier (subdatasetOfEmb feat ι₀ D)
            (subdatasetOfEmb feat ι₁ D)
            (restrictGroup (eval θ) false) (restrictGroup (eval θ) true) l := by
  let D₀ := subdatasetOfEmb feat ι₀ D
  let D₁ := subdatasetOfEmb feat ι₁ D
  have _ : IsProbabilityMeasure (laplacePairMeasure n₀ n₁ ε₀ ε₁) :=
    isProbabilityMeasure_laplacePairMeasure hε₀ hε₁
  have hmeas : Measurable (fun q : Θ × (ℝ × ℝ) ↦ privateFairClassifier D₀ D₁
      (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2) := by
    convert (measurable_postProcessFair_single_pi eval heval).comp
      (measurable_paramStep D₀ D₁ eval heval) using 1
    ext q s xa; simp [privateFairClassifier_def]
  rw [algorithm2ClassifierMeasure_eq_map_prod M feat ι₀ ι₁ eval heval hε₀ hε₁ D]
  exact map_prod_eq_bind (M D) (laplacePairMeasure n₀ n₁ ε₀ ε₁) hmeas

/-! ### Attribute-filtered Algorithm 2 Line 1 formulation and embedding bridges -/

/-- Attribute-filtered empirical positive rate from Algorithm 2 Line 1:
$\frac{1}{n_{\mathrm{sub}}} \sum_{i=1, A_i = \mathrm{target}}^n h(X_i)$. -/
noncomputable def empiricalPosRateByAttr {Z X : Type*} {n : ℕ} (feat : Z → X)
    (attr : Z → Bool) (target : Bool) (nSub : ℕ) (D : Fin n → Z) (h : X → Bool) : ℝ :=
  (∑ i : Fin n, if attr (D i) == target && h (feat (D i)) then (1 : ℝ) else 0) / (nSub : ℝ)

/-- Unfolding formula for `empiricalPosRateByAttr`. -/
lemma empiricalPosRateByAttr_def {Z X : Type*} {n : ℕ} (feat : Z → X) (attr : Z → Bool)
    (target : Bool) (nSub : ℕ) (D : Fin n → Z) (h : X → Bool) :
    empiricalPosRateByAttr feat attr target nSub D h =
      (∑ i : Fin n, if attr (D i) == target && h (feat (D i)) then (1 : ℝ) else 0) /
        (nSub : ℝ) := by
  rfl

/-- Parameter measurability of `θ ↦ empiricalPosRateByAttr feat attr target nSub D (eval θ)`. -/
lemma measurable_empiricalPosRateByAttr {Z X Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (feat : Z → X) (attr : Z → Bool) (target : Bool) (nSub : ℕ) (D : Fin n → Z)
    {eval : Θ → X → Bool} (heval : ∀ i : Fin n, Measurable (fun θ ↦ eval θ (feat (D i)))) :
    Measurable (fun θ ↦ empiricalPosRateByAttr feat attr target nSub D (eval θ)) := by
  simp_rw [empiricalPosRateByAttr_def]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).div_const _
  by_cases hA : attr (D i) = target
  · simp only [hA, beq_self_eq_true, Bool.true_and]
    exact Measurable.ite ((heval i) (MeasurableSet.singleton true))
      measurable_const measurable_const
  · simp [hA]

/-- Projected Laplace rate distribution using `empiricalPosRateByAttr`. -/
noncomputable def noisyPosRateByAttrMeasure {Z X : Type*} {n : ℕ} (feat : Z → X)
    (attr : Z → Bool) (target : Bool) (nSub : ℕ) (D : Fin n → Z)
    (h : X → Bool) (ε : ℝ) : Measure ℝ :=
  (TauCeti.Probability.laplaceMeasure (empiricalPosRateByAttr feat attr target nSub D h)
    (1 / ((nSub : ℝ) * ε))).map projUnit

/-- Unfolding formula for `noisyPosRateByAttrMeasure`. -/
lemma noisyPosRateByAttrMeasure_def {Z X : Type*} {n : ℕ} (feat : Z → X)
    (attr : Z → Bool) (target : Bool) (nSub : ℕ) (D : Fin n → Z)
    (h : X → Bool) (ε : ℝ) :
    noisyPosRateByAttrMeasure feat attr target nSub D h ε =
      (TauCeti.Probability.laplaceMeasure (empiricalPosRateByAttr feat attr target nSub D h)
        (1 / ((nSub : ℝ) * ε))).map projUnit := by
  rfl

/-- For $n_{\mathrm{sub}} > 0$ and $\varepsilon > 0$, `noisyPosRateByAttrMeasure` is a probability
measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_noisyPosRateByAttrMeasure {Z X : Type*} {n : ℕ}
    (feat : Z → X) (attr : Z → Bool) (target : Bool) (nSub : ℕ) [NeZero nSub]
    (D : Fin n → Z) (h : X → Bool) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (noisyPosRateByAttrMeasure feat attr target nSub D h ε) := by
  have hn : (0 : ℝ) < nSub := Nat.cast_pos.mpr (NeZero.pos nSub)
  have _ : IsProbabilityMeasure
      (TauCeti.Probability.laplaceMeasure
        (empiricalPosRateByAttr feat attr target nSub D h) (1 / ((nSub : ℝ) * ε))) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (one_div_pos.mpr (mul_pos hn hε)) _
  rw [noisyPosRateByAttrMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_projUnit.aemeasurable).mpr inferInstance

/-- Markov kernel mapping $\theta \in \Theta$ to `noisyPosRateByAttrMeasure`. -/
noncomputable def noisyPosRateByAttrKernel {Θ Z X : Type*} [MeasurableSpace Θ] {n : ℕ}
    (feat : Z → X) (attr : Z → Bool) (target : Bool) (nSub : ℕ)
    (eval : Θ → X → Bool) (heval : ∀ x : X, Measurable (fun θ ↦ eval θ x))
    (D : Fin n → Z) (ε : ℝ) : ProbabilityTheory.Kernel Θ ℝ where
  toFun θ := noisyPosRateByAttrMeasure feat attr target nSub D (eval θ) ε
  measurable' := by
    simp_rw [noisyPosRateByAttrMeasure_def]
    have hL : Measurable (fun θ : Θ ↦ TauCeti.Probability.laplaceMeasure
        (empiricalPosRateByAttr feat attr target nSub D (eval θ)) (1 / ((nSub : ℝ) * ε))) :=
      (TauCeti.Probability.measurable_laplaceMeasure).comp
        ((measurable_empiricalPosRateByAttr feat attr target nSub D
          (fun i ↦ heval (feat (D i)))).prodMk measurable_const)
    exact (Measure.measurable_map projUnit measurable_projUnit).comp hL

/-- Evaluation formula for `noisyPosRateByAttrKernel`. -/
@[simp, grind =]
lemma noisyPosRateByAttrKernel_apply {Θ Z X : Type*} [MeasurableSpace Θ] {n : ℕ}
    (feat : Z → X) (attr : Z → Bool) (target : Bool) (nSub : ℕ)
    (eval : Θ → X → Bool) (heval : ∀ x : X, Measurable (fun θ ↦ eval θ x))
    (D : Fin n → Z) (ε : ℝ) (θ : Θ) :
    noisyPosRateByAttrKernel feat attr target nSub eval heval D ε θ =
      noisyPosRateByAttrMeasure feat attr target nSub D (eval θ) ε := by
  rfl

/-- Conditional joint distribution of $(\tilde{\alpha}, \tilde{\beta})$ given $\theta \in \Theta$
using the attribute-filtered Algorithm 2 Line 1 estimators with subgroup counts $(n_0, n_1)$. -/
noncomputable def ratePairByAttrKernel {Θ Z X : Type*} [MeasurableSpace Θ] {n : ℕ}
    (feat : Z → X) (attr : Z → Bool) (n₀ n₁ : ℕ) (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    (D : Fin n → Z) (ε₀ ε₁ : ℝ) : ProbabilityTheory.Kernel Θ (ℝ × ℝ) :=
  ((noisyPosRateByAttrKernel feat attr false n₀ (fun θ x ↦ eval θ (x, false))
      (fun x ↦ heval x false) D ε₀) ∥ₖ
    (noisyPosRateByAttrKernel feat attr true n₁ (fun θ x ↦ eval θ (x, true))
      (fun x ↦ heval x true) D ε₁)).comap
      (fun θ : Θ ↦ (θ, θ)) (measurable_id.prodMk measurable_id)

/-- Evaluation formula for `ratePairByAttrKernel`. -/
lemma ratePairByAttrKernel_apply {Θ Z X : Type*} [MeasurableSpace Θ] {n : ℕ}
    (feat : Z → X) (attr : Z → Bool) (n₀ n₁ : ℕ) [NeZero n₀] [NeZero n₁]
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    (D : Fin n → Z) {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (θ : Θ) :
    ratePairByAttrKernel feat attr n₀ n₁ eval heval D ε₀ ε₁ θ =
      (noisyPosRateByAttrMeasure feat attr false n₀ D (restrictGroup (eval θ) false) ε₀).prod
        (noisyPosRateByAttrMeasure feat attr true n₁ D (restrictGroup (eval θ) true) ε₁) := by
  have _ : IsMarkovKernel (noisyPosRateByAttrKernel feat attr false n₀
      (fun θ x ↦ eval θ (x, false)) (fun x ↦ heval x false) D ε₀) :=
    ⟨fun θ' ↦ isProbabilityMeasure_noisyPosRateByAttrMeasure feat attr false n₀ D _ hε₀⟩
  have _ : IsMarkovKernel (noisyPosRateByAttrKernel feat attr true n₁
      (fun θ x ↦ eval θ (x, true)) (fun x ↦ heval x true) D ε₁) :=
    ⟨fun θ' ↦ isProbabilityMeasure_noisyPosRateByAttrMeasure feat attr true n₁ D _ hε₁⟩
  rw [ratePairByAttrKernel, Kernel.comap_apply, Kernel.parallelComp_apply]
  simp_rw [noisyPosRateByAttrKernel_apply, restrictGroup_def]

/-- For positive subgroup counts and privacy parameters, `ratePairByAttrKernel` is a Markov
kernel. -/
theorem isMarkovKernel_ratePairByAttrKernel {Θ Z X : Type*} [MeasurableSpace Θ] {n : ℕ}
    (feat : Z → X) (attr : Z → Bool) (n₀ n₁ : ℕ) [NeZero n₀] [NeZero n₁]
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    (D : Fin n → Z) {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ProbabilityTheory.IsMarkovKernel
      (ratePairByAttrKernel feat attr n₀ n₁ eval heval D ε₀ ε₁) := by
  refine ⟨fun θ ↦ ?_⟩
  rw [ratePairByAttrKernel_apply feat attr n₀ n₁ eval heval D hε₀ hε₁ θ]
  have _ := isProbabilityMeasure_noisyPosRateByAttrMeasure
    feat attr false n₀ D (restrictGroup (eval θ) false) hε₀
  have _ := isProbabilityMeasure_noisyPosRateByAttrMeasure
    feat attr true n₁ D (restrictGroup (eval θ) true) hε₁
  infer_instance

/-- Joint parameter-and-rate distribution of Algorithm 2 using `ratePairByAttrKernel`. -/
noncomputable def algorithm2ByAttrParamMeasure {Z X Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (M : (Fin n → Z) → Measure Θ) (feat : Z → X) (attr : Z → Bool) (n₀ n₁ : ℕ)
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    (ε₀ ε₁ : ℝ) (D : Fin n → Z) : Measure (Θ × (ℝ × ℝ)) :=
  (M D) ⊗ₘ ratePairByAttrKernel feat attr n₀ n₁ eval heval D ε₀ ε₁

/-- Unfolding formula for `algorithm2ByAttrParamMeasure`. -/
lemma algorithm2ByAttrParamMeasure_def {Z X Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (M : (Fin n → Z) → Measure Θ) (feat : Z → X) (attr : Z → Bool) (n₀ n₁ : ℕ)
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    (ε₀ ε₁ : ℝ) (D : Fin n → Z) :
    algorithm2ByAttrParamMeasure M feat attr n₀ n₁ eval heval ε₀ ε₁ D =
      (M D) ⊗ₘ ratePairByAttrKernel feat attr n₀ n₁ eval heval D ε₀ ε₁ := by
  rfl

/-- Classifier-valued output distribution of Algorithm 2 using `algorithm2ByAttrParamMeasure`. -/
noncomputable def algorithm2ByAttrClassifierMeasure {Z X Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (M : (Fin n → Z) → Measure Θ) (feat : Z → X) (attr : Z → Bool) (n₀ n₁ : ℕ)
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    (ε₀ ε₁ : ℝ) (D : Fin n → Z) : Measure (ℝ → X × Bool → Bool) :=
  (algorithm2ByAttrParamMeasure M feat attr n₀ n₁ eval heval ε₀ ε₁ D).map
    (fun p ↦ postProcessFair (restrictGroup (eval p.1) false)
      (restrictGroup (eval p.1) true) p.2.1 p.2.2)

/-- Unfolding formula for `algorithm2ByAttrClassifierMeasure`. -/
lemma algorithm2ByAttrClassifierMeasure_def {Z X Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (M : (Fin n → Z) → Measure Θ) (feat : Z → X) (attr : Z → Bool) (n₀ n₁ : ℕ)
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    (ε₀ ε₁ : ℝ) (D : Fin n → Z) :
    algorithm2ByAttrClassifierMeasure M feat attr n₀ n₁ eval heval ε₀ ε₁ D =
      (algorithm2ByAttrParamMeasure M feat attr n₀ n₁ eval heval ε₀ ε₁ D).map
        (fun p ↦ postProcessFair (restrictGroup (eval p.1) false)
          (restrictGroup (eval p.1) true) p.2.1 p.2.2) := by
  rfl

/-- When $\iota : \mathrm{Fin}\,n_{\mathrm{sub}} \hookrightarrow \mathrm{Fin}\,n$ enumerates
$\{i \mid \mathrm{attr}(D_i) = \mathrm{target}\}$, `empiricalPosRateByAttr` equals
`empiricalPosRate` on `subdatasetOfEmb feat ι D`. -/
theorem empiricalPosRateByAttr_eq_empiricalPosRate_of_emb {Z X : Type*} {n nSub : ℕ}
    (feat : Z → X) (attr : Z → Bool) (target : Bool) (ι : Fin nSub ↪ Fin n)
    (D : Fin n → Z) (hι : ∀ i : Fin n, (∃ j : Fin nSub, ι j = i) ↔ attr (D i) = target)
    (h : X → Bool) :
    empiricalPosRateByAttr feat attr target nSub D h =
      empiricalPosRate (subdatasetOfEmb feat ι D) h := by
  rw [empiricalPosRateByAttr_def, empiricalPosRate_def]
  congr 1
  have hsub :
      (∑ i ∈ Finset.univ.map ι,
          if attr (D i) == target && h (feat (D i)) then (1 : ℝ) else 0) =
        ∑ i : Fin n, if attr (D i) == target && h (feat (D i)) then (1 : ℝ) else 0 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hnot : ¬ attr (D i) = target := fun hEq ↦ hi (Finset.mem_map.mpr
      (by rcases (hι i).mpr hEq with ⟨j, hj⟩; exact ⟨j, Finset.mem_univ j, hj⟩))
    simp [hnot]
  rw [← hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : attr (D (ι j)) = target := (hι (ι j)).mp ⟨j, rfl⟩
  simp [hj, subdatasetOfEmb_apply]

/-- Subgroup-bijection equivalence equating `algorithm2ByAttrClassifierMeasure` and
`algorithm2ClassifierMeasure` when $\iota_0, \iota_1$ enumerate $\{A_i = 0\}$ and
$\{A_i = 1\}$. -/
theorem algorithm2ByAttrClassifierMeasure_eq_algorithm2ClassifierMeasure {Z X Θ : Type*}
    [MeasurableSpace Θ] {n n₀ n₁ : ℕ} (M : (Fin n → Z) → Measure Θ) (feat : Z → X)
    (attr : Z → Bool) (ι₀ : Fin n₀ ↪ Fin n) (ι₁ : Fin n₁ ↪ Fin n)
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    (ε₀ ε₁ : ℝ) (D : Fin n → Z)
    (hι₀ : ∀ i : Fin n, (∃ j : Fin n₀, ι₀ j = i) ↔ attr (D i) = false)
    (hι₁ : ∀ i : Fin n, (∃ j : Fin n₁, ι₁ j = i) ↔ attr (D i) = true) :
    algorithm2ByAttrClassifierMeasure M feat attr n₀ n₁ eval heval ε₀ ε₁ D =
      algorithm2ClassifierMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ D := by
  have hk : ∀ (target : Bool) {nSub : ℕ} (ι : Fin nSub ↪ Fin n),
      (∀ i : Fin n, (∃ j : Fin nSub, ι j = i) ↔ attr (D i) = target) → ∀ ε : ℝ,
      noisyPosRateByAttrKernel feat attr target nSub (fun θ x ↦ eval θ (x, target))
          (fun x ↦ heval x target) D ε =
        noisyPosRateKernel (fun θ x ↦ eval θ (x, target)) (fun x ↦ heval x target)
          (subdatasetOfEmb feat ι D) ε := fun target _ ι hι ε ↦
    ProbabilityTheory.Kernel.ext fun θ ↦ by
      simp only [noisyPosRateByAttrKernel_apply, noisyPosRateKernel_apply,
        noisyPosRateByAttrMeasure_def, noisyPosRateMeasure_def,
        empiricalPosRateByAttr_eq_empiricalPosRate_of_emb feat attr target ι D hι]
  rw [algorithm2ByAttrClassifierMeasure_def, algorithm2ClassifierMeasure_def,
    algorithm2ByAttrParamMeasure_def, algorithm2ParamMeasure_def,
    ratePairByAttrKernel, ratePairKernel, hk false ι₀ hι₀ ε₀, hk true ι₁ hι₁ ε₁]

end Algorithm2Mechanism

end Papers.arxiv_2402_15603
