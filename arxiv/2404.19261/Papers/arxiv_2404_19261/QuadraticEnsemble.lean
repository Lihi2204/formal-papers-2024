module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atish Agarwala, Jeffrey Pennington, "High
   dimensional analysis reveals conservative sharpening and a stochastic edge of stability",
   arXiv:2404.19261 (v2), https://arxiv.org/abs/2404.19261. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2404_19261.MinibatchMoments
public import Papers.arxiv_2404_19261.QuadraticModel
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Concrete Joint Probability Space for Quadratic Regression SGD

Constructs the product probability space `QuadSampleSpace D r P` and measure
`quadEnsembleMeasure D B r P` witnessing joint satisfiability of Theorem 3.1's hypotheses in
Atish Agarwala and Jeffrey Pennington, *High dimensional analysis reveals conservative sharpening
and a stochastic edge of stability* (`arXiv:2404.19261v2`, `sgd_eos.tex:738-759`), proved under
standard Lean axioms.

## Main results

- `Papers.arxiv_2404_19261.quadEnsembleMeasure`,
  `Papers.arxiv_2404_19261.quadEnsemblePseq`,
  `Papers.arxiv_2404_19261.quadEnsembleM`,
  `Papers.arxiv_2404_19261.quadEnsembleZ₀`: product probability measure and random variables
  for i.i.d. uniform minibatches, symmetric Rademacher curvature matrices, and mean-zero
  Rademacher residuals.
- `Papers.arxiv_2404_19261.diagSingularMatrix`,
  `Papers.arxiv_2404_19261.exists_quadModel_joint_witness`: canonical diagonal Jacobian with
  orthonormal singular triples and joint non-vacuity witness for all Theorem 3.1 hypotheses.
-/

public section

namespace Papers.arxiv_2404_19261

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### Concrete joint probability space witness for Theorem 3.1 -/

section ConcreteProbabilitySpace

/-- Sample space `(ℕ → Finset (Fin D)) × (Fin r → upper-triangle → Bool) × (Fin D → Bool)`
carrying independent minibatch indices, symmetric curvature Rademacher signs, and residual
Rademacher signs. -/
abbrev QuadSampleSpace (D r P : ℕ) : Type :=
  (ℕ → Finset (Fin D)) ×
  (Fin r → {q : Fin P × Fin P // q.1 ≤ q.2} → Bool) ×
  (Fin D → Bool)

/-- Uniform probability measure on `Bool`. -/
noncomputable def uniformBoolMeasure : Measure Bool :=
  uniformOn (Set.univ : Set Bool)

theorem uniformBoolMeasure_def :
    uniformBoolMeasure = uniformOn (Set.univ : Set Bool) := by rfl

theorem uniformBoolMeasure_isProbabilityMeasure : IsProbabilityMeasure uniformBoolMeasure := by
  rw [uniformBoolMeasure_def]
  infer_instance

/-- Joint product probability measure on `QuadSampleSpace D r P`. -/
noncomputable def quadEnsembleMeasure (D B r P : ℕ) : Measure (QuadSampleSpace D r P) :=
  (uniformMinibatchMeasure D B).prod
    ((Measure.pi fun _ : Fin r ↦
        Measure.pi fun _ : {q : Fin P × Fin P // q.1 ≤ q.2} ↦ uniformBoolMeasure).prod
      (Measure.pi fun _ : Fin D ↦ uniformBoolMeasure))

theorem quadEnsembleMeasure_def (D B r P : ℕ) :
    quadEnsembleMeasure D B r P =
      (uniformMinibatchMeasure D B).prod
        ((Measure.pi fun _ : Fin r ↦
            Measure.pi fun _ : {q : Fin P × Fin P // q.1 ≤ q.2} ↦ uniformBoolMeasure).prod
          (Measure.pi fun _ : Fin D ↦ uniformBoolMeasure)) := by rfl

theorem quadEnsembleMeasure_isProbabilityMeasure {D B r P : ℕ} (hBD : B ≤ D) :
    IsProbabilityMeasure (quadEnsembleMeasure D B r P) := by
  rw [quadEnsembleMeasure_def]
  have : IsProbabilityMeasure (uniformMinibatchMeasure D B) :=
    uniformMinibatchMeasure_isProbabilityMeasure hBD
  have : IsProbabilityMeasure uniformBoolMeasure := uniformBoolMeasure_isProbabilityMeasure
  infer_instance

/-- Minibatch subset sequence on `QuadSampleSpace D r P`. -/
def quadEnsembleBatchSeq (D B r P : ℕ) (t : ℕ) (ω : QuadSampleSpace D r P) :
    Finset (Fin D) :=
  uniformMinibatchBatchSeq D B t ω.1

/-- Minibatch diagonal projection matrix sequence on `QuadSampleSpace D r P`. -/
def quadEnsemblePseq (D B r P : ℕ) (t : ℕ) (ω : QuadSampleSpace D r P) :
    Matrix (Fin D) (Fin D) ℝ :=
  uniformMinibatchPseq D B t ω.1

@[simp]
theorem quadEnsemblePseq_apply (D B r P : ℕ) (t : ℕ) (ω : QuadSampleSpace D r P) :
    quadEnsemblePseq D B r P t ω =
      minibatchDiagMatrix (quadEnsembleBatchSeq D B r P t ω) := by rfl

/-- Symmetric Rademacher sign map `{false ↦ -a, true ↦ a}`. -/
def rademacherSign (a : ℝ) (b : Bool) : ℝ :=
  if b then a else -a

@[simp]
theorem rademacherSign_true (a : ℝ) : rademacherSign a true = a := by simp [rademacherSign]

@[simp]
theorem rademacherSign_false (a : ℝ) : rademacherSign a false = -a := by simp [rademacherSign]

/-- Symmetric $P \times P$ matrix constructed from upper-triangular Rademacher signs. -/
def symmRademacherMatrix {P : ℕ} (a : ℝ)
    (signs : {q : Fin P × Fin P // q.1 ≤ q.2} → Bool) : Matrix (Fin P) (Fin P) ℝ :=
  Matrix.of fun i j ↦
    if h : i ≤ j then rademacherSign a (signs ⟨(i, j), h⟩)
    else rademacherSign a (signs ⟨(j, i), le_of_not_ge h⟩)

theorem symmRademacherMatrix_isSymm {P : ℕ} (a : ℝ)
    (signs : {q : Fin P × Fin P // q.1 ≤ q.2} → Bool) :
    (symmRademacherMatrix a signs).IsSymm := by
  ext i j
  change symmRademacherMatrix a signs j i = symmRademacherMatrix a signs i j
  dsimp [symmRademacherMatrix]
  by_cases hij : i ≤ j <;> by_cases hji : j ≤ i
  · have h : i = j := le_antisymm hij hji
    subst h
    simp
  · simp [hij, hji]
  · simp [hij, hji]
  · exact False.elim (hij (le_of_not_ge hji))

/-- Random symmetric curvature matrix ensemble on `QuadSampleSpace D r P`. -/
noncomputable def quadEnsembleM {D r P : ℕ} (σ : Fin r → ℝ) (V : ℝ → ℝ)
    (γ : Fin r) (ω : QuadSampleSpace D r P) : Matrix (Fin P) (Fin P) ℝ :=
  symmRademacherMatrix (Real.sqrt (V (σ γ))) (ω.2.1 γ)

/-- Random initial residual vector on `QuadSampleSpace D r P`. -/
noncomputable def quadEnsembleZ₀ {D r P : ℕ} (Vz : ℝ)
    (ω : QuadSampleSpace D r P) (β : Fin D) : ℝ :=
  rademacherSign (Real.sqrt Vz) (ω.2.2 β)

private lemma iIndepFun_of_measurePreserving {ι Ω Ω' : Type*} {β : ι → Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {mβ : ∀ i, MeasurableSpace (β i)}
    {μ : Measure Ω} {ν : Measure Ω'} {g : Ω → Ω'} (hg : MeasurePreserving g μ ν)
    {X : ∀ i, Ω' → β i} (mX : ∀ i, Measurable (X i)) (hX : iIndepFun X ν) :
    iIndepFun (fun i ω ↦ X i (g ω)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hX ⊢
  intro S sets hsets
  have hm : ∀ i ∈ S, MeasurableSet (X i ⁻¹' sets i) := fun i hi ↦ mX i (hsets i hi)
  have hinter :
      (⋂ i ∈ S, (fun ω ↦ X i (g ω)) ⁻¹' sets i) = g ⁻¹' (⋂ i ∈ S, X i ⁻¹' sets i) := by
    ext ω; simp
  rw [hinter, hg.measure_preimage (Finset.measurableSet_biInter S hm).nullMeasurableSet,
    hX S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  change _ = μ (g ⁻¹' (X i ⁻¹' sets i))
  rw [hg.measure_preimage (hm i hi).nullMeasurableSet]

private lemma integral_rademacherSign_uniformBool (a : ℝ) :
    ∫ b : Bool, rademacherSign a b ∂uniformBoolMeasure = 0 := by
  rw [uniformBoolMeasure_def, TauCeti.Probability.integral_uniformOn_univ]
  simp

private lemma integral_rademacherSign_sq_uniformBool (a : ℝ) :
    ∫ b : Bool, (rademacherSign a b) ^ 2 ∂uniformBoolMeasure = a ^ 2 := by
  rw [uniformBoolMeasure_def, TauCeti.Probability.integral_uniformOn_univ]
  simp only [Fintype.card_bool, Nat.cast_ofNat, smul_eq_mul, Fintype.sum_bool,
    rademacherSign_true, rademacherSign_false, neg_sq]
  ring

private lemma integral_comp_of_measurePreserving_bool {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {φ : Ω → Bool} (hφ : MeasurePreserving φ μ uniformBoolMeasure)
    (f : Bool → ℝ) :
    ∫ ω, f (φ ω) ∂μ = ∫ b : Bool, f b ∂uniformBoolMeasure := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable
    (measurable_of_countable f).aestronglyMeasurable]

private lemma measurePreserving_fst_quad {D B r P : ℕ} (hBD : B ≤ D) :
    MeasurePreserving (Prod.fst : QuadSampleSpace D r P → ℕ → Finset (Fin D))
      (quadEnsembleMeasure D B r P)
      (uniformMinibatchMeasure D B) := by
  have : IsProbabilityMeasure (uniformMinibatchMeasure D B) :=
    uniformMinibatchMeasure_isProbabilityMeasure hBD
  have : IsProbabilityMeasure uniformBoolMeasure := uniformBoolMeasure_isProbabilityMeasure
  rw [quadEnsembleMeasure_def]
  exact measurePreserving_fst

private lemma measurePreserving_M_quad {D B r P : ℕ} (hBD : B ≤ D) :
    MeasurePreserving
      (fun ω : QuadSampleSpace D r P ↦ ω.2.1)
      (quadEnsembleMeasure D B r P)
      (Measure.pi fun _ : Fin r ↦
        Measure.pi fun _ : {q : Fin P × Fin P // q.1 ≤ q.2} ↦ uniformBoolMeasure) := by
  have : IsProbabilityMeasure (uniformMinibatchMeasure D B) :=
    uniformMinibatchMeasure_isProbabilityMeasure hBD
  have : IsProbabilityMeasure uniformBoolMeasure := uniformBoolMeasure_isProbabilityMeasure
  rw [quadEnsembleMeasure_def]
  exact measurePreserving_fst.comp measurePreserving_snd

private lemma measurePreserving_z_quad {D B r P : ℕ} (hBD : B ≤ D) :
    MeasurePreserving
      (fun ω : QuadSampleSpace D r P ↦ ω.2.2)
      (quadEnsembleMeasure D B r P)
      (Measure.pi fun _ : Fin D ↦ uniformBoolMeasure) := by
  have : IsProbabilityMeasure (uniformMinibatchMeasure D B) :=
    uniformMinibatchMeasure_isProbabilityMeasure hBD
  have : IsProbabilityMeasure uniformBoolMeasure := uniformBoolMeasure_isProbabilityMeasure
  rw [quadEnsembleMeasure_def]
  exact measurePreserving_snd.comp measurePreserving_snd

theorem quadEnsemblePseq_isUniformMinibatchSeq {D B r P : ℕ} (hBD : B ≤ D) :
    IsUniformMinibatchSeq B (quadEnsembleMeasure D B r P) (quadEnsemblePseq D B r P) := by
  have hmp := measurePreserving_fst_quad (D := D) (B := B) (r := r) (P := P) hBD
  rcases (isUniformMinibatchSeq_iff _ _ _).mp
    (uniformMinibatchPseq_isUniformMinibatchSeq hBD) with
    ⟨S, hPS, hcard, hmeas, hindep, hunif⟩
  rw [isUniformMinibatchSeq_iff]
  refine ⟨fun t ω ↦ S t ω.1, fun t ω ↦ hPS t ω.1, fun t ω ↦ hcard t ω.1, ?_, ?_, ?_⟩
  · intro t
    exact (hmeas t).comp hmp.measurable
  · exact iIndepFun_of_measurePreserving hmp hmeas hindep
  · intro t A hA
    have hpre :
        {ω : QuadSampleSpace D r P | S t ω.1 = A} = Prod.fst ⁻¹' (S t ⁻¹' {A}) := rfl
    rw [measureReal_def, hpre,
      hmp.measure_preimage (hmeas t (measurableSet_singleton A)).nullMeasurableSet,
      ← measureReal_def]
    exact hunif t A hA

theorem quadEnsembleM_isSymmetricCurvatureEnsemble {D B r P : ℕ} (hBD : B ≤ D)
    (σ : Fin r → ℝ) (V : ℝ → ℝ) (hV : ∀ γ, 0 ≤ V (σ γ)) :
    IsSymmetricCurvatureEnsemble σ V (quadEnsembleMeasure D B r P) (quadEnsembleM σ V) := by
  have hprob_all : IsProbabilityMeasure (quadEnsembleMeasure D B r P) :=
    quadEnsembleMeasure_isProbabilityMeasure hBD
  have hprob_bool : IsProbabilityMeasure uniformBoolMeasure :=
    uniformBoolMeasure_isProbabilityMeasure
  have hmpM := measurePreserving_M_quad (B := B) (r := r) (P := P) hBD
  have hmeas_entry :
      ∀ γ i j, Measurable fun ω : QuadSampleSpace D r P ↦ quadEnsembleM σ V γ ω i j := by
    intro γ i j
    dsimp [quadEnsembleM, symmRademacherMatrix]
    split_ifs <;>
      exact (measurable_of_countable (rademacherSign (Real.sqrt (V (σ γ))))).comp
        ((measurable_pi_apply _).comp ((measurable_pi_apply γ).comp hmpM.measurable))
  rw [isSymmetricCurvatureEnsemble_iff]
  refine ⟨fun γ ω ↦ symmRademacherMatrix_isSymm _ _, hmeas_entry, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ i j
    refine MemLp.of_bound (hmeas_entry γ i j).aestronglyMeasurable |Real.sqrt (V (σ γ))|
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [quadEnsembleM, symmRademacherMatrix]
    split_ifs <;> cases (ω.2.1 γ _) <;> simp [abs_neg]
  · have hmeas_mat : ∀ γ : Fin r,
        Measurable (fun x : {q : Fin P × Fin P // q.1 ≤ q.2} → Bool ↦
          symmRademacherMatrix (Real.sqrt (V (σ γ))) x) := by
      intro γ
      refine Matrix.measurable_iff.mpr fun i j ↦ ?_
      dsimp [symmRademacherMatrix]
      split_ifs <;>
        exact (measurable_of_countable (rademacherSign (Real.sqrt (V (σ γ))))).comp
          (measurable_pi_apply _)
    have hi : iIndepFun (fun γ f ↦ symmRademacherMatrix (Real.sqrt (V (σ γ))) (f γ))
        (Measure.pi fun _ : Fin r ↦
          Measure.pi fun _ : {q : Fin P × Fin P // q.1 ≤ q.2} ↦ uniformBoolMeasure) :=
      iIndepFun_pi fun γ ↦ (hmeas_mat γ).aemeasurable
    exact iIndepFun_of_measurePreserving hmpM
      (fun γ ↦ (hmeas_mat γ).comp (measurable_pi_apply γ)) hi
  · intro γ
    have hmpγ := (measurePreserving_eval (fun _ : Fin r ↦
      Measure.pi fun _ : {q : Fin P × Fin P // q.1 ≤ q.2} ↦ uniformBoolMeasure) γ).comp hmpM
    have hi : iIndepFun (fun p (x : {q : Fin P × Fin P // q.1 ≤ q.2} → Bool) ↦
          rademacherSign (Real.sqrt (V (σ γ))) (x p))
        (Measure.pi fun _ : {q : Fin P × Fin P // q.1 ≤ q.2} ↦ uniformBoolMeasure) :=
      iIndepFun_pi fun _ ↦
        (measurable_of_countable (rademacherSign (Real.sqrt (V (σ γ))))).aemeasurable
    have hi' := iIndepFun_of_measurePreserving hmpγ
      (fun p ↦ (measurable_of_countable (rademacherSign (Real.sqrt (V (σ γ))))).comp
        (measurable_pi_apply p)) hi
    refine hi'.congr fun p ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp [quadEnsembleM, symmRademacherMatrix]
    rw [dite_eq_left p.2]
  · intro γ i j
    have heval := fun (q : {q : Fin P × Fin P // q.1 ≤ q.2}) ↦
      ((measurePreserving_eval (fun _ ↦ uniformBoolMeasure) q).comp
        ((measurePreserving_eval (fun _ : Fin r ↦
          Measure.pi fun _ ↦ uniformBoolMeasure) γ).comp hmpM))
    dsimp [quadEnsembleM, symmRademacherMatrix]
    split_ifs with h
    · exact (integral_comp_of_measurePreserving_bool (heval ⟨(i, j), h⟩)
        (rademacherSign (Real.sqrt (V (σ γ))))).trans
        (integral_rademacherSign_uniformBool _)
    · exact (integral_comp_of_measurePreserving_bool (heval ⟨(j, i), le_of_not_ge h⟩)
        (rademacherSign (Real.sqrt (V (σ γ))))).trans
        (integral_rademacherSign_uniformBool _)
  · intro γ i j
    have heval := fun (q : {q : Fin P × Fin P // q.1 ≤ q.2}) ↦
      ((measurePreserving_eval (fun _ ↦ uniformBoolMeasure) q).comp
        ((measurePreserving_eval (fun _ : Fin r ↦
          Measure.pi fun _ ↦ uniformBoolMeasure) γ).comp hmpM))
    have hsq : (Real.sqrt (V (σ γ))) ^ 2 = V (σ γ) := Real.sq_sqrt (hV γ)
    dsimp [quadEnsembleM, symmRademacherMatrix]
    split_ifs with h
    · exact (integral_comp_of_measurePreserving_bool (heval ⟨(i, j), h⟩)
        (fun b ↦ (rademacherSign (Real.sqrt (V (σ γ))) b) ^ 2)).trans
        ((integral_rademacherSign_sq_uniformBool _).trans hsq)
    · exact (integral_comp_of_measurePreserving_bool (heval ⟨(j, i), le_of_not_ge h⟩)
        (fun b ↦ (rademacherSign (Real.sqrt (V (σ γ))) b) ^ 2)).trans
        ((integral_rademacherSign_sq_uniformBool _).trans hsq)

theorem quadEnsembleZ₀_isMeanZeroVarResidual {D B r P : ℕ} (hBD : B ≤ D)
    (Vz : ℝ) (hVz : 0 ≤ Vz) :
    IsMeanZeroVarResidual Vz (quadEnsembleMeasure D B r P) (quadEnsembleZ₀ Vz) := by
  have hprob_all : IsProbabilityMeasure (quadEnsembleMeasure D B r P) :=
    quadEnsembleMeasure_isProbabilityMeasure hBD
  have hprob_bool : IsProbabilityMeasure uniformBoolMeasure :=
    uniformBoolMeasure_isProbabilityMeasure
  have hmpZ := measurePreserving_z_quad (B := B) (r := r) (P := P) hBD
  have hmeas : ∀ β : Fin D, Measurable fun ω : QuadSampleSpace D r P ↦ quadEnsembleZ₀ Vz ω β :=
    fun β ↦ (measurable_of_countable (rademacherSign (Real.sqrt Vz))).comp
      ((measurable_pi_apply β).comp hmpZ.measurable)
  rw [isMeanZeroVarResidual_iff]
  refine ⟨hmeas, ?_, ?_, ?_, ?_⟩
  · intro β
    refine MemLp.of_bound (hmeas β).aestronglyMeasurable |Real.sqrt Vz|
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [quadEnsembleZ₀]
    cases (ω.2.2 β) <;> simp [abs_neg]
  · have hi : iIndepFun (fun β (x : Fin D → Bool) ↦ rademacherSign (Real.sqrt Vz) (x β))
        (Measure.pi fun _ : Fin D ↦ uniformBoolMeasure) :=
      iIndepFun_pi fun _ ↦ (measurable_of_countable (rademacherSign (Real.sqrt Vz))).aemeasurable
    exact iIndepFun_of_measurePreserving hmpZ
      (fun β ↦ (measurable_of_countable (rademacherSign (Real.sqrt Vz))).comp
        (measurable_pi_apply β)) hi
  · intro β
    have heval := (measurePreserving_eval (fun _ : Fin D ↦ uniformBoolMeasure) β).comp hmpZ
    exact (integral_comp_of_measurePreserving_bool heval
      (rademacherSign (Real.sqrt Vz))).trans (integral_rademacherSign_uniformBool _)
  · intro β
    have heval := (measurePreserving_eval (fun _ : Fin D ↦ uniformBoolMeasure) β).comp hmpZ
    exact (integral_comp_of_measurePreserving_bool heval
      (fun b ↦ (rademacherSign (Real.sqrt Vz) b) ^ 2)).trans
      ((integral_rademacherSign_sq_uniformBool _).trans (Real.sq_sqrt hVz))

private lemma measurable_quadEnsemblePseq {D B : ℕ} (hBD : B ≤ D) :
    Measurable (fun (x : ℕ → Finset (Fin D)) t ↦ uniformMinibatchPseq D B t x) :=
  measurable_pi_iff.mpr fun t ↦
    isUniformMinibatchSeq_measurable (uniformMinibatchPseq_isUniformMinibatchSeq hBD) t

private lemma measurable_quadEnsembleM_fun {r P : ℕ} (σ : Fin r → ℝ) (V : ℝ → ℝ) :
    Measurable (fun (y : Fin r → {q : Fin P × Fin P // q.1 ≤ q.2} → Bool) γ ↦
      symmRademacherMatrix (Real.sqrt (V (σ γ))) (y γ)) := by
  refine measurable_pi_iff.mpr fun γ ↦ ?_
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  dsimp [symmRademacherMatrix]
  split_ifs <;>
    exact (measurable_of_countable (rademacherSign (Real.sqrt (V (σ γ))))).comp
      ((measurable_pi_apply _).comp (measurable_pi_apply γ))

private lemma measurable_quadEnsembleZ₀_fun {D : ℕ} (Vz : ℝ) :
    Measurable (fun (z : Fin D → Bool) β ↦ rademacherSign (Real.sqrt Vz) (z β)) := by
  refine measurable_pi_iff.mpr fun β ↦ ?_
  exact (measurable_of_countable (rademacherSign (Real.sqrt Vz))).comp (measurable_pi_apply β)

theorem quadEnsemble_indep_Pseq_pair_M_z₀ {D B r P : ℕ} (hBD : B ≤ D)
    (σ : Fin r → ℝ) (V : ℝ → ℝ) (Vz : ℝ) :
    IndepFun
      (fun ω t ↦ quadEnsemblePseq D B r P t ω)
      (fun ω ↦ (fun γ ↦ quadEnsembleM σ V γ ω, quadEnsembleZ₀ Vz ω))
      (quadEnsembleMeasure D B r P) := by
  have : IsProbabilityMeasure (uniformMinibatchMeasure D B) :=
    uniformMinibatchMeasure_isProbabilityMeasure hBD
  have : IsProbabilityMeasure uniformBoolMeasure := uniformBoolMeasure_isProbabilityMeasure
  rw [quadEnsembleMeasure_def]
  exact indepFun_prod (measurable_quadEnsemblePseq hBD)
    ((measurable_quadEnsembleM_fun σ V).prodMap (measurable_quadEnsembleZ₀_fun Vz))

theorem quadEnsemble_indep_Pseq_M {D B r P : ℕ} (hBD : B ≤ D)
    (σ : Fin r → ℝ) (V : ℝ → ℝ) :
    IndepFun
      (fun ω t ↦ quadEnsemblePseq D B r P t ω)
      (fun ω γ ↦ quadEnsembleM σ V γ ω)
      (quadEnsembleMeasure D B r P) := by
  exact (quadEnsemble_indep_Pseq_pair_M_z₀ hBD σ V 0).comp measurable_id measurable_fst

theorem quadEnsemble_indep_Pseq_z₀ {D B r P : ℕ} (hBD : B ≤ D) (Vz : ℝ) :
    IndepFun
      (fun ω t ↦ quadEnsemblePseq D B r P t ω)
      (quadEnsembleZ₀ Vz (r := r) (P := P))
      (quadEnsembleMeasure D B r P) := by
  exact (quadEnsemble_indep_Pseq_pair_M_z₀ hBD (fun _ ↦ 0) (fun _ ↦ 0) Vz).comp
    measurable_id measurable_snd

theorem quadEnsemble_indep_M_z₀ {D B r P : ℕ} (hBD : B ≤ D)
    (σ : Fin r → ℝ) (V : ℝ → ℝ) (Vz : ℝ) :
    IndepFun
      (fun ω γ ↦ quadEnsembleM σ V γ ω)
      (quadEnsembleZ₀ Vz (D := D) (r := r) (P := P))
      (quadEnsembleMeasure D B r P) := by
  have : IsProbabilityMeasure (uniformMinibatchMeasure D B) :=
    uniformMinibatchMeasure_isProbabilityMeasure hBD
  have : IsProbabilityMeasure uniformBoolMeasure := uniformBoolMeasure_isProbabilityMeasure
  rw [quadEnsembleMeasure_def]
  have hind := indepFun_prod (measurable_quadEnsembleM_fun σ V) (measurable_quadEnsembleZ₀_fun Vz)
    (μ := Measure.pi fun _ : Fin r ↦
      Measure.pi fun _ : {q : Fin P × Fin P // q.1 ≤ q.2} ↦ uniformBoolMeasure)
    (ν := Measure.pi fun _ : Fin D ↦ uniformBoolMeasure)
  let μ₁ : Measure (ℕ → Finset (Fin D)) := uniformMinibatchMeasure D B
  let μ₂ : Measure ((Fin r → {q : Fin P × Fin P // q.1 ≤ q.2} → Bool) × (Fin D → Bool)) :=
    (Measure.pi fun _ : Fin r ↦
        Measure.pi fun _ : {q : Fin P × Fin P // q.1 ≤ q.2} ↦ uniformBoolMeasure).prod
      (Measure.pi fun _ : Fin D ↦ uniformBoolMeasure)
  have hsnd : MeasurePreserving (Prod.snd : QuadSampleSpace D r P → _) (μ₁.prod μ₂) μ₂ :=
    measurePreserving_snd
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro s t hs ht
  have hs' :
      MeasurableSet
        ((fun p : (Fin r → {q : Fin P × Fin P // q.1 ≤ q.2} → Bool) × (Fin D → Bool) ↦
            fun γ ↦ symmRademacherMatrix (Real.sqrt (V (σ γ))) (p.1 γ)) ⁻¹' s) :=
    ((measurable_quadEnsembleM_fun σ V).comp measurable_fst) hs
  have ht' :
      MeasurableSet
        ((fun p : (Fin r → {q : Fin P × Fin P // q.1 ≤ q.2} → Bool) × (Fin D → Bool) ↦
            fun β ↦ rademacherSign (Real.sqrt Vz) (p.2 β)) ⁻¹' t) :=
    ((measurable_quadEnsembleZ₀_fun Vz).comp measurable_snd) ht
  have h1 :
      (fun ω : QuadSampleSpace D r P ↦ fun γ ↦ quadEnsembleM σ V γ ω) ⁻¹' s ∩
        quadEnsembleZ₀ Vz ⁻¹' t =
        Prod.snd ⁻¹'
          ((fun p : (Fin r → {q : Fin P × Fin P // q.1 ≤ q.2} → Bool) × (Fin D → Bool) ↦
              fun γ ↦ symmRademacherMatrix (Real.sqrt (V (σ γ))) (p.1 γ)) ⁻¹' s ∩
            (fun p β ↦ rademacherSign (Real.sqrt Vz) (p.2 β)) ⁻¹' t) := by
    ext ω; rfl
  have h2 :
      (fun ω : QuadSampleSpace D r P ↦ fun γ ↦ quadEnsembleM σ V γ ω) ⁻¹' s =
        Prod.snd ⁻¹'
          ((fun p : (Fin r → {q : Fin P × Fin P // q.1 ≤ q.2} → Bool) × (Fin D → Bool) ↦
              fun γ ↦ symmRademacherMatrix (Real.sqrt (V (σ γ))) (p.1 γ)) ⁻¹' s) := rfl
  have h3 :
      quadEnsembleZ₀ Vz ⁻¹' t =
        Prod.snd ⁻¹'
          ((fun p : (Fin r → {q : Fin P × Fin P // q.1 ≤ q.2} → Bool) × (Fin D → Bool) ↦
              fun β ↦ rademacherSign (Real.sqrt Vz) (p.2 β)) ⁻¹' t) := rfl
  rw [h1, h2, h3, hsnd.measure_preimage (hs'.inter ht').nullMeasurableSet,
    hsnd.measure_preimage hs'.nullMeasurableSet, hsnd.measure_preimage ht'.nullMeasurableSet]
  exact hind s t hs ht

/-- Diagonal singular-value matrix on `Fin D × Fin P` embedding `σ : Fin r → ℝ`. -/
def diagSingularMatrix {D P r : ℕ} (σ : Fin r → ℝ) : Matrix (Fin D) (Fin P) ℝ :=
  Matrix.of fun i j ↦
    if h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r then σ ⟨i, h.2⟩ else 0

/-- Standard basis singular triple witness when `r ≤ min D P`. -/
theorem diagSingularMatrix_isSingularTripleFamily {D P r : ℕ} (hr : r ≤ min D P)
    (σ : Fin r → ℝ) :
    IsSingularTripleFamily (diagSingularMatrix (D := D) (P := P) σ)
      (fun γ ↦ Pi.single ⟨γ.1, lt_of_lt_of_le γ.2 (le_trans hr (min_le_left _ _))⟩ 1)
      (fun γ ↦ Pi.single ⟨γ.1, lt_of_lt_of_le γ.2 (le_trans hr (min_le_right _ _))⟩ 1)
      σ := by
  have hrD : r ≤ D := le_trans hr (min_le_left _ _)
  have hrP : r ≤ P := le_trans hr (min_le_right _ _)
  rw [isSingularTripleFamily_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ₁ γ₂
    rw [dotProduct_single_one, Pi.single_apply]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (Fin.ext (congrArg (Fin.val (n := D)) h1).symm : γ₁ = γ₂) h2
    · subst h3; exact absurd rfl h1
    · rfl
  · intro γ₁ γ₂
    rw [dotProduct_single_one, Pi.single_apply]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (Fin.ext (congrArg (Fin.val (n := P)) h1).symm : γ₁ = γ₂) h2
    · subst h3; exact absurd rfl h1
    · rfl
  · intro γ
    ext i
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul, diagSingularMatrix, Matrix.of_apply]
    split_ifs with h1 h2 h3
    · rw [mul_one]; exact congrArg σ (Fin.ext h1.1)
    · exact absurd (Fin.ext h1.1 : i = ⟨γ.1, lt_of_lt_of_le γ.2 hrD⟩) h2
    · subst h3; exact absurd ⟨rfl, γ.2⟩ h1
    · simp
  · intro γ
    ext j
    rw [Matrix.mulVec_transpose, Matrix.single_vecMul]
    simp only [Matrix.row_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, one_mul,
      diagSingularMatrix, Matrix.of_apply]
    split_ifs with h1 h2 h3
    · simp
    · exact absurd (Fin.ext h1.1.symm : j = ⟨γ.1, lt_of_lt_of_le γ.2 hrP⟩) h2
    · subst h3; exact absurd ⟨rfl, γ.2⟩ h1
    · simp

/-- Joint non-vacuity witness showing all hypotheses of Theorem 3.1 are simultaneously
satisfiable for any `B ≤ D`, `r ≤ min D P`, `σ`, `∀ γ, 0 ≤ V (σ γ)`, and `0 ≤ Vz`. -/
theorem exists_quadModel_joint_witness {D B r P : ℕ} (hBD : B ≤ D) (hr : r ≤ min D P)
    (σ : Fin r → ℝ) (V : ℝ → ℝ) (hV : ∀ γ, 0 ≤ V (σ γ)) (Vz : ℝ) (hVz : 0 ≤ Vz) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (J₀ : Matrix (Fin D) (Fin P) ℝ) (w : Fin r → Fin D → ℝ) (v : Fin r → Fin P → ℝ)
      (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ)
      (M : Fin r → Ω → Matrix (Fin P) (Fin P) ℝ) (z₀ : Ω → Fin D → ℝ),
      IsProbabilityMeasure μ ∧
      IsSingularTripleFamily J₀ w v σ ∧
      IsUniformMinibatchSeq B μ Pseq ∧
      IsSymmetricCurvatureEnsemble σ V μ M ∧
      IsMeanZeroVarResidual Vz μ z₀ ∧
      IndepFun (fun ω t ↦ Pseq t ω) (fun ω ↦ (fun γ ↦ M γ ω, z₀ ω)) μ ∧
      IndepFun (fun ω γ ↦ M γ ω) z₀ μ :=
  ⟨QuadSampleSpace D r P, inferInstance, quadEnsembleMeasure D B r P,
    diagSingularMatrix σ,
    fun γ ↦ Pi.single ⟨γ.1, lt_of_lt_of_le γ.2 (le_trans hr (min_le_left _ _))⟩ 1,
    fun γ ↦ Pi.single ⟨γ.1, lt_of_lt_of_le γ.2 (le_trans hr (min_le_right _ _))⟩ 1,
    quadEnsemblePseq D B r P, quadEnsembleM σ V, quadEnsembleZ₀ Vz,
    quadEnsembleMeasure_isProbabilityMeasure hBD,
    diagSingularMatrix_isSingularTripleFamily hr σ,
    quadEnsemblePseq_isUniformMinibatchSeq hBD,
    quadEnsembleM_isSymmetricCurvatureEnsemble hBD σ V hV,
    quadEnsembleZ₀_isMeanZeroVarResidual hBD Vz hVz,
    quadEnsemble_indep_Pseq_pair_M_z₀ hBD σ V Vz,
    quadEnsemble_indep_M_z₀ hBD σ V Vz⟩

end ConcreteProbabilitySpace

end Papers.arxiv_2404_19261
