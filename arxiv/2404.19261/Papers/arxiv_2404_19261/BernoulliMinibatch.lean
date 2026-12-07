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

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2404_19261.Defs
public import Papers.arxiv_2404_19261.MinibatchMoments
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration

/-!
# Independent-Coordinate Bernoulli Minibatch Sampling and Moments

Defines `IsBernoulliMinibatchSeq` for i.i.d. diagonal projection sequences whose diagonal entries
are mutually independent $\mathrm{Bernoulli}(\beta)$ indicators across coordinates at each step,
proves its exact first- and second-order matrix moment identities ($\mathbb{E}[\mathbf{P}_t] =
\beta\mathbf{I}$ and $\mathbb{E}[\mathbf{P}_t\mathbf{M}\mathbf{P}_t] = \beta^2\mathbf{M} +
\beta(1-\beta)\mathrm{diag}(\mathbf{M})$) used in Appendices A.6–A.7 of Agarwala–Pennington
(`arXiv:2404.19261v2`, `sgd_eos.tex:1826, 1928-1929`), and constructs a canonical product
probability space `bernoulliMinibatchMeasure` realizing `IsBernoulliMinibatchSeq` for all
$\beta \in [0, 1]$ (in particular $\beta = B / D$ for all $B \le D$ with $1 \le D$).
-/

public section

namespace Papers.arxiv_2404_19261

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped BigOperators unitInterval

/-- Predicate asserting that `P : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ` is an i.i.d. sequence of
diagonal projection matrices whose coordinate inclusion indicators `fun ω ↦ decide (i ∈ S t ω)`
are mutually independent `Bernoulli(β)` across coordinates `i : Fin D` at each step `t`. -/
@[expose] def IsBernoulliMinibatchSeq {D : ℕ} (β : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∃ S : ℕ → Ω → Finset (Fin D),
    (∀ t ω, P t ω = minibatchDiagMatrix (S t ω)) ∧
    (∀ t, Measurable (S t)) ∧
    iIndepFun S μ ∧
    (∀ t, iIndepFun (fun (i : Fin D) (ω : Ω) ↦ decide (i ∈ S t ω)) μ) ∧
    (∀ t (i : Fin D), μ.real {ω | i ∈ S t ω} = β)

theorem isBernoulliMinibatchSeq_iff {D : ℕ} (β : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) :
    IsBernoulliMinibatchSeq β μ P ↔
      ∃ S : ℕ → Ω → Finset (Fin D),
        (∀ t ω, P t ω = minibatchDiagMatrix (S t ω)) ∧
        (∀ t, Measurable (S t)) ∧
        iIndepFun S μ ∧
        (∀ t, iIndepFun (fun (i : Fin D) (ω : Ω) ↦ decide (i ∈ S t ω)) μ) ∧
        (∀ t (i : Fin D), μ.real {ω | i ∈ S t ω} = β) := by rfl

section BernoulliMinibatchProps

variable {D : ℕ} {β : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {P : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}

theorem isBernoulliMinibatchSeq_isProbabilityMeasure (hP : IsBernoulliMinibatchSeq β μ P) :
    IsProbabilityMeasure μ := by
  rcases hP with ⟨_, _, _, hindep, _⟩
  exact hindep.isProbabilityMeasure

private lemma isBernoulliMinibatchSeq_entry_mem_Icc (hP : IsBernoulliMinibatchSeq β μ P)
    (t : ℕ) (ω : Ω) (i j : Fin D) : P t ω i j ∈ Set.Icc 0 1 := by
  rcases hP with ⟨S, hPS, _⟩
  rw [hPS t ω]; by_cases hij : i = j
  · subst hij; rw [minibatchDiagMatrix_apply_same]; split_ifs <;> simp
  · rw [minibatchDiagMatrix_apply_of_ne _ hij]; simp

theorem isBernoulliMinibatchSeq_entry_norm_le_one (hP : IsBernoulliMinibatchSeq β μ P)
    (t : ℕ) (ω : Ω) (i j : Fin D) : ‖P t ω i j‖ ≤ 1 := by
  have hmem := isBernoulliMinibatchSeq_entry_mem_Icc hP t ω i j
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
  exact hmem.2

theorem isBernoulliMinibatchSeq_measurable_entry (hP : IsBernoulliMinibatchSeq β μ P)
    (t : ℕ) (i j : Fin D) : Measurable fun ω ↦ P t ω i j := by
  rcases hP with ⟨S, hPS, hS_meas, _⟩
  have hfun : (fun ω ↦ P t ω i j) = (fun A : Finset (Fin D) ↦ minibatchDiagMatrix A i j) ∘ S t :=
    funext fun ω ↦ congrFun (congrFun (hPS t ω) i) j
  rw [hfun]; exact (measurable_of_countable _).comp (hS_meas t)

theorem isBernoulliMinibatchSeq_integral_entry (hP : IsBernoulliMinibatchSeq β μ P)
    (t : ℕ) (i j : Fin D) : ∫ ω, P t ω i j ∂μ = if i = j then β else 0 := by
  have hprob := isBernoulliMinibatchSeq_isProbabilityMeasure hP
  rcases hP with ⟨S, hPS, hS_meas, _, _, hprob_mem⟩
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hfun : (fun ω ↦ P t ω i i) = Set.indicator {ω | i ∈ S t ω} (fun _ ↦ (1 : ℝ)) := by
      ext ω
      rw [hPS t ω, minibatchDiagMatrix_apply_same]
      by_cases hi : i ∈ S t ω <;> simp [hi]
    have hm : MeasurableSet {ω | i ∈ S t ω} :=
      (hS_meas t) (Set.to_countable {A : Finset (Fin D) | i ∈ A}).measurableSet
    rw [hfun, integral_indicator_const 1 hm, smul_eq_mul, mul_one]
    exact hprob_mem t i
  · simp only [hij, ↓reduceIte]
    have hfun : (fun ω ↦ P t ω i j) = fun _ ↦ (0 : ℝ) := funext fun ω ↦ by
      rw [hPS t ω, minibatchDiagMatrix_apply_of_ne _ hij]
    simp [hfun]

theorem isBernoulliMinibatchSeq_integral_pair_diag_entry (hP : IsBernoulliMinibatchSeq β μ P)
    (t : ℕ) (i j : Fin D) :
    ∫ ω, P t ω i i * P t ω j j ∂μ = if i = j then β else β ^ 2 := by
  have hprob := isBernoulliMinibatchSeq_isProbabilityMeasure hP
  rcases hP with ⟨S, hPS, hS_meas, hS_indep, hCoord, hprob_mem⟩
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hfun : (fun ω ↦ P t ω i i * P t ω i i) = fun ω ↦ P t ω i i := funext fun ω ↦ by
      rw [hPS t ω, minibatchDiagMatrix_apply_same]
      split_ifs <;> simp
    rw [hfun]
    simpa using isBernoulliMinibatchSeq_integral_entry
      ⟨S, hPS, hS_meas, hS_indep, hCoord, hprob_mem⟩ t i i
  · simp only [hij, ↓reduceIte]
    have hInd_dec : IndepFun (fun ω ↦ decide (i ∈ S t ω)) (fun ω ↦ decide (j ∈ S t ω)) μ :=
      (hCoord t).indepFun hij
    let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hInd_entry : IndepFun (fun ω ↦ P t ω i i) (fun ω ↦ P t ω j j) μ := by
      have hi : (fun ω ↦ P t ω i i) = φ ∘ fun ω ↦ decide (i ∈ S t ω) := funext fun ω ↦ by
        rw [hPS t ω, minibatchDiagMatrix_apply_same]; simp [φ]
      have hj : (fun ω ↦ P t ω j j) = φ ∘ fun ω ↦ decide (j ∈ S t ω) := funext fun ω ↦ by
        rw [hPS t ω, minibatchDiagMatrix_apply_same]; simp [φ]
      rw [hi, hj]
      exact hInd_dec.comp (measurable_of_countable φ) (measurable_of_countable φ)
    have hP_full : IsBernoulliMinibatchSeq β μ P := ⟨S, hPS, hS_meas, hS_indep, hCoord, hprob_mem⟩
    rw [hInd_entry.integral_fun_mul_eq_mul_integral
      (isBernoulliMinibatchSeq_measurable_entry hP_full t i i).aestronglyMeasurable
      (isBernoulliMinibatchSeq_measurable_entry hP_full t j j).aestronglyMeasurable,
      isBernoulliMinibatchSeq_integral_entry hP_full t i i,
      isBernoulliMinibatchSeq_integral_entry hP_full t j j]
    simp [sq]

theorem isBernoulliMinibatchSeq_integrable_mul_entry (hP : IsBernoulliMinibatchSeq β μ P)
    (t : ℕ) {M : Ω → Matrix (Fin D) (Fin D) ℝ}
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) (i j : Fin D) :
    Integrable (fun ω ↦ (P t ω * M ω) i j) μ := by
  have hP' := hP
  rcases hP with ⟨S, hPS, _⟩
  have hfun : ∀ ω, (P t ω * M ω) i j = P t ω i i * M ω i j := fun ω ↦ by
    rw [hPS t ω, minibatchDiagMatrix_mul_apply]
  simp_rw [hfun]
  exact (hM i j).bdd_mul (isBernoulliMinibatchSeq_measurable_entry hP' t i i).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ isBernoulliMinibatchSeq_entry_norm_le_one hP' t ω i i)

theorem isBernoulliMinibatchSeq_integrable_mul_mul_entry (hP : IsBernoulliMinibatchSeq β μ P)
    (t s : ℕ) {M : Ω → Matrix (Fin D) (Fin D) ℝ}
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) (i j : Fin D) :
    Integrable (fun ω ↦ (P t ω * M ω * P s ω) i j) μ := by
  have hP' := hP
  rcases hP with ⟨S, hPS, _⟩
  have hfun : ∀ ω, (P t ω * M ω * P s ω) i j = (P t ω i i * P s ω j j) * M ω i j := fun ω ↦ by
    rw [hPS t ω, hPS s ω, minibatchDiagMatrix_mul_mul_apply]; ring
  simp_rw [hfun]
  refine (hM i j).bdd_mul (c := 1)
    ((isBernoulliMinibatchSeq_measurable_entry hP' t i i).mul
      (isBernoulliMinibatchSeq_measurable_entry hP' s j j)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul]
  simpa using mul_le_mul (isBernoulliMinibatchSeq_entry_norm_le_one hP' t ω i i)
    (isBernoulliMinibatchSeq_entry_norm_le_one hP' s ω j j) (norm_nonneg _) zero_le_one

theorem isBernoulliMinibatchSeq_integral_mul_of_indep (hP : IsBernoulliMinibatchSeq β μ P)
    (t : ℕ) {M : Ω → Matrix (Fin D) (Fin D) ℝ}
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ M ω i j) μ)
    (hInd : IndepFun (P t) M μ) (i j : Fin D) :
    ∫ ω, (P t ω * M ω) i j ∂μ = β * ∫ ω, M ω i j ∂μ := by
  have hP' := hP
  rcases hP with ⟨S, hPS, _⟩
  have hfun : ∀ ω, (P t ω * M ω) i j = P t ω i i * M ω i j := fun ω ↦ by
    rw [hPS t ω, minibatchDiagMatrix_mul_apply]
  simp_rw [hfun]
  have hInd' : IndepFun (fun ω ↦ P t ω i i) (fun ω ↦ M ω i j) μ :=
    hInd.comp (Matrix.measurable_apply (i := i) (j := i))
      (Matrix.measurable_apply (i := i) (j := j))
  rw [hInd'.integral_fun_mul_eq_mul_integral
    (isBernoulliMinibatchSeq_measurable_entry hP' t i i).aestronglyMeasurable (hM_meas i j)]
  simp [isBernoulliMinibatchSeq_integral_entry hP' t i i]

theorem isBernoulliMinibatchSeq_integral_mul_self_entry_of_indep
    (hP : IsBernoulliMinibatchSeq β μ P) (t : ℕ) {M : Ω → Matrix (Fin D) (Fin D) ℝ}
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ M ω i j) μ)
    (hInd : IndepFun (P t) M μ) (i j : Fin D) :
    ∫ ω, (P t ω * M ω * P t ω) i j ∂μ =
      (β * β) * (∫ ω, M ω i j ∂μ) +
        (β * (1 - β)) * diagPart (Matrix.of fun a b ↦ ∫ ω, M ω a b ∂μ) i j := by
  have hP' := hP
  rcases hP with ⟨S, hPS, _⟩
  have hfun : ∀ ω, (P t ω * M ω * P t ω) i j = (P t ω i i * P t ω j j) * M ω i j := fun ω ↦ by
    rw [hPS t ω, minibatchDiagMatrix_mul_mul_apply]; ring
  simp_rw [hfun]
  have hInd_pair : IndepFun (fun ω ↦ P t ω i i * P t ω j j) (fun ω ↦ M ω i j) μ :=
    hInd.comp ((Matrix.measurable_apply (i := i) (j := i)).mul
      (Matrix.measurable_apply (i := j) (j := j))) (Matrix.measurable_apply (i := i) (j := j))
  rw [hInd_pair.integral_fun_mul_eq_mul_integral
      ((isBernoulliMinibatchSeq_measurable_entry hP' t i i).mul
        (isBernoulliMinibatchSeq_measurable_entry hP' t j j)).aestronglyMeasurable
      (hM_meas i j),
    isBernoulliMinibatchSeq_integral_pair_diag_entry hP' t i j, diagPart_def]
  by_cases hij : i = j
  · subst hij
    simp; ring
  · simp [hij, sq]

theorem isBernoulliMinibatchSeq_integral_mul_self_of_indep (hP : IsBernoulliMinibatchSeq β μ P)
    (t : ℕ) {M : Ω → Matrix (Fin D) (Fin D) ℝ}
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ M ω i j) μ)
    (hInd : IndepFun (P t) M μ) :
    (Matrix.of fun i j ↦ ∫ ω, (P t ω * M ω * P t ω) i j ∂μ) =
      (β * β) • (Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ) +
        (β * (1 - β)) • diagPart (Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ) := by
  ext i j
  simp [isBernoulliMinibatchSeq_integral_mul_self_entry_of_indep hP t hM_meas hInd]

end BernoulliMinibatchProps

/-! ### Canonical Bernoulli minibatch probability space construction -/

/-- Canonical infinite product probability measure for i.i.d. coordinate-wise `Bernoulli(β)`
minibatch projection matrices on `ℕ → Fin D → Bool`. -/
@[expose] noncomputable def bernoulliMinibatchMeasure (D : ℕ) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) : Measure (ℕ → Fin D → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦
    Measure.infinitePi fun _ : Fin D ↦ bernoulliMeasure true false ⟨β, hβ0, hβ1⟩

theorem bernoulliMinibatchMeasure_def (D : ℕ) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    bernoulliMinibatchMeasure D β hβ0 hβ1 =
      Measure.infinitePi fun _ : ℕ ↦
        Measure.infinitePi fun _ : Fin D ↦ bernoulliMeasure true false ⟨β, hβ0, hβ1⟩ := rfl

theorem bernoulliMinibatchMeasure_isProbabilityMeasure (D : ℕ) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) : IsProbabilityMeasure (bernoulliMinibatchMeasure D β hβ0 hβ1) := by
  rw [bernoulliMinibatchMeasure_def]
  infer_instance

/-- Coordinate subset `S_t(ω) = {i : Fin D | ω t i = true}`. -/
@[expose] def bernoulliMinibatchBatchSeq (D : ℕ) (t : ℕ) (ω : ℕ → Fin D → Bool) :
    Finset (Fin D) :=
  Finset.univ.filter fun i : Fin D ↦ ω t i = true

/-- Canonical diagonal projection matrix sequence on
`(ℕ → Fin D → Bool, bernoulliMinibatchMeasure D β hβ0 hβ1)`. -/
@[expose] def bernoulliMinibatchPseq (D : ℕ) (t : ℕ) (ω : ℕ → Fin D → Bool) :
    Matrix (Fin D) (Fin D) ℝ :=
  minibatchDiagMatrix (bernoulliMinibatchBatchSeq D t ω)

@[simp]
theorem bernoulliMinibatchPseq_apply (D : ℕ) (t : ℕ) (ω : ℕ → Fin D → Bool) :
    bernoulliMinibatchPseq D t ω = minibatchDiagMatrix (bernoulliMinibatchBatchSeq D t ω) := rfl

/-- For every `β ∈ [0, 1]`, `bernoulliMinibatchPseq D` satisfies `IsBernoulliMinibatchSeq β` under
`bernoulliMinibatchMeasure D β hβ0 hβ1`. -/
theorem bernoulliMinibatchPseq_isBernoulliMinibatchSeq (D : ℕ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    IsBernoulliMinibatchSeq β (bernoulliMinibatchMeasure D β hβ0 hβ1)
      (bernoulliMinibatchPseq D) := by
  let μstep : Measure (Fin D → Bool) :=
    Measure.infinitePi fun _ : Fin D ↦ bernoulliMeasure true false ⟨β, hβ0, hβ1⟩
  let stepSet : (Fin D → Bool) → Finset (Fin D) :=
    fun f ↦ Finset.univ.filter fun i : Fin D ↦ f i = true
  have hmeas_step : Measurable stepSet := measurable_of_countable _
  refine ⟨bernoulliMinibatchBatchSeq D, fun _ _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro t; exact hmeas_step.comp (measurable_pi_apply t)
  · rw [bernoulliMinibatchMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ ↦ stepSet) (fun _ ↦ hmeas_step)
  · intro t
    have hjoint : iIndepFun
        (fun (p : ℕ × Fin D) (ω : ℕ → Fin D → Bool) ↦ ω p.1 p.2)
        (bernoulliMinibatchMeasure D β hβ0 hβ1) := by
      rw [bernoulliMinibatchMeasure_def]
      exact iIndepFun_uncurry_infinitePi'
        (fun _ _ ↦ bernoulliMeasure true false ⟨β, hβ0, hβ1⟩) (fun _ _ ↦ measurable_id)
    have hpre : iIndepFun (fun (i : Fin D) (ω : ℕ → Fin D → Bool) ↦ ω t i)
        (bernoulliMinibatchMeasure D β hβ0 hβ1) :=
      hjoint.precomp (g := fun i : Fin D ↦ (t, i)) (fun i j h ↦ by simpa using h)
    have heq : (fun (i : Fin D) (ω : ℕ → Fin D → Bool) ↦
        decide (i ∈ bernoulliMinibatchBatchSeq D t ω)) = fun i ω ↦ ω t i := by
      ext i ω; simp [bernoulliMinibatchBatchSeq]
    rwa [heq]
  · intro t i
    have heval_t := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μstep) t
    have heval_i := measurePreserving_eval_infinitePi
      (fun _ : Fin D ↦ bernoulliMeasure true false ⟨β, hβ0, hβ1⟩) i
    have hpre_t : {ω : ℕ → Fin D → Bool | i ∈ bernoulliMinibatchBatchSeq D t ω} =
        (fun ω : ℕ → Fin D → Bool ↦ ω t) ⁻¹' {f : Fin D → Bool | f i = true} := by
      ext ω; simp [bernoulliMinibatchBatchSeq]
    have hpre_i : {f : Fin D → Bool | f i = true} = (fun f : Fin D → Bool ↦ f i) ⁻¹' {true} :=
      rfl
    rw [measureReal_def, bernoulliMinibatchMeasure_def, hpre_t,
      heval_t.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
      hpre_i, heval_i.measure_preimage (measurableSet_singleton true).nullMeasurableSet,
      ← measureReal_def]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem ⟨β, hβ0, hβ1⟩
      (measurableSet_singleton true) rfl (by simp)

/-- Specialization of `bernoulliMinibatchPseq_isBernoulliMinibatchSeq` to `β = batchFraction B D`
for all `B ≤ D` with `1 ≤ D`. -/
theorem bernoulliMinibatchPseq_isBernoulliMinibatchSeq_batchFraction {B D : ℕ} (hB : B ≤ D)
    (hD : 1 ≤ D) :
    IsBernoulliMinibatchSeq (batchFraction B D)
      (bernoulliMinibatchMeasure D (batchFraction B D)
        (by rw [batchFraction_def]; positivity)
        (by rw [batchFraction_def, div_le_one (by exact_mod_cast hD)]; exact_mod_cast hB))
      (bernoulliMinibatchPseq D) :=
  bernoulliMinibatchPseq_isBernoulliMinibatchSeq D _ _

/-! ### Shared generic minibatch linear-step second-moment helper -/

private noncomputable def detMinibatchStepSeq {D : ℕ}
    (step : Matrix (Fin D) (Fin D) ℝ → (Fin D → ℝ) → (Fin D → ℝ)) (z₀ : Fin D → ℝ) :
    (t : ℕ) → (Fin t → Finset (Fin D)) → (Fin D → ℝ)
  | 0, _ => z₀
  | t + 1, seq => step (minibatchDiagMatrix (seq (Fin.last t)))
      (detMinibatchStepSeq step z₀ t fun k : Fin t ↦ seq k.castSucc)

private lemma minibatchStep_measurable_memLp_indep {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    {S : ℕ → Ω → Finset (Fin D)} (hPS : ∀ t ω, Pseq t ω = minibatchDiagMatrix (S t ω))
    (hS_meas : ∀ t, Measurable (S t)) (hS_indep : iIndepFun S μ)
    (step : Matrix (Fin D) (Fin D) ℝ → (Fin D → ℝ) → (Fin D → ℝ))
    (z : ℕ → Ω → (Fin D → ℝ)) (z₀ : Fin D → ℝ)
    (hz0 : ∀ ω, z 0 ω = z₀) (hzs : ∀ t ω, z (t + 1) ω = step (Pseq t ω) (z t ω)) (t : ℕ) :
    Measurable (z t) ∧ (∀ i, MemLp (fun ω ↦ z t ω i) 2 μ) ∧ IndepFun (Pseq t) (z t) μ := by
  have hdet : ∀ k ω, z k ω = detMinibatchStepSeq step z₀ k fun j : Fin k ↦ S j ω := by
    intro k ω; induction k with
    | zero => exact hz0 ω
    | succ k ih =>
      rw [hzs k ω, detMinibatchStepSeq]
      change step (Pseq k ω) (z k ω) = step (minibatchDiagMatrix (S k ω))
        (detMinibatchStepSeq step z₀ k fun j : Fin k ↦ S j ω)
      rw [ih, ← hPS k ω]
  have hmeas : Measurable (z t) := by
    rw [show z t = (detMinibatchStepSeq step z₀ t) ∘ fun ω (k : Fin t) ↦ S k ω from
      funext fun ω ↦ hdet t ω]
    exact (measurable_of_countable _).comp (measurable_pi_iff.mpr fun k ↦ hS_meas k.1)
  have hmem : ∀ i, MemLp (fun ω ↦ z t ω i) 2 μ := fun i ↦ by
    refine MemLp.of_bound hmeas.eval.aestronglyMeasurable
      (∑ seq : Fin t → Finset (Fin D), ‖detMinibatchStepSeq step z₀ t seq i‖)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [hdet t ω]
    exact Finset.single_le_sum (f := fun seq ↦ ‖detMinibatchStepSeq step z₀ t seq i‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)
  have hind : IndepFun (Pseq t) (z t) μ := by
    let φ : (↥({t} : Finset ℕ) → Finset (Fin D)) → Matrix (Fin D) (Fin D) ℝ :=
      fun g ↦ minibatchDiagMatrix (g ⟨t, Finset.mem_singleton_self t⟩)
    let ψ : (↥(Finset.range t) → Finset (Fin D)) → (Fin D → ℝ) :=
      fun g ↦ detMinibatchStepSeq step z₀ t fun k : Fin t ↦ g ⟨k.1, Finset.mem_range.mpr k.2⟩
    have hcomp := (hS_indep.indepFun_finset {t} (Finset.range t) (by simp) hS_meas).comp
      (measurable_of_countable φ) (measurable_of_countable ψ)
    rw [show (φ ∘ fun ω (k : ↥({t} : Finset ℕ)) ↦ S k.1 ω) = Pseq t from
        funext fun ω ↦ (hPS t ω).symm,
      show (ψ ∘ fun ω (k : ↥(Finset.range t)) ↦ S k.1 ω) = z t from
        funext fun ω ↦ (hdet t ω).symm] at hcomp
    exact hcomp
  exact ⟨hmeas, hmem, hind⟩

private lemma vecMulVec_sandwich_stats {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ} (t : ℕ) {z : Ω → Fin D → ℝ}
    (hz : ∀ i, MemLp (fun ω ↦ z ω i) 2 μ) (hInd : IndepFun (Pseq t) z μ)
    (B₁ B₂ : Matrix (Fin D) (Fin D) ℝ) :
    let covt : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j ↦ ∫ ω, z ω i * z ω j ∂μ
    (∀ a b, AEStronglyMeasurable (fun ω ↦ (B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) a b) μ) ∧
    (∀ a b, Integrable (fun ω ↦ (B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) a b) μ) ∧
    IndepFun (Pseq t) (fun ω ↦ B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) μ ∧
    (Matrix.of fun a b ↦ ∫ ω, (B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) a b ∂μ) =
      B₁ * covt * B₂ := by
  intro covt
  have hZ_int : ∀ x y, Integrable (fun ω ↦ z ω x * z ω y) μ :=
    fun x y ↦ (hz x).integrable_mul (hz y)
  have hW_entry : ∀ ω a b, (B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) a b =
      ∑ x, ∑ y, B₁ a x * (z ω x * z ω y) * B₂ y b := fun ω a b ↦ by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hW_meas : ∀ a b,
      AEStronglyMeasurable (fun ω ↦ (B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) a b) μ :=
    fun a b ↦ by
      simp_rw [hW_entry _ a b]
      exact Finset.aestronglyMeasurable_fun_sum _ fun x _ ↦
        Finset.aestronglyMeasurable_fun_sum _ fun y _ ↦
          (((hz x).aestronglyMeasurable.mul (hz y).aestronglyMeasurable).const_mul _).mul_const _
  have hW_int : ∀ a b,
      Integrable (fun ω ↦ (B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) a b) μ := fun a b ↦ by
    simp_rw [hW_entry _ a b]
    exact integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦
      ((hZ_int x y).const_mul _).mul_const _
  have hInd_W : IndepFun (Pseq t) (fun ω ↦ B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) μ := by
    let ψ : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ := fun v ↦ B₁ * Matrix.vecMulVec v v * B₂
    have hψ : Measurable ψ := measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ by
      rw [show (fun v ↦ ψ v a b) = fun v ↦ ∑ x, ∑ y, B₁ a x * (v x * v y) * B₂ y b from by
        ext v; simp only [ψ, Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
        rw [Finset.sum_comm]]
      exact Finset.measurable_sum _ fun x _ ↦ Finset.measurable_sum _ fun y _ ↦
        (((measurable_pi_apply x).mul (measurable_pi_apply y)).const_mul _).mul_const _
    exact hInd.comp measurable_id hψ
  have hEW : (Matrix.of fun a b ↦ ∫ ω, (B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) a b ∂μ) =
      B₁ * covt * B₂ := by
    ext a b; simp_rw [Matrix.of_apply, hW_entry _ a b]
    rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦
      ((hZ_int x y).const_mul _).mul_const _]
    have hx : ∀ x, (∫ ω, ∑ y, B₁ a x * (z ω x * z ω y) * B₂ y b ∂μ) =
        ∑ y, B₁ a x * covt x y * B₂ y b := fun x ↦ by
      rw [integral_finsetSum _ fun y _ ↦ ((hZ_int x y).const_mul _).mul_const _]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [integral_mul_const, integral_const_mul]; rfl
    simp_rw [hx, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact ⟨hW_meas, hW_int, hInd_W, hEW⟩

private lemma integral_matrix_mul_left {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (K : Matrix (Fin D) (Fin D) ℝ) (F : Ω → Matrix (Fin D) (Fin D) ℝ)
    (hF : ∀ a b, Integrable (fun ω ↦ F ω a b) μ) (r s : Fin D) :
    ∫ ω, (K * F ω) r s ∂μ = ∑ a, K r a * ∫ ω, F ω a s ∂μ := by
  rw [show (fun ω ↦ (K * F ω) r s) = fun ω ↦ ∑ a, K r a * F ω a s from
    funext fun ω ↦ Matrix.mul_apply, integral_finsetSum _ fun a _ ↦ (hF a s).const_mul _]
  exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul _ _

private lemma integral_matrix_mul_right {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : Ω → Matrix (Fin D) (Fin D) ℝ) (K : Matrix (Fin D) (Fin D) ℝ)
    (hF : ∀ a b, Integrable (fun ω ↦ F ω a b) μ) (r s : Fin D) :
    ∫ ω, (F ω * K) r s ∂μ = ∑ b, (∫ ω, F ω r b ∂μ) * K b s := by
  rw [show (fun ω ↦ (F ω * K) r s) = fun ω ↦ ∑ b, F ω r b * K b s from
    funext fun ω ↦ Matrix.mul_apply, integral_finsetSum _ fun b _ ↦ (hF r b).mul_const _]
  exact Finset.sum_congr rfl fun b _ ↦ integral_mul_const _ _

private lemma outer_step_diff_linear_update_of_moments {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    {S : ℕ → Ω → Finset (Fin D)} (hPS : ∀ t ω, Pseq t ω = minibatchDiagMatrix (S t ω))
    (hS_meas : ∀ t, Measurable (S t)) (hS_indep : iIndepFun S μ) (β βt : ℝ)
    (hPQ_fn : ∀ t (Q : Ω → Matrix (Fin D) (Fin D) ℝ),
      (∀ i j, AEStronglyMeasurable (fun ω ↦ Q ω i j) μ) → IndepFun (Pseq t) Q μ →
      ∀ i j, ∫ ω, (Pseq t ω * Q ω) i j ∂μ = β * ∫ ω, Q ω i j ∂μ)
    (hPMP_fn : ∀ t (M : Ω → Matrix (Fin D) (Fin D) ℝ),
      (∀ i j, AEStronglyMeasurable (fun ω ↦ M ω i j) μ) → IndepFun (Pseq t) M μ →
      (Matrix.of fun i j ↦ ∫ ω, (Pseq t ω * M ω * Pseq t ω) i j ∂μ) =
        (β * βt) • (Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ) +
          (β * (1 - βt)) • diagPart (Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ))
    (hPQ_int_fn : ∀ t (Q : Ω → Matrix (Fin D) (Fin D) ℝ),
      (∀ i j, Integrable (fun ω ↦ Q ω i j) μ) →
      ∀ i j, Integrable (fun ω ↦ (Pseq t ω * Q ω) i j) μ)
    (hPMP_int_fn : ∀ t (M : Ω → Matrix (Fin D) (Fin D) ℝ),
      (∀ i j, Integrable (fun ω ↦ M ω i j) μ) →
      ∀ i j, Integrable (fun ω ↦ (Pseq t ω * M ω * Pseq t ω) i j) μ)
    (A₀ K H₀ : Matrix (Fin D) (Fin D) ℝ) (hAT : A₀ᵀ = A₀) (hKT : Kᵀ = K) (hHT : H₀ᵀ = H₀)
    (c : ℝ) (z : ℕ → Ω → Fin D → ℝ) (z₀ : Fin D → ℝ) (hz0 : ∀ ω, z 0 ω = z₀)
    (hzs : ∀ t ω, z (t + 1) ω = A₀ *ᵥ z t ω - c • (K *ᵥ (Pseq t ω *ᵥ (H₀ *ᵥ z t ω))))
    (t : ℕ) :
    let covt : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j ↦ ∫ ω, z t ω i * z t ω j ∂μ
    (Matrix.of fun i j ↦ ∫ ω, (z (t + 1) ω i * z (t + 1) ω j - z t ω i * z t ω j) ∂μ) =
      A₀ * covt * A₀ - (c * β) • (K * H₀ * covt * A₀ + A₀ * covt * H₀ * K) +
        (c ^ 2 * β * βt) • (K * H₀ * covt * H₀ * K) +
        (c ^ 2 * β * (1 - βt)) • (K * diagPart (H₀ * covt * H₀) * K) - covt := by
  intro covt
  let step := fun (Pm : Matrix (Fin D) (Fin D) ℝ) (zv : Fin D → ℝ) ↦
    A₀ *ᵥ zv - c • (K *ᵥ (Pm *ᵥ (H₀ *ᵥ zv)))
  have hinfo := minibatchStep_measurable_memLp_indep hPS hS_meas hS_indep step z z₀ hz0 hzs t
  have hinfo1 :=
    minibatchStep_measurable_memLp_indep hPS hS_meas hS_indep step z z₀ hz0 hzs (t + 1)
  obtain ⟨_, hA_int, _, hEA⟩ := vecMulVec_sandwich_stats t hinfo.2.1 hinfo.2.2 A₀ A₀
  obtain ⟨hQ_meas, hQ_int, hInd_Q, hEQ⟩ := vecMulVec_sandwich_stats t hinfo.2.1 hinfo.2.2 H₀ A₀
  obtain ⟨hM_meas, hM_int, hInd_M, hEM⟩ := vecMulVec_sandwich_stats t hinfo.2.1 hinfo.2.2 H₀ H₀
  let Q := fun ω ↦ H₀ * Matrix.vecMulVec (z t ω) (z t ω) * A₀
  let M := fun ω ↦ H₀ * Matrix.vecMulVec (z t ω) (z t ω) * H₀
  have hPQ := hPQ_fn t Q hQ_meas hInd_Q
  have hPMP := hPMP_fn t M hM_meas hInd_M
  have hPQ_int : ∀ a b, Integrable (fun ω ↦ (Pseq t ω * Q ω) a b) μ := hPQ_int_fn t Q hQ_int
  have hPMP_int : ∀ a b, Integrable (fun ω ↦ (Pseq t ω * M ω * Pseq t ω) a b) μ :=
    hPMP_int_fn t M hM_int
  have hKPQ_int : ∀ r s, Integrable (fun ω ↦ (K * (Pseq t ω * Q ω)) r s) μ := fun r s ↦ by
    simp only [Matrix.mul_apply]; exact integrable_finsetSum _ fun a _ ↦ (hPQ_int a s).const_mul _
  have hpseqT : (Pseq t) = fun ω ↦ Pseq t ω := rfl
  have hpT : ∀ ω, (Pseq t ω)ᵀ = Pseq t ω := fun ω ↦ by
    rw [hPS t ω, minibatchDiagMatrix_def, Matrix.diagonal_transpose]
  have h_pt : ∀ ω i j, z (t + 1) ω i * z (t + 1) ω j =
      (A₀ * Matrix.vecMulVec (z t ω) (z t ω) * A₀) i j -
        c * ((K * (Pseq t ω * Q ω)) i j + (K * (Pseq t ω * Q ω)) j i) +
        c ^ 2 * (K * (Pseq t ω * M ω * Pseq t ω) * K) i j := fun ω i j ↦ by
    set zt := z t ω
    have h1 : Matrix.vecMulVec (A₀ *ᵥ zt) (A₀ *ᵥ zt) = A₀ * Matrix.vecMulVec zt zt * A₀ := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hAT]
    have h2 : Matrix.vecMulVec (K *ᵥ (Pseq t ω *ᵥ (H₀ *ᵥ zt))) (A₀ *ᵥ zt) =
        K * (Pseq t ω * Q ω) := by
      dsimp only [Q]; rw [Matrix.mul_assoc H₀, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
        hAT, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec]
    have h3 : Matrix.vecMulVec (K *ᵥ (Pseq t ω *ᵥ (H₀ *ᵥ zt)))
        (K *ᵥ (Pseq t ω *ᵥ (H₀ *ᵥ zt))) = K * (Pseq t ω * M ω * Pseq t ω) * K := by
      symm; dsimp only [M]
      rw [show K * (Pseq t ω * (H₀ * Matrix.vecMulVec zt zt * H₀) * Pseq t ω) * K =
          ((K * Pseq t ω * H₀) * Matrix.vecMulVec zt zt) * (H₀ * Pseq t ω * K) by
        simp only [Matrix.mul_assoc], Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
        ← Matrix.mulVec_transpose, Matrix.transpose_mul, Matrix.transpose_mul, hKT,
        hpT ω, hHT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hu := congrFun (congrFun h1 i) j; have hv := congrFun (congrFun h2 i) j
    have hw := congrFun (congrFun h2 j) i; have hk := congrFun (congrFun h3 i) j
    simp only [Matrix.vecMulVec_apply] at hu hv hw hk
    simp only [hzs t ω, zt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hu - c * (hv + hw) + c ^ 2 * hk
  have e2 : ∀ r s, ∫ ω, (K * (Pseq t ω * Q ω)) r s ∂μ =
      β * (K * H₀ * covt * A₀) r s := fun r s ↦ by
    rw [integral_matrix_mul_left K (fun ω ↦ Pseq t ω * Q ω) hPQ_int r s]
    have ha (a : Fin D) :
        ∫ ω, (Pseq t ω * Q ω) a s ∂μ = β * (H₀ * covt * A₀) a s := by
      have h' := congrFun (congrFun hEQ a) s; simp only [Matrix.of_apply] at h'; rw [hPQ a s, h']
    rw [Finset.sum_congr rfl fun a _ ↦ congrArg (K r a * ·) (ha a)]
    simp_rw [← mul_assoc, mul_comm (K r _), mul_assoc]; rw [← Finset.mul_sum, ← Matrix.mul_apply]
  have e3 : ∀ i j, ∫ ω, (K * (Pseq t ω * M ω * Pseq t ω) * K) i j ∂μ =
      (β * βt) * (K * H₀ * covt * H₀ * K) i j +
        (β * (1 - βt)) * (K * diagPart (H₀ * covt * H₀) * K) i j := fun i j ↦ by
    have hKM_int (a b) : Integrable (fun ω ↦ (K * (Pseq t ω * M ω * Pseq t ω)) a b) μ := by
      simp only [Matrix.mul_apply]
      exact integrable_finsetSum _ fun x _ ↦ (hPMP_int x b).const_mul _
    rw [integral_matrix_mul_right (fun ω ↦ K * (Pseq t ω * M ω * Pseq t ω)) K hKM_int i j]
    have hb : ∀ b, ∫ ω, (K * (Pseq t ω * M ω * Pseq t ω)) i b ∂μ =
        ∑ a, K i a * ((β * βt) * (H₀ * covt * H₀) a b +
          (β * (1 - βt)) * diagPart (H₀ * covt * H₀) a b) := fun b ↦ by
      rw [integral_matrix_mul_left K (fun ω ↦ Pseq t ω * M ω * Pseq t ω) hPMP_int i b]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have h := congrFun (congrFun hPMP a) b
      simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
      rw [h, ← hEM]; rfl
    rw [Finset.sum_congr rfl fun b _ ↦ congrArg (· * K b j) (hb b)]
    rw [show (∑ b, (∑ a, K i a * ((β * βt) * (H₀ * covt * H₀) a b +
          (β * (1 - βt)) * diagPart (H₀ * covt * H₀) a b)) * K b j) =
        (β * βt) * ∑ b, (∑ a, K i a * (H₀ * covt * H₀) a b) * K b j +
          (β * (1 - βt)) * ∑ b, (∑ a, K i a * diagPart (H₀ * covt * H₀) a b) * K b j by
      simp only [mul_add, Finset.sum_add_distrib, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    congr 1; congr 1
    rw [show K * H₀ * covt * H₀ * K = K * (H₀ * covt * H₀) * K by simp only [Matrix.mul_assoc]]
    rfl
  have hT_eq : ∀ i j, (K * H₀ * covt * A₀) j i = (A₀ * covt * H₀ * K) i j := fun i j ↦ by
    have hcovT : covtᵀ = covt := by ext a b; simp [covt, mul_comm]
    simpa [Matrix.mul_assoc, hAT, hKT, hHT, hcovT] using congrFun (congrFun
      (show (K * H₀ * covt * A₀)ᵀ = A₀ * covt * H₀ * K by
        simp [Matrix.mul_assoc, hAT, hKT, hHT, hcovT]) i) j
  have hz_int : ∀ i j, Integrable (fun ω ↦ z t ω i * z t ω j) μ :=
    fun i j ↦ (hinfo.2.1 i).integrable_mul (hinfo.2.1 j)
  have hzn_int : ∀ i j, Integrable (fun ω ↦ z (t + 1) ω i * z (t + 1) ω j) μ :=
    fun i j ↦ (hinfo1.2.1 i).integrable_mul (hinfo1.2.1 j)
  ext i j; rw [Matrix.of_apply, integral_sub (hzn_int i j) (hz_int i j)]
  have i2 : Integrable (fun ω ↦ c * ((K * (Pseq t ω * Q ω)) i j +
      (K * (Pseq t ω * Q ω)) j i)) μ := ((hKPQ_int i j).add (hKPQ_int j i)).const_mul c
  have i3 : Integrable (fun ω ↦ c ^ 2 * (K * (Pseq t ω * M ω * Pseq t ω) * K) i j) μ := by
    simp only [Matrix.mul_apply]
    exact (integrable_finsetSum _ fun b _ ↦ (integrable_finsetSum _ fun a _ ↦
      (hPMP_int a b).const_mul _).mul_const _).const_mul _
  have i12 : Integrable (fun ω ↦ (A₀ * Matrix.vecMulVec (z t ω) (z t ω) * A₀) i j -
      c * ((K * (Pseq t ω * Q ω)) i j + (K * (Pseq t ω * Q ω)) j i)) μ :=
    (hA_int i j).sub i2
  rw [show (∫ ω, z (t + 1) ω i * z (t + 1) ω j ∂μ) = (A₀ * covt * A₀) i j -
      c * (β * (K * H₀ * covt * A₀) i j + β * (A₀ * covt * H₀ * K) i j) + c ^ 2 *
          ((β * βt) * (K * H₀ * covt * H₀ * K) i j +
            (β * (1 - βt)) * (K * diagPart (H₀ * covt * H₀) * K) i j) by
    simp_rw [h_pt]
    rw [integral_add i12 i3, integral_sub (hA_int i j) i2, integral_const_mul,
      integral_const_mul, integral_add (hKPQ_int i j) (hKPQ_int j i), e2 i j, e2 j i, hT_eq i j,
      e3 i j, ← congrFun (congrFun hEA i) j]; rfl]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, covt,
    Matrix.of_apply]; ring

/-- One-step second-moment difference for a general linear minibatch update under uniform
without-replacement sampling (`IsUniformMinibatchSeq`). -/
theorem outer_step_diff_linear_update {D B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (A₀ K H₀ : Matrix (Fin D) (Fin D) ℝ)
    (hAT : A₀ᵀ = A₀) (hKT : Kᵀ = K) (hHT : H₀ᵀ = H₀) (c : ℝ)
    (z : ℕ → Ω → Fin D → ℝ) (z₀ : Fin D → ℝ) (hz0 : ∀ ω, z 0 ω = z₀)
    (hzs : ∀ t ω, z (t + 1) ω = A₀ *ᵥ z t ω - c • (K *ᵥ (Pseq t ω *ᵥ (H₀ *ᵥ z t ω))))
    (t : ℕ) :
    let covt : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j ↦ ∫ ω, z t ω i * z t ω j ∂μ
    (Matrix.of fun i j ↦ ∫ ω, (z (t + 1) ω i * z (t + 1) ω j - z t ω i * z t ω j) ∂μ) =
      A₀ * covt * A₀ - (c * batchFraction B D) • (K * H₀ * covt * A₀ + A₀ * covt * H₀ * K) +
        (c ^ 2 * batchFraction B D * pairBatchFraction B D) • (K * H₀ * covt * H₀ * K) +
        (c ^ 2 * batchFraction B D * (1 - pairBatchFraction B D)) •
          (K * diagPart (H₀ * covt * H₀) * K) - covt := by
  have := isUniformMinibatchSeq_isProbabilityMeasure hP
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _, hS_meas, hS_indep, _⟩
  exact outer_step_diff_linear_update_of_moments hPS hS_meas hS_indep
    (batchFraction B D) (pairBatchFraction B D)
    (fun t Q hQm hQi ↦ integral_minibatchDiagMatrix_mul_of_indep hP t hQm hQi)
    (fun t M hMm hMi ↦ integral_minibatchDiagMatrix_mul_self_of_indep hP t hMm hMi)
    (fun t Q hQi ↦ integrable_minibatchDiagMatrix_mul_entry hP t hQi)
    (fun t M hMi ↦ integrable_minibatchDiagMatrix_mul_mul_entry hP t t hMi)
    A₀ K H₀ hAT hKT hHT c z z₀ hz0 hzs t

/-- One-step second-moment difference for a general linear minibatch update under
independent-coordinate Bernoulli sampling (`IsBernoulliMinibatchSeq`). -/
theorem outer_step_diff_linear_update_bernoulli {D : ℕ} {β : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsBernoulliMinibatchSeq β μ Pseq) (A₀ K H₀ : Matrix (Fin D) (Fin D) ℝ)
    (hAT : A₀ᵀ = A₀) (hKT : Kᵀ = K) (hHT : H₀ᵀ = H₀) (c : ℝ)
    (z : ℕ → Ω → Fin D → ℝ) (z₀ : Fin D → ℝ) (hz0 : ∀ ω, z 0 ω = z₀)
    (hzs : ∀ t ω, z (t + 1) ω = A₀ *ᵥ z t ω - c • (K *ᵥ (Pseq t ω *ᵥ (H₀ *ᵥ z t ω))))
    (t : ℕ) :
    let covt : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j ↦ ∫ ω, z t ω i * z t ω j ∂μ
    (Matrix.of fun i j ↦ ∫ ω, (z (t + 1) ω i * z (t + 1) ω j - z t ω i * z t ω j) ∂μ) =
      A₀ * covt * A₀ - (c * β) • (K * H₀ * covt * A₀ + A₀ * covt * H₀ * K) +
        (c ^ 2 * β * β) • (K * H₀ * covt * H₀ * K) +
        (c ^ 2 * β * (1 - β)) • (K * diagPart (H₀ * covt * H₀) * K) - covt := by
  have := isBernoulliMinibatchSeq_isProbabilityMeasure hP
  rcases (isBernoulliMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, hS_meas, hS_indep, _⟩
  exact outer_step_diff_linear_update_of_moments hPS hS_meas hS_indep β β
    (fun t Q hQm hQi ↦ isBernoulliMinibatchSeq_integral_mul_of_indep hP t hQm hQi)
    (fun t M hMm hMi ↦ isBernoulliMinibatchSeq_integral_mul_self_of_indep hP t hMm hMi)
    (fun t Q hQi ↦ isBernoulliMinibatchSeq_integrable_mul_entry hP t hQi)
    (fun t M hMi ↦ isBernoulliMinibatchSeq_integrable_mul_mul_entry hP t t hMi)
    A₀ K H₀ hAT hKT hHT c z z₀ hz0 hzs t

end Papers.arxiv_2404_19261
