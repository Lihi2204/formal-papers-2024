module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Neely, "Adaptive Optimization
   for Stochastic Renewal Systems", arXiv:2401.07170 (v1), https://arxiv.org/abs/2401.07170.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2401_07170.ConvergenceTime
public import Papers.arxiv_2401_07170.SamplePathReward
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Concrete Stochastic Renewal System and Errata Counterexamples (`arXiv:2401.07170v1`)

This module constructs a concrete, genuinely stochastic, variable-row-count ($M[k] \in \{2, 3\}$)
two-constraint ($n = 2$) renewal optimization system on `(ℕ → Bool) × ℝ` that jointly satisfies
all standing boundedness, i.i.d., Slater, deterministic optimality, and parameter-admissibility
hypotheses of Michael J. Neely, *"Adaptive Optimization for Stochastic Renewal Systems"*
(`arXiv:2401.07170v1`), together with compiling counterexamples for the two statement
discrepancies in `arXiv:2401.07170v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_07170.exampleSpace`, `Papers.arxiv_2401_07170.exampleMeasure`,
  `Papers.arxiv_2401_07170.exampleU`: product probability space `(ℕ → Bool) × ℝ` carrying an
  i.i.d. fair Bernoulli sequence and an independent uniform random variable on $[0, 1]$.
* `Papers.arxiv_2401_07170.matFalse`, `Papers.arxiv_2401_07170.matTrue`,
  `Papers.arxiv_2401_07170.exampleTaskSeq`: variable-row task matrices ($M[k] \in \{2, 3\}$)
  with $n = 2$ penalty coordinates.
* `Papers.arxiv_2401_07170.example_isIIDRenewalSeq`,
  `Papers.arxiv_2401_07170.example_numRows_two_and_three`,
  `Papers.arxiv_2401_07170.example_slaterCondition`,
  `Papers.arxiv_2401_07170.example_exists_isDetOptimal_pos`,
  `Papers.arxiv_2401_07170.example_thm3_params_valid`: joint satisfiability of the stochastic
  renewal, variable-row, Slater ($s = 1$), deterministic optimality ($\theta^* \ge 1$), and
  uniform queue-weight and accuracy-parameter hypotheses.
* `Papers.arxiv_2401_07170.cor1_printed_exp_le_rho_false`,
  `Papers.arxiv_2401_07170.example_cor1_exp_le_rho_counterexample`,
  `Papers.arxiv_2401_07170.idlePolicy`,
  `Papers.arxiv_2401_07170.example_converge1_upper_bound_counterexample`: counterexamples for
  the reversed inequality $e^{\eta c} \le \rho$ in Corollary 1 and the printed upper bound
  $\le \theta^* + \varepsilon$ in `\eqref{eq:converge1}`.

## Source correspondence

* Standing assumptions and `\eqref{eq:converge1}`–`\eqref{eq:converge2}`: Sections I-B and II of
  `adaptive-renewals-v11.tex` (`arXiv:2401.07170v1`, line 186).
* Corollary 1 (`\label{cor:1}`, line 1013) and Theorem 3 (`\label{thm:constraint2}`,
  lines 1032–1037).
* See `README.md#formalization-notes` for details on both discrepancies.
-/

public section

namespace Papers.arxiv_2401_07170

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Product probability space `(ℕ → Bool) × ℝ` -/

/-- Sample space `(ℕ → Bool) × ℝ` carrying an i.i.d. sequence of fair coin flips and an
independent uniform random variable on $[0, 1]$. -/
abbrev exampleSpace : Type := (ℕ → Bool) × ℝ

private abbrev fairCoinMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

private abbrev coinSeqMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ fairCoinMeasure

private abbrev unifIccMeasure : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1)

private lemma volume_Icc_zero_one : volume (Set.Icc (0 : ℝ) 1) = 1 := by
  rw [Real.volume_Icc]
  norm_num

private instance instIsProbabilityMeasureUnifIcc : IsProbabilityMeasure unifIccMeasure :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by rw [volume_Icc_zero_one]; exact one_ne_zero)
    (by rw [volume_Icc_zero_one]; exact ENNReal.one_ne_top)

/-- Product probability measure on `exampleSpace` pairing i.i.d. $\mathrm{Bernoulli}(1/2)$ task
indicators with the uniform probability distribution on $[0, 1]$. -/
def exampleMeasure : Measure exampleSpace :=
  (Measure.infinitePi fun _ : ℕ ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).prod
    (ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1))

theorem exampleMeasure_def :
    exampleMeasure =
      (Measure.infinitePi fun _ : ℕ ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).prod
        (ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1)) := by rfl

private lemma exampleMeasure_eq_prod :
    exampleMeasure = coinSeqMeasure.prod unifIccMeasure := by rfl

/-- `exampleMeasure` is a probability measure on `exampleSpace`. -/
instance instIsProbabilityMeasureExampleMeasure : IsProbabilityMeasure exampleMeasure := by
  rw [exampleMeasure_eq_prod]
  infer_instance

private lemma map_fst_exampleMeasure :
    exampleMeasure.map Prod.fst = coinSeqMeasure := by
  rw [exampleMeasure_eq_prod, Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_snd_exampleMeasure :
    exampleMeasure.map Prod.snd = unifIccMeasure := by
  rw [exampleMeasure_eq_prod, Measure.map_snd_prod, measure_univ, one_smul]

private lemma map_coin_at (j : ℕ) :
    exampleMeasure.map (fun ω : exampleSpace ↦ ω.1 j) = fairCoinMeasure := by
  have hcomp : (fun ω : exampleSpace ↦ ω.1 j) = (fun x : ℕ → Bool ↦ x j) ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply j) measurable_fst, map_fst_exampleMeasure]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ fairCoinMeasure) j

private lemma fairCoinMeasure_real_singleton (b : Bool) :
    fairCoinMeasure.real {b} = 1 / 2 := by
  cases b
  · rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem _
      (measurableSet_singleton false) (by simp) (by simp)]
    norm_num
  · rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton true) (by simp) (by simp)]

private lemma fairCoinMeasure_singleton (b : Bool) :
    fairCoinMeasure {b} = 1 / 2 := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top fairCoinMeasure {b}), ← Measure.real,
    fairCoinMeasure_real_singleton b, ENNReal.ofReal_div_of_pos zero_lt_two]
  simp

/-- Canonical randomization variable $U(\omega) = \omega_2$ on `exampleSpace`. -/
def exampleU (ω : exampleSpace) : ℝ := ω.2

theorem exampleU_def : exampleU = Prod.snd := by rfl

@[simp]
theorem exampleU_apply (ω : exampleSpace) : exampleU ω = ω.2 := by rfl

/-- Measurability of `exampleU`. -/
theorem measurable_exampleU : Measurable exampleU := measurable_snd

/-- `exampleU` is uniformly distributed on $[0, 1]$ under `exampleMeasure`. -/
theorem isUniform_exampleU :
    MeasureTheory.pdf.IsUniform exampleU (Set.Icc (0 : ℝ) 1) exampleMeasure volume :=
  { aemeasurable := measurable_exampleU.aemeasurable
    map_eq := map_snd_exampleMeasure }

/-! ### 2. Concrete variable-row-count ($M[k] \in \{2, 3\}$) renewal task sequence -/

/-- Two-row task matrix ($M = 2$) for `false` coin outcomes: row $0$ is $(1, 0, -1, -1)$ and
row $1$ is $(11/10, 1, 1/2, 1/2)$. -/
def matFalse : TaskMatrix 2 :=
  ⟨⟨2, by decide⟩, fun r : Fin 2 ↦
    if r.1 = 0 then mkDecisionVec 1 0 (WithLp.toLp 2 fun _ : Fin 2 ↦ -1)
    else mkDecisionVec (11 / 10) 1 (WithLp.toLp 2 fun _ : Fin 2 ↦ 1 / 2)⟩

/-- Three-row task matrix ($M = 3$) for `true` coin outcomes: row $0$ is $(1, 0, -1, -1)$,
row $1$ is $(1, 2, 1, 0)$, and row $2$ is $(11/10, 3/2, 0, 1)$. -/
def matTrue : TaskMatrix 2 :=
  ⟨⟨3, by decide⟩, fun r : Fin 3 ↦
    if r.1 = 0 then mkDecisionVec 1 0 (WithLp.toLp 2 fun _ : Fin 2 ↦ -1)
    else if r.1 = 1 then mkDecisionVec 1 2 (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    else mkDecisionVec (11 / 10) (3 / 2)
      (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 1)⟩

/-- `matFalse` has `2` rows. -/
theorem numRows_matFalse : numRows matFalse = 2 := by
  rw [numRows_def]; rfl

/-- `matTrue` has `3` rows. -/
theorem numRows_matTrue : numRows matTrue = 3 := by
  rw [numRows_def]; rfl

/-- Concrete i.i.d. task matrix sequence switching between the $3$-row matrix `matTrue` and the
$2$-row matrix `matFalse` according to coin flip $k - 1$. -/
def exampleTaskSeq (k : ℕ) (ω : exampleSpace) : TaskMatrix 2 :=
  if ω.1 (k - 1) then matTrue else matFalse

theorem exampleTaskSeq_def :
    exampleTaskSeq = fun k ω ↦ if ω.1 (k - 1) then matTrue else matFalse := by rfl

@[simp]
theorem exampleTaskSeq_apply (k : ℕ) (ω : exampleSpace) :
    exampleTaskSeq k ω = if ω.1 (k - 1) then matTrue else matFalse := by rfl

private def matOfBool (b : Bool) : TaskMatrix 2 :=
  if b then matTrue else matFalse

private lemma isBoundedTaskRow_mkDecisionVec_two {t r : ℝ} {y : Fin 2 → ℝ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ 11 / 10) (hr1 : 0 ≤ r) (hr2 : r ≤ 2)
    (hy : ∀ i : Fin 2, -1 ≤ y i ∧ y i ≤ 1) :
    IsBoundedTaskRow 1 (11 / 10) 2 2 (fun _ ↦ 1) (fun _ ↦ 1)
      (mkDecisionVec t r (WithLp.toLp 2 y)) := by
  rw [isBoundedTaskRow_iff, vecDur_mkDecisionVec, vecRew_mkDecisionVec, vecPen_mkDecisionVec]
  refine ⟨ht1, ht2, hr1, hr2, ?_, fun i ↦ hy i⟩
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  have hsq : ∀ i : Fin 2, ‖(WithLp.toLp 2 y).ofLp i‖ ^ 2 ≤ 1 := fun i ↦ by
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [(hy i).1, (hy i).2]
  have hsum : (∑ i : Fin 2, ‖(WithLp.toLp 2 y).ofLp i‖ ^ 2) ≤ 2 ^ 2 := by
    rw [Fin.sum_univ_two]
    linarith [hsq 0, hsq 1]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by norm_num))

private lemma isBoundedTaskMatrix_matFalse :
    IsBoundedTaskMatrix 1 (11 / 10) 2 2 (fun _ ↦ 1) (fun _ ↦ 1) matFalse := by
  rw [isBoundedTaskMatrix_iff]
  intro r
  fin_cases r <;> dsimp [matFalse] <;>
    exact isBoundedTaskRow_mkDecisionVec_two (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num)

private lemma isBoundedTaskMatrix_matTrue :
    IsBoundedTaskMatrix 1 (11 / 10) 2 2 (fun _ ↦ 1) (fun _ ↦ 1) matTrue := by
  rw [isBoundedTaskMatrix_iff]
  intro r
  fin_cases r <;> dsimp [matTrue] <;>
    exact isBoundedTaskRow_mkDecisionVec_two (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num)

private lemma measurable_exampleTaskSeq (k : ℕ) : Measurable (exampleTaskSeq k) :=
  (Measurable.of_discrete (f := matOfBool)).comp
    ((measurable_pi_apply (k - 1)).comp measurable_fst)

/-- `exampleTaskSeq` and `exampleU` satisfy all standing boundedness and i.i.d. renewal
assumptions on `(exampleSpace, exampleMeasure)`. -/
theorem example_isIIDRenewalSeq :
    IsIIDRenewalSeq exampleMeasure 1 (11 / 10) 2 2 (fun _ ↦ 1) (fun _ ↦ 1)
      exampleTaskSeq exampleU := by
  rw [isIIDRenewalSeq_iff]
  have hY_meas : ∀ j : ℕ, Measurable fun x : ℕ → Bool ↦ matOfBool (x j) := fun j ↦
    (Measurable.of_discrete (f := matOfBool)).comp (measurable_pi_apply j)
  have hY_seq_meas : Measurable fun (x : ℕ → Bool) (j : ℕ) ↦ matOfBool (x j) :=
    measurable_pi_iff.mpr hY_meas
  have hX_eq : ∀ j : ℕ, exampleTaskSeq (j + 1) = (fun x : ℕ → Bool ↦ matOfBool (x j)) ∘ Prod.fst :=
    fun j ↦ by funext ω; simp [exampleTaskSeq_apply, matOfBool]
  refine ⟨?_, fun k _ ↦ measurable_exampleTaskSeq k, ?_, ?_, ?_,
    measurable_exampleU, isUniform_exampleU, ?_⟩
  · rw [isBoundConstants_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  · have hcoins : iIndepFun (fun j (x : ℕ → Bool) ↦ matOfBool (x j)) coinSeqMeasure :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ fairCoinMeasure)
        (X := fun _ b ↦ matOfBool b) (fun _ ↦ Measurable.of_discrete)
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun j ↦ measurable_exampleTaskSeq (j + 1))]
    have h1 : (fun (ω : exampleSpace) (j : ℕ) ↦ exampleTaskSeq (j + 1) ω) =
        (fun (x : ℕ → Bool) (j : ℕ) ↦ matOfBool (x j)) ∘ Prod.fst := by
      funext ω j; simp [exampleTaskSeq_apply, matOfBool]
    rw [h1, ← Measure.map_map hY_seq_meas measurable_fst, map_fst_exampleMeasure,
      (iIndepFun_iff_map_fun_eq_infinitePi_map hY_meas).mp hcoins]
    congr 1; funext j
    rw [hX_eq j, ← Measure.map_map (hY_meas j) measurable_fst, map_fst_exampleMeasure]
  · intro j
    have hmap : ∀ i : ℕ, exampleMeasure.map (exampleTaskSeq (i + 1)) =
        fairCoinMeasure.map matOfBool := fun i ↦ by
      have hc : exampleTaskSeq (i + 1) = matOfBool ∘ fun ω : exampleSpace ↦ ω.1 i := by
        funext ω; simp [exampleTaskSeq_apply, matOfBool]
      have hm_coin : Measurable fun ω : exampleSpace ↦ ω.1 i :=
        (measurable_pi_apply i).comp measurable_fst
      rw [hc, ← Measure.map_map Measurable.of_discrete hm_coin, map_coin_at i]
    exact
      { aemeasurable_fst := (measurable_exampleTaskSeq (j + 1)).aemeasurable
        aemeasurable_snd := (measurable_exampleTaskSeq 1).aemeasurable
        map_eq := (hmap j).trans (hmap 0).symm }
  · intro k _ ω
    rw [exampleTaskSeq_apply]
    split_ifs
    · exact isBoundedTaskMatrix_matTrue
    · exact isBoundedTaskMatrix_matFalse
  · have hprod : IndepFun (Prod.fst : exampleSpace → ℕ → Bool)
        (Prod.snd : exampleSpace → ℝ) exampleMeasure := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable]
      have hid : (fun p : exampleSpace ↦ (p.1, p.2)) = id := rfl
      rw [hid, Measure.map_id, map_fst_exampleMeasure, map_snd_exampleMeasure,
        exampleMeasure_eq_prod]
    have hcomp := hprod.symm.comp (φ := id)
      (ψ := fun (x : ℕ → Bool) (j : ℕ) ↦ matOfBool (x j)) measurable_id hY_seq_meas
    simpa [exampleU_def, Function.comp_def, matOfBool] using hcomp

/-- Both $2$-row and $3$-row task matrices occur at task $1$ with positive probability $1/2$. -/
theorem example_numRows_two_and_three :
    exampleMeasure {ω | numRows (exampleTaskSeq 1 ω) = 2} = 1 / 2 ∧
      exampleMeasure {ω | numRows (exampleTaskSeq 1 ω) = 3} = 1 / 2 := by
  have h2 : {ω : exampleSpace | numRows (exampleTaskSeq 1 ω) = 2} =
      (fun ω : exampleSpace ↦ ω.1 0) ⁻¹' {false} := by
    ext ω
    cases h : ω.1 0 <;>
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        exampleTaskSeq_apply, Nat.sub_self, h, Bool.false_eq_true, ↓reduceIte,
        numRows_matFalse, numRows_matTrue] ; decide
  have h3 : {ω : exampleSpace | numRows (exampleTaskSeq 1 ω) = 3} =
      (fun ω : exampleSpace ↦ ω.1 0) ⁻¹' {true} := by
    ext ω
    cases h : ω.1 0 <;>
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        exampleTaskSeq_apply, Nat.sub_self, h, Bool.false_eq_true, ↓reduceIte,
        numRows_matFalse, numRows_matTrue] ; decide
  have hm0 : Measurable fun ω : exampleSpace ↦ ω.1 0 :=
    (measurable_pi_apply 0).comp measurable_fst
  rw [h2, h3, ← Measure.map_apply hm0 (measurableSet_singleton false),
    ← Measure.map_apply hm0 (measurableSet_singleton true), map_coin_at 0,
    fairCoinMeasure_singleton false, fairCoinMeasure_singleton true]
  exact ⟨rfl, rfl⟩

/-! ### 3. Slater condition, positive optimal objective, and parameter admissibility -/

private def slaterVec : EuclideanSpace ℝ (Fin (2 + 2)) :=
  mkDecisionVec 1 0 (WithLp.toLp 2 fun _ : Fin 2 ↦ -1)

private lemma slaterVec_mem_rowSet_example (k : ℕ) (ω : exampleSpace) :
    slaterVec ∈ rowSet (exampleTaskSeq k ω) := by
  cases h : ω.1 (k - 1) <;> simp only [exampleTaskSeq_apply, h, Bool.false_eq_true, ↓reduceIte,
    mem_rowSet_iff]
  · exact ⟨⟨0, by decide⟩, rfl⟩
  · exact ⟨⟨0, by decide⟩, rfl⟩

/-- `exampleTaskSeq` satisfies the Slater condition with slack parameter $s = 1 > 0$ via row $0$
(`wSlater = (1, 0, -1, -1)`). -/
theorem example_slaterCondition :
    ∃ wSlater, SlaterCondition (expectationSet exampleMeasure exampleTaskSeq) 1 wSlater := by
  refine ⟨slaterVec, slaterCondition_iff.mpr ⟨by norm_num, subset_closure ?_, fun i ↦ ?_⟩⟩
  · rw [mem_expectationSet_iff]
    refine ⟨fun _ ↦ slaterVec,
      isDecisionVec_iff.mpr ⟨measurable_const, slaterVec_mem_rowSet_example 1⟩, ?_⟩
    rw [integral_const, probReal_univ, one_smul]
  · simp [slaterVec]

/-- The deterministic renewal optimization problem on `exampleTaskSeq` attains an optimal
solution $w^*$ with strictly positive optimal reward rate $\theta^* = r^* / t^* \ge 1$. -/
theorem example_exists_isDetOptimal_pos :
    ∃ wStar,
      IsDetOptimal (expectationSet exampleMeasure exampleTaskSeq) wStar ∧
        1 ≤ vecRew wStar / vecDur wStar := by
  let rTrue1 : EuclideanSpace ℝ (Fin (2 + 2)) :=
    mkDecisionVec 1 2 (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 0)
  let f : Bool → EuclideanSpace ℝ (Fin (2 + 2)) := fun b ↦ if b then rTrue1 else slaterVec
  let V₁ : exampleSpace → EuclideanSpace ℝ (Fin (2 + 2)) := fun ω ↦ f (ω.1 0)
  have hm0 : Measurable fun ω : exampleSpace ↦ ω.1 0 :=
    (measurable_pi_apply 0).comp measurable_fst
  have hV₁_dec : IsDecisionVec exampleTaskSeq 1 V₁ := by
    rw [isDecisionVec_iff]
    refine ⟨(Measurable.of_discrete (f := f)).comp hm0, fun ω ↦ ?_⟩
    cases h : ω.1 0 <;> simp only [V₁, f, exampleTaskSeq_apply, Nat.sub_self, h,
      Bool.false_eq_true, ↓reduceIte, mem_rowSet_iff]
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
  let w₁ : EuclideanSpace ℝ (Fin (2 + 2)) := ∫ ω, V₁ ω ∂exampleMeasure
  have hw₁_mem : w₁ ∈ expectationSet exampleMeasure exampleTaskSeq :=
    mem_expectationSet_iff.mpr ⟨V₁, hV₁_dec, rfl⟩
  have hw₁_eq : w₁ = (1 / 2 : ℝ) • slaterVec + (1 / 2 : ℝ) • rTrue1 := by
    change (∫ ω, f (ω.1 0) ∂exampleMeasure) = _
    have hmap := integral_map hm0.aemeasurable
      (Measurable.of_discrete (f := f)).aestronglyMeasurable (μ := exampleMeasure)
    rw [map_coin_at 0] at hmap
    rw [← hmap, integral_fintype (Integrable.of_finite), Fintype.sum_bool,
      fairCoinMeasure_real_singleton true, fairCoinMeasure_real_singleton false]
    exact add_comm ((1 / 2 : ℝ) • rTrue1) ((1 / 2 : ℝ) • slaterVec)
  have hw₁_feas : IsDetFeasible (expectationSet exampleMeasure exampleTaskSeq) w₁ := by
    rw [isDetFeasible_iff]
    refine ⟨subset_closure hw₁_mem, fun i ↦ ?_⟩
    rw [hw₁_eq]
    fin_cases i <;> simp [slaterVec, rTrue1]
  have hw₁_ratio : vecRew w₁ / vecDur w₁ = 1 := by
    rw [hw₁_eq]
    simp [slaterVec, rTrue1]
    norm_num
  obtain ⟨wStar, hOpt⟩ :=
    exists_isDetOptimal_of_exists_isDetFeasible example_isIIDRenewalSeq ⟨w₁, hw₁_feas⟩
  refine ⟨wStar, hOpt, ?_⟩
  have hle := (isDetOptimal_iff.mp hOpt).2 w₁ hw₁_feas
  linarith

/-- Uniform queue-weight and accuracy-parameter admissibility on `exampleTaskSeq`: with
$q = (100, 100)$ ($q_1 = 100$), $\alpha = 1$, and $s = 1$, for every $\varepsilon \in (0, 1]$
the choice $v = 1 / \varepsilon$ simultaneously satisfies $2 d_0 / s \le q_1$ and
$v = \max\{1 / \varepsilon, 3 s^2 / (4 d_0)\}$. -/
theorem example_thm3_params_valid {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    2 * constD0 1 (11 / 10) 2 2 (1 / ε) 1
        (WithLp.toLp 2 fun _ : Fin 2 ↦ (100 : ℝ)) (fun _ ↦ 1) / 1 ≤ 100 ∧
      1 / ε = max (1 / ε) (3 * (1 : ℝ) ^ 2 /
        (4 * constD0 1 (11 / 10) 2 2 (1 / ε) 1
          (WithLp.toLp 2 fun _ : Fin 2 ↦ (100 : ℝ)) (fun _ ↦ 1))) := by
  rcases Set.mem_Ioc.mp hε with ⟨hε_pos, hε_le⟩
  set q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (100 : ℝ)
  set v : ℝ := 1 / ε
  have hv_ge : 1 ≤ v := by
    rw [show (1 : ℝ) = 1 / 1 by norm_num]
    exact one_div_le_one_div_of_le hε_pos hε_le
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv_ge
  have hβ1 : constBeta1 1 2 q (fun _ ↦ 1) = 203 := by
    rw [constBeta1_def, Fin.sum_univ_two]
    change (1 + 2 + ((100 : ℝ) * 1 + (100 : ℝ) * 1)) / 1 = 203
    norm_num
  have hγ : 1 * v * gammaMax 1 * (gammaMax 1 - gammaMin (11 / 10)) = v / 11 := by
    rw [gammaMax_def, gammaMin_def]
    ring
  have hceil_nn : (0 : ℝ) ≤ (⌈v / 11⌉ : ℝ) := by
    exact_mod_cast Int.ceil_nonneg (by positivity : (0 : ℝ) ≤ v / 11)
  have hceil_le : (⌈v / 11⌉ : ℝ) ≤ (12 / 11) * v := by
    have hlt : (⌈v / 11⌉ : ℝ) < v / 11 + 1 := Int.ceil_lt_add_one (v / 11)
    linarith
  have hβ2_nn : 0 ≤ constBeta2 1 (11 / 10) v 1 := by
    rw [constBeta2_def, hγ]
    positivity
  have hβ2_le : constBeta2 1 (11 / 10) v 1 ≤ 6 / 55 := by
    rw [constBeta2_def, hγ]
    have hstep : (1 / v) * (⌈v / 11⌉ : ℝ) * (11 / 10 - 1) ≤
        (1 / v) * ((12 / 11) * v) * (11 / 10 - 1) := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hceil_le (by positivity)) (by norm_num)
    have hrhs : (1 / v) * ((12 / 11) * v) * (11 / 10 - 1) = 6 / 55 := by
      field_simp [hv_pos.ne']
      ring
    linarith
  have hd0_ge : 4 ≤ constD0 1 (11 / 10) 2 2 v 1 q (fun _ ↦ 1) := by
    rw [constD0_def, hβ1]
    have hdiv_nn : (0 : ℝ) ≤ 2 ^ 2 / v := by positivity
    linarith
  have hd0_le : constD0 1 (11 / 10) 2 2 v 1 q (fun _ ↦ 1) ≤ 49 := by
    rw [constD0_def, hβ1]
    have hdiv_le : (2 : ℝ) ^ 2 / v ≤ 4 := by
      rw [div_le_iff₀ hv_pos]
      linarith
    linarith
  refine ⟨by linarith, (max_eq_left ?_).symm⟩
  have hfrac : 3 * (1 : ℝ) ^ 2 / (4 * constD0 1 (11 / 10) 2 2 v 1 q (fun _ ↦ 1)) ≤ 3 / 16 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- End-to-end joint instantiation of the main reward, sample-path, conditional exponential queue,
and convergence-time theorems (`alg_window_reward_ratio_eps_alpha_one`,
`ae_liminf_alg_reward_ratio_ge`, `condExp_exp_algZ_le`, and
`alg_isEpsApproxWithConvTime_alpha_one`) on the concrete variable-row system `exampleTaskSeq`
with $q = (100, 100)$, $\alpha = 1$, $s = 1$, and any $\varepsilon \in (0, 1]$. -/
theorem example_alg_satisfies_main_guarantees {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (100 : ℝ)
    ∃ wStar wSlater : EuclideanSpace ℝ (Fin (2 + 2)),
      IsDetOptimal (expectationSet exampleMeasure exampleTaskSeq) wStar ∧
      SlaterCondition (expectationSet exampleMeasure exampleTaskSeq) 1 wSlater ∧
      1 ≤ vecRew wStar / vecDur wStar ∧
      (∀ (k₀ m : ℕ), 1 ≤ k₀ → 1 / ε ^ 2 ≤ (m : ℝ) →
        vecRew wStar / vecDur wStar -
            constRewEps 1 (11 / 10) 2 2 1 q (fun _ ↦ 1) (vecRew wStar / vecDur wStar) * ε ≤
          (∫ ω, windowAvg (fun k ↦ vecRew
              (algDecision 1 (11 / 10) (1 / ε) 1 q (fun j ↦ exampleTaskSeq j ω) k))
            k₀ m ∂exampleMeasure) /
          (∫ ω, windowAvg (fun k ↦ vecDur
              (algDecision 1 (11 / 10) (1 / ε) 1 q (fun j ↦ exampleTaskSeq j ω) k))
            k₀ m ∂exampleMeasure)) ∧
      (∀ᵐ ω ∂exampleMeasure,
        vecRew wStar / vecDur wStar -
            constD1 1 (11 / 10) 2 2 (1 / ε) 1 q (fun _ ↦ 1) / (1 / ε) ≤
          Filter.liminf (fun m : ℕ ↦
            prefixAvg (fun k ↦ vecRew
              (algDecision 1 (11 / 10) (1 / ε) 1 q (fun j ↦ exampleTaskSeq j ω) k)) m /
            prefixAvg (fun k ↦ vecDur
              (algDecision 1 (11 / 10) (1 / ε) 1 q (fun j ↦ exampleTaskSeq j ω) k)) m) atTop) ∧
      (∀ {k₀ k : ℕ}, 1 ≤ k₀ → k₀ ≤ k →
        exampleMeasure[fun ω ↦ Real.exp (constEta 2 1 *
            algZ 1 (11 / 10) (1 / ε) 1 q (fun j ↦ exampleTaskSeq j ω) k) |
            historyMeasurableSpace exampleTaskSeq k₀] ≤ᵐ[exampleMeasure]
          fun ω ↦
            constExpBoundD 2 1 (constLambda 1 (11 / 10) 2 2 (1 / ε) 1 q (fun _ ↦ 1) 1) +
              (Real.exp (constEta 2 1 *
                  algZ 1 (11 / 10) (1 / ε) 1 q (fun j ↦ exampleTaskSeq j ω) k₀) -
                constExpBoundD 2 1 (constLambda 1 (11 / 10) 2 2 (1 / ε) 1 q (fun _ ↦ 1) 1)) *
                (constRho 2 1) ^ (k - k₀)) ∧
      IsEpsApproxWithConvTime exampleMeasure exampleTaskSeq
        (fun k ω ↦ algDecision 1 (11 / 10) (1 / ε) 1 q (fun j ↦ exampleTaskSeq j ω) k)
        (vecRew wStar / vecDur wStar)
        (max (constRewEps 1 (11 / 10) 2 2 1 q (fun _ ↦ 1) (vecRew wStar / vecDur wStar))
          (Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
            fun _ : Fin 2 ↦ constConstraintCoeff 2 2 1 100 1) * ε)
        (⌈4 * (1 / ε) * 100 * Real.sqrt (2 : ℝ) / 1⌉₊ + ⌈(1 / ε) ^ 2⌉₊) := by
  intro q
  obtain ⟨wStar, hOpt, hθ⟩ := example_exists_isDetOptimal_pos
  obtain ⟨wSlater, hSlater⟩ := example_slaterCondition
  obtain ⟨hq₁_ge, _⟩ := example_thm3_params_valid hε
  have hq : ∀ i : Fin 2, 0 ≤ q i := fun _ ↦ by norm_num [q]
  have hq_unif : ∀ i : Fin 2, q i = 100 := fun _ ↦ rfl
  refine ⟨wStar, wSlater, hOpt, hSlater, hθ, ?_, ?_, ?_, ?_⟩
  · intro k₀ m hk₀ hm
    exact alg_window_reward_ratio_eps_alpha_one example_isIIDRenewalSeq hOpt hq hε.1 hε.2 hk₀ hm
  · exact ae_liminf_alg_reward_ratio_ge example_isIIDRenewalSeq hOpt (one_div_pos.mpr hε.1)
      zero_lt_one hq
  · intro k₀ k hk₀ hk
    exact condExp_exp_algZ_le (by decide) example_isIIDRenewalSeq hSlater
      (one_div_pos.mpr hε.1) zero_lt_one hq hk₀ hk
  · exact alg_isEpsApproxWithConvTime_alpha_one (by decide) example_isIIDRenewalSeq hOpt hSlater
      hε.1 (by norm_num) hq_unif hq₁_ge

/-! ### 4. Compiling counterexamples for source statement discrepancies -/

private lemma le_c_of_slater_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {tMin tMax rMax c s : ℝ} {yMin yMax : Fin n → ℝ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater) : s ≤ c :=
  le_c_of_slaterCondition hIID hn hSlater

/-- On every stochastic renewal system with $n > 0$ constraints satisfying the Slater condition,
the inequality $e^{\eta c} \le \rho$ printed in Corollary 1 is false because
$\rho = 1 - \eta s / 4 < 1 < e^{\eta c}$. -/
theorem cor1_printed_exp_le_rho_false {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {tMin tMax rMax c s : ℝ} {yMin yMax : Fin n → ℝ}
    {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater) :
    ¬ (Real.exp (constEta c s * c) ≤ constRho c s) := by
  have hUnif : MeasureTheory.pdf.IsUniform U (Set.Icc (0 : ℝ) 1) P volume :=
    (isIIDRenewalSeq_iff.mp hIID).2.2.2.2.2.2.1
  have hProb : IsProbabilityMeasure P :=
    hUnif.isProbabilityMeasure
      (by rw [volume_Icc_zero_one]; exact one_ne_zero)
      (by rw [volume_Icc_zero_one]; exact ENNReal.one_ne_top)
  have hs_pos : 0 < s := (slaterCondition_iff.mp hSlater).1
  have hs_le_c : s ≤ c :=
    @le_c_of_slater_aux Ω _ P hProb n tMin tMax rMax c s yMin yMax A U wSlater hn hIID hSlater
  have hc_pos : 0 < c := lt_of_lt_of_le hs_pos hs_le_c
  have hη_pos : 0 < constEta c s := by
    rw [constEta_def]
    positivity
  have hexp_gt : 1 < Real.exp (constEta c s * c) :=
    Real.one_lt_exp_iff.mpr (mul_pos hη_pos hc_pos)
  have hρ_lt : constRho c s < 1 := by
    rw [constRho_def]
    have hprod_pos : 0 < constEta c s * s / 4 := by positivity
    linarith
  linarith

/-- Concrete instantiation on `exampleTaskSeq` showing that all standing i.i.d. and Slater
hypotheses hold simultaneously while $e^{\eta c} \le \rho$ fails. -/
theorem example_cor1_exp_le_rho_counterexample :
    ∃ wSlater,
      IsIIDRenewalSeq exampleMeasure 1 (11 / 10) 2 2 (fun _ ↦ 1) (fun _ ↦ 1)
        exampleTaskSeq exampleU ∧
        SlaterCondition (expectationSet exampleMeasure exampleTaskSeq) 1 wSlater ∧
        ¬ (Real.exp (constEta 2 1 * 2) ≤ constRho 2 1) := by
  obtain ⟨wSlater, hSlater⟩ := example_slaterCondition
  exact ⟨wSlater, example_isIIDRenewalSeq, hSlater,
    cor1_printed_exp_le_rho_false (by decide) example_isIIDRenewalSeq hSlater⟩

/-- Constant causal decision policy that selects row $0$ (`(1, 0, -1, -1)`) for every task $k$,
achieving zero reward on every sample path. -/
def idlePolicy (_k : ℕ) (_ω : exampleSpace) : EuclideanSpace ℝ (Fin (2 + 2)) :=
  mkDecisionVec 1 0 (WithLp.toLp 2 fun _ : Fin 2 ↦ -1)

theorem idlePolicy_def :
    idlePolicy = fun _ _ ↦ mkDecisionVec 1 0 (WithLp.toLp 2 fun _ : Fin 2 ↦ -1) := by rfl

@[simp]
theorem idlePolicy_apply (k : ℕ) (ω : exampleSpace) :
    idlePolicy k ω = mkDecisionVec 1 0 (WithLp.toLp 2 fun _ : Fin 2 ↦ -1) := by rfl

private lemma prefixAvg_const_real (x : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    prefixAvg (fun _ : ℕ ↦ x) m = x := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [prefixAvg_def, smul_eq_mul, Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left,
    nsmul_eq_mul, inv_mul_cancel_left₀ hm_ne]

/-- Concrete counterexample on `exampleTaskSeq` showing that `idlePolicy` earns zero reward,
satisfies the printed upper bound $\le \theta^* + \varepsilon$ and constraint bound
$\le \varepsilon$ for $\varepsilon = 1/4$ and all $m \ge 1$, yet fails the repaired maximization
lower bound `IsEpsApproxWithConvTime` for every convergence horizon $d \ge 1$. -/
theorem example_converge1_upper_bound_counterexample :
    ∃ wStar : EuclideanSpace ℝ (Fin (2 + 2)),
      IsDetOptimal (expectationSet exampleMeasure exampleTaskSeq) wStar ∧
        1 ≤ vecRew wStar / vecDur wStar ∧
        (∀ k : ℕ, 1 ≤ k → IsDecisionVec exampleTaskSeq k (idlePolicy k)) ∧
        (∀ m : ℕ, 1 ≤ m →
          (∫ ω, prefixAvg (fun k ↦ vecRew (idlePolicy k ω)) m ∂exampleMeasure) /
            (∫ ω, prefixAvg (fun k ↦ vecDur (idlePolicy k ω)) m ∂exampleMeasure) ≤
              vecRew wStar / vecDur wStar + 1 / 4) ∧
        (∀ i : Fin 2, ∀ m : ℕ, 1 ≤ m →
          (∫ ω, prefixAvg (fun k ↦ vecPen (idlePolicy k ω) i) m ∂exampleMeasure) ≤ 1 / 4) ∧
        ∀ d : ℕ, 1 ≤ d →
          ¬ IsEpsApproxWithConvTime exampleMeasure exampleTaskSeq idlePolicy
              (vecRew wStar / vecDur wStar) (1 / 4) d := by
  obtain ⟨wStar, hOpt, hθ⟩ := example_exists_isDetOptimal_pos
  have hdec : ∀ k : ℕ, 1 ≤ k → IsDecisionVec exampleTaskSeq k (idlePolicy k) := fun k _ ↦
    isDecisionVec_iff.mpr ⟨measurable_const, slaterVec_mem_rowSet_example k⟩
  have hrew : ∀ m : ℕ,
      (∫ ω, prefixAvg (fun k ↦ vecRew (idlePolicy k ω)) m ∂exampleMeasure) = 0 := fun m ↦ by
    simp [prefixAvg_def]
  have hdur : ∀ m : ℕ, 1 ≤ m →
      (∫ ω, prefixAvg (fun k ↦ vecDur (idlePolicy k ω)) m ∂exampleMeasure) = 1 := fun m hm ↦ by
    simp only [idlePolicy_apply, vecDur_mkDecisionVec, prefixAvg_const_real 1 hm,
      integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hpen : ∀ i : Fin 2, ∀ m : ℕ, 1 ≤ m →
      (∫ ω, prefixAvg (fun k ↦ vecPen (idlePolicy k ω) i) m ∂exampleMeasure) = -1 :=
    fun i m hm ↦ by
      simp only [idlePolicy_apply, vecPen_mkDecisionVec]
      change (∫ _ : exampleSpace, prefixAvg (fun _ : ℕ ↦ (-1 : ℝ)) m ∂exampleMeasure) = -1
      rw [prefixAvg_const_real (-1) hm, integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨wStar, hOpt, hθ, hdec, ?_, ?_, ?_⟩
  · intro m hm
    rw [hrew m, hdur m hm, zero_div]
    linarith
  · intro i m hm
    rw [hpen i m hm]
    norm_num
  · intro d hd hApprox
    have hlow := (isEpsApproxWithConvTime_iff.mp hApprox).2.1 d le_rfl
    rw [hrew d, hdur d hd, zero_div] at hlow
    linarith

end

end Papers.arxiv_2401_07170
