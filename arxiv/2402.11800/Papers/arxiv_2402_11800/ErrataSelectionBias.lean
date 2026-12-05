module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Nicolo Dal Fabbro, Luca
   Schenato, Sanjeev Kulkarni, H. Vincent Poor, George J. Pappas, Hamed Hassani, Aritra Mitra,
   "Stochastic Approximation with Delayed Updates: Finite-Time Rates under Markovian Sampling",
   arXiv:2402.11800 (v1), https://arxiv.org/abs/2402.11800v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11800.DelayAdaptive
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Formalization Notes: Two-State Markov Helpers and Theorem 3 Counterexample

Canonical two-state i.i.d. Markov-chain helpers (`iidTwoMatrix`, `twoStatePMF`,
`iid_zero_integral_eq`, `iid_prefix_integral_eq`, `delayAdaptiveSeq_prefix`) and the compiling
counterexample `counterexample_thm_picky` to `thm:picky` (`arXiv:2402.11800v1`,
`main.tex:753-780`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal Matrix InnerProductSpace Topology

namespace Papers.arxiv_2402_11800

section TwoStateChains

/-- Two-state i.i.d. row-stochastic transition matrix with stationary weights `(p, 1 - p)`. -/
def iidTwoMatrix (p : ℝ≥0) (hp : p ≤ 1) :
    Matrix.rowStochastic ℝ≥0 (Fin 2) :=
  ⟨Matrix.of (fun _ j => if j = 0 then p else 1 - p), by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ j => ?_, fun _ => ?_⟩
    · fin_cases j <;> simp
    · simp only [Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
      exact add_tsub_cancel_of_le hp⟩

/-- Matrix entry evaluation of `(iidTwoMatrix p hp).val`. -/
@[simp] theorem iidTwoMatrix_val_apply (p : ℝ≥0) (hp : p ≤ 1) (i j : Fin 2) :
    (iidTwoMatrix p hp).val i j = if j = 0 then p else 1 - p := rfl

/-- Two-state PMF `(p, 1 - p)` on `Fin 2`. -/
noncomputable def twoStatePMF (p : ℝ≥0) (hp : p ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype
    (fun j : Fin 2 => if j = 0 then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) (by
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one])

theorem twoStatePMF_apply_zero {p : ℝ≥0} (hp : p ≤ 1) :
    twoStatePMF p hp 0 = (p : ℝ≥0∞) := by
  simp [twoStatePMF]

theorem twoStatePMF_apply_one {p : ℝ≥0} (hp : p ≤ 1) :
    twoStatePMF p hp 1 = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  simp [twoStatePMF]

theorem twoStatePMF_toReal_zero {p : ℝ≥0} (hp : p ≤ 1) :
    ((twoStatePMF p hp 0).toReal : ℝ) = p := by
  simp [twoStatePMF_apply_zero]

theorem twoStatePMF_toReal_one {p : ℝ≥0} (hp : p ≤ 1) :
    ((twoStatePMF p hp 1).toReal : ℝ) = 1 - (p : ℝ) := by
  rw [twoStatePMF_apply_one, ENNReal.coe_toReal, NNReal.coe_sub hp, NNReal.coe_one]

theorem iidTwoMatrix_toKernel_eq (p : ℝ≥0) (hp : p ≤ 1) :
    Matrix.rowStochastic.toKernel (iidTwoMatrix p hp) =
      Kernel.const (Fin 2) (twoStatePMF p hp).toMeasure := by
  ext1 x
  refine Measure.ext_of_singleton fun y => ?_
  rw [Matrix.rowStochastic.toKernel_apply_singleton, Kernel.const_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
  fin_cases y
  · simp [twoStatePMF_apply_zero]
  · simp [twoStatePMF_apply_one]

theorem iidTwoMatrix_isIrreducible {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p < 1) :
    (Matrix.rowStochastic.toKernel (iidTwoMatrix p hp1.le)).IsIrreducible Measure.count := by
  have hnonneg : ∀ i j, 0 ≤ ((iidTwoMatrix p hp1.le).val.map NNReal.toReal) i j :=
    fun _ _ => NNReal.coe_nonneg _
  rw [isIrreducible_toKernel_iff, Matrix.isIrreducible_iff_exists_pow_pos hnonneg]
  refine fun i j => ⟨1, one_pos, ?_⟩
  rw [pow_one, Matrix.map_apply]
  fin_cases j
  · simpa [iidTwoMatrix] using NNReal.coe_pos.mpr hp0
  · simpa [iidTwoMatrix] using NNReal.coe_pos.mpr (tsub_pos_of_lt hp1)

theorem iidTwoMatrix_isAperiodic {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p < 1) :
    (Matrix.rowStochastic.toKernel (iidTwoMatrix p hp1.le)).IsAperiodic := by
  rw [Kernel.isAperiodic_iff]
  intro x
  refine Kernel.period_eq_one_of_pos_apply ?_
  rw [Matrix.rowStochastic.toKernel_apply_singleton]
  fin_cases x
  · simpa [iidTwoMatrix] using ENNReal.coe_pos.mpr hp0
  · simpa [iidTwoMatrix] using ENNReal.coe_pos.mpr (tsub_pos_of_lt hp1)

private lemma fin2_cases (y : Fin 2) : y = 0 ∨ y = 1 :=
  match y with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

theorem iidTwoMatrix_invariant {p : ℝ≥0} (hp : p ≤ 1) :
    (Matrix.rowStochastic.toKernel (iidTwoMatrix p hp)).Invariant (twoStatePMF p hp).toMeasure := by
  rw [Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  ext y
  have h0 : (twoStatePMF p hp 0).toNNReal = p := by simp [twoStatePMF_apply_zero]
  have h1 : (twoStatePMF p hp 1).toNNReal = 1 - p := by simp [twoStatePMF_apply_one]
  rcases fin2_cases y with rfl | rfl
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, h0, h1, iidTwoMatrix_val_apply,
      ↓reduceIte]
    rw [← add_mul, add_tsub_cancel_of_le hp, one_mul]
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, h0, h1, iidTwoMatrix_val_apply,
      one_ne_zero, ↓reduceIte]
    rw [← add_mul, add_tsub_cancel_of_le hp, one_mul]

private lemma iidTwoMatrix_pow_succ {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ) :
    (iidTwoMatrix p hp).val ^ (n + 1) = (iidTwoMatrix p hp).val := by
  induction n with
  | zero => rw [pow_one]
  | succ n ih =>
      rw [pow_succ, ih]
      refine Matrix.ext fun i j => ?_
      rcases fin2_cases j with rfl | rfl
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, iidTwoMatrix_val_apply, ↓reduceIte,
          one_ne_zero]
        rw [← add_mul, add_tsub_cancel_of_le hp, one_mul]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, iidTwoMatrix_val_apply, one_ne_zero,
          ↓reduceIte]
        rw [← add_mul, add_tsub_cancel_of_le hp, one_mul]

theorem iidTwoMatrix_isMixingTime {p : ℝ≥0} (hp : p ≤ 1) (g : ℝ → Fin 2 → ℝ) {α : ℝ}
    (hα : 0 ≤ α) :
    IsMixingTime g (Matrix.rowStochastic.toKernel (iidTwoMatrix p hp))
      (twoStatePMF p hp).toMeasure α 1 := by
  intro θ x t ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm 1 m, condExpKernelOp_def, meanOp_def]
  have hpow : (Matrix.rowStochastic.toKernel (iidTwoMatrix p hp) ^ (m + 1)) x =
      (twoStatePMF p hp).toMeasure := by
    rw [← Matrix.rowStochastic.toKernel_pow]
    refine Measure.ext_of_singleton fun y => ?_
    rw [Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow,
      iidTwoMatrix_pow_succ hp m, ← Matrix.rowStochastic.toKernel_apply_singleton,
      iidTwoMatrix_toKernel_eq, Kernel.const_apply]
  rw [hpow, sub_self, norm_zero]
  exact mul_nonneg hα (by positivity)

theorem iid_zero_integral_eq {p : ℝ≥0} (hp : p ≤ 1) (F : Fin 2 → ℝ) :
    let κ := Matrix.rowStochastic.toKernel (iidTwoMatrix p hp)
    let P := markovChainLaw (twoStatePMF p hp).toMeasure κ
    ∫ ω, F (ω 0) ∂P = (p : ℝ) * F 0 + (1 - (p : ℝ)) * F 1 := by
  intro κ P
  have h0_meas : Measurable (fun ω : ℕ → Fin 2 => ω 0) := measurable_pi_apply 0
  have hmap : ∫ y, F y ∂(P.map fun ω => ω 0) = ∫ ω, F (ω 0) ∂P :=
    integral_map h0_meas.aemeasurable (measurable_of_finite _).aestronglyMeasurable
  rw [← hmap, show P = markovChainLaw (twoStatePMF p hp).toMeasure κ from rfl,
    markovChainLaw_map_eval_zero, integral_fintype Integrable.of_finite]
  simp only [Fin.sum_univ_two, Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    twoStatePMF_toReal_zero hp, twoStatePMF_toReal_one hp, smul_eq_mul]

theorem iid_prefix_integral_eq {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ)
    (F : (Fin (n + 1) → Fin 2) → Fin 2 → ℝ) :
    let κ := Matrix.rowStochastic.toKernel (iidTwoMatrix p hp)
    let P := markovChainLaw (twoStatePMF p hp).toMeasure κ
    ∫ ω, F (fun i : Fin (n + 1) => ω i.1) (ω (n + 1)) ∂P =
      ∫ ω, ((p : ℝ) * F (fun i : Fin (n + 1) => ω i.1) 0 +
        (1 - (p : ℝ)) * F (fun i : Fin (n + 1) => ω i.1) 1) ∂P := by
  intro κ P
  have hprefix_meas : Measurable (fun (ω : ℕ → Fin 2) (i : Fin (n + 1)) => ω i.1) := by
    fun_prop
  have hpair_meas : Measurable (fun ω : ℕ → Fin 2 =>
      ((fun i : Fin (n + 1) => ω i.1), ω (n + 1))) :=
    hprefix_meas.prodMk (measurable_pi_apply (n + 1))
  have hlaw : P.map (fun ω => ((fun i : Fin (n + 1) => ω i.1), ω (n + 1))) =
      (P.map (fun ω (i : Fin (n + 1)) => ω i.1)).prod (twoStatePMF p hp).toMeasure := by
    have hcomap : κ.comap (fun w : Fin (n + 1) → Fin 2 => w (Fin.last n))
        (measurable_pi_apply (Fin.last n)) =
        Kernel.const (Fin (n + 1) → Fin 2) (twoStatePMF p hp).toMeasure := by
      ext1 w; simp [Kernel.comap_apply, κ, iidTwoMatrix_toKernel_eq]
    rw [show P = markovChainLaw (twoStatePMF p hp).toMeasure κ from rfl,
      markovChainLaw_map_prefix_succ_eq_compProd, hcomap, Measure.compProd_const]
  have hL : ∫ ω, F (fun i : Fin (n + 1) => ω i.1) (ω (n + 1)) ∂P =
      ∫ q : (Fin (n + 1) → Fin 2) × Fin 2, F q.1 q.2 ∂
        ((P.map (fun ω (i : Fin (n + 1)) => ω i.1)).prod (twoStatePMF p hp).toMeasure) := by
    rw [← hlaw, integral_map hpair_meas.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  have hM : ∫ q : (Fin (n + 1) → Fin 2) × Fin 2, F q.1 q.2 ∂
        ((P.map (fun ω (i : Fin (n + 1)) => ω i.1)).prod (twoStatePMF p hp).toMeasure) =
      ∫ w : Fin (n + 1) → Fin 2, ((p : ℝ) * F w 0 + (1 - (p : ℝ)) * F w 1) ∂
        (P.map (fun ω (i : Fin (n + 1)) => ω i.1)) := by
    rw [integral_prod _ Integrable.of_finite]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [integral_fintype Integrable.of_finite]
    simp only [Fin.sum_univ_two, Measure.real_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      twoStatePMF_toReal_zero hp, twoStatePMF_toReal_one hp, smul_eq_mul]
  rw [hL, hM, integral_map hprefix_meas.aemeasurable (measurable_of_finite _).aestronglyMeasurable]

theorem delayAdaptiveSeq_prefix {α ε : ℝ} (g : ℝ → Fin 2 → ℝ) (θ₀ : ℝ) (τ : ℕ → ℕ)
    (t : ℕ) (o₁ o₂ : ℕ → Fin 2) (ho : ∀ j < t, o₁ j = o₂ j) :
    delayAdaptiveSeq α ε g θ₀ τ o₁ t = delayAdaptiveSeq α ε g θ₀ τ o₂ t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      rcases t with _ | t
      · simp
      · rw [delayAdaptiveSeq_succ, delayAdaptiveSeq_succ]
        have ht : delayAdaptiveSeq α ε g θ₀ τ o₁ t = delayAdaptiveSeq α ε g θ₀ τ o₂ t :=
          ih t (Nat.lt_succ_self t) fun j hj => ho j (hj.trans (Nat.lt_succ_self t))
        have hdel : delayAdaptiveSeq α ε g θ₀ τ o₁ (t - τ t) =
            delayAdaptiveSeq α ε g θ₀ τ o₂ (t - τ t) :=
          ih (t - τ t) (Nat.lt_succ_of_le (Nat.sub_le t (τ t))) fun j hj =>
            ho j (hj.trans_le (Nat.le_succ_of_le (Nat.sub_le t (τ t))))
        have ho_del : o₁ (t - τ t) = o₂ (t - τ t) :=
          ho (t - τ t) (Nat.lt_succ_of_le (Nat.sub_le t (τ t)))
        rw [ht, hdel, ho_del]

end TwoStateChains

section CounterexampleThm3

private noncomputable def pickyG (θ : ℝ) (y : Fin 2) : ℝ :=
  if y = 0 then -(1 / 2 : ℝ) * θ - 1 / 2 else -(1 / 2 : ℝ) * θ + 7 / 2

private lemma pickyG_lip : IsLipschitzGrowth pickyG 1 4 := by
  refine ⟨one_pos, by norm_num, fun θ₁ θ₂ y => ?_, fun θ y => ?_⟩
  · rcases fin2_cases y with rfl | rfl
    · simp only [pickyG, ↓reduceIte, Real.norm_eq_abs, one_mul]
      rw [show (-(1 / 2 : ℝ) * θ₁ - 1 / 2) - (-(1 / 2 : ℝ) * θ₂ - 1 / 2) =
        -(1 / 2 : ℝ) * (θ₁ - θ₂) by ring, abs_mul]
      norm_num; nlinarith [abs_nonneg (θ₁ - θ₂)]
    · simp only [pickyG, one_ne_zero, ↓reduceIte, Real.norm_eq_abs, one_mul]
      rw [show (-(1 / 2 : ℝ) * θ₁ + 7 / 2) - (-(1 / 2 : ℝ) * θ₂ + 7 / 2) =
        -(1 / 2 : ℝ) * (θ₁ - θ₂) by ring, abs_mul]
      norm_num; nlinarith [abs_nonneg (θ₁ - θ₂)]
  · rcases fin2_cases y with rfl | rfl
    · simp only [pickyG, ↓reduceIte, Real.norm_eq_abs, one_mul]
      have h1 := abs_add_le (-(1 / 2 : ℝ) * θ) (-(1 / 2 : ℝ))
      rw [← sub_eq_add_neg, abs_mul] at h1
      norm_num at h1 ⊢; linarith [abs_nonneg θ]
    · simp only [pickyG, one_ne_zero, ↓reduceIte, Real.norm_eq_abs, one_mul]
      have h1 := abs_add_le (-(1 / 2 : ℝ) * θ) (7 / 2 : ℝ)
      rw [abs_mul] at h1
      norm_num at h1 ⊢; linarith [abs_nonneg θ]

private lemma pickyG_meanOp (hp : (7 / 8 : ℝ≥0) ≤ 1) (θ : ℝ) :
    meanOp pickyG (twoStatePMF (7 / 8) hp).toMeasure θ = -(1 / 2 : ℝ) * θ := by
  rw [meanOp_def, integral_fintype Integrable.of_finite]
  simp only [Fin.sum_univ_two, Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    twoStatePMF_toReal_zero hp, twoStatePMF_toReal_one hp, smul_eq_mul, pickyG,
    ↓reduceIte, one_ne_zero]
  norm_num; ring

private noncomputable def pickyTwoStep (α θ : ℝ) (y : Fin 2) : ℝ :=
  let θ₁ := θ + α * pickyG θ y
  if |θ₁ - θ| ≤ α then θ₁ + α * pickyG θ y else θ₁

private lemma picky_twoStep_eq {α : ℝ} (hα : 0 ≤ α) (o : ℕ → Fin 2) (k : ℕ) :
    delayAdaptiveSeq α α pickyG 0 (fun t => t % 2) o (2 * (k + 1)) =
      pickyTwoStep α (delayAdaptiveSeq α α pickyG 0 (fun t => t % 2) o (2 * k)) (o (2 * k)) := by
  set θ₀ := delayAdaptiveSeq α α pickyG 0 (fun t => t % 2) o (2 * k)
  have h1 : delayAdaptiveSeq α α pickyG 0 (fun t => t % 2) o (2 * k + 1) =
      θ₀ + α * pickyG θ₀ (o (2 * k)) := by
    rw [delayAdaptiveSeq_succ]
    have hmod : 2 * k % 2 = 0 := Nat.mul_mod_right 2 k
    simp only [θ₀, hmod, Nat.sub_zero, sub_self, norm_zero, hα, ↓reduceIte, smul_eq_mul]
  have hmod1 : (2 * k + 1) % 2 = 1 := by omega
  have hsub1 : (2 * k + 1) - (2 * k + 1) % 2 = 2 * k := by omega
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, delayAdaptiveSeq_succ, hsub1, h1]
  simp only [Real.norm_eq_abs, smul_eq_mul, pickyTwoStep]
  rfl

private lemma picky_in_interval {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 10)
    (hlo : -1 ≤ θ) (hhi : θ ≤ 7) (y : Fin 2) :
    -1 ≤ pickyTwoStep α θ y ∧ pickyTwoStep α θ y ≤ 7 := by
  rcases fin2_cases y with rfl | rfl
  · simp only [pickyTwoStep, pickyG, ↓reduceIte]; split_ifs <;> constructor <;> nlinarith
  · simp only [pickyTwoStep, pickyG, one_ne_zero, ↓reduceIte]
    split_ifs <;> constructor <;> nlinarith

private lemma picky_interval_seq {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 10)
    (o : ℕ → Fin 2) (k : ℕ) :
    -1 ≤ delayAdaptiveSeq α α pickyG 0 (fun t => t % 2) o (2 * k) ∧
      delayAdaptiveSeq α α pickyG 0 (fun t => t % 2) o (2 * k) ≤ 7 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [picky_twoStep_eq hα0 o k]
      exact picky_in_interval hα0 hα1 ih.1 ih.2 (o (2 * k))

private lemma picky_lyapunov_step {α θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 10)
    (hlo : -1 ≤ θ) (hhi : θ ≤ 7) :
    (7 / 8 : ℝ) * (pickyTwoStep α θ 0 + 7 / 15) ^ 2 +
        (1 / 8 : ℝ) * (pickyTwoStep α θ 1 + 7 / 15) ^ 2 ≤
      (1 - 5 * α / 8) * (θ + 7 / 15) ^ 2 + 16 * α ^ 2 := by
  simp only [pickyTwoStep, pickyG, ↓reduceIte, one_ne_zero]
  have habs_iff (v : ℝ) : |(θ + α * v) - θ| ≤ α ↔ |v| ≤ 1 := by
    rw [show (θ + α * v) - θ = α * v by ring, abs_mul, abs_of_pos hα0]
    exact mul_le_iff_le_one_right hα0
  have hsqz : 0 ≤ (θ + 7 / 15) ^ 2 := sq_nonneg _
  have hαz : 0 ≤ α * (θ + 7 / 15) ^ 2 := mul_nonneg hα0.le hsqz
  have hα2z : 0 ≤ α ^ 2 * (θ + 7 / 15) ^ 2 := mul_nonneg (sq_nonneg α) hsqz
  split_ifs with h0 h1 h1
  · rw [habs_iff] at h0 h1
    have ht0 : θ ≤ 1 := by linarith [(abs_le.mp h0).1]
    have ht1 : 5 ≤ θ := by linarith [(abs_le.mp h1).2]
    linarith
  · rw [habs_iff] at h0
    have hz_bd : (θ + 7 / 15) ^ 2 ≤ 64 := by nlinarith
    have hrem : (7 / 8 : ℝ) * (((1 - α) * (θ + 7 / 15) - 8 * α / 15) ^ 2) +
          (1 / 8 : ℝ) * (((1 - α / 2) * (θ + 7 / 15) + 56 * α / 15) ^ 2) -
        ((1 - 5 * α / 8) * (θ + 7 / 15) ^ 2) =
        -(5 / 4 : ℝ) * α * (θ + 7 / 15) ^ 2 + (29 / 32 : ℝ) * α ^ 2 * (θ + 7 / 15) ^ 2 +
          (7 / 15 : ℝ) * α ^ 2 * (θ + 7 / 15) + (448 / 225 : ℝ) * α ^ 2 := by ring
    have heq0 : θ + α * (-(1 / 2) * θ - 1 / 2) + α * (-(1 / 2) * θ - 1 / 2) + 7 / 15 =
        (1 - α) * (θ + 7 / 15) - 8 * α / 15 := by ring
    have heq1 : θ + α * (-(1 / 2) * θ + 7 / 2) + 7 / 15 =
        (1 - α / 2) * (θ + 7 / 15) + 56 * α / 15 := by ring
    rw [heq0, heq1]
    have h1 : (29 / 32 : ℝ) * α ^ 2 * (θ + 7 / 15) ^ 2 ≤
        (29 / 320 : ℝ) * α * (θ + 7 / 15) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hα1 (mul_nonneg hα0.le hsqz); linarith
    have h2 : (7 / 15 : ℝ) * α ^ 2 * (θ + 7 / 15) ≤ 4 * α ^ 2 := by
      have : θ + 7 / 15 ≤ 8 := by linarith
      nlinarith [sq_nonneg α]
    nlinarith [sq_nonneg α]
  · rw [habs_iff] at h1
    have hge5 : 5 ≤ θ := by linarith [(abs_le.mp h1).2]
    have heq0 : θ + α * (-(1 / 2) * θ - 1 / 2) + 7 / 15 =
        (1 - α / 2) * (θ + 7 / 15) - 4 * α / 15 := by ring
    have heq1 : θ + α * (-(1 / 2) * θ + 7 / 2) + α * (-(1 / 2) * θ + 7 / 2) + 7 / 15 =
        (1 - α) * (θ + 7 / 15) + 112 * α / 15 := by ring
    rw [heq0, heq1]
    have hrem : (7 / 8 : ℝ) * ((1 - α / 2) * (θ + 7 / 15) - 4 * α / 15) ^ 2 +
          (1 / 8 : ℝ) * ((1 - α) * (θ + 7 / 15) + 112 * α / 15) ^ 2 -
        (1 - 5 * α / 8) * (θ + 7 / 15) ^ 2 =
        α * (-(1 / 2 : ℝ) * (θ + 7 / 15) ^ 2 + (7 / 5 : ℝ) * (θ + 7 / 15)) +
          α ^ 2 * ((11 / 32 : ℝ) * (θ + 7 / 15) ^ 2 - (49 / 30 : ℝ) * (θ + 7 / 15) +
            1582 / 225) := by ring
    have hlin : -(1 / 2 : ℝ) * (θ + 7 / 15) ^ 2 + (7 / 5 : ℝ) * (θ + 7 / 15) ≤ 0 := by
      have hp1 : 0 ≤ θ + 7 / 15 := by linarith
      nlinarith
    have h1' : α * (-(1 / 2 : ℝ) * (θ + 7 / 15) ^ 2 + (7 / 5 : ℝ) * (θ + 7 / 15)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα0.le hlin
    have h2 : (11 / 32 : ℝ) * (θ + 7 / 15) ^ 2 - (49 / 30 : ℝ) * (θ + 7 / 15) + 1582 / 225 ≤
        16 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg α)]
  · rw [habs_iff] at h0 h1; push Not at h0 h1
    have hgt1 : 1 < θ := by
      rcases lt_abs.mp h0 with ha | hb <;> linarith
    have hlt5 : θ < 5 := by
      rcases lt_abs.mp h1 with ha | hb <;> linarith
    have heq0 : θ + α * (-(1 / 2) * θ - 1 / 2) + 7 / 15 =
        (1 - α / 2) * (θ + 7 / 15) - 4 * α / 15 := by ring
    have heq1 : θ + α * (-(1 / 2) * θ + 7 / 2) + 7 / 15 =
        (1 - α / 2) * (θ + 7 / 15) + 56 * α / 15 := by ring
    rw [heq0, heq1]
    have hrem : (7 / 8 : ℝ) * ((1 - α / 2) * (θ + 7 / 15) - 4 * α / 15) ^ 2 +
          (1 / 8 : ℝ) * ((1 - α / 2) * (θ + 7 / 15) + 56 * α / 15) ^ 2 -
        (1 - 5 * α / 8) * (θ + 7 / 15) ^ 2 =
        α * (-(3 / 8 : ℝ) * (θ + 7 / 15) ^ 2 + (7 / 15 : ℝ) * (θ + 7 / 15)) +
          α ^ 2 * ((1 / 4 : ℝ) * (θ + 7 / 15) ^ 2 - (7 / 30 : ℝ) * (θ + 7 / 15) +
            406 / 225) := by ring
    have hlin : -(3 / 8 : ℝ) * (θ + 7 / 15) ^ 2 + (7 / 15 : ℝ) * (θ + 7 / 15) ≤
        -(1 / 20 : ℝ) * (θ + 7 / 15) ^ 2 := by
      have hsub : -(3 / 8 : ℝ) * (θ + 7 / 15) ^ 2 + (7 / 15 : ℝ) * (θ + 7 / 15) +
          (1 / 20 : ℝ) * (θ + 7 / 15) ^ 2 =
          (θ + 7 / 15) * ((7 / 15 : ℝ) - (13 / 40 : ℝ) * (θ + 7 / 15)) := by ring
      have hp1 : 0 < θ + 7 / 15 := by linarith
      have hp2 : (7 / 15 : ℝ) - (13 / 40 : ℝ) * (θ + 7 / 15) ≤ 0 := by linarith
      nlinarith
    have h1' : α * (-(3 / 8 : ℝ) * (θ + 7 / 15) ^ 2 + (7 / 15 : ℝ) * (θ + 7 / 15)) ≤
        -(1 / 20 : ℝ) * α * (θ + 7 / 15) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hlin hα0.le]
    have h2 : (1 / 4 : ℝ) * α ^ 2 * (θ + 7 / 15) ^ 2 ≤ (1 / 40 : ℝ) * α * (θ + 7 / 15) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hα1 hαz; linarith
    have h3 : -(7 / 30 : ℝ) * (θ + 7 / 15) + 406 / 225 ≤ 16 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg α)]

/-- Counterexample to `thm:picky` (`main.tex:753-780`): even on an i.i.d. 2-state Markov chain
satisfying Assumptions 1–4 and all Appendix A normalizations (`L ≥ 1`, `σ ≥ max{‖θ₀‖, ‖θ*‖}`,
`μ < 1`, `τMix ≥ 1`), for every proposed universal constant `C₂ ≥ 1` and `K > 0`, there exist
`α ≤ μ / (C₂ L² τMix)` (with `ε = α`) and `T ≥ τMix` whose MSE exceeds the claimed bound. -/
theorem counterexample_thm_picky :
    ∀ C₂ : ℝ, 1 ≤ C₂ → ∀ K : ℝ, 0 < K →
      ∃ (M : Matrix.rowStochastic ℝ≥0 (Fin 2)) (π : PMF (Fin 2)) (g : ℝ → Fin 2 → ℝ)
        (θ₀ θStar μ L σ : ℝ) (τMix : ℕ) (τ : ℕ → ℕ) (τMax : ℕ) (α : ℝ) (T : ℕ),
        let κ := Matrix.rowStochastic.toKernel M
        let P := markovChainLaw π.toMeasure κ
        let o : ℕ → (ℕ → Fin 2) → Fin 2 := fun n ω => ω n
        IsMarkovChain Filtration.piLE o κ P ∧
          κ.IsIrreducible Measure.count ∧ κ.IsAperiodic ∧ κ.Invariant π.toMeasure ∧
          IsSARoot g π.toMeasure θStar ∧ IsStronglyMonotone g π.toMeasure θStar μ ∧
          μ < 1 ∧ IsLipschitzGrowth g L σ ∧ 1 ≤ L ∧ 1 ≤ σ ∧
          ‖θ₀‖ ≤ σ ∧ ‖θStar‖ ≤ σ ∧ IsBoundedDelay τ τMax ∧
          1 ≤ τMix ∧ IsMixingTime g κ π.toMeasure α τMix ∧
          0 < α ∧ α ≤ μ / (C₂ * L ^ 2 * (τMix : ℝ)) ∧ τMix ≤ T ∧
          (Real.exp (-α * μ * (T : ℝ) / (4 * (avgDelay τ T + 1))) +
              L ^ 2 * α * (τMix : ℝ) / μ) * K * σ ^ 2 <
            ∫ ω, ‖delayAdaptiveSeq α α g θ₀ τ (fun s => o s ω) T - θStar‖ ^ 2 ∂P := by
  intro C₂ hC₂ K hK
  have hp : (7 / 8 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have hp0 : (0 : ℝ≥0) < 7 / 8 := by rw [← NNReal.coe_lt_coe]; norm_num
  have hp1 : (7 / 8 : ℝ≥0) < 1 := by rw [← NNReal.coe_lt_coe]; norm_num
  let M := iidTwoMatrix (7 / 8) hp
  let π := twoStatePMF (7 / 8) hp
  let κ := Matrix.rowStochastic.toKernel M
  let P := markovChainLaw π.toMeasure κ
  let τ : ℕ → ℕ := fun t => t % 2
  let α : ℝ := min (1 / (2 * C₂)) (min (1 / 11520) (1 / (14400 * K)))
  have hα_pos : 0 < α := by positivity
  have hα_C2 : α ≤ (1 / 2) / (C₂ * 1 ^ 2 * ((1 : ℕ) : ℝ)) := by
    refine (min_le_left _ _).trans_eq ?_; norm_num; ring
  have hα_10 : α ≤ 1 / 10 := (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
  have hα_11520 : α ≤ 1 / 11520 := (min_le_right _ _).trans (min_le_left _ _)
  have hα_K : α ≤ 1 / (14400 * K) := (min_le_right _ _).trans (min_le_right _ _)
  let k : ℕ := Nat.ceil (8 * max 10 (7200 * K) / α) + 1
  have hk1 : 1 ≤ k := Nat.le_add_left 1 _
  have hM_arg : 8 * max 10 (7200 * K) / α ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 1)
  have hαk : max 10 (7200 * K) ≤ α * (k : ℝ) / 8 := by
    have := mul_le_mul_of_nonneg_left hM_arg hα_pos.le
    rw [mul_div_cancel₀ _ hα_pos.ne'] at this
    linarith
  have hmean : ∀ θ, meanOp pickyG π.toMeasure θ = -(1 / 2 : ℝ) * θ := pickyG_meanOp hp
  have hroot : IsSARoot pickyG π.toMeasure 0 := by rw [isSARoot_iff, hmean]; norm_num
  have hmono : IsStronglyMonotone pickyG π.toMeasure 0 (1 / 2) := by
    refine ⟨by norm_num, fun θ => ?_⟩
    rw [hmean, hmean, sub_zero, mul_zero, sub_zero,
      show -(1 / 2 : ℝ) * θ = (-(1 / 2 : ℝ)) • θ from rfl, real_inner_smul_right,
      real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hτ : IsBoundedDelay τ 1 := fun t =>
    ⟨Nat.mod_le t 2, Nat.le_of_lt_succ (Nat.mod_lt t two_pos)⟩
  have hMix : IsMixingTime pickyG κ π.toMeasure α 1 :=
    iidTwoMatrix_isMixingTime hp pickyG hα_pos.le
  refine ⟨M, π, pickyG, 0, 0, 1 / 2, 1, 4, 1, τ, 1, α, 2 * k,
    isMarkovChain_markovChainLaw π.toMeasure κ,
    iidTwoMatrix_isIrreducible hp0 hp1, iidTwoMatrix_isAperiodic hp0 hp1,
    iidTwoMatrix_invariant hp, hroot, hmono, by norm_num, pickyG_lip,
    le_rfl, by norm_num, by norm_num, by norm_num, hτ, le_rfl, hMix,
    hα_pos, hα_C2, by omega, ?_⟩
  let r : ℝ := 1 - 5 * α / 8
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  let Φ : ℕ → ℝ := fun m => ∫ ω, (delayAdaptiveSeq α α pickyG 0 τ (fun s => ω s) (2 * m) +
    7 / 15) ^ 2 ∂P
  have hΦ_int : ∀ m, Integrable
      (fun ω => (delayAdaptiveSeq α α pickyG 0 τ (fun s => ω s) (2 * m) + 7 / 15) ^ 2) P :=
    fun m => by
      have hsm := (stronglyMeasurable_delayAdaptiveSeq
        (isMarkovChain_markovChainLaw π.toMeasure κ).adapted pickyG_lip
        (fun θ => (measurable_of_finite _).stronglyMeasurable) α α 0 τ (2 * m)).mono
        (Filtration.le _ _)
      have hsq := integrable_delayAdaptiveSeq_norm_sq (P := P)
        (isMarkovChain_markovChainLaw π.toMeasure κ).adapted pickyG_lip
        (fun θ => (measurable_of_finite _).stronglyMeasurable) α α 0 τ (2 * m)
      have hneg := delayAdaptive_integrable_sub_const_sq hsm hsq (-(7 / 15 : ℝ))
      simpa only [sub_neg_eq_add, Real.norm_eq_abs, sq_abs] using hneg
  have hΦ_rec : ∀ m, Φ (m + 1) ≤ r * Φ m + 16 * α ^ 2 := fun m => by
    dsimp only [Φ]
    have hpt_eq : (fun ω : ℕ → Fin 2 =>
          (delayAdaptiveSeq α α pickyG 0 τ (fun s => ω s) (2 * (m + 1)) + 7 / 15) ^ 2) =
        fun ω : ℕ → Fin 2 => (pickyTwoStep α
          (delayAdaptiveSeq α α pickyG 0 τ (fun s => ω s) (2 * m)) (ω (2 * m)) + 7 / 15) ^ 2 :=
      funext fun ω => by rw [picky_twoStep_eq hα_pos.le (fun s => ω s) m]
    rw [hpt_eq]
    cases m with
    | zero =>
        simp only [Nat.mul_zero, delayAdaptiveSeq_zero]
        rw [iid_zero_integral_eq hp fun y => (pickyTwoStep α 0 y + 7 / 15) ^ 2]
        have hstep := picky_lyapunov_step hα_pos hα_10 (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num)
        have h78 : ((7 / 8 : ℝ≥0) : ℝ) = 7 / 8 := by norm_num
        rw [h78]
        simp only [zero_add, integral_const, Measure.real_def, measure_univ,
          ENNReal.toReal_one, smul_eq_mul, one_mul]
        dsimp only [r]
        norm_num at hstep ⊢; linarith [hstep]
    | succ m =>
        let n := 2 * m + 1
        let extW : (Fin (n + 1) → Fin 2) → ℕ → Fin 2 := fun w s =>
          if h : s < n + 1 then w ⟨s, h⟩ else 0
        let fn : (Fin (n + 1) → Fin 2) → ℝ := fun w =>
          delayAdaptiveSeq α α pickyG 0 τ (extW w) (n + 1)
        have hfn_eq : ∀ ω : ℕ → Fin 2,
            delayAdaptiveSeq α α pickyG 0 τ (fun s => ω s) (2 * (m + 1)) =
              fn (fun i : Fin (n + 1) => ω i.1) := fun ω => by
          rw [show 2 * (m + 1) = n + 1 by omega]
          exact delayAdaptiveSeq_prefix pickyG 0 τ (n + 1) _ _ fun j hj => by
            simp only [extW]; split_ifs; rfl
        have hL_eq : (fun ω : ℕ → Fin 2 => (pickyTwoStep α (delayAdaptiveSeq α α pickyG 0 τ
            (fun s => ω s) (2 * (m + 1))) (ω (2 * (m + 1))) + 7 / 15) ^ 2) =
            fun ω : ℕ → Fin 2 => (pickyTwoStep α (fn (fun i : Fin (n + 1) => ω i.1))
              (ω (n + 1)) + 7 / 15) ^ 2 := funext fun ω => by
          rw [hfn_eq ω, show 2 * (m + 1) = n + 1 by omega]
        rw [hL_eq, iid_prefix_integral_eq hp n
          (fun w y => (pickyTwoStep α (fn w) y + 7 / 15) ^ 2)]
        have hR_eq : (fun ω : ℕ → Fin 2 => ((7 / 8 : ℝ≥0) : ℝ) *
              (pickyTwoStep α (fn (fun i : Fin (n + 1) => ω i.1)) 0 + 7 / 15) ^ 2 +
            (1 - ((7 / 8 : ℝ≥0) : ℝ)) *
              (pickyTwoStep α (fn (fun i : Fin (n + 1) => ω i.1)) 1 + 7 / 15) ^ 2) =
            fun ω : ℕ → Fin 2 => (7 / 8 : ℝ) * (pickyTwoStep α
              (delayAdaptiveSeq α α pickyG 0 τ (fun s => ω s) (2 * (m + 1))) 0 + 7 / 15) ^ 2 +
            (1 / 8 : ℝ) * (pickyTwoStep α
              (delayAdaptiveSeq α α pickyG 0 τ (fun s => ω s) (2 * (m + 1))) 1 + 7 / 15) ^ 2 :=
          funext fun ω => by rw [← hfn_eq ω]; norm_num
        rw [hR_eq]
        have hLHS_int : Integrable (fun ω =>
            (7 / 8 : ℝ) * (pickyTwoStep α
              (delayAdaptiveSeq α α pickyG 0 τ (fun s => ω s) (2 * (m + 1))) 0 + 7 / 15) ^ 2 +
            (1 / 8 : ℝ) * (pickyTwoStep α
              (delayAdaptiveSeq α α pickyG 0 τ (fun s => ω s) (2 * (m + 1))) 1 + 7 / 15) ^ 2)
            P := by
          have hfin : (fun ω : ℕ → Fin 2 => (7 / 8 : ℝ) * (pickyTwoStep α
              (fn (fun i : Fin (n + 1) => ω i.1)) 0 + 7 / 15) ^ 2 +
            (1 / 8 : ℝ) * (pickyTwoStep α
              (fn (fun i : Fin (n + 1) => ω i.1)) 1 + 7 / 15) ^ 2) =
              fun ω : ℕ → Fin 2 => (7 / 8 : ℝ) * (pickyTwoStep α
                (delayAdaptiveSeq α α pickyG 0 τ (fun s => ω s) (2 * (m + 1))) 0 + 7 / 15) ^ 2 +
              (1 / 8 : ℝ) * (pickyTwoStep α
                (delayAdaptiveSeq α α pickyG 0 τ (fun s => ω s) (2 * (m + 1))) 1 + 7 / 15) ^ 2 :=
            funext fun ω => by rw [← hfn_eq ω]
          rw [← hfin]
          refine Integrable.of_bound ?_ 256 ?_
          · exact ((measurable_of_finite (fun w : Fin (n + 1) → Fin 2 =>
              (7 / 8 : ℝ) * (pickyTwoStep α (fn w) 0 + 7 / 15) ^ 2 +
              (1 / 8 : ℝ) * (pickyTwoStep α (fn w) 1 + 7 / 15) ^ 2)).comp (by fun_prop :
              Measurable fun (ω : ℕ → Fin 2) (i : Fin (n + 1)) => ω i.1)).aestronglyMeasurable
          · refine Eventually.of_forall fun ω => ?_
            rw [← hfn_eq ω]
            have hbd := picky_interval_seq hα_pos.le hα_10 (fun s => ω s) (m + 1)
            have hi0 := picky_in_interval hα_pos.le hα_10 hbd.1 hbd.2 0
            have hi1 := picky_in_interval hα_pos.le hα_10 hbd.1 hbd.2 1
            rw [Real.norm_of_nonneg (by positivity)]
            let θm := delayAdaptiveSeq α α pickyG 0 (fun t => t % 2) (fun s => ω s) (2 * (m + 1))
            nlinarith [sq_nonneg (pickyTwoStep α θm 0 + 7 / 15),
              sq_nonneg (pickyTwoStep α θm 1 + 7 / 15)]
        have hRHS_int := ((hΦ_int (m + 1)).const_mul r).add (integrable_const (16 * α ^ 2))
        refine (integral_mono hLHS_int hRHS_int fun ω => ?_).trans_eq ?_
        · simp only [Pi.add_apply]
          have hbd := picky_interval_seq hα_pos.le hα_10 (fun s => ω s) (m + 1)
          exact picky_lyapunov_step hα_pos hα_10 hbd.1 hbd.2
        · rw [integral_add' ((hΦ_int (m + 1)).const_mul r) (integrable_const _),
            integral_const_mul, integral_const, Measure.real_def, measure_univ,
            ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hΦ_bound : Φ k ≤ r ^ k * (49 / 225) + 128 * α / 5 := by
    have hF : r * (128 * α / 5) + 16 * α ^ 2 ≤ 128 * α / 5 := by dsimp [r]; linarith
    have hrec : ∀ m, Φ m ≤ r ^ m * Φ 0 + 128 * α / 5 := fun m => by
      induction m with
      | zero => simp only [pow_zero, one_mul, le_add_iff_nonneg_right]; positivity
      | succ m ih =>
          have h1 := (hΦ_rec m).trans (add_le_add (mul_le_mul_of_nonneg_left ih hr0) le_rfl)
          have h2 : r * (r ^ m * Φ 0 + 128 * α / 5) + 16 * α ^ 2 =
              r ^ (m + 1) * Φ 0 + (r * (128 * α / 5) + 16 * α ^ 2) := by rw [pow_succ']; ring
          linarith
    have hΦ0 : Φ 0 = 49 / 225 := by
      simp only [Φ, Nat.mul_zero, delayAdaptiveSeq_zero, zero_add, integral_const,
        Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      norm_num
    exact (hrec k).trans_eq (by rw [hΦ0])
  have hr_exp : r ^ k ≤ Real.exp (-(α * (k : ℝ) / 8)) := by
    have h1 : r ≤ Real.exp (-(5 * α / 8)) := by
      simpa [r, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(5 * α / 8))
    calc r ^ k ≤ (Real.exp (-(5 * α / 8))) ^ k := pow_le_pow_left₀ hr0 h1 k
      _ = Real.exp (-(5 * α * (k : ℝ) / 8)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(α * (k : ℝ) / 8)) := Real.exp_le_exp.mpr (by nlinarith)
  have hexp_inv : Real.exp (-(α * (k : ℝ) / 8)) ≤ 1 / (1 + α * (k : ℝ) / 8) := by
    have hpos : 0 < 1 + α * (k : ℝ) / 8 := by positivity
    have h1 := Real.add_one_le_exp (α * (k : ℝ) / 8)
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hpos (by linarith)
  have hexp_10 : Real.exp (-(α * (k : ℝ) / 8)) ≤ 1 / 10 := by
    have h1 : 10 ≤ 1 + α * (k : ℝ) / 8 := by linarith [le_max_left (10 : ℝ) (7200 * K)]
    exact hexp_inv.trans (one_div_le_one_div_of_le (by norm_num) h1)
  have hexp_K : Real.exp (-(α * (k : ℝ) / 8)) * (16 * K) ≤ 1 / 450 := by
    have h1 : 7200 * K ≤ 1 + α * (k : ℝ) / 8 := by linarith [le_max_right (10 : ℝ) (7200 * K)]
    have h2 : Real.exp (-(α * (k : ℝ) / 8)) ≤ 1 / (7200 * K) :=
      hexp_inv.trans (one_div_le_one_div_of_le (by positivity) h1)
    calc Real.exp (-(α * (k : ℝ) / 8)) * (16 * K)
        ≤ (1 / (7200 * K)) * (16 * K) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 1 / 450 := by field_simp; norm_num
  have hmse_lo : 1 / 20 ≤ ∫ ω, ‖delayAdaptiveSeq α α pickyG 0 τ (fun s => ω s) (2 * k) - 0‖ ^ 2
      ∂P := by
    have hdist_int := integrable_delayAdaptiveSeq_dist_sq (P := P)
      (isMarkovChain_markovChainLaw π.toMeasure κ).adapted pickyG_lip
      (fun θ => (measurable_of_finite _).stronglyMeasurable) α α 0 0 τ (2 * k)
    have hle := integral_mono (integrable_const (49 / 225 : ℝ))
      ((hdist_int.const_mul 2).add ((hΦ_int k).const_mul 2)) fun ω => by
      simp only [Pi.add_apply, sub_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (2 * delayAdaptiveSeq α α pickyG 0 τ (fun s => ω s) (2 * k) + 7 / 15)]
    rw [integral_add' (hdist_int.const_mul 2) ((hΦ_int k).const_mul 2), integral_const_mul,
      integral_const_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul] at hle
    have hrk : r ^ k * (49 / 225 : ℝ) ≤ 49 / 2250 := by nlinarith
    have hα_err : 128 * α / 5 ≤ 1 / 450 := by linarith
    dsimp only [Φ] at hΦ_bound
    simp only [sub_zero] at hle ⊢
    linarith
  have havg_le : avgDelay τ (2 * k) ≤ 1 := by
    rw [avgDelay_def, div_le_iff₀ (by positivity)]
    have hsum : ∑ t ∈ Finset.Icc 1 (2 * k), (τ t : ℝ) ≤ ∑ _t ∈ Finset.Icc 1 (2 * k), (1 : ℝ) :=
      Finset.sum_le_sum fun t _ => by
        simp only [τ]; exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt t two_pos)
    simpa only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
      one_mul, Nat.cast_mul, Nat.cast_ofNat] using hsum
  have hexp_rate : Real.exp (-α * (1 / 2) * ((2 * k : ℕ) : ℝ) / (4 * (avgDelay τ (2 * k) + 1))) ≤
      Real.exp (-(α * (k : ℝ) / 8)) := by
    refine Real.exp_le_exp.mpr ?_
    have hden_pos : 0 < 4 * (avgDelay τ (2 * k) + 1) := by linarith [avgDelay_nonneg τ (2 * k)]
    rw [show -α * (1 / 2 : ℝ) * ((2 * k : ℕ) : ℝ) / (4 * (avgDelay τ (2 * k) + 1)) =
      -(α * (1 / 2 : ℝ) * ((2 * k : ℕ) : ℝ) / (4 * (avgDelay τ (2 * k) + 1))) by ring,
      neg_le_neg_iff, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) hden_pos]
    push_cast
    nlinarith [havg_le, mul_nonneg hα_pos.le (Nat.cast_nonneg k)]
  have hRHS_1 : Real.exp (-α * (1 / 2) * ((2 * k : ℕ) : ℝ) / (4 * (avgDelay τ (2 * k) + 1))) *
      K * (4 : ℝ) ^ 2 ≤ 1 / 450 := by
    calc Real.exp (-α * (1 / 2) * ((2 * k : ℕ) : ℝ) / (4 * (avgDelay τ (2 * k) + 1))) * K *
          (4 : ℝ) ^ 2
        ≤ Real.exp (-(α * (k : ℝ) / 8)) * (16 * K) := by
          have := mul_le_mul_of_nonneg_right hexp_rate (show 0 ≤ 16 * K by positivity)
          linarith
      _ ≤ 1 / 450 := hexp_K
  have hRHS_2 : ((1 : ℝ) ^ 2 * α * ((1 : ℕ) : ℝ) / (1 / 2)) * K * (4 : ℝ) ^ 2 ≤ 1 / 450 := by
    have : ((1 : ℝ) ^ 2 * α * ((1 : ℕ) : ℝ) / (1 / 2)) * K * (4 : ℝ) ^ 2 = 32 * α * K := by
      norm_num; ring
    rw [this]
    have h32 : 32 * α * K ≤ 32 * (1 / (14400 * K)) * K := by gcongr
    have hsimp : 32 * (1 / (14400 * K)) * K = 1 / 450 := by field_simp; norm_num
    linarith
  have hRHS : (Real.exp (-α * (1 / 2) * ((2 * k : ℕ) : ℝ) / (4 * (avgDelay τ (2 * k) + 1))) +
      (1 : ℝ) ^ 2 * α * ((1 : ℕ) : ℝ) / (1 / 2)) * K * (4 : ℝ) ^ 2 ≤ 2 / 450 := by
    linarith
  exact hRHS.trans_lt (lt_of_lt_of_le (by norm_num) hmse_lo)

end CounterexampleThm3

end Papers.arxiv_2402_11800
