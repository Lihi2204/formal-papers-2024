module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Nicolo Dal Fabbro, Luca
   Schenato, Sanjeev Kulkarni, H. Vincent Poor, George J. Pappas, Hamed Hassani, Aritra Mitra,
   "Stochastic Approximation with Delayed Updates: Finite-Time Rates under Markovian Sampling",
   arXiv:2402.11800 (v3), https://arxiv.org/abs/2402.11800v3. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11800.ErrataSelectionBias

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Formalization Notes Counterexamples (`arXiv:2402.11800v3`)

Explicit compiling counterexamples on canonical Markov-chain (`TauCeti.Probability.markovChainLaw`,
`Matrix.rowStochastic`) and Euclidean carriers satisfying all standing assumptions of the paper:

1. `counterexample_lemma_tavg_iii`, `counterexample_lemma_tavg_ii`, and
   `counterexample_lemma_tavg_i`: counterexamples to `lemma:tavg` (iii), (ii), and (i)
   (`main.tex:2188-2198`; `counterexample_thm_picky` is in `ErrataSelectionBias.lean`).
2. `counterexample_lemma_srikant_ours_step` and `counterexample_lemma_srikant_ours_beta`:
   counterexamples to `lemma:lemmaSrikantOurs` (`main.tex:2178-2184`) under all standing and
   Appendix A/B.3 normalizations when `α * τ * L ≤ 1 / 4` is omitted or when `β = L * ε + L * σ`
   with `L < 1`.
3. `counterexample_initial_cond` and `counterexample_appendixA_wlog`: counterexamples to
   `eq:initial_cond` (`r_{τMix}² ≤ 3 σ²`, `main.tex:2693-2700`, even under all standing and
   Appendix A normalizations) and to Appendix A's WLOG normalizations (`L ≥ 1`, `μ < 1`,
   `main.tex:974-977`) under `Definition 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal Matrix InnerProductSpace Topology

namespace Papers.arxiv_2402_11800

section CounterexampleLemma10

private lemma fin2_cases (y : Fin 2) : y = 0 ∨ y = 1 :=
  match y with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private noncomputable def tavg3G (θ : ℝ) (y : Fin 2) : ℝ :=
  if y = 0 then -(1 / 2 : ℝ) * θ + 1 / 2 else -(1 / 2 : ℝ) * θ - 3 / 2

private lemma tavg3G_lip : IsLipschitzGrowth tavg3G 1 2 := by
  refine ⟨one_pos, by norm_num, fun θ₁ θ₂ y => ?_, fun θ y => ?_⟩
  · rcases fin2_cases y with rfl | rfl
    · simp only [tavg3G, ↓reduceIte, Real.norm_eq_abs, one_mul]
      rw [show (-(1 / 2 : ℝ) * θ₁ + 1 / 2) - (-(1 / 2 : ℝ) * θ₂ + 1 / 2) =
        -(1 / 2 : ℝ) * (θ₁ - θ₂) by ring, abs_mul]
      norm_num; nlinarith [abs_nonneg (θ₁ - θ₂)]
    · simp only [tavg3G, one_ne_zero, ↓reduceIte, Real.norm_eq_abs, one_mul]
      rw [show (-(1 / 2 : ℝ) * θ₁ - 3 / 2) - (-(1 / 2 : ℝ) * θ₂ - 3 / 2) =
        -(1 / 2 : ℝ) * (θ₁ - θ₂) by ring, abs_mul]
      norm_num; nlinarith [abs_nonneg (θ₁ - θ₂)]
  · rcases fin2_cases y with rfl | rfl
    · simp only [tavg3G, ↓reduceIte, Real.norm_eq_abs, one_mul]
      calc |-(1 / 2 : ℝ) * θ + 1 / 2| ≤ |-(1 / 2 : ℝ) * θ| + |1 / 2| := abs_add_le _ _
        _ = 1 / 2 * |θ| + 1 / 2 := by rw [abs_mul]; norm_num
        _ ≤ |θ| + 2 := by linarith [abs_nonneg θ]
    · simp only [tavg3G, one_ne_zero, ↓reduceIte, Real.norm_eq_abs, one_mul]
      calc |-(1 / 2 : ℝ) * θ - 3 / 2| ≤ |-(1 / 2 : ℝ) * θ| + |-(3 / 2 : ℝ)| := by
            rw [sub_eq_add_neg]; exact abs_add_le _ _
        _ = 1 / 2 * |θ| + 3 / 2 := by rw [abs_mul]; norm_num
        _ ≤ |θ| + 2 := by linarith [abs_nonneg θ]

private lemma tavg3G_meanOp (hp : (3 / 4 : ℝ≥0) ≤ 1) (θ : ℝ) :
    meanOp tavg3G (twoStatePMF (3 / 4) hp).toMeasure θ = -(1 / 2 : ℝ) * θ := by
  rw [meanOp_def, integral_fintype Integrable.of_finite]
  simp only [Fin.sum_univ_two, Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    twoStatePMF_toReal_zero hp, twoStatePMF_toReal_one hp, smul_eq_mul, tavg3G,
    ↓reduceIte, one_ne_zero]
  norm_num; ring

private lemma sum_fin2_fun {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin 2) → M) :
    ∑ w : Fin 2 → Fin 2, f w = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [Fintype.sum_equiv (piFinTwoEquiv (fun _ => Fin 2)) _
    (fun p => f (Fin.cons p.1 (Fin.cons p.2 finZeroElim))) (fun w => by
      congr 1; exact ((piFinTwoEquiv (fun _ => Fin 2)).left_inv w).symm)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
  have h00 : Fin.cons (0 : Fin 2) (Fin.cons 0 finZeroElim) = ![0, 0] := by
    ext i; fin_cases i <;> rfl
  have h01 : Fin.cons (0 : Fin 2) (Fin.cons 1 finZeroElim) = ![0, 1] := by
    ext i; fin_cases i <;> rfl
  have h10 : Fin.cons (1 : Fin 2) (Fin.cons 0 finZeroElim) = ![1, 0] := by
    ext i; fin_cases i <;> rfl
  have h11 : Fin.cons (1 : Fin 2) (Fin.cons 1 finZeroElim) = ![1, 1] := by
    ext i; fin_cases i <;> rfl
  rw [h00, h01, h10, h11]; abel

private lemma two_le_sq_le_three_pow (m : ℕ) (hm : 2 ≤ m) : (m : ℝ) ^ 2 ≤ (3 : ℝ) ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => norm_num
  | succ d ih =>
      have hih := ih (by omega)
      have h2d : (2 : ℝ) ≤ (2 + d : ℕ) := by exact_mod_cast (by omega : 2 ≤ 2 + d)
      push_cast at hih h2d ⊢
      calc (2 + ((d : ℝ) + 1)) ^ 2
          = (2 + (d : ℝ)) ^ 2 + 2 * (2 + (d : ℝ)) + 1 := by ring
        _ ≤ 3 * (2 + (d : ℝ)) ^ 2 := by nlinarith
        _ ≤ 3 * (3 : ℝ) ^ (2 + d) := by linarith
        _ = (3 : ℝ) ^ (2 + (d + 1)) := by rw [← Nat.add_assoc, pow_succ']

private lemma iidTwo_set_integral_omega0_eq_zero {p : ℝ≥0} (hp : p ≤ 1)
    {A : Set (ℕ → Fin 2)} (hA : A = {ω | ω 0 = 0})
    (f : (ℕ → Fin 2) → ℝ) (F : Fin 2 → ℝ)
    (hf : ∀ ω : ℕ → Fin 2, ω 0 = 0 → f ω = F (ω 1)) :
    ∫ ω in A, f ω ∂(markovChainLaw (twoStatePMF p hp).toMeasure
      (Matrix.rowStochastic.toKernel (iidTwoMatrix p hp))) =
      (p : ℝ) * ((p : ℝ) * F 0 + (1 - (p : ℝ)) * F 1) := by
  subst hA
  let G : Fin 2 → Fin 2 → ℝ := fun x0 x1 => if x0 = 0 then F x1 else 0
  have hind : ({ω : ℕ → Fin 2 | ω 0 = 0}).indicator f =
      fun ω => G ((fun i : Fin 1 => ω i.1) 0) (ω (0 + 1)) := funext fun ω => by
    simp only [Fin.val_zero, Nat.zero_add]
    by_cases h0 : ω 0 = 0
    · simp [G, h0, hf ω h0]
    · simp [G, h0]
  have hmeasA : MeasurableSet {ω : ℕ → Fin 2 | ω 0 = 0} :=
    measurable_pi_apply 0 (measurableSet_singleton 0)
  rw [← integral_indicator hmeasA, hind]
  have h1 := iid_prefix_integral_eq hp 0 (fun w y => G (w 0) y)
  dsimp only at h1
  rw [h1]
  simp only [Fin.val_zero]
  have h2 := iid_zero_integral_eq hp
    (fun x0 => (p : ℝ) * G x0 0 + (1 - (p : ℝ)) * G x0 1)
  dsimp only at h2
  rw [h2]
  simp only [G, ↓reduceIte, one_ne_zero, mul_zero, add_zero]

/-- Sample-selection bias counterexample to `lemma:tavg` (iii) (`main.tex:2188-2198`): even for
an i.i.d. 2-state chain satisfying Assumptions 1–4 and all Appendix A normalizations, conditioning
on `{I_t = 1}` yields `𝔼[-K_{t,3} | I_t = 1] ≥ 1 / 16` independently of `α`, violating `O(α)`. -/
theorem counterexample_lemma_tavg_iii :
    ∀ C₁₂ : ℝ, 1 ≤ C₁₂ →
      ∃ (M : Matrix.rowStochastic ℝ≥0 (Fin 2)) (π : PMF (Fin 2)) (g : ℝ → Fin 2 → ℝ)
        (θ₀ θStar μ L σ : ℝ) (τMix t : ℕ) (τ : ℕ → ℕ) (τMax : ℕ) (α : ℝ),
        let κ := Matrix.rowStochastic.toKernel M
        let P := markovChainLaw π.toMeasure κ
        let o : ℕ → (ℕ → Fin 2) → Fin 2 := fun n ω => ω n
        let A : Set (ℕ → Fin 2) := {ω | updateGate α α g θ₀ τ (fun s => o s ω) t}
        IsMarkovChain Filtration.piLE o κ P ∧
          κ.IsIrreducible Measure.count ∧ κ.IsAperiodic ∧ κ.Invariant π.toMeasure ∧
          IsSARoot g π.toMeasure θStar ∧ IsStronglyMonotone g π.toMeasure θStar μ ∧
          μ < 1 ∧ IsLipschitzGrowth g L σ ∧ 1 ≤ L ∧ 1 ≤ σ ∧
          ‖θ₀‖ ≤ σ ∧ ‖θStar‖ ≤ σ ∧ IsBoundedDelay τ τMax ∧
          1 ≤ τMix ∧ τMix ≤ t ∧ IsMixingTime g κ π.toMeasure α τMix ∧
          0 < α ∧ α ≤ 1 / (12 * (τMix : ℝ) * L ^ 2) ∧ 0 < P.real A ∧
          C₁₂ * L ^ 2 * α * (τMix : ℝ) *
              ((P.real A)⁻¹ * ∫ ω in A,
                ‖delayAdaptiveSeq α α g θ₀ τ (fun s => o s ω) t - θStar‖ ^ 2 ∂P +
                (L * α + L * σ) ^ 2) <
            (P.real A)⁻¹ * ∫ ω in A, -adaptJ3 α α g θ₀ θStar τ (fun s => o s ω) t ∂P := by
  intro C₁₂ hC₁₂
  have hp : (3 / 4 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have hp0 : (0 : ℝ≥0) < 3 / 4 := by rw [← NNReal.coe_lt_coe]; norm_num
  have hp1 : (3 / 4 : ℝ≥0) < 1 := by rw [← NNReal.coe_lt_coe]; norm_num
  let M := iidTwoMatrix (3 / 4) hp
  let π := twoStatePMF (3 / 4) hp
  let κ := Matrix.rowStochastic.toKernel M
  let P := markovChainLaw π.toMeasure κ
  let τ : ℕ → ℕ := fun k => if k = 0 then 0 else 1
  let α : ℝ := min (1 / 40) (1 / (200 * C₁₂))
  have hα_pos : 0 < α := by positivity
  have hα_40 : α ≤ 1 / 40 := min_le_left _ _
  have hα_C12 : α ≤ 1 / (200 * C₁₂) := min_le_right _ _
  have hα_12 : α ≤ 1 / (12 * ((1 : ℕ) : ℝ) * 1 ^ 2) := by norm_num; linarith
  have hmean : ∀ θ, meanOp tavg3G π.toMeasure θ = -(1 / 2 : ℝ) * θ := tavg3G_meanOp hp
  have hroot : IsSARoot tavg3G π.toMeasure 0 := by rw [isSARoot_iff, hmean]; norm_num
  have hmono : IsStronglyMonotone tavg3G π.toMeasure 0 (1 / 2) := by
    refine ⟨by norm_num, fun θ => ?_⟩
    rw [hmean, hmean, sub_zero, mul_zero, sub_zero,
      show -(1 / 2 : ℝ) * θ = (-(1 / 2 : ℝ)) • θ from rfl,
      real_inner_smul_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hτ : IsBoundedDelay τ 1 := fun k => by dsimp [τ]; split_ifs <;> omega
  have hMix : IsMixingTime tavg3G κ π.toMeasure α 1 :=
    iidTwoMatrix_isMixingTime hp tavg3G hα_pos.le
  let A : Set (ℕ → Fin 2) := {ω | updateGate α α tavg3G (1 / 4) τ (fun s => ω s) 1}
  have hA_eq : A = {ω : ℕ → Fin 2 | ω 0 = 0} := by
    ext ω
    change updateGate α α tavg3G (1 / 4) τ (fun s => ω s) 1 ↔ ω 0 = 0
    simp only [updateGate_iff]
    rw [delayAdaptiveSeq_succ]
    simp only [τ, ↓reduceIte, one_ne_zero, Nat.sub_zero, delayAdaptiveSeq_zero, sub_self,
      norm_zero, hα_pos.le, smul_eq_mul, Real.norm_eq_abs]
    rcases fin2_cases (ω 0) with h0 | h0
    · simp [h0, tavg3G, abs_of_pos hα_pos]; linarith
    · simp [h0, tavg3G, abs_of_pos hα_pos]; linarith
  have hPA : P.real A = 3 / 4 := by
    rw [hA_eq, Measure.real_def, Measure.markovChainLaw_setOf_apply_eq_comp,
      pow_zero, Kernel.one_def, Measure.id_comp,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      twoStatePMF_toReal_zero hp]
    norm_num
  have hPA_pos : 0 < P.real A := by rw [hPA]; norm_num
  refine ⟨M, π, tavg3G, 1 / 4, 0, 1 / 2, 1, 2, 1, 1, τ, 1, α,
    isMarkovChain_markovChainLaw π.toMeasure κ,
    iidTwoMatrix_isIrreducible hp0 hp1, iidTwoMatrix_isAperiodic hp0 hp1,
    iidTwoMatrix_invariant hp, hroot, hmono, by norm_num, tavg3G_lip,
    le_rfl, by norm_num, by norm_num, by norm_num, hτ, le_rfl, le_rfl, hMix,
    hα_pos, hα_12, hPA_pos, ?_⟩
  let prefix1 : (ℕ → Fin 2) → Fin 2 → Fin 2 := fun ω i => ω i.1
  have hpre_meas : Measurable prefix1 := by fun_prop
  let extW : (Fin 2 → Fin 2) → ℕ → Fin 2 := fun w s => if h : s < 2 then w ⟨s, h⟩ else 0
  have hext_eq : ∀ ω : ℕ → Fin 2,
      delayAdaptiveSeq α α tavg3G (1 / 4) τ (fun s => ω s) 1 =
        delayAdaptiveSeq α α tavg3G (1 / 4) τ (extW (prefix1 ω)) 1 := fun ω =>
    delayAdaptiveSeq_prefix tavg3G (1 / 4) τ 1 _ _ fun j hj => by
      dsimp [extW, prefix1]; split_ifs
      · rfl
      · omega
  have hext_eq0 : ∀ ω : ℕ → Fin 2, (ω 0) = (extW (prefix1 ω)) 0 := fun ω => by
    simp [extW, prefix1]
  have hext_eq1 : ∀ ω : ℕ → Fin 2, (ω 1) = (extW (prefix1 ω)) 1 := fun ω => by
    simp [extW, prefix1]
  let B : Set (Fin 2 → Fin 2) := {w | w 0 = 0}
  have hA_pre : A = prefix1 ⁻¹' B := by rw [hA_eq]; rfl
  have hB_meas : MeasurableSet B := MeasurableSet.of_discrete
  have hmass : ∀ w : Fin 2 → Fin 2, (P.map prefix1).real {w} =
      (if w 0 = 0 then (3 / 4 : ℝ) else 1 / 4) *
      (if w 1 = 0 then (3 / 4 : ℝ) else 1 / 4) := fun w => by
    rw [Measure.real_def, show P = markovChainLaw π.toMeasure κ from rfl,
      markovChainLaw_map_prefix_apply_singleton, Fin.prod_univ_one]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), κ,
      Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.toReal_mul]
    congr 1
    · dsimp only [π]
      rcases fin2_cases (w 0) with h0 | h0
      · simp [h0, twoStatePMF_toReal_zero hp]
      · simp [h0, twoStatePMF_toReal_one hp]; norm_num
    · dsimp only [M]
      rcases fin2_cases (w 1) with h1 | h1
      · simp [h1, iidTwoMatrix_val_apply]
      · rw [h1, iidTwoMatrix_val_apply]
        simp only [one_ne_zero, ↓reduceIte, ENNReal.coe_toReal, NNReal.coe_sub hp]; norm_num
  let rFn : (Fin 2 → Fin 2) → ℝ := fun w =>
    ‖delayAdaptiveSeq α α tavg3G (1 / 4) τ (extW w) 1 - 0‖ ^ 2
  let jFn : (Fin 2 → Fin 2) → ℝ := fun w =>
    -adaptJ3 α α tavg3G (1 / 4) 0 τ (extW w) 1
  have hr_int : ∫ ω in A,
      ‖delayAdaptiveSeq α α tavg3G (1 / 4) τ (fun s => ω s) 1 - 0‖ ^ 2 ∂P =
      ∫ w, B.indicator rFn w ∂(P.map prefix1) := by
    have h1 : (fun ω => ‖delayAdaptiveSeq α α tavg3G (1 / 4) τ (fun s => ω s) 1 - 0‖ ^ 2) =
        fun ω => rFn (prefix1 ω) := funext fun ω => by simp only [rFn, hext_eq ω]
    have h2 : (fun ω : ℕ → Fin 2 => (prefix1 ⁻¹' B).indicator (fun ω => rFn (prefix1 ω)) ω) =
        fun ω => B.indicator rFn (prefix1 ω) := funext fun ω => by
      by_cases h : prefix1 ω ∈ B <;> simp [h]
    rw [h1, hA_pre, ← integral_indicator (hpre_meas hB_meas),
      show (∫ ω, (prefix1 ⁻¹' B).indicator (fun ω => rFn (prefix1 ω)) ω ∂P) =
        ∫ ω, B.indicator rFn (prefix1 ω) ∂P from congrArg (integral P) h2,
      ← integral_map hpre_meas.aemeasurable
        ((measurable_of_finite rFn).indicator hB_meas).aestronglyMeasurable]
  have hj_int : ∫ ω in A, -adaptJ3 α α tavg3G (1 / 4) 0 τ (fun s => ω s) 1 ∂P =
      ∫ w, B.indicator jFn w ∂(P.map prefix1) := by
    have h1 : (fun ω => -adaptJ3 α α tavg3G (1 / 4) 0 τ (fun s => ω s) 1) =
        fun ω => jFn (prefix1 ω) := funext fun ω => by
      dsimp only [jFn, adaptJ3_def, adaptErr_def]
      simp only [τ, one_ne_zero, ↓reduceIte, Nat.sub_self, delayAdaptiveSeq_zero]
      rw [hext_eq ω, hext_eq1 ω, hext_eq0 ω]
    have h2 : (fun ω : ℕ → Fin 2 => (prefix1 ⁻¹' B).indicator (fun ω => jFn (prefix1 ω)) ω) =
        fun ω => B.indicator jFn (prefix1 ω) := funext fun ω => by
      by_cases h : prefix1 ω ∈ B <;> simp [h]
    rw [h1, hA_pre, ← integral_indicator (hpre_meas hB_meas),
      show (∫ ω, (prefix1 ⁻¹' B).indicator (fun ω => jFn (prefix1 ω)) ω ∂P) =
        ∫ ω, B.indicator jFn (prefix1 ω) ∂P from congrArg (integral P) h2,
      ← integral_map hpre_meas.aemeasurable
        ((measurable_of_finite jFn).indicator hB_meas).aestronglyMeasurable]
  have hr_val : ∫ w, B.indicator rFn w ∂(P.map prefix1) ≤ 1 := by
    rw [integral_fintype Integrable.of_finite]
    have hpt : ∀ w : Fin 2 → Fin 2, (P.map prefix1).real {w} • B.indicator rFn w ≤
        (P.map prefix1).real {w} * (if w 0 = 0 then (1 : ℝ) else 0) := fun w => by
      rw [smul_eq_mul]
      by_cases hw0 : w 0 = 0
      · have hwB : w ∈ B := hw0
        simp only [hwB, hw0, Set.indicator_of_mem, ↓reduceIte, mul_one]
        have hnn : 0 ≤ (P.map prefix1).real {w} := by
          rw [Measure.real_def]; exact ENNReal.toReal_nonneg
        refine mul_le_of_le_one_right hnn ?_
        have hθ1 : delayAdaptiveSeq α α tavg3G (1 / 4) τ (extW w) 1 = 1 / 4 + 3 / 8 * α := by
          rw [delayAdaptiveSeq_succ]; simp [τ, hw0, extW, tavg3G, hα_pos.le]; ring
        simp only [rFn, hθ1, sub_zero, Real.norm_eq_abs, sq_abs]
        nlinarith
      · have hwB : w ∉ B := hw0
        simp [hwB, hw0]
    refine (Finset.sum_le_sum fun w _ => hpt w).trans ?_
    rw [sum_fin2_fun (fun w : Fin 2 → Fin 2 =>
      (P.map prefix1).real {w} * (if w 0 = 0 then (1 : ℝ) else 0))]
    simp only [hmass, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero]
    norm_num
  have hj_val : 1 / 16 ≤ (P.real A)⁻¹ * ∫ w, B.indicator jFn w ∂(P.map prefix1) := by
    rw [integral_fintype Integrable.of_finite,
      sum_fin2_fun (fun w : Fin 2 → Fin 2 => (P.map prefix1).real {w} • B.indicator jFn w)]
    simp only [smul_eq_mul]
    have hB00 : (B.indicator jFn ![0, 0]) = jFn ![0, 0] := by simp [B]
    have hB01 : (B.indicator jFn ![0, 1]) = jFn ![0, 1] := by simp [B]
    have hB10 : (B.indicator jFn ![1, 0]) = 0 := by simp [B]
    have hB11 : (B.indicator jFn ![1, 1]) = 0 := by simp [B]
    rw [hB00, hB01, hB10, hB11, hmass ![0, 0], hmass ![0, 1]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero, mul_zero,
      add_zero]
    have hj00 : jFn ![0, 0] = -((-((1 / 4 + 3 / 8 * α) / 2 - 1 / 2) - 3 / 8) *
        ((1 / 4 + 3 / 8 * α) + α * (-((1 / 4 + 3 / 8 * α) / 2 - 1 / 2)))) := by
      dsimp only [jFn, adaptJ3_def, adaptErr_def]; rw [delayAdaptiveSeq_succ]
      simp [τ, extW, tavg3G, hα_pos.le]; ring
    have hj01 : jFn ![0, 1] = -(((-(1 / 4 + 3 / 8 * α) / 2 - 3 / 2) - 3 / 8) *
        ((1 / 4 + 3 / 8 * α) + α * (-(1 / 4 + 3 / 8 * α) / 2 - 3 / 2))) := by
      dsimp only [jFn, adaptJ3_def, adaptErr_def]; rw [delayAdaptiveSeq_succ]
      simp [τ, extW, tavg3G, hα_pos.le]; ring
    rw [hj00, hj01, hPA]
    nlinarith [sq_nonneg α]
  rw [hr_int, hj_int]
  have hr_bd : (P.real A)⁻¹ * ∫ w, B.indicator rFn w ∂(P.map prefix1) ≤ 4 / 3 := by
    rw [hPA] at *; nlinarith
  have hC_bd : C₁₂ * 1 ^ 2 * α * ((1 : ℕ) : ℝ) *
      ((P.real A)⁻¹ * ∫ w, B.indicator rFn w ∂(P.map prefix1) + (1 * α + 1 * 2) ^ 2) ≤ 1 / 20 := by
    have h1 : (P.real A)⁻¹ * ∫ w, B.indicator rFn w ∂(P.map prefix1) + (1 * α + 1 * 2) ^ 2 ≤
        6 := by nlinarith
    have h2 : C₁₂ * α ≤ 1 / 200 := by
      have := mul_le_mul_of_nonneg_left hα_C12 (by linarith : 0 ≤ C₁₂)
      rwa [show C₁₂ * (1 / (200 * C₁₂)) = 1 / 200 by field_simp] at this
    have hnn :
        0 ≤ (P.real A)⁻¹ * ∫ w, B.indicator rFn w ∂(P.map prefix1) + (1 * α + 1 * 2) ^ 2 :=
      add_nonneg
        (mul_nonneg (inv_nonneg.mpr hPA_pos.le)
          (integral_nonneg (μ := P.map prefix1) fun w =>
            Set.indicator_apply_nonneg (fun _ => sq_nonneg _) (s := B) (f := rFn) (a := w)))
        (sq_nonneg _)
    calc C₁₂ * 1 ^ 2 * α * ((1 : ℕ) : ℝ) *
          ((P.real A)⁻¹ * ∫ w, B.indicator rFn w ∂(P.map prefix1) + (1 * α + 1 * 2) ^ 2)
        = (C₁₂ * α) *
            ((P.real A)⁻¹ * ∫ w, B.indicator rFn w ∂(P.map prefix1) + (1 * α + 1 * 2) ^ 2) := by
          norm_num
      _ ≤ (1 / 200) * 6 := mul_le_mul h2 h1 hnn (by norm_num)
      _ ≤ 1 / 20 := by norm_num
  linarith

private noncomputable def symTwoMatrix : Matrix.rowStochastic ℝ≥0 (Fin 2) :=
  ⟨Matrix.of (fun i j => if i = j then (2 / 3 : ℝ≥0) else (1 / 3 : ℝ≥0)), by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j => by positivity, fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      · simp only [Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
          one_ne_zero, zero_ne_one]
        rw [← NNReal.coe_inj]; push_cast; norm_num⟩

private lemma symTwoMatrix_val_apply (i j : Fin 2) :
    symTwoMatrix.val i j = if i = j then (2 / 3 : ℝ≥0) else (1 / 3 : ℝ≥0) := rfl

private lemma symTwoMatrix_pow (n : ℕ) (i j : Fin 2) :
    ((symTwoMatrix.val.map NNReal.toReal) ^ n) i j = 1 / 2 +
      (if i = j then (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ n else -(1 / 2 : ℝ) * (1 / 3 : ℝ) ^ n) := by
  induction n generalizing i j with
  | zero =>
      rcases fin2_cases i with rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl <;> simp <;> norm_num
  | succ n ih =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      have h00 := ih i 0; have h01 := ih i 1
      rcases fin2_cases i with rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl <;>
        · simp only [symTwoMatrix_val_apply, Matrix.map_apply, ↓reduceIte, zero_ne_one,
            one_ne_zero] at h00 h01 ⊢
          rw [h00, h01, pow_succ]
          norm_num; ring

private noncomputable def tavg1G (θ : ℝ) (y : Fin 2) : ℝ :=
  if y = 0 then -(1 / 2 : ℝ) * θ + 1 else -(1 / 2 : ℝ) * θ - 1

private lemma tavg1G_lip : IsLipschitzGrowth tavg1G 1 2 := by
  refine ⟨one_pos, by norm_num, fun θ₁ θ₂ y => ?_, fun θ y => ?_⟩
  · rcases fin2_cases y with rfl | rfl
    · simp only [tavg1G, ↓reduceIte, Real.norm_eq_abs, one_mul]
      rw [show (-(1 / 2 : ℝ) * θ₁ + 1) - (-(1 / 2 : ℝ) * θ₂ + 1) =
        -(1 / 2 : ℝ) * (θ₁ - θ₂) by ring, abs_mul]
      norm_num; nlinarith [abs_nonneg (θ₁ - θ₂)]
    · simp only [tavg1G, one_ne_zero, ↓reduceIte, Real.norm_eq_abs, one_mul]
      rw [show (-(1 / 2 : ℝ) * θ₁ - 1) - (-(1 / 2 : ℝ) * θ₂ - 1) =
        -(1 / 2 : ℝ) * (θ₁ - θ₂) by ring, abs_mul]
      norm_num; nlinarith [abs_nonneg (θ₁ - θ₂)]
  · rcases fin2_cases y with rfl | rfl
    · simp only [tavg1G, ↓reduceIte, Real.norm_eq_abs, one_mul]
      calc |-(1 / 2 : ℝ) * θ + 1| ≤ |-(1 / 2 : ℝ) * θ| + |(1 : ℝ)| := abs_add_le _ _
        _ = 1 / 2 * |θ| + 1 := by rw [abs_mul]; norm_num
        _ ≤ |θ| + 2 := by linarith [abs_nonneg θ]
    · simp only [tavg1G, one_ne_zero, ↓reduceIte, Real.norm_eq_abs, one_mul]
      calc |-(1 / 2 : ℝ) * θ - 1| ≤ |-(1 / 2 : ℝ) * θ| + |(-1 : ℝ)| := by
            rw [sub_eq_add_neg]; exact abs_add_le _ _
        _ = 1 / 2 * |θ| + 1 := by rw [abs_mul]; norm_num
        _ ≤ |θ| + 2 := by linarith [abs_nonneg θ]

private lemma tavg1G_meanOp (hp : (1 / 2 : ℝ≥0) ≤ 1) (θ : ℝ) :
    meanOp tavg1G (twoStatePMF (1 / 2) hp).toMeasure θ = -(1 / 2 : ℝ) * θ := by
  rw [meanOp_def, integral_fintype Integrable.of_finite]
  simp only [Fin.sum_univ_two, Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    twoStatePMF_toReal_zero hp, twoStatePMF_toReal_one hp, smul_eq_mul, tavg1G,
    ↓reduceIte, one_ne_zero]
  norm_num; ring

private lemma tavg1_prefix_bound (k : ℕ) (hk : 4 ≤ k) (o : ℕ → Fin 2) :
    let α : ℝ := (1 / 3 : ℝ) ^ k
    let τ : ℕ → ℕ := fun t => if t = k + 1 then 1 else 0
    ∀ j ≤ k, |delayAdaptiveSeq α α tavg1G (1 / 8) τ o j - 1 / 8| ≤ j * (9 / 8 : ℝ) * α := by
  intro α τ
  have h3_pow : ∀ m : ℕ, 4 ≤ m → (m : ℝ) * 18 ≤ (3 : ℝ) ^ m := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => norm_num
    | succ d ih =>
        have hih := ih (by omega)
        have h4d : (18 : ℝ) ≤ (3 : ℝ) ^ (4 + d) := by
          have : (3 : ℝ) ^ 4 ≤ (3 : ℝ) ^ (4 + d) :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_add_right 4 d)
          linarith [show (18 : ℝ) ≤ (3 : ℝ) ^ 4 by norm_num]
        have hpos : (0 : ℝ) ≤ (3 : ℝ) ^ (4 + d) := by positivity
        push_cast at hih ⊢; rw [← Nat.add_assoc, pow_succ]; linarith
  have hkα : (k : ℝ) * (9 / 8 : ℝ) * α ≤ 1 / 16 := by
    have hpos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    have h1 := h3_pow k hk
    dsimp [α]; rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
      have ihj := ih (Nat.le_of_succ_le hj)
      have hj_le : (j : ℝ) * (9 / 8 : ℝ) * α ≤ 1 / 16 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.le_of_succ_le hj)) (by norm_num)) (by positivity)).trans hkα
      have hθ_bd : |delayAdaptiveSeq α α tavg1G (1 / 8) τ o j| ≤ 3 / 16 := by
        have htri := abs_sub_abs_le_abs_sub (delayAdaptiveSeq α α tavg1G (1 / 8) τ o j) (1 / 8)
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)] at htri
        linarith
      have hτj : τ j = 0 := by dsimp [τ]; split_ifs <;> [omega; rfl]
      rw [delayAdaptiveSeq_succ]
      simp only [hτj, Nat.sub_zero, sub_self, norm_zero, show (0 : ℝ) ≤ α by positivity, ↓reduceIte,
        smul_eq_mul]
      have hg_bd : |tavg1G (delayAdaptiveSeq α α tavg1G (1 / 8) τ o j) (o j)| ≤ 9 / 8 := by
        have h1 := tavg1G_lip.2.2.2 (delayAdaptiveSeq α α tavg1G (1 / 8) τ o j) (o j)
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
        rcases fin2_cases (o j) with h | h <;>
          simp only [h, tavg1G, ↓reduceIte, one_ne_zero] at * <;>
          have := abs_le.mp hθ_bd <;> rw [abs_le] <;> constructor <;> linarith
      have hstep : |delayAdaptiveSeq α α tavg1G (1 / 8) τ o j +
          α * tavg1G (delayAdaptiveSeq α α tavg1G (1 / 8) τ o j) (o j) - 1 / 8| ≤
          |α * tavg1G (delayAdaptiveSeq α α tavg1G (1 / 8) τ o j) (o j)| +
            |delayAdaptiveSeq α α tavg1G (1 / 8) τ o j - 1 / 8| := by
        rw [show delayAdaptiveSeq α α tavg1G (1 / 8) τ o j +
            α * tavg1G (delayAdaptiveSeq α α tavg1G (1 / 8) τ o j) (o j) - 1 / 8 =
            α * tavg1G (delayAdaptiveSeq α α tavg1G (1 / 8) τ o j) (o j) +
            (delayAdaptiveSeq α α tavg1G (1 / 8) τ o j - 1 / 8) by ring]
        exact abs_add_le _ _
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ α)] at hstep
      have hmul : α * |tavg1G (delayAdaptiveSeq α α tavg1G (1 / 8) τ o j) (o j)| ≤ α * (9 / 8) :=
        mul_le_mul_of_nonneg_left hg_bd (by positivity)
      push_cast; linarith

/-- Sample-selection bias counterexample to `lemma:tavg` (i) (`main.tex:2188-2198`): on a
non-i.i.d. irreducible aperiodic 2-state Markov chain satisfying Assumptions 1–4 and all Appendix A
normalizations, conditioning on `{I_t = 1}` introduces a `Θ(α)` bias exceeding `O(α² τMix)`. -/
theorem counterexample_lemma_tavg_i :
    ∀ C₁₁ : ℝ, 1 ≤ C₁₁ →
      ∃ (M : Matrix.rowStochastic ℝ≥0 (Fin 2)) (π : PMF (Fin 2)) (g : ℝ → Fin 2 → ℝ)
        (θ₀ θStar μ L σ : ℝ) (τMix t : ℕ) (τ : ℕ → ℕ) (τMax : ℕ) (α : ℝ),
        let κ := Matrix.rowStochastic.toKernel M
        let P := markovChainLaw π.toMeasure κ
        let o : ℕ → (ℕ → Fin 2) → Fin 2 := fun n ω => ω n
        let A : Set (ℕ → Fin 2) := {ω | updateGate α α g θ₀ τ (fun s => o s ω) t}
        IsMarkovChain Filtration.piLE o κ P ∧
          κ.IsIrreducible Measure.count ∧ κ.IsAperiodic ∧ κ.Invariant π.toMeasure ∧
          IsSARoot g π.toMeasure θStar ∧ IsStronglyMonotone g π.toMeasure θStar μ ∧
          μ < 1 ∧ IsLipschitzGrowth g L σ ∧ 1 ≤ L ∧ 1 ≤ σ ∧
          ‖θ₀‖ ≤ σ ∧ ‖θStar‖ ≤ σ ∧ IsBoundedDelay τ τMax ∧
          1 ≤ τMix ∧ τMix ≤ t ∧ IsMixingTime g κ π.toMeasure α τMix ∧
          0 < α ∧ α ≤ 1 / (12 * (τMix : ℝ) * L ^ 2) ∧ 0 < P.real A ∧
          (1 - 2 * α * μ + C₁₁ * L ^ 2 * (α ^ 2 * (τMix : ℝ))) *
              ((P.real A)⁻¹ * ∫ ω in A,
                ‖delayAdaptiveSeq α α g θ₀ τ (fun s => o s ω) t - θStar‖ ^ 2 ∂P) +
              C₁₁ * L ^ 2 * (α ^ 2 * (τMix : ℝ)) * (L * α + L * σ) ^ 2 <
            (P.real A)⁻¹ * ∫ ω in A, adaptJ1 α α g θ₀ θStar τ (fun s => o s ω) t ∂P := by
  intro C₁₁ hC₁₁
  have hp : (1 / 2 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  let π := twoStatePMF (1 / 2) hp
  let κ := Matrix.rowStochastic.toKernel symTwoMatrix
  let P := markovChainLaw π.toMeasure κ
  let k : ℕ := max 4 (600 * Nat.ceil C₁₁ + 600)
  have hk4 : 4 ≤ k := le_max_left _ _
  have hk_C : 600 * Nat.ceil C₁₁ + 600 ≤ k := le_max_right _ _
  have hk_sq : (k : ℝ) ^ 2 ≤ (3 : ℝ) ^ k := two_le_sq_le_three_pow k (by omega)
  let α : ℝ := (1 / 3 : ℝ) ^ k
  have hα_pos : 0 < α := by positivity
  have hα_81 : α ≤ 1 / 81 := by
    dsimp [α]
    calc (1 / 3 : ℝ) ^ k ≤ (1 / 3 : ℝ) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk4
      _ = 1 / 81 := by norm_num
  have hα_12 : α ≤ 1 / (12 * ((k + 1 : ℕ) : ℝ) * 1 ^ 2) := by
    rw [one_pow, mul_one]
    have hk_gt : (24 : ℝ) ≤ k := by
      have : 24 ≤ k := le_trans (by omega) hk_C
      exact_mod_cast this
    have hk_ge4 : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    have h1 : 12 * ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      calc 12 * ((k + 1 : ℕ) : ℝ) ≤ 12 * (2 * (k : ℝ)) := by push_cast; linarith
        _ = 24 * (k : ℝ) := by ring
        _ ≤ (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hk_gt (Nat.cast_nonneg k)
        _ = (k : ℝ) ^ 2 := by ring
    dsimp [α]
    rw [one_div, inv_pow, one_div (12 * ((k + 1 : ℕ) : ℝ)),
      inv_le_inv₀ (by positivity) (by positivity)]
    exact h1.trans hk_sq
  let τ : ℕ → ℕ := fun m => if m = k + 1 then 1 else 0
  have hτ : IsBoundedDelay τ 1 := fun m => by dsimp [τ]; split_ifs <;> omega
  have hIrr : κ.IsIrreducible Measure.count := by
    have hnonneg : ∀ i j, 0 ≤ (symTwoMatrix.val.map NNReal.toReal) i j :=
      fun _ _ => NNReal.coe_nonneg _
    rw [isIrreducible_toKernel_iff, Matrix.isIrreducible_iff_exists_pow_pos hnonneg]
    refine fun i j => ⟨1, one_pos, ?_⟩
    rw [pow_one, Matrix.map_apply]
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
      simp [symTwoMatrix_val_apply]
  have hAp : κ.IsAperiodic := by
    rw [Kernel.isAperiodic_iff]
    intro x; refine Kernel.period_eq_one_of_pos_apply ?_
    rw [Matrix.rowStochastic.toKernel_apply_singleton]
    rcases fin2_cases x with rfl | rfl <;> simp [symTwoMatrix_val_apply]
  have hInv : κ.Invariant π.toMeasure := by
    rw [Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
    ext y
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, NNReal.coe_add, NNReal.coe_mul]
    have h0 : ((π 0).toNNReal : ℝ) = 1 / 2 := by
      dsimp only [π]
      rw [twoStatePMF_apply_zero, ENNReal.toNNReal_coe]
      norm_num
    have h1 : ((π 1).toNNReal : ℝ) = 1 / 2 := by
      dsimp only [π]
      rw [twoStatePMF_apply_one, ENNReal.toNNReal_coe, NNReal.coe_sub hp]
      norm_num
    rcases fin2_cases y with rfl | rfl <;>
      simp [symTwoMatrix_val_apply, h0, h1] <;> norm_num
  have hmean : ∀ θ, meanOp tavg1G π.toMeasure θ = -(1 / 2 : ℝ) * θ := tavg1G_meanOp hp
  have hroot : IsSARoot tavg1G π.toMeasure 0 := by rw [isSARoot_iff, hmean]; norm_num
  have hmono : IsStronglyMonotone tavg1G π.toMeasure 0 (1 / 2) := by
    refine ⟨by norm_num, fun θ => ?_⟩
    rw [hmean, hmean, sub_zero, mul_zero, sub_zero,
      show -(1 / 2 : ℝ) * θ = (-(1 / 2 : ℝ)) • θ from rfl,
      real_inner_smul_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hMix : IsMixingTime tavg1G κ π.toMeasure α (k + 1) := by
    intro θ x m hm
    rw [condExpKernelOp_def, meanOp_def, integral_fintype Integrable.of_finite,
      integral_fintype Integrable.of_finite]
    have hpow : ∀ y : Fin 2, ((κ ^ m) x).real {y} =
        ((symTwoMatrix.val.map NNReal.toReal) ^ m) x y := fun y => by
      rw [Measure.real_def, ← Matrix.rowStochastic.toKernel_pow,
        Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow]
      clear hm
      induction m generalizing x y with
      | zero =>
          rcases fin2_cases x with rfl | rfl <;>
            rcases fin2_cases y with rfl | rfl <;> simp
      | succ m ihm =>
          simp only [ENNReal.coe_toReal] at ihm ⊢
          rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
            Fin.sum_univ_two, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul]
          rw [ihm x 0, ihm x 1]; simp only [Matrix.map_apply]
    dsimp only [π]
    simp only [Fin.sum_univ_two, Measure.real_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), smul_eq_mul,
      twoStatePMF_toReal_zero hp, twoStatePMF_toReal_one hp]
    have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hhalf]
    have h0 := hpow 0; have h1 := hpow 1
    simp only [Measure.real_def] at h0 h1
    rw [h0, h1, symTwoMatrix_pow m x 0, symTwoMatrix_pow m x 1]
    simp only [tavg1G, ↓reduceIte, one_ne_zero]
    have hcle : (1 / 3 : ℝ) ^ m ≤ α := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rcases fin2_cases x with rfl | rfl
    · simp only [↓reduceIte, zero_ne_one, Real.norm_eq_abs]
      have heq : (1 / 2 + 1 / 2 * (1 / 3 : ℝ) ^ m) * (-(1 / 2) * θ + 1) +
            (1 / 2 + -(1 / 2) * (1 / 3 : ℝ) ^ m) * (-(1 / 2) * θ - 1) -
            ((1 / 2 : ℝ) * (-(1 / 2) * θ + 1) + (1 - 1 / 2) * (-(1 / 2) * θ - 1)) =
          (1 / 3 : ℝ) ^ m := by ring
      rw [heq, abs_of_nonneg (by positivity)]
      exact hcle.trans (le_mul_of_one_le_right hα_pos.le (by linarith [abs_nonneg θ]))
    · simp only [↓reduceIte, one_ne_zero, Real.norm_eq_abs]
      have heq' : (1 / 2 + -(1 / 2) * (1 / 3 : ℝ) ^ m) * (-(1 / 2) * θ + 1) +
            (1 / 2 + 1 / 2 * (1 / 3 : ℝ) ^ m) * (-(1 / 2) * θ - 1) -
            ((1 / 2 : ℝ) * (-(1 / 2) * θ + 1) + (1 - 1 / 2) * (-(1 / 2) * θ - 1)) =
          -((1 / 3 : ℝ) ^ m) := by ring
      rw [heq', abs_neg, abs_of_nonneg (by positivity)]
      exact hcle.trans (le_mul_of_one_le_right hα_pos.le (by linarith [abs_nonneg θ]))
  let A : Set (ℕ → Fin 2) := {ω | updateGate α α tavg1G (1 / 8) τ (fun s => ω s) (k + 1)}
  have hθk_bd : ∀ ω : ℕ → Fin 2,
      1 / 16 ≤ delayAdaptiveSeq α α tavg1G (1 / 8) τ (fun s => ω s) k ∧
        delayAdaptiveSeq α α tavg1G (1 / 8) τ (fun s => ω s) k ≤ 3 / 16 := fun ω => by
    have h1 := tavg1_prefix_bound k hk4 (fun s => ω s) k le_rfl
    have h2 : (k : ℝ) * (9 / 8 : ℝ) * α ≤ 1 / 16 := by
      have hk_r : (k : ℝ) * 18 ≤ (3 : ℝ) ^ k := by
        have hk18 : (18 : ℝ) ≤ k := by exact_mod_cast (le_trans (by omega) hk_C)
        calc (k : ℝ) * 18 = 18 * (k : ℝ) := mul_comm _ _
          _ ≤ (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hk18 (Nat.cast_nonneg k)
          _ = (k : ℝ) ^ 2 := (sq _).symm
          _ ≤ (3 : ℝ) ^ k := hk_sq
      dsimp [α]; rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    exact abs_sub_le_iff.mp (h1.trans h2) |> fun ⟨ha, hb⟩ => ⟨by linarith, by linarith⟩
  have hA_eq : A = {ω : ℕ → Fin 2 | ω k = 0} := by
    ext ω
    change updateGate α α tavg1G (1 / 8) τ (fun s => ω s) (k + 1) ↔ ω k = 0
    simp only [updateGate_iff, τ, ↓reduceIte, Nat.add_sub_cancel]
    rw [delayAdaptiveSeq_succ]
    have hτk : (if k = k + 1 then 1 else 0) = 0 := by simp
    simp only [hτk, Nat.sub_zero, sub_self, norm_zero, hα_pos.le, ↓reduceIte, smul_eq_mul,
      add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_pos hα_pos,
      mul_le_iff_le_one_right hα_pos]
    obtain ⟨hlo, hhi⟩ := hθk_bd ω
    rcases fin2_cases (ω k) with hok | hok
    · simp only [hok, tavg1G, ↓reduceIte, iff_true]
      rw [abs_le]; constructor <;> linarith
    · simp only [hok, tavg1G, one_ne_zero, ↓reduceIte, iff_false, not_le]
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  have hPA : P.real A = 1 / 2 := by
    rw [hA_eq, Measure.real_def, Measure.markovChainLaw_setOf_apply_eq_comp,
      ProbabilityTheory.Kernel.Invariant.pow_comp hInv k,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      twoStatePMF_toReal_zero hp]
    norm_num
  have hPA_pos : 0 < P.real A := by rw [hPA]; norm_num
  refine ⟨symTwoMatrix, π, tavg1G, 1 / 8, 0, 1 / 2, 1, 2, k + 1, k + 1, τ, 1, α,
    isMarkovChain_markovChainLaw π.toMeasure κ, hIrr, hAp, hInv, hroot, hmono,
    by norm_num, tavg1G_lip, le_rfl, by norm_num, by norm_num, by norm_num, hτ,
    by omega, le_rfl, hMix, hα_pos, hα_12, hPA_pos, ?_⟩
  let prefixK : (ℕ → Fin 2) → Fin (k + 1) → Fin 2 := fun ω i => ω i.1
  have hpre_meas : Measurable prefixK := by fun_prop
  have hpair_meas : Measurable (fun ω : ℕ → Fin 2 => (prefixK ω, ω (k + 1))) :=
    hpre_meas.prodMk (measurable_pi_apply (k + 1))
  let extW : (Fin (k + 1) → Fin 2) → ℕ → Fin 2 := fun w s =>
    if h : s < k + 1 then w ⟨s, h⟩ else 0
  let θFn : (Fin (k + 1) → Fin 2) → ℝ := fun w =>
    delayAdaptiveSeq α α tavg1G (1 / 8) τ (extW w) (k + 1)
  have hθFn_eq : ∀ ω : ℕ → Fin 2,
      delayAdaptiveSeq α α tavg1G (1 / 8) τ (fun s => ω s) (k + 1) = θFn (prefixK ω) := fun ω =>
    delayAdaptiveSeq_prefix tavg1G (1 / 8) τ (k + 1) _ _ fun j hj => by
      dsimp [extW, prefixK]; split_ifs; rfl
  have hθFn_bd : ∀ w : Fin (k + 1) → Fin 2, w (Fin.last k) = 0 →
      1 / 16 ≤ θFn w ∧ θFn w ≤ 1 / 4 := fun w hw => by
    have hθk := hθk_bd (extW w)
    have hsucc : θFn w = delayAdaptiveSeq α α tavg1G (1 / 8) τ (extW w) k +
        α * tavg1G (delayAdaptiveSeq α α tavg1G (1 / 8) τ (extW w) k) 0 := by
      dsimp only [θFn]; rw [delayAdaptiveSeq_succ]
      have hτk : τ k = 0 :=
        show (if k = k + 1 then 1 else 0) = 0 from
          ite_eq_right_iff.mpr fun h => absurd h (Nat.lt_succ_self k).ne
      have hek : extW w k = 0 := by
        change (if h : k < k + 1 then w ⟨k, h⟩ else 0) = 0
        rw [dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_self k))]
        exact hw
      simp only [hτk, Nat.sub_zero, sub_self, norm_zero, hα_pos.le, ↓reduceIte, hek, smul_eq_mul]
    simp only [tavg1G, ↓reduceIte] at hsucc
    have hmul_lo :
        α * (-(1 / 2 : ℝ) * delayAdaptiveSeq α α tavg1G (1 / 8) τ (extW w) k + 1) ≥ 0 := by
      refine mul_nonneg hα_pos.le ?_
      linarith [hθk.2]
    have hmul_hi :
        α * (-(1 / 2 : ℝ) * delayAdaptiveSeq α α tavg1G (1 / 8) τ (extW w) k + 1) ≤ α := by
      calc α * (-(1 / 2 : ℝ) * delayAdaptiveSeq α α tavg1G (1 / 8) τ (extW w) k + 1)
          ≤ α * 1 := mul_le_mul_of_nonneg_left (by linarith [hθk.1]) hα_pos.le
        _ = α := mul_one _
    rw [hsucc]; constructor <;> linarith [hθk.1, hθk.2]
  let B : Set (Fin (k + 1) → Fin 2) := {w | w (Fin.last k) = 0}
  have hA_pre : A = prefixK ⁻¹' B := by rw [hA_eq]; rfl
  have hB_meas : MeasurableSet B := MeasurableSet.of_discrete
  let η := κ.comap (fun w : Fin (k + 1) → Fin 2 => w (Fin.last k))
    (measurable_pi_apply (Fin.last k))
  have hlaw : P.map (fun ω => (prefixK ω, ω (k + 1))) = (P.map prefixK) ⊗ₘ η :=
    markovChainLaw_map_prefix_succ_eq_compProd π.toMeasure κ k
  have hpair_prob : IsProbabilityMeasure (P.map (fun ω => (prefixK ω, ω (k + 1)))) :=
    inferInstance
  have hpre_prob : IsProbabilityMeasure (P.map prefixK) :=
    inferInstance
  have hη_mk : IsMarkovKernel η :=
    ⟨fun w => by rw [Kernel.comap_apply]; infer_instance⟩
  have hJ1_split : ∫ ω in A, adaptJ1 α α tavg1G (1 / 8) 0 τ (fun s => ω s) (k + 1) ∂P =
      ∫ w in B, ((2 / 3 : ℝ) * (θFn w + α * (-(1 / 2 : ℝ) * θFn w + 1)) ^ 2 +
        (1 / 3 : ℝ) * (θFn w + α * (-(1 / 2 : ℝ) * θFn w - 1)) ^ 2) ∂(P.map prefixK) := by
    let G : (Fin (k + 1) → Fin 2) × Fin 2 → ℝ := fun q =>
      B.indicator (fun w => ‖θFn w + α * tavg1G (θFn w) q.2‖ ^ 2) q.1
    have hG_int : Integrable G ((P.map prefixK) ⊗ₘ η) := by
      have h' : Integrable G (P.map (fun ω => (prefixK ω, ω (k + 1)))) := Integrable.of_finite
      rwa [hlaw] at h'
    have heq : (fun ω => A.indicator (fun ω =>
        adaptJ1 α α tavg1G (1 / 8) 0 τ (fun s => ω s) (k + 1)) ω) =
        fun ω => G (prefixK ω, ω (k + 1)) := funext fun ω => by
      by_cases hω : ω ∈ A
      · have hB : prefixK ω ∈ B := Set.mem_preimage.mp (hA_pre ▸ hω)
        simp only [Set.indicator_of_mem hω, G, Set.indicator_of_mem hB, adaptJ1_def, sub_zero,
          smul_eq_mul, hθFn_eq ω]
      · have hB : prefixK ω ∉ B := fun h => hω (hA_pre ▸ h)
        simp only [Set.indicator_of_notMem hω, G, Set.indicator_of_notMem hB]
    have hL1 : ∫ ω in A, adaptJ1 α α tavg1G (1 / 8) 0 τ (fun s => ω s) (k + 1) ∂P =
        ∫ q, G q ∂((P.map prefixK) ⊗ₘ η) := by
      rw [← integral_indicator (hA_pre ▸ hpre_meas hB_meas),
        show (∫ ω, A.indicator (fun ω =>
          adaptJ1 α α tavg1G (1 / 8) 0 τ (fun s => ω s) (k + 1)) ω ∂P) =
          ∫ ω, G (prefixK ω, ω (k + 1)) ∂P from congrArg (integral P) heq,
        ← integral_map hpair_meas.aemeasurable (measurable_of_finite G).aestronglyMeasurable,
        hlaw]
    rw [hL1, Measure.integral_compProd hG_int, ← integral_indicator hB_meas]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ B
    · have hlast : w (Fin.last k) = 0 := hw
      have hηw : η w = κ 0 := by rw [Kernel.comap_apply, hlast]
      rw [Set.indicator_of_mem hw]; dsimp only
      rw [hηw, integral_fintype Integrable.of_finite]
      simp only [Fin.sum_univ_two, Measure.real_def, κ,
        Matrix.rowStochastic.toKernel_apply_singleton, G, Set.indicator_of_mem hw,
        symTwoMatrix_val_apply, Fin.isValue, ↓reduceIte, zero_ne_one, Real.norm_eq_abs, sq_abs,
        tavg1G, smul_eq_mul, ENNReal.coe_toReal]
      norm_num
    · simp [G, Set.indicator_of_notMem hw]
  have hr_split : ∫ ω in A,
      ‖delayAdaptiveSeq α α tavg1G (1 / 8) τ (fun s => ω s) (k + 1) - 0‖ ^ 2 ∂P =
      ∫ w in B, (θFn w) ^ 2 ∂(P.map prefixK) := by
    have heq : (fun ω => A.indicator (fun ω =>
        ‖delayAdaptiveSeq α α tavg1G (1 / 8) τ (fun s => ω s) (k + 1) - 0‖ ^ 2) ω) =
        fun ω => B.indicator (fun w => (θFn w) ^ 2) (prefixK ω) := funext fun ω => by
      by_cases hω : ω ∈ A
      · have hB : prefixK ω ∈ B := Set.mem_preimage.mp (hA_pre ▸ hω)
        rw [Set.indicator_of_mem hω, Set.indicator_of_mem hB, hθFn_eq ω]
        simp [Real.norm_eq_abs, sq_abs]
      · have hB : prefixK ω ∉ B := fun h => hω (hA_pre ▸ h)
        simp [Set.indicator_of_notMem hω, Set.indicator_of_notMem hB]
    rw [← integral_indicator (hA_pre ▸ hpre_meas hB_meas),
      show (∫ ω, A.indicator (fun ω =>
        ‖delayAdaptiveSeq α α tavg1G (1 / 8) τ (fun s => ω s) (k + 1) - 0‖ ^ 2) ω ∂P) =
        ∫ ω, B.indicator (fun w => (θFn w) ^ 2) (prefixK ω) ∂P from congrArg (integral P) heq,
      ← integral_map hpre_meas.aemeasurable
        ((measurable_of_finite (fun w : Fin (k + 1) → Fin 2 => (θFn w) ^ 2)).indicator
          hB_meas).aestronglyMeasurable,
      integral_indicator hB_meas]
  have hμB_univ : ((P.map prefixK).restrict B).real Set.univ = P.real A := by
    rw [Measure.real_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Measure.map_apply hpre_meas hB_meas, ← hA_pre, Measure.real_def]
  have hj_lo : (1 - α) * ∫ w in B, (θFn w) ^ 2 ∂(P.map prefixK) + P.real A * (α / 25) ≤
      ∫ w in B, ((2 / 3 : ℝ) * (θFn w + α * (-(1 / 2 : ℝ) * θFn w + 1)) ^ 2 +
        (1 / 3 : ℝ) * (θFn w + α * (-(1 / 2 : ℝ) * θFn w - 1)) ^ 2) ∂(P.map prefixK) := by
    have hpt : ∀ᵐ w ∂((P.map prefixK).restrict B),
        (1 - α) * (θFn w) ^ 2 + α / 25 ≤
          (2 / 3 : ℝ) * (θFn w + α * (-(1 / 2 : ℝ) * θFn w + 1)) ^ 2 +
            (1 / 3 : ℝ) * (θFn w + α * (-(1 / 2 : ℝ) * θFn w - 1)) ^ 2 := by
      filter_upwards [ae_restrict_mem hB_meas] with w hw
      obtain ⟨hlo, hhi⟩ := hθFn_bd w hw
      have hdiff : (2 / 3 : ℝ) * (θFn w + α * (-(1 / 2 : ℝ) * θFn w + 1)) ^ 2 +
            (1 / 3 : ℝ) * (θFn w + α * (-(1 / 2 : ℝ) * θFn w - 1)) ^ 2 -
          ((1 - α) * (θFn w) ^ 2 + α / 25) =
          α * ((2 / 3 : ℝ) * (1 - α / 2) * θFn w - 1 / 25) +
            α ^ 2 * (θFn w) ^ 2 / 4 + α ^ 2 := by ring
      have h1b : (2 / 3 : ℝ) * (80 / 81) * (1 / 16) ≤ (2 / 3 : ℝ) * (1 - α / 2) * θFn w := by
        have hm1 : (2 / 3 : ℝ) * (80 / 81) ≤ (2 / 3 : ℝ) * (1 - α / 2) := by linarith
        exact mul_le_mul hm1 hlo (by norm_num) (by linarith)
      have hmain : 0 ≤ (2 / 3 : ℝ) * (1 - α / 2) * θFn w - 1 / 25 := by linarith
      have h1 : 0 ≤ α * ((2 / 3 : ℝ) * (1 - α / 2) * θFn w - 1 / 25) :=
        mul_nonneg hα_pos.le hmain
      have h2 : 0 ≤ α ^ 2 * (θFn w) ^ 2 / 4 + α ^ 2 := by positivity
      linarith
    refine (integral_mono_ae Integrable.of_finite Integrable.of_finite hpt).trans_eq' ?_
    rw [integral_add Integrable.of_finite (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul, hμB_univ]
  have hr_hi : ∫ w in B, (θFn w) ^ 2 ∂(P.map prefixK) ≤ P.real A * (1 / 16) := by
    have hpt : ∀ᵐ w ∂((P.map prefixK).restrict B), (θFn w) ^ 2 ≤ (1 / 16 : ℝ) := by
      filter_upwards [ae_restrict_mem hB_meas] with w hw
      obtain ⟨hlo, hhi⟩ := hθFn_bd w hw
      have hsq : (θFn w) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hhi 2
      linarith
    exact (integral_mono_ae Integrable.of_finite (integrable_const _) hpt).trans_eq
      (by rw [integral_const, smul_eq_mul, hμB_univ])
  let RA := (P.real A)⁻¹ * ∫ ω in A,
    ‖delayAdaptiveSeq α α tavg1G (1 / 8) τ (fun s => ω s) (k + 1) - 0‖ ^ 2 ∂P
  have hRA_nn : 0 ≤ RA := mul_nonneg (inv_nonneg.mpr hPA_pos.le)
    (integral_nonneg fun _ => sq_nonneg _)
  have hRA_le : RA ≤ 1 / 16 := by
    dsimp only [RA]; rw [hr_split]
    have hmul := mul_le_mul_of_nonneg_left hr_hi (inv_nonneg.mpr hPA_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hPA_pos.ne', one_mul] at hmul
  have hj_final : (1 - α) * RA + α / 25 ≤
      (P.real A)⁻¹ * ∫ ω in A, adaptJ1 α α tavg1G (1 / 8) 0 τ (fun s => ω s) (k + 1) ∂P := by
    rw [hJ1_split]
    have hmul := mul_le_mul_of_nonneg_left hj_lo (inv_nonneg.mpr hPA_pos.le)
    rw [mul_add, ← mul_assoc ((P.real A)⁻¹) (P.real A),
      inv_mul_cancel₀ hPA_pos.ne', one_mul] at hmul
    have hRA_eq : RA = (P.real A)⁻¹ * ∫ w in B, (θFn w) ^ 2 ∂(P.map prefixK) := by
      dsimp only [RA]; rw [hr_split]
    rw [hRA_eq]; linarith
  have hk_bd : 10 * C₁₁ * ((k + 1 : ℕ) : ℝ) * α ^ 2 < α / 25 := by
    have hC1 : 600 * C₁₁ ≤ (k : ℝ) := by
      have hc : (600 * Nat.ceil C₁₁ + 600 : ℝ) ≤ k := by exact_mod_cast hk_C
      have hceil : C₁₁ ≤ Nat.ceil C₁₁ := Nat.le_ceil C₁₁
      linarith
    have hk_ge4 : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : 10 * C₁₁ * ((k + 1 : ℕ) : ℝ) ≤ (1 / 48 : ℝ) * (k : ℝ) ^ 2 := calc
      10 * C₁₁ * ((k + 1 : ℕ) : ℝ)
          ≤ 10 * C₁₁ * ((5 / 4 : ℝ) * k) := by
              gcongr; push_cast; linarith
      _ = (1 / 48 : ℝ) * (600 * C₁₁) * k := by ring
      _ ≤ (1 / 48 : ℝ) * (k : ℝ) * k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC1 (by norm_num)) hk_nn
      _ = (1 / 48 : ℝ) * (k : ℝ) ^ 2 := by ring
    have h2 : 10 * C₁₁ * ((k + 1 : ℕ) : ℝ) * α ≤ (1 / 48 : ℝ) := by
      have h3 : (k : ℝ) ^ 2 * α ≤ 1 := by
        dsimp [α]; rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
        exact hk_sq
      calc 10 * C₁₁ * ((k + 1 : ℕ) : ℝ) * α
          ≤ ((1 / 48 : ℝ) * (k : ℝ) ^ 2) * α := mul_le_mul_of_nonneg_right h1 hα_pos.le
        _ = (1 / 48 : ℝ) * ((k : ℝ) ^ 2 * α) := by ring
        _ ≤ (1 / 48 : ℝ) * 1 := mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = 1 / 48 := mul_one _
    have h3 : 10 * C₁₁ * ((k + 1 : ℕ) : ℝ) * α ^ 2 ≤ (1 / 48 : ℝ) * α := by
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 hα_pos.le
    linarith
  have hLHS : (1 - 2 * α * (1 / 2 : ℝ) + C₁₁ * 1 ^ 2 * (α ^ 2 * ((k + 1 : ℕ) : ℝ))) * RA +
      C₁₁ * 1 ^ 2 * (α ^ 2 * ((k + 1 : ℕ) : ℝ)) * (1 * α + 1 * 2) ^ 2 ≤
      (1 - α) * RA + 10 * C₁₁ * ((k + 1 : ℕ) : ℝ) * α ^ 2 := by
    have h2 : (1 * α + 1 * 2) ^ 2 ≤ (3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hsq_bd : RA + (1 * α + 1 * 2) ^ 2 ≤ 10 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsq_bd
      (show 0 ≤ C₁₁ * ((k + 1 : ℕ) : ℝ) * α ^ 2 by positivity)
    linarith
  exact (hLHS.trans_lt (by linarith)).trans_le hj_final

private noncomputable def tavg2G (θ : ℝ) (y : Fin 2) : ℝ :=
  if y = 0 then -(1 / 4 : ℝ) * θ + 1 else -θ - 1

private lemma tavg2G_lip : IsLipschitzGrowth tavg2G 1 1 := by
  refine ⟨one_pos, one_pos, fun θ₁ θ₂ y => ?_, fun θ y => ?_⟩
  · rcases fin2_cases y with rfl | rfl
    · simp only [tavg2G, ↓reduceIte, Real.norm_eq_abs, one_mul]
      rw [show (-(1 / 4 : ℝ) * θ₁ + 1) - (-(1 / 4 : ℝ) * θ₂ + 1) =
        -(1 / 4 : ℝ) * (θ₁ - θ₂) by ring, abs_mul]
      norm_num; nlinarith [abs_nonneg (θ₁ - θ₂)]
    · simp only [tavg2G, one_ne_zero, ↓reduceIte, Real.norm_eq_abs, one_mul]
      rw [show (-θ₁ - 1) - (-θ₂ - 1) = -(θ₁ - θ₂) by ring, abs_neg]
  · rcases fin2_cases y with rfl | rfl
    · simp only [tavg2G, ↓reduceIte, Real.norm_eq_abs, one_mul]
      calc |-(1 / 4 : ℝ) * θ + 1| ≤ |-(1 / 4 : ℝ) * θ| + |(1 : ℝ)| := abs_add_le _ _
        _ = 1 / 4 * |θ| + 1 := by rw [abs_mul]; norm_num
        _ ≤ |θ| + 1 := by linarith [abs_nonneg θ]
    · simp only [tavg2G, one_ne_zero, ↓reduceIte, Real.norm_eq_abs, one_mul]
      calc |-θ - 1| ≤ |-θ| + |-(1 : ℝ)| := by rw [sub_eq_add_neg]; exact abs_add_le _ _
        _ = |θ| + 1 := by rw [abs_neg]; norm_num

private lemma tavg2G_meanOp (hp : (2 / 3 : ℝ≥0) ≤ 1) (θ : ℝ) :
    meanOp tavg2G (twoStatePMF (2 / 3) hp).toMeasure θ = -(1 / 2 : ℝ) * θ + 1 / 3 := by
  rw [meanOp_def, integral_fintype Integrable.of_finite]
  simp only [Fin.sum_univ_two, Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    twoStatePMF_toReal_zero hp, twoStatePMF_toReal_one hp, smul_eq_mul, tavg2G,
    ↓reduceIte, one_ne_zero]
  norm_num; ring

/-- Counterexample to `lemma:tavg` (ii) (`main.tex:2194, 2454-2477`): under all Assumptions 1–4,
all Appendix A normalizations (`1 ≤ L`, `1 ≤ σ`, `‖θ₀‖ ≤ σ`, `‖θ*‖ ≤ σ`, `μ < 1`, `1 ≤ τMix`),
and `0 < α ≤ μ / (1152 * L ^ 2 * τMix)`, conditioning on `{I_t = 1}` at `τMix = 1` yields
`𝔼[K_{1,2} | I_1 = 1] > 121 / 48 > 2 * L ^ 2 * τMix * (𝔼[r_1² | I_1 = 1] + β²)` (because
`main.tex:2463-2466` drops a factor of `2`; see `adaptJ2_on_gate_le`). -/
theorem counterexample_lemma_tavg_ii :
    ∃ (M : Matrix.rowStochastic ℝ≥0 (Fin 2)) (π : PMF (Fin 2)) (g : ℝ → Fin 2 → ℝ)
      (θ₀ θStar μ L σ : ℝ) (τMix t : ℕ) (τ : ℕ → ℕ) (τMax : ℕ) (α : ℝ),
      let κ := Matrix.rowStochastic.toKernel M
      let P := markovChainLaw π.toMeasure κ
      let A : Set (ℕ → Fin 2) := {ω | updateGate α α g θ₀ τ (fun s => ω s) t}
      IsMarkovChain Filtration.piLE (fun n ω => ω n) κ P ∧
        κ.IsIrreducible Measure.count ∧ κ.IsAperiodic ∧
        κ.Invariant π.toMeasure ∧ IsSARoot g π.toMeasure θStar ∧
        IsStronglyMonotone g π.toMeasure θStar μ ∧ μ < 1 ∧
        IsLipschitzGrowth g L σ ∧ 1 ≤ L ∧ 1 ≤ σ ∧ ‖θ₀‖ ≤ σ ∧ ‖θStar‖ ≤ σ ∧
        IsBoundedDelay τ τMax ∧ 1 ≤ τMix ∧ τMix ≤ t ∧
        IsMixingTime g κ π.toMeasure α τMix ∧
        0 < α ∧ α ≤ μ / (1152 * L ^ 2 * (τMix : ℝ)) ∧
        α ≤ 1 / (12 * (τMix : ℝ) * L ^ 2) ∧ 0 < P.real A ∧
        2 * L ^ 2 * (τMix : ℝ) *
            ((P.real A)⁻¹ * ∫ ω in A,
              ‖delayAdaptiveSeq α α g θ₀ τ (fun s => ω s) t - θStar‖ ^ 2 ∂P +
              (L * α + L * σ) ^ 2) <
          (P.real A)⁻¹ * ∫ ω in A, adaptJ2 α α g θ₀ τ (fun s => ω s) t ∂P := by
  have hp : (2 / 3 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have hp0 : (0 : ℝ≥0) < 2 / 3 := by rw [← NNReal.coe_lt_coe]; norm_num
  have hp1 : (2 / 3 : ℝ≥0) < 1 := by rw [← NNReal.coe_lt_coe]; norm_num
  let M := iidTwoMatrix (2 / 3) hp
  let π := twoStatePMF (2 / 3) hp
  let κ := Matrix.rowStochastic.toKernel M
  let P := markovChainLaw π.toMeasure κ
  let τ : ℕ → ℕ := fun k => if k = 0 then 0 else 1
  let α : ℝ := 1 / 4000
  have hα_pos : 0 < α := by positivity
  have hmean : ∀ θ, meanOp tavg2G π.toMeasure θ = -(1 / 2 : ℝ) * θ + 1 / 3 := tavg2G_meanOp hp
  have hroot : IsSARoot tavg2G π.toMeasure (2 / 3) := by rw [isSARoot_iff, hmean]; norm_num
  have hmono : IsStronglyMonotone tavg2G π.toMeasure (2 / 3) (1 / 2) := by
    refine ⟨by norm_num, fun θ => ?_⟩
    rw [hmean, hmean, show (-(1 / 2 : ℝ) * θ + 1 / 3) - (-(1 / 2 : ℝ) * (2 / 3) + 1 / 3) =
      (-(1 / 2 : ℝ)) • (θ - 2 / 3) by simp [smul_eq_mul]; ring,
      real_inner_smul_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hτ : IsBoundedDelay τ 1 := fun k => by dsimp [τ]; split_ifs <;> omega
  have hMix : IsMixingTime tavg2G κ π.toMeasure α 1 :=
    iidTwoMatrix_isMixingTime hp tavg2G hα_pos.le
  let A : Set (ℕ → Fin 2) := {ω | updateGate α α tavg2G 1 τ (fun s => ω s) 1}
  have hθ1_on_A : ∀ ω : ℕ → Fin 2, ω 0 = 0 →
      delayAdaptiveSeq α α tavg2G 1 τ (fun s => ω s) 1 = 1 + 3 / 4 * α := fun ω h0 => by
    rw [delayAdaptiveSeq_succ]
    simp [τ, h0, tavg2G, hα_pos.le]; ring
  have hA_eq : A = {ω : ℕ → Fin 2 | ω 0 = 0} := by
    ext ω
    change updateGate α α tavg2G 1 τ (fun s => ω s) 1 ↔ ω 0 = 0
    simp only [updateGate_iff]
    rw [delayAdaptiveSeq_succ]
    simp only [τ, ↓reduceIte, one_ne_zero, Nat.sub_zero, delayAdaptiveSeq_zero, sub_self,
      norm_zero, hα_pos.le, smul_eq_mul, Real.norm_eq_abs]
    rcases fin2_cases (ω 0) with h0 | h0
    · simp [h0, tavg2G, α]; norm_num
    · simp [h0, tavg2G, α]; norm_num
  have hPA : P.real A = 2 / 3 := by
    rw [hA_eq, Measure.real_def, Measure.markovChainLaw_setOf_apply_eq_comp,
      pow_zero, Kernel.one_def, Measure.id_comp,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      twoStatePMF_toReal_zero hp]
    norm_num
  have hPA_pos : 0 < P.real A := by rw [hPA]; norm_num
  have hr_int : ∫ ω in A,
      ‖delayAdaptiveSeq α α tavg2G 1 τ (fun s => ω s) 1 - 2 / 3‖ ^ 2 ∂P =
      (2 / 3 : ℝ) * (1 / 3 + 3 / 4 * α) ^ 2 := by
    rw [iidTwo_set_integral_omega0_eq_zero hp hA_eq _ (fun _ => (1 / 3 + 3 / 4 * α) ^ 2)
      fun ω h0 => by rw [hθ1_on_A ω h0, Real.norm_eq_abs, sq_abs]; ring]
    push_cast; ring
  have hj_int : ∫ ω in A, adaptJ2 α α tavg2G 1 τ (fun s => ω s) 1 ∂P =
      (2 / 3 : ℝ) * ((2 / 3 : ℝ) * (-3 / 16 * α) ^ 2 +
        (1 / 3 : ℝ) * (-11 / 4 - 3 / 4 * α) ^ 2) := by
    rw [iidTwo_set_integral_omega0_eq_zero hp hA_eq _
      (fun y => if y = 0 then (-3 / 16 * α) ^ 2 else (-11 / 4 - 3 / 4 * α) ^ 2)
      fun ω h0 => by
        rw [adaptJ2_def, adaptErr_def, hθ1_on_A ω h0]
        simp only [τ, one_ne_zero, ↓reduceIte, Nat.sub_self, delayAdaptiveSeq_zero, h0,
          Real.norm_eq_abs, sq_abs]
        rcases fin2_cases (ω 1) with h1 | h1 <;> simp [h1, tavg2G] <;> ring]
    push_cast; ring
  refine ⟨M, π, tavg2G, 1, 2 / 3, 1 / 2, 1, 1, 1, 1, τ, 1, α,
    isMarkovChain_markovChainLaw π.toMeasure κ,
    iidTwoMatrix_isIrreducible hp0 hp1, iidTwoMatrix_isAperiodic hp0 hp1,
    iidTwoMatrix_invariant hp, hroot, hmono, by norm_num, tavg2G_lip,
    le_rfl, le_rfl, by norm_num, by norm_num, hτ, le_rfl, le_rfl, hMix,
    hα_pos, by dsimp [α]; norm_num, by dsimp [α]; norm_num, hPA_pos, ?_⟩
  rw [hr_int, hj_int, hPA]
  dsimp only [α]; norm_num

end CounterexampleLemma10

section DriftAndInitialErrata

private lemma zero_lt_half_nnreal : (0 : ℝ≥0) < 1 / 2 := by rw [← NNReal.coe_lt_coe]; norm_num

private lemma half_lt_one_nnreal : (1 / 2 : ℝ≥0) < 1 := by rw [← NNReal.coe_lt_coe]; norm_num

private lemma half_le_one_nnreal : (1 / 2 : ℝ≥0) ≤ 1 := half_lt_one_nnreal.le

private lemma fairTwoState_props (g : ℝ → Fin 2 → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    let hp : (1 / 2 : ℝ≥0) ≤ 1 := half_le_one_nnreal
    let M := iidTwoMatrix (1 / 2) hp
    let π := twoStatePMF (1 / 2) hp
    let κ := Matrix.rowStochastic.toKernel M
    let P := markovChainLaw π.toMeasure κ
    IsMarkovChain Filtration.piLE (fun n ω => ω n) κ P ∧
      κ.IsIrreducible Measure.count ∧ κ.IsAperiodic ∧ κ.Invariant π.toMeasure ∧
      IsMixingTime g κ π.toMeasure α 1 ∧
      ∀ θ, meanOp g π.toMeasure θ = (1 / 2 : ℝ) * g θ 0 + (1 / 2 : ℝ) * g θ 1 := by
  intro hp M π κ P
  refine ⟨isMarkovChain_markovChainLaw π.toMeasure κ,
    iidTwoMatrix_isIrreducible zero_lt_half_nnreal half_lt_one_nnreal,
    iidTwoMatrix_isAperiodic zero_lt_half_nnreal half_lt_one_nnreal,
    iidTwoMatrix_invariant hp, iidTwoMatrix_isMixingTime hp g hα, fun θ => ?_⟩
  rw [meanOp_def, integral_fintype Integrable.of_finite]
  dsimp only [π]
  simp only [Fin.sum_univ_two, Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    twoStatePMF_toReal_zero hp, twoStatePMF_toReal_one hp, smul_eq_mul]
  norm_num

private noncomputable def linHalfG (θ : ℝ) (_ : Fin 2) : ℝ := -(1 / 2 : ℝ) * θ

private noncomputable def symSignG (θ : ℝ) (y : Fin 2) : ℝ :=
  if y = 0 then -θ else θ

private lemma symSignG_lip : IsLipschitzGrowth symSignG 1 1 := by
  refine ⟨one_pos, one_pos, fun θ₁ θ₂ y => ?_, fun θ y => ?_⟩
  · rcases fin2_cases y with rfl | rfl <;>
      simp only [symSignG, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, one_mul]
    · rw [show -θ₁ - -θ₂ = -(θ₁ - θ₂) by ring, abs_neg]
    · exact le_rfl
  · rcases fin2_cases y with rfl | rfl <;>
      simp only [symSignG, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, one_mul]
    · rw [abs_neg]; linarith
    · linarith

private lemma symSignG_seq_eval {α : ℝ} (hα : 0 ≤ α) :
    let o : ℕ → Fin 2 := fun k => if k < 54 then 1 else 0
    delayAdaptiveSeq α α symSignG 1 (fun _ => 0) o 54 = (1 + α) ^ 54 ∧
      delayAdaptiveSeq α α symSignG 1 (fun _ => 0) o 108 = (1 + α) ^ 54 * (1 - α) ^ 54 := by
  intro o
  have h1 : ∀ m ≤ 54, delayAdaptiveSeq α α symSignG 1 (fun _ => 0) o m = (1 + α) ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
        have ho : o m = 1 := by dsimp [o]; split_ifs <;> [rfl; omega]
        rw [delayAdaptiveSeq_succ]
        simp only [Nat.sub_zero, sub_self, norm_zero, hα, ↓reduceIte, ho, symSignG,
          one_ne_zero, smul_eq_mul]
        rw [ih (Nat.le_of_succ_le hm), pow_succ]
        ring
  have h54 := h1 54 le_rfl
  refine ⟨h54, ?_⟩
  set c : ℝ := (1 + α) ^ 54
  have h2 : ∀ j, delayAdaptiveSeq α α symSignG 1 (fun _ => 0) o (54 + j) = c * (1 - α) ^ j := by
    intro j
    induction j with
    | zero => simp [h54, c]
    | succ j ih =>
        have ho : o (54 + j) = 0 := by dsimp [o]; split_ifs <;> [omega; rfl]
        rw [← Nat.add_assoc, delayAdaptiveSeq_succ]
        simp only [Nat.sub_zero, sub_self, norm_zero, hα, ↓reduceIte, ho, symSignG, smul_eq_mul]
        rw [ih, pow_succ]
        ring
  exact h2 54

/-- Counterexample to `lemma:lemmaSrikantOurs` (`main.tex:2178-2184`) when the step-size restriction
`α * τ * L ≤ 1 / 4` (implicitly invoked at `main.tex:2240`) is omitted: all Assumptions 1–4, all
Appendix A normalizations (`1 ≤ L`, `1 ≤ σ`, `‖θ₀‖ ≤ σ`, `‖θ*‖ ≤ σ`, `μ < 1`, `1 ≤ τMix`), and
Appendix B.3's step-size regime (`ε = α`, `0 < α ≤ 1 / (12 * τMix * L ^ 2)`) hold, yet
`‖θ_t - θ_{t-τ}‖ > 4 α τ L (‖θ_t - θ*‖ + 2 max(ε + σ, L ε + L σ))`. -/
theorem counterexample_lemma_srikant_ours_step :
    ∃ (M : Matrix.rowStochastic ℝ≥0 (Fin 2)) (π : PMF (Fin 2)) (g : ℝ → Fin 2 → ℝ)
      (θ₀ θStar μ L σ : ℝ) (τMix τ t : ℕ) (τseq : ℕ → ℕ) (τMax : ℕ) (α ε : ℝ) (o : ℕ → Fin 2),
      let κ := Matrix.rowStochastic.toKernel M
      let P := markovChainLaw π.toMeasure κ
      IsMarkovChain Filtration.piLE (fun n ω => ω n) κ P ∧
        κ.IsIrreducible Measure.count ∧ κ.IsAperiodic ∧ κ.Invariant π.toMeasure ∧
        IsSARoot g π.toMeasure θStar ∧ IsStronglyMonotone g π.toMeasure θStar μ ∧
        μ < 1 ∧ IsLipschitzGrowth g L σ ∧ 1 ≤ L ∧ 1 ≤ σ ∧ ‖θ₀‖ ≤ σ ∧ ‖θStar‖ ≤ σ ∧
        IsBoundedDelay τseq τMax ∧ 1 ≤ τ ∧ τ ≤ t ∧ 1 ≤ τMix ∧ IsMixingTime g κ π.toMeasure α τMix ∧
        0 < α ∧ α ≤ 1 / (12 * (τMix : ℝ) * L ^ 2) ∧ ε = α ∧
        4 * α * (τ : ℝ) * L *
            (‖delayAdaptiveSeq α ε g θ₀ τseq o t - θStar‖ +
              2 * max (ε + σ) (L * ε + L * σ)) <
          ‖delayAdaptiveSeq α ε g θ₀ τseq o t - delayAdaptiveSeq α ε g θ₀ τseq o (t - τ)‖ := by
  have hp : (99 / 100 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have hp0 : (0 : ℝ≥0) < 99 / 100 := by rw [← NNReal.coe_lt_coe]; norm_num
  have hp1 : (99 / 100 : ℝ≥0) < 1 := by rw [← NNReal.coe_lt_coe]; norm_num
  let M := iidTwoMatrix (99 / 100) hp
  let π := twoStatePMF (99 / 100) hp
  let κ := Matrix.rowStochastic.toKernel M
  let P := markovChainLaw π.toMeasure κ
  have hmean : ∀ θ, meanOp symSignG π.toMeasure θ = -(98 / 100 : ℝ) * θ := fun θ => by
    rw [meanOp_def, integral_fintype Integrable.of_finite]
    dsimp only [π]
    simp only [Fin.sum_univ_two, Measure.real_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      twoStatePMF_toReal_zero hp, twoStatePMF_toReal_one hp, smul_eq_mul, symSignG,
      ↓reduceIte, one_ne_zero]
    norm_num; ring
  have hroot : IsSARoot symSignG π.toMeasure 0 := by rw [isSARoot_iff, hmean]; norm_num
  have hmono : IsStronglyMonotone symSignG π.toMeasure 0 (98 / 100) := by
    refine ⟨by norm_num, fun θ => ?_⟩
    rw [hmean, hmean, sub_zero, mul_zero, sub_zero,
      show -(98 / 100 : ℝ) * θ = (-(98 / 100 : ℝ)) • θ from rfl,
      real_inner_smul_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  let o : ℕ → Fin 2 := fun k => if k < 54 then 1 else 0
  obtain ⟨h54, h108⟩ := symSignG_seq_eval (α := 1 / 12) (by norm_num)
  refine ⟨M, π, symSignG, 1, 0, 98 / 100, 1, 1, 1, 54, 108, fun _ => 0, 0, 1 / 12, 1 / 12, o,
    isMarkovChain_markovChainLaw π.toMeasure κ,
    iidTwoMatrix_isIrreducible hp0 hp1, iidTwoMatrix_isAperiodic hp0 hp1,
    iidTwoMatrix_invariant hp, hroot, hmono, by norm_num, symSignG_lip,
    le_rfl, le_rfl, by norm_num, by norm_num, fun _ => ⟨Nat.zero_le _, le_rfl⟩,
    by omega, by omega, le_rfl, iidTwoMatrix_isMixingTime hp symSignG (by norm_num),
    by norm_num, by norm_num, rfl, ?_⟩
  have hsub : 108 - 54 = 54 := by omega
  rw [hsub, h108, h54]
  simp only [sub_zero, Real.norm_eq_abs]
  have hprod : ((1 + 1 / 12 : ℝ) ^ 54 * (1 - 1 / 12 : ℝ) ^ 54) = (143 / 144 : ℝ) ^ 54 := by
    rw [← mul_pow]; norm_num
  have h108_nonneg : 0 ≤ (143 / 144 : ℝ) ^ 54 := by positivity
  have h108_le : (143 / 144 : ℝ) ^ 54 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h54_ge : (64 : ℝ) ≤ (1 + 1 / 12 : ℝ) ^ 54 := by norm_num
  rw [hprod, abs_of_nonneg h108_nonneg,
    abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ (1 + 1 / 12 : ℝ) ^ 54 - (143 / 144 : ℝ) ^ 54)]
  have hmax : max ((1 / 12 : ℝ) + 1) (1 * (1 / 12 : ℝ) + 1 * 1) = 13 / 12 := by norm_num
  rw [hmax]
  linarith

private noncomputable def smallLipG (θ : ℝ) (y : Fin 2) : ℝ :=
  -(1 / 16 : ℝ) * θ + (if y = 0 then (10 : ℝ) else -10)

private lemma smallLipG_lip : IsLipschitzGrowth smallLipG (1 / 16) 160 := by
  refine ⟨by norm_num, by norm_num, fun θ₁ θ₂ y => ?_, fun θ y => ?_⟩
  · rcases fin2_cases y with rfl | rfl <;>
      simp only [smallLipG, ↓reduceIte, one_ne_zero, Real.norm_eq_abs]
    · rw [show (-(1 / 16 : ℝ) * θ₁ + 10) - (-(1 / 16 : ℝ) * θ₂ + 10) =
        -(1 / 16 : ℝ) * (θ₁ - θ₂) by ring, abs_mul]
      norm_num
    · rw [show (-(1 / 16 : ℝ) * θ₁ + -10) - (-(1 / 16 : ℝ) * θ₂ + -10) =
        -(1 / 16 : ℝ) * (θ₁ - θ₂) by ring, abs_mul]
      norm_num
  · rcases fin2_cases y with rfl | rfl <;>
      simp only [smallLipG, ↓reduceIte, one_ne_zero, Real.norm_eq_abs]
    · calc |-(1 / 16 : ℝ) * θ + 10| ≤ |-(1 / 16 : ℝ) * θ| + |(10 : ℝ)| := abs_add_le _ _
        _ = 1 / 16 * |θ| + 10 := by rw [abs_mul]; norm_num
        _ = 1 / 16 * (|θ| + 160) := by ring
    · calc |-(1 / 16 : ℝ) * θ + -10| ≤ |-(1 / 16 : ℝ) * θ| + |(-10 : ℝ)| := abs_add_le _ _
        _ = 1 / 16 * |θ| + 10 := by rw [abs_mul]; norm_num
        _ = 1 / 16 * (|θ| + 160) := by ring

/-- Counterexample to `lemma:lemmaSrikantOurs` (`main.tex:2178-2184`) when `β = L * ε + L * σ`
is used instead of `β = ε + σ` (when `L < 1` is not ruled out): even with `α * τ * L ≤ 1 / 4`,
`‖θ₀‖ ≤ σ`, `‖θ*‖ ≤ σ`, and `μ < 1`, the bound with `β = L * ε + L * σ` fails (`1/10 > 0.05025`). -/
theorem counterexample_lemma_srikant_ours_beta :
    ∃ (M : Matrix.rowStochastic ℝ≥0 (Fin 2)) (π : PMF (Fin 2)) (g : ℝ → Fin 2 → ℝ)
      (θ₀ θStar μ L σ : ℝ) (τMix τ t : ℕ) (τseq : ℕ → ℕ) (τMax : ℕ) (α ε : ℝ) (o : ℕ → Fin 2),
      let κ := Matrix.rowStochastic.toKernel M
      let P := markovChainLaw π.toMeasure κ
      IsMarkovChain Filtration.piLE (fun n ω => ω n) κ P ∧
        κ.IsIrreducible Measure.count ∧ κ.IsAperiodic ∧ κ.Invariant π.toMeasure ∧
        IsSARoot g π.toMeasure θStar ∧ IsStronglyMonotone g π.toMeasure θStar μ ∧
        μ < 1 ∧ IsLipschitzGrowth g L σ ∧ 1 ≤ σ ∧ ‖θ₀‖ ≤ σ ∧ ‖θStar‖ ≤ σ ∧
        IsBoundedDelay τseq τMax ∧ τ ≤ t ∧ 1 ≤ τMix ∧ IsMixingTime g κ π.toMeasure α τMix ∧
        0 < α ∧ 0 ≤ ε ∧ α * (τ : ℝ) * L ≤ 1 / 4 ∧
        4 * α * (τ : ℝ) * L * (‖delayAdaptiveSeq α ε g θ₀ τseq o t - θStar‖ + 2 * (L * ε + L * σ)) <
          ‖delayAdaptiveSeq α ε g θ₀ τseq o t - delayAdaptiveSeq α ε g θ₀ τseq o (t - τ)‖ := by
  obtain ⟨hMC, hIrr, hAp, hInv, hMix, hmean0⟩ :=
    fairTwoState_props smallLipG (by norm_num : (0 : ℝ) ≤ 1 / 100)
  have hmean : ∀ θ, meanOp smallLipG (twoStatePMF (1 / 2) half_le_one_nnreal).toMeasure θ =
      -(1 / 16 : ℝ) * θ := fun θ => by
    rw [hmean0 θ]; simp [smallLipG]; ring
  have hroot : IsSARoot smallLipG (twoStatePMF (1 / 2) half_le_one_nnreal).toMeasure 0 := by
    rw [isSARoot_iff, hmean]; norm_num
  have hmono : IsStronglyMonotone smallLipG
      (twoStatePMF (1 / 2) half_le_one_nnreal).toMeasure 0 (1 / 16) := by
    refine ⟨by norm_num, fun θ => ?_⟩
    rw [hmean, hmean, sub_zero, mul_zero, sub_zero,
      show -(1 / 16 : ℝ) * θ = (-(1 / 16 : ℝ)) • θ from rfl,
      real_inner_smul_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  refine ⟨iidTwoMatrix (1 / 2) half_le_one_nnreal, twoStatePMF (1 / 2) half_le_one_nnreal,
    smallLipG, 0, 0, 1 / 16, 1 / 16, 160, 1, 1, 1, fun _ => 0, 0, 1 / 100, 0, fun _ => 0,
    hMC, hIrr, hAp, hInv, hroot, hmono, by norm_num, smallLipG_lip,
    by norm_num, by norm_num, by norm_num, fun _ => ⟨Nat.zero_le _, le_rfl⟩, le_rfl, le_rfl,
    hMix, by norm_num, le_rfl, by norm_num, ?_⟩
  rw [delayAdaptiveSeq_succ]
  simp only [Nat.sub_self, delayAdaptiveSeq_zero, sub_self, norm_zero, le_rfl, ↓reduceIte,
    smallLipG, smul_eq_mul]
  norm_num

private noncomputable def shiftedLinG (θ : ℝ) (_ : Fin 2) : ℝ := -(1 / 2 : ℝ) * (θ + 1)

private lemma shiftedLinG_lip : IsLipschitzGrowth shiftedLinG 1 1 := by
  refine ⟨one_pos, one_pos, fun θ₁ θ₂ _ => ?_, fun θ _ => ?_⟩
  · simp only [shiftedLinG, Real.norm_eq_abs, one_mul]
    rw [show -(1 / 2 : ℝ) * (θ₁ + 1) - -(1 / 2 : ℝ) * (θ₂ + 1) =
      -(1 / 2 : ℝ) * (θ₁ - θ₂) by ring, abs_mul]
    norm_num; nlinarith [abs_nonneg (θ₁ - θ₂)]
  · simp only [shiftedLinG, Real.norm_eq_abs, one_mul]
    calc |-(1 / 2 : ℝ) * (θ + 1)| = 1 / 2 * |θ + 1| := by rw [abs_mul]; norm_num
      _ ≤ 1 / 2 * (|θ| + |(1 : ℝ)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ ≤ |θ| + 1 := by norm_num; linarith [abs_nonneg θ]

/-- Counterexample to `eq:initial_cond` (`r_t² ≤ 3 σ²` for `t ≤ τMix`, `main.tex:2693-2700`):
even under all Assumptions 1–4 and all Appendix A normalizations (`L ≥ 1`, `σ ≥ max{‖θ₀‖, ‖θ*‖}`,
`μ < 1`, `τMix ≥ 1`, `0 < α ≤ 1 / (68 τMix L²)`), `r_0²` can reach `4 σ²`, giving
`‖θ₁ - θ*‖² = (1.99)² = 3.9601 > 3 σ²` (repaired bound in `DelayAdaptiveMixing.lean`: `6 σ²`). -/
theorem counterexample_initial_cond :
    ∃ (M : Matrix.rowStochastic ℝ≥0 (Fin 2)) (π : PMF (Fin 2)) (g : ℝ → Fin 2 → ℝ)
      (θ₀ θStar μ L σ : ℝ) (τMix t : ℕ) (τseq : ℕ → ℕ) (τMax : ℕ) (α : ℝ),
      let κ := Matrix.rowStochastic.toKernel M
      let P := markovChainLaw π.toMeasure κ
      IsSARoot g π.toMeasure θStar ∧ IsStronglyMonotone g π.toMeasure θStar μ ∧
        μ < 1 ∧ IsLipschitzGrowth g L σ ∧ 1 ≤ L ∧ 1 ≤ σ ∧ ‖θ₀‖ ≤ σ ∧ ‖θStar‖ ≤ σ ∧
        IsBoundedDelay τseq τMax ∧ 1 ≤ τMix ∧ t ≤ τMix ∧ IsMixingTime g κ π.toMeasure α τMix ∧
        IsMarkovChain Filtration.piLE (fun n ω => ω n) κ P ∧
        κ.IsIrreducible Measure.count ∧ κ.IsAperiodic ∧ κ.Invariant π.toMeasure ∧
        0 < α ∧ α ≤ 1 / (68 * (τMix : ℝ) * L ^ 2) ∧
        3 * σ ^ 2 <
          ∫ ω, ‖delayAdaptiveSeq α α g θ₀ τseq (fun k => ω k) t - θStar‖ ^ 2 ∂P := by
  obtain ⟨hMC, hIrr, hAp, hInv, hMix, hmean0⟩ :=
    fairTwoState_props shiftedLinG (by norm_num : (0 : ℝ) ≤ 1 / 100)
  have hmean : ∀ θ, meanOp shiftedLinG (twoStatePMF (1 / 2) half_le_one_nnreal).toMeasure θ =
      -(1 / 2 : ℝ) * (θ + 1) := fun θ => by
    rw [hmean0 θ]; simp [shiftedLinG]; ring
  have hroot : IsSARoot shiftedLinG (twoStatePMF (1 / 2) half_le_one_nnreal).toMeasure (-1) := by
    rw [isSARoot_iff, hmean]; norm_num
  have hmono : IsStronglyMonotone shiftedLinG
      (twoStatePMF (1 / 2) half_le_one_nnreal).toMeasure (-1) (1 / 2) := by
    refine ⟨by norm_num, fun θ => ?_⟩
    rw [hmean, hmean]
    have hz : -(1 / 2 : ℝ) * (-1 + 1) = 0 := by norm_num
    rw [hz, sub_zero, sub_neg_eq_add,
      show -(1 / 2 : ℝ) * (θ + 1) = (-(1 / 2 : ℝ)) • (θ + 1) from rfl,
      real_inner_smul_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  refine ⟨iidTwoMatrix (1 / 2) half_le_one_nnreal, twoStatePMF (1 / 2) half_le_one_nnreal,
    shiftedLinG, 1, -1, 1 / 2, 1, 1, 1, 1, fun _ => 0, 0, 1 / 100,
    hroot, hmono, by norm_num, shiftedLinG_lip,
    le_rfl, le_rfl, by norm_num, by norm_num, fun _ => ⟨Nat.zero_le _, le_rfl⟩, le_rfl, le_rfl,
    hMix, hMC, hIrr, hAp, hInv, by norm_num, by norm_num, ?_⟩
  have hval : ∀ ω : ℕ → Fin 2,
      ‖delayAdaptiveSeq (1 / 100) (1 / 100) shiftedLinG 1 (fun _ => 0) (fun k => ω k) 1 -
        (-1 : ℝ)‖ ^ 2 = (199 / 100 : ℝ) ^ 2 := fun ω => by
    rw [delayAdaptiveSeq_succ]
    simp only [Nat.sub_self, delayAdaptiveSeq_zero, sub_self, norm_zero,
      show (0 : ℝ) ≤ 1 / 100 by norm_num, ↓reduceIte, shiftedLinG, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    norm_num
  simp_rw [hval]
  rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
  norm_num

/-- Non-WLOG witnesses for Appendix A normalizations (`main.tex:974-977`):
(1) a valid system with sharp `μ = 2 ≥ 1`; (2) a valid system with sharp `L = 1 / 2 < 1`;
(3) operator rescaling `g ↦ 2 • g` breaks `IsMixingTime` at fixed `(symTwoMatrix, π, α)`. -/
theorem counterexample_appendixA_wlog :
    (∃ (π : PMF (Fin 2)) (g : ℝ → Fin 2 → ℝ) (θStar μ : ℝ),
      IsSARoot g π.toMeasure θStar ∧ IsStronglyMonotone g π.toMeasure θStar μ ∧ ¬ μ < 1) ∧
    (∃ (g : ℝ → Fin 2 → ℝ) (L σ : ℝ),
      IsLipschitzGrowth g L σ ∧ ¬ 1 ≤ L) ∧
    (∃ (M : Matrix.rowStochastic ℝ≥0 (Fin 2)) (π : PMF (Fin 2)) (g : ℝ → Fin 2 → ℝ)
      (α : ℝ) (τMix : ℕ),
      let κ := Matrix.rowStochastic.toKernel M
      IsMixingTime g κ π.toMeasure α τMix ∧
        ¬ IsMixingTime (fun θ y => (2 : ℝ) • g θ y) κ π.toMeasure α τMix) := by
  have hp : (1 / 2 : ℝ≥0) ≤ 1 := half_le_one_nnreal
  let π := twoStatePMF (1 / 2) hp
  refine ⟨⟨π, fun θ _ => -(2 : ℝ) * θ, 0, 2, ?_, ?_, by norm_num⟩,
    ⟨linHalfG, 1 / 2, 1, ?_, by norm_num⟩,
    ⟨symTwoMatrix, π, tavg1G, 1 / 2, 1, ?_, ?_⟩⟩
  · simp [isSARoot_iff, meanOp_def, integral_fintype Integrable.of_finite]
  · refine ⟨by norm_num, fun θ => ?_⟩
    have hm : ∀ x, meanOp (fun θ _ => -(2 : ℝ) * θ) π.toMeasure x = -(2 : ℝ) * x := fun x => by
      rw [meanOp_def, integral_fintype Integrable.of_finite]
      dsimp only [π]
      simp only [Measure.real_def,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        twoStatePMF_toReal_zero hp, twoStatePMF_toReal_one hp, smul_eq_mul, Fin.sum_univ_two]
      ring
    rw [hm, hm, sub_zero, mul_zero, sub_zero,
      show -(2 : ℝ) * θ = (-(2 : ℝ)) • θ from rfl,
      real_inner_smul_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  · refine ⟨by norm_num, one_pos, fun θ₁ θ₂ _ => ?_, fun θ _ => ?_⟩
    · simp only [linHalfG, Real.norm_eq_abs]
      rw [show -(1 / 2 : ℝ) * θ₁ - -(1 / 2 : ℝ) * θ₂ = -(1 / 2 : ℝ) * (θ₁ - θ₂) by ring, abs_mul]
      norm_num
    · simp only [linHalfG, Real.norm_eq_abs, abs_mul]
      norm_num
  · intro θ x m hm
    rw [condExpKernelOp_def, meanOp_def, integral_fintype Integrable.of_finite,
      integral_fintype Integrable.of_finite]
    let κ := Matrix.rowStochastic.toKernel symTwoMatrix
    have hpow : ∀ y : Fin 2, ((κ ^ m) x).real {y} =
        ((symTwoMatrix.val.map NNReal.toReal) ^ m) x y := fun y => by
      rw [Measure.real_def, ← Matrix.rowStochastic.toKernel_pow,
        Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow]
      clear hm
      induction m generalizing x y with
      | zero =>
          rcases fin2_cases x with rfl | rfl <;>
            rcases fin2_cases y with rfl | rfl <;> simp
      | succ m ihm =>
          simp only [ENNReal.coe_toReal] at ihm ⊢
          rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
            Fin.sum_univ_two, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul]
          rw [ihm x 0, ihm x 1]; simp only [Matrix.map_apply]
    dsimp only [π]
    simp only [Fin.sum_univ_two, Measure.real_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), smul_eq_mul,
      twoStatePMF_toReal_zero hp, twoStatePMF_toReal_one hp]
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
    have h0 := hpow 0; have h1 := hpow 1
    simp only [Measure.real_def] at h0 h1
    rw [h0, h1, symTwoMatrix_pow m x 0, symTwoMatrix_pow m x 1]
    simp only [tavg1G, ↓reduceIte, one_ne_zero]
    have hcle : (1 / 3 : ℝ) ^ m ≤ 1 / 2 := calc
      (1 / 3 : ℝ) ^ m ≤ (1 / 3 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      _ ≤ 1 / 2 := by norm_num
    rcases fin2_cases x with rfl | rfl
    · simp only [↓reduceIte, zero_ne_one, Real.norm_eq_abs]
      have heq : (1 / 2 + 1 / 2 * (1 / 3 : ℝ) ^ m) * (-(1 / 2) * θ + 1) +
            (1 / 2 + -(1 / 2) * (1 / 3 : ℝ) ^ m) * (-(1 / 2) * θ - 1) -
            ((1 / 2 : ℝ) * (-(1 / 2) * θ + 1) + (1 - 1 / 2) * (-(1 / 2) * θ - 1)) =
          (1 / 3 : ℝ) ^ m := by ring
      rw [heq, abs_of_nonneg (by positivity)]
      exact hcle.trans (le_mul_of_one_le_right (by norm_num) (by linarith [abs_nonneg θ]))
    · simp only [↓reduceIte, one_ne_zero, Real.norm_eq_abs]
      have heq' : (1 / 2 + -(1 / 2) * (1 / 3 : ℝ) ^ m) * (-(1 / 2) * θ + 1) +
            (1 / 2 + 1 / 2 * (1 / 3 : ℝ) ^ m) * (-(1 / 2) * θ - 1) -
            ((1 / 2 : ℝ) * (-(1 / 2) * θ + 1) + (1 - 1 / 2) * (-(1 / 2) * θ - 1)) =
          -((1 / 3 : ℝ) ^ m) := by ring
      rw [heq', abs_neg, abs_of_nonneg (by positivity)]
      exact hcle.trans (le_mul_of_one_le_right (by norm_num) (by linarith [abs_nonneg θ]))
  · intro hmix
    have h0 := hmix (0 : ℝ) (0 : Fin 2) 1 le_rfl
    rw [condExpKernelOp_def, meanOp_def, pow_one, integral_fintype Integrable.of_finite,
      integral_fintype Integrable.of_finite] at h0
    dsimp only [π] at h0
    simp only [Fin.sum_univ_two, Measure.real_def,
      Matrix.rowStochastic.toKernel_apply_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      twoStatePMF_toReal_zero hp, twoStatePMF_toReal_one hp, symTwoMatrix_val_apply,
      tavg1G, ↓reduceIte, one_ne_zero, smul_eq_mul, ENNReal.coe_toReal] at h0
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num] at h0
    norm_num at h0

end DriftAndInitialErrata

end Papers.arxiv_2402_11800
