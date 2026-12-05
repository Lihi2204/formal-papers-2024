/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuanghua Liu, Bryan Kian Hsiang Low,
   "Decentralized Sum-of-Nonconvex Optimization", arXiv:2402.02356v1,
   https://arxiv.org/abs/2402.02356v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02356.InnerSVRG

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# PMGT-SVRG Outer Loop, Repaired Gradient Tracking, and One-Step Recurrence (`arXiv:2402.02356v1`)

Formalizes the outer product sampling measure (`outerEpochMeasure`), the repaired causal
PMGT-SVRG outer loop (`SvrgOuterState`, `svrgOuterStep`, `svrgOuterTrace`), the causal gradient
tracking consensus bound (`svrgSHatNext_consensus_sq_le`), and the conditional one-step bounds
(`svrgOuterStep_phi_le`, `svrgOuterStep_disp_le`, `svrgOuterStep_potential_le`) for Section D
(`appendix.tex:1185-1389`).

## Formalization Notes

* `appendix.tex:1199, 1203, 1213`: Algorithm 3 omits `\hat{s}^0` initialization (set to
  `\mathbf{1} \nabla f(x_0)`), writes a dead line `\mathbf{w}^0 = FastMix(\mathbf{y}^k, M)`
  overwritten by `w_i^0 = y_i^k`, and includes an unused Katyusha update for `q_i^{k+1}`.
* `appendix.tex:1201, 1224, 1237`: causal update `\nu_i^{k+1} = \hat{s}_i^k + \nabla f_i(y_i^k) -`
  `\nabla f_i(y_i^{k-1})` uses `y^k` and `y^{k-1}` rather than `y^{k+1}`, applying `P.ℓ₂²`
  off consensus and `P.ℓ₁ * P.ℓ₂` on the mean difference `ȳ^k - ȳ^{k-1}`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2402_02356

section OuterMeasures

private def outerSnocSigmaEquiv (α : Type*) (k : ℕ) :
    (Σ _ : Fin k → α, α) ≃ (Fin (k + 1) → α) where
  toFun q := Fin.snoc (α := fun _ ↦ α) q.1 q.2
  invFun ξ := ⟨fun s ↦ ξ s.castSucc, ξ (Fin.last k)⟩
  left_inv := fun ⟨_, _⟩ ↦ Sigma.ext (funext fun _ ↦ by simp) (heq_of_eq (by simp))
  right_inv _ := funext fun s ↦
    Fin.lastCases (by simp [Fin.snoc_last]) (fun _ ↦ by simp [Fin.snoc_castSucc]) s

private lemma measurableSingletonClass_epochSample (m b n : ℕ) :
    MeasurableSingletonClass (EpochSample m b n) :=
  ⟨fun ⟨t, ξ⟩ ↦ by
    change MeasurableSet[⨅ a, MeasurableSpace.map (Sigma.mk a) inferInstance] _
    rw [MeasurableSpace.measurableSet_iInf]; intro s
    change MeasurableSet (Sigma.mk s ⁻¹' ({⟨t, ξ⟩} : Set (EpochSample m b n)))
    by_cases h : s = t
    · subst h; rw [show Sigma.mk s ⁻¹' ({⟨s, ξ⟩} : Set (EpochSample m b n)) = {ξ} by ext; simp]
      exact measurableSet_singleton ξ
    · rw [show Sigma.mk s ⁻¹' ({⟨t, ξ⟩} : Set (EpochSample m b n)) = ∅ by ext; simp [h]]
      exact MeasurableSet.empty⟩

private lemma sum_dirac_smul_singleton {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : α → ℝ≥0∞) (a : α) : (Measure.sum fun x ↦ w x • Measure.dirac x) {a} = w a := by
  rw [Measure.sum_apply _ (MeasurableSet.singleton a), tsum_eq_single a]
  · simp [smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton a)]
  · intro x h; simp [smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton a), h]

/-- Product probability measure over `K` independent PMGT-SVRG outer epochs on `EpochSample`. -/
def outerEpochMeasure (K m b n : ℕ) (p : unitInterval) : Measure (Fin K → EpochSample m b n) :=
  Measure.sum fun ξ : Fin K → EpochSample m b n ↦
    (∏ j : Fin K, epochMeasure m b n p {ξ j}) • Measure.dirac ξ

theorem outerEpochMeasure_def (K m b n : ℕ) (p : unitInterval) :
    outerEpochMeasure K m b n p = Measure.sum fun ξ : Fin K → EpochSample m b n ↦
      (∏ j : Fin K, epochMeasure m b n p {ξ j}) • Measure.dirac ξ := by rfl

private lemma outerEpochWeight_ne_top (K m b : ℕ) {n : ℕ} (hn : 0 < n) (p : unitInterval)
    (ξ : Fin K → EpochSample m b n) : (∏ j : Fin K, epochMeasure m b n p {ξ j}) ≠ ⊤ :=
  have := isProbabilityMeasure_epochMeasure m b hn p
  (ENNReal.prod_lt_top (fun _ _ ↦ measure_lt_top _ _)).ne

private lemma outerEpochWeight_snoc {K m b n : ℕ} (p : unitInterval)
    (ξ₀ : Fin K → EpochSample m b n) (e : EpochSample m b n) :
    (∏ j : Fin (K + 1), epochMeasure m b n p {Fin.snoc (α := fun _ ↦ EpochSample m b n) ξ₀ e j}) =
      (∏ j : Fin K, epochMeasure m b n p {ξ₀ j}) * epochMeasure m b n p {e} := by
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma outerEpochMeasure_singleton (K m b n : ℕ) (p : unitInterval)
    (ξ : Fin K → EpochSample m b n) :
    outerEpochMeasure K m b n p {ξ} = ∏ j : Fin K, epochMeasure m b n p {ξ j} :=
  have := measurableSingletonClass_epochSample m b n; sum_dirac_smul_singleton _ ξ

private lemma epochMeasure_sum_dirac_eq (m b n : ℕ) (p : unitInterval) :
    epochMeasure m b n p =
      Measure.sum fun e : EpochSample m b n ↦ epochMeasure m b n p {e} • Measure.dirac e :=
  have := measurableSingletonClass_epochSample m b n
  (Measure.sum_smul_dirac (epochMeasure m b n p)).symm

private lemma epochMeasure_singleton_ne_top (m b : ℕ) {n : ℕ} (hn : 0 < n) (p : unitInterval)
    (e : EpochSample m b n) : epochMeasure m b n p {e} ≠ ⊤ :=
  have := isProbabilityMeasure_epochMeasure m b hn p; measure_ne_top _ _

theorem isProbabilityMeasure_outerEpochMeasure (K m b : ℕ) {n : ℕ} (hn : 0 < n)
    (p : unitInterval) : IsProbabilityMeasure (outerEpochMeasure K m b n p) := by
  refine ⟨?_⟩; have := measurableSingletonClass_epochSample m b n
  rw [outerEpochMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, mem_univ,
    indicator_of_mem, Pi.one_apply, mul_one]
  have he : ∑' e : EpochSample m b n, epochMeasure m b n p {e} = 1 := by
    rw [← measure_iUnion (fun i j hij ↦ by simp [hij]) (fun _ ↦ MeasurableSet.singleton _),
      Set.iUnion_of_singleton, (isProbabilityMeasure_epochMeasure m b hn p).measure_univ]
  induction K with
  | zero => simp
  | succ d ih =>
    rw [← Equiv.tsum_eq (outerSnocSigmaEquiv (EpochSample m b n) d), tsum_sigma']
    simp_rw [outerSnocSigmaEquiv, Equiv.coe_fn_mk, outerEpochWeight_snoc, ENNReal.tsum_mul_left,
      he, mul_one, ih]

theorem integrable_outerEpochMeasure_snoc {K m b n : ℕ} (hn : 0 < n) (p : unitInterval)
    {φ : (Fin (K + 1) → EpochSample m b n) → ℝ} (hnn : ∀ ξ, 0 ≤ φ ξ)
    (hfiber : ∀ ξ₀, Integrable (fun e ↦ φ (Fin.snoc ξ₀ e)) (epochMeasure m b n p))
    (hbase : Integrable (fun ξ₀ ↦ ∫ e, φ (Fin.snoc ξ₀ e) ∂epochMeasure m b n p)
      (outerEpochMeasure K m b n p)) : Integrable φ (outerEpochMeasure (K + 1) m b n p) := by
  have := measurableSingletonClass_epochSample m b n
  rw [outerEpochMeasure_def, integrable_sum_dirac_iff (outerEpochWeight_ne_top (K + 1) m b hn p),
    ← Equiv.summable_iff (outerSnocSigmaEquiv (EpochSample m b n) K)]
  refine (summable_sigma_of_nonneg (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).mpr
    ?_
  simp_rw [outerSnocSigmaEquiv, Equiv.coe_fn_mk, show ∀ (ξ₀ : Fin K → EpochSample m b n)
      (e : EpochSample m b n), (∏ j : Fin (K + 1), epochMeasure m b n p
        {Fin.snoc (α := fun _ ↦ EpochSample m b n) ξ₀ e j}).toReal * ‖φ (Fin.snoc ξ₀ e)‖ =
      (∏ j : Fin K, epochMeasure m b n p {ξ₀ j}).toReal *
        ((epochMeasure m b n p {e}).toReal * φ (Fin.snoc ξ₀ e)) from fun ξ₀ e ↦ by
    rw [outerEpochWeight_snoc, ENNReal.toReal_mul, Real.norm_of_nonneg (hnn _), mul_assoc]]
  refine ⟨fun ξ₀ ↦ (((integrable_sum_dirac_iff (epochMeasure_singleton_ne_top m b hn p)).mp
      (by rw [← epochMeasure_sum_dirac_eq]; exact hfiber ξ₀)).congr fun e ↦ by
        rw [Real.norm_of_nonneg (hnn _)]).mul_left _, ?_⟩
  refine ((integrable_sum_dirac_iff (outerEpochWeight_ne_top K m b hn p)).mp
      (by simpa [outerEpochMeasure_def] using hbase)).congr fun ξ₀ ↦ ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ hnn _), integral_countable (hfiber ξ₀)]
  simp_rw [smul_eq_mul, measureReal_def]; rw [tsum_mul_left]

theorem integral_outerEpochMeasure_succ {K m b n : ℕ} (hn : 0 < n) (p : unitInterval)
    {φ : (Fin (K + 1) → EpochSample m b n) → ℝ}
    (hφ : Integrable φ (outerEpochMeasure (K + 1) m b n p)) :
    Integrable (fun ξ₀ ↦ ∫ e, φ (Fin.snoc ξ₀ e) ∂epochMeasure m b n p)
        (outerEpochMeasure K m b n p) ∧
      ∫ ξ, φ ξ ∂outerEpochMeasure (K + 1) m b n p =
        ∫ ξ₀, (∫ e, φ (Fin.snoc ξ₀ e) ∂epochMeasure m b n p) ∂outerEpochMeasure K m b n p := by
  have := measurableSingletonClass_epochSample m b n
  let eqv := outerSnocSigmaEquiv (EpochSample m b n) K
  have hsum_norm : Summable fun q : Σ _ : Fin K → EpochSample m b n, EpochSample m b n ↦
      (∏ j : Fin K, epochMeasure m b n p {q.1 j}).toReal *
        ((epochMeasure m b n p {q.2}).toReal * ‖φ (Fin.snoc q.1 q.2)‖) := by
    refine ((Equiv.summable_iff eqv).mpr <| (integrable_sum_dirac_iff
      (outerEpochWeight_ne_top (K + 1) m b hn p)).mp
        (by simpa [outerEpochMeasure_def] using hφ)).congr fun q ↦ ?_
    change (∏ j : Fin (K + 1), epochMeasure m b n p
        {Fin.snoc (α := fun _ ↦ EpochSample m b n) q.1 q.2 j}).toReal * ‖φ (Fin.snoc q.1 q.2)‖ = _
    rw [outerEpochWeight_snoc, ENNReal.toReal_mul, mul_assoc]
  have hsig := (summable_sigma_of_nonneg (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)))).mp hsum_norm
  have hfib_of_ne : ∀ ξ₀, (∏ j : Fin K, epochMeasure m b n p {ξ₀ j}) ≠ 0 →
      Integrable (fun e ↦ φ (Fin.snoc ξ₀ e)) (epochMeasure m b n p) := fun ξ₀ hw0 ↦ by
    have hwpos := ENNReal.toReal_pos hw0 (outerEpochWeight_ne_top K m b hn p ξ₀)
    rw [epochMeasure_sum_dirac_eq m b n p,
      integrable_sum_dirac_iff (epochMeasure_singleton_ne_top m b hn p)]
    exact ((hsig.1 ξ₀).mul_left ((∏ j : Fin K, epochMeasure m b n p {ξ₀ j}).toReal)⁻¹).congr
      fun e ↦ by simp only; rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hwpos.ne', one_mul]
  have hbase : Integrable (fun ξ₀ ↦ ∫ e, φ (Fin.snoc ξ₀ e) ∂epochMeasure m b n p)
      (outerEpochMeasure K m b n p) := by
    rw [outerEpochMeasure_def, integrable_sum_dirac_iff (outerEpochWeight_ne_top K m b hn p)]
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
      (fun ξ₀ ↦ ?_) hsig.2
    by_cases hw0 : (∏ j : Fin K, epochMeasure m b n p {ξ₀ j}) = 0
    · simp [hw0]
    · dsimp only; rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq <| by
        rw [integral_countable (hfib_of_ne ξ₀ hw0).norm]; simp_rw [smul_eq_mul, measureReal_def])
        ENNReal.toReal_nonneg
  refine ⟨hbase, ?_⟩
  rw [integral_countable hφ, integral_countable hbase]
  have hnn_mul : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → ‖a * (b * c)‖ = a * (b * ‖c‖) := fun a b c ha hb ↦ by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsum_s : Summable fun q : Σ _ : Fin K → EpochSample m b n, EpochSample m b n ↦
      (∏ j : Fin K, epochMeasure m b n p {q.1 j}).toReal *
        ((epochMeasure m b n p {q.2}).toReal * φ (Fin.snoc q.1 q.2)) :=
    Summable.of_norm_bounded hsum_norm fun _ ↦
      (hnn_mul _ _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).le
  have htsum_eq : (∑' q : Σ _ : Fin K → EpochSample m b n, EpochSample m b n,
        (outerEpochMeasure (K + 1) m b n p).real {eqv q} • φ (eqv q)) =
      ∑' q : Σ _ : Fin K → EpochSample m b n, EpochSample m b n,
        (∏ j : Fin K, epochMeasure m b n p {q.1 j}).toReal *
          ((epochMeasure m b n p {q.2}).toReal * φ (Fin.snoc q.1 q.2)) :=
    tsum_congr fun q ↦ by
      simp only [eqv, outerSnocSigmaEquiv, Equiv.coe_fn_mk, smul_eq_mul, measureReal_def,
        outerEpochMeasure_singleton, outerEpochWeight_snoc, ENNReal.toReal_mul, mul_assoc]
  rw [← Equiv.tsum_eq eqv (f := fun ξ ↦ (outerEpochMeasure (K + 1) m b n p).real {ξ} • φ ξ),
    htsum_eq, hsum_s.tsum_sigma' fun ξ₀ ↦ (hsig.1 ξ₀).of_norm_bounded_eventually (by
      filter_upwards with e; exact (hnn_mul _ _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).le)]
  refine tsum_congr fun ξ₀ ↦ ?_
  rw [smul_eq_mul, measureReal_def, outerEpochMeasure_singleton]
  by_cases hw0 : (∏ j : Fin K, epochMeasure m b n p {ξ₀ j}) = 0
  · simp [hw0]
  · rw [integral_countable (hfib_of_ne ξ₀ hw0)]
    simp_rw [smul_eq_mul, measureReal_def, tsum_mul_left]

end OuterMeasures

section PMGTSVRGAlgorithm

/-- State of the repaired PMGT-SVRG outer loop (`svrg_algo_2`, `appendix.tex:1192-1218`) at outer
epoch `k`, storing `y^k`, `y^{k-1}`, and outer gradient tracker `sHat^k`. -/
structure SvrgOuterState (H : Type*) [NormedAddCommGroup H] (m : ℕ) where
  /-- Current per-agent iterate matrix `y^k`. -/
  yCurr : PiLp 2 fun _ : Fin m ↦ H
  /-- Previous outer epoch iterate matrix `y^{k-1}`. -/
  yPrev : PiLp 2 fun _ : Fin m ↦ H
  /-- Current outer gradient-tracking matrix `sHat^k`. -/
  sHat : PiLp 2 fun _ : Fin m ↦ H

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

/-- Initial outer state of PMGT-SVRG (`appendix.tex:1199`, repaired with `sHat^0 = 1 ∇f(x0)`). -/
def svrgInitState (P : ProblemSpec H m n) (x0 : H) : SvrgOuterState H m :=
  { yCurr := WithLp.toLp 2 fun _ ↦ x0, yPrev := WithLp.toLp 2 fun _ ↦ x0,
    sHat := WithLp.toLp 2 fun _ ↦ globalGrad P x0 }

@[simp] theorem svrgInitState_yCurr (P : ProblemSpec H m n) (x0 : H) :
    (svrgInitState P x0).yCurr = WithLp.toLp 2 fun _ ↦ x0 := by rfl

@[simp] theorem svrgInitState_yPrev (P : ProblemSpec H m n) (x0 : H) :
    (svrgInitState P x0).yPrev = WithLp.toLp 2 fun _ ↦ x0 := by rfl

@[simp] theorem svrgInitState_sHat (P : ProblemSpec H m n) (x0 : H) :
    (svrgInitState P x0).sHat = WithLp.toLp 2 fun _ ↦ globalGrad P x0 := by rfl

/-- Repaired causal outer gradient-tracking update (`appendix.tex:1201-1202`):
`sHatNext = FastMix(sHat^k + ∇f(y^k) - ∇f(y^{k-1}), M)`. -/
def svrgSHatNext (P : ProblemSpec H m n) (M : ℕ) (st : SvrgOuterState H m) :
    PiLp 2 fun _ : Fin m ↦ H :=
  fastMix P.W P.hW_gm.isHermitian
    (WithLp.toLp 2 fun i ↦ st.sHat i + localGrad P i (st.yCurr i) - localGrad P i (st.yPrev i)) M

/-- One outer epoch of PMGT-SVRG (`appendix.tex:1200-1214`) driven by inner epoch sample `e`. -/
def svrgOuterStep (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (st : SvrgOuterState H m) (e : EpochSample m b n) : SvrgOuterState H m :=
  let sNext := svrgSHatNext P M st
  { yCurr := innerWExit P η hη M b st.yCurr sNext sNext e, yPrev := st.yCurr, sHat := sNext }

/-- Outer-loop trajectory `st^K` of PMGT-SVRG after `K` outer epochs from `x0`. -/
def svrgOuterTrace (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (x0 : H) : (K : ℕ) → (Fin K → EpochSample m b n) → SvrgOuterState H m
  | 0, _ => svrgInitState P x0
  | K + 1, ξ => svrgOuterStep P η hη M b
      (svrgOuterTrace P η hη M b x0 K (fun j ↦ ξ j.castSucc)) (ξ (Fin.last K))

@[simp] theorem svrgOuterTrace_zero (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η)
    (M b : ℕ) (x0 : H) (ξ : Fin 0 → EpochSample m b n) :
    svrgOuterTrace P η hη M b x0 0 ξ = svrgInitState P x0 := by rfl

@[simp] theorem svrgOuterTrace_snoc (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η)
    (M b : ℕ) (x0 : H) (K : ℕ) (ξ₀ : Fin K → EpochSample m b n) (e : EpochSample m b n) :
    svrgOuterTrace P η hη M b x0 (K + 1) (Fin.snoc (α := fun _ ↦ EpochSample m b n) ξ₀ e) =
      svrgOuterStep P η hη M b (svrgOuterTrace P η hη M b x0 K ξ₀) e := by
  simp only [svrgOuterTrace, Fin.snoc_last]; congr 2
  exact funext fun j ↦ by simp [Fin.snoc_castSucc]

/-- Gradient-tracking mean invariant:
`finiteMean ℝ st.sHat = m⁻¹ • ∑ i, localGrad P i (st.yPrev i)`. -/
def SvrgMeanInvariant (P : ProblemSpec H m n) (st : SvrgOuterState H m) : Prop :=
  TauCeti.finiteMean ℝ st.sHat = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (st.yPrev i)

private lemma finiteMean_const_lp (hm : 0 < m) (z : H) :
    TauCeti.finiteMean ℝ (WithLp.toLp 2 (fun _ : Fin m ↦ z)) = z := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [TauCeti.finiteMean_eq_inv_smul_sum]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hm_pos.ne']

theorem finiteMean_svrgSHatNext (P : ProblemSpec H m n) (M : ℕ) (st : SvrgOuterState H m)
    (hinv : SvrgMeanInvariant P st) :
    TauCeti.finiteMean ℝ (svrgSHatNext P M st) =
      (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (st.yCurr i) := by
  have := P.hW_gm; rw [svrgSHatNext, finiteMean_fastMix]
  have h1 : TauCeti.finiteMean ℝ (WithLp.toLp 2 fun i ↦
        st.sHat i + localGrad P i (st.yCurr i) - localGrad P i (st.yPrev i)) =
      TauCeti.finiteMean ℝ st.sHat + (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (st.yCurr i) -
        (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (st.yPrev i) := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_add, smul_sub]
  rw [h1, hinv]; abel

theorem svrgOuterTrace_invariant (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η)
    (M b : ℕ) (x0 : H) (K : ℕ) (ξ : Fin K → EpochSample m b n) :
    SvrgMeanInvariant P (svrgOuterTrace P η hη M b x0 K ξ) := by
  induction K with
  | zero =>
    change TauCeti.finiteMean ℝ (WithLp.toLp 2 fun _ : Fin m ↦ globalGrad P x0) =
      (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i x0
    rw [finiteMean_const_lp P.hm, globalGrad_def]; simp_rw [← localGrad_def]
  | succ K ih => exact finiteMean_svrgSHatNext P M _ (ih _)

end PMGTSVRGAlgorithm

section PMGTSVRGConsensus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

/-- Current iterate consensus error `W_k = ‖y^k - 1 ȳ^k‖²`. -/
def svrgWCons (st : SvrgOuterState H m) : ℝ :=
  ‖st.yCurr - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.yCurr)‖ ^ 2

/-- Previous iterate consensus error `W_{k-1} = ‖y^{k-1} - 1 ȳ^{k-1}‖²`. -/
def svrgWPrevCons (st : SvrgOuterState H m) : ℝ :=
  ‖st.yPrev - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.yPrev)‖ ^ 2

/-- Outer gradient-tracking consensus error `S_k = ‖sHat^k - 1 s̄Hat^k‖²`. -/
def svrgSCons (st : SvrgOuterState H m) : ℝ :=
  ‖st.sHat - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.sHat)‖ ^ 2

/-- Average-iterate outer displacement `Δy_k = ‖ȳ^k - ȳ^{k-1}‖²`. -/
def svrgDisp (st : SvrgOuterState H m) : ℝ :=
  ‖TauCeti.finiteMean ℝ st.yCurr - TauCeti.finiteMean ℝ st.yPrev‖ ^ 2

/-- Shifted outer consensus potential `Φ_k = W_k + η² S_k + (1 / 8) W_{k-1}`. -/
def svrgPhi (η : ℝ) (st : SvrgOuterState H m) : ℝ :=
  svrgWCons st + η ^ 2 * svrgSCons st + (1 / 8 : ℝ) * svrgWPrevCons st

theorem svrgWCons_nonneg (st : SvrgOuterState H m) : 0 ≤ svrgWCons st := sq_nonneg _
theorem svrgWPrevCons_nonneg (st : SvrgOuterState H m) : 0 ≤ svrgWPrevCons st := sq_nonneg _
theorem svrgSCons_nonneg (st : SvrgOuterState H m) : 0 ≤ svrgSCons st := sq_nonneg _
theorem svrgDisp_nonneg (st : SvrgOuterState H m) : 0 ≤ svrgDisp st := sq_nonneg _
theorem svrgPhi_nonneg (η : ℝ) (st : SvrgOuterState H m) : 0 ≤ svrgPhi η st :=
  add_nonneg (add_nonneg (svrgWCons_nonneg st) (mul_nonneg (sq_nonneg η) (svrgSCons_nonneg st)))
    (mul_nonneg (by norm_num) (svrgWPrevCons_nonneg st))

theorem svrgDisp_init (P : ProblemSpec H m n) (x0 : H) : svrgDisp (svrgInitState P x0) = 0 := by
  simp [svrgDisp, svrgInitState]

theorem svrgPhi_init (P : ProblemSpec H m n) (η : ℝ) (x0 : H) :
    svrgPhi η (svrgInitState P x0) = 0 := by
  have hzero : ∀ z : H, ‖WithLp.toLp 2 (fun _ : Fin m ↦ z) - WithLp.toLp 2
      (fun _ : Fin m ↦ TauCeti.finiteMean ℝ (WithLp.toLp 2 fun _ : Fin m ↦ z))‖ ^ 2 = 0 :=
    fun z ↦ by rw [finiteMean_const_lp P.hm, sub_self, norm_zero, sq, mul_zero]
  simp [svrgPhi, svrgWCons, svrgWPrevCons, svrgSCons, svrgInitState, hzero]

private lemma norm_sub_mean_sq_le (y : PiLp 2 fun _ : Fin m ↦ H) :
    ‖y - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ y)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set yBar := TauCeti.finiteMean ℝ y
  have horth : ⟪y - WithLp.toLp 2 (fun _ : Fin m ↦ yBar),
      WithLp.toLp 2 (fun _ : Fin m ↦ yBar)⟫ = 0 := by
    rw [PiLp.inner_apply]; simp only [PiLp.sub_apply]
    rw [← sum_inner, TauCeti.sum_sub_finiteMean y, inner_zero_left]
  conv_rhs => rw [show y = (y - WithLp.toLp 2 (fun _ : Fin m ↦ yBar)) +
    WithLp.toLp 2 (fun _ : Fin m ↦ yBar) by abel]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]
  linarith [sq_nonneg ‖WithLp.toLp 2 (fun _ : Fin m ↦ yBar)‖]

private lemma norm_add_two_sq {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2; nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_add_three_sq {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

private lemma norm_inv_card_sum_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (hk : 0 < k) (f : Fin k → E) :
    ‖(k : ℝ)⁻¹ • ∑ i : Fin k, f i‖ ^ 2 ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, ‖f i‖ ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), mul_pow]
  have h1 := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ f) 2).trans
    (by simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin k ↦ ‖f i‖))
  exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg ((k : ℝ)⁻¹))).trans_eq (by field_simp [hk_pos.ne'])

/-- **Deterministic Outer Gradient-Tracking Consensus Bound (`appendix.tex:1233-1240`, repaired)**:
uses `P.ℓ₂²` off consensus and `P.ℓ₁ * P.ℓ₂` on the average displacement `ȳ^k - ȳ^{k-1}`. -/
theorem svrgSHatNext_consensus_sq_le (P : ProblemSpec H m n) (M : ℕ) (st : SvrgOuterState H m) :
    let ρ := fastMixRate P.hW_gm M; let sNext := svrgSHatNext P M st
    ‖sNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sNext)‖ ^ 2 ≤
      2 * ρ ^ 2 * svrgSCons st + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * svrgWCons st +
        6 * ρ ^ 2 * P.ℓ₂ ^ 2 * svrgWPrevCons st + 6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * svrgDisp st := by
  intro ρ sNext; have := P.hW_gm; have : Nonempty (Fin m) := ⟨⟨0, P.hm⟩⟩
  set ν : PiLp 2 fun _ : Fin m ↦ H :=
    WithLp.toLp 2 fun i ↦ st.sHat i + localGrad P i (st.yCurr i) - localGrad P i (st.yPrev i)
  have hmix : ‖sNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sNext)‖ ^ 2 ≤
      ρ ^ 2 * ‖ν - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ ν)‖ ^ 2 := by
    rw [show TauCeti.finiteMean ℝ sNext = TauCeti.finiteMean ℝ ν from
      finiteMean_fastMix P.hW_gm.isHermitian ν M]
    exact norm_fastMix_sub_mean_sq_le P.hW_gm P.hm ν M
  set sBar := TauCeti.finiteMean ℝ st.sHat
  set d : PiLp 2 fun _ : Fin m ↦ H :=
    WithLp.toLp 2 fun i ↦ localGrad P i (st.yCurr i) - localGrad P i (st.yPrev i)
  set y : PiLp 2 fun _ : Fin m ↦ H := (st.sHat - WithLp.toLp 2 (fun _ : Fin m ↦ sBar)) + d
  have hy_sub : y - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ y) =
      ν - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ ν) := by
    have hmy : TauCeti.finiteMean ℝ y = TauCeti.finiteMean ℝ ν - sBar := by
      rw [show y = WithLp.toLp 2 (fun i ↦ ν i - sBar) by
        ext i; simp only [y, ν, d, PiLp.add_apply, PiLp.sub_apply]; abel]
      exact TauCeti.finiteMean_sub_const ν sBar
    ext i; rw [PiLp.sub_apply, PiLp.sub_apply, hmy]
    change (st.sHat i - sBar + d i) - (TauCeti.finiteMean ℝ ν - sBar) = ν i - TauCeti.finiteMean ℝ ν
    simp only [ν, d]; abel
  have hν_le : ‖ν - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ ν)‖ ^ 2 ≤
      2 * svrgSCons st + 2 * ‖d‖ ^ 2 := by
    rw [← hy_sub]; exact (norm_sub_mean_sq_le y).trans (norm_add_two_sq _ _)
  set yBar := TauCeti.finiteMean ℝ st.yCurr; set yPrevBar := TauCeti.finiteMean ℝ st.yPrev
  have hd_le : ‖d‖ ^ 2 ≤ 3 * P.ℓ₂ ^ 2 * svrgWCons st + 3 * P.ℓ₂ ^ 2 * svrgWPrevCons st +
      3 * m * P.ℓ₁ * P.ℓ₂ * svrgDisp st := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsplit : ∀ i : Fin m, ‖d i‖ ^ 2 ≤ 3 * (P.ℓ₂ ^ 2 * ‖st.yCurr i - yBar‖ ^ 2) +
        3 * ‖localGrad P i yBar - localGrad P i yPrevBar‖ ^ 2 +
        3 * (P.ℓ₂ ^ 2 * ‖st.yPrev i - yPrevBar‖ ^ 2) := fun i ↦ by
      rw [show d i = (localGrad P i (st.yCurr i) - localGrad P i yBar) +
          (localGrad P i yBar - localGrad P i yPrevBar) +
          (localGrad P i yPrevBar - localGrad P i (st.yPrev i)) by dsimp [d]; abel]
      have h3 := norm_add_three_sq (localGrad P i (st.yCurr i) - localGrad P i yBar)
        (localGrad P i yBar - localGrad P i yPrevBar)
        (localGrad P i yPrevBar - localGrad P i (st.yPrev i))
      have h1 : ‖localGrad P i (st.yCurr i) - localGrad P i yBar‖ ^ 2 ≤
          P.ℓ₂ ^ 2 * ‖st.yCurr i - yBar‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
          (localGrad_norm_sub_le P i (st.yCurr i) yBar) 2
      have h2 : ‖localGrad P i yPrevBar - localGrad P i (st.yPrev i)‖ ^ 2 ≤
          P.ℓ₂ ^ 2 * ‖st.yPrev i - yPrevBar‖ ^ 2 := by
        rw [norm_sub_rev (st.yPrev i) yPrevBar]
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
          (localGrad_norm_sub_le P i yPrevBar (st.yPrev i)) 2
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsplit i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hmean_grad : ∑ i : Fin m, ‖localGrad P i yBar - localGrad P i yPrevBar‖ ^ 2 ≤
        m * P.ℓ₁ * P.ℓ₂ * svrgDisp st := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr P.hm
      have hpt : ∀ i : Fin m, ‖localGrad P i yBar - localGrad P i yPrevBar‖ ^ 2 ≤
          (n : ℝ)⁻¹ * ∑ j : Fin n, ‖P.gComp i j yBar - P.gComp i j yPrevBar‖ ^ 2 := fun i ↦ by
        rw [localGrad_def, localGrad_def, ← smul_sub, ← Finset.sum_sub_distrib]
        exact norm_inv_card_sum_sq_le P.hn _
      have havg := mul_le_mul_of_nonneg_left (avg_sq_norm_compGrad_sub_le P yBar yPrevBar) hm_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at havg
      linarith [Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i, havg,
        show (m : ℝ) * (P.ℓ₁ * P.ℓ₂ * ‖yBar - yPrevBar‖ ^ 2) = m * P.ℓ₁ * P.ℓ₂ * svrgDisp st by
          dsimp [svrgDisp]; ring]
    have hw1 : ∑ i : Fin m, ‖st.yCurr i - yBar‖ ^ 2 = svrgWCons st := by
      simp only [svrgWCons, PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]; rfl
    have hw2 : ∑ i : Fin m, ‖st.yPrev i - yPrevBar‖ ^ 2 = svrgWPrevCons st := by
      simp only [svrgWPrevCons, PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]; rfl
    rw [hw1, hw2] at hsum; nlinarith
  have h1 : 2 * svrgSCons st + 2 * ‖d‖ ^ 2 ≤ 2 * svrgSCons st + 6 * P.ℓ₂ ^ 2 * svrgWCons st +
      6 * P.ℓ₂ ^ 2 * svrgWPrevCons st + 6 * m * P.ℓ₁ * P.ℓ₂ * svrgDisp st := by linarith [hd_le]
  exact hmix.trans ((mul_le_mul_of_nonneg_left (hν_le.trans h1) (sq_nonneg ρ)).trans_eq (by ring))

private lemma hp_ne_and_bound {m n b t₀ : ℕ} (P : ProblemSpec H m n) {η : ℝ} (ht₀ : 1 ≤ t₀)
    {p : unitInterval} (hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ)) :
    p ≠ 0 ∧ 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) * (p : ℝ) ∧ 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) := by
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hp_pos : 0 < (p : ℝ) := by rw [hp_eq]; positivity
  have h1 : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) * (p : ℝ) := by
    rw [hp_eq]; exact (mul_le_mul_of_nonneg_right hp_bound
      (inv_nonneg.mpr ht₀_pos.le)).trans_eq' (by field_simp [ht₀_pos.ne'])
  exact ⟨fun h ↦ hp_pos.ne' (by simp [h]), h1,
    h1.trans (mul_le_of_le_one_right (Nat.cast_nonneg b) p.2.2)⟩

private lemma rho_coeffs {P : ProblemSpec H m n} {M : ℕ} {η : ℝ}
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1) :
    let ρ := fastMixRate P.hW_gm M
    ρ ^ 2 ≤ 1 / 40 ∧ 128 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 ≤ 1 := by
  intro ρ; have hnn : 0 ≤ 128 * η ^ 2 * P.ℓ₂ ^ 2 := by positivity
  have h40 := mul_le_mul_of_nonneg_left (by linarith : (40 : ℝ) ≤ 40 + 128 * η ^ 2 * P.ℓ₂ ^ 2)
    (sq_nonneg ρ)
  have h128 := mul_le_mul_of_nonneg_left
    (by linarith : 128 * η ^ 2 * P.ℓ₂ ^ 2 ≤ 40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) (sq_nonneg ρ)
  exact ⟨by linarith [h40, hρ], by linarith [h128, hρ]⟩

/-- **One-Step Shifted Consensus Potential Bound** for `svrgOuterStep` under `epochMeasure`:
`𝔼_e[Φ_{k+1}] ≤ (1 / 2) Φ_k + (ρ² m b / 4) (𝔼_e[Δy_{k+1}] + Δy_k)`. -/
theorem svrgOuterStep_phi_le [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b t₀ : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀) {p : unitInterval}
    (hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹) (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (st : SvrgOuterState H m) (hinv : SvrgMeanInvariant P st) :
    let ρ := fastMixRate P.hW_gm M; let stNext := svrgOuterStep P η hη.le M b st
    Integrable (fun e ↦ svrgPhi η (stNext e)) (epochMeasure m b n p) ∧
      Integrable (fun e ↦ svrgDisp (stNext e)) (epochMeasure m b n p) ∧
      ∫ e, svrgPhi η (stNext e) ∂epochMeasure m b n p ≤ (1 / 2 : ℝ) * svrgPhi η st +
        (ρ ^ 2 * m * b / 4) * ((∫ e, svrgDisp (stNext e) ∂epochMeasure m b n p) + svrgDisp st) := by
  intro ρ stNext; have := isProbabilityMeasure_epochMeasure m b P.hn p
  obtain ⟨hp, hp_bound', hb_bnd⟩ := hp_ne_and_bound P ht₀ hp_eq hp_bound
  set sNext := svrgSHatNext P M st; have hmean_mu := finiteMean_svrgSHatNext P M st hinv
  have hint := lemma_inner_integrable P hη hηL M hb st.yCurr sNext sNext rfl hmean_mu hp
    hp_bound' hρ hJρ (TauCeti.finiteMean ℝ st.yCurr)
  have hdisp_int : Integrable (fun e ↦ svrgDisp (stNext e)) (epochMeasure m b n p) := by
    simpa only [svrgDisp, stNext, svrgOuterStep, ← innerWMean_def] using hint.2.2.1
  have hW_int : Integrable (fun e ↦ svrgWCons (stNext e)) (epochMeasure m b n p) := by
    simpa only [svrgWCons, stNext, svrgOuterStep, ← innerWMean_def] using hint.2.2.2.1
  set sNextCons := ‖sNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sNext)‖ ^ 2
  have hphi_eq_fun : (fun e ↦ svrgPhi η (stNext e)) =
      fun e ↦ svrgWCons (stNext e) + (η ^ 2 * sNextCons + (1 / 8 : ℝ) * svrgWCons st) := by
    ext e
    dsimp [svrgPhi, svrgSCons, svrgWPrevCons, svrgWCons, sNextCons, stNext, svrgOuterStep]; ring
  have hphi_int : Integrable (fun e ↦ svrgPhi η (stNext e)) (epochMeasure m b n p) := by
    rw [hphi_eq_fun]; exact hW_int.add (integrable_const _)
  refine ⟨hphi_int, hdisp_int, ?_⟩
  have hphi_eq : ∫ e, svrgPhi η (stNext e) ∂epochMeasure m b n p =
      (∫ e, svrgWCons (stNext e) ∂epochMeasure m b n p) +
        (η ^ 2 * sNextCons + (1 / 8 : ℝ) * svrgWCons st) := by
    rw [hphi_eq_fun, integral_add hW_int (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have hℓ₁ := P.hℓ₁_nonneg; have hℓ₂ := P.hℓ₂_pos.le
  have hs := svrgSHatNext_consensus_sq_le P M st; obtain ⟨hρ40, h128⟩ := rho_coeffs hρ
  have hW_exit : ∫ e, svrgWCons (stNext e) ∂epochMeasure m b n p ≤
      11 * ρ ^ 2 * svrgWCons st + 8 * ρ ^ 4 * η ^ 2 * sNextCons +
        384 * ρ ^ 4 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m * ∫ e, svrgDisp (stNext e) ∂epochMeasure m b n p := by
    simpa only [svrgWCons, svrgDisp, stNext, svrgOuterStep, sNextCons, ← innerWMean_def] using
      lemma_inner_exit_consensus P hη hηL M hb st.yCurr sNext sNext rfl hmean_mu hp hp_bound' hρ hJρ
  have h8ρ4 : 8 * ρ ^ 4 ≤ 1 / 200 := by
    have hsq := mul_le_mul hρ40 hρ40 (sq_nonneg ρ) (by norm_num)
    linarith [show ρ ^ 4 = ρ ^ 2 * ρ ^ 2 by ring]
  have h2 : η ^ 2 * sNextCons ≤ 2 * ρ ^ 2 * (η ^ 2 * svrgSCons st) +
      (6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) * svrgWCons st +
      (6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) * svrgWPrevCons st +
      6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * η ^ 2 * svrgDisp st := by
    linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg η)]
  have hS1 := mul_le_mul_of_nonneg_right (by linarith [h8ρ4] : 1 + 8 * ρ ^ 4 ≤ 201 / 200)
    (mul_nonneg (sq_nonneg η) (sq_nonneg _ : 0 ≤ sNextCons))
  have hS2 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 201 / 200)
  have hc1 : (201 / 200 : ℝ) * (2 * ρ ^ 2) ≤ 1 / 2 := by linarith [hρ40]
  have hc2 : 11 * ρ ^ 2 + (201 / 200 : ℝ) * (6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) + 1 / 8 ≤ 1 / 2 := by
    linarith [hρ40, h128]
  have hc3 : (201 / 200 : ℝ) * (6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1 / 16 := by linarith [h128]
  have hρm_nn : 0 ≤ ρ ^ 2 * m := by positivity
  have hc4 : (201 / 200 : ℝ) * (6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * η ^ 2) ≤ ρ ^ 2 * m * b / 4 :=
    ((mul_le_mul_of_nonneg_left (by linarith [hb_bnd] : (201 / 200 : ℝ) *
      (6 * (P.ℓ₁ * P.ℓ₂ * η ^ 2)) ≤ b / 4) hρm_nn).trans_eq' (by ring)).trans_eq (by ring)
  have hc5 : 384 * ρ ^ 4 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m ≤ ρ ^ 2 * m * b / 4 := by
    have hA := mul_le_mul (by linarith [hρ40] : 6 * ρ ^ 2 ≤ 6 * (1 / 40 : ℝ)) hb_bnd
      (by positivity) (by positivity)
    have hB : 384 * ρ ^ 4 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m ≤ ρ ^ 2 * m * ((6 * (1 / 40 : ℝ)) * b) :=
      (mul_le_mul_of_nonneg_left hA hρm_nn).trans_eq' (by ring)
    exact hB.trans ((mul_le_mul_of_nonneg_left (by linarith : (6 * (1 / 40 : ℝ)) * b ≤ b / 4)
      hρm_nn).trans_eq (by ring))
  have hS_n' : 0 ≤ η ^ 2 * svrgSCons st := mul_nonneg (sq_nonneg η) (svrgSCons_nonneg st)
  have hDe_n : 0 ≤ ∫ e, svrgDisp (stNext e) ∂epochMeasure m b n p :=
    integral_nonneg fun e ↦ svrgDisp_nonneg (stNext e)
  rw [hphi_eq]; dsimp [svrgPhi]
  linarith [hW_exit, hS1, hS2, mul_le_mul_of_nonneg_right hc1 hS_n',
    mul_le_mul_of_nonneg_right hc2 (svrgWCons_nonneg st),
    mul_le_mul_of_nonneg_right hc3 (svrgWPrevCons_nonneg st),
    mul_le_mul_of_nonneg_right hc4 (svrgDisp_nonneg st), mul_le_mul_of_nonneg_right hc5 hDe_n]

private lemma svrg_consensus_err_split (P : ProblemSpec H m n) {η : ℝ}
    (hη : 0 < η) (M b t₀ : ℕ) (ht₀ : 1 ≤ t₀)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1) (st : SvrgOuterState H m) :
    let ρ := fastMixRate P.hW_gm M
    2 * innerJ P b η * svrgWCons st + innerJ P b η * η ^ 2 *
        ‖svrgSHatNext P M st -
          WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ (svrgSHatNext P M st))‖ ^ 2 ≤
      3 * innerJ P b η * svrgPhi η st +
        (1 / 8 : ℝ) * ρ ^ 2 * m * innerJ P b η * b * svrgDisp st := by
  intro ρ; have hℓ₁ := P.hℓ₁_nonneg; have hℓ₂ := P.hℓ₂_pos.le
  have hb_bnd : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ t₀ by exact_mod_cast ht₀)
      (by positivity : 0 ≤ 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2)
    linarith [h1, hp_bound]
  obtain ⟨hρ40, h128⟩ := rho_coeffs hρ; have hs := svrgSHatNext_consensus_sq_le P M st
  have hS_le : η ^ 2 * ‖svrgSHatNext P M st -
        WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ (svrgSHatNext P M st))‖ ^ 2 ≤
      svrgPhi η st + (1 / 8 : ℝ) * ρ ^ 2 * m * b * svrgDisp st := by
    have h1 : η ^ 2 * ‖svrgSHatNext P M st -
        WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ (svrgSHatNext P M st))‖ ^ 2 ≤
        2 * ρ ^ 2 * (η ^ 2 * svrgSCons st) + (6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) * svrgWCons st +
          (6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) * svrgWPrevCons st +
          6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * η ^ 2 * svrgDisp st := by
      linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg η)]
    have hc4 : 6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (1 / 8 : ℝ) * ρ ^ 2 * m * b :=
      ((mul_le_mul_of_nonneg_left (by linarith [hb_bnd] : 6 * (P.ℓ₁ * P.ℓ₂ * η ^ 2) ≤
        (1 / 8 : ℝ) * b) (by positivity : 0 ≤ ρ ^ 2 * m)).trans_eq' (by ring)).trans_eq (by ring)
    dsimp [svrgPhi]
    linarith [h1, mul_le_mul_of_nonneg_right (by linarith [hρ40] : 2 * ρ ^ 2 ≤ 1)
        (mul_nonneg (sq_nonneg η) (svrgSCons_nonneg st)),
      mul_le_mul_of_nonneg_right (by linarith [h128] : 6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 ≤ 1)
        (svrgWCons_nonneg st),
      mul_le_mul_of_nonneg_right (by linarith [h128] : 6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 ≤ 1 / 8)
        (svrgWPrevCons_nonneg st), mul_le_mul_of_nonneg_right hc4 (svrgDisp_nonneg st)]
  have hJ_nn := (innerJ_pos P b hη).le
  have hm1 := mul_le_mul_of_nonneg_left hS_le hJ_nn; rw [mul_add, ← mul_assoc] at hm1
  have hle : svrgWCons st ≤ svrgPhi η st := by
    dsimp [svrgPhi]
    linarith [mul_nonneg (sq_nonneg η) (svrgSCons_nonneg st), svrgWPrevCons_nonneg st]
  have hW_le := mul_le_mul_of_nonneg_left hle (mul_nonneg zero_le_two hJ_nn)
  linarith [hm1, hW_le, show innerJ P b η * ((1 / 8 : ℝ) * ρ ^ 2 * m * b * svrgDisp st) =
    (1 / 8 : ℝ) * ρ ^ 2 * m * innerJ P b η * b * svrgDisp st by ring]

/-- **One-Step Outer Displacement Bound** (`appendix.tex:1333`, `u = ȳ^k`) for `svrgOuterStep`. -/
theorem svrgOuterStep_disp_le [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b t₀ : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀) {p : unitInterval}
    (hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹) (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (st : SvrgOuterState H m) (hinv : SvrgMeanInvariant P st) (xStar : H) :
    let ρ := fastMixRate P.hW_gm M; let yBar := TauCeti.finiteMean ℝ st.yCurr
    let stNext := svrgOuterStep P η hη.le M b st
    let yBarNext := fun e ↦ TauCeti.finiteMean ℝ (stNext e).yCurr
    Integrable (fun e ↦ compObj P (yBarNext e) - compObj P xStar) (epochMeasure m b n p) ∧
      Integrable (fun e ↦ svrgDisp (stNext e)) (epochMeasure m b n p) ∧
      ((4 * η * (t₀ : ℝ))⁻¹ + totalStrong P / 8) * ∫ e, svrgDisp (stNext e) ∂epochMeasure m b n p ≤
        (compObj P yBar - compObj P xStar) -
          ∫ e, (compObj P (yBarNext e) - compObj P xStar) ∂epochMeasure m b n p +
          3 * innerJ P b η * svrgPhi η st +
          (1 / 8 : ℝ) * ρ ^ 2 * m * innerJ P b η * b * svrgDisp st := by
  intro ρ yBar stNext yBarNext; have := isProbabilityMeasure_epochMeasure m b P.hn p
  obtain ⟨hp, hp_bound', _⟩ := hp_ne_and_bound P ht₀ hp_eq hp_bound
  set sNext := svrgSHatNext P M st; set wM := innerWMean P η hη.le M b st.yCurr sNext sNext
  have hmean_mu := finiteMean_svrgSHatNext P M st hinv
  have hint := lemma_inner_integrable P hη hηL M hb st.yCurr sNext sNext rfl hmean_mu hp
    hp_bound' hρ hJρ xStar
  have hint_y := lemma_inner_integrable P hη hηL M hb st.yCurr sNext sNext rfl hmean_mu hp
    hp_bound' hρ hJρ yBar
  have hlin := lemma_inner P hη hηL M hb ht₀ hp_eq hp_bound hρ hJρ st.yCurr sNext sNext rfl
    hmean_mu yBar
  have hdisp_int : Integrable (fun e ↦ svrgDisp (stNext e)) (epochMeasure m b n p) := by
    simpa only [svrgDisp, stNext, svrgOuterStep, ← innerWMean_def] using hint_y.2.2.1
  have hF_int : Integrable (fun e ↦ compObj P (yBarNext e) - compObj P xStar)
      (epochMeasure m b n p) := by
    simpa only [yBarNext, stNext, svrgOuterStep, ← innerWMean_def] using hint.1
  refine ⟨hF_int, hdisp_int, ?_⟩
  have hsplit := svrg_consensus_err_split P hη M b t₀ ht₀ hp_bound hρ st
  have hpt : ∀ e, compObj P (wM e) - compObj P yBar =
      (compObj P (yBarNext e) - compObj P xStar) - (compObj P yBar - compObj P xStar) := fun e ↦ by
    dsimp only [wM, yBarNext, stNext, svrgOuterStep]; rw [innerWMean_def]; ring
  have hdiff_eq : ∫ e, (compObj P (wM e) - compObj P yBar) ∂epochMeasure m b n p =
      ∫ e, (compObj P (yBarNext e) - compObj P xStar) ∂epochMeasure m b n p -
        (compObj P yBar - compObj P xStar) := by
    rw [integral_congr_ae (ae_of_all _ hpt), integral_sub hF_int (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hdisp_eq1 : ∫ e, ‖wM e - yBar‖ ^ 2 ∂epochMeasure m b n p =
      ∫ e, svrgDisp (stNext e) ∂epochMeasure m b n p :=
    integral_congr_ae (ae_of_all _ fun e ↦ by dsimp only [wM]; rw [innerWMean_def]; rfl)
  have hdisp_eq2 : ∫ e, ‖yBar - wM e‖ ^ 2 ∂epochMeasure m b n p =
      ∫ e, svrgDisp (stNext e) ∂epochMeasure m b n p :=
    integral_congr_ae (ae_of_all _ fun e ↦ by
      dsimp only [wM]; rw [innerWMean_def, norm_sub_rev]; rfl)
  have hzero : ∫ e, ⟪yBar - yBar, yBar - wM e⟫ ∂epochMeasure m b n p = 0 := by simp
  dsimp only at hlin; dsimp only [svrgWCons] at hsplit
  rw [hdiff_eq, hdisp_eq1, hdisp_eq2, hzero, mul_zero, add_zero] at hlin
  linarith [hlin, hsplit]

/-- **One-Step Outer Potential Recurrence** (`appendix.tex:1346-1375`, repaired with
`r = min 2 (1 + t₀ η σ / 4)` and `svrgPhi`). -/
theorem svrgOuterStep_potential_le [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b t₀ : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀) {p : unitInterval}
    (hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹) (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (st : SvrgOuterState H m) (hinv : SvrgMeanInvariant P st) {xStar : H}
    (hxStar : IsMinOn (compObj P) univ xStar) :
    let ρ := fastMixRate P.hW_gm M; let σ := totalStrong P; let c := (t₀ : ℝ) * η * σ
    let r := min (2 : ℝ) (1 + c / 4); let A := (4 * (t₀ : ℝ) * η)⁻¹ + σ / 8
    let yBar := TauCeti.finiteMean ℝ st.yCurr; let stNext := svrgOuterStep P η hη.le M b st
    let yBarNext := fun e ↦ TauCeti.finiteMean ℝ (stNext e).yCurr
    Integrable (fun e ↦ ‖yBarNext e - xStar‖ ^ 2) (epochMeasure m b n p) ∧
      (∫ e, (compObj P (yBarNext e) - compObj P xStar) ∂epochMeasure m b n p) +
          A * ∫ e, ‖yBarNext e - xStar‖ ^ 2 ∂epochMeasure m b n p ≤
        r⁻¹ * ((1 / 2 : ℝ) * (compObj P yBar - compObj P xStar) + A * ‖yBar - xStar‖ ^ 2) +
          3 * innerJ P b η * svrgPhi η st +
          (1 / 8 : ℝ) * ρ ^ 2 * m * innerJ P b η * b * svrgDisp st := by
  intro ρ σ c r A yBar stNext yBarNext; have := isProbabilityMeasure_epochMeasure m b P.hn p
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hσ_pos : 0 < σ := totalStrong_pos P; have hc_pos : 0 < c := by positivity
  obtain ⟨hp, hp_bound', _⟩ := hp_ne_and_bound P ht₀ hp_eq hp_bound
  set sNext := svrgSHatNext P M st; set wM := innerWMean P η hη.le M b st.yCurr sNext sNext
  have hmean_mu := finiteMean_svrgSHatNext P M st hinv
  have hint := lemma_inner_integrable P hη hηL M hb st.yCurr sNext sNext rfl hmean_mu hp
    hp_bound' hρ hJρ xStar
  have hdist_int : Integrable (fun e ↦ ‖yBarNext e - xStar‖ ^ 2) (epochMeasure m b n p) := by
    simpa only [yBarNext, stNext, svrgOuterStep, ← innerWMean_def, norm_sub_rev] using hint.2.1
  refine ⟨hdist_int, ?_⟩
  have hdisp := svrgOuterStep_disp_le P hη hηL M hb ht₀ hp_eq hp_bound hρ hJρ st hinv xStar
  have hl := lemma_inner P hη hηL M hb ht₀ hp_eq hp_bound hρ hJρ st.yCurr sNext sNext rfl
    hmean_mu xStar
  have hsplit := svrg_consensus_err_split P hη M b t₀ ht₀ hp_bound hρ st
  set Ig := ∫ e, (compObj P (yBarNext e) - compObj P xStar) ∂epochMeasure m b n p
  set Idiff := ∫ e, svrgDisp (stNext e) ∂epochMeasure m b n p
  set Istar := ∫ e, ‖yBarNext e - xStar‖ ^ 2 ∂epochMeasure m b n p
  set E := 3 * innerJ P b η * svrgPhi η st +
    (1 / 8 : ℝ) * ρ ^ 2 * m * innerJ P b η * b * svrgDisp st
  have hpol_int : ∫ e, ⟪yBar - xStar, yBar - yBarNext e⟫ ∂epochMeasure m b n p =
      (Idiff + ‖yBar - xStar‖ ^ 2 - Istar) / 2 := by
    have hpol_pt : ∀ e : EpochSample m b n, ⟪yBar - xStar, yBar - yBarNext e⟫ =
        (svrgDisp (stNext e) + ‖yBar - xStar‖ ^ 2 - ‖yBarNext e - xStar‖ ^ 2) / 2 := fun e ↦ by
      rw [show svrgDisp (stNext e) = ‖yBarNext e - yBar‖ ^ 2 from rfl,
        show yBarNext e - xStar = (yBar - xStar) - (yBar - yBarNext e) by abel,
        norm_sub_sq_real (yBar - xStar) (yBar - yBarNext e), norm_sub_rev yBar (yBarNext e),
        real_inner_comm]; ring
    have hadd : Integrable (fun e ↦ svrgDisp (stNext e) + ‖yBar - xStar‖ ^ 2)
        (epochMeasure m b n p) := hdisp.2.1.add (integrable_const _)
    rw [integral_congr_ae (ae_of_all _ hpol_pt), integral_div, integral_sub hadd hdist_int,
      integral_add hdisp.2.1 (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have hl_rew : Ig ≤ (4 * (t₀ : ℝ) * η)⁻¹ * Idiff + (2 * (t₀ : ℝ) * η)⁻¹ * ‖yBar - xStar‖ ^ 2 -
      ((2 * (t₀ : ℝ) * η)⁻¹ + σ / 8) * Istar + E := by
    have hIg_eq : ∫ e, (compObj P (wM e) - compObj P xStar) ∂epochMeasure m b n p = Ig :=
      integral_congr_ae (ae_of_all _ fun e ↦ by dsimp only [wM]; rw [innerWMean_def]; rfl)
    have hIdiff_eq : ∫ e, ‖wM e - yBar‖ ^ 2 ∂epochMeasure m b n p = Idiff :=
      integral_congr_ae (ae_of_all _ fun e ↦ by dsimp only [wM]; rw [innerWMean_def]; rfl)
    have hIstar_eq : ∫ e, ‖xStar - wM e‖ ^ 2 ∂epochMeasure m b n p = Istar :=
      integral_congr_ae (ae_of_all _ fun e ↦ by
        dsimp only [wM]; rw [innerWMean_def, norm_sub_rev]; rfl)
    have hpol' : ∫ e, ⟪yBar - xStar, yBar - wM e⟫ ∂epochMeasure m b n p =
        (Idiff + ‖yBar - xStar‖ ^ 2 - Istar) / 2 := by
      simpa only [wM, yBarNext, stNext, svrgOuterStep, innerWMean_def] using hpol_int
    have hcomb1 : ((t₀ : ℝ) * η)⁻¹ * ((Idiff + ‖yBar - xStar‖ ^ 2 - Istar) / 2) -
        (4 * η * (t₀ : ℝ))⁻¹ * Idiff = (4 * (t₀ : ℝ) * η)⁻¹ * Idiff +
        (2 * (t₀ : ℝ) * η)⁻¹ * ‖yBar - xStar‖ ^ 2 - (2 * (t₀ : ℝ) * η)⁻¹ * Istar := by
      field_simp [ht₀_pos.ne', hη.ne']; ring
    dsimp only at hl; dsimp only [svrgWCons, E] at hsplit ⊢
    rw [hIg_eq, hIdiff_eq, hIstar_eq, hpol'] at hl; linarith [hl, hsplit, hcomb1]
  set θ : ℝ := (1 + c / 2)⁻¹
  have hden_pos : 0 < (4 * η * (t₀ : ℝ))⁻¹ + σ / 8 := by positivity
  have hθ_Idiff : (4 * (t₀ : ℝ) * η)⁻¹ * Idiff ≤
      θ * ((compObj P yBar - compObj P xStar) - Ig + E) := by
    have hmul := mul_le_mul_of_nonneg_left hdisp.2.2 (inv_nonneg.mpr hden_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul] at hmul
    refine (mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (4 * (t₀ : ℝ) * η)⁻¹)).trans_eq ?_
    dsimp only [θ, c, E, Ig, yBar, stNext, yBarNext, ρ]
    field_simp [ht₀_pos.ne', hη.ne', hden_pos.ne']; ring
  have h1θ : (1 + θ) * Ig + ((2 * (t₀ : ℝ) * η)⁻¹ + σ / 8) * Istar ≤
      θ * (compObj P yBar - compObj P xStar) + (2 * (t₀ : ℝ) * η)⁻¹ * ‖yBar - xStar‖ ^ 2 +
        (1 + θ) * E := by linarith [hl_rew, hθ_Idiff]
  have h1θ_pos : 0 < 1 + θ := by positivity
  have hdiv := mul_le_mul_of_nonneg_left h1θ (inv_nonneg.mpr h1θ_pos.le)
  have h1c2 : 1 + c / 2 ≠ 0 := by positivity
  have h2c2 : 2 + c / 2 ≠ 0 := by positivity
  have h1c4 : 1 + c / 4 ≠ 0 := by positivity
  have h_coeff_Ig : (1 + θ)⁻¹ * (1 + θ) = 1 := inv_mul_cancel₀ h1θ_pos.ne'
  have h_coeff_A : (1 + θ)⁻¹ * ((2 * (t₀ : ℝ) * η)⁻¹ + σ / 8) = A := by
    dsimp only [θ, A, c]; field_simp [h1c2, h2c2, ht₀_pos.ne', hη.ne']; ring
  have h_coeff_F : (1 + θ)⁻¹ * θ = (1 + c / 4)⁻¹ * (1 / 2 : ℝ) := by
    dsimp only [θ]; field_simp [h1c2, h2c2, h1c4]; ring
  have h_coeff_D : (1 + θ)⁻¹ * (2 * (t₀ : ℝ) * η)⁻¹ = (1 + c / 4)⁻¹ * A := by
    dsimp only [θ, A, c]; field_simp [h1c2, h2c2, h1c4, ht₀_pos.ne', hη.ne']; ring
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hF_nn : 0 ≤ compObj P yBar - compObj P xStar := sub_nonneg.mpr (hxStar (mem_univ _))
  have hr_rhs : (1 + c / 4)⁻¹ * ((1 / 2 : ℝ) * (compObj P yBar - compObj P xStar) +
        A * ‖yBar - xStar‖ ^ 2) ≤
      r⁻¹ * ((1 / 2 : ℝ) * (compObj P yBar - compObj P xStar) + A * ‖yBar - xStar‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (inv_anti₀ hr_pos (min_le_right _ _)) (by positivity)
  rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    h_coeff_Ig, one_mul, h_coeff_A, h_coeff_F, h_coeff_D, mul_assoc ((1 + c / 4)⁻¹),
    mul_assoc ((1 + c / 4)⁻¹), ← mul_add, one_mul] at hdiv
  dsimp only [E] at hdiv; linarith [hdiv, hr_rhs]

end PMGTSVRGConsensus

end Papers.arxiv_2402_02356

end
