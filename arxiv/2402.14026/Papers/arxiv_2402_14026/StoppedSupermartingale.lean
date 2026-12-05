module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Probability Tools for
   Sequential Random Projection", arXiv:2402.14026, https://arxiv.org/abs/2402.14026. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.MixtureSelfNormalized
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2402_14026.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Trigger Lemma and Stopped Exponential Supermartingale

Formalizes the trigger lemma, centered squared projection recursion, conditional sub-Gaussian
MGF bound for predictable vector multipliers, and stopped exponential supermartingale for
`arXiv:2402.14026` (*Probability Tools for Sequential Random Projection*, Yingru Li).

## Main declarations

- `Papers.arxiv_2402_14026.trigger_lemma`: `{τ ≤ t} = {ω | ω ∉ E (min t τ)}`.
- `Papers.arxiv_2402_14026.centeredProjSq_sub_prev`,
  `Papers.arxiv_2402_14026.centeredProjSq_sub_prev_ae`: recursion and unit-norm martingale
  difference.
- `Papers.arxiv_2402_14026.norm_sq_projSum_le_of_le_firstViolationNat`: concentration bound
  `‖∑_{i=0}^k x_i z_i‖^2 ≤ (1 + ε) S_k` prior to first violation.
- `Papers.arxiv_2402_14026.integrable_exp_inner_of_isCondSubgaussianVector_of_bdd`,
  `Papers.arxiv_2402_14026.condExp_exp_inner_le_of_isCondSubgaussianVector`: conditional
  sub-Gaussian MGF bound for `ℱ_t`-measurable vector multipliers.
- `Papers.arxiv_2402_14026.stoppedExpMartingale_supermartingale`,
  `Papers.arxiv_2402_14026.stoppedExpMartingale_integral_one_le_one`: stopped exponential
  supermartingale and `𝔼[M_1^τ(λ)] ≤ 1`.

## Source correspondence

Corresponds to `arXiv:2402.14026`, `sections/proofs.tex:7-121`:
- `sections/proofs.tex:7-21`: `centeredProjSq_sub_prev`, `centeredProjSq_sub_prev_ae`.
- `sections/proofs.tex:57-91`: `norm_sq_projSum_le_of_le_firstViolationNat`,
  `condExp_exp_inner_le_of_isCondSubgaussianVector`,
  `stoppedExpMartingale_supermartingale`, `stoppedExpMartingale_integral_one_le_one`.
- `sections/proofs.tex:111-121`: `trigger_lemma`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2402_14026

/-! ### 1. Trigger Lemma & Pathwise Identities (`sections/proofs.tex`) -/

section TriggerAndIdentities

/-- Trigger lemma (`\label{lem:trigger}`, `sections/proofs.tex:111-121`): for any event sequence
`(E_t)` and horizon `T`, `{τ ≤ t} = {ω | ω ∉ E (min t τ)}` for all `t ≤ T`. -/
theorem trigger_lemma {Ω : Type*} (E : ℕ → Set Ω) (T t : ℕ) (ht : t ≤ T) :
    {ω | firstViolationNat E T ω ≤ t} = {ω | ω ∉ E (min t (firstViolationNat E T ω))} := by
  ext ω; simp only [Set.mem_ofPred_eq]
  refine ⟨fun hle ↦ ?_, fun hnot ↦ ?_⟩
  · rw [min_eq_right hle]; exact notMem_of_firstViolationNat_le (hle.trans ht)
  · by_contra hlt; push Not at hlt; rw [min_eq_left hlt.le] at hnot
    have hle := (firstViolationNat_le_iff E T t ht ω).mpr ⟨t, le_rfl, hnot⟩; omega

/-- The default-bounded first violation time satisfies `firstViolationNat E T ω ≤ T + 1`. -/
theorem firstViolationNat_le_succ {Ω : Type*} (E : ℕ → Set Ω) (T : ℕ) (ω : Ω) :
    firstViolationNat E T ω ≤ T + 1 := by
  classical
  change (if h : ∃ t ≤ T, ω ∉ E t then Nat.find h else T + 1) ≤ T + 1
  split_ifs with hex
  · have := (Nat.find_spec hex).1; omega
  · exact le_rfl

/-- For `T + 1 ≤ k`, the event `k + 1 ≤ firstViolationNat E T ω` is impossible. -/
theorem not_succ_le_firstViolationNat_of_succ_le {Ω : Type*} (E : ℕ → Set Ω) {T k : ℕ}
    (hk : T + 1 ≤ k) (ω : Ω) :
    ¬ (k + 1 ≤ firstViolationNat E T ω) := by
  have := firstViolationNat_le_succ E T ω; omega

/-- Algebraic recursion (`\label{eq:recursion}`, `sections/proofs.tex:7-16`) for the centered
squared projection norm `Y_{t+1} - Y_t`. -/
theorem centeredProjSq_sub_prev {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    centeredProjSq x z (t + 1) ω - centeredProjSq x z t ω =
      2 * x (t + 1) ω * inner ℝ (z (t + 1) ω) (projSum x z t ω) +
        (x (t + 1) ω) ^ 2 * (‖z (t + 1) ω‖ ^ 2 - 1) := by
  rw [centeredProjSq_def, centeredProjSq_def, projSum_succ, sqSum_succ, norm_add_sq_real,
    inner_smul_right, real_inner_comm (projSum x z t ω) (z (t + 1) ω), norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Unit-norm martingale-difference identity (`\label{eq:martingale-difference}`,
`sections/proofs.tex:17-21`): when `‖z_{t+1}‖ = 1` almost surely,
`Y_{t+1} - Y_t = 2 x_{t+1} ⟪z_{t+1}, ∑_{i=0}^t x_i z_i⟫` almost surely. -/
theorem centeredProjSq_sub_prev_ae {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω}
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (t : ℕ)
    (hz : IsAlmostSureUnitNorm (z (t + 1)) P) :
    ∀ᵐ ω ∂P, centeredProjSq x z (t + 1) ω - centeredProjSq x z t ω =
      2 * x (t + 1) ω * inner ℝ (z (t + 1) ω) (projSum x z t ω) := by
  filter_upwards [hz] with ω hω; rw [centeredProjSq_sub_prev, hω]; ring

/-- Prior to the first violation (`k + 1 ≤ τ`, `k ≤ T`), the good event `E_k(ε)` holds and hence
`‖∑_{i=0}^k x_i z_i‖^2 ≤ (1 + ε) S_k`. -/
theorem norm_sq_projSum_le_of_le_firstViolationNat {Ω E : Type*}
    [NormedAddCommGroup E] [Module ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) {T k : ℕ} (hk : k ≤ T) {ω : Ω}
    (hle : k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω) :
    ‖projSum x z k ω‖ ^ 2 ≤ (1 + ε) * sqSum x k ω :=
  (mem_goodEvent_iff x z ε k ω).mp
    (mem_of_lt_firstViolationNat hk (Nat.lt_of_succ_le hle)) |>.2

end TriggerAndIdentities

/-! ### 2. Conditional Sub-Gaussianity for Predictable Vector Multipliers -/

section CondSubgaussianVectorMul

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀}
  {P : Measure Ω} {M : ℕ} {Z : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {σ : ℝ}

private lemma norm_euclideanSpace_le_sum_abs_inner (z : EuclideanSpace ℝ (Fin M)) :
    ‖z‖ ≤ ∑ m : Fin M, |inner ℝ (EuclideanSpace.single m 1) z| := by
  have hsq : ‖z‖ ^ 2 ≤ (∑ m : Fin M, |inner ℝ (EuclideanSpace.single m 1) z|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul, Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  have := Finset.sum_nonneg (s := Finset.univ)
    (f := fun m : Fin M ↦ |inner ℝ (EuclideanSpace.single m 1) z|) fun _ _ ↦ abs_nonneg _
  nlinarith [norm_nonneg z]

private lemma integrable_exp_mul_norm_of_isCondSubgaussianVector [IsProbabilityMeasure P]
    (hZ : IsCondSubgaussianVector ℱ Z σ P) (t : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    Integrable (fun ω ↦ Real.exp (C * ‖Z (t + 1) ω‖)) P := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp_rw [Subsingleton.elim (Z (t + 1) _) 0, norm_zero, mul_zero, Real.exp_zero]
    exact integrable_const 1
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    let e : Fin M → EuclideanSpace ℝ (Fin M) := fun m ↦ EuclideanSpace.single m 1
    have hint : ∀ m : Fin M, ∀ lam : ℝ,
        Integrable (fun ω ↦ Real.exp (lam * inner ℝ (e m) (Z (t + 1) ω))) P := fun m lam ↦
      (hZ.2.2 (e m) (by simp [e, PiLp.norm_single])).2.2.2.1 (t + 1) (Nat.succ_pos t) lam
    let term : Fin M → Ω → ℝ := fun m ω ↦ (1 / (M : ℝ)) *
      (Real.exp ((M : ℝ) * C * inner ℝ (e m) (Z (t + 1) ω)) +
        Real.exp (-(M : ℝ) * C * inner ℝ (e m) (Z (t + 1) ω)))
    have hg_int : Integrable (fun ω ↦ ∑ m : Fin M, term m ω) P := by
      refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
      simp_rw [Finset.sum_insert ha]
      exact (((hint a ((M : ℝ) * C)).add (hint a (-(M : ℝ) * C))).const_mul _).add ih
    refine hg_int.mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp_stronglyMeasurable
        ((hZ.2.1 (t + 1) (Nat.succ_pos t)).mono (ℱ.le (t + 1)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hmul : C * ‖Z (t + 1) ω‖ ≤
        ∑ m : Fin M, (1 / (M : ℝ)) * ((M : ℝ) * C * |inner ℝ (e m) (Z (t + 1) ω)|) := by
      calc C * ‖Z (t + 1) ω‖ ≤ C * ∑ m : Fin M, |inner ℝ (e m) (Z (t + 1) ω)| :=
            mul_le_mul_of_nonneg_left (norm_euclideanSpace_le_sum_abs_inner _) hC
        _ = ∑ m : Fin M, (1 / (M : ℝ)) * ((M : ℝ) * C * |inner ℝ (e m) (Z (t + 1) ω)|) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; field_simp [hM_pos.ne']
    calc Real.exp (C * ‖Z (t + 1) ω‖)
        ≤ Real.exp (∑ m : Fin M, (1 / (M : ℝ)) *
            ((M : ℝ) * C * |inner ℝ (e m) (Z (t + 1) ω)|)) := Real.exp_le_exp.mpr hmul
      _ ≤ ∑ m : Fin M, (1 / (M : ℝ)) *
            Real.exp ((M : ℝ) * C * |inner ℝ (e m) (Z (t + 1) ω)|) :=
          convexOn_exp.map_sum_le (fun _ _ ↦ by positivity) (by simp [hM_pos.ne'])
            (fun _ _ ↦ trivial)
      _ ≤ ∑ m : Fin M, term m ω := by
          refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          set a := inner ℝ (e m) (Z (t + 1) ω)
          rcases le_total 0 a with ha | ha
          · rw [abs_of_nonneg ha]; linarith [Real.exp_pos (-(M : ℝ) * C * a)]
          · rw [abs_of_nonpos ha, show (M : ℝ) * C * -a = -(M : ℝ) * C * a by ring]
            linarith [Real.exp_pos ((M : ℝ) * C * a)]

private lemma aestronglyMeasurable_exp_inner (hZ : IsCondSubgaussianVector ℱ Z σ P) (t : ℕ)
    {W : Ω → EuclideanSpace ℝ (Fin M)} (hW : StronglyMeasurable[ℱ t] W) :
    AEStronglyMeasurable (fun ω ↦ Real.exp (inner ℝ (W ω) (Z (t + 1) ω))) P :=
  ((Real.continuous_exp.comp (continuous_inner (𝕜 := ℝ))).comp_stronglyMeasurable
    ((hW.mono (ℱ.le t)).prodMk
      ((hZ.2.1 (t + 1) (Nat.succ_pos t)).mono (ℱ.le (t + 1))))).aestronglyMeasurable

private lemma integrable_exp_norm_sq_of_bdd [IsFiniteMeasure P] (σ : ℝ) (t : ℕ)
    {W : Ω → EuclideanSpace ℝ (Fin M)} (hW : StronglyMeasurable[ℱ t] W)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ ω, ‖W ω‖ ≤ B) :
    Integrable (fun ω ↦ Real.exp (‖W ω‖ ^ 2 * σ ^ 2 / 2)) P := by
  refine (integrable_const (Real.exp (B ^ 2 * σ ^ 2 / 2))).mono'
    ((Real.continuous_exp.comp
      (((continuous_norm (E := EuclideanSpace ℝ (Fin M))).pow 2).mul continuous_const
        |>.div_const 2)).comp_stronglyMeasurable (hW.mono (ℱ.le t))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (sq_nonneg σ)) (by norm_num))
  nlinarith [norm_nonneg (W ω), hbdd ω]

private lemma setIntegral_biUnion_finset {α : Type*}
    (s : Finset α) {B : α → Set Ω} (hB : ∀ w ∈ s, MeasurableSet (B w))
    (hdisj : (s : Set α).PairwiseDisjoint B) {f : Ω → ℝ} (hf : IntegrableOn f (⋃ w ∈ s, B w) P) :
    ∫ ω in ⋃ w ∈ s, B w, f ω ∂P = ∑ w ∈ s, ∫ ω in B w, f ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsplit : (⋃ w ∈ insert a s, B w) = B a ∪ ⋃ w ∈ s, B w := by ext x; simp
    have hdisj' : Disjoint (B a) (⋃ w ∈ s, B w) := Set.disjoint_iUnion₂_right.mpr fun w hw ↦
      hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hw)
        (ne_of_mem_of_not_mem hw ha).symm
    have hmeas_rest : MeasurableSet (⋃ w ∈ s, B w) :=
      Finset.measurableSet_biUnion s fun w hw ↦ hB w (Finset.mem_insert_of_mem hw)
    rw [hsplit] at hf ⊢
    rw [setIntegral_union hdisj' hmeas_rest (hf.mono_set Set.subset_union_left)
          (hf.mono_set Set.subset_union_right), Finset.sum_insert ha,
        ih (fun w hw ↦ hB w (Finset.mem_insert_of_mem hw))
          (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
          (hf.mono_set Set.subset_union_right)]

private lemma setIntegral_exp_inner_le_of_simpleFunc [IsProbabilityMeasure P]
    (hZ : IsCondSubgaussianVector ℱ Z σ P) (t : ℕ)
    (S : @SimpleFunc Ω (ℱ t) (EuclideanSpace ℝ (Fin M)))
    {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    ∫ ω in A, Real.exp (inner ℝ (S ω) (Z (t + 1) ω)) ∂P ≤
      ∫ ω in A, Real.exp (‖S ω‖ ^ 2 * σ ^ 2 / 2) ∂P := by
  classical
  let s := @SimpleFunc.range Ω (EuclideanSpace ℝ (Fin M)) (ℱ t) S
  have hmem : ∀ ω, S ω ∈ s := @SimpleFunc.mem_range_self Ω (EuclideanSpace ℝ (Fin M)) (ℱ t) S
  let R : ℝ := ∑ w ∈ s, ‖w‖
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg (s := s) fun _ _ ↦ norm_nonneg _
  have hS_norm : ∀ ω, ‖S ω‖ ≤ R := fun ω ↦
    Finset.single_le_sum (f := fun w ↦ ‖w‖) (fun _ _ ↦ norm_nonneg _) (hmem ω)
  have hint_lhs : Integrable (fun ω ↦ Real.exp (inner ℝ (S ω) (Z (t + 1) ω))) P := by
    refine (integrable_exp_mul_norm_of_isCondSubgaussianVector hZ t hR_nonneg).mono'
      (aestronglyMeasurable_exp_inner hZ t S.stronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hS_norm ω) (norm_nonneg _))))
  have hint_rhs := integrable_exp_norm_sq_of_bdd (P := P) σ t S.stronglyMeasurable hR_nonneg hS_norm
  have hpart : A = ⋃ w ∈ s, (A ∩ (S ⁻¹' {w})) := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      exists_prop]; exact ⟨fun h ↦ ⟨S ω, hmem ω, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  have hdisj : (s : Set (EuclideanSpace ℝ (Fin M))).PairwiseDisjoint
      (fun w ↦ A ∩ (S ⁻¹' {w})) := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  have hmeas_piece : ∀ w ∈ s, MeasurableSet[ℱ t] (A ∩ (S ⁻¹' {w})) := fun w _ ↦
    hA.inter (@SimpleFunc.measurableSet_fiber Ω (EuclideanSpace ℝ (Fin M)) (ℱ t) S w)
  rw [hpart, setIntegral_biUnion_finset s
    (fun w hw ↦ ℱ.le t _ (hmeas_piece w hw)) hdisj hint_lhs.integrableOn,
    setIntegral_biUnion_finset s
    (fun w hw ↦ ℱ.le t _ (hmeas_piece w hw)) hdisj hint_rhs.integrableOn]
  refine Finset.sum_le_sum fun w hw ↦ ?_
  set B := A ∩ (S ⁻¹' {w})
  have hB : MeasurableSet[ℱ t] B := hmeas_piece w hw
  have hcongr_l : ∫ ω in B, Real.exp (inner ℝ (S ω) (Z (t + 1) ω)) ∂P =
      ∫ ω in B, Real.exp (inner ℝ w (Z (t + 1) ω)) ∂P :=
    setIntegral_congr_fun (ℱ.le t _ hB) fun ω hω ↦ by rw [show S ω = w from hω.2]
  have hcongr_r : ∫ ω in B, Real.exp (‖S ω‖ ^ 2 * σ ^ 2 / 2) ∂P =
      ∫ ω in B, Real.exp (‖w‖ ^ 2 * σ ^ 2 / 2) ∂P :=
    setIntegral_congr_fun (ℱ.le t _ hB) fun ω hω ↦ by rw [show S ω = w from hω.2]
  rw [hcongr_l, hcongr_r]
  by_cases hw0 : w = 0
  · subst hw0; simp
  · let v : EuclideanSpace ℝ (Fin M) := (‖w‖)⁻¹ • w
    have hwnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have hscalar := hZ.2.2 v (by simp [v, norm_smul, inv_mul_cancel₀ hwnorm])
    have hcond_v := hscalar.2.2.2.2 (t + 1) (Nat.succ_pos t) ‖w‖
    simp only [Nat.add_sub_cancel] at hcond_v
    have hrewrite : (fun ω ↦ Real.exp (inner ℝ w (Z (t + 1) ω))) =
        fun ω ↦ Real.exp (‖w‖ * inner ℝ v (Z (t + 1) ω)) := by
      ext ω; conv_lhs => rw [show w = ‖w‖ • v by simp [v, smul_smul, mul_inv_cancel₀ hwnorm]]
      rw [inner_smul_left, RCLike.conj_to_real]
    rw [hrewrite, ← setIntegral_condExp (ℱ.le t)
      (hscalar.2.2.2.1 (t + 1) (Nat.succ_pos t) ‖w‖) hB]
    exact setIntegral_mono_ae integrable_condExp.integrableOn
      ((integrable_const _).integrableOn) hcond_v

/-- Integrability of `exp(⟪W, Z_{t+1}⟫)` for any `ℱ_t`-measurable almost-surely bounded vector
`W` when `(Z_t)_{t ≥ 1}` is conditionally `σ`-sub-Gaussian. -/
theorem integrable_exp_inner_of_isCondSubgaussianVector_of_bdd [IsProbabilityMeasure P]
    (hZ : IsCondSubgaussianVector ℱ Z σ P) (t : ℕ)
    {W : Ω → EuclideanSpace ℝ (Fin M)} (hW : StronglyMeasurable[ℱ t] W)
    {C : ℝ} (hbdd : ∀ᵐ ω ∂P, ‖W ω‖ ≤ C) :
    Integrable (fun ω ↦ Real.exp (inner ℝ (W ω) (Z (t + 1) ω))) P := by
  refine (integrable_exp_mul_norm_of_isCondSubgaussianVector hZ t (le_max_right C 0)).mono'
    (aestronglyMeasurable_exp_inner hZ t hW) ?_
  filter_upwards [hbdd] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hω.trans (le_max_left C 0)) (norm_nonneg _))))

private lemma setIntegral_exp_inner_le_of_bdd [IsProbabilityMeasure P]
    (hZ : IsCondSubgaussianVector ℱ Z σ P) (t : ℕ)
    {W : Ω → EuclideanSpace ℝ (Fin M)} (hW : StronglyMeasurable[ℱ t] W)
    {C : ℝ} (hbdd : ∀ ω, ‖W ω‖ ≤ C) {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    ∫ ω in A, Real.exp (inner ℝ (W ω) (Z (t + 1) ω)) ∂P ≤
      ∫ ω in A, Real.exp (‖W ω‖ ^ 2 * σ ^ 2 / 2) ∂P := by
  set S : ℕ → @SimpleFunc Ω (ℱ t) (EuclideanSpace ℝ (Fin M)) := fun n ↦
    @SimpleFunc.approxOn (EuclideanSpace ℝ (Fin M)) Ω _ _ _ (ℱ t)
      W hW.measurable Set.univ 0 (Set.mem_univ 0) inferInstance n
  have hS_tendsto : ∀ ω, Tendsto (fun n ↦ S n ω) atTop (𝓝 (W ω)) := fun ω ↦
    @SimpleFunc.tendsto_approxOn (EuclideanSpace ℝ (Fin M)) Ω _ _ _ (ℱ t)
      W hW.measurable Set.univ 0 (Set.mem_univ 0) inferInstance ω (by simp)
  let B : ℝ := 2 * max C 0
  have hS_norm : ∀ n ω, ‖S n ω‖ ≤ B := fun n ω ↦ by
    have hed := @SimpleFunc.edist_approxOn_y0_le (EuclideanSpace ℝ (Fin M)) Ω _ _ _ (ℱ t)
      W hW.measurable Set.univ 0 (Set.mem_univ 0) inferInstance ω n
    rw [edist_zero_left, edist_zero_left] at hed
    have hle : ‖S n ω‖ ≤ ‖W ω‖ + ‖W ω‖ := by exact_mod_cast hed
    have hWle := (hbdd ω).trans (le_max_left C 0); linarith
  refine le_of_tendsto_of_tendsto
    (tendsto_integral_of_dominated_convergence (fun ω ↦ Real.exp (B * ‖Z (t + 1) ω‖))
      (fun n ↦ (aestronglyMeasurable_exp_inner hZ t (S n).stronglyMeasurable).restrict)
      (integrable_exp_mul_norm_of_isCondSubgaussianVector hZ t (by positivity)).integrableOn
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hS_norm n ω) (norm_nonneg _)))))
      (Filter.Eventually.of_forall fun ω ↦
        (Real.continuous_exp.tendsto _).comp ((hS_tendsto ω).inner tendsto_const_nhds)))
    (tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (B ^ 2 * σ ^ 2 / 2))
      (fun n ↦ (integrable_exp_norm_sq_of_bdd (P := P) σ t (S n).stronglyMeasurable
        (by positivity) (hS_norm n)).aestronglyMeasurable.restrict)
      (integrable_const _)
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
          (sq_nonneg σ)) (by norm_num))
        nlinarith [norm_nonneg (S n ω), hS_norm n ω])
      (Filter.Eventually.of_forall fun ω ↦
        (Real.continuous_exp.tendsto _).comp
          ((((hS_tendsto ω).norm.pow 2).mul_const _).div_const 2)))
    (Filter.Eventually.of_forall fun n ↦ setIntegral_exp_inner_le_of_simpleFunc hZ t (S n) hA)

/-- Conditional sub-Gaussian MGF bound (`sections/proofs.tex:79-81`) for any `ℱ_t`-measurable
random vector `W`: `P[exp(⟪W, Z_{t+1}⟫) | ℱ_t] ≤ᵐ[P] exp(‖W‖^2 σ^2 / 2)`. -/
theorem condExp_exp_inner_le_of_isCondSubgaussianVector [IsProbabilityMeasure P]
    (hZ : IsCondSubgaussianVector ℱ Z σ P) (t : ℕ)
    {W : Ω → EuclideanSpace ℝ (Fin M)} (hW : StronglyMeasurable[ℱ t] W) :
    P[fun ω ↦ Real.exp (inner ℝ (W ω) (Z (t + 1) ω)) | ℱ t] ≤ᵐ[P]
      fun ω ↦ Real.exp (‖W ω‖ ^ 2 * σ ^ 2 / 2) := by
  by_cases hint : Integrable (fun ω ↦ Real.exp (inner ℝ (W ω) (Z (t + 1) ω))) P
  · set g : Ω → ℝ := fun ω ↦ Real.exp (‖W ω‖ ^ 2 * σ ^ 2 / 2)
    have hf_nonneg : 0 ≤ᵐ[P] P[fun ω ↦ Real.exp (inner ℝ (W ω) (Z (t + 1) ω)) | ℱ t] :=
      condExp_nonneg (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
    have hg_meas : Measurable[ℱ t] g :=
      (Real.continuous_exp.comp
        (((continuous_norm (E := EuclideanSpace ℝ (Fin M))).pow 2).mul continuous_const
          |>.div_const 2)).measurable.comp hW.measurable
    have hset_lint : ∀ A : Set Ω, MeasurableSet[ℱ t] A →
        ∫⁻ ω in A, ENNReal.ofReal
          (P[fun ω' ↦ Real.exp (inner ℝ (W ω') (Z (t + 1) ω')) | ℱ t] ω) ∂P ≤
        ∫⁻ ω in A, ENNReal.ofReal (g ω) ∂P := by
      intro A hA
      rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
            (ae_restrict_of_ae hf_nonneg), setIntegral_condExp (ℱ.le t) hint hA,
          ofReal_integral_eq_lintegral_ofReal hint.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
      let AR : ℕ → Set Ω := fun R ↦ A ∩ {ω | ‖W ω‖ ≤ (R : ℝ)}
      have hAR_meas : ∀ R, MeasurableSet[ℱ t] (AR R) := fun R ↦
        hA.inter (hW.norm.measurable measurableSet_Iic)
      have hAR_mono : Monotone AR := fun R₁ R₂ hR ω hω ↦ by
        change ω ∈ A ∧ ‖W ω‖ ≤ (R₂ : ℝ); exact ⟨hω.1, le_trans hω.2 (Nat.cast_le.mpr hR)⟩
      have hAR_union : (⋃ R : ℕ, AR R) = A := by
        ext ω; simp only [AR, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ let ⟨R, hR⟩ := exists_nat_ge ‖W ω‖; ⟨R, h, hR⟩⟩
      conv_lhs => rw [← hAR_union]
      rw [setLIntegral_iUnion_of_directed _ hAR_mono.directed_le]
      refine iSup_le (α := ℝ≥0∞) fun R ↦ ?_
      let WR : Ω → EuclideanSpace ℝ (Fin M) := fun ω ↦ if ‖W ω‖ ≤ (R : ℝ) then W ω else 0
      have hWR_sm : StronglyMeasurable[ℱ t] WR :=
        hW.ite (hW.norm.measurable measurableSet_Iic) stronglyMeasurable_const
      have hWR_bdd : ∀ ω, ‖WR ω‖ ≤ (R : ℝ) := fun ω ↦ by
        dsimp only [WR]
        split_ifs with hle
        · exact hle
        · simp
      have hgR_int := integrable_exp_norm_sq_of_bdd (P := P) σ t hWR_sm (Nat.cast_nonneg R) hWR_bdd
      have hcongr_g : ∀ ω ∈ AR R, Real.exp (‖WR ω‖ ^ 2 * σ ^ 2 / 2) = g ω := fun ω hω ↦ by
        have hle : ‖W ω‖ ≤ (R : ℝ) := hω.2
        dsimp only [g, WR]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      have hsetR : ∫ ω in AR R, Real.exp (inner ℝ (W ω) (Z (t + 1) ω)) ∂P ≤
          ∫ ω in AR R, g ω ∂P := by
        have h1 : ∫ ω in AR R, Real.exp (inner ℝ (W ω) (Z (t + 1) ω)) ∂P =
            ∫ ω in AR R, Real.exp (inner ℝ (WR ω) (Z (t + 1) ω)) ∂P :=
          setIntegral_congr_fun (ℱ.le t _ (hAR_meas R)) fun ω hω ↦ by
            have hle : ‖W ω‖ ≤ (R : ℝ) := hω.2
            dsimp only [WR]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
        rw [h1, ← setIntegral_congr_fun (ℱ.le t _ (hAR_meas R)) hcongr_g]
        exact setIntegral_exp_inner_le_of_bdd hZ t hWR_sm hWR_bdd (hAR_meas R)
      calc ∫⁻ ω in AR R, ENNReal.ofReal (Real.exp (inner ℝ (W ω) (Z (t + 1) ω))) ∂P
          = ENNReal.ofReal (∫ ω in AR R, Real.exp (inner ℝ (W ω) (Z (t + 1) ω)) ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal hint.integrableOn
              (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)).symm
        _ ≤ ENNReal.ofReal (∫ ω in AR R, g ω ∂P) := ENNReal.ofReal_le_ofReal hsetR
        _ = ∫⁻ ω in AR R, ENNReal.ofReal (g ω) ∂P :=
            ofReal_integral_eq_lintegral_ofReal
              (hgR_int.integrableOn.congr_fun hcongr_g (ℱ.le t _ (hAR_meas R)))
              (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
        _ ≤ ∫⁻ ω in A, ENNReal.ofReal (g ω) ∂P := lintegral_mono_set Set.inter_subset_left
    have htrim_le :
        (fun ω ↦ ENNReal.ofReal
          (P[fun ω' ↦ Real.exp (inner ℝ (W ω') (Z (t + 1) ω')) | ℱ t] ω)) ≤ᵐ[P.trim (ℱ.le t)]
        fun ω ↦ ENNReal.ofReal (g ω) := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
        (stronglyMeasurable_condExp.measurable.ennreal_ofReal) fun A hA _ ↦ ?_
      rw [setLIntegral_trim (ℱ.le t) (stronglyMeasurable_condExp.measurable.ennreal_ofReal) hA,
          setLIntegral_trim (ℱ.le t) hg_meas.ennreal_ofReal hA]
      exact hset_lint A hA
    filter_upwards [ae_of_ae_trim (ℱ.le t) htrim_le] with ω hω
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hω
  · rw [condExp_of_not_integrable hint]
    exact Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _

end CondSubgaussianVectorMul

/-! ### 3. Stopped Exponential Supermartingale -/

section StoppedSupermartingale

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀}
  {P : Measure Ω} {c₀ ε : ℝ} {M T : ℕ}
  {x : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ (Fin M)}

private lemma sum_adaptedFrom1_stronglyMeasurable {α : Type*}
    [AddCommMonoid α] [TopologicalSpace α] [ContinuousAdd α]
    {f : ℕ → Ω → α} (hf0 : StronglyMeasurable[ℱ 0] (f 0))
    (hf : IsAdaptedFrom ℱ 1 f) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ ∑ i ∈ Finset.range (k + 1), f i ω) := by
  rw [show (fun ω ↦ ∑ i ∈ Finset.range (k + 1), f i ω) =
      ∑ i ∈ Finset.range (k + 1), f i from funext fun ω ↦ (Finset.sum_apply ω _ _).symm]
  refine Finset.stronglyMeasurable_sum (Finset.range (k + 1)) fun i hi ↦ ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · exact hf0.mono (ℱ.mono (Nat.zero_le k))
  · exact (hf i hi1).mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private lemma projSum_stronglyMeasurable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℕ → Ω → E} (hx0 : StronglyMeasurable[ℱ 0] (x 0))
    (hx : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (hz0 : StronglyMeasurable[ℱ 0] (z 0)) (hz : IsAdaptedFrom ℱ 1 z) (k : ℕ) :
    StronglyMeasurable[ℱ k] (projSum x z k) := by
  rw [show projSum x z k = fun ω ↦ ∑ i ∈ Finset.range (k + 1), x i ω • z i ω from
    funext (projSum_def x z k)]
  exact sum_adaptedFrom1_stronglyMeasurable (hx0.smul hz0)
    (fun i hi ↦ ((hx i hi).mono (ℱ.mono (by omega))).smul (hz i hi)) k

private lemma sqSum_stronglyMeasurable (hx0 : StronglyMeasurable[ℱ 0] (x 0))
    (hx : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (sqSum x k) := by
  rw [show sqSum x k = fun ω ↦ ∑ i ∈ Finset.range (k + 1), (x i ω) ^ 2 from
    funext (sqSum_def x k)]
  exact sum_adaptedFrom1_stronglyMeasurable (hx0.pow 2)
    (fun i hi ↦ ((hx i hi).mono (ℱ.mono (by omega))).pow 2) k

private lemma firstViolationNat_succ_le_measurableSet {E : ℕ → Set Ω}
    (hE : ∀ s, MeasurableSet[ℱ s] (E s)) (T k : ℕ) :
    MeasurableSet[ℱ k] {ω | k + 1 ≤ firstViolationNat E T ω} := by
  rw [show {ω | k + 1 ≤ firstViolationNat E T ω} = {ω | firstViolationNat E T ω ≤ k}ᶜ by
    ext ω; simp]
  refine MeasurableSet.compl ?_
  by_cases hk : k ≤ T
  · rw [show {ω | firstViolationNat E T ω ≤ k} = ⋃ s ∈ Finset.range (k + 1), (E s)ᶜ by
      ext ω; simp only [Set.mem_ofPred_eq, firstViolationNat_le_iff E T k hk ω, Finset.mem_range,
        Nat.lt_succ_iff, Set.mem_iUnion, Set.mem_compl_iff, exists_prop]]
    exact Finset.measurableSet_biUnion (Finset.range (k + 1)) fun s hs ↦
      ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) _ (hE s).compl
  · rw [show {ω | firstViolationNat E T ω ≤ k} = Set.univ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (firstViolationNat_le_succ E T ω).trans (by omega)]
    exact MeasurableSet.univ

private lemma indicator_succ_le_stronglyMeasurable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {z : ℕ → Ω → E}
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hx : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (hz0 : StronglyMeasurable[ℱ 0] (z 0)) (hz : IsAdaptedFrom ℱ 1 z) (ε : ℝ) (T k : ℕ) :
    StronglyMeasurable[ℱ k]
      (fun ω ↦ if k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω then (1 : ℝ) else 0) :=
  stronglyMeasurable_const.ite
    (firstViolationNat_succ_le_measurableSet (fun s ↦
      (measurableSet_le ((sqSum_stronglyMeasurable hx0 hx s).const_mul (1 - ε)).measurable
          ((projSum_stronglyMeasurable hx0 hx hz0 hz s).norm.pow 2).measurable).inter
        (measurableSet_le ((projSum_stronglyMeasurable hx0 hx hz0 hz s).norm.pow 2).measurable
          ((sqSum_stronglyMeasurable hx0 hx s).const_mul (1 + ε)).measurable)) T k)
    stronglyMeasurable_const

private lemma stoppedDiff_stronglyMeasurable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℕ → Ω → E} (hx0 : StronglyMeasurable[ℱ 0] (x 0))
    (hx : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (hz0 : StronglyMeasurable[ℱ 0] (z 0)) (hz : IsAdaptedFrom ℱ 1 z) (ε : ℝ) (T t : ℕ) :
    StronglyMeasurable[ℱ t] (stoppedDiff x z ε T t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [show stoppedDiff x z ε T 0 = fun _ ↦ (0 : ℝ) from funext (stoppedDiff_zero x z ε T)]
    exact stronglyMeasurable_const
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    have hY : ∀ j, StronglyMeasurable[ℱ j] (centeredProjSq x z j) := fun j ↦
      ((projSum_stronglyMeasurable hx0 hx hz0 hz j).norm.pow 2).sub
        (sqSum_stronglyMeasurable hx0 hx j)
    rw [show stoppedDiff x z ε T (k + 1) =
        (fun ω ↦ centeredProjSq x z (k + 1) ω - centeredProjSq x z k ω) *
          (fun ω ↦ if k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω then (1 : ℝ) else 0) from
      funext (stoppedDiff_succ x z ε T k)]
    exact ((hY (k + 1)).sub ((hY k).mono (ℱ.mono (Nat.le_succ k)))).mul
      ((indicator_succ_le_stronglyMeasurable hx0 hx hz0 hz ε T k).mono (ℱ.mono (Nat.le_succ k)))

private lemma stoppedVarStepSq_stronglyMeasurable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {z : ℕ → Ω → E}
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hx : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (hz0 : StronglyMeasurable[ℱ 0] (z 0)) (hz : IsAdaptedFrom ℱ 1 z)
    (c₀ : ℝ) (M : ℕ) (ε : ℝ) (T t : ℕ) :
    StronglyMeasurable[ℱ t] (stoppedVarStepSq c₀ M x z ε T t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [show stoppedVarStepSq c₀ M x z ε T 0 = fun _ ↦ (0 : ℝ) from
      funext (stoppedVarStepSq_zero c₀ M x z ε T)]
    exact stronglyMeasurable_const
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    have hxk : StronglyMeasurable[ℱ k] (x (k + 1)) := by
      simpa only [Nat.add_sub_cancel] using hx (k + 1) (Nat.succ_pos k)
    rw [show stoppedVarStepSq c₀ M x z ε T (k + 1) =
        fun ω ↦ (4 * c₀ / (M : ℝ)) * (x (k + 1) ω) ^ 2 * (1 + ε) * sqSum x k ω *
          if k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω then 1 else 0 from
      funext (stoppedVarStepSq_succ c₀ M x z ε T k)]
    exact (((((hxk.pow 2).const_mul _).mul_const _).mul (sqSum_stronglyMeasurable hx0 hx k)).mul
      (indicator_succ_le_stronglyMeasurable hx0 hx hz0 hz ε T k)).mono (ℱ.mono (Nat.le_succ k))

private lemma sum_Icc1_stronglyMeasurable {f : ℕ → Ω → ℝ}
    (hf : ∀ i, StronglyMeasurable[ℱ i] (f i)) (t : ℕ) :
    StronglyMeasurable[ℱ t] (fun ω ↦ ∑ i ∈ Finset.Icc 1 t, f i ω) := by
  rw [show (fun ω ↦ ∑ i ∈ Finset.Icc 1 t, f i ω) =
      ∑ i ∈ Finset.Icc 1 t, f i from funext fun ω ↦ (Finset.sum_apply ω _ _).symm]
  exact Finset.stronglyMeasurable_sum (Finset.Icc 1 t) fun i hi ↦
    (hf i).mono (ℱ.mono (Finset.mem_Icc.mp hi).2)

private lemma stoppedExpMartingale_stronglyMeasurable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {z : ℕ → Ω → E}
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hx : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (hz0 : StronglyMeasurable[ℱ 0] (z 0)) (hz : IsAdaptedFrom ℱ 1 z)
    (c₀ : ℝ) (M : ℕ) (ε : ℝ) (T : ℕ) (lam : ℝ) (t : ℕ) :
    StronglyMeasurable[ℱ t] (stoppedExpMartingale c₀ M x z ε T lam t) := by
  have hsum : StronglyMeasurable[ℱ t] (stoppedSum x z ε T t) := by
    rw [show stoppedSum x z ε T t = ∑ i ∈ Finset.Icc 1 t, stoppedDiff x z ε T i from
      funext fun ω ↦ (Finset.sum_apply ω _ _).symm]
    exact Finset.stronglyMeasurable_sum (Finset.Icc 1 t) fun i hi ↦
      (stoppedDiff_stronglyMeasurable hx0 hx hz0 hz ε T i).mono
        (ℱ.mono (Finset.mem_Icc.mp hi).2)
  have hvar : StronglyMeasurable[ℱ t] (stoppedVarSumSq c₀ M x z ε T t) := by
    rw [show stoppedVarSumSq c₀ M x z ε T t =
        ∑ i ∈ Finset.Icc 1 t, stoppedVarStepSq c₀ M x z ε T i from
      funext fun ω ↦ (Finset.sum_apply ω _ _).symm]
    exact Finset.stronglyMeasurable_sum (Finset.Icc 1 t) fun i hi ↦
      (stoppedVarStepSq_stronglyMeasurable hx0 hx hz0 hz c₀ M ε T i).mono
        (ℱ.mono (Finset.mem_Icc.mp hi).2)
  exact Real.continuous_exp.comp_stronglyMeasurable
    ((hsum.const_mul lam).sub (hvar.const_mul (lam ^ 2 / 2)))

private lemma stoppedExpMartingale_step_le_exp_const
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hM : 1 ≤ M)
    {k : ℕ} (hunit : IsAlmostSureUnitNorm (z (k + 1)) P) (lam : ℝ) :
    ∀ᵐ ω ∂P, Real.exp (lam * stoppedDiff x z ε T (k + 1) ω -
        lam ^ 2 / 2 * stoppedVarStepSq c₀ M x z ε T (k + 1) ω) ≤
      Real.exp ((M : ℝ) / (2 * c₀)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  filter_upwards [centeredProjSq_sub_prev_ae x z k hunit, hunit] with ω hdiff hnorm
  refine Real.exp_le_exp.mpr ?_
  by_cases hstop : k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω
  · by_cases hkT : k ≤ T
    · rw [stoppedDiff_succ, stoppedVarStepSq_succ, ite_eq_left_iff.mpr fun h ↦ absurd hstop h,
        mul_one, mul_one, hdiff]
      have hproj := norm_sq_projSum_le_of_le_firstViolationNat x z ε hkT hstop
      set a := |x (k + 1) ω| * Real.sqrt ((1 + ε) * sqSum x k ω)
      have ha_sq : a ^ 2 = (x (k + 1) ω) ^ 2 * ((1 + ε) * sqSum x k ω) := by
        dsimp only [a]
        rw [mul_pow, sq_abs, Real.sq_sqrt (mul_nonneg (by linarith) (sqSum_nonneg x k ω))]
      have hcs : |inner ℝ (z (k + 1) ω) (projSum x z k ω)| ≤
          Real.sqrt ((1 + ε) * sqSum x k ω) := by
        have h1 := abs_real_inner_le_norm (z (k + 1) ω) (projSum x z k ω)
        rw [hnorm, one_mul] at h1
        exact h1.trans ((Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hproj))
      have hlin : lam * (2 * x (k + 1) ω * inner ℝ (z (k + 1) ω) (projSum x z k ω)) ≤
          2 * |lam| * a := by
        calc lam * (2 * x (k + 1) ω * inner ℝ (z (k + 1) ω) (projSum x z k ω))
            ≤ |lam * (2 * x (k + 1) ω * inner ℝ (z (k + 1) ω) (projSum x z k ω))| := le_abs_self _
          _ = 2 * |lam| * (|x (k + 1) ω| * |inner ℝ (z (k + 1) ω) (projSum x z k ω)|) := by
              rw [abs_mul, abs_mul, abs_mul, Nat.abs_ofNat]; ring
          _ ≤ 2 * |lam| * a := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcs (abs_nonneg _)) (by positivity)
      have hquad : lam ^ 2 / 2 * ((4 * c₀ / (M : ℝ)) * (x (k + 1) ω) ^ 2 * (1 + ε) * sqSum x k ω) =
          2 * (c₀ / (M : ℝ)) * lam ^ 2 * a ^ 2 := by rw [ha_sq]; ring
      have hexpand : 2 * (c₀ / (M : ℝ)) * (|lam| * a - (M : ℝ) / (2 * c₀)) ^ 2 =
          2 * (c₀ / (M : ℝ)) * lam ^ 2 * a ^ 2 - 2 * |lam| * a + (M : ℝ) / (2 * c₀) := by
        calc 2 * (c₀ / (M : ℝ)) * (|lam| * a - (M : ℝ) / (2 * c₀)) ^ 2
            = 2 * (c₀ / (M : ℝ)) * (|lam| ^ 2 * a ^ 2 - 2 * |lam| * a * ((M : ℝ) / (2 * c₀)) +
                ((M : ℝ) / (2 * c₀)) ^ 2) := by ring
          _ = 2 * (c₀ / (M : ℝ)) * lam ^ 2 * a ^ 2 - 2 * |lam| * a + (M : ℝ) / (2 * c₀) := by
              rw [sq_abs]; field_simp [hc₀.ne', hM_pos.ne']
      linarith [show 0 ≤ 2 * (c₀ / (M : ℝ)) * (|lam| * a - (M : ℝ) / (2 * c₀)) ^ 2 by positivity]
    · exact absurd hstop (not_succ_le_firstViolationNat_of_succ_le (goodEvent x z ε) (by omega) ω)
  · rw [stoppedDiff_succ, stoppedVarStepSq_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hstop]
    simp only [mul_zero, sub_self]; positivity

private lemma integrable_stoppedExpMartingale_step [IsProbabilityMeasure P]
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hM : 1 ≤ M)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hx : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (hz0 : StronglyMeasurable[ℱ 0] (z 0))
    (hz : IsCondSubgaussianVector ℱ z (Real.sqrt (c₀ / (M : ℝ))) P)
    (hunit : ∀ t ≥ 1, IsAlmostSureUnitNorm (z t) P) (lam : ℝ) (k : ℕ) :
    Integrable (fun ω ↦ Real.exp (lam * stoppedDiff x z ε T (k + 1) ω -
      lam ^ 2 / 2 * stoppedVarStepSq c₀ M x z ε T (k + 1) ω)) P := by
  have hsm : StronglyMeasurable (fun ω ↦ Real.exp (lam * stoppedDiff x z ε T (k + 1) ω -
      lam ^ 2 / 2 * stoppedVarStepSq c₀ M x z ε T (k + 1) ω)) :=
    Real.continuous_exp.comp_stronglyMeasurable
      ((((stoppedDiff_stronglyMeasurable hx0 hx hz0 hz.2.1 ε T (k + 1)).mono
        (ℱ.le (k + 1))).const_mul lam).sub
        (((stoppedVarStepSq_stronglyMeasurable hx0 hx hz0 hz.2.1 c₀ M ε T (k + 1)).mono
          (ℱ.le (k + 1))).const_mul (lam ^ 2 / 2)))
  refine (integrable_const (Real.exp ((M : ℝ) / (2 * c₀)))).mono' hsm.aestronglyMeasurable ?_
  filter_upwards [stoppedExpMartingale_step_le_exp_const (T := T) hε hc₀ hM
    (hunit (k + 1) (Nat.succ_pos k)) lam] with ω hω
  rwa [Real.norm_of_nonneg (Real.exp_nonneg _)]

private lemma integrable_stoppedExpMartingale [IsProbabilityMeasure P]
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hM : 1 ≤ M)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hx : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (hz0 : StronglyMeasurable[ℱ 0] (z 0))
    (hz : IsCondSubgaussianVector ℱ z (Real.sqrt (c₀ / (M : ℝ))) P)
    (hunit : ∀ t ≥ 1, IsAlmostSureUnitNorm (z t) P) (lam : ℝ) (t : ℕ) :
    Integrable (stoppedExpMartingale c₀ M x z ε T lam t) P := by
  induction t with
  | zero =>
    rw [show stoppedExpMartingale c₀ M x z ε T lam 0 = fun _ ↦ 1 from
      funext (stoppedExpMartingale_zero c₀ M x z ε T lam)]
    exact integrable_const 1
  | succ k ih =>
    have hstep :=
      integrable_stoppedExpMartingale_step (T := T) hε hc₀ hM hx0 hx hz0 hz hunit lam k
    have hbdd : ∀ᵐ ω ∂P,
        ‖Real.exp (lam * stoppedDiff x z ε T (k + 1) ω -
          lam ^ 2 / 2 * stoppedVarStepSq c₀ M x z ε T (k + 1) ω)‖ ≤
        Real.exp ((M : ℝ) / (2 * c₀)) := by
      filter_upwards [stoppedExpMartingale_step_le_exp_const (T := T) hε hc₀ hM
        (hunit (k + 1) (Nat.succ_pos k)) lam] with ω hω
      rwa [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hmul := ih.bdd_mul hstep.aestronglyMeasurable hbdd
    rwa [show stoppedExpMartingale c₀ M x z ε T lam (k + 1) =
        fun ω ↦ Real.exp (lam * stoppedDiff x z ε T (k + 1) ω -
          lam ^ 2 / 2 * stoppedVarStepSq c₀ M x z ε T (k + 1) ω) *
          stoppedExpMartingale c₀ M x z ε T lam k ω from
      funext fun ω ↦ by rw [stoppedExpMartingale_succ, mul_comm]]

private lemma condExp_exp_step_le_one [IsProbabilityMeasure P] (T : ℕ)
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hM : 1 ≤ M)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hx : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (hz0 : StronglyMeasurable[ℱ 0] (z 0))
    (hz : IsCondSubgaussianVector ℱ z (Real.sqrt (c₀ / (M : ℝ))) P)
    (hunit : ∀ t ≥ 1, IsAlmostSureUnitNorm (z t) P) (lam : ℝ) {k : ℕ} (hkT : k ≤ T) :
    P[fun ω ↦ Real.exp (lam * stoppedDiff x z ε T (k + 1) ω -
      lam ^ 2 / 2 * stoppedVarStepSq c₀ M x z ε T (k + 1) ω) | ℱ k] ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
  have hstep_int :=
    integrable_stoppedExpMartingale_step (T := T) hε hc₀ hM hx0 hx hz0 hz hunit lam k
  refine ae_of_ae_trim (ℱ.le k) (ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim (ℱ.le k) stronglyMeasurable_condExp)
    ((integrable_const 1).trim (ℱ.le k) stronglyMeasurable_const) fun A hA _ ↦ ?_)
  rw [← setIntegral_trim (ℱ.le k) stronglyMeasurable_condExp hA,
      ← setIntegral_trim (ℱ.le k) stronglyMeasurable_const hA,
      setIntegral_condExp (ℱ.le k) hstep_int hA]
  let V : Ω → ℝ := fun ω ↦ -(lam ^ 2 / 2 * stoppedVarStepSq c₀ M x z ε T (k + 1) ω)
  let W : Ω → EuclideanSpace ℝ (Fin M) := fun ω ↦
    (2 * lam * x (k + 1) ω *
      (if k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω then 1 else 0)) • projSum x z k ω
  have hxk : StronglyMeasurable[ℱ k] (x (k + 1)) := by
    simpa only [Nat.add_sub_cancel] using hx (k + 1) (Nat.succ_pos k)
  have hind_sm := indicator_succ_le_stronglyMeasurable hx0 hx hz0 hz.2.1 ε T k
  have hV_sm : StronglyMeasurable[ℱ k] V := by
    rw [show V = fun ω ↦ -(lam ^ 2 / 2 *
        ((4 * c₀ / (M : ℝ)) * (x (k + 1) ω) ^ 2 * (1 + ε) * sqSum x k ω *
          if k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω then 1 else 0)) from
      funext fun ω ↦ by simp only [V, stoppedVarStepSq_succ]]
    exact (((((hxk.pow 2).const_mul _).mul_const _).mul
      (sqSum_stronglyMeasurable hx0 hx k) |>.mul hind_sm).const_mul _).neg
  have hW_sm : StronglyMeasurable[ℱ k] W :=
    ((hxk.const_mul _).mul hind_sm).smul (projSum_stronglyMeasurable hx0 hx hz0 hz.2.1 k)
  have hV_nonpos : ∀ ω, V ω ≤ 0 := fun ω ↦
    neg_nonpos.mpr (mul_nonneg (by positivity)
      (stoppedVarStepSq_nonneg hc₀.le (by linarith [hε]) M x z T (k + 1) ω))
  have hstep_ae : (fun ω ↦ Real.exp (lam * stoppedDiff x z ε T (k + 1) ω -
      lam ^ 2 / 2 * stoppedVarStepSq c₀ M x z ε T (k + 1) ω)) =ᵐ[P]
      fun ω ↦ Real.exp (V ω) * Real.exp (inner ℝ (W ω) (z (k + 1) ω)) := by
    filter_upwards [centeredProjSq_sub_prev_ae x z k (hunit (k + 1) (Nat.succ_pos k))] with ω hdiff
    dsimp only [V, W]
    rw [stoppedDiff_succ, hdiff, inner_smul_left, RCLike.conj_to_real, ← Real.exp_add,
      real_inner_comm (projSum x z k ω) (z (k + 1) ω)]
    congr 1; ring
  rw [setIntegral_congr_ae (ℱ.le k _ hA) (hstep_ae.mono fun ω hω _ ↦ hω)]
  let WR : ℕ → Ω → EuclideanSpace ℝ (Fin M) := fun R ω ↦ if ‖W ω‖ ≤ (R : ℝ) then W ω else 0
  have hWR_sm : ∀ R, StronglyMeasurable[ℱ k] (WR R) := fun R ↦
    hW_sm.ite (hW_sm.norm.measurable measurableSet_Iic) stronglyMeasurable_const
  have hWR_bdd : ∀ R ω, ‖WR R ω‖ ≤ (R : ℝ) := fun R ω ↦ by
    dsimp only [WR]
    split_ifs with hle
    · exact hle
    · simp
  let gR : ℕ → Ω → ℝ := fun R ω ↦ Real.exp (V ω) * Real.exp (inner ℝ (WR R ω) (z (k + 1) ω))
  refine le_of_tendsto_of_tendsto
    (tendsto_integral_of_dominated_convergence (F := gR)
      (fun ω ↦ Real.exp (V ω) * Real.exp (inner ℝ (W ω) (z (k + 1) ω)) + 1)
      (fun R ↦ (((Real.continuous_exp.comp_stronglyMeasurable (hV_sm.mono (ℱ.le k))).mul
        ((Real.continuous_exp.comp continuous_inner).comp_stronglyMeasurable
          (((hWR_sm R).mono (ℱ.le k)).prodMk
            ((hz.2.1 (k + 1) (Nat.succ_pos k)).mono
              (ℱ.le (k + 1)))))).aestronglyMeasurable).restrict)
      ((hstep_int.congr hstep_ae).add (integrable_const 1)).integrableOn
      (fun R ↦ Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [gR, WR]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
        split_ifs
        · linarith
        · simp only [inner_zero_left, Real.exp_zero, mul_one]
          have hV1 : Real.exp (V ω) ≤ 1 := Real.exp_le_one_iff.mpr (hV_nonpos ω)
          linarith [mul_nonneg (Real.exp_nonneg (V ω))
            (Real.exp_nonneg (inner ℝ (W ω) (z (k + 1) ω)))])
      (Filter.Eventually.of_forall fun ω ↦ by
        obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖W ω‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop R₀] with R hR
        dsimp only [gR, WR]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (hR₀.trans (Nat.cast_le.mpr hR)) h]))
    tendsto_const_nhds (Filter.Eventually.of_forall fun R ↦ ?_)
  dsimp only
  have hexp_WR_int : Integrable (fun ω ↦ Real.exp (inner ℝ (WR R ω) (z (k + 1) ω))) P :=
    integrable_exp_inner_of_isCondSubgaussianVector_of_bdd hz k (hWR_sm R)
      (Filter.Eventually.of_forall (hWR_bdd R))
  have hgR_int : Integrable (gR R) P :=
    hexp_WR_int.bdd_mul
      (Real.continuous_exp.comp_stronglyMeasurable (hV_sm.mono (ℱ.le k))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (hV_nonpos ω))
  have hpull_R := condExp_mul_of_stronglyMeasurable_left
    (Real.continuous_exp.comp_stronglyMeasurable hV_sm) hgR_int hexp_WR_int
  have hsub_R := condExp_exp_inner_le_of_isCondSubgaussianVector hz k (hWR_sm R)
  have hσ_sq : (Real.sqrt (c₀ / (M : ℝ))) ^ 2 = c₀ / (M : ℝ) := Real.sq_sqrt (by positivity)
  rw [← setIntegral_condExp (ℱ.le k) hgR_int hA]
  refine setIntegral_mono_ae integrable_condExp.integrableOn (integrable_const 1).integrableOn ?_
  filter_upwards [hpull_R, hsub_R] with ω hp hs
  change P[(fun x ↦ Real.exp (V x)) *
    fun ω' ↦ Real.exp (inner ℝ (WR R ω') (z (k + 1) ω')) | ℱ k] ω ≤ 1
  rw [hp, Pi.mul_apply]
  calc Real.exp (V ω) * P[fun ω' ↦ Real.exp (inner ℝ (WR R ω') (z (k + 1) ω')) | ℱ k] ω
      ≤ Real.exp (V ω) * Real.exp (‖WR R ω‖ ^ 2 * (Real.sqrt (c₀ / (M : ℝ))) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)
    _ = Real.exp (V ω + ‖WR R ω‖ ^ 2 * (c₀ / (M : ℝ)) / 2) := by rw [hσ_sq, ← Real.exp_add]
    _ ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        dsimp only [WR]; split_ifs with hle
        · by_cases hstop : k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω
          · have hproj := norm_sq_projSum_le_of_le_firstViolationNat x z ε hkT hstop
            have hW_sq : ‖W ω‖ ^ 2 ≤
                4 * lam ^ 2 * (x (k + 1) ω) ^ 2 * ((1 + ε) * sqSum x k ω) := by
              dsimp only [W]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hstop h, mul_one, norm_smul,
                Real.norm_eq_abs, mul_pow, sq_abs,
                show (2 * lam * x (k + 1) ω) ^ 2 = 4 * lam ^ 2 * (x (k + 1) ω) ^ 2 by ring]
              exact mul_le_mul_of_nonneg_left hproj (by positivity)
            have hV_eq : V ω = -(2 * (c₀ / (M : ℝ)) * lam ^ 2 *
                (x (k + 1) ω) ^ 2 * ((1 + ε) * sqSum x k ω)) := by
              dsimp only [V]
              rw [stoppedVarStepSq_succ, ite_eq_left_iff.mpr fun h ↦ absurd hstop h]; ring
            rw [hV_eq]; nlinarith [show 0 ≤ c₀ / (M : ℝ) by positivity]
          · dsimp only [V, W]
            rw [stoppedVarStepSq_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hstop]; simp
        · simpa using hV_nonpos ω

private lemma condExp_stoppedExpMartingale_succ_le [IsProbabilityMeasure P] (T : ℕ)
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hM : 1 ≤ M)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hx : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (hz0 : StronglyMeasurable[ℱ 0] (z 0))
    (hz : IsCondSubgaussianVector ℱ z (Real.sqrt (c₀ / (M : ℝ))) P)
    (hunit : ∀ t ≥ 1, IsAlmostSureUnitNorm (z t) P) (lam : ℝ) (k : ℕ) :
    P[stoppedExpMartingale c₀ M x z ε T lam (k + 1) | ℱ k] ≤ᵐ[P]
      stoppedExpMartingale c₀ M x z ε T lam k := by
  by_cases hkT : k ≤ T
  · have hstep_int :=
      integrable_stoppedExpMartingale_step (T := T) hε hc₀ hM hx0 hx hz0 hz hunit lam k
    have hprod_eq : stoppedExpMartingale c₀ M x z ε T lam (k + 1) =
        stoppedExpMartingale c₀ M x z ε T lam k *
          fun ω ↦ Real.exp (lam * stoppedDiff x z ε T (k + 1) ω -
            lam ^ 2 / 2 * stoppedVarStepSq c₀ M x z ε T (k + 1) ω) :=
      funext (stoppedExpMartingale_succ c₀ M x z ε T lam k)
    have hprod_int : Integrable (stoppedExpMartingale c₀ M x z ε T lam k *
        fun ω ↦ Real.exp (lam * stoppedDiff x z ε T (k + 1) ω -
          lam ^ 2 / 2 * stoppedVarStepSq c₀ M x z ε T (k + 1) ω)) P := by
      rw [← hprod_eq]
      exact integrable_stoppedExpMartingale hε hc₀ hM hx0 hx hz0 hz hunit lam (k + 1)
    rw [hprod_eq]
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (stoppedExpMartingale_stronglyMeasurable hx0 hx hz0 hz.2.1 c₀ M ε T lam k) hprod_int hstep_int
    have hstep_le := condExp_exp_step_le_one T hε hc₀ hM hx0 hx hz0 hz hunit lam hkT
    filter_upwards [hpull, hstep_le] with ω hp hs
    rw [hp, Pi.mul_apply]
    exact mul_le_of_le_one_right (stoppedExpMartingale_pos c₀ M x z ε T lam k ω).le hs
  · have heq : stoppedExpMartingale c₀ M x z ε T lam (k + 1) =
        stoppedExpMartingale c₀ M x z ε T lam k := by
      ext ω
      rw [stoppedExpMartingale_succ, stoppedDiff_succ, stoppedVarStepSq_succ,
        ite_eq_right_iff.mpr fun h ↦
          absurd h (not_succ_le_firstViolationNat_of_succ_le (goodEvent x z ε) (by omega) ω)]
      simp
    rw [heq, condExp_of_stronglyMeasurable (ℱ.le k)
      (stoppedExpMartingale_stronglyMeasurable hx0 hx hz0 hz.2.1 c₀ M ε T lam k)
      (integrable_stoppedExpMartingale hε hc₀ hM hx0 hx hz0 hz hunit lam k)]

/-- Exponential supermartingale property (`\label{claim:supermartingale}`,
`sections/proofs.tex:57-91`): `(M_t^τ(λ), ℱ_t)_{t ≥ 1}` is a supermartingale for every `λ ∈ ℝ`. -/
theorem stoppedExpMartingale_supermartingale [IsProbabilityMeasure P]
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hM : 1 ≤ M)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0))
    (hx : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (hz0 : StronglyMeasurable[ℱ 0] (z 0))
    (hz : IsCondSubgaussianVector ℱ z (Real.sqrt (c₀ / (M : ℝ))) P)
    (hunit : ∀ t ≥ 1, IsAlmostSureUnitNorm (z t) P)
    (lam : ℝ) :
    Supermartingale
      (fun k ω ↦ stoppedExpMartingale c₀ M x z ε T lam (k + 1) ω)
      (ℱ.shift 1) P := by
  refine supermartingale_nat ?_ ?_ ?_
  · intro k; rw [ℱ.shift_apply]
    exact stoppedExpMartingale_stronglyMeasurable hx0 hx hz0 hz.2.1 c₀ M ε T lam (k + 1)
  · intro k; exact integrable_stoppedExpMartingale hε hc₀ hM hx0 hx hz0 hz hunit lam (k + 1)
  · intro k; rw [ℱ.shift_apply]
    exact condExp_stoppedExpMartingale_succ_le T hε hc₀ hM hx0 hx hz0 hz hunit lam (k + 1)

/-- Initial expectation bound (`\label{claim:supermartingale}`, `sections/proofs.tex:57-91`):
`𝔼[M_1^τ(λ)] ≤ 1` for every `λ ∈ ℝ`. -/
theorem stoppedExpMartingale_integral_one_le_one [IsProbabilityMeasure P]
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hM : 1 ≤ M)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0))
    (hx : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (hz0 : StronglyMeasurable[ℱ 0] (z 0))
    (hz : IsCondSubgaussianVector ℱ z (Real.sqrt (c₀ / (M : ℝ))) P)
    (hunit : ∀ t ≥ 1, IsAlmostSureUnitNorm (z t) P)
    (lam : ℝ) :
    ∫ ω, stoppedExpMartingale c₀ M x z ε T lam 1 ω ∂P ≤ 1 := by
  have hcond := condExp_stoppedExpMartingale_succ_le T hε hc₀ hM hx0 hx hz0 hz hunit lam 0
  calc ∫ ω, stoppedExpMartingale c₀ M x z ε T lam 1 ω ∂P
      = ∫ ω, P[stoppedExpMartingale c₀ M x z ε T lam 1 | ℱ 0] ω ∂P :=
        (integral_condExp (ℱ.le 0)).symm
    _ ≤ ∫ ω, stoppedExpMartingale c₀ M x z ε T lam 0 ω ∂P :=
        integral_mono_ae integrable_condExp
          (integrable_const 1 |>.congr (Filter.Eventually.of_forall fun ω ↦
            (stoppedExpMartingale_zero c₀ M x z ε T lam ω).symm)) hcond
    _ = 1 := by simp

end StoppedSupermartingale

end Papers.arxiv_2402_14026
