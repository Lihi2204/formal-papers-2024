module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Variance-Reduced Fast
   Krasnoselkii-Mann Methods for Finite-Sum Root-Finding Problems", arXiv:2406.02413 (v4),
   https://arxiv.org/abs/2406.02413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.CohypomonotoneResolvent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2406_02413.Estimators
public import Papers.arxiv_2406_02413.KeyEstimate
public import Papers.arxiv_2406_02413.LinearRate

/-!
# Source Discrepancy Counterexamples for `(VFKM)` and Backward-Forward Splitting

This module formalizes four explicit counterexamples on genuine carriers witnessing the source
discrepancies documented in Quoc Tran-Dinh, *Variance-Reduced Fast Krasnoselskii-Mann Methods for
Finite-Sum Root-Finding Problems* (`arXiv:2406.02413v4`, including regression witnesses for an
earlier `v1` preprint draft).

## Main declarations

- `sagaSTilde_sameBatch_eq`, `exists_sameBatch_saga_unbiased_failure`: algebraic collapse of the
  same-batch SAGA estimator at step $k \ge 1$ and an explicit $n = 2$, $b = 1$ counterexample on
  `Bool × Bool` showing loss of conditional unbiasedness at $k = 2$.
- `saga_complexity_beta_gt_inv_four_L`: witness $(n, b) = (125, 101)$ for any $L > 0$ satisfying
  $1 \le b < n$ and $b \le 16 n^{2/3}$ where $\beta = \frac{b^3}{2L(b^3 + 64n^2)}$ exceeds
  $\frac{1}{4L}$.
- `exists_avfr4sne_without_delta_zero_counterexample`: explicit linear-rate witness satisfying all
  hypotheses of linear convergence except $\Delta_0 = 0$ a.s., violating the stated $k = 2$ MSE
  bound.
- `exists_bfs_abstract_vr_transfer_failure`: planar Backward-Forward Splitting counterexample
  showing that an abstract variance-reduced estimator for $(G, u)$ does not automatically transfer
  with unchanged $(\rho, \Theta, \hat{\Theta})$ to $(\mathcal{G}_\lambda, x)$ under `(VRKM4NI)`.

## Source correspondence

- `AVFR4NE_MOR2025_R2.tex` (`arXiv:2406.02413v4`) and earlier `v1` draft regression witnesses:
  - `eq:SAGA_estimator`, `eq:SAGA_ref_points`, `le:SAGA_estimator` (v1 same-batch regression):
    `sagaSTilde_sameBatch_eq`, `exists_sameBatch_saga_unbiased_failure`.
  - `co:SAGA_complexity` (v1 $16 n^{2/3}$ regression): `saga_complexity_beta_gt_inv_four_L`.
  - `th:AVFR4SNE_convergence` (v4): `exists_avfr4sne_without_delta_zero_counterexample`.
  - `subsec:BFS_method`, `eq:VRKM4NI`, `th:AVFR4NI_convergence` (v4):
    `exists_bfs_abstract_vr_transfer_failure`.
-/

namespace Papers.arxiv_2406_02413

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

public section

/-! ### Private Finite-Space Measure and Measurability Helpers -/

section PrivateMeasureHelpers

private noncomputable def fairCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin := by
  refine ⟨?_⟩
  simp only [fairCoin, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  norm_num [← two_mul, ENNReal.mul_inv_cancel]

private lemma memLp_and_integrable_bool {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Bool} [IsFiniteMeasure μ] (f : Bool → E) :
    MemLp f 2 μ ∧ Integrable f μ := by
  let C : ℝ := max ‖f false‖ ‖f true‖
  have hbound : ∀ ω : Bool, ‖f ω‖ ≤ C := fun ω ↦ by
    cases ω <;> simp [C]
  have hmem : MemLp f 2 μ := (memLp_const C (p := (2 : ℝ≥0∞)) (μ := μ)).mono'
    (StronglyMeasurable.of_discrete).aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  exact ⟨hmem, hmem.integrable one_le_two⟩

private lemma integral_fairCoin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ ω, f ω ∂fairCoin = (1 / 2 : ℝ) • f false + (1 / 2 : ℝ) • f true := by
  let _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  let _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have hf1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (memLp_and_integrable_bool f).2
  have hf2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (memLp_and_integrable_bool f).2
  rw [fairCoin, integral_add_measure hf1 hf2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private noncomputable def twoCoins : Measure (Bool × Bool) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac (false, false) + Measure.dirac (false, true) +
    Measure.dirac (true, false) + Measure.dirac (true, true))

private lemma isProbabilityMeasure_twoCoins : IsProbabilityMeasure twoCoins := by
  refine ⟨?_⟩
  simp only [twoCoins, smul_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply]
  have h1 : (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 := by norm_num
  rw [h1, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma memLp_and_integrable_boolProd {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Bool × Bool)} [IsFiniteMeasure μ] (f : Bool × Bool → E) :
    MemLp f 2 μ ∧ Integrable f μ := by
  let C : ℝ := max (max ‖f (false, false)‖ ‖f (false, true)‖)
    (max ‖f (true, false)‖ ‖f (true, true)‖)
  have hbound : ∀ ω : Bool × Bool, ‖f ω‖ ≤ C := fun ω ↦ by
    rcases ω with ⟨_ | _, _ | _⟩ <;> simp [C]
  have hmem : MemLp f 2 μ := (memLp_const C (p := (2 : ℝ≥0∞)) (μ := μ)).mono'
    (StronglyMeasurable.of_discrete).aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  exact ⟨hmem, hmem.integrable one_le_two⟩

private lemma integral_twoCoins {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool × Bool → E) :
    ∫ ω, f ω ∂twoCoins = (1 / 4 : ℝ) •
      (f (false, false) + f (false, true) + f (true, false) + f (true, true)) := by
  have hf_dirac : ∀ p : Bool × Bool, Integrable f (Measure.dirac p) :=
    fun p ↦ (memLp_and_integrable_boolProd f).2
  have hf12 : Integrable f (Measure.dirac (false, false) + Measure.dirac (false, true)) :=
    (hf_dirac _).add_measure (hf_dirac _)
  have hf123 : Integrable f
      (Measure.dirac (false, false) + Measure.dirac (false, true) +
        Measure.dirac (true, false)) :=
    hf12.add_measure (hf_dirac _)
  rw [twoCoins, integral_smul_measure,
    integral_add_measure hf123 (hf_dirac _),
    integral_add_measure hf12 (hf_dirac _),
    integral_add_measure (hf_dirac _) (hf_dirac _),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  have htoReal : ((1 / 4 : ℝ≥0∞).toReal) = (1 / 4 : ℝ) := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  rw [htoReal]

private lemma twoCoins_prod_set (C A : Set Bool) :
    twoCoins {ω : Bool × Bool | ω.1 ∈ C ∧ ω.2 ∈ A} =
      (C.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) false +
        C.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) true) *
      (A.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) false +
        A.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) true) := by
  classical
  have hmeas : MeasurableSet {ω : Bool × Bool | ω.1 ∈ C ∧ ω.2 ∈ A} :=
    MeasurableSet.of_discrete
  have hmul_half : (1 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) := by
    rw [one_div, one_div, ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  simp only [twoCoins, smul_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply' _ hmeas, Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases hc0 : false ∈ C <;> by_cases hc1 : true ∈ C <;>
    by_cases ha0 : false ∈ A <;> by_cases ha1 : true ∈ A <;>
    simp [hc0, hc1, ha0, ha1, hmul_half] <;> ring

private lemma twoCoins_real_set_eq (S : Set (Bool × Bool)) :
    twoCoins.real S =
      (S.indicator (fun _ ↦ (1 / 4 : ℝ)) (false, false) +
        S.indicator (fun _ ↦ (1 / 4 : ℝ)) (false, true) +
        S.indicator (fun _ ↦ (1 / 4 : ℝ)) (true, false) +
        S.indicator (fun _ ↦ (1 / 4 : ℝ)) (true, true)) := by
  classical
  have hmeas : MeasurableSet S := MeasurableSet.of_discrete
  rw [Measure.real_def]
  simp only [twoCoins, smul_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply' _ hmeas, Set.indicator_apply]
  by_cases h00 : (false, false) ∈ S <;> by_cases h01 : (false, true) ∈ S <;>
    by_cases h10 : (true, false) ∈ S <;> by_cases h11 : (true, true) ∈ S <;>
    simp [h00, h01, h10, h11] <;> norm_num

private def twoStepFiltration (Ω : Type*) (mΩ m2 : MeasurableSpace Ω) (hm2 : m2 ≤ mΩ) :
    Filtration ℕ mΩ where
  seq k := match k with
    | 0 => ⊥
    | 1 => ⊥
    | 2 => m2
    | _ + 3 => mΩ
  mono' i j hij := by
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j
    · exact le_rfl
    · exact bot_le
    · exact bot_le
    · exact bot_le
    · omega
    · exact le_rfl
    · exact bot_le
    · exact bot_le
    · omega
    · omega
    · exact le_rfl
    · exact hm2
    · omega
    · omega
    · omega
    · exact le_rfl
  le' k := by
    rcases k with _ | _ | _ | k
    · exact bot_le
    · exact bot_le
    · exact hm2
    · exact le_rfl

private lemma twoStepFiltration_one (Ω : Type*) (mΩ m2 : MeasurableSpace Ω) (hm2 : m2 ≤ mΩ) :
    twoStepFiltration Ω mΩ m2 hm2 1 = ⊥ := rfl

private lemma twoStepFiltration_two (Ω : Type*) (mΩ m2 : MeasurableSpace Ω) (hm2 : m2 ≤ mΩ) :
    twoStepFiltration Ω mΩ m2 hm2 2 = m2 := rfl

private lemma twoStepFiltration_add_three (Ω : Type*) (mΩ m2 : MeasurableSpace Ω)
    (hm2 : m2 ≤ mΩ) (k : ℕ) :
    twoStepFiltration Ω mΩ m2 hm2 (k + 3) = mΩ := rfl

end PrivateMeasureHelpers

private lemma sampleBatchAvg_fin_one {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (v : Fin n → E) (a : Fin n) :
    sampleBatchAvg v (fun _ : Fin 1 ↦ a) = v a := by
  simp

/-- Algebraic simplification of `sagaSTilde` when the SAGA component table `sagaTable` is
refreshed on the same mini-batch sequence `B` used to evaluate the estimator at step `m + 1`:
for every `j : Fin b`, `B (m + 1) ω j` lies in the refreshed set `Finset.univ.image (B (m + 1) ω)`,
so the table entry equals `G (B (m + 1) ω j) (x m ω)`, collapsing the `(1 - γ (m + 1))` and
`γ (m + 1)` mini-batch terms at `x m ω` into `-sampleBatchAvg`. -/
theorem sagaSTilde_sameBatch_eq {Ω E : Type*} [AddCommGroup E] [Module ℝ E] {n b : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x : ℕ → Ω → E)
    (B : ℕ → Ω → Fin b → Fin n) (m : ℕ) (ω : Ω) :
    sagaSTilde G γ x (sagaTable G x (fun k ω' ↦ Finset.univ.image (B k ω'))) B (m + 1) ω =
      ((1 - γ (m + 1)) * (n : ℝ)⁻¹) •
          ∑ i : Fin n, sagaTable G x (fun k ω' ↦ Finset.univ.image (B k ω')) (m + 1) ω i +
        sampleBatchAvg (fun i ↦ G i (x (m + 1) ω)) (B (m + 1) ω) -
        sampleBatchAvg (fun i ↦ G i (x m ω)) (B (m + 1) ω) := by
  have hmb :
      sampleBatchAvg
          (fun i ↦ sagaTable G x (fun k ω' ↦ Finset.univ.image (B k ω')) (m + 1) ω i)
          (B (m + 1) ω) =
        sampleBatchAvg (fun i ↦ G i (x m ω)) (B (m + 1) ω) := by
    simp only [sampleBatchAvg_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi : B (m + 1) ω j ∈ Finset.univ.image (B (m + 1) ω) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rw [sagaTable_succ, ite_eq_left_iff.mpr fun hni ↦ (hni hi).elim]
  rw [sagaSTilde_apply, xPrev_apply, xPrev_succ, hmb, sub_smul, one_smul]
  abel

section SameBatchCounterexample

private noncomputable def sameBatchFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) :=
  twoStepFiltration (Bool × Bool) inferInstance
    (MeasurableSpace.comap (Prod.fst : Bool × Bool → Bool) inferInstance)
    measurable_fst.comap_le

private lemma sameBatchFiltration_one : sameBatchFiltration 1 = ⊥ :=
  twoStepFiltration_one _ _ _ _

private lemma sameBatchFiltration_two :
    sameBatchFiltration 2 =
      MeasurableSpace.comap (Prod.fst : Bool × Bool → Bool) inferInstance :=
  twoStepFiltration_two _ _ _ _

private lemma sameBatchFiltration_add_three (k : ℕ) :
    sameBatchFiltration (k + 3) = (inferInstance : MeasurableSpace (Bool × Bool)) :=
  twoStepFiltration_add_three _ _ _ _ k

private def sameBatchG : Fin 2 → ℝ → ℝ
  | 0 => fun u ↦ u
  | 1 => fun _ ↦ 0

private def sameBatchB : ℕ → Bool × Bool → Fin 1 → Fin 2
  | 0 => fun _ _ ↦ 0
  | 1 => fun ω _ ↦ if ω.1 then 1 else 0
  | 2 => fun ω _ ↦ if ω.2 then 1 else 0
  | _ + 3 => fun _ _ ↦ 0

private def sameBatchBSet (k : ℕ) (ω : Bool × Bool) : Finset (Fin 2) :=
  Finset.univ.image (sameBatchB k ω)

private lemma sameBatchB_two_false (ω₁ : Bool) :
    sameBatchB 2 (ω₁, false) = fun _ ↦ 0 := rfl

private lemma sameBatchB_two_true (ω₁ : Bool) :
    sameBatchB 2 (ω₁, true) = fun _ ↦ 1 := rfl

private lemma sameBatchBSet_two_false (ω₁ : Bool) :
    sameBatchBSet 2 (ω₁, false) = {0} := by
  ext i; fin_cases i <;> simp [sameBatchBSet, sameBatchB]

private lemma sameBatchBSet_two_true (ω₁ : Bool) :
    sameBatchBSet 2 (ω₁, true) = {1} := by
  ext i; fin_cases i <;> simp [sameBatchBSet, sameBatchB]

private noncomputable def sameBatchStep (β : ℝ) (k : ℕ) (ω : Bool × Bool)
    (st : ℝ × ℝ × (Fin 2 → ℝ)) : ℝ × ℝ × (Fin 2 → ℝ) :=
  let s := ((1 - sublinearGamma 3 k) * ((2 : ℕ) : ℝ)⁻¹) • (st.2.2 0 + st.2.2 1) +
    sampleBatchAvg (fun i ↦ sameBatchG i st.1) (sameBatchB k ω) -
    sublinearGamma 3 k • sampleBatchAvg (fun i ↦ sameBatchG i st.2.1) (sameBatchB k ω) -
    (1 - sublinearGamma 3 k) • sampleBatchAvg (fun i ↦ st.2.2 i) (sameBatchB k ω)
  let xk1 := st.1 + sublinearTheta 3 k • (st.1 - st.2.1) - sublinearEta 3 β k • s
  let tk1 := fun i ↦ if i ∈ sameBatchBSet (k + 1) ω then sameBatchG i st.1 else st.2.2 i
  (xk1, st.1, tk1)

private noncomputable def sameBatchState (β : ℝ) :
    ℕ → Bool × Bool → ℝ × ℝ × (Fin 2 → ℝ)
  | 0 => fun _ ↦ (2, 2, fun i ↦ sameBatchG i 2)
  | k + 1 => fun ω ↦ sameBatchStep β k ω (sameBatchState β k ω)

private noncomputable def sameBatchX (β : ℝ) (k : ℕ) (ω : Bool × Bool) : ℝ :=
  (sameBatchState β k ω).1

private lemma sameBatchState_spec (β : ℝ) :
    ∀ k ω,
      (sameBatchState β k ω).2.1 = xPrev (sameBatchX β) k ω ∧
      (sameBatchState β k ω).2.2 = sagaTable sameBatchG (sameBatchX β) sameBatchBSet k ω := by
  intro k
  induction k with
  | zero =>
    intro ω
    refine ⟨?_, ?_⟩
    · simp [sameBatchState, sameBatchX, xPrev_zero]
    · ext i
      simp [sameBatchState, sameBatchX, sagaTable_zero]
  | succ m ih =>
    intro ω
    refine ⟨?_, ?_⟩
    · simp only [sameBatchState, sameBatchStep, xPrev_apply, xPrev_succ, sameBatchX]
    · ext i
      have htable := (ih ω).2
      simp only [sameBatchState, sameBatchStep, sagaTable_succ, sameBatchX]
      rw [← htable]

private lemma sameBatchX_zero (β : ℝ) (ω : Bool × Bool) : sameBatchX β 0 ω = 2 := rfl

private lemma sameBatchX_one (β : ℝ) (ω : Bool × Bool) :
    sameBatchX β 1 ω = 2 - (6 / 5 : ℝ) * β := by
  change (sameBatchState β 1 ω).1 = 2 - (6 / 5 : ℝ) * β
  simp only [sameBatchState, sameBatchStep, sameBatchB, sameBatchG, sublinearTheta_apply,
    sublinearGamma_apply, sublinearEta_apply, Nat.cast_zero, zero_add, sub_self, add_zero,
    zero_div, sub_zero, one_mul, sampleBatchAvg_fin_one, smul_eq_mul, Nat.cast_ofNat]
  ring

private lemma sameBatchTable_one (β : ℝ) (ω : Bool × Bool) (i : Fin 2) :
    sagaTable sameBatchG (sameBatchX β) sameBatchBSet 1 ω i = sameBatchG i 2 := by
  rw [sagaTable_succ, sagaTable_zero, sameBatchX_zero]
  split_ifs <;> rfl

private lemma sameBatchState_one_eq (β : ℝ) (ω₁ ω₂ : Bool) :
    sameBatchState β 1 (ω₁, ω₂) = (2 - (6 / 5 : ℝ) * β, 2, fun i ↦ sameBatchG i 2) := by
  refine Prod.ext (sameBatchX_one β (ω₁, ω₂)) (Prod.ext rfl (funext fun i ↦ ?_))
  change (if i ∈ sameBatchBSet 1 (ω₁, ω₂) then sameBatchG i 2 else sameBatchG i 2) = sameBatchG i 2
  split_ifs <;> rfl

private lemma sameBatchX_two_indep_snd (β : ℝ) (ω₁ : Bool) :
    sameBatchX β 2 (ω₁, false) = sameBatchX β 2 (ω₁, true) := by
  have h1f := sameBatchState_one_eq β ω₁ false
  have h1t := sameBatchState_one_eq β ω₁ true
  have hB : sameBatchB 1 (ω₁, false) = sameBatchB 1 (ω₁, true) := rfl
  change (sameBatchStep β 1 (ω₁, false) (sameBatchState β 1 (ω₁, false))).1 =
    (sameBatchStep β 1 (ω₁, true) (sameBatchState β 1 (ω₁, true))).1
  rw [h1f, h1t]
  simp only [sameBatchStep, hB]

private lemma stronglyMeasurable_sameBatchX (β : ℝ) :
    ∀ k, StronglyMeasurable[sameBatchFiltration k] (sameBatchX β k) := by
  intro k
  rcases k with _ | _ | _ | k
  · exact stronglyMeasurable_const
  · rw [show sameBatchX β 1 = fun _ ↦ 2 - (6 / 5 : ℝ) * β from funext (sameBatchX_one β)]
    exact stronglyMeasurable_const
  · let g : Bool → ℝ := fun b ↦ sameBatchX β 2 (b, false)
    have hEq : sameBatchX β 2 = g ∘ Prod.fst := by
      ext ω
      cases h2 : ω.2
      · rfl
      · exact (sameBatchX_two_indep_snd β ω.1).symm
    rw [hEq, sameBatchFiltration_two]
    exact (StronglyMeasurable.of_discrete (f := g)).comp_measurable (comap_measurable Prod.fst)
  · rw [sameBatchFiltration_add_three]
    exact StronglyMeasurable.of_discrete

end SameBatchCounterexample

/-- Explicit $n = 2$, $b = 1$ counterexample on `Bool × Bool` showing that refreshing the SAGA
table on the evaluation mini-batch $\mathcal{B}_k$ violates conditional unbiasedness at step
$k = 2$ (and hence cannot satisfy `IsVarianceReducedEstimator` for any parameters), even while
all standing problem, stepsize, uniform sampling, independence (at $k = 1, 2$), and `(VFKM)`
assumptions hold. -/
theorem exists_sameBatch_saga_unbiased_failure :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (G : Fin 2 → ℝ → ℝ) (B : ℕ → Ω → Fin 1 → Fin 2) (x : ℕ → Ω → ℝ) (β : ℝ),
      let Bhat : ℕ → Ω → Finset (Fin 2) := fun k ω ↦ Finset.univ.image (B k ω)
      IsProbabilityMeasure μ ∧
      IsAveragedCocoercive 1 G ∧
      (0 : ℝ) ∈ MonotoneEquation.zeroSet (finiteSumOp G) ∧
      IsStronglyQuasiMonotoneAt (1 / 2 : ℝ) (finiteSumOp G) 0 ∧
      0 < β ∧ β < betaBarSublinear 3 (sagaRho 2 1) (sagaTheta 2 1) (sagaThetaHat 2 1) 1 ∧
      (∀ k, Measurable[ℱ (k + 1)] (B k)) ∧
      (∀ k ∈ ({1, 2} : Finset ℕ),
        Indep (MeasurableSpace.comap (B k) inferInstance) (ℱ k) μ) ∧
      (∀ k ∈ ({1, 2} : Finset ℕ), ∀ s : Fin 1 → Fin 2,
        μ.real {ω | B k ω = s} = ((2 : ℝ) ^ 1)⁻¹) ∧
      IsVFKM (finiteSumOp G) (sublinearTheta 3) (sublinearGamma 3) (sublinearEta 3 β) ℱ x
        (sagaSTilde G (sublinearGamma 3) x (sagaTable G x Bhat) B) ∧
      ¬ (μ[(fun ω ↦ sagaSTilde G (sublinearGamma 3) x (sagaTable G x Bhat) B 2 ω -
          exactSOp (finiteSumOp G) (sublinearGamma 3) (fun m ↦ x m ω) 2) | ℱ 2] =ᵐ[μ] 0) ∧
      ∀ rho theta thetaHat delta,
        ¬ IsVarianceReducedEstimator G (sublinearGamma 3) ℱ μ x
          (sagaSTilde G (sublinearGamma 3) x (sagaTable G x Bhat) B) rho theta thetaHat delta := by
  let β : ℝ := 1 / 200
  let sTilde := sagaSTilde sameBatchG (sublinearGamma 3) (sameBatchX β)
    (sagaTable sameBatchG (sameBatchX β) sameBatchBSet) sameBatchB
  have hProb : IsProbabilityMeasure twoCoins := isProbabilityMeasure_twoCoins
  have hCoco : IsAveragedCocoercive 1 sameBatchG := by
    refine IsAveragedCocoercive.of_isCocoercive zero_lt_one fun i ↦ ?_
    fin_cases i
    · intro x y
      simp only [sameBatchG, inv_one, one_mul, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
        sq_abs, le_refl]
    · intro x y
      simp [sameBatchG]
  have hSum : ∀ u : ℝ, finiteSumOp sameBatchG u = (1 / 2 : ℝ) * u := fun u ↦ by
    rw [finiteSumOp_apply, Fin.sum_univ_two]
    simp only [sameBatchG, add_zero, smul_eq_mul]
    ring
  have hZero : (0 : ℝ) ∈ MonotoneEquation.zeroSet (finiteSumOp sameBatchG) := by
    rw [mem_zeroSet_finiteSumOp_iff, hSum]
    ring
  have hSqm : IsStronglyQuasiMonotoneAt (1 / 2 : ℝ) (finiteSumOp sameBatchG) 0 := by
    rw [isStronglyQuasiMonotoneAt_iff]
    refine ⟨by norm_num, hZero, fun x ↦ ?_⟩
    rw [hSum, sub_zero, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg x]
  have hβ_lt : β < betaBarSublinear 3 (sagaRho 2 1) (sagaTheta 2 1) (sagaThetaHat 2 1) 1 := by
    rw [betaBarSublinear_def, sagaRho_apply, sagaTheta_apply, sagaThetaHat_apply]
    dsimp [β]
    norm_num
  have hB_meas : ∀ k, Measurable[sameBatchFiltration (k + 1)] (sameBatchB k) := by
    intro k
    rcases k with _ | _ | _ | k
    · exact measurable_const
    · let g : Bool → Fin 1 → Fin 2 := fun b _ ↦ if b then 1 else 0
      have hg : sameBatchB 1 = g ∘ Prod.fst := by ext ω j; rfl
      rw [hg, sameBatchFiltration_two]
      exact (Measurable.of_discrete).comp (comap_measurable Prod.fst)
    · rw [sameBatchFiltration_add_three]
      exact Measurable.of_discrete
    · exact measurable_const
  have hB_indep : ∀ k ∈ ({1, 2} : Finset ℕ),
      Indep (MeasurableSpace.comap (sameBatchB k) inferInstance)
        (sameBatchFiltration k) twoCoins := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rw [sameBatchFiltration_one]
      exact ProbabilityTheory.indep_bot_right _
    · rw [sameBatchFiltration_two, ProbabilityTheory.Indep_iff]
      rintro t₁ t₂ ⟨S₁, _, rfl⟩ ⟨S₂, _, rfl⟩
      let A : Set Bool := {b : Bool | (fun _ : Fin 1 ↦ if b then (1 : Fin 2) else 0) ∈ S₁}
      have ht1 : sameBatchB 2 ⁻¹' S₁ = {ω : Bool × Bool | ω.1 ∈ Set.univ ∧ ω.2 ∈ A} := by
        ext ω; simp [sameBatchB, A]
      have ht2 : Prod.fst ⁻¹' S₂ = {ω : Bool × Bool | ω.1 ∈ S₂ ∧ ω.2 ∈ Set.univ} := by
        ext ω; simp
      have hinter : sameBatchB 2 ⁻¹' S₁ ∩ Prod.fst ⁻¹' S₂ =
          {ω : Bool × Bool | ω.1 ∈ S₂ ∧ ω.2 ∈ A} := by
        ext ω; simp [sameBatchB, A, and_comm]
      have huniv : Set.indicator (Set.univ : Set Bool) (fun _ ↦ (1 / 2 : ℝ≥0∞)) false +
          Set.indicator (Set.univ : Set Bool) (fun _ ↦ (1 / 2 : ℝ≥0∞)) true = 1 := by
        simp only [Set.indicator_univ]
        rw [one_div, ← two_mul]
        exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      change twoCoins (sameBatchB 2 ⁻¹' S₁ ∩ Prod.fst ⁻¹' S₂) =
        twoCoins (sameBatchB 2 ⁻¹' S₁) * twoCoins (Prod.fst ⁻¹' S₂)
      rw [hinter, ht1, ht2, twoCoins_prod_set, twoCoins_prod_set, twoCoins_prod_set, huniv,
        one_mul, mul_one, mul_comm]
  have hB_unif : ∀ k ∈ ({1, 2} : Finset ℕ),
      ∀ s : Fin 1 → Fin 2,
        twoCoins.real {ω | sameBatchB k ω = s} = ((2 : ℝ) ^ 1)⁻¹ := by
    intro k hk s
    have hs_eq : s = (fun _ ↦ 0) ∨ s = (fun _ ↦ 1) := by
      have h0 : s 0 = 0 ∨ s 0 = 1 := by omega
      rcases h0 with h0 | h0
      · left; exact funext fun j ↦ by rw [Subsingleton.elim j 0]; exact h0
      · right; exact funext fun j ↦ by rw [Subsingleton.elim j 0]; exact h0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rcases hs_eq with rfl | rfl
      · rw [twoCoins_real_set_eq]; simp [sameBatchB, funext_iff]; norm_num
      · rw [twoCoins_real_set_eq]; simp [sameBatchB, funext_iff]; norm_num
    · rcases hs_eq with rfl | rfl
      · rw [twoCoins_real_set_eq]; simp [sameBatchB, funext_iff]; norm_num
      · rw [twoCoins_real_set_eq]; simp [sameBatchB, funext_iff]; norm_num
  have hVFKM : IsVFKM (finiteSumOp sameBatchG) (sublinearTheta 3) (sublinearGamma 3)
      (sublinearEta 3 β) sameBatchFiltration (sameBatchX β) sTilde := by
    refine ⟨stronglyMeasurable_sameBatchX β, ?_, ?_, ?_⟩
    · intro k
      rcases k with _ | _ | k
      · have hs0 : sTilde 0 = fun _ ↦ finiteSumOp sameBatchG 2 := by
          ext ω
          dsimp [sTilde]
          rw [sagaSTilde_zero, exactSOp_zero_of_gamma_zero _ (by simp), sameBatchX_zero]
        rw [hs0]
        exact stronglyMeasurable_const
      · let g : Bool → ℝ := fun b ↦ sTilde 1 (b, false)
        have hs1 : sTilde 1 = g ∘ Prod.fst := by
          ext ω
          have hx0 : sameBatchX β 0 ω = sameBatchX β 0 (ω.1, false) := by
            rw [sameBatchX_zero, sameBatchX_zero]
          have hx1 : sameBatchX β 1 ω = sameBatchX β 1 (ω.1, false) := by
            rw [sameBatchX_one, sameBatchX_one]
          have ht1 : ∀ i, sagaTable sameBatchG (sameBatchX β) sameBatchBSet 1 ω i =
              sagaTable sameBatchG (sameBatchX β) sameBatchBSet 1 (ω.1, false) i := fun i ↦ by
            rw [sameBatchTable_one, sameBatchTable_one]
          have hB1 : sameBatchB 1 ω = sameBatchB 1 (ω.1, false) := rfl
          dsimp [g, sTilde]
          simp only [sagaSTilde_apply, xPrev_apply, xPrev_succ, hx0, hx1, hB1, ht1]
        rw [hs1, sameBatchFiltration_two]
        exact (StronglyMeasurable.of_discrete (f := g)).comp_measurable (comap_measurable Prod.fst)
      · rw [sameBatchFiltration_add_three]
        exact StronglyMeasurable.of_discrete
    · intro ω
      exact sagaSTilde_zero sameBatchG (sublinearGamma 3) (sameBatchX β) sameBatchBSet sameBatchB ω
    · intro k ω
      have hspec := sameBatchState_spec β k ω
      have hs_eq : sTilde k ω =
          ((1 - sublinearGamma 3 k) * ((2 : ℕ) : ℝ)⁻¹) •
              ((sameBatchState β k ω).2.2 0 + (sameBatchState β k ω).2.2 1) +
            sampleBatchAvg (fun i ↦ sameBatchG i (sameBatchX β k ω)) (sameBatchB k ω) -
            sublinearGamma 3 k •
              sampleBatchAvg (fun i ↦ sameBatchG i (sameBatchState β k ω).2.1) (sameBatchB k ω) -
            (1 - sublinearGamma 3 k) •
              sampleBatchAvg (fun i ↦ (sameBatchState β k ω).2.2 i) (sameBatchB k ω) := by
        dsimp [sTilde]
        rw [sagaSTilde_apply, Fin.sum_univ_two, hspec.2, hspec.1]
        simp only [Nat.cast_ofNat, smul_eq_mul]
      change (sameBatchStep β k ω (sameBatchState β k ω)).1 = _
      rw [sameBatchStep]
      dsimp only
      rw [← hspec.1, hs_eq]
      simp only [Nat.cast_ofNat, smul_eq_mul]
      rfl
  let err : Bool × Bool → ℝ := fun ω ↦
    sTilde 2 ω - exactSOp (finiteSumOp sameBatchG) (sublinearGamma 3) (fun m ↦ sameBatchX β m ω) 2
  have herr_sum : ∀ ω₁ : Bool, err (ω₁, false) + err (ω₁, true) = (9 / 25 : ℝ) * β := fun ω₁ ↦ by
    let y : ℝ := sameBatchX β 2 (ω₁, false)
    have hy : sameBatchX β 2 (ω₁, true) = y := (sameBatchX_two_indep_snd β ω₁).symm
    have hB2f : sameBatchBSet (1 + 1) (ω₁, false) = {0} := sameBatchBSet_two_false ω₁
    have hB2t : sameBatchBSet (1 + 1) (ω₁, true) = {1} := sameBatchBSet_two_true ω₁
    have ht_f0 : sagaTable sameBatchG (sameBatchX β) sameBatchBSet 2 (ω₁, false) 0 =
        2 - (6 / 5 : ℝ) * β := by
      simp only [sagaTable_succ, hB2f, Finset.mem_singleton, ↓reduceIte, sameBatchX_one,
        sameBatchG]
    have ht_f1 : sagaTable sameBatchG (sameBatchX β) sameBatchBSet 2 (ω₁, false) 1 = 0 := by
      rw [sagaTable_succ, hB2f]
      simp only [Finset.mem_singleton, one_ne_zero, ↓reduceIte, sameBatchTable_one, sameBatchG]
    have ht_t0 : sagaTable sameBatchG (sameBatchX β) sameBatchBSet 2 (ω₁, true) 0 = 2 := by
      rw [sagaTable_succ, hB2t]
      simp only [Finset.mem_singleton, zero_ne_one, ↓reduceIte, sameBatchTable_one, sameBatchG]
    have ht_t1 : sagaTable sameBatchG (sameBatchX β) sameBatchBSet 2 (ω₁, true) 1 = 0 := by
      simp only [sagaTable_succ, hB2t, Finset.mem_singleton, ↓reduceIte, sameBatchG]
    have hsum_t_f :
        (∑ i : Fin 2, sagaTable sameBatchG (sameBatchX β) sameBatchBSet 2 (ω₁, false) i) =
          2 - (6 / 5 : ℝ) * β := by
      rw [Fin.sum_univ_two, ht_f0, ht_f1, add_zero]
    have hsum_t_t :
        (∑ i : Fin 2, sagaTable sameBatchG (sameBatchX β) sameBatchBSet 2 (ω₁, true) i) =
          2 := by
      rw [Fin.sum_univ_two, ht_t0, ht_t1, add_zero]
    have hs_f : sTilde 2 (ω₁, false) = (3 / 10 : ℝ) * (2 - (6 / 5 : ℝ) * β) +
        y - (2 - (6 / 5 : ℝ) * β) := by
      dsimp [sTilde]
      change sagaSTilde sameBatchG (sublinearGamma 3) (sameBatchX β)
          (sagaTable sameBatchG (sameBatchX β) (fun k ω' ↦ Finset.univ.image (sameBatchB k ω')))
          sameBatchB 2 (ω₁, false) = _
      rw [sagaSTilde_sameBatch_eq]
      change ((1 - sublinearGamma 3 2) * ((2 : ℕ) : ℝ)⁻¹) •
            ∑ i : Fin 2, sagaTable sameBatchG (sameBatchX β) sameBatchBSet 2 (ω₁, false) i +
          sampleBatchAvg (fun i ↦ sameBatchG i (sameBatchX β 2 (ω₁, false)))
            (sameBatchB 2 (ω₁, false)) -
          sampleBatchAvg (fun i ↦ sameBatchG i (sameBatchX β 1 (ω₁, false)))
            (sameBatchB 2 (ω₁, false)) = _
      rw [hsum_t_f, sameBatchB_two_false]
      simp only [sublinearGamma_apply, sampleBatchAvg_fin_one, sameBatchG, sameBatchX_one,
        smul_eq_mul, Nat.cast_ofNat]
      dsimp only [y]
      ring
    have hs_t : sTilde 2 (ω₁, true) = (3 / 5 : ℝ) := by
      dsimp [sTilde]
      change sagaSTilde sameBatchG (sublinearGamma 3) (sameBatchX β)
          (sagaTable sameBatchG (sameBatchX β) (fun k ω' ↦ Finset.univ.image (sameBatchB k ω')))
          sameBatchB 2 (ω₁, true) = _
      rw [sagaSTilde_sameBatch_eq]
      change ((1 - sublinearGamma 3 2) * ((2 : ℕ) : ℝ)⁻¹) •
            ∑ i : Fin 2, sagaTable sameBatchG (sameBatchX β) sameBatchBSet 2 (ω₁, true) i +
          sampleBatchAvg (fun i ↦ sameBatchG i (sameBatchX β 2 (ω₁, true)))
            (sameBatchB 2 (ω₁, true)) -
          sampleBatchAvg (fun i ↦ sameBatchG i (sameBatchX β 1 (ω₁, true)))
            (sameBatchB 2 (ω₁, true)) = _
      rw [hsum_t_t, sameBatchB_two_true]
      simp only [sublinearGamma_apply, sampleBatchAvg_fin_one, sameBatchG, smul_eq_mul,
        Nat.cast_ofNat]
      norm_num
    have hS_f : exactSOp (finiteSumOp sameBatchG) (sublinearGamma 3)
        (fun m ↦ sameBatchX β m (ω₁, false)) 2 =
        (1 / 2 : ℝ) * y - (1 / 5 : ℝ) * (2 - (6 / 5 : ℝ) * β) := by
      rw [exactSOp_apply, xPrev_succ, hSum, hSum, sublinearGamma_apply, sameBatchX_one]
      simp only [smul_eq_mul, Nat.cast_ofNat]
      dsimp only [y]
      ring
    have hS_t : exactSOp (finiteSumOp sameBatchG) (sublinearGamma 3)
        (fun m ↦ sameBatchX β m (ω₁, true)) 2 =
        (1 / 2 : ℝ) * y - (1 / 5 : ℝ) * (2 - (6 / 5 : ℝ) * β) := by
      rw [exactSOp_apply, xPrev_succ, hSum, hSum, sublinearGamma_apply, sameBatchX_one, hy]
      simp only [smul_eq_mul, Nat.cast_ofNat]
      ring
    dsimp [err]
    rw [hs_f, hs_t, hS_f, hS_t]
    ring
  have hint_err : ∫ ω, err ω ∂twoCoins ≠ 0 := by
    rw [integral_twoCoins, smul_eq_mul, add_assoc, herr_sum false, herr_sum true]
    dsimp [β]
    norm_num
  have hnot_unbiased : ¬ (twoCoins[err | sameBatchFiltration 2] =ᵐ[twoCoins] 0) := by
    intro hce
    have hint0 : ∫ ω, err ω ∂twoCoins = 0 := by
      calc ∫ ω, err ω ∂twoCoins
          = ∫ ω, twoCoins[err | sameBatchFiltration 2] ω ∂twoCoins :=
            (integral_condExp (sameBatchFiltration.le 2)).symm
        _ = ∫ ω, (0 : ℝ) ∂twoCoins := integral_congr_ae hce
        _ = 0 := integral_zero _ _
    exact hint_err hint0
  refine ⟨Bool × Bool, inferInstance, twoCoins, sameBatchFiltration, sameBatchG, sameBatchB,
    sameBatchX β, β, hProb, hCoco, hZero, hSqm, by dsimp [β]; norm_num, hβ_lt, hB_meas,
    hB_indep, hB_unif, hVFKM, hnot_unbiased, fun rho theta thetaHat delta hVR ↦ ?_⟩
  exact hnot_unbiased (hVR.unbiased 2 (by norm_num))

/-! ### Discrepancy 2: `co:SAGA_complexity` Batch-Size Bound Exceeds `1 / (4 L)` -/

/-- Concrete parameter witness showing that $1 \le b \le \min\{n, 16 n^{2/3}\}$ does not imply
$\frac{b^3}{2L(b^3 + 64n^2)} \le \frac{1}{4L}$: at $n = 125$, $b = 101$, and any $L > 0$, all
batch-size bounds and the un-capped `betaBarSublinear` admissibility bound hold (with $b < n$ and
$0 < \beta < \mathrm{betaBarSublinear}$), yet $\beta > (4 L)^{-1}$ (exceeding `v4`'s
$\min$-capped $\bar{\beta} \le (4 L)^{-1}$). -/
theorem saga_complexity_beta_gt_inv_four_L {L : ℝ} (hL : 0 < L) :
    ∃ n b : ℕ, 1 ≤ b ∧ b < n ∧
      (b : ℝ) ≤ min (n : ℝ) (16 * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      let β : ℝ := (b : ℝ) ^ 3 / (2 * L * ((b : ℝ) ^ 3 + 64 * (n : ℝ) ^ 2))
      0 < β ∧
        β < betaBarSublinear 3 (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b) L ∧
        (4 * L)⁻¹ < β := by
  refine ⟨125, 101, by norm_num, by norm_num, ?_, ?_⟩
  · have hrpow : (125 : ℝ) ^ ((2 : ℝ) / 3) = 25 := by
      have h125 : (125 : ℝ) = (5 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h125, ← Real.rpow_natCast (5 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    push_cast
    rw [hrpow]
    norm_num
  · dsimp only
    have hβ_pos : 0 < (101 : ℝ) ^ 3 / (2 * L * ((101 : ℝ) ^ 3 + 64 * (125 : ℝ) ^ 2)) := by
      positivity
    have hβ_lt : (101 : ℝ) ^ 3 / (2 * L * ((101 : ℝ) ^ 3 + 64 * (125 : ℝ) ^ 2)) <
        betaBarSublinear 3 (sagaRho 125 101) (sagaTheta 125 101) (sagaThetaHat 125 101) L := by
      rw [betaBarSublinear_def, sagaRho_apply, sagaTheta_apply, sagaThetaHat_apply]
      push_cast
      rw [show (3 : ℝ) + 1 = 4 by norm_num]
      have hden1 : 0 < 2 * L * ((101 : ℝ) ^ 3 + 64 * (125 : ℝ) ^ 2) := by positivity
      have hden2 : 0 < (((101 : ℝ) / (2 * 125) + 4 *
          ((2 * (125 - 101) * (2 * 125 + 101) + 101 ^ 2) / (125 * 101 ^ 2) +
            2 * (125 - 101) * (2 * 125 + 101) / (125 * 101 ^ 2))) * L) := by norm_num [hL]
      rw [div_lt_div_iff₀ hden1 hden2]
      have hnum : (101 : ℝ) ^ 3 * (101 / (2 * 125) + 4 *
          ((2 * (125 - 101) * (2 * 125 + 101) + 101 ^ 2) / (125 * 101 ^ 2) +
            2 * (125 - 101) * (2 * 125 + 101) / (125 * 101 ^ 2))) <
          (101 : ℝ) / (2 * 125) * (2 * ((101 : ℝ) ^ 3 + 64 * (125 : ℝ) ^ 2)) := by
        norm_num
      nlinarith [hnum]
    have hβ_gt : (4 * L)⁻¹ < (101 : ℝ) ^ 3 / (2 * L * ((101 : ℝ) ^ 3 + 64 * (125 : ℝ) ^ 2)) := by
      rw [← one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (2 : ℝ) * (101 : ℝ) ^ 3 > (101 : ℝ) ^ 3 + 64 * (125 : ℝ) ^ 2 by norm_num]
    exact ⟨hβ_pos, hβ_lt, hβ_gt⟩

/-! ### Discrepancy 3: `th:AVFR4SNE_convergence` Without `Δ_0 = 0` (`L1044–1060`) -/

section LinearCounterexample

private def linCounterFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
  twoStepFiltration Bool inferInstance inferInstance le_rfl

private lemma linCounterFiltration_one : linCounterFiltration 1 = ⊥ :=
  twoStepFiltration_one _ _ _ _

private lemma linCounterFiltration_add_two (k : ℕ) :
    linCounterFiltration (k + 2) = (inferInstance : MeasurableSpace Bool) := by
  cases k
  · exact twoStepFiltration_two _ _ _ _
  · exact twoStepFiltration_add_three _ _ _ _ _

private def linCounterG : Fin 1 → ℝ → ℝ := fun _ u ↦ u

private noncomputable def linCounterX (β : ℝ) : ℕ → Bool → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun _ ↦ 0
  | 2 => fun ω ↦ if ω then -β else β
  | k + 3 => fun ω ↦
      linCounterX β (k + 2) ω +
        (1 / 3 : ℝ) * (linCounterX β (k + 2) ω - linCounterX β (k + 1) ω) -
        β * (linCounterX β (k + 2) ω - (1 / 2 : ℝ) * linCounterX β (k + 1) ω)

private lemma linCounterX_zero (β : ℝ) (ω : Bool) : linCounterX β 0 ω = 0 := rfl
private lemma linCounterX_one (β : ℝ) (ω : Bool) : linCounterX β 1 ω = 0 := rfl
private lemma linCounterX_two (β : ℝ) (ω : Bool) :
    linCounterX β 2 ω = if ω then -β else β := rfl
private lemma linCounterX_add_three (β : ℝ) (k : ℕ) (ω : Bool) :
    linCounterX β (k + 3) ω =
      linCounterX β (k + 2) ω +
        (1 / 3 : ℝ) * (linCounterX β (k + 2) ω - linCounterX β (k + 1) ω) -
        β * (linCounterX β (k + 2) ω - (1 / 2 : ℝ) * linCounterX β (k + 1) ω) := rfl

private noncomputable def linCounterSTilde (β : ℝ) : ℕ → Bool → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun ω ↦ if ω then 1 else -1
  | k + 2 => fun ω ↦ linCounterX β (k + 2) ω - (1 / 2 : ℝ) * linCounterX β (k + 1) ω

private lemma linCounterSTilde_zero (β : ℝ) (ω : Bool) : linCounterSTilde β 0 ω = 0 := rfl
private lemma linCounterSTilde_one (β : ℝ) (ω : Bool) :
    linCounterSTilde β 1 ω = if ω then 1 else -1 := rfl
private lemma linCounterSTilde_add_two (β : ℝ) (k : ℕ) (ω : Bool) :
    linCounterSTilde β (k + 2) ω =
      linCounterX β (k + 2) ω - (1 / 2 : ℝ) * linCounterX β (k + 1) ω := rfl

private noncomputable def linCounterDelta : ℕ → Bool → ℝ
  | 0 => fun _ ↦ 2
  | 1 => fun _ ↦ 1
  | _ + 2 => fun _ ↦ 0

private lemma linCounterDelta_zero (ω : Bool) : linCounterDelta 0 ω = 2 := rfl
private lemma linCounterDelta_one (ω : Bool) : linCounterDelta 1 ω = 1 := rfl
private lemma linCounterDelta_add_two (k : ℕ) (ω : Bool) : linCounterDelta (k + 2) ω = 0 := rfl

end LinearCounterexample

/-- Concrete stochastic counterexample showing that the linear MSE bound fails without the initial
variance condition $\Delta_0 = 0$ a.s.: on $E = \mathbb{R}$, $n = 1$, $G_0(u) = u$
($L = \sigma = 1$, $x^\star = x^0 = 0$), and the fair coin over `Bool`, all standing hypotheses hold
(with $\Delta_0 \equiv 2$), yet $\mathbb{E}[\|x^2 - x^\star\|^2] = \beta^2 > 0$. -/
theorem exists_avfr4sne_without_delta_zero_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (n : ℕ) (L σ ρ θ θHat β : ℝ) (G : Fin n → ℝ → ℝ) (xStar x₀ : ℝ)
      (x sTilde : ℕ → Ω → ℝ) (delta : ℕ → Ω → ℝ),
      IsProbabilityMeasure μ ∧ 0 < n ∧
      IsAveragedCocoercive L G ∧
      IsStronglyQuasiMonotoneAt σ (finiteSumOp G) xStar ∧
      2 * ρ < 1 ∧
      0 ≤ nLinConst L σ ρ θ θHat ^ 2 + 12 * ρ * mLinConst L σ ρ θ θHat ∧
      0 < β ∧ β < betaBarLinear L σ ρ θ θHat ∧
      IsVFKM (finiteSumOp G) (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ β)
        ℱ x sTilde ∧
      IsVarianceReducedEstimator G (fun _ ↦ (1 / 2 : ℝ)) ℱ μ x sTilde ρ θ θHat delta ∧
      (∀ ω, x 0 ω = x₀) ∧
      4 * (1 + 2 * L ^ 2 * β ^ 2) * (1 - omegaLinConst β σ) ^ 2 * ‖x₀ - xStar‖ ^ 2 <
        ∫ ω, ‖x 2 ω - xStar‖ ^ 2 ∂μ := by
  let β : ℝ := betaBarLinear 1 1 (1 / 4) 1 0 / 2
  have hProb : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  have hCoco : IsAveragedCocoercive 1 linCounterG := by
    refine IsAveragedCocoercive.of_isCocoercive zero_lt_one fun i x y ↦ ?_
    simp only [linCounterG, inv_one, one_mul, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
      sq_abs, le_refl]
  have hSum : ∀ u : ℝ, finiteSumOp linCounterG u = u := fun u ↦ by
    rw [finiteSumOp_apply, Fin.sum_univ_one]
    simp [linCounterG]
  have hSqm : IsStronglyQuasiMonotoneAt 1 (finiteSumOp linCounterG) 0 := by
    rw [isStronglyQuasiMonotoneAt_iff]
    refine ⟨zero_lt_one, ?_, fun x ↦ ?_⟩
    · rw [mem_zeroSet_finiteSumOp_iff, hSum]
    · rw [hSum, sub_zero, one_mul, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hdisc :
      0 ≤ nLinConst 1 1 (1 / 4) 1 0 ^ 2 + 12 * (1 / 4) * mLinConst 1 1 (1 / 4) 1 0 := by
    rw [nLinConst_def, mLinConst_def, gammaLinConst_def, kappaConst_def]
    norm_num
  have hβ_bar_pos : 0 < betaBarLinear 1 1 (1 / 4) 1 0 :=
    betaBarLinear_pos zero_lt_one zero_lt_one (by norm_num) (by norm_num) zero_le_one le_rfl
  have hβ_pos : 0 < β := half_pos hβ_bar_pos
  have hβ_lt : β < betaBarLinear 1 1 (1 / 4) 1 0 := half_lt_self hβ_bar_pos
  have hVFKM : IsVFKM (finiteSumOp linCounterG) (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ β) linCounterFiltration (linCounterX β) (linCounterSTilde β) := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun ω ↦ ?_, fun k ω ↦ ?_⟩
    · rcases k with _ | _ | k
      · rw [show linCounterX β 0 = fun _ ↦ (0 : ℝ) from funext (linCounterX_zero β)]
        exact stronglyMeasurable_const
      · rw [show linCounterX β 1 = fun _ ↦ (0 : ℝ) from funext (linCounterX_one β)]
        exact stronglyMeasurable_const
      · rw [linCounterFiltration_add_two]
        exact StronglyMeasurable.of_discrete
    · rcases k with _ | k
      · rw [show linCounterSTilde β 0 = fun _ ↦ (0 : ℝ) from funext (linCounterSTilde_zero β)]
        exact stronglyMeasurable_const
      · rw [linCounterFiltration_add_two]
        exact StronglyMeasurable.of_discrete
    · rw [linCounterSTilde_zero, exactSOp_zero, hSum, linCounterX_zero, smul_zero]
    · rcases k with _ | _ | k
      · rw [linCounterX_one, xPrev_zero, linCounterX_zero, linCounterSTilde_zero]
        simp only [sub_self, smul_zero, add_zero]
      · rw [linCounterX_two, linCounterX_one, xPrev_succ, linCounterX_zero, linCounterSTilde_one]
        cases ω <;> simp only [↓reduceIte, Bool.false_eq_true, sub_zero, smul_eq_mul, mul_zero,
          add_zero, mul_one, mul_neg, sub_neg_eq_add, zero_add, zero_sub]
      · rw [linCounterX_add_three, xPrev_succ, linCounterSTilde_add_two]
        simp only [smul_eq_mul]
  have hVR : IsVarianceReducedEstimator linCounterG (fun _ ↦ (1 / 2 : ℝ))
      linCounterFiltration fairCoin (linCounterX β) (linCounterSTilde β) (1 / 4) 1 0
      linCounterDelta := by
    refine
      { rho_pos := by norm_num
        rho_le_one := by norm_num
        theta_pos := zero_lt_one
        thetaHat_nonneg := le_rfl
        gamma_ne_one := fun _ ↦ by norm_num
        adapted_x := hVFKM.adapted_x
        adapted_sTilde := hVFKM.adapted_sTilde
        adapted_delta := fun k ↦ by
          rcases k with _ | _ | k
          · rw [show linCounterDelta 0 = fun _ ↦ (2 : ℝ) from funext linCounterDelta_zero]
            exact stronglyMeasurable_const
          · rw [show linCounterDelta 1 = fun _ ↦ (1 : ℝ) from funext linCounterDelta_one]
            exact stronglyMeasurable_const
          · rw [show linCounterDelta (k + 2) = fun _ ↦ (0 : ℝ) from
              funext (linCounterDelta_add_two k)]
            exact stronglyMeasurable_const
        nonneg_delta := fun k ↦ Filter.Eventually.of_forall fun ω ↦ by
          rcases k with _ | _ | k
          · rw [linCounterDelta_zero]; norm_num
          · rw [linCounterDelta_one]; norm_num
          · simp only [Pi.zero_apply]; rw [linCounterDelta_add_two]
        memLp_x := fun k ↦ (memLp_and_integrable_bool (linCounterX β k)).1
        memLp_sTilde := fun k ↦ (memLp_and_integrable_bool (linCounterSTilde β k)).1
        integrable_delta := fun k ↦ (memLp_and_integrable_bool (linCounterDelta k)).2
        unbiased := fun k hk ↦ ?_
        var_le := fun k hk ↦ ?_
        rec_le := fun k hk ↦ ?_ }
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rcases m with _ | m
      · have herr : (fun ω ↦ linCounterSTilde β 1 ω -
            exactSOp (finiteSumOp linCounterG) (fun _ ↦ (1 / 2 : ℝ))
              (fun j ↦ linCounterX β j ω) 1) = fun ω ↦ if ω then (1 : ℝ) else -1 := by
          ext ω
          rw [linCounterSTilde_one, exactSOp_apply, xPrev_succ, hSum, hSum, linCounterX_one,
            linCounterX_zero, smul_zero, sub_zero, sub_zero]
        rw [herr, linCounterFiltration_one, condExp_bot]
        refine Filter.Eventually.of_forall fun _ ↦ ?_
        rw [integral_fairCoin]
        norm_num
      · have herr : (fun ω ↦ linCounterSTilde β (m + 2) ω -
            exactSOp (finiteSumOp linCounterG) (fun _ ↦ (1 / 2 : ℝ))
              (fun j ↦ linCounterX β j ω) (m + 2)) = 0 := by
          ext ω
          rw [linCounterSTilde_add_two, exactSOp_apply, xPrev_succ, hSum, hSum, smul_eq_mul,
            sub_self, Pi.zero_apply]
        rw [herr, condExp_zero]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rcases m with _ | m
      · have hsq : (fun ω ↦ ‖linCounterSTilde β 1 ω -
            exactSOp (finiteSumOp linCounterG) (fun _ ↦ (1 / 2 : ℝ))
              (fun j ↦ linCounterX β j ω) 1‖ ^ 2) = linCounterDelta 1 := by
          ext ω
          rw [linCounterSTilde_one, exactSOp_apply, xPrev_succ, hSum, hSum, linCounterX_one,
            linCounterX_zero, smul_zero, sub_zero, sub_zero, linCounterDelta_one,
            Real.norm_eq_abs, sq_abs]
          cases ω <;> norm_num
        rw [hsq]
      · have hsq : (fun ω ↦ ‖linCounterSTilde β (m + 2) ω -
            exactSOp (finiteSumOp linCounterG) (fun _ ↦ (1 / 2 : ℝ))
              (fun j ↦ linCounterX β j ω) (m + 2)‖ ^ 2) = linCounterDelta (m + 2) := by
          ext ω
          rw [linCounterSTilde_add_two, exactSOp_apply, xPrev_succ, hSum, hSum, smul_eq_mul,
            sub_self, norm_zero, zero_pow two_ne_zero, linCounterDelta_add_two]
        rw [hsq]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rcases m with _ | m
      · have h1 : linCounterDelta 1 = fun _ ↦ (1 : ℝ) := funext linCounterDelta_one
        rw [h1, condExp_const (linCounterFiltration.le 1)]
        refine Filter.Eventually.of_forall fun ω ↦ ?_
        have hU : 0 ≤ stepDiffAvgSq linCounterG (fun j ↦ linCounterX β j ω) 1 :=
          stepDiffAvgSq_nonneg _ _ _
        simp only [Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel, zero_div, zero_mul, add_zero]
        rw [linCounterDelta_zero]
        nlinarith [hU]
      · have h0 : linCounterDelta (m + 2) = 0 := funext (linCounterDelta_add_two m)
        rw [h0, condExp_zero]
        refine Filter.Eventually.of_forall fun ω ↦ ?_
        have hU1 := stepDiffAvgSq_nonneg linCounterG (fun j ↦ linCounterX β j ω) (m + 2)
        have hU0 := stepDiffAvgSq_nonneg linCounterG (fun j ↦ linCounterX β j ω) (m + 1)
        have hD : 0 ≤ linCounterDelta (m + 1) ω := by
          rcases m with _ | m
          · rw [linCounterDelta_one]; norm_num
          · rw [linCounterDelta_add_two]
        simp only [Pi.smul_apply, Pi.zero_apply, smul_zero, Nat.add_sub_cancel]
        positivity
  have hint_x2 : ∫ ω, ‖linCounterX β 2 ω - 0‖ ^ 2 ∂fairCoin = β ^ 2 := by
    rw [integral_fairCoin, linCounterX_two, linCounterX_two]
    simp only [↓reduceIte, Bool.false_eq_true, sub_zero, norm_neg, Real.norm_eq_abs, sq_abs,
      smul_eq_mul]
    ring
  refine ⟨Bool, inferInstance, fairCoin, linCounterFiltration, 1, 1, 1, 1 / 4, 1, 0, β,
    linCounterG, 0, 0, linCounterX β, linCounterSTilde β, linCounterDelta, hProb, Nat.one_pos,
    hCoco, hSqm, by norm_num, hdisc, hβ_pos, hβ_lt, hVFKM, hVR, fun _ ↦ rfl, ?_⟩
  rw [hint_x2, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
  exact sq_pos_of_pos hβ_pos

/-! ### Discrepancy 4: Abstract Variance-Reduced Transfer in `(VRKM4NI)` (`L1210`) -/

section BFSCounterexample

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def bfsCounterG : Fin 1 → E2 → E2 :=
  fun _ u ↦ WithLp.toLp 2 ![u 0, -(17 / 40 : ℝ)]

private def bfsCounterT : E2 → Set E2 :=
  MonotoneOperator.opInv (MonotoneOperator.ofFun (MonotoneOperator.planarSpiralOp 0 (-4)))

private noncomputable def bfsCounterJ : E2 → E2 :=
  MonotoneOperator.resolvent bfsCounterT 1

private noncomputable def bfsCounterGbfs : Fin 1 → E2 → E2 :=
  fun i ↦ MonotoneOperator.bfsOp (bfsCounterG i) bfsCounterJ 1

private noncomputable def bfsCounterX : ℕ → Bool → E2
  | 0 => fun _ ↦ 0
  | 1 => fun _ ↦ WithLp.toLp 2 ![0, 17 / 400]
  | 2 => fun ω ↦
      bfsCounterX 1 ω + sublinearTheta 3 1 • (bfsCounterX 1 ω - bfsCounterX 0 ω) -
        sublinearEta 3 (1 / 12) 1 •
          (finiteSumOp bfsCounterGbfs (bfsCounterX 1 ω) -
            sublinearGamma 3 1 • finiteSumOp bfsCounterGbfs (bfsCounterX 0 ω) +
            (if ω then (1 : ℝ) else -1) • WithLp.toLp 2 ![1 / 800, 0])
  | k + 3 => fun ω ↦
      bfsCounterX (k + 2) ω +
        sublinearTheta 3 (k + 2) • (bfsCounterX (k + 2) ω - bfsCounterX (k + 1) ω) -
        sublinearEta 3 (1 / 12) (k + 2) •
          (finiteSumOp bfsCounterGbfs (bfsCounterX (k + 2) ω) -
            sublinearGamma 3 (k + 2) • finiteSumOp bfsCounterGbfs (bfsCounterX (k + 1) ω))

private lemma bfsCounterX_zero (ω : Bool) : bfsCounterX 0 ω = 0 := rfl
private lemma bfsCounterX_one (ω : Bool) :
    bfsCounterX 1 ω = WithLp.toLp 2 ![0, 17 / 400] := rfl
private lemma bfsCounterX_two (ω : Bool) :
    bfsCounterX 2 ω =
      bfsCounterX 1 ω + sublinearTheta 3 1 • (bfsCounterX 1 ω - bfsCounterX 0 ω) -
        sublinearEta 3 (1 / 12) 1 •
          (finiteSumOp bfsCounterGbfs (bfsCounterX 1 ω) -
            sublinearGamma 3 1 • finiteSumOp bfsCounterGbfs (bfsCounterX 0 ω) +
            (if ω then (1 : ℝ) else -1) • WithLp.toLp 2 ![1 / 800, 0]) := rfl
private lemma bfsCounterX_add_three (k : ℕ) (ω : Bool) :
    bfsCounterX (k + 3) ω =
      bfsCounterX (k + 2) ω +
        sublinearTheta 3 (k + 2) • (bfsCounterX (k + 2) ω - bfsCounterX (k + 1) ω) -
        sublinearEta 3 (1 / 12) (k + 2) •
          (finiteSumOp bfsCounterGbfs (bfsCounterX (k + 2) ω) -
            sublinearGamma 3 (k + 2) • finiteSumOp bfsCounterGbfs (bfsCounterX (k + 1) ω)) := rfl

private noncomputable def bfsCounterU (k : ℕ) (ω : Bool) : E2 :=
  bfsCounterJ (bfsCounterX k ω)

private noncomputable def bfsCounterSTildeU : ℕ → Bool → E2
  | 0 => fun ω ↦ exactSOp (finiteSumOp bfsCounterG) (sublinearGamma 3)
      (fun m ↦ bfsCounterU m ω) 0
  | 1 => fun ω ↦ exactSOp (finiteSumOp bfsCounterG) (sublinearGamma 3)
      (fun m ↦ bfsCounterU m ω) 1 +
      (if ω then (1 : ℝ) else -1) • WithLp.toLp 2 ![1 / 800, 0]
  | k + 2 => fun ω ↦ exactSOp (finiteSumOp bfsCounterG) (sublinearGamma 3)
      (fun m ↦ bfsCounterU m ω) (k + 2)

private lemma bfsCounterSTildeU_zero (ω : Bool) :
    bfsCounterSTildeU 0 ω =
      exactSOp (finiteSumOp bfsCounterG) (sublinearGamma 3) (fun m ↦ bfsCounterU m ω) 0 := rfl

private lemma bfsCounterSTildeU_one (ω : Bool) :
    bfsCounterSTildeU 1 ω =
      exactSOp (finiteSumOp bfsCounterG) (sublinearGamma 3) (fun m ↦ bfsCounterU m ω) 1 +
        (if ω then (1 : ℝ) else -1) • WithLp.toLp 2 ![1 / 800, 0] := rfl

private lemma bfsCounterSTildeU_add_two (k : ℕ) (ω : Bool) :
    bfsCounterSTildeU (k + 2) ω =
      exactSOp (finiteSumOp bfsCounterG) (sublinearGamma 3)
        (fun m ↦ bfsCounterU m ω) (k + 2) := rfl

private noncomputable def bfsCounterSTildeBFS (k : ℕ) (ω : Bool) : E2 :=
  bfsCounterSTildeU k ω + (1 : ℝ)⁻¹ • (bfsCounterX k ω - bfsCounterU k ω) -
    sublinearGamma 3 k • ((1 : ℝ)⁻¹ • (xPrev bfsCounterX k ω - xPrev bfsCounterU k ω))

private noncomputable def bfsCounterDeltaU : ℕ → Bool → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun _ ↦ 1 / 640000
  | _ + 2 => fun _ ↦ 0

private lemma bfsCounterDeltaU_zero (ω : Bool) : bfsCounterDeltaU 0 ω = 0 := rfl
private lemma bfsCounterDeltaU_one (ω : Bool) : bfsCounterDeltaU 1 ω = 1 / 640000 := rfl
private lemma bfsCounterDeltaU_add_two (k : ℕ) (ω : Bool) : bfsCounterDeltaU (k + 2) ω = 0 := rfl

private lemma norm_sq_e2 (z : E2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [sq]

private lemma bfsCounterT_max : MonotoneOperator.IsMaximalCohypomonotone (0 : ℝ) bfsCounterT := by
  dsimp only [bfsCounterT]
  simpa only [neg_zero] using
    MonotoneOperator.isMaximalCohypomonotone_opInv_planarSpiralOp 0 (-4)

private lemma bfsCounterJ_zero : bfsCounterJ 0 = 0 := by
  symm
  dsimp only [bfsCounterJ]
  rw [bfsCounterT_max.eq_resolvent_iff (by norm_num : (0 : ℝ) < 1)]
  refine ⟨0, ?_, by simp⟩
  dsimp only [bfsCounterT]
  rw [MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_ofFun_iff]
  exact (MonotoneOperator.planarSpiralOp_zero 0 (-4)).symm

private lemma bfsCounterJ_x1 :
    bfsCounterJ (WithLp.toLp 2 ![0, 17 / 400]) = WithLp.toLp 2 ![1 / 100, 1 / 25] := by
  symm
  dsimp only [bfsCounterJ]
  rw [bfsCounterT_max.eq_resolvent_iff (by norm_num : (0 : ℝ) < 1)]
  refine ⟨WithLp.toLp 2 ![-(1 / 100), 1 / 400], ?_, ?_⟩
  · dsimp only [bfsCounterT]
    rw [MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_ofFun_iff]
    ext i; fin_cases i <;> simp <;> norm_num
  · ext i
    fin_cases i
    · simp
    · simp; norm_num

private lemma bfsCounter_err_eq (k : ℕ) (ω : Bool) :
    bfsCounterSTildeBFS k ω -
        exactSOp (finiteSumOp bfsCounterGbfs) (sublinearGamma 3) (fun m ↦ bfsCounterX m ω) k =
      bfsCounterSTildeU k ω -
        exactSOp (finiteSumOp bfsCounterG) (sublinearGamma 3) (fun m ↦ bfsCounterU m ω) k := by
  have hsumG : ∀ z : E2, finiteSumOp bfsCounterG z = bfsCounterG 0 z := fun z ↦ by
    rw [finiteSumOp_apply, Fin.sum_univ_one]
    simp
  have hsumB : ∀ z : E2, finiteSumOp bfsCounterGbfs z = bfsCounterGbfs 0 z := fun z ↦ by
    rw [finiteSumOp_apply, Fin.sum_univ_one]
    simp
  have hxpU : xPrev (fun m ↦ bfsCounterU m ω) k =
      bfsCounterJ (xPrev (fun m ↦ bfsCounterX m ω) k) := by
    cases k with
    | zero => simp only [xPrev_zero, bfsCounterU]
    | succ m => simp only [xPrev_succ, bfsCounterU]
  have hxpU' : xPrev bfsCounterU k ω = xPrev (fun m ↦ bfsCounterU m ω) k := xPrev_apply _ _ _
  have hxpX' : xPrev bfsCounterX k ω = xPrev (fun m ↦ bfsCounterX m ω) k := xPrev_apply _ _ _
  rw [bfsCounterSTildeBFS, exactSOp_apply, exactSOp_apply]
  simp_rw [hsumB, hsumG, bfsCounterGbfs, MonotoneOperator.bfsOp_apply]
  rw [← bfsCounterU, hxpU', hxpX', hxpU, inv_one, one_smul, smul_add, smul_sub]
  abel

end BFSCounterexample

/-- Explicit planar Backward-Forward Splitting counterexample (`EuclideanSpace ℝ (Fin 2)`, $n = 1$,
$L_g = 1$, $\nu = 0$, $\lambda = 1$, $L_{\mathrm{BFS}} = 4/3$) satisfying all hypotheses of
backward-forward variance-reduced splitting and its convergence analysis, in which
$\widetilde{S}_u^k$ is a valid `IsVarianceReducedEstimator` for $(G, u)$ with
$(\rho, \Theta, \hat{\Theta}) = (1/2, 1/32, 0)$ (with $\rho \in (0, 1)$), $\Delta_0^u = 0$, and
$0 < \beta < \min\{\mathrm{betaBarSublinear},\, \frac{1}{4 L_{\mathrm{BFS}}}\}$, yet the transferred
estimator $\widetilde{\mathcal{S}}_\lambda^k$ fails to satisfy `IsVarianceReducedEstimator` for
$(\mathcal{G}_\lambda, x)$ with the same $(\rho, \Theta, \hat{\Theta})$ and $\Delta_0 = 0$. -/
theorem exists_bfs_abstract_vr_transfer_failure :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (Lg ν lam Lbfs ρ θ θHat β : ℝ)
      (G : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (uStar : EuclideanSpace ℝ (Fin 2))
      (x u sTildeU sTildeBFS : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (deltaU : ℕ → Ω → ℝ),
      let J := MonotoneOperator.resolvent T lam
      let Gbfs : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun i ↦ MonotoneOperator.bfsOp (G i) J lam
      IsProbabilityMeasure μ ∧
      0 < Lg ∧ 0 ≤ ν ∧ Lg * ν < 1 ∧ 2 * ν ≤ lam ∧
      lam < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg ∧
      Lbfs = (MonotoneOperator.bfsCocoercivityConst Lg ν lam)⁻¹ ∧
      MonotoneOperator.IsMaximalCohypomonotone ν T ∧
      (∀ i : Fin 1, IsCocoercive Lg⁻¹ (G i)) ∧
      uStar ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun (finiteSumOp G)) T) ∧
      IsAveragedCocoercive Lbfs Gbfs ∧
      ρ < 1 ∧
      0 < β ∧ β < betaBarSublinear 3 ρ θ θHat Lbfs ∧ β < 1 / ((3 + 1) * Lbfs) ∧
      (∀ k ω, u k ω = J (x k ω)) ∧
      (∀ k ω, sTildeBFS k ω = sTildeU k ω + lam⁻¹ • (x k ω - u k ω) -
        sublinearGamma 3 k • (lam⁻¹ • (xPrev x k ω - xPrev u k ω))) ∧
      IsVFKM (finiteSumOp Gbfs) (sublinearTheta 3) (sublinearGamma 3) (sublinearEta 3 β)
        ℱ x sTildeBFS ∧
      IsVarianceReducedEstimator G (sublinearGamma 3) ℱ μ u sTildeU ρ θ θHat deltaU ∧
      deltaU 0 =ᵐ[μ] 0 ∧
      ¬ ∃ deltaBFS : ℕ → Ω → ℝ,
        IsVarianceReducedEstimator Gbfs (sublinearGamma 3) ℱ μ x sTildeBFS ρ θ θHat deltaBFS ∧
        deltaBFS 0 =ᵐ[μ] 0 := by
  have hProb : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  let _ : IsProbabilityMeasure fairCoin := hProb
  have hG_coc : ∀ i : Fin 1, IsCocoercive (1 : ℝ)⁻¹ (bfsCounterG i) := by
    intro i x y
    fin_cases i
    simp only [inv_one, one_mul, bfsCounterG, norm_sq_e2, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial]
    ring_nf
    exact le_rfl
  have hsumG : ∀ z : E2, finiteSumOp bfsCounterG z = bfsCounterG 0 z := fun z ↦ by
    rw [finiteSumOp_apply, Fin.sum_univ_one]
    simp
  have hsumB : ∀ z : E2, finiteSumOp bfsCounterGbfs z = bfsCounterGbfs 0 z := fun z ↦ by
    rw [finiteSumOp_apply, Fin.sum_univ_one]
    simp
  let uStar : E2 := WithLp.toLp 2 ![17 / 10, 34 / 5]
  have huStar : uStar ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun (finiteSumOp bfsCounterG)) bfsCounterT) := by
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    refine ⟨finiteSumOp bfsCounterG uStar, rfl, -finiteSumOp bfsCounterG uStar, ?_,
      add_neg_cancel _⟩
    dsimp only [bfsCounterT]
    rw [MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_ofFun_iff, hsumG]
    ext i; fin_cases i <;> simp [bfsCounterG, uStar] <;> norm_num
  have hLbfs_eq : (4 / 3 : ℝ) = (MonotoneOperator.bfsCocoercivityConst 1 0 1)⁻¹ := by
    rw [MonotoneOperator.bfsCocoercivityConst_inv_eq]
    norm_num
  have hGbfs_coc : IsAveragedCocoercive (4 / 3 : ℝ) bfsCounterGbfs := by
    refine IsAveragedCocoercive.of_isCocoercive (by norm_num) fun i ↦ ?_
    fin_cases i
    rw [hLbfs_eq, inv_inv]
    exact bfsCounterT_max.isCocoercive_bfsOp_resolvent (hG_coc 0) zero_lt_one (by norm_num)
      zero_lt_one one_ne_zero
  have hβ_lt : (1 / 12 : ℝ) < betaBarSublinear 3 (1 / 2) (1 / 32) 0 (4 / 3) := by
    rw [betaBarSublinear_def]
    norm_num
  have hVFKM : IsVFKM (finiteSumOp bfsCounterGbfs) (sublinearTheta 3) (sublinearGamma 3)
      (sublinearEta 3 (1 / 12)) linCounterFiltration bfsCounterX bfsCounterSTildeBFS := by
    have hs0_val : ∀ ω, bfsCounterSTildeBFS 0 ω = finiteSumOp bfsCounterGbfs 0 := fun ω ↦ by
      have h0 := bfsCounter_err_eq 0 ω
      have hu0 : bfsCounterSTildeU 0 ω - exactSOp (finiteSumOp bfsCounterG)
          (sublinearGamma 3) (fun m ↦ bfsCounterU m ω) 0 = 0 := by
        rw [bfsCounterSTildeU_zero, sub_self]
      rw [hu0, sub_eq_zero] at h0
      rw [h0, exactSOp_zero_of_gamma_zero _ (by simp), bfsCounterX_zero]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun ω ↦ ?_, fun k ω ↦ ?_⟩
    · rcases k with _ | _ | k
      · rw [show bfsCounterX 0 = fun _ ↦ (0 : E2) from funext bfsCounterX_zero]
        exact stronglyMeasurable_const
      · rw [show bfsCounterX 1 = fun _ ↦ WithLp.toLp 2 ![0, 17 / 400] from
          funext bfsCounterX_one]
        exact stronglyMeasurable_const
      · rw [linCounterFiltration_add_two]
        exact StronglyMeasurable.of_discrete
    · rcases k with _ | k
      · rw [show bfsCounterSTildeBFS 0 = fun _ ↦ finiteSumOp bfsCounterGbfs 0 from
          funext hs0_val]
        exact stronglyMeasurable_const
      · rw [linCounterFiltration_add_two]
        exact StronglyMeasurable.of_discrete
    · rw [hs0_val ω, exactSOp_zero_of_gamma_zero _ (by simp), bfsCounterX_zero]
    · rcases k with _ | _ | k
      · rw [bfsCounterX_one, bfsCounterX_zero, xPrev_zero, hs0_val ω, hsumB]
        simp only [sub_self, smul_zero, add_zero, zero_sub, sublinearEta_apply, Nat.cast_zero,
          bfsCounterGbfs, MonotoneOperator.bfsOp_apply, bfsCounterJ_zero, inv_one]
        ext i; fin_cases i
        · simp [bfsCounterG]
        · simp [bfsCounterG]; norm_num
      · have h1 := bfsCounter_err_eq 1 ω
        have hu1 : bfsCounterSTildeU 1 ω -
            exactSOp (finiteSumOp bfsCounterG) (sublinearGamma 3) (fun m ↦ bfsCounterU m ω) 1 =
            (if ω then (1 : ℝ) else -1) • WithLp.toLp 2 ![1 / 800, 0] := by
          rw [bfsCounterSTildeU_one, add_sub_cancel_left]
        rw [hu1, sub_eq_iff_eq_add, add_comm] at h1
        rw [bfsCounterX_two, h1, exactSOp_apply, xPrev_apply, xPrev_succ]
      · have h2 := bfsCounter_err_eq (k + 2) ω
        have hu2 : bfsCounterSTildeU (k + 2) ω -
            exactSOp (finiteSumOp bfsCounterG) (sublinearGamma 3)
              (fun m ↦ bfsCounterU m ω) (k + 2) = 0 := by
          rw [bfsCounterSTildeU_add_two, sub_self]
        rw [hu2, sub_eq_zero] at h2
        rw [bfsCounterX_add_three, h2, exactSOp_apply, xPrev_apply, xPrev_succ]
  have hU1_eq : ∀ ω, stepDiffAvgSq bfsCounterG (fun m ↦ bfsCounterU m ω) 1 = 1 / 10000 := fun ω ↦ by
    rw [stepDiffAvgSq_apply, Fin.sum_univ_one, xPrev_succ]
    simp only [bfsCounterU, bfsCounterX_zero, bfsCounterX_one, bfsCounterJ_zero, bfsCounterJ_x1,
      Nat.cast_one, inv_one, one_mul, bfsCounterG, norm_sq_e2, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hB1_eq : ∀ ω,
      stepDiffAvgSq bfsCounterGbfs (fun m ↦ bfsCounterX m ω) 1 = 1 / 160000 := fun ω ↦ by
    rw [stepDiffAvgSq_apply, Fin.sum_univ_one, xPrev_succ]
    simp only [bfsCounterGbfs, MonotoneOperator.bfsOp_apply, bfsCounterX_zero, bfsCounterX_one,
      bfsCounterJ_zero, bfsCounterJ_x1, Nat.cast_one, inv_one, one_mul, one_smul, sub_zero,
      add_zero, bfsCounterG, norm_sq_e2, PiLp.sub_apply, PiLp.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hVRU : IsVarianceReducedEstimator bfsCounterG (sublinearGamma 3) linCounterFiltration
      fairCoin bfsCounterU bfsCounterSTildeU (1 / 2) (1 / 32) 0 bfsCounterDeltaU := by
    refine
      { rho_pos := by norm_num
        rho_le_one := by norm_num
        theta_pos := by norm_num
        thetaHat_nonneg := le_rfl
        gamma_ne_one := fun k ↦ sublinearGamma_ne_one (by norm_num) k
        adapted_x := fun k ↦ by
          rcases k with _ | _ | k
          · rw [show bfsCounterU 0 = fun _ ↦ (0 : E2) from
              funext fun ω ↦ by rw [bfsCounterU, bfsCounterX_zero, bfsCounterJ_zero]]
            exact stronglyMeasurable_const
          · rw [show bfsCounterU 1 = fun _ ↦ WithLp.toLp 2 ![1 / 100, 1 / 25] from
              funext fun ω ↦ by rw [bfsCounterU, bfsCounterX_one, bfsCounterJ_x1]]
            exact stronglyMeasurable_const
          · rw [linCounterFiltration_add_two]
            exact StronglyMeasurable.of_discrete
        adapted_sTilde := fun k ↦ by
          rcases k with _ | k
          · rw [show bfsCounterSTildeU 0 = fun _ ↦ finiteSumOp bfsCounterG 0 from
              funext fun ω ↦ by
                rw [bfsCounterSTildeU_zero, exactSOp_zero_of_gamma_zero _ (by simp),
                  bfsCounterU, bfsCounterX_zero, bfsCounterJ_zero]]
            exact stronglyMeasurable_const
          · rw [linCounterFiltration_add_two]
            exact StronglyMeasurable.of_discrete
        adapted_delta := fun k ↦ by
          rcases k with _ | _ | k
          · rw [show bfsCounterDeltaU 0 = fun _ ↦ (0 : ℝ) from funext bfsCounterDeltaU_zero]
            exact stronglyMeasurable_const
          · rw [show bfsCounterDeltaU 1 = fun _ ↦ (1 / 640000 : ℝ) from
              funext bfsCounterDeltaU_one]
            exact stronglyMeasurable_const
          · rw [show bfsCounterDeltaU (k + 2) = fun _ ↦ (0 : ℝ) from
              funext (bfsCounterDeltaU_add_two k)]
            exact stronglyMeasurable_const
        nonneg_delta := fun k ↦ Filter.Eventually.of_forall fun ω ↦ by
          rcases k with _ | _ | k
          · simp only [Pi.zero_apply]; rw [bfsCounterDeltaU_zero]
          · rw [bfsCounterDeltaU_one]; norm_num
          · simp only [Pi.zero_apply]; rw [bfsCounterDeltaU_add_two]
        memLp_x := fun k ↦ (memLp_and_integrable_bool (bfsCounterU k)).1
        memLp_sTilde := fun k ↦ (memLp_and_integrable_bool (bfsCounterSTildeU k)).1
        integrable_delta := fun k ↦ (memLp_and_integrable_bool (bfsCounterDeltaU k)).2
        unbiased := fun k hk ↦ ?_
        var_le := fun k hk ↦ ?_
        rec_le := fun k hk ↦ ?_ }
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rcases m with _ | m
      · have herr : (fun ω ↦ bfsCounterSTildeU 1 ω -
            exactSOp (finiteSumOp bfsCounterG) (sublinearGamma 3)
              (fun j ↦ bfsCounterU j ω) 1) =
            fun ω ↦ (if ω then (1 : ℝ) else -1) • WithLp.toLp 2 ![1 / 800, 0] := by
          ext ω; rw [bfsCounterSTildeU_one, add_sub_cancel_left]
        rw [herr, linCounterFiltration_one, condExp_bot]
        refine Filter.Eventually.of_forall fun _ ↦ ?_
        rw [integral_fairCoin]
        simp
      · have herr : (fun ω ↦ bfsCounterSTildeU (m + 2) ω -
            exactSOp (finiteSumOp bfsCounterG) (sublinearGamma 3)
              (fun j ↦ bfsCounterU j ω) (m + 2)) = 0 := by
          ext ω; rw [bfsCounterSTildeU_add_two, sub_self, Pi.zero_apply]
        rw [herr, condExp_zero]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rcases m with _ | m
      · have hsq : (fun ω ↦ ‖bfsCounterSTildeU 1 ω -
            exactSOp (finiteSumOp bfsCounterG) (sublinearGamma 3)
              (fun j ↦ bfsCounterU j ω) 1‖ ^ 2) = bfsCounterDeltaU 1 := by
          ext ω
          rw [bfsCounterSTildeU_one, add_sub_cancel_left, bfsCounterDeltaU_one]
          simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_e2,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          cases ω <;> norm_num
        rw [hsq]
      · have hsq : (fun ω ↦ ‖bfsCounterSTildeU (m + 2) ω -
            exactSOp (finiteSumOp bfsCounterG) (sublinearGamma 3)
              (fun j ↦ bfsCounterU j ω) (m + 2)‖ ^ 2) = bfsCounterDeltaU (m + 2) := by
          ext ω
          rw [bfsCounterSTildeU_add_two, sub_self, norm_zero, zero_pow two_ne_zero,
            bfsCounterDeltaU_add_two]
        rw [hsq]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rcases m with _ | m
      · have h1 : bfsCounterDeltaU 1 = fun _ ↦ (1 / 640000 : ℝ) := funext bfsCounterDeltaU_one
        rw [h1, condExp_const (linCounterFiltration.le 1)]
        refine Filter.Eventually.of_forall fun ω ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, Nat.sub_self, stepDiffAvgSq_zero, mul_zero,
          add_zero, hU1_eq]
        rw [bfsCounterDeltaU_zero, mul_zero, zero_add, sublinearGamma_apply]
        norm_num
      · have h0 : bfsCounterDeltaU (m + 2) = 0 := funext (bfsCounterDeltaU_add_two m)
        rw [h0, condExp_zero]
        refine Filter.Eventually.of_forall fun ω ↦ ?_
        have hU1 := stepDiffAvgSq_nonneg bfsCounterG (fun j ↦ bfsCounterU j ω) (m + 2)
        have hD : 0 ≤ bfsCounterDeltaU (m + 1) ω := by
          rcases m with _ | m
          · rw [bfsCounterDeltaU_one]; norm_num
          · rw [bfsCounterDeltaU_add_two]
        simp only [Pi.smul_apply, Pi.zero_apply, smul_zero, Nat.add_sub_cancel, zero_div,
          zero_mul, add_zero]
        positivity
  refine ⟨Bool, inferInstance, fairCoin, linCounterFiltration, 1, 0, 1, 4 / 3, 1 / 2, 1 / 32,
    0, 1 / 12, bfsCounterG, bfsCounterT, uStar, bfsCounterX, bfsCounterU, bfsCounterSTildeU,
    bfsCounterSTildeBFS, bfsCounterDeltaU, hProb, zero_lt_one, le_rfl, by norm_num, by norm_num,
    by norm_num, hLbfs_eq, bfsCounterT_max, hG_coc, huStar, hGbfs_coc, by norm_num, by norm_num,
    hβ_lt, by norm_num, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hVFKM, hVRU,
    Filter.Eventually.of_forall fun _ ↦ rfl, ?_⟩
  rintro ⟨deltaBFS, hVR_bfs, hΔ0⟩
  have hGbfs_def : (fun i ↦ MonotoneOperator.bfsOp (bfsCounterG i)
      (MonotoneOperator.resolvent bfsCounterT 1) 1) = bfsCounterGbfs := rfl
  have hvar := hVR_bfs.var_le 1 le_rfl
  have hrec := hVR_bfs.condExp_delta_le (k := 1) le_rfl
  rw [hGbfs_def] at hvar hrec
  have herr_sq : (fun ω ↦ ‖bfsCounterSTildeBFS 1 ω -
      exactSOp (finiteSumOp bfsCounterGbfs) (sublinearGamma 3)
        (fun m ↦ bfsCounterX m ω) 1‖ ^ 2) = fun _ ↦ (1 / 640000 : ℝ) := by
    ext ω
    rw [bfsCounter_err_eq, bfsCounterSTildeU_one, add_sub_cancel_left]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_e2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    cases ω <;> norm_num
  rw [herr_sq] at hvar
  have hlow : (1 / 640000 : ℝ) ≤ ∫ ω, deltaBFS 1 ω ∂fairCoin := by
    have hint := integral_mono_ae integrable_condExp integrable_condExp hvar
    rw [integral_condExp (linCounterFiltration.le 1),
      integral_condExp (linCounterFiltration.le 1), integral_const, smul_eq_mul, probReal_univ,
      one_mul] at hint
    exact hint
  have hupp : ∫ ω, deltaBFS 1 ω ∂fairCoin ≤ 1 / 5120000 := by
    have hrhs_int : Integrable (fun ω ↦ (1 - sublinearGamma 3 1) ^ 2 *
        ((1 - (1 / 2 : ℝ)) / (1 - sublinearGamma 3 0) ^ 2 * deltaBFS 0 ω +
          (1 / 32 : ℝ) / (1 - sublinearGamma 3 1) ^ 2 *
            stepDiffAvgSq bfsCounterGbfs (fun m ↦ bfsCounterX m ω) 1 +
          (0 : ℝ) / (1 - sublinearGamma 3 0) ^ 2 *
            stepDiffAvgSq bfsCounterGbfs (fun m ↦ bfsCounterX m ω) 0)) fairCoin :=
      (memLp_and_integrable_bool _).2
    have hint := integral_mono_ae integrable_condExp hrhs_int hrec
    rw [integral_condExp (linCounterFiltration.le 1)] at hint
    have hae_rhs : (fun ω ↦ (1 - sublinearGamma 3 1) ^ 2 *
        ((1 - (1 / 2 : ℝ)) / (1 - sublinearGamma 3 0) ^ 2 * deltaBFS 0 ω +
          (1 / 32 : ℝ) / (1 - sublinearGamma 3 1) ^ 2 *
            stepDiffAvgSq bfsCounterGbfs (fun m ↦ bfsCounterX m ω) 1 +
          (0 : ℝ) / (1 - sublinearGamma 3 0) ^ 2 *
            stepDiffAvgSq bfsCounterGbfs (fun m ↦ bfsCounterX m ω) 0)) =ᵐ[fairCoin]
        fun _ ↦ (1 / 5120000 : ℝ) := by
      filter_upwards [hΔ0] with ω hω0
      have hω0' : deltaBFS 0 ω = 0 := hω0
      rw [hω0', hB1_eq, sublinearGamma_apply]
      norm_num
    rw [integral_congr_ae hae_rhs, integral_const, smul_eq_mul, probReal_univ, one_mul] at hint
    exact hint
  linarith

end

end Papers.arxiv_2406_02413
