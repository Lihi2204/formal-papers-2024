module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Mo Liu, Yining Wang, Yuan Zhou, "A
   Re-solving Heuristic for Dynamic Assortment Optimization with Knapsack Constraints",
   arXiv:2407.05564, https://arxiv.org/abs/2407.05564. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05564.RegretStopping
import all Papers.arxiv_2407_05564.ResolveExecution

/-!
# Execution Bridge for Algorithm 3

Bridges the `ℱ_k`-measurable pre-good stopping event `PreGood` and the one-step admissibility
condition `StepFit` to the period-by-period execution `execEpochs` and realized customer choices
`resolveChoice` of Algorithm 3 (`arXiv:2407.05564`), proving measurability, active-execution
invariants, the realized-profit lower bound over good epochs, fourth-moment tail bounds for
`PreGood ∧ ¬StepFit`, and `L²` integrability and second-moment bounds for `epochProfit`.

## Main declarations

- `Papers.arxiv_2407_05564.StepFit`: single-epoch admissibility and inventory-margin condition.
- `Papers.arxiv_2407_05564.stepFit_measurableSet`,
  `Papers.arxiv_2407_05564.preGood_and_stepFit_measurableSet`: measurability of `StepFit` and
  `PreGood ∧ StepFit`.
- `Papers.arxiv_2407_05564.execEpochs_of_preGood`: inductive execution invariant along
  `PreGood`.
- `Papers.arxiv_2407_05564.sum_choiceProfit_ge_sum_preGood_stepFit`: lower bound on realized
  period-by-period profit by the indicator sum over `PreGood ∧ StepFit` epochs.
- `Papers.arxiv_2407_05564.epochLength_pow_four_integral_le`,
  `Papers.arxiv_2407_05564.preGood_and_not_stepFit_prob_le`: unconditional fourth moment of
  epoch length and tail probability of `PreGood ∧ ¬StepFit`.
- `Papers.arxiv_2407_05564.epochProfit_abs_le_epochLength`,
  `Papers.arxiv_2407_05564.epochProfit_sq_integrable_and_integral_le`: pointwise and `L²` bounds
  for single-epoch profit `epochProfit`.

## Source correspondence

- Epoch execution bridge, truncation tail bound, and profit second moment:
  `arxiv.tex` (`\label{eq:proof-complete-1}`–
  `\label{eq:proof-complete-4}`).

## Formalization notes

None in this module.
-/

namespace Papers.arxiv_2407_05564

public section

open Finset Preorder MeasureTheory ProbabilityTheory

section StepFitAndMeasurability

/-- Single-epoch execution admissibility and inventory-absorption condition at epoch `k`:
assortment size at most `K`, purchases contained in the assortment, epoch length at most half the
remaining horizon, and maximum resource demand absorbed by the terminal `γmin / 2` margin. -/
def StepFit {N : ℕ} (K T τ₀ : ℕ) (A₀ γmin : ℝ) (k : ℕ) (ω : EpochTraj N) : Prop :=
  (ω (k + 1)).assortment.card ≤ K ∧
  (∀ i ∈ (ω (k + 1)).purchases, i ∈ (ω (k + 1)).assortment) ∧
  (epochLength (ω (k + 1)).purchases : ℝ) ≤ (tRem T k ω : ℝ) / 2 ∧
  A₀ * (epochLength (ω (k + 1)).purchases : ℝ) ≤ (γmin / 2) * ((τ₀ - k : ℕ) : ℝ)

lemma stepFit_def {N : ℕ} (K T τ₀ : ℕ) (A₀ γmin : ℝ) (k : ℕ) (ω : EpochTraj N) :
    StepFit K T τ₀ A₀ γmin k ω =
      ((ω (k + 1)).assortment.card ≤ K ∧
      (∀ i ∈ (ω (k + 1)).purchases, i ∈ (ω (k + 1)).assortment) ∧
      (epochLength (ω (k + 1)).purchases : ℝ) ≤ (tRem T k ω : ℝ) / 2 ∧
      A₀ * (epochLength (ω (k + 1)).purchases : ℝ) ≤ (γmin / 2) * ((τ₀ - k : ℕ) : ℝ)) := by rfl

@[simp]
lemma stepFit_iff {N : ℕ} (K T τ₀ : ℕ) (A₀ γmin : ℝ) (k : ℕ) (ω : EpochTraj N) :
    StepFit K T τ₀ A₀ γmin k ω ↔
      (ω (k + 1)).assortment.card ≤ K ∧
      (∀ i ∈ (ω (k + 1)).purchases, i ∈ (ω (k + 1)).assortment) ∧
      (epochLength (ω (k + 1)).purchases : ℝ) ≤ (tRem T k ω : ℝ) / 2 ∧
      A₀ * (epochLength (ω (k + 1)).purchases : ℝ) ≤ (γmin / 2) * ((τ₀ - k : ℕ) : ℝ) := by rfl

/-- Measurability of the single-step fit event `StepFit` at epoch `k`. -/
lemma stepFit_measurableSet {N : ℕ} (K T τ₀ : ℕ) (A₀ γmin : ℝ) (k : ℕ) :
    MeasurableSet {ω : EpochTraj N | StepFit K T τ₀ A₀ γmin k ω} := by
  have heq : {ω : EpochTraj N | StepFit K T τ₀ A₀ γmin k ω} =
      frestrictLe (k + 1) ⁻¹'
        {h : Π _ : Iic (k + 1), EpochOutcome N |
          (h ⟨k + 1, mem_Iic.mpr le_rfl⟩).assortment.card ≤ K ∧
          (∀ i ∈ (h ⟨k + 1, mem_Iic.mpr le_rfl⟩).purchases,
            i ∈ (h ⟨k + 1, mem_Iic.mpr le_rfl⟩).assortment) ∧
          (epochLength (h ⟨k + 1, mem_Iic.mpr le_rfl⟩).purchases : ℝ) ≤
            (tRemHist T k
              (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.le_succ h) : ℝ) / 2 ∧
          A₀ * (epochLength (h ⟨k + 1, mem_Iic.mpr le_rfl⟩).purchases : ℝ) ≤
            (γmin / 2) * ((τ₀ - k : ℕ) : ℝ)} := by
    have hsub : ∀ ω : EpochTraj N,
        frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.le_succ
          (frestrictLe (k + 1) ω) = frestrictLe k ω := fun _ ↦ rfl
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, stepFit_iff, hsub]
    rw [tRem_def]
    rfl
  rw [heq]
  exact (measurableSet_iic_epochOutcome _).preimage (measurable_frestrictLe (k + 1))

/-- Measurability of the joint event `PreGood ∧ StepFit` at epoch `k`. -/
lemma preGood_and_stepFit_measurableSet {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ γmin ρ₀ : ℝ) (k : ℕ) :
    MeasurableSet {ω : EpochTraj N |
      PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω ∧ StepFit K T τ₀ A₀ γmin k ω} :=
  (Filtration.piLE.le k _ (preGood_measurableSet model K T C₀ τ₀ A₀ B₀ ρ₀ k)).inter
    (stepFit_measurableSet K T τ₀ A₀ γmin k)

end StepFitAndMeasurability

section ExecutionBridge

private lemma resolveChoice_eq {N M : ℕ} (model : MNLAssortmentModel N M) (K : ℕ) (C₀ : Fin M → ℝ)
    (T τ₀ : ℕ) (t : Fin T) (ω : EpochTraj N) :
    resolveChoice model K C₀ T τ₀ t ω =
      ((execEpochs model K C₀ ω τ₀).2.2.getD t.1 (∅, none)).2 := by rfl

private lemma list_map_A_sum_le {N M : ℕ} (model : MNLAssortmentModel N M) {A₀ : ℝ}
    (hA₀ : ∀ i j, model.A i j ≤ A₀) (L : List (Fin N)) (j : Fin M) :
    (L.map fun x ↦ model.A x j).sum ≤ A₀ * (L.length : ℝ) := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [hA₀ a j]

private lemma sum_range_choiceProfit_stepOut {N M : ℕ} (model : MNLAssortmentModel N M)
    (S : Finset (Fin N)) (L : List (Fin N)) :
    (∑ j ∈ Finset.range (epochLength L),
      choiceProfit model
        ((L.map (fun a ↦ (S, some a)) ++ [(S, none)]).getD j (∅, none)).2) =
      epochProfit model L := by
  induction L with
  | nil =>
      simp [epochLength_nil, epochProfit_nil, choiceProfit_none]
  | cons a L ih =>
      rw [epochLength_cons, Finset.sum_range_succ', epochProfit_cons]
      simp only [List.map_cons, List.cons_append, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, Option.getD_some, choiceProfit_some, List.getElem?_cons_succ]
      rw [add_comm]
      exact congrArg (model.r a + ·) ih

/-- Along any trajectory satisfying `PreGood` at epoch `k` prior to the `Bcut` window,
`execEpochs` has not halted through every step `r ≤ k`, tracks `cRem` exactly, and preserves the
period accounting `outputs.length + tRem = T`. -/
theorem execEpochs_of_preGood {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    (T : ℕ) {k : ℕ} {ω : EpochTraj N}
    (hk : k + Bcut A₀ γmin < resolveNumEpochs model T xF)
    (hpg : PreGood model K T (fun j ↦ (T : ℝ) * γ₀ j) (resolveNumEpochs model T xF)
      A₀ B₀ ρ₀ k ω) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    ∀ r ≤ k,
      (execEpochs model K C₀ ω r).1 = false ∧
      (execEpochs model K C₀ ω r).2.1 = cRem model C₀ r ω ∧
      (execEpochs model K C₀ ω r).2.2.length + (tRem T r ω).toNat = T := by
  dsimp only
  set C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
  set τ₀ : ℕ := resolveNumEpochs model T xF
  obtain ⟨hact_all, htpos_all, _, _, _, _, hcRem_all⟩ :=
    preGood_implies_activePrefix_and_tracking model hA T hk hpg
  obtain ⟨_, _, _, hsupp_bd⟩ := (preGood_iff _ _ _ _ _ _ _ _ _ _).mp hpg
  intro r
  induction r with
  | zero =>
      intro _
      rw [execEpochs_zero]
      refine ⟨rfl, ?_, ?_⟩
      · funext j; rw [cRem_zero]
      · rw [List.length_nil, zero_add, tRem_zero, Int.toNat_natCast]
  | succ r ih =>
      intro hr
      obtain ⟨ih1, ih2, ih3⟩ := ih (Nat.le_of_succ_le hr)
      have htr_pos : 0 < tRem T r ω := by
        rw [tRem_def]
        exact ((activePrefix_iff _ _ _ _ _ _ _).mp
          (hact_all r (Nat.le_of_succ_le hr))).2.1
      have htr1_pos : 0 < tRem T (r + 1) ω :=
        htpos_all (r + 1) hr r (Nat.lt_succ_self r)
      have hcard : (ω (r + 1)).assortment.card ≤ K := (hsupp_bd r hr).1
      have hmem : ∀ a ∈ (ω (r + 1)).purchases, a ∈ (ω (r + 1)).assortment :=
        (hsupp_bd r hr).2
      have hinv : ∀ i ∈ (ω (r + 1)).assortment, ∀ j : Fin M,
          model.A i j ≤
            (execEpochs model K C₀ ω r).2.1 j -
              ((ω (r + 1)).purchases.map fun x ↦ model.A x j).sum := by
        intro i _ j
        have h1 : model.A i j ≤ A₀ := hA.A_le_A₀ i j
        have h2 : 2 * A₀ ≤ γmin * (Bcut A₀ γmin : ℝ) :=
          two_mul_A₀_le_γmin_mul_Bcut hA.γmin_pos
        have hB_le : (Bcut A₀ γmin : ℝ) ≤ ((τ₀ - (r + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : Bcut A₀ γmin ≤ τ₀ - (r + 1))
        have h3 : (γmin / 2) * (Bcut A₀ γmin : ℝ) ≤ (γmin / 2) * ((τ₀ - (r + 1) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hB_le (half_pos hA.γmin_pos).le
        have h4 : (γmin / 2) * ((τ₀ - (r + 1) : ℕ) : ℝ) ≤ cRem model C₀ (r + 1) ω j :=
          hcRem_all (r + 1) hr j
        have h5 : cRem model C₀ (r + 1) ω j =
            (execEpochs model K C₀ ω r).2.1 j -
              ((ω (r + 1)).purchases.map fun x ↦ model.A x j).sum := by
          rw [cRem_succ, sum_mul_epochItemCount, ih2]
        linarith
      rw [execEpochs_succ]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun htrue ↦ absurd (ih1.symm.trans htrue) Bool.false_ne_true)]
      rw [execEpochPurchases_full model K _ _ _ hcard hmem hinv]
      refine ⟨rfl, ?_, ?_⟩
      · funext j
        dsimp only
        rw [ih2, cRem_succ, sum_mul_epochItemCount]
      · dsimp only
        have hstep_len :
            ((ω (r + 1)).purchases.map (fun a ↦ ((ω (r + 1)).assortment, some a)) ++
              [((ω (r + 1)).assortment, none)]).length =
            epochLength (ω (r + 1)).purchases := by
          simp [epochLength_def, Nat.add_comm]
        rw [List.length_append, hstep_len]
        have ht_eq : (tRem T (r + 1) ω).toNat + epochLength (ω (r + 1)).purchases =
            (tRem T r ω).toNat := by
          have hsucc := tRem_succ T r ω
          have h1 : ((tRem T r ω).toNat : ℤ) = tRem T r ω := Int.toNat_of_nonneg htr_pos.le
          have h2 : ((tRem T (r + 1) ω).toNat : ℤ) = tRem T (r + 1) ω :=
            Int.toNat_of_nonneg htr1_pos.le
          omega
        omega

/-- Total realized profit across all `T` periods dominates the sum of epoch profits over all
`k < τ₀ - Bcut` satisfying `PreGood` and `StepFit`. -/
theorem sum_choiceProfit_ge_sum_preGood_stepFit {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (T : ℕ) (ω : EpochTraj N) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    ∑ k ∈ Finset.range (τ₀ - Bcut A₀ γmin),
        ({ω' : EpochTraj N | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω' ∧
          StepFit K T τ₀ A₀ γmin k ω'}.indicator
            (fun ω' ↦ epochProfit model (ω' (k + 1)).purchases)) ω ≤
      ∑ t : Fin T, choiceProfit model (resolveChoice model K C₀ T τ₀ t ω) := by
  classical
  dsimp only
  set C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
  set τ₀ : ℕ := resolveNumEpochs model T xF
  set S_good : Finset ℕ := (Finset.range (τ₀ - Bcut A₀ γmin)).filter
    fun k ↦ PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω ∧ StepFit K T τ₀ A₀ γmin k ω
  let a : ℕ → ℕ := fun k ↦ (execEpochs model K C₀ ω k).2.2.length
  let b : ℕ → ℕ := fun k ↦ (execEpochs model K C₀ ω (k + 1)).2.2.length
  let I : ℕ → Finset ℕ := fun k ↦ Finset.Ico (a k) (b k)
  let f : ℕ → ℝ := fun u ↦
    choiceProfit model ((execEpochs model K C₀ ω τ₀).2.2.getD u (∅, none)).2
  have hlhs : (∑ k ∈ Finset.range (τ₀ - Bcut A₀ γmin),
        ({ω' : EpochTraj N | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω' ∧
          StepFit K T τ₀ A₀ γmin k ω'}.indicator
            (fun ω' ↦ epochProfit model (ω' (k + 1)).purchases)) ω) =
      ∑ k ∈ S_good, epochProfit model (ω (k + 1)).purchases := by
    calc (∑ k ∈ Finset.range (τ₀ - Bcut A₀ γmin),
          ({ω' : EpochTraj N | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω' ∧
            StepFit K T τ₀ A₀ γmin k ω'}.indicator
              (fun ω' ↦ epochProfit model (ω' (k + 1)).purchases)) ω)
        = ∑ k ∈ Finset.range (τ₀ - Bcut A₀ γmin),
            if PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω ∧ StepFit K T τ₀ A₀ γmin k ω then
              epochProfit model (ω (k + 1)).purchases else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by simp [Set.indicator_apply]
      _ = ∑ k ∈ S_good, epochProfit model (ω (k + 1)).purchases := (Finset.sum_filter _ _).symm
  have hrhs : (∑ t : Fin T, choiceProfit model (resolveChoice model K C₀ T τ₀ t ω)) =
      ∑ u ∈ Finset.range T, f u := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [resolveChoice_eq]
  have hstep_good : ∀ k ∈ S_good,
      b k ≤ T ∧ ∑ u ∈ I k, f u = epochProfit model (ω (k + 1)).purchases := by
    intro k hk_mem
    have hfilt := Finset.mem_filter.mp hk_mem
    have hk : k + Bcut A₀ γmin < τ₀ := by
      have := Finset.mem_range.mp hfilt.1
      omega
    have hBcut : 2 ≤ Bcut A₀ γmin := two_le_Bcut A₀ γmin
    have hk1_le : k + 1 ≤ τ₀ := by omega
    obtain ⟨hpg, hsf⟩ := hfilt.2
    obtain ⟨hk_halt, hk_c, hk_len⟩ := execEpochs_of_preGood model hA T hk hpg k le_rfl
    obtain ⟨hact_all, _, _, _, _, _, hcRem_all⟩ :=
      preGood_implies_activePrefix_and_tracking model hA T hk hpg
    have htk_pos : 0 < tRem T k ω := by
      rw [tRem_def]
      exact ((activePrefix_iff _ _ _ _ _ _ _).mp (hact_all k le_rfl)).2.1
    have hsf' := (stepFit_iff K T τ₀ A₀ γmin k ω).mp hsf
    obtain ⟨hcard, hmem, hlen_half, hA_step⟩ := hsf'
    set S := (ω (k + 1)).assortment
    set L := (ω (k + 1)).purchases
    have hinv : ∀ i ∈ S, ∀ j : Fin M,
        model.A i j ≤ (execEpochs model K C₀ ω k).2.1 j - (L.map fun x ↦ model.A x j).sum := by
      intro i _ j
      have hA_ij : model.A i j ≤ A₀ := hA.A_le_A₀ i j
      have hA_sum : (L.map fun x ↦ model.A x j).sum ≤ A₀ * (L.length : ℝ) :=
        list_map_A_sum_le model hA.A_le_A₀ L j
      have hlen_eq : A₀ + A₀ * (L.length : ℝ) = A₀ * (epochLength L : ℝ) := by
        rw [epochLength_def]; push_cast; ring
      have hc_lb : (γmin / 2) * ((τ₀ - k : ℕ) : ℝ) ≤ (execEpochs model K C₀ ω k).2.1 j := by
        rw [hk_c]
        exact hcRem_all k le_rfl j
      linarith
    have hsucc : (execEpochs model K C₀ ω (k + 1)).2.2 =
        (execEpochs model K C₀ ω k).2.2 ++ (L.map (fun a ↦ (S, some a)) ++ [(S, none)]) := by
      rw [execEpochs_succ]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun htrue ↦ absurd (hk_halt.symm.trans htrue) Bool.false_ne_true)]
      rw [execEpochPurchases_full model K S L _ hcard hmem hinv]
    have hstep_len : (L.map (fun a ↦ (S, some a)) ++ [(S, none)]).length = epochLength L := by
      simp [epochLength_def, Nat.add_comm]
    have hb_eq : b k = a k + epochLength L := by
      dsimp only [a, b]
      rw [hsucc, List.length_append, hstep_len]
    have hlen_le_toNat : epochLength L ≤ (tRem T k ω).toNat := by
      have htr_r : (0 : ℝ) < (tRem T k ω : ℝ) := Int.cast_pos.mpr htk_pos
      have hle_r : (epochLength L : ℝ) ≤ (tRem T k ω : ℝ) := by linarith
      have hle_z : (epochLength L : ℤ) ≤ tRem T k ω := by exact_mod_cast hle_r
      have htoNat : ((tRem T k ω).toNat : ℤ) = tRem T k ω := Int.toNat_of_nonneg htk_pos.le
      omega
    have hb_le : b k ≤ T := by
      have hlen_a : a k + (tRem T k ω).toNat = T := hk_len
      omega
    refine ⟨hb_le, ?_⟩
    have hpref_tau : (execEpochs model K C₀ ω (k + 1)).2.2 <+:
        (execEpochs model K C₀ ω τ₀).2.2 :=
      execEpochs_prefix_le model K C₀ ω hk1_le
    obtain ⟨tail, htail⟩ := hpref_tau
    have hf_eq : ∀ u ∈ I k,
        f u = choiceProfit model
          ((L.map (fun a ↦ (S, some a)) ++ [(S, none)]).getD (u - a k) (∅, none)).2 := by
      intro u hu
      have hu' := Finset.mem_Ico.mp hu
      have hu_lt_b : u < (execEpochs model K C₀ ω (k + 1)).2.2.length := hu'.2
      have hget : (execEpochs model K C₀ ω τ₀).2.2[u]? =
          (L.map (fun a ↦ (S, some a)) ++ [(S, none)])[u - a k]? := by
        rw [← htail, List.getElem?_append_left hu_lt_b, hsucc,
          List.getElem?_append_right hu'.1]
      dsimp only [f]
      rw [List.getD_eq_getElem?_getD, hget, ← List.getD_eq_getElem?_getD]
    have hsum_I : ∑ u ∈ I k, f u =
        ∑ j ∈ Finset.range (epochLength L),
          choiceProfit model
            ((L.map (fun a ↦ (S, some a)) ++ [(S, none)]).getD j (∅, none)).2 := by
      rw [Finset.sum_congr rfl hf_eq]
      refine Finset.sum_bij (fun u _ ↦ u - a k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro u hu
        have hu' := Finset.mem_Ico.mp hu
        exact Finset.mem_range.mpr (by omega)
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (Finset.mem_Ico.mp hu₁).1
        have h2 := (Finset.mem_Ico.mp hu₂).1
        omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        refine ⟨a k + j, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩, by omega⟩
    exact hsum_I.trans (sum_range_choiceProfit_stepOut model S L)
  have hdisj : (S_good : Set ℕ).PairwiseDisjoint I := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    have h1 := Finset.mem_Ico.mp hu₁
    have h2 := Finset.mem_Ico.mp hu₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : b k₁ ≤ a k₂ := (execEpochs_prefix_le model K C₀ ω hlt).length_le
      omega
    · have hle : b k₂ ≤ a k₁ := (execEpochs_prefix_le model K C₀ ω hgt).length_le
      omega
  have hsub : S_good.biUnion I ⊆ Finset.range T := by
    intro u hu
    obtain ⟨k, hk, huk⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp huk).2 (hstep_good k hk).1)
  rw [hlhs, hrhs]
  calc ∑ k ∈ S_good, epochProfit model (ω (k + 1)).purchases
      = ∑ k ∈ S_good, ∑ u ∈ I k, f u :=
        Finset.sum_congr rfl fun k hk ↦ (hstep_good k hk).2.symm
    _ = ∑ u ∈ S_good.biUnion I, f u := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ u ∈ Finset.range T, f u :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ choiceProfit_nonneg model _

end ExecutionBridge

section MomentsAndTailBounds

/-- Unconditional fourth-moment bound `𝔼[m_k⁴] ≤ 24 (1 + B₀ K)⁴` at any epoch `k < τ₀`. -/
lemma epochLength_pow_four_integral_le {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) {τ₀ k : ℕ} (hk : k < τ₀)
    {B₀ : ℝ} (hB₀_nn : 0 ≤ B₀) (hB₀ : ∀ i, model.v i ≤ B₀) :
    let P := resolveMeasure model K T C₀ τ₀
    Integrable (fun ω ↦ (epochLength (ω (k + 1)).purchases : ℝ) ^ 4) P ∧
      ∫ ω, (epochLength (ω (k + 1)).purchases : ℝ) ^ 4 ∂P ≤
        24 * (1 + B₀ * (K : ℝ)) ^ 4 := by
  dsimp only
  set P := resolveMeasure model K T C₀ τ₀
  let F : (Π _ : Iic k, EpochOutcome N) → EpochOutcome N → ℝ :=
    fun _ e ↦ (epochLength e.purchases : ℝ) ^ 4
  have hF_step : ∀ h, Integrable (F h) (resolveKernel model K T C₀ τ₀ k h) ∧
      ∫ e, F h e ∂(resolveKernel model K T C₀ τ₀ k h) ≤ 24 * (1 + B₀ * (K : ℝ)) ^ 4 := by
    intro h
    set x := epochXHist model K T C₀ τ₀ k h
    have hx01 := epochXHist_bounds model K T C₀ τ₀ k h
    have hxK := epochXHist_sum_le model K T C₀ τ₀ k h
    have hsum4 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        |(epochLength SL.2 : ℝ) ^ 4|) :=
      summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK 1 4 zero_le_one fun SL ↦ by
        rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (by positivity), epochLength_def,
          Nat.add_comm 1 SL.2.length, one_mul]
    obtain ⟨hInt, hEq⟩ := resolveKernel_integral_eq_tsum model K T C₀ hk h (F h) hsum4
    refine ⟨hInt, ?_⟩
    rw [hEq]
    exact sampleEpochPMF_expect_epochLength_pow_four_le model K x hx01 hxK hB₀_nn hB₀
  have hF_int : Integrable (fun ω ↦ F (frestrictLe k ω) (ω (k + 1))) P :=
    cond_oneStep_integrable_of_bound model K T C₀ τ₀ k F (fun h ↦ (hF_step h).1)
      (24 * (1 + B₀ * (K : ℝ)) ^ 4) fun h ↦ by
        have hnn : ∀ e, 0 ≤ F h e := fun _ ↦ by dsimp only [F]; positivity
        simpa only [Real.norm_of_nonneg (hnn _)] using (hF_step h).2
  have hF_bd : ∫ ω, F (frestrictLe k ω) (ω (k + 1)) ∂P ≤ 24 * (1 + B₀ * (K : ℝ)) ^ 4 := by
    have hnorm : Integrable (fun h ↦ ∫ e, ‖F h e‖ ∂(resolveKernel model K T C₀ τ₀ k h))
        (P.map (frestrictLe k)) := by
      refine (integrable_const (24 * (1 + B₀ * (K : ℝ)) ^ 4)).mono'
        StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
      filter_upwards with h
      have hnn : 0 ≤ ∫ e, ‖F h e‖ ∂(resolveKernel model K T C₀ τ₀ k h) :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have hnn_e : ∀ e, 0 ≤ F h e := fun _ ↦ by dsimp only [F]; positivity
      simpa only [Real.norm_of_nonneg (hnn_e _)] using (hF_step h).2
    rw [cond_oneStep_integral model K T C₀ τ₀ k F (fun h ↦ (hF_step h).1) hnorm]
    calc ∫ h, (∫ e, F h e ∂(resolveKernel model K T C₀ τ₀ k h)) ∂(P.map (frestrictLe k))
        ≤ ∫ _h, 24 * (1 + B₀ * (K : ℝ)) ^ 4 ∂(P.map (frestrictLe k)) := by
          refine integral_mono ?_ (integrable_const _) fun h ↦ (hF_step h).2
          refine (integrable_const (24 * (1 + B₀ * (K : ℝ)) ^ 4)).mono'
            StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
          filter_upwards with h'
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by dsimp only [F]; positivity)]
          exact (hF_step h').2
      _ = 24 * (1 + B₀ * (K : ℝ)) ^ 4 := by
          simp [MeasureTheory.integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one]
  exact ⟨hF_int, hF_bd⟩

/-- Failure probability bound for `StepFit` given `PreGood` at any epoch `k` prior to the
`Bcut` terminal window. -/
theorem preGood_and_not_stepFit_prob_le {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    (T : ℕ) {k : ℕ} (hk : k + Bcut A₀ γmin < resolveNumEpochs model T xF) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    (resolveMeasure model K T C₀ τ₀).real
        {ω | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω ∧
          ¬StepFit K T τ₀ A₀ γmin k ω} ≤
      384 * (1 + B₀ * (K : ℝ)) ^ 4 * (1 + (2 * A₀ / γmin) ^ 4) /
        ((τ₀ - k : ℕ) : ℝ) ^ 4 := by
  dsimp only
  set C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
  set τ₀ : ℕ := resolveNumEpochs model T xF
  set P := resolveMeasure model K T C₀ τ₀
  have hBcut : 2 ≤ Bcut A₀ γmin := two_le_Bcut A₀ γmin
  have hk_lt : k < τ₀ := by omega
  have hτk_pos : (0 : ℝ) < ((τ₀ - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < τ₀ - k)
  let E_supp : Set (EpochTraj N) :=
    {ω | ¬((ω (k + 1)).assortment.card ≤ K ∧
      ∀ i ∈ (ω (k + 1)).purchases, i ∈ (ω (k + 1)).assortment)}
  let E_len : Set (EpochTraj N) :=
    {ω | ActivePrefix model K T C₀ τ₀ k (frestrictLe k ω) ∧
      (tRem T k ω : ℝ) / 2 < (epochLength (ω (k + 1)).purchases : ℝ)}
  let E_inv : Set (EpochTraj N) :=
    {ω | (γmin / 2) * ((τ₀ - k : ℕ) : ℝ) < A₀ * (epochLength (ω (k + 1)).purchases : ℝ)}
  have hcover : {ω | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω ∧ ¬StepFit K T τ₀ A₀ γmin k ω} ⊆
      E_supp ∪ E_len ∪ E_inv := by
    intro ω ⟨hpg, hnsf⟩
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨hnsupp, hnlen⟩, hninv⟩
    have hsupp : (ω (k + 1)).assortment.card ≤ K ∧
        ∀ i ∈ (ω (k + 1)).purchases, i ∈ (ω (k + 1)).assortment := by
      by_contra hc; exact hnsupp hc
    have hact := (preGood_implies_activePrefix_and_tracking model hA T hk hpg).1 k le_rfl
    have hlen : (epochLength (ω (k + 1)).purchases : ℝ) ≤ (tRem T k ω : ℝ) / 2 := by
      by_contra hc
      exact hnlen ⟨hact, lt_of_not_ge hc⟩
    have hinv : A₀ * (epochLength (ω (k + 1)).purchases : ℝ) ≤
        (γmin / 2) * ((τ₀ - k : ℕ) : ℝ) := le_of_not_gt hninv
    exact hnsf ((stepFit_iff K T τ₀ A₀ γmin k ω).mpr ⟨hsupp.1, hsupp.2, hlen, hinv⟩)
  have hP_supp : P.real E_supp = 0 :=
    epochSupport_prob_zero model K T C₀ hk_lt
  have hP_len : P.real E_len ≤ 384 * (1 + B₀ * (K : ℝ)) ^ 4 / ((τ₀ - k : ℕ) : ℝ) ^ 4 :=
    epochLength_tail_prob_le model K T C₀ hk_lt hA.B₀_pos.le hA.v_le_B₀
  have hP_inv : P.real E_inv ≤
      384 * (1 + B₀ * (K : ℝ)) ^ 4 * (2 * A₀ / γmin) ^ 4 / ((τ₀ - k : ℕ) : ℝ) ^ 4 := by
    rcases eq_or_lt_of_le hA.A₀_nonneg with hA0 | hA_pos
    · have hemp : E_inv = ∅ := by
        ext ω
        simp only [E_inv, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        rw [← hA0, zero_mul]
        exact mul_nonneg (half_pos hA.γmin_pos).le hτk_pos.le
      rw [hemp, measureReal_empty]
      have hB₀_nn := hA.B₀_pos.le
      have hγ_nn := hA.γmin_pos.le
      positivity
    · have hE_meas : MeasurableSet E_inv := by
        have heq : E_inv = (fun ω : EpochTraj N ↦ ω (k + 1)) ⁻¹'
            {e : EpochOutcome N |
              (γmin / 2) * ((τ₀ - k : ℕ) : ℝ) < A₀ * (epochLength e.purchases : ℝ)} := rfl
        rw [heq]
        exact (Set.to_countable _).measurableSet.preimage (measurable_pi_apply (k + 1))
      set c : ℝ := (γmin * ((τ₀ - k : ℕ) : ℝ) / (2 * A₀)) ^ 4
      have hγ_pos : 0 < γmin := hA.γmin_pos
      have hc_pos : 0 < c := by positivity
      obtain ⟨hInt4, hBd4⟩ :=
        epochLength_pow_four_integral_le model K T C₀ hk_lt hA.B₀_pos.le hA.v_le_B₀
      have hind : c * P.real E_inv ≤ ∫ ω, (epochLength (ω (k + 1)).purchases : ℝ) ^ 4 ∂P := by
        have heq : ∫ ω, E_inv.indicator (fun _ ↦ c) ω ∂P = c * P.real E_inv := by
          rw [integral_indicator_const c hE_meas, smul_eq_mul, mul_comm]
        rw [← heq]
        refine integral_mono ((integrable_const c).indicator hE_meas) hInt4 fun ω ↦ ?_
        by_cases hω : ω ∈ E_inv
        · rw [Set.indicator_of_mem hω]
          have hlt : γmin * ((τ₀ - k : ℕ) : ℝ) / (2 * A₀) <
              (epochLength (ω (k + 1)).purchases : ℝ) := by
            rw [div_lt_iff₀ (by positivity)]
            have hω' : (γmin / 2) * ((τ₀ - k : ℕ) : ℝ) <
                A₀ * (epochLength (ω (k + 1)).purchases : ℝ) := hω
            linarith
          exact pow_le_pow_left₀ (by positivity) hlt.le 4
        · rw [Set.indicator_of_notMem hω]
          positivity
      have hdiv := div_le_div_of_nonneg_right (hind.trans hBd4) hc_pos.le
      rw [mul_div_cancel_left₀ _ hc_pos.ne'] at hdiv
      have hrw : 24 * (1 + B₀ * (K : ℝ)) ^ 4 / c =
          24 * (1 + B₀ * (K : ℝ)) ^ 4 * (2 * A₀ / γmin) ^ 4 / ((τ₀ - k : ℕ) : ℝ) ^ 4 := by
        dsimp only [c]
        field_simp [hA_pos.ne', hγ_pos.ne', hτk_pos.ne']
      rw [hrw] at hdiv
      have hB₀_nn := hA.B₀_pos.le
      have hfac_nn : 0 ≤ (1 + B₀ * (K : ℝ)) ^ 4 * (2 * A₀ / γmin) ^ 4 /
          ((τ₀ - k : ℕ) : ℝ) ^ 4 := by positivity
      calc P.real E_inv
          ≤ 24 * ((1 + B₀ * (K : ℝ)) ^ 4 * (2 * A₀ / γmin) ^ 4 /
              ((τ₀ - k : ℕ) : ℝ) ^ 4) := hdiv.trans_eq (by ring)
        _ ≤ 384 * ((1 + B₀ * (K : ℝ)) ^ 4 * (2 * A₀ / γmin) ^ 4 /
              ((τ₀ - k : ℕ) : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right (by norm_num) hfac_nn
        _ = 384 * (1 + B₀ * (K : ℝ)) ^ 4 * (2 * A₀ / γmin) ^ 4 / ((τ₀ - k : ℕ) : ℝ) ^ 4 := by
            ring
  calc P.real {ω | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω ∧ ¬StepFit K T τ₀ A₀ γmin k ω}
      ≤ P.real (E_supp ∪ E_len ∪ E_inv) := measureReal_mono hcover
    _ ≤ P.real (E_supp ∪ E_len) + P.real E_inv := measureReal_union_le _ _
    _ ≤ (P.real E_supp + P.real E_len) + P.real E_inv :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ (0 + 384 * (1 + B₀ * (K : ℝ)) ^ 4 / ((τ₀ - k : ℕ) : ℝ) ^ 4) +
          384 * (1 + B₀ * (K : ℝ)) ^ 4 * (2 * A₀ / γmin) ^ 4 / ((τ₀ - k : ℕ) : ℝ) ^ 4 := by
        rw [hP_supp]; exact add_le_add (add_le_add le_rfl hP_len) hP_inv
    _ = 384 * (1 + B₀ * (K : ℝ)) ^ 4 * (1 + (2 * A₀ / γmin) ^ 4) / ((τ₀ - k : ℕ) : ℝ) ^ 4 := by
        ring

/-- Pointwise bounds `0 ≤ epochProfit model L ≤ epochLength L` for every purchase list `L`. -/
lemma epochProfit_abs_le_epochLength {N M : ℕ} (model : MNLAssortmentModel N M)
    (L : List (Fin N)) :
    0 ≤ epochProfit model L ∧ epochProfit model L ≤ (epochLength L : ℝ) := by
  refine ⟨epochProfit_nonneg model L, ?_⟩
  induction L with
  | nil => simp [epochProfit_nil, epochLength_nil]
  | cons a L ih =>
      rw [epochProfit_cons, epochLength_cons]
      push_cast
      linarith [model.r_le_one a]

/-- Integrability and second-moment bound `𝔼[β_k²] ≤ 5 (1 + B₀ K)²` for single-epoch profit at
any epoch `k < τ₀`. -/
lemma epochProfit_sq_integrable_and_integral_le {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) {τ₀ k : ℕ} (hk : k < τ₀)
    {B₀ : ℝ} (hB₀_nn : 0 ≤ B₀) (hB₀ : ∀ i, model.v i ≤ B₀) :
    let P := resolveMeasure model K T C₀ τ₀
    Integrable (fun ω ↦ (epochProfit model (ω (k + 1)).purchases) ^ 2) P ∧
      ∫ ω, (epochProfit model (ω (k + 1)).purchases) ^ 2 ∂P ≤
        5 * (1 + B₀ * (K : ℝ)) ^ 2 := by
  dsimp only
  set P := resolveMeasure model K T C₀ τ₀
  obtain ⟨hInt4, hBd4⟩ := epochLength_pow_four_integral_le model K T C₀ hk hB₀_nn hB₀
  have hmeas2 : AEStronglyMeasurable
      (fun ω : EpochTraj N ↦ (epochProfit model (ω (k + 1)).purchases) ^ 2) P :=
    ((StronglyMeasurable.of_discrete :
        StronglyMeasurable fun e : EpochOutcome N ↦
          (epochProfit model e.purchases) ^ 2).comp_measurable
      (measurable_pi_apply (k + 1))).aestronglyMeasurable
  have hmeas4 : AEStronglyMeasurable
      (fun ω : EpochTraj N ↦ ((epochProfit model (ω (k + 1)).purchases) ^ 2) ^ 2) P :=
    ((StronglyMeasurable.of_discrete :
        StronglyMeasurable fun e : EpochOutcome N ↦
          ((epochProfit model e.purchases) ^ 2) ^ 2).comp_measurable
      (measurable_pi_apply (k + 1))).aestronglyMeasurable
  have hInt2 : Integrable (fun ω ↦ (epochProfit model (ω (k + 1)).purchases) ^ 2) P := by
    refine ((integrable_const (1 : ℝ)).add hInt4).mono' hmeas2 ?_
    filter_upwards with ω
    obtain ⟨hp0, hpm⟩ := epochProfit_abs_le_epochLength model (ω (k + 1)).purchases
    have hsq : (epochProfit model (ω (k + 1)).purchases) ^ 2 ≤
        (epochLength (ω (k + 1)).purchases : ℝ) ^ 2 := pow_le_pow_left₀ hp0 hpm 2
    have h24 : (epochLength (ω (k + 1)).purchases : ℝ) ^ 2 ≤
        1 + (epochLength (ω (k + 1)).purchases : ℝ) ^ 4 := by
      nlinarith [sq_nonneg ((epochLength (ω (k + 1)).purchases : ℝ) ^ 2 - 1)]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq.trans h24
  have h4_le_pt : ∀ ω : EpochTraj N,
      ((epochProfit model (ω (k + 1)).purchases) ^ 2) ^ 2 ≤
        (epochLength (ω (k + 1)).purchases : ℝ) ^ 4 := fun ω ↦ by
    obtain ⟨hp0, hpm⟩ := epochProfit_abs_le_epochLength model (ω (k + 1)).purchases
    have h4 := pow_le_pow_left₀ hp0 hpm 4
    linarith
  have hInt_sq2 : Integrable
      (fun ω ↦ ((epochProfit model (ω (k + 1)).purchases) ^ 2) ^ 2) P := by
    refine hInt4.mono' hmeas4 (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h4_le_pt ω
  have h4_le : ∫ ω, ((epochProfit model (ω (k + 1)).purchases) ^ 2) ^ 2 ∂P ≤
      24 * (1 + B₀ * (K : ℝ)) ^ 4 :=
    (integral_mono hInt_sq2 hInt4 h4_le_pt).trans hBd4
  refine ⟨hInt2, ?_⟩
  have hcs := integral_mul_le_sqrt hInt_sq2 (integrable_const ((1 : ℝ) ^ 2)) (hInt2.mul_const 1)
  have hid1 : Real.sqrt (∫ _ : EpochTraj N, (1 : ℝ) ^ 2 ∂P) = 1 := by
    simp [P, MeasureTheory.integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one]
  have hsq : ∫ ω, (epochProfit model (ω (k + 1)).purchases) ^ 2 ∂P ≤
      Real.sqrt (∫ ω, ((epochProfit model (ω (k + 1)).purchases) ^ 2) ^ 2 ∂P) := by
    simpa [hid1, mul_one] using hcs
  have h25 : 24 * (1 + B₀ * (K : ℝ)) ^ 4 ≤ (5 * (1 + B₀ * (K : ℝ)) ^ 2) ^ 2 := by
    have hnn : 0 ≤ (1 + B₀ * (K : ℝ)) ^ 4 := by positivity
    linarith [show (5 * (1 + B₀ * (K : ℝ)) ^ 2) ^ 2 = 25 * (1 + B₀ * (K : ℝ)) ^ 4 by ring]
  exact hsq.trans ((Real.sqrt_le_sqrt (h4_le.trans h25)).trans_eq (Real.sqrt_sq (by positivity)))

end MomentsAndTailBounds

end

end Papers.arxiv_2407_05564
