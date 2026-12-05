module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuetian Luo, Rina Foygel Barber, "Is
   Algorithmic Stability Testable? A Unified Framework under Computational Constraints",
   arXiv:2405.15107 (v1), https://arxiv.org/abs/2405.15107. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15107.PerturbationLemmas
public import Papers.arxiv_2405_15107.ModelPerturbation

import PaperLib.MeasureTheory.Integral.EqualIntegralPartition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Power Upper Bounds for Black-Box Stability Tests on Randomized Algorithms

Power upper bounds for assumption-free valid black-box stability tests over general symmetric
algorithms under computational training budget $B_{\mathrm{train}}$ from Yuetian Luo and Rina
Foygel Barber, *Is Algorithmic Stability Testable? A Unified Framework under Computational
Constraints* (`arXiv:2405.15107v1`).

## Main declarations

- `thm_limits_evaluate_random_comp`, `thm_limits_evaluate_random_stat_Y`,
  `thm_limits_evaluate_random_stat_X`, `thm_limits_evaluate_random`.
- `thm_limits_evaluate_random_infinite_Y`, `thm_limits_evaluate_random_infinite_X`.

## Source correspondence

`arXiv:2405.15107v1` (`alg_stability_comp.tex`):
- Section 3 (`\label{thm:limits_evaluate-random}`, `\eqref{ineq:power-bound-comp-rand}`,
  `\eqref{ineq:power-bound}`, lines 326–336, 421–436) and Section 5 (`\label{sec:main-proof}`,
  lines 455–549): `thm_limits_evaluate_random_comp`, `thm_limits_evaluate_random_stat_Y`,
  `thm_limits_evaluate_random_stat_X`, `thm_limits_evaluate_random`,
  `thm_limits_evaluate_random_infinite_Y`, `thm_limits_evaluate_random_infinite_X`.

## Formalization Notes

Assumes seedwise permutation symmetry (`Algorithm.IsSymmetric`) in `IsAssumpFreeValid`, matching
`lem_Btrain`; see `README.md#formalization-notes` and standard Lean axioms.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_15107

/-! ### 1. Nonemptiness and Nonnegativity of Level $\alpha$ -/

/-- The carrier of any probability space is nonempty. -/
theorem nonempty_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra h; have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty] at h1
  exact zero_ne_one h1

private noncomputable def unstableSizeNAlg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (ε : ℝ) : Algorithm X Y where
  run m _ _ _ := if m = n then |ε| + 1 else 0
  measurable_run _ := measurable_const

private lemma alpha_nonneg_of_valid {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} {T : BlackBoxTest X Y B_train} (P : Measure (X × Y)) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1)
    (hT : IsAssumpFreeValid T n hn ε δ α) : 0 ≤ α := by
  have hnot_stab : ¬ IsAlgStable (unstableSizeNAlg n ε) P hn ε δ := by
    rw [isAlgStable_iff, not_and_or, not_le]; refine Or.inr ?_
    have huniv : {ω : (Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1 |
        ε < predDiff (unstableSizeNAlg n ε) hn ω} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, predDiff_def]
      have hne : n - 1 ≠ n := by omega
      change ε < |(if n = n then |ε| + 1 else 0) - (if n - 1 = n then |ε| + 1 else 0)|
      simp only [↓reduceIte, hne, sub_zero, abs_of_nonneg (by positivity : 0 ≤ |ε| + 1)]
      linarith [le_abs_self ε]
    rw [instabilityProb_def, huniv, probReal_univ]; exact hδ
  rw [isAssumpFreeValid_iff] at hT
  exact (testPower_nonneg T (unstableSizeNAlg n ε) P 0 0).trans
    (hT P (unstableSizeNAlg n ε) (by rw [Algorithm.isSymmetric_iff]; intro _ _ _ _; rfl)
      hnot_stab 0 0)

/-! ### 2. Measurability of Avoidance Events and Pigeonhole Averaging -/

/-- Measurability of the event that all active optional queries before stopping land in `U`. -/
theorem measurableSet_forall_lt_some {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {rc : Ω → ℕ} (hrc : Measurable rc) {qr : ℕ → Ω → Option α} (hqr : ∀ r, Measurable (qr r))
    {U : Set α} (hU : MeasurableSet U) :
    MeasurableSet {ω : Ω | ∀ r < rc ω, ∀ a, qr r ω = some a → a ∈ U} := by
  have hopt : MeasurableSet {o : Option α | ∀ a, o = some a → a ∈ U} := by
    rw [show {o : Option α | ∀ a, o = some a → a ∈ U} = {none} ∪ (some '' U) by
      ext o; cases o <;> simp]
    exact Option.measurableSet_none.union
      (Option.measurableEmbedding_some.measurableSet_image' hU)
  rw [show {ω : Ω | ∀ r < rc ω, ∀ a, qr r ω = some a → a ∈ U} =
      ⋂ r : ℕ, ((rc ⁻¹' Set.Iic r) ∪ (qr r ⁻¹' {o | ∀ a, o = some a → a ∈ U})) by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_preimage,
      Set.mem_Iic]
    exact forall_congr' fun r ↦ ⟨fun h ↦ (lt_or_ge r (rc ω)).symm.imp id h,
      fun h hr ↦ h.resolve_left hr.not_ge⟩]
  exact MeasurableSet.iInter fun r ↦ (hrc measurableSet_Iic).union (hqr r hopt)

/-- Measurability of the set of variable-length datasets whose projected entries avoid `z₀`. -/
theorem measurableSet_sigma_forall_ne {α Z : Type*} [MeasurableSpace α] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {proj : α → Z} (hproj : Measurable proj) (z₀ : Z) :
    MeasurableSet {D : Σ m : ℕ, Fin m → α | ∀ i : Fin D.1, proj (D.2 i) ≠ z₀} := by
  rw [MeasurableSpace.measurableSet_iInf]; intro m
  let mk_m : (Fin m → α) → Σ k : ℕ, Fin k → α := @Sigma.mk ℕ (fun k : ℕ ↦ Fin k → α) m
  change MeasurableSet (mk_m ⁻¹' {D : Σ k : ℕ, Fin k → α | ∀ i : Fin D.1, proj (D.2 i) ≠ z₀})
  rw [show mk_m ⁻¹' {D : Σ k : ℕ, Fin k → α | ∀ i : Fin D.1, proj (D.2 i) ≠ z₀} =
      ⋂ i : Fin m, (fun d : Fin m → α ↦ proj (d i)) ⁻¹' ({z₀}ᶜ : Set Z) by ext d; simp [mk_m]]
  exact MeasurableSet.iInter fun i ↦
    (hproj.comp (measurable_pi_apply i)) (measurableSet_singleton z₀).compl
private lemma measurable_sigma_fst {α : Type*} [MeasurableSpace α] :
    Measurable (fun D : Σ m : ℕ, Fin m → α ↦ D.1) := fun _ hs ↦ by
  rw [MeasurableSpace.measurableSet_iInf]; intro m
  exact (measurable_const : Measurable (fun _ : Fin m → α ↦ m)) hs
private lemma measurableSet_eventAvoidCoord {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {B_train : ℝ} (T : BlackBoxTest X Y B_train) (A : Algorithm X Y) {N_ℓ N_u : ℕ}
    {proj : X × Y → Z} (hproj : Measurable proj) (z : Z) :
    MeasurableSet {ω : TestSample X Y N_ℓ N_u |
      ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) →
        ∀ i : Fin D.1, proj (D.2 i) ≠ z} := by
  convert measurableSet_forall_lt_some (T.measurable_roundCount' (N_ℓ := N_ℓ) (N_u := N_u) A)
    (T.measurable_queryAt' (N_ℓ := N_ℓ) (N_u := N_u) A)
    (measurable_fst (measurableSet_sigma_forall_ne hproj z)) using 1
  ext ω; simp
private lemma measurableSet_eventAvoidSeed {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} (T : BlackBoxTest X Y B_train) (A : Algorithm X Y) (n : ℕ)
    {N_ℓ N_u : ℕ} {R : Set (Set.Icc (0 : ℝ) 1)} (hR : MeasurableSet R) :
    MeasurableSet {ω : TestSample X Y N_ℓ N_u | eventAvoidSeed T A n ω R} := by
  have hU : MeasurableSet {q : LabeledDataset X Y × Set.Icc (0 : ℝ) 1 | q.1.1 = n → q.2 ∉ R} := by
    rw [show {q : LabeledDataset X Y × Set.Icc (0 : ℝ) 1 | q.1.1 = n → q.2 ∉ R} =
        ((fun q : LabeledDataset X Y × Set.Icc (0 : ℝ) 1 ↦ q.1.1) ⁻¹' {n})ᶜ ∪
          (Prod.snd ⁻¹' Rᶜ) by ext q; simp [imp_iff_not_or]]
    exact (((measurable_sigma_fst.comp measurable_fst) (measurableSet_singleton n)).compl).union
      (measurable_snd hR.compl)
  convert measurableSet_forall_lt_some (T.measurable_roundCount' (N_ℓ := N_ℓ) (N_u := N_u) A)
    (T.measurable_queryAt' (N_ℓ := N_ℓ) (N_u := N_u) A) hU using 1
  ext ω; simp [eventAvoidSeed_iff]
private lemma integrable_and_integral_finset_sum {Ω S : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Finset S) {g : S → Ω → ℝ} (hg : ∀ s ∈ F, Integrable (g s) μ) :
    Integrable (fun ω ↦ ∑ s ∈ F, g s ω) μ ∧
      ∫ ω, (∑ s ∈ F, g s ω) ∂μ = ∑ s ∈ F, ∫ ω, g s ω ∂μ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      obtain ⟨hint, heq⟩ := ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
      have ha_int := hg a (Finset.mem_insert_self a s)
      simp only [Finset.sum_insert ha]
      exact ⟨ha_int.add hint, (integral_add ha_int hint).trans (by rw [heq])⟩
private lemma sum_indicator_one_eq_card_filter {Ω S : Type*} (F : Finset S) (E : S → Set Ω)
    (ω : Ω) [DecidablePred (fun s ↦ ω ∈ E s)] :
    ∑ s ∈ F, (E s).indicator (fun _ ↦ (1 : ℝ)) ω = ((F.filter (fun s ↦ ω ∈ E s)).card : ℝ) := by
  simp [Set.indicator_apply, Finset.sum_boole]
private lemma measureReal_mul_le_sum_inter {Ω S : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A_out : Set Ω} (hA : MeasurableSet A_out)
    (F : Finset S) {E : S → Set Ω} (hE : ∀ s ∈ F, MeasurableSet (E s)) {L U : ℝ}
    (hgood : ∀ ω ∈ A_out, L ≤ ∑ s ∈ F, (E s).indicator (fun _ ↦ (1 : ℝ)) ω)
    (hbound : ∀ s ∈ F, μ.real (A_out ∩ E s) ≤ U) :
    L * μ.real A_out ≤ (F.card : ℝ) * U := by
  obtain ⟨hint_sum, hRHS⟩ := integrable_and_integral_finset_sum μ F
    (g := fun s ↦ (A_out ∩ E s).indicator (fun _ ↦ (1 : ℝ)))
    fun s hs ↦ (integrable_const (1 : ℝ)).indicator (hA.inter (hE s hs))
  have hpt : ∀ ω : Ω, A_out.indicator (fun _ ↦ L) ω ≤
      ∑ s ∈ F, (A_out ∩ E s).indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ A_out
    · rw [Set.indicator_of_mem hω]
      refine (hgood ω hω).trans_eq (Finset.sum_congr rfl fun s _ ↦ ?_)
      by_cases hs : ω ∈ E s <;> simp [hω, hs]
    · rw [Set.indicator_of_notMem hω]
      exact Finset.sum_nonneg fun s _ ↦ by simp [show ω ∉ A_out ∩ E s from fun h ↦ hω h.1]
  have hint_le := integral_mono ((integrable_const L).indicator hA) hint_sum hpt
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm, hRHS] at hint_le
  refine hint_le.trans ((Finset.sum_le_sum fun s hs ↦ ?_).trans
    (by rw [Finset.sum_const, nsmul_eq_mul]))
  rw [integral_indicator (hA.inter (hE s hs)), setIntegral_const, smul_eq_mul, mul_one]
  exact hbound s hs

/-- Pigeonhole averaging bound over finite or infinite index sets `S`: if every outcome in `A_out`
violates `E s` for at most `B` elements `s : S` and `μ.real (A_out ∩ E s) ≤ U` for all `s`, then
`μ.real A_out ≤ U / (1 - cardRatio B S)`. -/
theorem measureReal_le_of_exists_hitFinset {Ω S : Type*} [MeasurableSpace Ω] [Nonempty S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A_out : Set Ω} (hA : MeasurableSet A_out)
    {E : S → Set Ω} (hE : ∀ s, MeasurableSet (E s)) {B U : ℝ} (hcard : cardRatio B S < 1)
    (hhit : ∀ ω ∈ A_out, ∃ H : Finset S, (∀ s, ω ∉ E s → s ∈ H) ∧ (H.card : ℝ) ≤ B)
    (hbound : ∀ s, μ.real (A_out ∩ E s) ≤ U) :
    μ.real A_out ≤ U / (1 - cardRatio B S) := by
  have hfinset : ∀ F : Finset S, ((F.card : ℝ) - B) * μ.real A_out ≤ (F.card : ℝ) * U := by
    intro F
    refine measureReal_mul_le_sum_inter μ hA F (fun s _ ↦ hE s) (fun ω hω ↦ ?_)
      (fun s _ ↦ hbound s)
    classical
    obtain ⟨H, hH_mem, hH_card⟩ := hhit ω hω
    have hsub : F \ H ⊆ F.filter (fun s ↦ ω ∈ E s) := fun s hs ↦ by
      rw [Finset.mem_sdiff] at hs
      exact Finset.mem_filter.mpr ⟨hs.1, by_contra fun hnot ↦ hs.2 (hH_mem s hnot)⟩
    have h1 : ((F \ H).card : ℝ) + ((F ∩ H).card : ℝ) = (F.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_inter F H
    have h2 : ((F ∩ H).card : ℝ) ≤ (H.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have h3 : ((F \ H).card : ℝ) ≤ ((F.filter (fun s ↦ ω ∈ E s)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    rw [sum_indicator_one_eq_card_filter]; linarith
  by_cases hfin : Finite S
  · have : Finite S := hfin
    rw [cardRatio_of_finite] at hcard ⊢
    let ft : Fintype S := Fintype.ofFinite S
    let F : Finset S := @Finset.univ S ft
    have hF_card : F.card = Nat.card S := (@Nat.card_eq_fintype_card S ft).symm
    have hF_pos : 0 < F.card := by
      obtain ⟨s₀⟩ := ‹Nonempty S›; exact Finset.card_pos.mpr ⟨s₀, @Finset.mem_univ S ft s₀⟩
    have hN_pos : (0 : ℝ) < (Nat.card S : ℝ) := by rw [← hF_card]; positivity
    have hineq := hfinset F; rw [hF_card] at hineq
    have hdiv : (1 - B / (Nat.card S : ℝ)) * μ.real A_out ≤ U := by
      calc (1 - B / (Nat.card S : ℝ)) * μ.real A_out
          = (((Nat.card S : ℝ) - B) * μ.real A_out) / (Nat.card S : ℝ) := by
              field_simp [hN_pos.ne']
        _ ≤ ((Nat.card S : ℝ) * U) / (Nat.card S : ℝ) :=
              div_le_div_of_nonneg_right hineq hN_pos.le
        _ = U := mul_div_cancel_left₀ U hN_pos.ne'
    exact (le_div_iff₀ (sub_pos.mpr hcard)).mpr (by linarith)
  · have : Infinite S := not_finite_iff_infinite.mp hfin
    rw [cardRatio_of_infinite, sub_zero, div_one]
    by_contra hgt; push Not at hgt
    obtain ⟨k, hk⟩ := exists_nat_gt ((B * μ.real A_out) / (μ.real A_out - U))
    let M : ℕ := ⌊B⌋₊ + 1 + k
    obtain ⟨F, hF_card⟩ := Infinite.exists_subset_card_eq S M
    have hineq := hfinset F; rw [hF_card] at hineq
    have hM_ge : (k : ℝ) ≤ (M : ℝ) := by
      dsimp only [M]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊B⌋₊]
    have hk_mul : B * μ.real A_out < (k : ℝ) * (μ.real A_out - U) :=
      (div_lt_iff₀ (sub_pos.mpr hgt)).mp hk
    linarith [mul_le_mul_of_nonneg_right hM_ge (sub_nonneg.mpr hgt.le)]

private lemma exists_hitFinset_queryCoord {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} (hB : 0 ≤ B_train) (T : BlackBoxTest X Y B_train)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (proj : X × Y → Z) (ω : TestSample X Y N_ℓ N_u) :
    ∃ H : Finset Z,
      (∀ z : Z, (¬ ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) →
          ∀ i : Fin D.1, proj (D.2 i) ≠ z) → z ∈ H) ∧
      (H.card : ℝ) ≤ B_train := by
  classical
  let roundSet : ℕ → Finset Z := fun r ↦ match T.queryAt A r ω with
    | some (D, _) => Finset.univ.image (fun i : Fin D.1 ↦ proj (D.2 i)) | none => ∅
  let H : Finset Z := (Finset.range (T.roundCount A ω)).biUnion roundSet
  refine ⟨H, fun z hz ↦ ?_, ?_⟩
  · push Not at hz; rcases hz with ⟨r, hr, D, ξ, hq, i, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr, by
      simp only [roundSet, hq]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  · have hnat : H.card ≤ ∑ r ∈ Finset.range (T.roundCount A ω),
        match T.queryAt A r ω with | some (D, _) => D.1 | none => 0 := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ ↦ ?_)
      dsimp only [roundSet]
      cases T.queryAt A r ω with
      | none => simp | some _ => exact Finset.card_image_le.trans (by simp)
    refine ((Nat.cast_le.mpr hnat).trans ?_).trans
      (T.sum_query_size_le_budget hB A ω _ fun r hr ↦ Finset.mem_range.mp hr)
    rw [Nat.cast_sum]; exact Finset.sum_le_sum fun r _ ↦ by cases T.queryAt A r ω <;> simp

/-! ### 3. Computational Power Bound via Equal-Integral Seed Partitions -/

private lemma choose_succ_mul_sub (m r : ℕ) (hr : r ≤ m) :
    (m + 1).choose r * (m + 1 - r) = (m + 1) * m.choose r := by
  induction m generalizing r with
  | zero => have hr0 : r = 0 := by omega
            subst hr0; simp
  | succ m ih =>
      rcases r with _ | r
      · simp
      · refine Nat.eq_of_mul_eq_mul_right (Nat.succ_pos r) ?_
        have h1 := Nat.add_one_mul_choose_eq (m + 1) r
        have h2 := Nat.add_one_mul_choose_eq m r
        have hih := ih r (by omega)
        have hsub : m + 2 - (r + 1) = m + 1 - r := by omega
        calc (m + 2).choose (r + 1) * (m + 2 - (r + 1)) * (r + 1)
            = ((m + 2).choose (r + 1) * (r + 1)) * (m + 1 - r) := by rw [hsub]; ring
          _ = (m + 2) * ((m + 1).choose r * (m + 1 - r)) := by rw [← h1]; ring
          _ = (m + 2) * (m + 1).choose (r + 1) * (r + 1) := by rw [hih, h2]; ring
private lemma choose_mul_prod_eq (K M M₀ : ℕ) (hKM : K + M₀ ≤ M) :
    M.choose M₀ * ∏ j ∈ Finset.range K, (M - M₀ - j) =
      (M - K).choose M₀ * ∏ j ∈ Finset.range K, (M - j) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, ih (by omega)]
      let m : ℕ := M - K - 1
      have habs := choose_succ_mul_sub m M₀ (by omega)
      rw [show m + 1 = M - K by omega, show m = M - (K + 1) by omega,
        Nat.sub_right_comm M K M₀] at habs
      rw [mul_right_comm ((M - K).choose M₀), habs, mul_assoc, mul_comm (M - K), mul_assoc]
private lemma choose_div_choose_sub_eq_prod (K M M₀ : ℕ) (hKM : K + M₀ ≤ M) :
    (M.choose M₀ : ℝ) / ((M - K).choose M₀ : ℝ) =
      ∏ j ∈ Finset.range K, (((M - j : ℕ) : ℝ) / ((M - M₀ - j : ℕ) : ℝ)) := by
  have hId : (M.choose M₀ : ℝ) * ∏ j ∈ Finset.range K, ((M - M₀ - j : ℕ) : ℝ) =
      ((M - K).choose M₀ : ℝ) * ∏ j ∈ Finset.range K, ((M - j : ℕ) : ℝ) := by
    exact_mod_cast choose_mul_prod_eq K M M₀ hKM
  have hchoose_pos : (0 : ℝ) < ((M - K).choose M₀ : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : M₀ ≤ M - K)
  have hprod_pos : (0 : ℝ) < ∏ j ∈ Finset.range K, ((M - M₀ - j : ℕ) : ℝ) :=
    Finset.prod_pos fun j hj ↦ by
      have := Finset.mem_range.mp hj; exact_mod_cast (by omega : 0 < M - M₀ - j)
  rw [Finset.prod_div_distrib, div_eq_div_iff hchoose_pos.ne' hprod_pos.ne']; linarith
private lemma add_floor_mul_add_one_lt {K M_min M : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hM_min : ((K + 1 : ℕ) : ℝ) / (1 - q) < (M_min : ℝ)) (hM : M_min ≤ M) :
    K + (⌊(M : ℝ) * q⌋₊ + 1) < M := by
  have h2 : ((K + 1 : ℕ) : ℝ) < (M : ℝ) * (1 - q) :=
    (div_lt_iff₀ (sub_pos.mpr hq1)).mp (lt_of_lt_of_le hM_min (Nat.cast_le.mpr hM))
  have hfl : (⌊(M : ℝ) * q⌋₊ : ℝ) ≤ (M : ℝ) * q :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) hq0)
  have h3 : ((K + (⌊(M : ℝ) * q⌋₊ + 1) : ℕ) : ℝ) < (M : ℝ) := by push_cast at h2 ⊢; linarith
  exact_mod_cast h3
private lemma tendsto_prod_range {g : ℕ → ℕ → ℝ} {c : ℝ} :
    ∀ K : ℕ, (∀ j < K, Filter.Tendsto (g j) Filter.atTop (nhds c)) →
      Filter.Tendsto (fun M : ℕ ↦ ∏ j ∈ Finset.range K, g j M) Filter.atTop (nhds (c ^ K))
  | 0, _ => by simp
  | K + 1, hg => by
      simp only [Finset.prod_range_succ, pow_succ]
      exact (tendsto_prod_range K fun j hj ↦ hg j (Nat.lt_succ_of_lt hj)).mul
        (hg K (Nat.lt_succ_self K))
private lemma tendsto_choose_div_choose_sub (K : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (fun M : ℕ ↦
      (M.choose (⌊(M : ℝ) * q⌋₊ + 1) : ℝ) / ((M - K).choose (⌊(M : ℝ) * q⌋₊ + 1) : ℝ))
      Filter.atTop (nhds ((1 / (1 - q)) ^ K)) := by
  let M₀ : ℕ → ℕ := fun M ↦ ⌊(M : ℝ) * q⌋₊ + 1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hM₀_div : Filter.Tendsto (fun M : ℕ ↦ (M₀ M : ℝ) / (M : ℝ)) Filter.atTop (nhds q) := by
    have h1_div : Filter.Tendsto (fun M : ℕ ↦ q + (1 : ℝ) / (M : ℝ)) Filter.atTop
        (nhds (q + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    rw [add_zero] at h1_div
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1_div ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hlt : (M : ℝ) * q < (M₀ M : ℝ) := by
        dsimp only [M₀]; push_cast; exact Nat.lt_floor_add_one ((M : ℝ) * q)
      rw [mul_comm] at hlt; exact (le_div_iff₀ hM_pos).mpr hlt.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hle : (M₀ M : ℝ) ≤ (M : ℝ) * q + 1 := by
        dsimp only [M₀]; push_cast; linarith [Nat.floor_le (mul_nonneg hM_pos.le hq0)]
      calc (M₀ M : ℝ) / (M : ℝ) ≤ ((M : ℝ) * q + 1) / (M : ℝ) :=
            div_le_div_of_nonneg_right hle hM_pos.le
        _ = q + (1 : ℝ) / (M : ℝ) := by rw [add_div, mul_div_cancel_left₀ q hM_pos.ne']
  let g : ℕ → ℕ → ℝ := fun j M ↦
    (1 - (j : ℝ) / (M : ℝ)) / (1 - (M₀ M : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ))
  have hprod_lim : Filter.Tendsto (fun M : ℕ ↦ ∏ j ∈ Finset.range K, g j M)
      Filter.atTop (nhds ((1 / (1 - q)) ^ K)) := by
    refine tendsto_prod_range K fun j _ ↦ ?_
    have hj_div := tendsto_const_div_atTop_nhds_zero_nat (j : ℝ)
    have hdiv := ((tendsto_const_nhds (x := (1 : ℝ))).sub hj_div).div
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hM₀_div).sub hj_div) (by linarith)
    convert hdiv using 2; simp
  obtain ⟨M_min, hM_min⟩ := exists_nat_gt (((K + 1 : ℕ) : ℝ) / (1 - q))
  refine hprod_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max M_min 1)] with M hM
  have hM1 : 1 ≤ M := le_of_max_le_right hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hKM_lt : K + M₀ M < M := add_floor_mul_add_one_lt hq0 hq1 hM_min (le_of_max_le_left hM)
  rw [choose_div_choose_sub_eq_prod K M (M₀ M) hKM_lt.le]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjK : j < K := Finset.mem_range.mp hj
  dsimp only [g]
  rw [Nat.cast_sub (by omega : j ≤ M), Nat.cast_sub (by omega : j ≤ M - M₀ M),
    Nat.cast_sub (by omega : M₀ M ≤ M)]
  rw [← show (1 - (j : ℝ) / (M : ℝ)) * (M : ℝ) = (M : ℝ) - (j : ℝ) by field_simp [hM_pos.ne'],
    ← show (1 - (M₀ M : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ)) * (M : ℝ) =
      (M : ℝ) - (M₀ M : ℝ) - (j : ℝ) by field_simp [hM_pos.ne'],
    mul_div_mul_right _ _ hM_pos.ne']
private lemma unitUniform_map_subtype_coe :
    unitUniform.map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs, unitUniform_apply (measurable_subtype_coe hs),
    Subtype.image_preimage_coe, Measure.restrict_apply hs, Set.inter_comm]
private lemma exists_condInstabilityProb_ext {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    (ε : ℝ) : ∃ f_ext : ℝ → ℝ, IntegrableOn f_ext (Set.Icc (0 : ℝ) 1) volume ∧
      ∫ x in Set.Icc (0 : ℝ) 1, f_ext x ∂volume = instabilityProb A P hn ε ∧
      ∀ G : Set ℝ, MeasurableSet G →
        ∫ ξ in Subtype.val ⁻¹' G, condInstabilityProb A P hn ε ξ ∂unitUniform =
          ∫ x in G ∩ Set.Icc (0 : ℝ) 1, f_ext x ∂volume := by
  let f := condInstabilityProb A P hn ε
  let f_ext : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator fun x ↦ f (Set.projIcc 0 1 zero_le_one x)
  have hf_ext_meas : Measurable f_ext :=
    ((measurable_condInstabilityProb A P hn ε).comp
      continuous_projIcc.measurable).indicator measurableSet_Icc
  have hf_ext_int : IntegrableOn f_ext (Set.Icc (0 : ℝ) 1) volume := by
    refine IntegrableOn.of_bound measure_Icc_lt_top hf_ext_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have hmem := condInstabilityProb_mem_Icc A P hn ε (Set.projIcc 0 1 zero_le_one x)
      dsimp only [f_ext]; rw [Real.norm_eq_abs, Set.indicator_of_mem hx, abs_of_nonneg hmem.1]
      exact hmem.2
    · simp [f_ext, Set.indicator_of_notMem hx]
  have hint_pull : ∀ G : Set ℝ, MeasurableSet G →
      ∫ ξ in Subtype.val ⁻¹' G, f ξ ∂unitUniform =
        ∫ x in G ∩ Set.Icc (0 : ℝ) 1, f_ext x ∂volume := fun G hG ↦ by
    have hmap := (MeasurableEmbedding.subtype_coe
      (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))).setIntegral_map
      (μ := unitUniform) f_ext G
    rw [unitUniform_map_subtype_coe, Measure.restrict_restrict hG] at hmap
    refine (setIntegral_congr_fun (measurable_subtype_coe hG) fun ξ _ ↦ ?_).trans hmap.symm
    dsimp only [f_ext]; rw [Set.indicator_of_mem ξ.2, Set.projIcc_val]
  refine ⟨f_ext, hf_ext_int, ?_, hint_pull⟩
  have h1 := hint_pull Set.univ MeasurableSet.univ
  rw [Set.preimage_univ, Measure.restrict_univ, Set.univ_inter] at h1
  exact h1.symm.trans (integral_condInstabilityProb_eq_instabilityProb A P hn ε)
private lemma testPower_le_choose_ratio_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} (hB : 0 ≤ B_train) (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1) (hstab : IsAlgStable A P hn ε δ)
    (hT : IsAssumpFreeValid T n hn ε δ α) (N_ℓ N_u M M₀ : ℕ) (hM1 : 1 ≤ M)
    (hKM : ⌊B_train / (n : ℝ)⌋₊ + M₀ ≤ M)
    (hq_lt : (δ - instabilityProb A P hn ε) / (1 - instabilityProb A P hn ε) <
      (M₀ : ℝ) / (M : ℝ)) : testPower T A P N_ℓ N_u ≤
      ((M.choose M₀ : ℝ) / (((M - ⌊B_train / (n : ℝ)⌋₊).choose M₀ : ℕ) : ℝ)) * α := by
  let δ_star := instabilityProb A P hn ε
  have h1_star : 0 < 1 - δ_star := by linarith [(isAlgStable_iff A P hn ε δ |>.mp hstab).2]
  let K := ⌊B_train / (n : ℝ)⌋₊
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  obtain ⟨f_ext, hf_ext_int, hint_Icc, hint_pull⟩ := exists_condInstabilityProb_ext A P hn ε
  obtain ⟨S, hS_meas, hS_sub, hS_disj, hS_union, hS_vol, hS_int⟩ :=
    MeasureTheory.exists_measurable_partition_Icc_volume_and_setIntegral_eq hf_ext_int hM1
  let S' : Fin M → Set (Set.Icc (0 : ℝ) 1) := fun i ↦ Subtype.val ⁻¹' S i
  let F := (Finset.univ : Finset (Fin M)).powersetCard M₀
  let R_of : Finset (Fin M) → Set (Set.Icc (0 : ℝ) 1) := fun I ↦ ⋃ i ∈ I, S' i
  have hR_meas : ∀ I : Finset (Fin M), MeasurableSet (R_of I) :=
    fun I ↦ Finset.measurableSet_biUnion I fun i _ ↦ measurable_subtype_coe (hS_meas i)
  let A_out : Set (TestSample X Y N_ℓ N_u) := {ω | T.output A ω = true}
  have hA_meas : MeasurableSet A_out := (T.measurable_output' A) (measurableSet_singleton true)
  let E : Finset (Fin M) → Set (TestSample X Y N_ℓ N_u) :=
    fun I ↦ {ω | eventAvoidSeed T A n ω (R_of I)}
  have hI_bound : ∀ I ∈ F, (testMeasure P N_ℓ N_u).real (A_out ∩ E I) ≤ α := by
    intro I hI; classical
    have hI_card : I.card = M₀ := (Finset.mem_powersetCard.mp hI).2
    have hU_sub : (⋃ i ∈ I, S i) ⊆ Set.Icc (0 : ℝ) 1 := Set.iUnion₂_subset fun i _ ↦ hS_sub i
    have hU_meas : MeasurableSet (⋃ i ∈ I, S i) :=
      Finset.measurableSet_biUnion I fun i _ ↦ hS_meas i
    have hR_pre : R_of I = Subtype.val ⁻¹' (⋃ i ∈ I, S i) := by ext ξ; simp [R_of, S']
    have hR_prob : unitUniform.real (R_of I) = (M₀ : ℝ) / (M : ℝ) := by
      rw [hR_pre, unitUniform_real_apply (measurable_subtype_coe hU_meas),
        Subtype.image_preimage_coe, Set.inter_eq_right.mpr hU_sub, Measure.real_def,
        measure_biUnion_finset (fun i _ j _ hij ↦ hS_disj hij) (fun i _ ↦ hS_meas i)]
      simp only [hS_vol, Finset.sum_const, hI_card, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.toReal_ofReal (by positivity), mul_one_div]
    have hpart_compl : ((⋃ i ∈ I, S i)ᶜ) ∩ Set.Icc (0 : ℝ) 1 = ⋃ i ∈ Iᶜ, S i := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_compl,
        not_exists]
      refine ⟨fun ⟨hx_not, hx_Icc⟩ ↦ ?_,
        fun ⟨j, hj_not, hj⟩ ↦ ⟨fun i hiI hi ↦ hj_not ?_, hS_sub j hj⟩⟩
      · rw [← hS_union, Set.mem_iUnion] at hx_Icc
        rcases hx_Icc with ⟨j, hj⟩; exact ⟨j, fun hjI ↦ hx_not j hjI hj, hj⟩
      · have hij : i = j := by_contra fun hne ↦ Set.disjoint_left.mp (hS_disj hne) hi hj
        exact hij ▸ hiI
    have hRc_int : ∫ ξ in (R_of I)ᶜ, condInstabilityProb A P hn ε ξ ∂unitUniform =
        (1 - (M₀ : ℝ) / (M : ℝ)) * δ_star := by
      have hcompl_pre : (R_of I)ᶜ = Subtype.val ⁻¹' ((⋃ i ∈ I, S i)ᶜ) := by rw [hR_pre]; rfl
      rw [hcompl_pre, hint_pull _ hU_meas.compl, hpart_compl,
        integral_biUnion_finset Iᶜ (fun i _ ↦ hS_meas i) (fun i _ j _ hij ↦ hS_disj hij)
          (fun i _ ↦ hf_ext_int.mono_set (hS_sub i))]
      rw [Finset.sum_congr rfl fun i (_ : i ∈ Iᶜ) ↦ by rw [hS_int i, hint_Icc],
        Finset.sum_const, nsmul_eq_mul, ← mul_assoc, Finset.card_compl,
        Fintype.card_fin, hI_card, Nat.cast_sub (by omega : M₀ ≤ M), mul_one_div, sub_div,
        div_self hM_pos.ne']
    exact lem_Btrain T hn hstab hT (hR_meas I) (by
      rw [hR_prob, hRc_int]
      linarith [mul_lt_mul_of_pos_right hq_lt h1_star, div_mul_cancel₀ (δ - δ_star) h1_star.ne'])
  have hgood : ∀ ω ∈ A_out, (((M - K).choose M₀ : ℕ) : ℝ) ≤
      ∑ I ∈ F, (E I).indicator (fun _ ↦ (1 : ℝ)) ω := by
    classical
    intro ω _
    have hmem_part : ∀ ξ : Set.Icc (0 : ℝ) 1, ∃ i : Fin M, (ξ : ℝ) ∈ S i :=
      fun ξ ↦ Set.mem_iUnion.mp (by rw [hS_union]; exact ξ.2)
    let idxOf : Set.Icc (0 : ℝ) 1 → Fin M := fun ξ ↦ (hmem_part ξ).choose
    have hidxOf_spec : ∀ (ξ : Set.Icc (0 : ℝ) 1) (i : Fin M), ξ ∈ S' i → i = idxOf ξ :=
      fun ξ i hξi ↦ by_contra fun hne ↦
        Set.disjoint_left.mp (hS_disj hne) hξi (hmem_part ξ).choose_spec
    let activeN : Finset ℕ := (Finset.range (T.roundCount A ω)).filter fun r ↦
      match T.queryAt A r ω with | some (D, _) => D.1 = n | none => False
    have hact_card : activeN.card ≤ K := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsum_le := T.sum_query_size_le_budget hB A ω activeN
        fun r hr ↦ Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hsum_eq : (activeN.card : ℝ) * (n : ℝ) = ∑ r ∈ activeN,
          (match T.queryAt A r ω with | some (D, _) => (D.1 : ℝ) | none => 0) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hcond := (Finset.mem_filter.mp hr).2
        cases hq : T.queryAt A r ω <;> rw [hq] at hcond
        · exact hcond.elim
        · exact (congrArg Nat.cast hcond).symm
      exact (Nat.le_floor_iff (div_nonneg hB hn_pos.le)).mpr
        ((le_div_iff₀ hn_pos).mpr (hsum_eq.trans_le hsum_le))
    let hitIdx : Finset (Fin M) := activeN.biUnion fun r ↦
      match T.queryAt A r ω with | some (_, ξ) => {idxOf ξ} | none => ∅
    have hhit_card : hitIdx.card ≤ K :=
      (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum (g := fun _ ↦ 1) fun r _ ↦ by
          cases T.queryAt A r ω <;> simp).trans (by simp))).trans hact_card
    let G := (Finset.univ \ hitIdx).powersetCard M₀
    have hG_sub : G ⊆ F.filter (fun I ↦ ω ∈ E I) := fun I hI ↦ by
      obtain ⟨hI_sdiff, hI_card⟩ := Finset.mem_powersetCard.mp hI
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI_card⟩, ?_⟩
      simp only [E, Set.mem_ofPred_eq, eventAvoidSeed_iff, R_of, Set.mem_iUnion]
      rintro r hr D ξ hq hDn ⟨i, hiI, hξi⟩
      have hi_eq := hidxOf_spec ξ i hξi; subst hi_eq
      exact (Finset.mem_sdiff.mp (hI_sdiff hiI)).2
        (Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hr, by simp [hq, hDn]⟩, by simp [hq]⟩)
    have hG_card : (M - K).choose M₀ ≤ G.card := by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ hitIdx),
        Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_le_choose M₀ (Nat.sub_le_sub_left hhit_card M)
    rw [sum_indicator_one_eq_card_filter]
    exact_mod_cast hG_card.trans (Finset.card_le_card hG_sub)
  have havg := measureReal_mul_le_sum_inter (testMeasure P N_ℓ N_u) hA_meas F
    (fun I _ ↦ measurableSet_eventAvoidSeed T A n (hR_meas I)) hgood hI_bound
  have hF_card : F.card = M.choose M₀ := by simp [F, Finset.card_powersetCard]
  rw [hF_card, ← testPower_def] at havg
  have hden_pos : (0 : ℝ) < (((M - K).choose M₀ : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by dsimp only [K]; omega)
  rwa [div_mul_eq_mul_div, le_div_iff₀ hden_pos, mul_comm]

/-- Computational power upper bound for any assumption-free valid black-box test under training
budget $B_{\mathrm{train}} \ge 0$: for every $(\epsilon, \delta)$-stable $(\mathcal{A}, P, n)$
with $\delta < 1$, the rejection probability satisfies
$\mathbb{P}_P\{\hat{T} = 1\} \le
\alpha ((1 - \delta^*_\epsilon) / (1 - \delta))^{B_{\mathrm{train}} / n}$. -/
theorem thm_limits_evaluate_random_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} (hB : 0 ≤ B_train) (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1)
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsAssumpFreeValid T n hn ε δ α) (N_ℓ N_u : ℕ) :
    testPower T A P N_ℓ N_u ≤
      α * ((1 - instabilityProb A P hn ε) / (1 - δ)) ^ (B_train / (n : ℝ)) := by
  have hα0 : 0 ≤ α := alpha_nonneg_of_valid P hn hδ hT
  let δ_star : ℝ := instabilityProb A P hn ε
  have hδ_star_le : δ_star ≤ δ := (isAlgStable_iff A P hn ε δ |>.mp hstab).2
  have h1_δ : 0 < 1 - δ := sub_pos.mpr hδ
  have h1_star : 0 < 1 - δ_star := by linarith
  let q : ℝ := (δ - δ_star) / (1 - δ_star)
  have hq0 : 0 ≤ q := div_nonneg (by linarith) h1_star.le
  have hq1 : q < 1 := (div_lt_one h1_star).mpr (by linarith)
  let K : ℕ := ⌊B_train / (n : ℝ)⌋₊
  have hlim_ratio := (tendsto_choose_div_choose_sub K hq0 hq1).mul_const α
  obtain ⟨M_min, hM_min⟩ := exists_nat_gt (((K + 1 : ℕ) : ℝ) / (1 - q))
  have hev : ∀ᶠ M : ℕ in Filter.atTop, testPower T A P N_ℓ N_u ≤
      ((M.choose (⌊(M : ℝ) * q⌋₊ + 1) : ℝ) /
        ((M - K).choose (⌊(M : ℝ) * q⌋₊ + 1) : ℝ)) * α := by
    filter_upwards [Filter.eventually_ge_atTop (max M_min 1)] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by have := le_of_max_le_right hM; positivity
    refine testPower_le_choose_ratio_mul hB T hn hδ hstab hT N_ℓ N_u M (⌊(M : ℝ) * q⌋₊ + 1)
      (le_of_max_le_right hM) (add_floor_mul_add_one_lt hq0 hq1 hM_min (le_of_max_le_left hM)).le
      ?_
    rw [lt_div_iff₀ hM_pos]; push_cast; linarith [Nat.lt_floor_add_one ((M : ℝ) * q)]
  have hle_K : testPower T A P N_ℓ N_u ≤ ((1 / (1 - q)) ^ K) * α := ge_of_tendsto hlim_ratio hev
  rw [show 1 / (1 - q) = (1 - δ_star) / (1 - δ) by
      dsimp only [q]; field_simp [h1_star.ne', h1_δ.ne']; ring,
    mul_comm, ← Real.rpow_natCast] at hle_K
  exact hle_K.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ((one_le_div h1_δ).mpr (by linarith))
      (Nat.floor_le (div_nonneg hB (Nat.cast_nonneg n)))) hα0)

/-! ### 4. Statistical Power Bounds and Unified Randomized Bound -/

/-- Statistical power upper bound due to limited labeled $\mathcal{Y}$-samples: when
$B_{\mathrm{train}} / |\mathcal{Y}| < 1$, any assumption-free valid black-box test satisfies
$\mathbb{P}_P\{\hat{T} = 1\} \le \alpha ((1 - \delta^*_\epsilon) / (1 - \delta))^{N_\ell / n} /
(1 - B_{\mathrm{train}} / |\mathcal{Y}|)$. -/
theorem thm_limits_evaluate_random_stat_Y {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {B_train : ℝ} (hB : 0 ≤ B_train)
    (hcardY : cardRatio B_train Y < 1) (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1)
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsAssumpFreeValid T n hn ε δ α) (N_ℓ N_u : ℕ) :
    testPower T A P N_ℓ N_u ≤
      α * (((1 - instabilityProb A P hn ε) / (1 - δ)) ^ ((N_ℓ : ℝ) / (n : ℝ)) /
        (1 - cardRatio B_train Y)) := by
  have : Nonempty Y := (nonempty_of_isProbabilityMeasure P).map Prod.snd
  rw [testPower_def, ← mul_div_assoc]
  exact measureReal_le_of_exists_hitFinset (testMeasure P N_ℓ N_u)
    ((T.measurable_output' A) (measurableSet_singleton true))
    (fun y ↦ by
      simpa only [eventAvoidY_iff] using measurableSet_eventAvoidCoord T A measurable_snd y)
    hcardY (fun ω _ ↦ exists_hitFinset_queryCoord hB T A Prod.snd ω)
    (fun y ↦ lem_Y T hn hδ hstab hT y)

/-- Statistical power upper bound due to limited $\mathcal{X}$-samples: when
$B_{\mathrm{train}} / |\mathcal{X}| < 1$ and $\delta + 1 / n < 1$, any assumption-free valid
black-box test satisfies
$\mathbb{P}_P\{\hat{T} = 1\} \le
\alpha ((1 - \delta^*_\epsilon) / (1 - (\delta + 1 / n)))^{(N_\ell + N_u) / n} /
(1 - B_{\mathrm{train}} / |\mathcal{X}|)$. -/
theorem thm_limits_evaluate_random_stat_X {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] {B_train : ℝ} (hB : 0 ≤ B_train)
    (hcardX : cardRatio B_train X < 1) (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδn : δ + 1 / (n : ℝ) < 1)
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsAssumpFreeValid T n hn ε δ α) (N_ℓ N_u : ℕ) :
    testPower T A P N_ℓ N_u ≤
      α * (((1 - instabilityProb A P hn ε) / (1 - (δ + 1 / (n : ℝ)))) ^
        (((N_ℓ + N_u : ℕ) : ℝ) / (n : ℝ)) / (1 - cardRatio B_train X)) := by
  have : Nonempty X := (nonempty_of_isProbabilityMeasure P).map Prod.fst
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ0 : 0 ≤ δ := (instabilityProb_nonneg A P hn ε).trans
    (isAlgStable_iff A P hn ε δ |>.mp hstab).2
  have hδ_lt1 : δ < 1 := by linarith [show 0 < 1 / (n : ℝ) by positivity]
  have hα0 : 0 ≤ α := alpha_nonneg_of_valid P hn hδ_lt1 hT
  have hexp_ge : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hδe_le : δ * (1 + 1 / (Real.exp 1 * (n : ℝ))) ≤ δ + 1 / (n : ℝ) := by
    have hdiv_le : δ / Real.exp 1 ≤ 1 := (div_le_one (Real.exp_pos 1)).mpr (by linarith)
    have hmul_le := mul_le_mul_of_nonneg_right hdiv_le (by positivity : 0 ≤ 1 / (n : ℝ))
    linarith [show δ * (1 + 1 / (Real.exp 1 * (n : ℝ))) =
      δ + (δ / Real.exp 1) * (1 / (n : ℝ)) by ring]
  have hδe_lt1 : δ * (1 + 1 / (Real.exp 1 * (n : ℝ))) < 1 := hδe_le.trans_lt hδn
  rw [testPower_def, ← mul_div_assoc]
  refine measureReal_le_of_exists_hitFinset (testMeasure P N_ℓ N_u)
    ((T.measurable_output' A) (measurableSet_singleton true))
    (fun x ↦ by
      simpa only [eventAvoidX_iff] using measurableSet_eventAvoidCoord T A measurable_fst x)
    hcardX (fun ω _ ↦ exists_hitFinset_queryCoord hB T A Prod.fst ω) fun x ↦ ?_
  refine (lem_X T hn hδe_lt1 hstab hT x).trans (mul_le_mul_of_nonneg_left ?_ hα0)
  have h1_star : 0 ≤ 1 - instabilityProb A P hn ε :=
    sub_nonneg.mpr (instabilityProb_le_one A P hn ε)
  exact Real.rpow_le_rpow (div_nonneg h1_star (sub_pos.mpr hδe_lt1).le)
    (div_le_div_of_nonneg_left h1_star (sub_pos.mpr hδn) (by linarith)) (by positivity)

private lemma thm_limits_evaluate_random_stat_X_zero {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass X] {B_train : ℝ} (hB : 0 ≤ B_train)
    (hcardX : cardRatio B_train X < 1) (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1)
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsAssumpFreeValid T n hn ε δ α) :
    testPower T A P 0 0 ≤ α / (1 - cardRatio B_train X) := by
  have : Nonempty X := (nonempty_of_isProbabilityMeasure P).map Prod.fst
  rw [testPower_def]
  exact measureReal_le_of_exists_hitFinset (testMeasure P 0 0)
    ((T.measurable_output' A) (measurableSet_singleton true))
    (fun x ↦ by
      simpa only [eventAvoidX_iff] using measurableSet_eventAvoidCoord T A measurable_fst x)
    hcardX (fun ω _ ↦ exists_hitFinset_queryCoord hB T A Prod.fst ω)
    (fun x ↦ lem_X_at_zero_samples T hn hδ hstab hT x)

/-- Monotonicity helper combining two `ℝ≥0∞` upper bounds with a shared left factor. -/
theorem le_mul_min_ennreal {x a b c : ℝ≥0∞} (hb : x ≤ a * b) (hc : x ≤ a * c) :
    x ≤ a * min b c := by
  rcases le_total b c with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- Extended-real wrapper converting conditional `c < 1` division bounds into unconditional
`ennrealDivOrTop` bounds with denominator `1 - min c 1`. -/
theorem ofReal_le_mul_ennrealDivOrTop {p α num c : ℝ} (hα : 0 < α) (hnum : 0 < num)
    (h : c < 1 → p ≤ α * (num / (1 - c))) :
    ENNReal.ofReal p ≤ ENNReal.ofReal α * ennrealDivOrTop num (1 - min c 1) := by
  by_cases hc : c < 1
  · rw [min_eq_left hc.le, ennrealDivOrTop_eq_ofReal_div (sub_pos.mpr hc),
      ← ENNReal.ofReal_mul hα.le]
    exact ENNReal.ofReal_le_ofReal (h hc)
  · rw [min_eq_right (not_lt.mp hc), sub_self, ennrealDivOrTop_eq_top hnum le_rfl,
      ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hα)]
    exact le_top

/-- Unified power upper bounds for assumption-free valid black-box tests over general symmetric
algorithms under computational training budget $B_{\mathrm{train}} \ge 0$: the computational bound
$\alpha ((1 - \delta^*_\epsilon) / (1 - \delta))^{B_{\mathrm{train}} / n}$ and the extended-real
minimum of the $\mathcal{Y}$-sample and $\mathcal{X}$-sample statistical bounds with
$\widetilde{\delta} = \min(\delta + 1 / n, 1)$. -/
theorem thm_limits_evaluate_random {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {B_train : ℝ} (hB : 0 ≤ B_train) (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1) (hα : 0 < α)
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsAssumpFreeValid T n hn ε δ α) (N_ℓ N_u : ℕ) :
    testPower T A P N_ℓ N_u ≤
      α * ((1 - instabilityProb A P hn ε) / (1 - δ)) ^ (B_train / (n : ℝ)) ∧
    ENNReal.ofReal (testPower T A P N_ℓ N_u) ≤
      ENNReal.ofReal α * min
        (ennrealDivOrTop
          (((1 - instabilityProb A P hn ε) / (1 - δ)) ^ ((N_ℓ : ℝ) / (n : ℝ)))
          (1 - min (cardRatio B_train Y) 1))
        ((ennrealDivOrTop (1 - instabilityProb A P hn ε)
            (1 - min (δ + 1 / (n : ℝ)) 1)) ^ (((N_ℓ + N_u : ℕ) : ℝ) / (n : ℝ)) /
          ENNReal.ofReal (1 - min (cardRatio B_train X) 1)) := by
  refine ⟨thm_limits_evaluate_random_comp hB T hn hδ hstab hT N_ℓ N_u, ?_⟩
  have h1_δ : 0 < 1 - δ := sub_pos.mpr hδ
  have h1_star : 0 < 1 - instabilityProb A P hn ε :=
    by linarith [(isAlgStable_iff A P hn ε δ |>.mp hstab).2]
  refine le_mul_min_ennreal ?_ ?_
  · exact ofReal_le_mul_ennrealDivOrTop hα (Real.rpow_pos_of_pos (div_pos h1_star h1_δ) _)
      fun hcY ↦ thm_limits_evaluate_random_stat_Y hB hcY T hn hδ hstab hT N_ℓ N_u
  · by_cases hδn : δ + 1 / (n : ℝ) < 1
    · have h1_tilde : 0 < 1 - (δ + 1 / (n : ℝ)) := sub_pos.mpr hδn
      have hnum_eq : (ennrealDivOrTop (1 - instabilityProb A P hn ε)
          (1 - min (δ + 1 / (n : ℝ)) 1)) ^ (((N_ℓ + N_u : ℕ) : ℝ) / (n : ℝ)) /
          ENNReal.ofReal (1 - min (cardRatio B_train X) 1) =
          ennrealDivOrTop (((1 - instabilityProb A P hn ε) / (1 - (δ + 1 / (n : ℝ)))) ^
            (((N_ℓ + N_u : ℕ) : ℝ) / (n : ℝ))) (1 - min (cardRatio B_train X) 1) := by
        rw [min_eq_left hδn.le, ennrealDivOrTop_eq_ofReal_div h1_tilde,
          ENNReal.ofReal_rpow_of_pos (div_pos h1_star h1_tilde), ennrealDivOrTop_def]
      rw [hnum_eq]
      exact ofReal_le_mul_ennrealDivOrTop hα (Real.rpow_pos_of_pos (div_pos h1_star h1_tilde) _)
        fun hcX ↦ thm_limits_evaluate_random_stat_X hB hcX T hn hδn hstab hT N_ℓ N_u
    · rw [min_eq_right (not_lt.mp hδn), sub_self, ennrealDivOrTop_eq_top h1_star le_rfl]
      by_cases hN0 : N_ℓ + N_u = 0
      · have hNl : N_ℓ = 0 := by omega
        have hNu : N_u = 0 := by omega
        subst hNl hNu; simp only [Nat.add_zero, Nat.cast_zero, zero_div, ENNReal.rpow_zero]
        rw [show (1 : ℝ≥0∞) / ENNReal.ofReal (1 - min (cardRatio B_train X) 1) =
          ennrealDivOrTop 1 (1 - min (cardRatio B_train X) 1) by
            rw [ennrealDivOrTop_def, ENNReal.ofReal_one]]
        refine ofReal_le_mul_ennrealDivOrTop hα zero_lt_one fun hcX ↦ ?_
        rw [mul_one_div]; exact thm_limits_evaluate_random_stat_X_zero hB hcX T hn hδ hstab hT
      · have hexp_pos : 0 < ((N_ℓ + N_u : ℕ) : ℝ) / (n : ℝ) :=
          div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)) (Nat.cast_pos.mpr hn)
        rw [ENNReal.top_rpow_of_pos hexp_pos, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top,
          ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hα)]
        exact le_top

/-- Unlimited-budget specialization on infinite response space $\mathcal{Y}$: for any finite-time
assumption-free valid black-box test under budget $B_{\mathrm{train}} \ge 0$ and any
$(\epsilon, \delta)$-stable $(\mathcal{A}, P, n)$ with $\delta < 1$,
$\mathbb{P}_P\{\hat{T} = 1\} \le \alpha ((1 - \delta^*_\epsilon) / (1 - \delta))^{N_\ell / n}$. -/
theorem thm_limits_evaluate_random_infinite_Y {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Infinite Y]
    {B_train : ℝ} (hB : 0 ≤ B_train) (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1)
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsAssumpFreeValid T n hn ε δ α) (N_ℓ N_u : ℕ) :
    testPower T A P N_ℓ N_u ≤
      α * ((1 - instabilityProb A P hn ε) / (1 - δ)) ^ ((N_ℓ : ℝ) / (n : ℝ)) := by
  have h := thm_limits_evaluate_random_stat_Y hB
    (by rw [cardRatio_of_infinite]; exact zero_lt_one) T hn hδ hstab hT N_ℓ N_u
  rwa [cardRatio_of_infinite, sub_zero, div_one] at h

/-- Unlimited-budget specialization on infinite feature space $\mathcal{X}$: when
$\delta + 1 / n < 1$, for any finite-time assumption-free valid black-box test under budget
$B_{\mathrm{train}} \ge 0$ and any $(\epsilon, \delta)$-stable $(\mathcal{A}, P, n)$,
$\mathbb{P}_P\{\hat{T} = 1\} \le
\alpha ((1 - \delta^*_\epsilon) / (1 - (\delta + 1 / n)))^{(N_\ell + N_u) / n}$. -/
theorem thm_limits_evaluate_random_infinite_X {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass X] [Infinite X]
    {B_train : ℝ} (hB : 0 ≤ B_train) (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδn : δ + 1 / (n : ℝ) < 1)
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsAssumpFreeValid T n hn ε δ α) (N_ℓ N_u : ℕ) :
    testPower T A P N_ℓ N_u ≤
      α * ((1 - instabilityProb A P hn ε) / (1 - (δ + 1 / (n : ℝ)))) ^
        (((N_ℓ + N_u : ℕ) : ℝ) / (n : ℝ)) := by
  have h := thm_limits_evaluate_random_stat_X hB
    (by rw [cardRatio_of_infinite]; exact zero_lt_one) T hn hδn hstab hT N_ℓ N_u
  rwa [cardRatio_of_infinite, sub_zero, div_one] at h

end Papers.arxiv_2405_15107
