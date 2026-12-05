module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "The (n,k) game with
   heterogeneous agents", arXiv:2409.09364, https://arxiv.org/abs/2409.09364. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09364.Basic
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Asynchronous Majority-Follower and Minority-Follower Dynamics in the $(n, k)$ Game

This module formalizes the supermartingale, submartingale, finite-time stabilization, and
non-decision probability bound results for the asynchronous $(n, k)$ game with rejectors,
consentors, and majority or minority followers.

## Main declarations

- `Papers.arxiv_2409_09364.disagreementSum_update_majority_le` /
  `Papers.arxiv_2409_09364.disagreementSum_le_update_minority`: single-step monotonicity of
  pairwise disagreements under majority and minority opinion updates.
- `Papers.arxiv_2409_09364.disagreementSum_supermartingale`: `W_t` is a supermartingale when
  all non-stubborn agents are majority followers.
- `Papers.arxiv_2409_09364.disagreementSum_submartingale`: `W_t` is a submartingale when all
  non-stubborn agents are minority followers.
- `Papers.arxiv_2409_09364.ae_eventually_eq_of_majorityFollower` /
  `Papers.arxiv_2409_09364.ae_eventually_eq_of_minorityFollower`: almost-sure finite-time
  stabilization of all agents' opinions (Lemma `lemma:T finite`).
- `Papers.arxiv_2409_09364.majorityFollower_not_decided_prob_le`: upper bound on the
  probability that no decision is reached in finite time with rejectors, consentors, and at least
  two majority followers (Theorem `Thm:majority follower`).

## Source correspondence

- `main.tex`, Theorem `Thm:majority follower` (lines 108–113).
- `main.tex`, Lemma `lemma:T finite` (lines 195–205).
- `main.tex`, Proof of Theorem `Thm:majority follower`
  (lines 226–246).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_09364

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

public section

/-! ### Single-Step Disagreement Monotonicity -/

private lemma sum_ne_sub_eq_card_sub_card {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i,
      ((if x i ≠ x j then (1 : ℝ) else 0) - (if x i = x j then (1 : ℝ) else 0))) =
      if x i = true then
        (((Finset.univ.erase i).filter fun j ↦ x j = false).card : ℝ) -
          (((Finset.univ.erase i).filter fun j ↦ x j = true).card : ℝ)
      else
        (((Finset.univ.erase i).filter fun j ↦ x j = true).card : ℝ) -
          (((Finset.univ.erase i).filter fun j ↦ x j = false).card : ℝ) := by
  rw [Finset.sum_sub_distrib]
  cases hxi : x i
  · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq]
    have h1 : (∑ j ∈ Finset.univ.erase i, if ¬false = x j then (1 : ℝ) else 0) =
        (((Finset.univ.erase i).filter fun j ↦ x j = true).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases x j <;> simp
    have h0 : (∑ j ∈ Finset.univ.erase i, if false = x j then (1 : ℝ) else 0) =
        (((Finset.univ.erase i).filter fun j ↦ x j = false).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases x j <;> simp
    rw [h1, h0]
  · simp only [↓reduceIte, ne_eq]
    have h0 : (∑ j ∈ Finset.univ.erase i, if ¬true = x j then (1 : ℝ) else 0) =
        (((Finset.univ.erase i).filter fun j ↦ x j = false).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases x j <;> simp
    have h1 : (∑ j ∈ Finset.univ.erase i, if true = x j then (1 : ℝ) else 0) =
        (((Finset.univ.erase i).filter fun j ↦ x j = true).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases x j <;> simp
    rw [h0, h1]

/-- Updating a single agent via `majorityUpdate` never increases `disagreementSum`. -/
theorem disagreementSum_update_majority_le {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    disagreementSum (Function.update x i (majorityUpdate x i)) ≤ disagreementSum x := by
  have hdiff := disagreementSum_sub_succ_eq x i (majorityUpdate x i)
  suffices hnonneg :
      0 ≤ disagreementSum x - disagreementSum (Function.update x i (majorityUpdate x i)) by
    linarith
  rw [hdiff]
  by_cases hchg : x i = majorityUpdate x i
  · simp [hchg]
  · have hne : (if x i ≠ majorityUpdate x i then (1 : ℝ) else 0) = 1 := by
      split_ifs with h <;> simp_all
    simp only [hne, mul_one, sum_ne_sub_eq_card_sub_card]
    rw [majorityUpdate_def] at hchg
    dsimp only at hchg
    cases hxi : x i <;> simp only [hxi, Bool.false_eq_true, ↓reduceIte] at hchg ⊢
    · split_ifs at hchg with hlt1 hlt2
      · have hcast : (((Finset.univ.erase i).filter fun j ↦ x j = false).card : ℝ) <
            (((Finset.univ.erase i).filter fun j ↦ x j = true).card : ℝ) :=
          Nat.cast_lt.mpr hlt1
        linarith
      · cases hchg rfl
      · cases hchg rfl
    · split_ifs at hchg with hlt1 hlt2
      · cases hchg rfl
      · have hcast : (((Finset.univ.erase i).filter fun j ↦ x j = true).card : ℝ) <
            (((Finset.univ.erase i).filter fun j ↦ x j = false).card : ℝ) :=
          Nat.cast_lt.mpr hlt2
        linarith
      · cases hchg rfl

/-- When `majorityUpdate x i ≠ x i`, `disagreementCount` strictly decreases by at least `2`. -/
theorem disagreementCount_update_majority_add_two_le {n : ℕ} (x : Fin n → Bool) (i : Fin n)
    (hchg : majorityUpdate x i ≠ x i) :
    disagreementCount (Function.update x i (majorityUpdate x i)) + 2 ≤ disagreementCount x := by
  have hreal :
      2 ≤ disagreementSum x - disagreementSum (Function.update x i (majorityUpdate x i)) := by
    rw [disagreementSum_sub_succ_eq]
    have hne : (if x i ≠ majorityUpdate x i then (1 : ℝ) else 0) = 1 := by
      split_ifs with h <;> simp_all
    simp only [hne, mul_one, sum_ne_sub_eq_card_sub_card]
    rw [majorityUpdate_def] at hchg
    dsimp only at hchg
    cases hxi : x i <;> simp only [hxi, Bool.false_eq_true, ↓reduceIte] at hchg ⊢
    · split_ifs at hchg with hlt1 hlt2
      · have hle : ((Finset.univ.erase i).filter fun j ↦ x j = false).card + 1 ≤
            ((Finset.univ.erase i).filter fun j ↦ x j = true).card := hlt1
        have hcast : (((Finset.univ.erase i).filter fun j ↦ x j = false).card : ℝ) + 1 ≤
            (((Finset.univ.erase i).filter fun j ↦ x j = true).card : ℝ) := by exact_mod_cast hle
        linarith
      · cases hchg rfl
      · cases hchg rfl
    · split_ifs at hchg with hlt1 hlt2
      · cases hchg rfl
      · have hle : ((Finset.univ.erase i).filter fun j ↦ x j = true).card + 1 ≤
            ((Finset.univ.erase i).filter fun j ↦ x j = false).card := hlt2
        have hcast : (((Finset.univ.erase i).filter fun j ↦ x j = true).card : ℝ) + 1 ≤
            (((Finset.univ.erase i).filter fun j ↦ x j = false).card : ℝ) := by exact_mod_cast hle
        linarith
      · cases hchg rfl
  simp only [disagreementSum_eq_natCast] at hreal
  exact_mod_cast (by linarith :
    (disagreementCount (Function.update x i (majorityUpdate x i)) : ℝ) + 2 ≤
      (disagreementCount x : ℝ))

/-- Updating a single agent via `minorityUpdate` never decreases `disagreementSum`. -/
theorem disagreementSum_le_update_minority {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    disagreementSum x ≤ disagreementSum (Function.update x i (minorityUpdate x i)) := by
  have hdiff := disagreementSum_sub_succ_eq x i (minorityUpdate x i)
  suffices hnonpos :
      disagreementSum x - disagreementSum (Function.update x i (minorityUpdate x i)) ≤ 0 by
    linarith
  rw [hdiff]
  by_cases hchg : x i = minorityUpdate x i
  · simp [hchg]
  · have hne : (if x i ≠ minorityUpdate x i then (1 : ℝ) else 0) = 1 := by
      split_ifs with h <;> simp_all
    simp only [hne, mul_one, sum_ne_sub_eq_card_sub_card]
    rw [minorityUpdate_def] at hchg
    dsimp only at hchg
    cases hxi : x i <;> simp only [hxi, Bool.false_eq_true, ↓reduceIte] at hchg ⊢
    · split_ifs at hchg with hlt1 hlt2
      · have hcast : (((Finset.univ.erase i).filter fun j ↦ x j = true).card : ℝ) <
            (((Finset.univ.erase i).filter fun j ↦ x j = false).card : ℝ) :=
          Nat.cast_lt.mpr hlt1
        linarith
      · cases hchg rfl
      · cases hchg rfl
    · split_ifs at hchg with hlt1 hlt2
      · cases hchg rfl
      · have hcast : (((Finset.univ.erase i).filter fun j ↦ x j = false).card : ℝ) <
            (((Finset.univ.erase i).filter fun j ↦ x j = true).card : ℝ) :=
          Nat.cast_lt.mpr hlt2
        linarith
      · cases hchg rfl

/-- When `minorityUpdate x i ≠ x i`, `disagreementCount` strictly increases by at least `2`. -/
theorem disagreementCount_add_two_le_update_minority {n : ℕ} (x : Fin n → Bool) (i : Fin n)
    (hchg : minorityUpdate x i ≠ x i) :
    disagreementCount x + 2 ≤ disagreementCount (Function.update x i (minorityUpdate x i)) := by
  have hreal :
      disagreementSum x - disagreementSum (Function.update x i (minorityUpdate x i)) ≤ -2 := by
    rw [disagreementSum_sub_succ_eq]
    have hne : (if x i ≠ minorityUpdate x i then (1 : ℝ) else 0) = 1 := by
      split_ifs with h <;> simp_all
    simp only [hne, mul_one, sum_ne_sub_eq_card_sub_card]
    rw [minorityUpdate_def] at hchg
    dsimp only at hchg
    cases hxi : x i <;> simp only [hxi, Bool.false_eq_true, ↓reduceIte] at hchg ⊢
    · split_ifs at hchg with hlt1 hlt2
      · have hle : ((Finset.univ.erase i).filter fun j ↦ x j = true).card + 1 ≤
            ((Finset.univ.erase i).filter fun j ↦ x j = false).card := hlt1
        have hcast : (((Finset.univ.erase i).filter fun j ↦ x j = true).card : ℝ) + 1 ≤
            (((Finset.univ.erase i).filter fun j ↦ x j = false).card : ℝ) := by exact_mod_cast hle
        linarith
      · cases hchg rfl
      · cases hchg rfl
    · split_ifs at hchg with hlt1 hlt2
      · cases hchg rfl
      · have hle : ((Finset.univ.erase i).filter fun j ↦ x j = false).card + 1 ≤
            ((Finset.univ.erase i).filter fun j ↦ x j = true).card := hlt2
        have hcast : (((Finset.univ.erase i).filter fun j ↦ x j = false).card : ℝ) + 1 ≤
            (((Finset.univ.erase i).filter fun j ↦ x j = true).card : ℝ) := by exact_mod_cast hle
        linarith
      · cases hchg rfl
  simp only [disagreementSum_eq_natCast] at hreal
  exact_mod_cast (by linarith :
    (disagreementCount x : ℝ) + 2 ≤
      (disagreementCount (Function.update x i (minorityUpdate x i)) : ℝ))

/-! ### Stubborn-Agent Invariance and Absorbing Markov Chain Structure -/

/-- Configuration predicate asserting that every rejector holds `false` and every consentor holds
`true`. -/
@[expose] def StubbornAligned {n : ℕ} (roles : Fin n → AgentRole) (x : Fin n → Bool) : Prop :=
  (∀ i : Fin n, roles i = .rejector → x i = false) ∧
    (∀ i : Fin n, roles i = .consentor → x i = true)

theorem stubbornAligned_def {n : ℕ} (roles : Fin n → AgentRole) (x : Fin n → Bool) :
    StubbornAligned roles x =
      ((∀ i : Fin n, roles i = .rejector → x i = false) ∧
        (∀ i : Fin n, roles i = .consentor → x i = true)) :=
  rfl

@[simp, grind =]
theorem stubbornAligned_iff {n : ℕ} (roles : Fin n → AgentRole) (x : Fin n → Bool) :
    StubbornAligned roles x ↔
      ((∀ i : Fin n, roles i = .rejector → x i = false) ∧
        (∀ i : Fin n, roles i = .consentor → x i = true)) :=
  Iff.rfl

private lemma integral_toMeasure_pmf {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (f : α → ℝ) :
    ∫ y, f y ∂p.toMeasure = ∑ y : α, (p y).toReal * f y := by
  rw [integral_fintype]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), smul_eq_mul]
  · exact Integrable.of_finite

private lemma initOpinionPMF_eq_zero_of_not_stubbornAligned {n : ℕ} (roles : Fin n → AgentRole)
    {x : Fin n → Bool} (hx : ¬StubbornAligned roles x) :
    initOpinionPMF roles x = 0 := by
  rw [stubbornAligned_iff, not_and_or] at hx
  rw [initOpinionPMF_apply]
  rcases hx with hr | hc
  · push Not at hr
    obtain ⟨i, hri, hxi⟩ := hr
    have hxt : x i = true := Bool.eq_true_of_not_eq_false hxi
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hri, hxt]
  · push Not at hc
    obtain ⟨i, hci, hxi⟩ := hc
    have hxf : x i = false := Bool.eq_false_of_not_eq_true hxi
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hci, hxf]

private lemma ae_stubbornAligned_initOpinionPMF {n : ℕ} (roles : Fin n → AgentRole) :
    ∀ᵐ x ∂(initOpinionPMF roles).toMeasure, StubbornAligned roles x := by
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff, Set.disjoint_left]
  · intro x hsupp hx
    exact hsupp (initOpinionPMF_eq_zero_of_not_stubbornAligned roles hx)
  · exact (Set.toFinite _).measurableSet

private lemma asyncStepPMF_eq_zero_of_not_stubbornAligned {n : ℕ} (hn : 2 ≤ n)
    (roles : Fin n → AgentRole) {x y : Fin n → Bool}
    (hx : StubbornAligned roles x) (hy : ¬StubbornAligned roles y) :
    asyncStepPMF hn roles x y = 0 := by
  rw [asyncStepPMF_def, PMF.bind_apply,
    tsum_eq_sum (s := Finset.univ) (fun i hi ↦ (hi (Finset.mem_univ i)).elim)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  suffices hzero : ((agentUpdatePMF hn (roles i) x i).map (Function.update x i)) y = 0 by
    simp [hzero]
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) (fun b hb ↦ (hb (Finset.mem_univ b)).elim)]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hby : y = Function.update x i b
  · subst hby
    suffices hpmf : agentUpdatePMF hn (roles i) x i b = 0 by simp [hpmf]
    cases hri : roles i with
    | rejector =>
      have hb_ne : b ≠ false := by
        intro hb0; subst hb0
        apply hy
        refine ⟨fun j hrj ↦ ?_, fun j hcj ↦ ?_⟩
        · by_cases hji : j = i
          · subst hji; simp
          · rw [Function.update_of_ne hji]; exact hx.1 j hrj
        · have hji : j ≠ i := fun h ↦ by subst h; simp [hri] at hcj
          rw [Function.update_of_ne hji]; exact hx.2 j hcj
      simp [hb_ne]
    | consentor =>
      have hb_ne : b ≠ true := by
        intro hb1; subst hb1
        apply hy
        refine ⟨fun j hrj ↦ ?_, fun j hcj ↦ ?_⟩
        · have hji : j ≠ i := fun h ↦ by subst h; simp [hri] at hrj
          rw [Function.update_of_ne hji]; exact hx.1 j hrj
        · by_cases hji : j = i
          · subst hji; simp
          · rw [Function.update_of_ne hji]; exact hx.2 j hcj
      simp [hb_ne]
    | randomFollower | majorityFollower | minorityFollower =>
      exfalso
      apply hy
      refine ⟨fun j hrj ↦ ?_, fun j hcj ↦ ?_⟩
      · have hji : j ≠ i := fun h ↦ by subst h; simp [hri] at hrj
        rw [Function.update_of_ne hji]; exact hx.1 j hrj
      · have hji : j ≠ i := fun h ↦ by subst h; simp [hri] at hcj
        rw [Function.update_of_ne hji]; exact hx.2 j hcj
  · simp [hby]

private lemma markovChainLaw_ae_stubbornAligned {n : ℕ} (hn : 2 ≤ n)
    (roles : Fin n → AgentRole) (t : ℕ) :
    ∀ᵐ ω ∂markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles),
      StubbornAligned roles (ω t) := by
  let μ := markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)
  suffices h : ∀ t : ℕ, ∀ᵐ ω ∂μ, StubbornAligned roles (ω t) from h t
  intro k
  induction k with
  | zero =>
    have hmap : μ.map (fun ω : ℕ → Fin n → Bool ↦ ω 0) = (initOpinionPMF roles).toMeasure :=
      markovChainLaw_map_eval_zero _ _
    rw [ae_iff] at *
    have hpre : (fun ω : ℕ → Fin n → Bool ↦ ω 0) ⁻¹'
        {x : Fin n → Bool | ¬StubbornAligned roles x} =
        {ω : ℕ → Fin n → Bool | ¬StubbornAligned roles (ω 0)} := rfl
    rw [← hpre, ← Measure.map_apply (measurable_pi_apply 0) (Set.toFinite _).measurableSet, hmap]
    exact ae_stubbornAligned_initOpinionPMF roles
  | succ k ih =>
    have hstep := markovChainLaw_map_eval_succ (initOpinionPMF roles).toMeasure
      (asyncKernel hn roles) k
    rw [ae_iff] at ih ⊢
    have hpre : (fun ω : ℕ → Fin n → Bool ↦ ω (k + 1)) ⁻¹'
        {y : Fin n → Bool | ¬StubbornAligned roles y} =
        {ω : ℕ → Fin n → Bool | ¬StubbornAligned roles (ω (k + 1))} := rfl
    rw [← hpre, ← Measure.map_apply (measurable_pi_apply (k + 1)) (Set.toFinite _).measurableSet,
      hstep, Measure.bind_apply (Set.toFinite _).measurableSet (asyncKernel hn roles).aemeasurable,
      lintegral_countable', tsum_eq_zero_iff]
    intro x
    by_cases hx : StubbornAligned roles x
    · have hk_zero : asyncKernel hn roles x {y | ¬StubbornAligned roles y} = 0 := by
        rw [asyncKernel_apply, PMF.toMeasure_apply_eq_zero_iff, Set.disjoint_left]
        · intro y hsupp hy
          exact hsupp (asyncStepPMF_eq_zero_of_not_stubbornAligned hn roles hx hy)
        · exact (Set.toFinite _).measurableSet
      rw [hk_zero, zero_mul]
    · have hmeas_zero : (μ.map (fun ω : ℕ → Fin n → Bool ↦ ω k)) {x} = 0 := by
        refine measure_mono_null
          (Set.singleton_subset_iff.mpr (show x ∈ {y | ¬StubbornAligned roles y} from hx)) ?_
        rw [Measure.map_apply (measurable_pi_apply k) (Set.toFinite _).measurableSet]
        exact ih
      rw [hmeas_zero, mul_zero]

private lemma asyncStepPMF_pos_of_agentUpdate {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (x : Fin n → Bool) (i : Fin n) (b : Bool)
    (hb : agentUpdatePMF hn (roles i) x i b ≠ 0) :
    0 < asyncStepPMF hn roles x (Function.update x i b) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [pos_iff_ne_zero]
  intro hzero
  rw [asyncStepPMF_def, PMF.bind_apply,
    tsum_eq_sum (s := Finset.univ) (fun j hj ↦ (hj (Finset.mem_univ j)).elim),
    Finset.sum_eq_zero_iff] at hzero
  have hi := hzero i (Finset.mem_univ i)
  rw [mul_eq_zero] at hi
  rcases hi with hunif | hmap
  · simp [PMF.uniformFintype_apply] at hunif
  · rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) (fun c hc ↦ (hc (Finset.mem_univ c)).elim),
      Finset.sum_eq_zero_iff] at hmap
    have hb0 := hmap b (Finset.mem_univ b)
    simp only [↓reduceIte] at hb0
    exact hb hb0

/-- At an absorbing state of `asyncKernel`, every rejector holds `false`. -/
theorem IsAbsorbingState.rejector_eq_false {n : ℕ} {hn : 2 ≤ n} {roles : Fin n → AgentRole}
    {x : Fin n → Bool} (hx : (asyncKernel hn roles).IsAbsorbingState x)
    {i : Fin n} (hri : roles i = .rejector) : x i = false := by
  by_contra hne
  have hxt : x i = true := Bool.eq_true_of_not_eq_false hne
  have hy_ne : Function.update x i false ≠ x := by
    intro h
    have := congrFun h i
    simp [hxt] at this
  have hpos := asyncStepPMF_pos_of_agentUpdate hn roles x i false (by simp [hri])
  have habs : asyncKernel hn roles x {Function.update x i false} = 0 := by
    rw [hx.apply_eq, Measure.dirac_apply' x (measurableSet_singleton _)]
    simp [hy_ne]
  rw [asyncKernel_def, Kernel.ofPMF_apply_singleton] at habs
  exact hpos.ne' habs

/-- At an absorbing state of `asyncKernel`, every consentor holds `true`. -/
theorem IsAbsorbingState.consentor_eq_true {n : ℕ} {hn : 2 ≤ n} {roles : Fin n → AgentRole}
    {x : Fin n → Bool} (hx : (asyncKernel hn roles).IsAbsorbingState x)
    {i : Fin n} (hci : roles i = .consentor) : x i = true := by
  by_contra hne
  have hxf : x i = false := Bool.eq_false_of_not_eq_true hne
  have hy_ne : Function.update x i true ≠ x := by
    intro h
    have := congrFun h i
    simp [hxf] at this
  have hpos := asyncStepPMF_pos_of_agentUpdate hn roles x i true (by simp [hci])
  have habs : asyncKernel hn roles x {Function.update x i true} = 0 := by
    rw [hx.apply_eq, Measure.dirac_apply' x (measurableSet_singleton _)]
    simp [hy_ne]
  rw [asyncKernel_def, Kernel.ofPMF_apply_singleton] at habs
  exact hpos.ne' habs

/-- At an absorbing state of `asyncKernel`, every majority follower is at a fixed point of
`majorityUpdate`. -/
theorem IsAbsorbingState.majorityUpdate_eq {n : ℕ} {hn : 2 ≤ n} {roles : Fin n → AgentRole}
    {x : Fin n → Bool} (hx : (asyncKernel hn roles).IsAbsorbingState x)
    {i : Fin n} (hmi : roles i = .majorityFollower) : majorityUpdate x i = x i := by
  by_contra hne
  have hy_ne : Function.update x i (majorityUpdate x i) ≠ x := by
    intro h
    have := congrFun h i
    simp [hne] at this
  have hpos := asyncStepPMF_pos_of_agentUpdate hn roles x i (majorityUpdate x i)
    (by simp [hmi])
  have habs : asyncKernel hn roles x {Function.update x i (majorityUpdate x i)} = 0 := by
    rw [hx.apply_eq, Measure.dirac_apply' x (measurableSet_singleton _)]
    simp [hy_ne]
  rw [asyncKernel_def, Kernel.ofPMF_apply_singleton] at habs
  exact hpos.ne' habs

/-- At an absorbing state of `asyncKernel`, every minority follower is at a fixed point of
`minorityUpdate`. -/
theorem IsAbsorbingState.minorityUpdate_eq {n : ℕ} {hn : 2 ≤ n} {roles : Fin n → AgentRole}
    {x : Fin n → Bool} (hx : (asyncKernel hn roles).IsAbsorbingState x)
    {i : Fin n} (hmi : roles i = .minorityFollower) : minorityUpdate x i = x i := by
  by_contra hne
  have hy_ne : Function.update x i (minorityUpdate x i) ≠ x := by
    intro h
    have := congrFun h i
    simp [hne] at this
  have hpos := asyncStepPMF_pos_of_agentUpdate hn roles x i (minorityUpdate x i)
    (by simp [hmi])
  have habs : asyncKernel hn roles x {Function.update x i (minorityUpdate x i)} = 0 := by
    rw [hx.apply_eq, Measure.dirac_apply' x (measurableSet_singleton _)]
    simp [hy_ne]
  rw [asyncKernel_def, Kernel.ofPMF_apply_singleton] at habs
  exact hpos.ne' habs

private def stubbornMismatch {n : ℕ} (roles : Fin n → AgentRole) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦
    (roles i = .rejector ∧ x i = true) ∨ (roles i = .consentor ∧ x i = false)).card

private lemma stubbornMismatch_update_rejector {n : ℕ} (roles : Fin n → AgentRole)
    (x : Fin n → Bool) (i : Fin n) (hri : roles i = .rejector) (hxi : x i = true) :
    stubbornMismatch roles (Function.update x i false) + 1 = stubbornMismatch roles x := by
  let p (z : Fin n → Bool) (j : Fin n) : Prop :=
    (roles j = .rejector ∧ z j = true) ∨ (roles j = .consentor ∧ z j = false)
  have hmem : i ∈ Finset.univ.filter (p x) := by
    simp [p, hri, hxi]
  have herase : (Finset.univ.filter (p x)).erase i =
      Finset.univ.filter (p (Function.update x i false)) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, p]
    by_cases hji : j = i
    · subst hji; simp [hri]
    · simp [hji]
  have hcard := Finset.card_erase_add_one hmem
  rw [herase] at hcard
  exact hcard

private lemma stubbornMismatch_update_consentor {n : ℕ} (roles : Fin n → AgentRole)
    (x : Fin n → Bool) (i : Fin n) (hci : roles i = .consentor) (hxi : x i = false) :
    stubbornMismatch roles (Function.update x i true) + 1 = stubbornMismatch roles x := by
  let p (z : Fin n → Bool) (j : Fin n) : Prop :=
    (roles j = .rejector ∧ z j = true) ∨ (roles j = .consentor ∧ z j = false)
  have hmem : i ∈ Finset.univ.filter (p x) := by
    simp [p, hci, hxi]
  have herase : (Finset.univ.filter (p x)).erase i =
      Finset.univ.filter (p (Function.update x i true)) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, p]
    by_cases hji : j = i
    · subst hji; simp [hci]
    · simp [hji]
  have hcard := Finset.card_erase_add_one hmem
  rw [herase] at hcard
  exact hcard

private lemma stubbornMismatch_update_follower {n : ℕ} (roles : Fin n → AgentRole)
    (x : Fin n → Bool) (i : Fin n) (hr : roles i ≠ .rejector) (hc : roles i ≠ .consentor)
    (b : Bool) :
    stubbornMismatch roles (Function.update x i b) = stubbornMismatch roles x := by
  unfold stubbornMismatch
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hji : j = i
  · subst hji; simp [hr, hc]
  · simp [Function.update_of_ne hji]

private lemma disagreementCount_le_sq {n : ℕ} (x : Fin n → Bool) :
    disagreementCount x ≤ n ^ 2 := by
  have hreal : (disagreementCount x : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [← disagreementSum_eq_natCast]
    exact disagreementSum_le x
  exact_mod_cast hreal

private lemma asyncStepPMF_ne_zero_iff {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (x y : Fin n → Bool) :
    asyncStepPMF hn roles x y ≠ 0 ↔
      ∃ (i : Fin n) (b : Bool),
        agentUpdatePMF hn (roles i) x i b ≠ 0 ∧ Function.update x i b = y := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [asyncStepPMF_def, PMF.bind_apply,
    tsum_eq_sum (s := Finset.univ) (fun j hj ↦ (hj (Finset.mem_univ j)).elim),
    ne_eq, Finset.sum_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨i, _, hi⟩
    rw [mul_ne_zero_iff] at hi
    obtain ⟨_, hmap⟩ := hi
    rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) (fun c hc ↦ (hc (Finset.mem_univ c)).elim),
      ne_eq, Finset.sum_eq_zero_iff] at hmap
    push Not at hmap
    obtain ⟨b, _, hb⟩ := hmap
    split_ifs at hb with hby
    · exact ⟨i, b, hb, hby.symm⟩
    · simp at hb
  · rintro ⟨i, b, hb, rfl⟩
    refine ⟨i, Finset.mem_univ i, mul_ne_zero ?_ ?_⟩
    · simp [PMF.uniformFintype_apply]
    · rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) (fun c hc ↦ (hc (Finset.mem_univ c)).elim),
        ne_eq, Finset.sum_eq_zero_iff]
      push Not
      exact ⟨b, Finset.mem_univ b, by simp [hb]⟩

private lemma isAbsorbingChain_of_strict_potential {n : ℕ} (hn : 2 ≤ n)
    (roles : Fin n → AgentRole) (Φ : (Fin n → Bool) → ℕ)
    (hdec : ∀ x y : Fin n → Bool, y ≠ x → asyncStepPMF hn roles x y ≠ 0 → Φ y < Φ x) :
    (asyncKernel hn roles).IsAbsorbingChain := by
  intro x
  induction hpot : Φ x using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    by_cases hex : ∃ y : Fin n → Bool, y ≠ x ∧ asyncStepPMF hn roles x y ≠ 0
    · obtain ⟨y, hyx, hypos⟩ := hex
      have hreach_xy : (asyncKernel hn roles).Reaches x y := by
        refine Kernel.reaches_of_pos ?_
        rw [asyncKernel_def, Kernel.ofPMF_apply_singleton, pos_iff_ne_zero]
        exact hypos
      obtain ⟨z, hz_abs, hz_reach⟩ := ih (Φ y) (hpot ▸ hdec x y hyx hypos) y rfl
      exact ⟨z, hz_abs, hreach_xy.trans hz_reach⟩
    · push Not at hex
      refine ⟨x, ?_, Kernel.Reaches.refl x⟩
      rw [Kernel.isAbsorbingState_iff]
      refine Measure.ext_of_singleton fun y ↦ ?_
      by_cases hyx : y = x
      · subst hyx
        have hsum : ∑ z : Fin n → Bool, asyncKernel hn roles y {z} = 1 := by
          simp only [asyncKernel_def, Kernel.ofPMF_apply_singleton]
          rw [← tsum_fintype (L := SummationFilter.unconditional _)]
          exact (asyncStepPMF hn roles y).tsum_coe
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)] at hsum
        have hrest : ∑ z ∈ Finset.univ.erase y, asyncKernel hn roles y {z} = 0 := by
          refine Finset.sum_eq_zero fun z hz ↦ ?_
          rw [asyncKernel_def, Kernel.ofPMF_apply_singleton]
          exact hex z (Finset.ne_of_mem_erase hz)
        rw [hrest, add_zero] at hsum
        rw [hsum, Measure.dirac_apply' y (measurableSet_singleton y)]
        simp
      · rw [asyncKernel_def, Kernel.ofPMF_apply_singleton, hex y hyx,
          Measure.dirac_apply' x (measurableSet_singleton y)]
        simp [hyx]

/-- With rejectors, consentors, and majority followers, `asyncKernel` is an absorbing Markov
chain. -/
theorem isAbsorbingChain_of_majorityFollower {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n,
      roles i = .rejector ∨ roles i = .consentor ∨ roles i = .majorityFollower) :
    (asyncKernel hn roles).IsAbsorbingChain := by
  refine isAbsorbingChain_of_strict_potential hn roles
    (fun x ↦ (n ^ 2 + 1) * stubbornMismatch roles x + disagreementCount x) ?_
  intro x y hyx hstep
  obtain ⟨i, b, hb, rfl⟩ := (asyncStepPMF_ne_zero_iff hn roles x y).mp hstep
  have hbi : b ≠ x i := fun h ↦ hyx (by simp [h])
  have hd_x : disagreementCount x ≤ n ^ 2 := disagreementCount_le_sq x
  have hd_y : disagreementCount (Function.update x i b) ≤ n ^ 2 := disagreementCount_le_sq _
  rcases hroles i with hri | hci | hmi
  · have hb0 : b = false := by
      by_contra h
      simp only [hri, agentUpdatePMF_rejector, PMF.pure_apply, h, ↓reduceIte, ne_eq,
        not_true_eq_false] at hb
    subst hb0
    have hxi : x i = true := Bool.eq_true_of_not_eq_false (Ne.symm hbi)
    have hsm := stubbornMismatch_update_rejector roles x i hri hxi
    have hmul : (n ^ 2 + 1) * (stubbornMismatch roles (Function.update x i false) + 1) =
        (n ^ 2 + 1) * stubbornMismatch roles x := congrArg ((n ^ 2 + 1) * ·) hsm
    rw [mul_add, mul_one] at hmul
    omega
  · have hb1 : b = true := by
      by_contra h
      simp only [hci, agentUpdatePMF_consentor, PMF.pure_apply, h, ↓reduceIte, ne_eq,
        not_true_eq_false] at hb
    subst hb1
    have hxi : x i = false := Bool.eq_false_of_not_eq_true (Ne.symm hbi)
    have hsm := stubbornMismatch_update_consentor roles x i hci hxi
    have hmul : (n ^ 2 + 1) * (stubbornMismatch roles (Function.update x i true) + 1) =
        (n ^ 2 + 1) * stubbornMismatch roles x := congrArg ((n ^ 2 + 1) * ·) hsm
    rw [mul_add, mul_one] at hmul
    omega
  · have hbm : b = majorityUpdate x i := by
      by_contra h
      simp only [hmi, agentUpdatePMF_majorityFollower, PMF.pure_apply, h, ↓reduceIte, ne_eq,
        not_true_eq_false] at hb
    subst hbm
    have hsm := stubbornMismatch_update_follower roles x i (by simp [hmi]) (by simp [hmi])
      (majorityUpdate x i)
    have hdc := disagreementCount_update_majority_add_two_le x i hbi
    rw [hsm]
    omega

/-- With rejectors, consentors, and minority followers, `asyncKernel` is an absorbing Markov
chain. -/
theorem isAbsorbingChain_of_minorityFollower {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n,
      roles i = .rejector ∨ roles i = .consentor ∨ roles i = .minorityFollower) :
    (asyncKernel hn roles).IsAbsorbingChain := by
  refine isAbsorbingChain_of_strict_potential hn roles
    (fun x ↦ (n ^ 2 + 1) * stubbornMismatch roles x + (n ^ 2 - disagreementCount x)) ?_
  intro x y hyx hstep
  obtain ⟨i, b, hb, rfl⟩ := (asyncStepPMF_ne_zero_iff hn roles x y).mp hstep
  have hbi : b ≠ x i := fun h ↦ hyx (by simp [h])
  have hd_x : disagreementCount x ≤ n ^ 2 := disagreementCount_le_sq x
  have hd_y : disagreementCount (Function.update x i b) ≤ n ^ 2 := disagreementCount_le_sq _
  rcases hroles i with hri | hci | hmi
  · have hb0 : b = false := by
      by_contra h
      simp only [hri, agentUpdatePMF_rejector, PMF.pure_apply, h, ↓reduceIte, ne_eq,
        not_true_eq_false] at hb
    subst hb0
    have hxi : x i = true := Bool.eq_true_of_not_eq_false (Ne.symm hbi)
    have hsm := stubbornMismatch_update_rejector roles x i hri hxi
    have hmul : (n ^ 2 + 1) * (stubbornMismatch roles (Function.update x i false) + 1) =
        (n ^ 2 + 1) * stubbornMismatch roles x := congrArg ((n ^ 2 + 1) * ·) hsm
    rw [mul_add, mul_one] at hmul
    omega
  · have hb1 : b = true := by
      by_contra h
      simp only [hci, agentUpdatePMF_consentor, PMF.pure_apply, h, ↓reduceIte, ne_eq,
        not_true_eq_false] at hb
    subst hb1
    have hxi : x i = false := Bool.eq_false_of_not_eq_true (Ne.symm hbi)
    have hsm := stubbornMismatch_update_consentor roles x i hci hxi
    have hmul : (n ^ 2 + 1) * (stubbornMismatch roles (Function.update x i true) + 1) =
        (n ^ 2 + 1) * stubbornMismatch roles x := congrArg ((n ^ 2 + 1) * ·) hsm
    rw [mul_add, mul_one] at hmul
    omega
  · have hbm : b = minorityUpdate x i := by
      by_contra h
      simp only [hmi, agentUpdatePMF_minorityFollower, PMF.pure_apply, h, ↓reduceIte, ne_eq,
        not_true_eq_false] at hb
    subst hbm
    have hsm := stubbornMismatch_update_follower roles x i (by simp [hmi]) (by simp [hmi])
      (minorityUpdate x i)
    have hdc := disagreementCount_add_two_le_update_minority x i hbi
    rw [hsm]
    omega

/-! ### Supermartingale, Submartingale, and Finite-Time Stabilization (`lemma:T finite`) -/

private lemma stronglyAdapted_disagreementSum {n : ℕ} :
    StronglyAdapted (Filtration.piLE (X := fun _ : ℕ ↦ Fin n → Bool))
      (fun t (ω : ℕ → Fin n → Bool) ↦ disagreementSum (ω t)) := by
  intro t
  exact (measurable_of_countable (disagreementSum (n := n))).stronglyMeasurable.comp_measurable
    (Filtration.adapted_piLE t)

private lemma integrable_disagreementSum {n : ℕ}
    (μ : Measure (ℕ → Fin n → Bool)) [IsFiniteMeasure μ] (t : ℕ) :
    Integrable (fun ω : ℕ → Fin n → Bool ↦ disagreementSum (ω t)) μ := by
  refine Integrable.of_bound
    ((measurable_of_countable (disagreementSum (n := n))).comp
      (measurable_pi_apply t)).aestronglyMeasurable ((n : ℝ) ^ 2)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (disagreementSum_nonneg _)]
  exact disagreementSum_le _

/-- **Supermartingale property for majority followers**: when all agents are rejectors, consentors,
or majority followers, the pairwise disagreement total `W_t = disagreementSum (ω t)` is a
supermartingale with respect to the canonical filtration `Filtration.piLE`. -/
theorem disagreementSum_supermartingale {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n,
      roles i = .rejector ∨ roles i = .consentor ∨ roles i = .majorityFollower) :
    Supermartingale (fun t (ω : ℕ → Fin n → Bool) ↦ disagreementSum (ω t)) Filtration.piLE
      (markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)) := by
  let μ := markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)
  have hmc := isMarkovChain_markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)
  refine supermartingale_nat stronglyAdapted_disagreementSum (integrable_disagreementSum μ)
    fun t ↦ ?_
  have hb : ∃ C : ℝ, ∀ x : Fin n → Bool, ‖disagreementSum x‖ ≤ C :=
    ⟨(n : ℝ) ^ 2, fun x ↦ by
      rw [Real.norm_of_nonneg (disagreementSum_nonneg x)]
      exact disagreementSum_le x⟩
  have hcond := hmc.condExp_eq t (disagreementSum (n := n)) (measurable_of_countable _) hb
  filter_upwards [hcond, markovChainLaw_ae_stubbornAligned hn roles t] with ω hω halign
  rw [hω]
  have hle_each : ∀ y : Fin n → Bool,
      asyncStepPMF hn roles (ω t) y ≠ 0 → disagreementSum y ≤ disagreementSum (ω t) := by
    intro y hy
    obtain ⟨i, b, hb_upd, rfl⟩ := (asyncStepPMF_ne_zero_iff hn roles (ω t) y).mp hy
    rcases hroles i with hri | hci | hmi
    · have hb0 : b = false := by
        by_contra h
        simp only [hri, agentUpdatePMF_rejector, PMF.pure_apply, h, ↓reduceIte, ne_eq,
          not_true_eq_false] at hb_upd
      subst hb0
      have hupd : Function.update (ω t) i false = ω t :=
        Function.update_eq_self_iff.mpr (halign.1 i hri).symm
      rw [hupd]
    · have hb1 : b = true := by
        by_contra h
        simp only [hci, agentUpdatePMF_consentor, PMF.pure_apply, h, ↓reduceIte, ne_eq,
          not_true_eq_false] at hb_upd
      subst hb1
      have hupd : Function.update (ω t) i true = ω t :=
        Function.update_eq_self_iff.mpr (halign.2 i hci).symm
      rw [hupd]
    · have hbm : b = majorityUpdate (ω t) i := by
        by_contra h
        simp only [hmi, agentUpdatePMF_majorityFollower, PMF.pure_apply, h, ↓reduceIte, ne_eq,
          not_true_eq_false] at hb_upd
      subst hbm
      exact disagreementSum_update_majority_le (ω t) i
  rw [asyncKernel_apply, integral_toMeasure_pmf]
  have hsum_one : ∑ y : Fin n → Bool, (asyncStepPMF hn roles (ω t) y).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun y _ ↦ (asyncStepPMF hn roles (ω t)).apply_ne_top y),
      ← tsum_fintype (L := SummationFilter.unconditional _),
      (asyncStepPMF hn roles (ω t)).tsum_coe, ENNReal.toReal_one]
  calc
    ∑ y : Fin n → Bool, (asyncStepPMF hn roles (ω t) y).toReal * disagreementSum y
      ≤ ∑ y : Fin n → Bool, (asyncStepPMF hn roles (ω t) y).toReal * disagreementSum (ω t) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hy : asyncStepPMF hn roles (ω t) y = 0
          · simp [hy]
          · exact mul_le_mul_of_nonneg_left (hle_each y hy) ENNReal.toReal_nonneg
    _ = (∑ y : Fin n → Bool, (asyncStepPMF hn roles (ω t) y).toReal) * disagreementSum (ω t) := by
          rw [Finset.sum_mul]
    _ = disagreementSum (ω t) := by rw [hsum_one, one_mul]

/-- **Submartingale property for minority followers**: when all agents are rejectors, consentors,
or minority followers, the pairwise disagreement total `W_t = disagreementSum (ω t)` is a
submartingale with respect to the canonical filtration `Filtration.piLE`. -/
theorem disagreementSum_submartingale {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n,
      roles i = .rejector ∨ roles i = .consentor ∨ roles i = .minorityFollower) :
    Submartingale (fun t (ω : ℕ → Fin n → Bool) ↦ disagreementSum (ω t)) Filtration.piLE
      (markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)) := by
  let μ := markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)
  have hmc := isMarkovChain_markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)
  refine submartingale_nat stronglyAdapted_disagreementSum (integrable_disagreementSum μ)
    fun t ↦ ?_
  have hb : ∃ C : ℝ, ∀ x : Fin n → Bool, ‖disagreementSum x‖ ≤ C :=
    ⟨(n : ℝ) ^ 2, fun x ↦ by
      rw [Real.norm_of_nonneg (disagreementSum_nonneg x)]
      exact disagreementSum_le x⟩
  have hcond := hmc.condExp_eq t (disagreementSum (n := n)) (measurable_of_countable _) hb
  filter_upwards [hcond, markovChainLaw_ae_stubbornAligned hn roles t] with ω hω halign
  rw [hω]
  have hge_each : ∀ y : Fin n → Bool,
      asyncStepPMF hn roles (ω t) y ≠ 0 → disagreementSum (ω t) ≤ disagreementSum y := by
    intro y hy
    obtain ⟨i, b, hb_upd, rfl⟩ := (asyncStepPMF_ne_zero_iff hn roles (ω t) y).mp hy
    rcases hroles i with hri | hci | hmi
    · have hb0 : b = false := by
        by_contra h
        simp only [hri, agentUpdatePMF_rejector, PMF.pure_apply, h, ↓reduceIte, ne_eq,
          not_true_eq_false] at hb_upd
      subst hb0
      have hupd : Function.update (ω t) i false = ω t :=
        Function.update_eq_self_iff.mpr (halign.1 i hri).symm
      rw [hupd]
    · have hb1 : b = true := by
        by_contra h
        simp only [hci, agentUpdatePMF_consentor, PMF.pure_apply, h, ↓reduceIte, ne_eq,
          not_true_eq_false] at hb_upd
      subst hb1
      have hupd : Function.update (ω t) i true = ω t :=
        Function.update_eq_self_iff.mpr (halign.2 i hci).symm
      rw [hupd]
    · have hbm : b = minorityUpdate (ω t) i := by
        by_contra h
        simp only [hmi, agentUpdatePMF_minorityFollower, PMF.pure_apply, h, ↓reduceIte, ne_eq,
          not_true_eq_false] at hb_upd
      subst hbm
      exact disagreementSum_le_update_minority (ω t) i
  rw [asyncKernel_apply, integral_toMeasure_pmf]
  have hsum_one : ∑ y : Fin n → Bool, (asyncStepPMF hn roles (ω t) y).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun y _ ↦ (asyncStepPMF hn roles (ω t)).apply_ne_top y),
      ← tsum_fintype (L := SummationFilter.unconditional _),
      (asyncStepPMF hn roles (ω t)).tsum_coe, ENNReal.toReal_one]
  calc
    disagreementSum (ω t)
      = (∑ y : Fin n → Bool, (asyncStepPMF hn roles (ω t) y).toReal) * disagreementSum (ω t) := by
          rw [hsum_one, one_mul]
    _ = ∑ y : Fin n → Bool, (asyncStepPMF hn roles (ω t) y).toReal * disagreementSum (ω t) := by
          rw [Finset.sum_mul]
    _ ≤ ∑ y : Fin n → Bool, (asyncStepPMF hn roles (ω t) y).toReal * disagreementSum y := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hy : asyncStepPMF hn roles (ω t) y = 0
          · simp [hy]
          · exact mul_le_mul_of_nonneg_left (hge_each y hy) ENNReal.toReal_nonneg

/-- **Almost-sure finite-time convergence for majority followers (Lemma `lemma:T finite`, part 1)**:
in the asynchronous $(n, k)$ game with rejectors, consentors, and majority followers, almost every
trajectory reaches an absorbing configuration in finite time and remains constant thereafter. -/
theorem ae_eventually_eq_of_majorityFollower {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n,
      roles i = .rejector ∨ roles i = .consentor ∨ roles i = .majorityFollower) :
    ∀ᵐ ω ∂markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles),
      ∃ t : ℕ, ∀ s : ℕ, t ≤ s → ω s = ω t := by
  have hchain := isAbsorbingChain_of_majorityFollower hn roles hroles
  filter_upwards [ProbabilityTheory.Kernel.ae_eventually_isAbsorbingState_of_isAbsorbingChain
    hchain (initOpinionPMF roles).toMeasure] with ω ⟨t, _, hstat⟩
  exact ⟨t, hstat⟩

/-- **Almost-sure finite-time convergence for minority followers (Lemma `lemma:T finite`, part 2)**:
in the asynchronous $(n, k)$ game with rejectors, consentors, and minority followers, almost every
trajectory reaches an absorbing configuration in finite time and remains constant thereafter. -/
theorem ae_eventually_eq_of_minorityFollower {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n,
      roles i = .rejector ∨ roles i = .consentor ∨ roles i = .minorityFollower) :
    ∀ᵐ ω ∂markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles),
      ∃ t : ℕ, ∀ s : ℕ, t ≤ s → ω s = ω t := by
  have hchain := isAbsorbingChain_of_minorityFollower hn roles hroles
  filter_upwards [ProbabilityTheory.Kernel.ae_eventually_isAbsorbingState_of_isAbsorbingChain
    hchain (initOpinionPMF roles).toMeasure] with ω ⟨t, _, hstat⟩
  exact ⟨t, hstat⟩

/-! ### Non-Decision Upper Bound for Majority Followers (`Thm:majority follower`) -/

/-- When at least one agent is a consentor and at least two are majority followers, `2 ≤ n`. -/
theorem two_le_of_roleCount_ge {n : ℕ} (roles : Fin n → AgentRole)
    (hnc : 1 ≤ roleCount roles .consentor)
    (hmf : 2 ≤ roleCount roles .majorityFollower) : 2 ≤ n := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ roles i = .consentor)
      (Finset.univ.filter fun i : Fin n ↦ roles i = .majorityFollower) :=
    Finset.disjoint_filter.mpr fun _ _ hc hm ↦ by simp_all
  have hle : roleCount roles .consentor + roleCount roles .majorityFollower ≤ n := by
    rw [roleCount_def, roleCount_def, ← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  omega

private noncomputable def absorbingHittingTime {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (ω : ℕ → Fin n → Bool) : ℕ∞ :=
  match hittingAfter (fun t (ω' : ℕ → Fin n → Bool) ↦ ω' t)
      {x : Fin n → Bool | (asyncKernel hn roles).IsAbsorbingState x} 0 ω with
  | ⊤ => ⊤
  | (t : ℕ) => (t : ℕ∞)

private lemma absorbingHittingTime_eq_top_iff {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole)
    (ω : ℕ → Fin n → Bool) :
    absorbingHittingTime hn roles ω = ⊤ ↔
      hittingAfter (fun t (ω' : ℕ → Fin n → Bool) ↦ ω' t)
        {x : Fin n → Bool | (asyncKernel hn roles).IsAbsorbingState x} 0 ω = ⊤ := by
  unfold absorbingHittingTime
  cases hittingAfter (fun t (ω' : ℕ → Fin n → Bool) ↦ ω' t)
      {x : Fin n → Bool | (asyncKernel hn roles).IsAbsorbingState x} 0 ω <;> simp

private lemma absorbingHittingTime_toNat_eq_of_ne_top {n : ℕ} (hn : 2 ≤ n)
    (roles : Fin n → AgentRole) {ω : ℕ → Fin n → Bool}
    (hω : hittingAfter (fun t (ω' : ℕ → Fin n → Bool) ↦ ω' t)
      {x : Fin n → Bool | (asyncKernel hn roles).IsAbsorbingState x} 0 ω ≠ ⊤) :
    (absorbingHittingTime hn roles ω).toNat =
      (hittingAfter (fun t (ω' : ℕ → Fin n → Bool) ↦ ω' t)
        {x : Fin n → Bool | (asyncKernel hn roles).IsAbsorbingState x} 0 ω).untopA := by
  lift hittingAfter (fun t (ω' : ℕ → Fin n → Bool) ↦ ω' t)
      {x : Fin n → Bool | (asyncKernel hn roles).IsAbsorbingState x} 0 ω to ℕ using hω with t ht
  unfold absorbingHittingTime
  rw [← ht]
  rfl

private lemma isStoppingTime_absorbingHittingTime {n : ℕ} (hn : 2 ≤ n)
    (roles : Fin n → AgentRole) :
    IsStoppingTime Filtration.piLE (absorbingHittingTime hn roles) := by
  let A := {x : Fin n → Bool | (asyncKernel hn roles).IsAbsorbingState x}
  have hA_meas : MeasurableSet A := (asyncKernel hn roles).measurableSet_isAbsorbingState
  have hτ_wt : IsStoppingTime Filtration.piLE
      (hittingAfter (fun t (ω : ℕ → Fin n → Bool) ↦ ω t) A 0) :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA_meas
  intro k
  change MeasurableSet[Filtration.piLE k]
    {ω : ℕ → Fin n → Bool | absorbingHittingTime hn roles ω ≤ (k : ℕ∞)}
  have heq : {ω : ℕ → Fin n → Bool | absorbingHittingTime hn roles ω ≤ (k : ℕ∞)} =
      {ω : ℕ → Fin n → Bool |
        hittingAfter (fun t (ω' : ℕ → Fin n → Bool) ↦ ω' t) A 0 ω ≤ (k : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, absorbingHittingTime]
    cases hittingAfter (fun t (ω' : ℕ → Fin n → Bool) ↦ ω' t) A 0 ω <;> simp
  rw [heq]
  exact hτ_wt k

private lemma integral_disagreementSum_zero_eq {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → AgentRole) :
    (∫ ω : ℕ → Fin n → Bool, disagreementSum (ω 0)
      ∂markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)) =
      ∑ x : Fin n → Bool, (initOpinionPMF roles x).toReal * disagreementSum x := by
  let μ := markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)
  have hmap : μ.map (fun ω : ℕ → Fin n → Bool ↦ ω 0) = (initOpinionPMF roles).toMeasure :=
    markovChainLaw_map_eval_zero _ _
  have hmeas : AEMeasurable (fun ω : ℕ → Fin n → Bool ↦ ω 0) μ :=
    (measurable_pi_apply 0).aemeasurable
  have hint : AEStronglyMeasurable (disagreementSum (n := n)) (μ.map (fun ω ↦ ω 0)) :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [← integral_map hmeas hint, hmap, integral_toMeasure_pmf]

private lemma integral_disagreementSum_absorbingHittingTime_le {n : ℕ} (hn : 2 ≤ n)
    (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n,
      roles i = .rejector ∨ roles i = .consentor ∨ roles i = .majorityFollower) :
    let μ := markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)
    let τ := absorbingHittingTime hn roles
    ∫ ω, disagreementSum (ω (τ ω).toNat) ∂μ ≤ ∫ ω, disagreementSum (ω 0) ∂μ := by
  intro μ τ
  have hW : Supermartingale (fun t (ω : ℕ → Fin n → Bool) ↦ disagreementSum (ω t))
      Filtration.piLE μ := disagreementSum_supermartingale hn roles hroles
  have hτ : IsStoppingTime Filtration.piLE τ := isStoppingTime_absorbingHittingTime hn roles
  have hchain : (asyncKernel hn roles).IsAbsorbingChain :=
    isAbsorbingChain_of_majorityFollower hn roles hroles
  have hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := by
    filter_upwards [ProbabilityTheory.Kernel.ae_hittingAfter_ne_top_of_isAbsorbingChain
      hchain (initOpinionPMF roles).toMeasure] with ω hω
    rwa [ne_eq, absorbingHittingTime_eq_top_iff]
  let W : ℕ → (ℕ → Fin n → Bool) → ℝ := fun t ω ↦ disagreementSum (ω t)
  let F : ℕ → (ℕ → Fin n → Bool) → ℝ := fun m ω ↦
    stoppedValue W (fun ω' ↦ (minStoppingTime τ m ω' : ℕ∞)) ω
  have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F m) μ := by
    intro m
    have hm : Measurable (fun ω : ℕ → Fin n → Bool ↦ ω (minStoppingTime τ m ω)) := by
      refine measurable_to_countable' fun x ↦ ?_
      have heq : (fun ω : ℕ → Fin n → Bool ↦ ω (minStoppingTime τ m ω)) ⁻¹' {x} =
          ⋃ t : ℕ, {ω | minStoppingTime τ m ω = t} ∩ {ω | ω t = x} := by
        ext ω; simp [eq_comm]
      rw [heq]
      refine MeasurableSet.iUnion fun t ↦ MeasurableSet.inter ?_ ?_
      · exact (measurable_minStoppingTime hτ m) (measurableSet_singleton t)
      · exact (measurableSet_singleton x).preimage (measurable_pi_apply t)
    exact ((measurable_of_countable (disagreementSum (n := n))).comp hm).aestronglyMeasurable
  have hF_bound : ∀ m : ℕ, ∀ᵐ ω ∂μ, ‖F m ω‖ ≤ (n : ℝ) ^ 2 := by
    intro m
    refine Eventually.of_forall fun ω ↦ ?_
    simp only [F, W, stoppedValue_minStoppingTime]
    rw [Real.norm_of_nonneg (disagreementSum_nonneg _)]
    exact disagreementSum_le _
  have hF_lim : ∀ᵐ ω ∂μ,
      Tendsto (fun m : ℕ ↦ F m ω) atTop (𝓝 (disagreementSum (ω (τ ω).toNat))) := by
    filter_upwards [hτ_fin] with ω hω
    refine tendsto_atTop_of_eventually_const (i₀ := (τ ω).toNat) fun m hm ↦ ?_
    have hle : τ ω ≤ (m : ℕ∞) := by
      rw [← ENat.natCast_toNat hω]
      exact ENat.natCast_le_natCast.mpr hm
    simp only [F, W, stoppedValue_minStoppingTime, minStoppingTime_of_le hle]
  have htend : Tendsto (fun m : ℕ ↦ ∫ ω, F m ω ∂μ) atTop
      (𝓝 (∫ ω, disagreementSum (ω (τ ω).toNat) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (n : ℝ) ^ 2) hF_meas (integrable_const _)
      hF_bound hF_lim
  refine le_of_tendsto' htend fun m ↦ ?_
  exact hW.integral_stoppedValue_min_le hτ m

private lemma disagreementSum_eq_of_absorbing_not_decided {n k : ℕ} (hn : 2 ≤ n)
    (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n,
      roles i = .rejector ∨ roles i = .consentor ∨ roles i = .majorityFollower)
    (hk2 : k ≤ n - roleCount roles .rejector)
    {x : Fin n → Bool} (habs : (asyncKernel hn roles).IsAbsorbingState x)
    (hnodec : ¬decided k x) :
    disagreementSum x =
      2 * (roleCount roles .consentor : ℝ) * ((n - roleCount roles .consentor : ℕ) : ℝ) := by
  have hrej : ∀ i : Fin n, roles i = .rejector → x i = false :=
    fun _ hri ↦ IsAbsorbingState.rejector_eq_false habs hri
  have hcon : ∀ i : Fin n, roles i = .consentor → x i = true :=
    fun _ hci ↦ IsAbsorbingState.consentor_eq_true habs hci
  have hfix : ∀ i : Fin n, roles i = .majorityFollower → majorityUpdate x i = x i :=
    fun _ hmi ↦ IsAbsorbingState.majorityUpdate_eq habs hmi
  have hmf : ∀ i : Fin n, roles i = .majorityFollower → x i = false :=
    all_majorityFollowers_false_of_not_decided roles hroles hk2 hcon hfix hnodec
  have hop_eq : opinionCount x = roleCount roles .consentor := by
    rw [opinionCount_def, roleCount_def]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hxi
      rcases hroles i with hri | hci | hmi
      · simp [hrej i hri] at hxi
      · exact hci
      · simp [hmf i hmi] at hxi
    · exact hcon i
  rw [disagreementSum_eq_two_mul, hop_eq]

/-- **Upper bound on the non-decision probability for majority followers (Theorem
`Thm:majority follower`)**: in the asynchronous $(n, k)$ game with $n_r$ rejectors, $n_c \geq 1$
consentors, and at least two majority followers, when $n_c < k \leq n - n_r$, the probability that
no decision is ever made in finite time satisfies
$$\mathbb{P}(\text{no decision in finite time}) \leq
  \frac{(n - n_c - n_r)(n + n_c + n_r - 1) + 4 n_c n_r}{4 n_c (n - n_c)}.$$ -/
theorem majorityFollower_not_decided_prob_le {n k : ℕ} (roles : Fin n → AgentRole)
    (hroles : ∀ i : Fin n,
      roles i = .rejector ∨ roles i = .consentor ∨ roles i = .majorityFollower)
    (hnc : 1 ≤ roleCount roles .consentor)
    (hmf : 2 ≤ roleCount roles .majorityFollower)
    (hk1 : roleCount roles .consentor < k)
    (hk2 : k ≤ n - roleCount roles .rejector) :
    (markovChainLaw (initOpinionPMF roles).toMeasure
        (asyncKernel (two_le_of_roleCount_ge roles hnc hmf) roles)).real
        {ω : ℕ → Fin n → Bool | ¬decidedInFiniteTime k ω} ≤
      (((n - roleCount roles .consentor - roleCount roles .rejector : ℕ) : ℝ) *
        ((n + roleCount roles .consentor + roleCount roles .rejector - 1 : ℕ) : ℝ) +
        4 * (roleCount roles .consentor : ℝ) * (roleCount roles .rejector : ℝ)) /
      (4 * (roleCount roles .consentor : ℝ) *
        ((n - roleCount roles .consentor : ℕ) : ℝ)) := by
  let hn : 2 ≤ n := two_le_of_roleCount_ge roles hnc hmf
  let μ := markovChainLaw (initOpinionPMF roles).toMeasure (asyncKernel hn roles)
  let τ := absorbingHittingTime hn roles
  let E := {ω : ℕ → Fin n → Bool | ¬decidedInFiniteTime k ω}
  let c : ℝ := 2 * (roleCount roles .consentor : ℝ) * ((n - roleCount roles .consentor : ℕ) : ℝ)
  have hE_meas : MeasurableSet E := by
    have hdec : {ω : ℕ → Fin n → Bool | decidedInFiniteTime k ω} =
        ⋃ t : ℕ, (fun ω : ℕ → Fin n → Bool ↦ ω t) ⁻¹' {x : Fin n → Bool | decided k x} := by
      ext ω; simp [decidedInFiniteTime_iff]
    change MeasurableSet ({ω : ℕ → Fin n → Bool | decidedInFiniteTime k ω}ᶜ)
    rw [hdec]
    exact (MeasurableSet.iUnion fun t ↦
      (measurable_pi_apply t) (Set.toFinite _).measurableSet).compl
  have hchain : (asyncKernel hn roles).IsAbsorbingChain :=
    isAbsorbingChain_of_majorityFollower hn roles hroles
  have hτ_fin_wt : ∀ᵐ ω ∂μ,
      hittingAfter (fun t (ω' : ℕ → Fin n → Bool) ↦ ω' t)
        {x : Fin n → Bool | (asyncKernel hn roles).IsAbsorbingState x} 0 ω ≠ ⊤ :=
    ProbabilityTheory.Kernel.ae_hittingAfter_ne_top_of_isAbsorbingChain
      hchain (initOpinionPMF roles).toMeasure
  have hτ_int : Integrable (fun ω : ℕ → Fin n → Bool ↦ disagreementSum (ω (τ ω).toNat)) μ := by
    have hτ : IsStoppingTime Filtration.piLE τ := isStoppingTime_absorbingHittingTime hn roles
    have hle_meas (m : ℕ) : MeasurableSet {ω : ℕ → Fin n → Bool | τ ω ≤ (m : ℕ∞)} :=
      Filtration.piLE.le m _ (hτ m)
    have htop_meas : MeasurableSet {ω : ℕ → Fin n → Bool | τ ω = ⊤} := by
      have heq : {ω : ℕ → Fin n → Bool | τ ω = ⊤} =
          (⋃ m : ℕ, {ω : ℕ → Fin n → Bool | τ ω ≤ (m : ℕ∞)})ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        cases τ ω with
        | top => simp
        | coe a =>
          simp only [ENat.natCast_ne_top, false_iff, not_forall, not_not]
          exact ⟨a, le_rfl⟩
      rw [heq]
      exact (MeasurableSet.iUnion hle_meas).compl
    have hmeas_toNat : Measurable (fun ω : ℕ → Fin n → Bool ↦ (τ ω).toNat) := by
      refine measurable_to_countable' fun t ↦ ?_
      cases t with
      | zero =>
        have heq : (fun ω : ℕ → Fin n → Bool ↦ (τ ω).toNat) ⁻¹' {0} =
            {ω | τ ω = ⊤} ∪ {ω | τ ω ≤ (0 : ℕ∞)} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq]
          cases τ ω with
          | top => simp
          | coe s =>
            simp only [ENat.toNat_natCast, ENat.natCast_ne_top, false_or, nonpos_iff_eq_zero,
              Nat.cast_eq_zero]
        rw [heq]
        exact htop_meas.union (hle_meas 0)
      | succ m =>
        have heq : (fun ω : ℕ → Fin n → Bool ↦ (τ ω).toNat) ⁻¹' {m + 1} =
            {ω | τ ω ≤ ((m + 1 : ℕ) : ℕ∞)} \ {ω | τ ω ≤ (m : ℕ∞)} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
          cases τ ω with
          | top => simp
          | coe s =>
            simp only [ENat.toNat_natCast, ENat.natCast_le_natCast]
            omega
        rw [heq]
        exact (hle_meas (m + 1)).diff (hle_meas m)
    have hmeas_state : Measurable (fun ω : ℕ → Fin n → Bool ↦ ω (τ ω).toNat) := by
      refine measurable_to_countable' fun x ↦ ?_
      have heq : (fun ω : ℕ → Fin n → Bool ↦ ω (τ ω).toNat) ⁻¹' {x} =
          ⋃ t : ℕ, {ω | (τ ω).toNat = t} ∩ {ω | ω t = x} := by
        ext ω; simp [eq_comm]
      rw [heq]
      refine MeasurableSet.iUnion fun t ↦ MeasurableSet.inter ?_ ?_
      · exact hmeas_toNat (measurableSet_singleton t)
      · exact (measurableSet_singleton x).preimage (measurable_pi_apply t)
    refine Integrable.of_bound
      ((measurable_of_countable (disagreementSum (n := n))).comp hmeas_state).aestronglyMeasurable
      ((n : ℝ) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (disagreementSum_nonneg _)]
    exact disagreementSum_le _
  have hae_on_E : ∀ᵐ ω ∂μ, ω ∈ E → c ≤ disagreementSum (ω (τ ω).toNat) := by
    filter_upwards [hτ_fin_wt] with ω hω hωE
    have habs : (asyncKernel hn roles).IsAbsorbingState (ω (τ ω).toNat) := by
      rw [absorbingHittingTime_toNat_eq_of_ne_top hn roles hω]
      exact hittingAfter_mem_set_of_ne_top hω
    have hnodec : ¬decided k (ω (τ ω).toNat) := fun hd ↦ hωE ⟨(τ ω).toNat, hd⟩
    exact (disagreementSum_eq_of_absorbing_not_decided hn roles hroles hk2 habs hnodec).ge
  have hset_le : c * μ.real E ≤ ∫ ω, disagreementSum (ω (τ ω).toNat) ∂μ := by
    calc
      c * μ.real E = ∫ _ in E, c ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in E, disagreementSum (ω (τ ω).toNat) ∂μ := by
        refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top μ E))
          hτ_int.integrableOn ?_
        rw [EventuallyLE, ae_restrict_iff' hE_meas]
        exact hae_on_E
      _ ≤ ∫ ω, disagreementSum (ω (τ ω).toNat) ∂μ :=
        setIntegral_le_integral hτ_int (Eventually.of_forall fun _ ↦ disagreementSum_nonneg _)
  have hopt := integral_disagreementSum_absorbingHittingTime_le hn roles hroles
  have hinit_eq : ∫ ω, disagreementSum (ω 0) ∂μ =
      (((n - roleCount roles .consentor - roleCount roles .rejector : ℕ) : ℝ) *
        ((n + roleCount roles .consentor + roleCount roles .rejector - 1 : ℕ) : ℝ) +
        4 * (roleCount roles .consentor : ℝ) * (roleCount roles .rejector : ℝ)) / 2 := by
    rw [integral_disagreementSum_zero_eq hn roles]
    exact initOpinionPMF_expected_disagreementSum roles fun i ↦ by
      rcases hroles i with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have hc_pos : 0 < c := by
    have hsub_pos : 1 ≤ n - roleCount roles .consentor := by
      have : roleCount roles .consentor < n := by
        have := hk1.trans_le hk2
        omega
      omega
    have h1 : (0 : ℝ) < (roleCount roles .consentor : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((n - roleCount roles .consentor : ℕ) : ℝ) := Nat.cast_pos.mpr hsub_pos
    dsimp only [c]
    positivity
  have hle_init : c * μ.real E ≤
      (((n - roleCount roles .consentor - roleCount roles .rejector : ℕ) : ℝ) *
        ((n + roleCount roles .consentor + roleCount roles .rejector - 1 : ℕ) : ℝ) +
        4 * (roleCount roles .consentor : ℝ) * (roleCount roles .rejector : ℝ)) / 2 := by
    calc
      c * μ.real E ≤ ∫ ω, disagreementSum (ω (τ ω).toNat) ∂μ := hset_le
      _ ≤ ∫ ω, disagreementSum (ω 0) ∂μ := hopt
      _ = _ := hinit_eq
  have hdiv := (le_div_iff₀' hc_pos).mpr hle_init
  refine hdiv.trans_eq ?_
  dsimp only [c]
  ring

end

end Papers.arxiv_2409_09364
