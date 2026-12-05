module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Michael Hibbard, Takashi
   Tanaka, Ufuk Topcu, Abolfazl Hashemi, "Randomized Greedy Methods for Weak Submodular Sensor
   Selection with Robustness Considerations", arXiv:2404.03740 (arXiv:2404.03740v2),
   https://arxiv.org/abs/2404.03740, DOI: https://doi.org/10.1016/j.automatica.2024.111984.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2404_03740.Defs
public import Papers.arxiv_2404_03740.SelectionCosts

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Modified Randomized Greedy Algorithm and Deterministic Contraction Bounds

Formalizes the executable Modified Randomized Greedy (`MRG`) algorithm,
step-efficiency ratios, stopped prefix contraction, deterministic Modified Greedy guarantees, and
prefix causality (`main.tex`, `arXiv:2404.03740v2`).

## Main declarations

* `Papers.arxiv_2404_03740.mrgPool`, `Papers.arxiv_2404_03740.mrgStepElem`,
  `Papers.arxiv_2404_03740.mrgState`, `Papers.arxiv_2404_03740.mrgChoice`,
  `Papers.arxiv_2404_03740.mrgStepCost`, `Papers.arxiv_2404_03740.mrgLoopSet`,
  `Papers.arxiv_2404_03740.mrgBestSingleton`, `Papers.arxiv_2404_03740.mrgRun`,
  `Papers.arxiv_2404_03740.mrgDetRun`
* `Papers.arxiv_2404_03740.mrgStepEff`, `Papers.arxiv_2404_03740.mrgPrefixSet`,
  `Papers.arxiv_2404_03740.mrgBudgetStop`,
  `Papers.arxiv_2404_03740.one_sub_exp_mul_le_mrgPrefixSet`,
  `Papers.arxiv_2404_03740.mrgPrefixSet_mrgBudgetStop_le_two_mul_sq_mrgRun`
* `Papers.arxiv_2404_03740.approx_le_mrgDetRun_div`,
  `Papers.arxiv_2404_03740.submodular_approx_le_mrgDetRun_div`

## Source correspondence

Formalizes `\label{alg:mg}` (`main.tex:279–299`), `\label{eq:thm-mar:mrg:mar}` (`main.tex:327–331`),
and deterministic specialization (`main.tex:224–230, 491`) of `arXiv:2404.03740v2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_03740

section PoolAndStepElem
variable {E : Type*} [DecidableEq E]

/-- Effective candidate sample pool at an `MRG` iteration: uses `R ∩ X` when nonempty and falls back
to the remaining pool `X` otherwise, agreeing with `R` whenever `R ⊆ X` is nonempty. -/
def mrgPool (R X : Finset E) : Finset E := if (R ∩ X).Nonempty then R ∩ X else X
theorem mrgPool_def (R X : Finset E) :
    mrgPool R X = if (R ∩ X).Nonempty then R ∩ X else X := rfl
/-- `mrgPool R X` is always a subset of the remaining sensor pool `X`. -/
theorem mrgPool_subset (R X : Finset E) : mrgPool R X ⊆ X := by
  rw [mrgPool_def]; split_ifs; exacts [Finset.inter_subset_right, Finset.Subset.refl X]
/-- Whenever `X` is nonempty, `mrgPool R X` is nonempty. -/
theorem mrgPool_nonempty (R : Finset E) {X : Finset E} (hX : X.Nonempty) :
    (mrgPool R X).Nonempty := by rw [mrgPool_def]; split_ifs with h; exacts [h, hX]
/-- Whenever `R ⊆ X` and `R` is nonempty, `mrgPool R X` equals `R`. -/
theorem mrgPool_eq_of_subset {R X : Finset E} (hsub : R ⊆ X) (hR : R.Nonempty) :
    mrgPool R X = R := by rw [mrgPool_def, Finset.inter_eq_left.mpr hsub]; split_ifs; rfl
@[simp, grind =] theorem mrgPool_univ [Fintype E] (X : Finset E) : mrgPool Finset.univ X = X := by
  rw [mrgPool_def, Finset.univ_inter]; split_ifs <;> rfl
/-- Canonical element in a nonempty candidate pool `P` maximizing `marginalReturn f j S / c j`. -/
noncomputable def mrgStepElem (f : Finset E → ℝ) (c : E → ℝ) (P S : Finset E)
    (hP : P.Nonempty) : E :=
  Classical.choose (Finset.exists_max_image P (fun j ↦ marginalReturn f j S / c j) hP)
theorem mrgStepElem_def (f : Finset E → ℝ) (c : E → ℝ) (P S : Finset E) (hP : P.Nonempty) :
    mrgStepElem f c P S hP =
      Classical.choose (Finset.exists_max_image P (fun j ↦ marginalReturn f j S / c j) hP) := rfl
/-- The selected element `mrgStepElem f c P S hP` belongs to `P`. -/
theorem mrgStepElem_mem (f : Finset E → ℝ) (c : E → ℝ) (P S : Finset E) (hP : P.Nonempty) :
    mrgStepElem f c P S hP ∈ P :=
  (Classical.choose_spec (Finset.exists_max_image P (fun j ↦ marginalReturn f j S / c j) hP)).1
/-- Every element `j ∈ P` has marginal-return-to-cost ratio at most that of `mrgStepElem`. -/
theorem le_mrgStepElem_div (f : Finset E → ℝ) (c : E → ℝ) {P : Finset E} (S : Finset E)
    (hP : P.Nonempty) {j : E} (hj : j ∈ P) :
    marginalReturn f j S / c j ≤
      marginalReturn f (mrgStepElem f c P S hP) S / c (mrgStepElem f c P S hP) :=
  (Classical.choose_spec (Finset.exists_max_image P (fun x ↦ marginalReturn f x S / c x) hP)).2 j hj

/-- On any nonempty pool `P`, `mrgStepElem` attains `P.sup'` of the density ratio. -/
theorem mrgStepElem_div_eq_sup' (f : Finset E → ℝ) (c : E → ℝ) (P S : Finset E)
    (hP : P.Nonempty) :
    marginalReturn f (mrgStepElem f c P S hP) S / c (mrgStepElem f c P S hP) =
      P.sup' hP (fun j ↦ marginalReturn f j S / c j) :=
  le_antisymm (Finset.le_sup' (fun j ↦ marginalReturn f j S / c j) (mrgStepElem_mem f c P S hP))
    (Finset.sup'_le hP _ fun _ hj ↦ le_mrgStepElem_div f c S hP hj)
end PoolAndStepElem

section MRGAlgorithm
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- State `(S_t, X_t)` of the inner loop of Modified Randomized Greedy after `t` iterations,
initialized at `(∅, Finset.univ)` and removing one sampled ratio-maximizing element per step while
accepting it into `S` whenever the budget `B` is respected. -/
noncomputable def mrgState (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ)
    (R : ℕ → Finset E) : ℕ → Finset E × Finset E
  | 0 => (∅, Finset.univ)
  | t + 1 =>
    let st := mrgState f c B R t
    if hX : st.2.Nonempty then
      let j := mrgStepElem f c (mrgPool (R t) st.2) st.1 (mrgPool_nonempty (R t) hX)
      (if setCost c st.1 + c j ≤ B then insert j st.1 else st.1, st.2.erase j)
    else st
@[simp, grind =] theorem mrgState_zero (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ)
    (R : ℕ → Finset E) : mrgState f c B R 0 = (∅, Finset.univ) := rfl

/-- Candidate sensor chosen at active iteration `t` of `mrgState`. -/
noncomputable def mrgChoice (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) (t : ℕ)
    (hX : (mrgState f c B R t).2.Nonempty) : E :=
  mrgStepElem f c (mrgPool (R t) (mrgState f c B R t).2) (mrgState f c B R t).1
    (mrgPool_nonempty (R t) hX)
theorem mrgChoice_def (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) (t : ℕ)
    (hX : (mrgState f c B R t).2.Nonempty) :
    mrgChoice f c B R t hX =
      mrgStepElem f c (mrgPool (R t) (mrgState f c B R t).2) (mrgState f c B R t).1
        (mrgPool_nonempty (R t) hX) := rfl

/-- Step transition of `mrgState` when the remaining pool `X_t` is nonempty. -/
theorem mrgState_succ_of_nonempty (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E)
    {t : ℕ} (hX : (mrgState f c B R t).2.Nonempty) :
    mrgState f c B R (t + 1) =
      (if setCost c (mrgState f c B R t).1 + c (mrgChoice f c B R t hX) ≤ B then
          insert (mrgChoice f c B R t hX) (mrgState f c B R t).1 else (mrgState f c B R t).1,
        (mrgState f c B R t).2.erase (mrgChoice f c B R t hX)) := by
  simp only [mrgState, mrgChoice, hX, ↓reduceDIte]; congr

/-- Step transition of `mrgState` once the remaining pool `X_t` is empty. -/
theorem mrgState_succ_of_not_nonempty (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E)
    {t : ℕ} (hX : ¬ (mrgState f c B R t).2.Nonempty) :
    mrgState f c B R (t + 1) = mrgState f c B R t := by simp [mrgState, hX]

/-- `mrgChoice` always belongs to `mrgPool (R t) (mrgState f c B R t).2`. -/
theorem mrgChoice_mem_pool (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) (t : ℕ)
    (hX : (mrgState f c B R t).2.Nonempty) :
    mrgChoice f c B R t hX ∈ mrgPool (R t) (mrgState f c B R t).2 := mrgStepElem_mem _ _ _ _ _

/-- `mrgChoice` always belongs to the remaining sensor pool `(mrgState f c B R t).2`. -/
theorem mrgChoice_mem_snd (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) (t : ℕ)
    (hX : (mrgState f c B R t).2.Nonempty) : mrgChoice f c B R t hX ∈ (mrgState f c B R t).2 :=
  mrgPool_subset (R t) _ (mrgChoice_mem_pool f c B R t hX)

@[simp, grind =] theorem card_mrgState_snd (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ)
    (R : ℕ → Finset E) (t : ℕ) : (mrgState f c B R t).2.card = Fintype.card E - t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases hX : (mrgState f c B R t).2.Nonempty
    · rw [mrgState_succ_of_nonempty f c B R hX,
        Finset.card_erase_of_mem (mrgChoice_mem_snd f c B R t hX), ih]; omega
    · have h0 : (mrgState f c B R t).2.card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hX)
      rw [mrgState_succ_of_not_nonempty f c B R hX, h0]; omega

@[simp, grind =] theorem mrgState_snd_nonempty_iff (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ)
    (R : ℕ → Finset E) (t : ℕ) : (mrgState f c B R t).2.Nonempty ↔ t < Fintype.card E := by
  rw [← Finset.card_pos, card_mrgState_snd]; omega

@[simp, grind =] theorem mrgState_snd_card_eq_empty (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ)
    (R : ℕ → Finset E) : (mrgState f c B R (Fintype.card E)).2 = ∅ := by
  rw [← Finset.card_eq_zero, card_mrgState_snd, Nat.sub_self]

/-- The accepted selection and the remaining pool are disjoint at every iteration. -/
theorem disjoint_mrgState (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) (t : ℕ) :
    Disjoint (mrgState f c B R t).1 (mrgState f c B R t).2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases hX : (mrgState f c B R t).2.Nonempty
    · rw [mrgState_succ_of_nonempty f c B R hX]; dsimp only; split_ifs
      exacts [Finset.disjoint_insert_left.mpr
        ⟨Finset.notMem_erase _ _, ih.mono_right (Finset.erase_subset _ _)⟩,
        ih.mono_right (Finset.erase_subset _ _)]
    · rwa [mrgState_succ_of_not_nonempty f c B R hX]

/-- The accepted subset `(mrgState f c B R t).1` grows monotonically with `t`. -/
theorem monotone_mrgState_fst (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) :
    Monotone (fun t ↦ (mrgState f c B R t).1) :=
  monotone_nat_of_le_succ fun t ↦ by
    by_cases hX : (mrgState f c B R t).2.Nonempty
    · rw [mrgState_succ_of_nonempty f c B R hX]; dsimp only; split_ifs
      exacts [Finset.subset_insert _ _, Finset.Subset.refl _]
    · rw [mrgState_succ_of_not_nonempty f c B R hX]

/-- Whenever `0 ≤ B`, the accepted set at every iteration satisfies `setCost c S_t ≤ B`. -/
theorem setCost_mrgState_fst_le (f : Finset E → ℝ) (c : E → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (R : ℕ → Finset E) (t : ℕ) : setCost c (mrgState f c B R t).1 ≤ B := by
  induction t with
  | zero => simpa using hB
  | succ t ih =>
    by_cases hX : (mrgState f c B R t).2.Nonempty
    · rw [mrgState_succ_of_nonempty f c B R hX]; dsimp only; split_ifs with hacc
      · rw [setCost_insert c (Finset.disjoint_right.mp (disjoint_mrgState f c B R t)
          (mrgChoice_mem_snd f c B R t hX))]; linarith
      · exact ih
    · rwa [mrgState_succ_of_not_nonempty f c B R hX]

/-- Cost of the sensor considered at iteration `t` (`0` once the remaining pool is empty). -/
noncomputable def mrgStepCost (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E)
    (t : ℕ) : ℝ :=
  if hX : (mrgState f c B R t).2.Nonempty then c (mrgChoice f c B R t hX) else 0
theorem mrgStepCost_def (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) (t : ℕ) :
    mrgStepCost f c B R t =
      if hX : (mrgState f c B R t).2.Nonempty then c (mrgChoice f c B R t hX) else 0 := rfl

/-- Evaluation of `mrgStepCost` when the remaining pool is nonempty. -/
theorem mrgStepCost_of_nonempty (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E)
    {t : ℕ} (hX : (mrgState f c B R t).2.Nonempty) :
    mrgStepCost f c B R t = c (mrgChoice f c B R t hX) := by
  rw [mrgStepCost_def, dite_eq_left_of_eq_true (eq_true hX)]

/-- When element costs are nonnegative, `mrgStepCost` lies in `[0, maxCost c]`. -/
theorem mrgStepCost_mem_Icc (f : Finset E → ℝ) {c : E → ℝ} (hc : ∀ j, 0 ≤ c j) (B : ℝ)
    (R : ℕ → Finset E) (t : ℕ) : mrgStepCost f c B R t ∈ Set.Icc 0 (maxCost c) := by
  rw [mrgStepCost_def]; split_ifs; exacts [⟨hc _, le_maxCost c _⟩, ⟨le_rfl, maxCost_nonneg hc⟩]

/-- Subset constructed by the inner `while` loop of Modified Randomized Greedy. -/
noncomputable def mrgLoopSet (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) :
    Finset E := (mrgState f c B R (Fintype.card E)).1
theorem mrgLoopSet_def (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) :
    mrgLoopSet f c B R = (mrgState f c B R (Fintype.card E)).1 := rfl

/-- For every `t ≤ Fintype.card E`, `(mrgState f c B R t).1 ⊆ mrgLoopSet f c B R`. -/
theorem mrgState_fst_subset_mrgLoopSet (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E)
    {t : ℕ} (ht : t ≤ Fintype.card E) : (mrgState f c B R t).1 ⊆ mrgLoopSet f c B R :=
  monotone_mrgState_fst f c B R ht
end MRGAlgorithm

section BestSingleton
variable {E : Type*} [Fintype E]
/-- Best budget-feasible singleton `{j_max}` maximizing `f {j}` over `{j | c j ≤ B}` (`∅` if no
budget-feasible singleton exists). -/
noncomputable def mrgBestSingleton (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) : Finset E :=
  let feas := (Finset.univ : Finset E).filter fun j ↦ c j ≤ B
  if h : feas.Nonempty then {Classical.choose (Finset.exists_max_image feas (fun j ↦ f {j}) h)}
  else ∅
theorem mrgBestSingleton_def (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) :
    mrgBestSingleton f c B =
      let feas := (Finset.univ : Finset E).filter fun j ↦ c j ≤ B
      if h : feas.Nonempty then {Classical.choose (Finset.exists_max_image feas (fun j ↦ f {j}) h)}
      else ∅ := rfl
end BestSingleton

section MRGRunAndContraction
variable {E : Type*} [Fintype E] [DecidableEq E]
/-- Complete Modified Randomized Greedy (`MRG`) output comparing `mrgLoopSet` against the best
budget-feasible singleton `mrgBestSingleton`. -/
noncomputable def mrgRun (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) : Finset E :=
  if ((Finset.univ : Finset E).filter fun j ↦ c j ≤ B).Nonempty ∧
      f (mrgLoopSet f c B R) < f (mrgBestSingleton f c B) then mrgBestSingleton f c B
  else mrgLoopSet f c B R
theorem mrgRun_def (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) :
    mrgRun f c B R =
      if ((Finset.univ : Finset E).filter fun j ↦ c j ≤ B).Nonempty ∧
          f (mrgLoopSet f c B R) < f (mrgBestSingleton f c B) then mrgBestSingleton f c B
      else mrgLoopSet f c B R := rfl

/-- Whenever `0 ≤ B`, `mrgRun` returns a budget-feasible subset `setCost c (mrgRun f c B R) ≤ B`. -/
theorem setCost_mrgRun_le (f : Finset E → ℝ) (c : E → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (R : ℕ → Finset E) : setCost c (mrgRun f c B R) ≤ B := by
  rw [mrgRun_def]; split_ifs with h
  · rw [mrgBestSingleton_def, dite_eq_left_of_eq_true (eq_true h.1), setCost_singleton]
    exact (Finset.mem_filter.mp (Classical.choose_spec
      (Finset.exists_max_image ((Finset.univ : Finset E).filter fun j ↦ c j ≤ B)
        (fun j ↦ f {j}) h.1)).1).2
  · exact setCost_mrgState_fst_le f c hB R (Fintype.card E)

/-- The objective value of `mrgRun` is always at least that of `mrgLoopSet`. -/
theorem mrgLoopSet_le_mrgRun (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) :
    f (mrgLoopSet f c B R) ≤ f (mrgRun f c B R) := by
  rw [mrgRun_def]; split_ifs with h; exacts [h.2.le, le_rfl]

/-- Every budget-feasible singleton `{j}` (`c j ≤ B`) has objective value at most
`f (mrgRun f c B R)`. -/
theorem singleton_le_mrgRun (f : Finset E → ℝ) (c : E → ℝ) {B : ℝ} (R : ℕ → Finset E) {j : E}
    (hj : c j ≤ B) : f {j} ≤ f (mrgRun f c B R) := by
  let feas := (Finset.univ : Finset E).filter fun x ↦ c x ≤ B
  have hj_mem : j ∈ feas := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  have hne : feas.Nonempty := ⟨j, hj_mem⟩
  have hj_le_best : f {j} ≤ f (mrgBestSingleton f c B) := by
    rw [mrgBestSingleton_def, dite_eq_left_of_eq_true (eq_true hne)]
    exact (Classical.choose_spec (Finset.exists_max_image feas (fun x ↦ f {x}) hne)).2 j hj_mem
  rw [mrgRun_def]; split_ifs with h
  · exact hj_le_best
  · push Not at h; exact hj_le_best.trans (h hne)

/-- On a nonempty ground set where every sensor satisfies `c j ≤ B`, `f (mrgRun f c B R)` equals the
maximum of `f (mrgLoopSet f c B R)` and the best singleton value over the entire ground set. -/
theorem mrgRun_val_eq_max [Nonempty E] (f : Finset E → ℝ) {c : E → ℝ} {B : ℝ}
    (hcB : ∀ j, c j ≤ B) (R : ℕ → Finset E) :
    f (mrgRun f c B R) =
      max (f (mrgLoopSet f c B R)) (Finset.univ.sup' Finset.univ_nonempty fun j ↦ f {j}) := by
  refine le_antisymm ?_ (max_le (mrgLoopSet_le_mrgRun f c B R)
    (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ singleton_le_mrgRun f c R (hcB j)))
  rw [mrgRun_def]; split_ifs with h
  · rw [mrgBestSingleton_def, dite_eq_left_of_eq_true (eq_true h.1)]
    exact (Finset.le_sup' (fun j ↦ f {j}) (Finset.mem_univ _)).trans (le_max_right _ _)
  · exact le_max_left _ _

/-- Deterministic Modified Greedy (`MG`) specialization sampling `Finset.univ` at every step. -/
noncomputable def mrgDetRun (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) : Finset E :=
  mrgRun f c B (fun _ ↦ Finset.univ)
theorem mrgDetRun_def (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) :
    mrgDetRun f c B = mrgRun f c B (fun _ ↦ Finset.univ) := rfl

/-! ### Step-efficiency ratio and marginal-return-per-cost comparison -/

/-- Step-efficiency ratio `η_t` of iteration `t` of `MRG`: the ratio between the selected element's
marginal-return-to-cost density and the maximum marginal-return-to-cost density across the remaining
pool `X_t` (equal to `1` when the maximum density is nonpositive or `X_t` is empty). -/
noncomputable def mrgStepEff (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E)
    (t : ℕ) : ℝ :=
  let st := mrgState f c B R t
  if hX : st.2.Nonempty then
    let maxR := st.2.sup' hX (fun j ↦ marginalReturn f j st.1 / c j)
    let gotR := marginalReturn f (mrgChoice f c B R t hX) st.1 / c (mrgChoice f c B R t hX)
    if 0 < maxR then gotR / maxR else 1
  else 1
theorem mrgStepEff_def (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) (t : ℕ) :
    mrgStepEff f c B R t =
      let st := mrgState f c B R t
      if hX : st.2.Nonempty then
        let maxR := st.2.sup' hX (fun j ↦ marginalReturn f j st.1 / c j)
        let gotR := marginalReturn f (mrgChoice f c B R t hX) st.1 / c (mrgChoice f c B R t hX)
        if 0 < maxR then gotR / maxR else 1
      else 1 := rfl

/-- When `f` is monotone and all element costs are strictly positive, `mrgStepEff` takes values in
`[0, 1]` at every iteration. -/
theorem mrgStepEff_mem_Icc {f : Finset E → ℝ} (hf : Monotone f) {c : E → ℝ} (hc : ∀ j, 0 < c j)
    (B : ℝ) (R : ℕ → Finset E) (t : ℕ) : mrgStepEff f c B R t ∈ Set.Icc 0 1 := by
  rw [mrgStepEff_def]; dsimp only; split_ifs with hX hmax
  · have hgot0 : 0 ≤ marginalReturn f (mrgChoice f c B R t hX) (mrgState f c B R t).1 /
        c (mrgChoice f c B R t hX) := div_nonneg (hf.marginalReturn_nonneg _ _) (hc _).le
    exact ⟨div_nonneg hgot0 hmax.le, (div_le_one hmax).mpr
      (Finset.le_sup' (fun j ↦ marginalReturn f j (mrgState f c B R t).1 / c j)
        (mrgChoice_mem_snd f c B R t hX))⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- **Step-efficiency density inequality**: when `f` is monotone and `0 < c j` for all `j`, the
selected element `mrgChoice f c B R t hX` achieves marginal-return-to-cost density at least
`mrgStepEff f c B R t` times that of any remaining candidate `j ∈ (mrgState f c B R t).2`. -/
theorem mrgStepEff_mul_div_le {f : Finset E → ℝ} (hf : Monotone f) {c : E → ℝ}
    (hc : ∀ j, 0 < c j) (B : ℝ) (R : ℕ → Finset E) {t : ℕ}
    (hX : (mrgState f c B R t).2.Nonempty) {j : E} (hj : j ∈ (mrgState f c B R t).2) :
    mrgStepEff f c B R t * (marginalReturn f j (mrgState f c B R t).1 / c j) ≤
      marginalReturn f (mrgChoice f c B R t hX) (mrgState f c B R t).1 /
        c (mrgChoice f c B R t hX) := by
  let S := (mrgState f c B R t).1; let X := (mrgState f c B R t).2
  let maxR := X.sup' hX (fun x ↦ marginalReturn f x S / c x)
  let gotR := marginalReturn f (mrgChoice f c B R t hX) S / c (mrgChoice f c B R t hX)
  have hj_le := Finset.le_sup' (fun x ↦ marginalReturn f x S / c x) hj
  have hgot0 : 0 ≤ gotR := div_nonneg (hf.marginalReturn_nonneg _ _) (hc _).le
  rw [mrgStepEff_def, dite_eq_left_of_eq_true (eq_true hX)]
  change (if 0 < maxR then gotR / maxR else 1) * (marginalReturn f j S / c j) ≤ gotR
  split_ifs with hpos
  · exact (mul_le_mul_of_nonneg_left hj_le (div_nonneg hgot0 hpos.le)).trans_eq
      (div_mul_cancel₀ gotR hpos.ne')
  · push Not at hpos
    rw [le_antisymm (hj_le.trans hpos) (div_nonneg (hf.marginalReturn_nonneg _ _) (hc _).le),
      mul_zero]; exact hgot0

@[simp, grind =] theorem mrgStepEff_univ (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (t : ℕ) :
    mrgStepEff f c B (fun _ ↦ Finset.univ) t = 1 := by
  rw [mrgStepEff_def]; dsimp only; split_ifs with hX hpos
  · have heq : marginalReturn f (mrgChoice f c B (fun _ ↦ Finset.univ) t hX)
          (mrgState f c B (fun _ ↦ Finset.univ) t).1 /
          c (mrgChoice f c B (fun _ ↦ Finset.univ) t hX) =
        (mrgState f c B (fun _ ↦ Finset.univ) t).2.sup' hX
          (fun j ↦ marginalReturn f j (mrgState f c B (fun _ ↦ Finset.univ) t).1 / c j) := by
      rw [mrgChoice_def, mrgStepElem_div_eq_sup']; simp [mrgPool_univ]
    rw [heq, div_self hpos.ne']
  · rfl
  · rfl

/-- Cumulative set of all candidate elements `j_0, ..., j_{t-1}` examined during the first `t`
iterations of `mrgState` (prior to budget-rejection filtering). -/
noncomputable def mrgPrefixSet (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ)
    (R : ℕ → Finset E) : ℕ → Finset E
  | 0 => ∅
  | t + 1 =>
    if hX : (mrgState f c B R t).2.Nonempty then
      insert (mrgChoice f c B R t hX) (mrgPrefixSet f c B R t)
    else mrgPrefixSet f c B R t
@[simp, grind =] theorem mrgPrefixSet_zero (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ)
    (R : ℕ → Finset E) : mrgPrefixSet f c B R 0 = ∅ := rfl

/-- Step formula for `mrgPrefixSet` when the remaining pool is nonempty. -/
theorem mrgPrefixSet_succ_of_nonempty (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E)
    {t : ℕ} (hX : (mrgState f c B R t).2.Nonempty) :
    mrgPrefixSet f c B R (t + 1) = insert (mrgChoice f c B R t hX) (mrgPrefixSet f c B R t) := by
  dsimp [mrgPrefixSet]; rw [dite_eq_left_of_eq_true (eq_true hX)]

/-- `mrgPrefixSet` is monotone with respect to the step index `t`. -/
theorem monotone_mrgPrefixSet (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) :
    Monotone (mrgPrefixSet f c B R) :=
  monotone_nat_of_le_succ fun t ↦ by
    dsimp [mrgPrefixSet]; split_ifs; exacts [Finset.subset_insert _ _, Finset.Subset.refl _]

/-- Exact complement identity: at every iteration `t`, the remaining pool `(mrgState f c B R t).2`
is `Finset.univ \ mrgPrefixSet f c B R t`. -/
theorem mrgState_snd_eq_univ_sdiff (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E)
    (t : ℕ) : (mrgState f c B R t).2 = Finset.univ \ mrgPrefixSet f c B R t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases hX : (mrgState f c B R t).2.Nonempty
    · rw [mrgState_succ_of_nonempty f c B R hX, mrgPrefixSet_succ_of_nonempty f c B R hX, ih]
      ext x; simp
    · rw [mrgState_succ_of_not_nonempty f c B R hX]; dsimp [mrgPrefixSet]
      rw [dite_eq_right_of_eq_false (eq_false hX), ← ih, Finset.not_nonempty_iff_eq_empty.mp hX]

/-- At any active step `t`, `mrgChoice` is fresh (`∉ mrgPrefixSet f c B R t`). -/
theorem mrgChoice_notMem_mrgPrefixSet (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E)
    {t : ℕ} (hX : (mrgState f c B R t).2.Nonempty) :
    mrgChoice f c B R t hX ∉ mrgPrefixSet f c B R t := by
  have hmem := mrgChoice_mem_snd f c B R t hX
  rw [mrgState_snd_eq_univ_sdiff] at hmem; exact (Finset.mem_sdiff.mp hmem).2

/-- For every `m ≤ Fintype.card E`, `mrgPrefixSet f c B R m` has cardinality `m` and additive cost
equal to `∑ s ∈ Finset.range m, mrgStepCost f c B R s`. -/
theorem card_and_setCost_mrgPrefixSet (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E)
    {m : ℕ} (hm : m ≤ Fintype.card E) :
    (mrgPrefixSet f c B R m).card = m ∧
      setCost c (mrgPrefixSet f c B R m) = ∑ s ∈ Finset.range m, mrgStepCost f c B R s := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < Fintype.card E := Nat.lt_of_succ_le hm
    obtain ⟨hcard, hcost⟩ := ih hk_lt.le
    have hX := (mrgState_snd_nonempty_iff f c B R k).mpr hk_lt
    have hnotMem := mrgChoice_notMem_mrgPrefixSet f c B R hX
    rw [mrgPrefixSet_succ_of_nonempty f c B R hX, Finset.card_insert_of_notMem hnotMem, hcard,
      setCost_insert c hnotMem, hcost, Finset.sum_range_succ, mrgStepCost_of_nonempty f c B R hX]
    exact ⟨rfl, add_comm _ _⟩

@[simp, grind =] theorem mrgPrefixSet_card_eq_univ (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ)
    (R : ℕ → Finset E) : mrgPrefixSet f c B R (Fintype.card E) = Finset.univ :=
  Finset.eq_univ_of_card _ (card_and_setCost_mrgPrefixSet f c B R le_rfl).1

/-- Summing `mrgStepCost` over all `Fintype.card E` steps recovers `setCost c Finset.univ`. -/
theorem sum_range_card_mrgStepCost (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) :
    ∑ s ∈ Finset.range (Fintype.card E), mrgStepCost f c B R s = setCost c Finset.univ := by
  rw [← (card_and_setCost_mrgPrefixSet f c B R le_rfl).2, mrgPrefixSet_card_eq_univ]

/-- Whenever cumulative step costs up to `k ≤ Fintype.card E` do not exceed `B` (under nonnegative
costs), no candidate has been rejected prior to `k`, so `(mrgState f c B R k).1` coincides with
`mrgPrefixSet f c B R k`. -/
theorem mrgState_fst_eq_mrgPrefixSet_of_sum_le (f : Finset E → ℝ) {c : E → ℝ} (hc : ∀ j, 0 ≤ c j)
    {B : ℝ} (R : ℕ → Finset E) {k : ℕ} (hk : k ≤ Fintype.card E)
    (hsum : ∑ s ∈ Finset.range k, mrgStepCost f c B R s ≤ B) :
    (mrgState f c B R k).1 = mrgPrefixSet f c B R k := by
  induction k with
  | zero => simp
  | succ t ih =>
    have ht_lt : t < Fintype.card E := Nat.lt_of_succ_le hk
    have hX := (mrgState_snd_nonempty_iff f c B R t).mpr ht_lt
    rw [Finset.sum_range_succ, mrgStepCost_of_nonempty f c B R hX] at hsum
    have heq_t := ih ht_lt.le (by linarith [hc (mrgChoice f c B R t hX)])
    have hcost_t : setCost c (mrgState f c B R t).1 =
        ∑ s ∈ Finset.range t, mrgStepCost f c B R s := by
      rw [heq_t, (card_and_setCost_mrgPrefixSet f c B R ht_lt.le).2]
    have hacc : setCost c (mrgState f c B R t).1 + c (mrgChoice f c B R t hX) ≤ B := by linarith
    rw [mrgState_succ_of_nonempty f c B R hX, mrgPrefixSet_succ_of_nonempty f c B R hX]
    dsimp only; split_ifs; rw [heq_t]

/-- Budget stopping step `τ*` of `MRG`: the smallest `m ≤ Fintype.card E` whose cumulative
examined-element cost `∑_{s < m} mrgStepCost f c B R s` is at least `B` (defaulting to
`Fintype.card E` when `setCost c Finset.univ < B`). -/
noncomputable def mrgBudgetStop (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) : ℕ :=
  @dite ℕ (∃ m, m ≤ Fintype.card E ∧ B ≤ ∑ s ∈ Finset.range m, mrgStepCost f c B R s)
    (Classical.dec _) (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ Fintype.card E)
theorem mrgBudgetStop_def (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) :
    mrgBudgetStop f c B R =
      @dite ℕ (∃ m, m ≤ Fintype.card E ∧ B ≤ ∑ s ∈ Finset.range m, mrgStepCost f c B R s)
        (Classical.dec _) (fun h ↦ @Nat.find _ (Classical.decPred _) h)
        (fun _ ↦ Fintype.card E) := rfl
/-- `mrgBudgetStop` never exceeds `Fintype.card E`. -/
theorem mrgBudgetStop_le_card (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E) :
    mrgBudgetStop f c B R ≤ Fintype.card E := by
  classical rw [mrgBudgetStop_def]; split_ifs with h
  exacts [(@Nat.find_spec _ (Classical.decPred _) h).1, le_rfl]
/-- Whenever `B ≤ setCost c Finset.univ`, cumulative step costs up to `mrgBudgetStop` reach at
least `B`. -/
theorem le_sum_mrgBudgetStop (f : Finset E → ℝ) (c : E → ℝ) {B : ℝ}
    (hB : B ≤ setCost c Finset.univ) (R : ℕ → Finset E) :
    B ≤ ∑ s ∈ Finset.range (mrgBudgetStop f c B R), mrgStepCost f c B R s := by
  have hex : ∃ m, m ≤ Fintype.card E ∧ B ≤ ∑ s ∈ Finset.range m, mrgStepCost f c B R s :=
    ⟨Fintype.card E, le_rfl, (sum_range_card_mrgStepCost f c B R).symm ▸ hB⟩
  rw [mrgBudgetStop_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (@Nat.find_spec _ (Classical.decPred _) hex).2
/-- Strictly before `mrgBudgetStop`, cumulative step costs remain strictly less than `B`. -/
theorem sum_lt_of_lt_mrgBudgetStop (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) (R : ℕ → Finset E)
    {k : ℕ} (hk : k < mrgBudgetStop f c B R) :
    ∑ s ∈ Finset.range k, mrgStepCost f c B R s < B := by
  classical rw [mrgBudgetStop_def] at hk; split_ifs at hk with hex
  · exact lt_of_not_ge fun hge ↦ @Nat.find_min _ (Classical.decPred _) hex k hk
      ⟨hk.le.trans (@Nat.find_spec _ (Classical.decPred _) hex).1, hge⟩
  · push Not at hex; exact hex k hk.le
/-- When `0 < B`, `mrgBudgetStop` is at least `1` whenever `B ≤ setCost c Finset.univ`. -/
theorem one_le_mrgBudgetStop (f : Finset E → ℝ) (c : E → ℝ) {B : ℝ} (hB0 : 0 < B)
    (hB : B ≤ setCost c Finset.univ) (R : ℕ → Finset E) : 1 ≤ mrgBudgetStop f c B R := by
  by_contra! h0; have hle := le_sum_mrgBudgetStop f c hB R
  rw [Nat.lt_one_iff.mp h0, Finset.range_zero, Finset.sum_empty] at hle; linarith
private lemma list_sum_take_le_sum {l : List ℝ} (hl : ∀ x ∈ l, 0 ≤ x) (k : ℕ) :
    (l.take k).sum ≤ l.sum := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    rcases k with _ | k'
    · exact List.sum_nonneg hl
    · exact add_le_add le_rfl (ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx)) k')
/-- **Stopping-time cardinality bound**: under nonnegative costs and `0 < B`, `mrgBudgetStop` never
exceeds the sorted-cost threshold `budgetCardBound c B`. -/
theorem mrgBudgetStop_le_budgetCardBound (f : Finset E → ℝ) {c : E → ℝ} (hc : ∀ j, 0 ≤ c j)
    {B : ℝ} (hB0 : 0 < B) (R : ℕ → Finset E) :
    mrgBudgetStop f c B R ≤ budgetCardBound c B := by
  by_cases hB : B ≤ setCost c Finset.univ
  · have hm1 := one_le_mrgBudgetStop f c hB0 hB R
    have hlt : mrgBudgetStop f c B R - 1 < mrgBudgetStop f c B R := by omega
    obtain ⟨hcard, hcost⟩ := card_and_setCost_mrgPrefixSet f c B R
      (hlt.le.trans (mrgBudgetStop_le_card f c B R))
    have hcard_lt := card_lt_budgetCardBound_of_setCost_lt hc hB
      (hcost ▸ sum_lt_of_lt_mrgBudgetStop f c B R hlt)
    rw [hcard] at hcard_lt; omega
  · push Not at hB
    have hno : ¬ ∃ k, k ≤ Fintype.card E ∧ B ≤ ((sortedCosts c).take k).sum := by
      rintro ⟨k, _, hkB⟩
      have hnonneg : ∀ x ∈ sortedCosts c, 0 ≤ x := fun x hx ↦ by
        obtain ⟨j, rfl⟩ := mem_sortedCosts_iff.mp hx; exact hc j
      have htake_le := list_sum_take_le_sum hnonneg k; rw [sum_sortedCosts] at htake_le; linarith
    rw [budgetCardBound_def, dite_eq_right_of_eq_false (eq_false hno)]
    exact mrgBudgetStop_le_card f c B R

/-- **Greedy step-contraction up to `mrgBudgetStop`**: for any normalized weak-submodular `f` with
`weakSubmodularityConst f ≤ w` (`1 ≤ w`), positive element costs `0 < c j`, `0 < B`, and
budget-feasible `S_opt` (`setCost c S_opt ≤ B`), the prefix selection at `m = mrgBudgetStop f c B R`
satisfies
`(1 - exp (-(∑_{s < m} mrgStepCost f c B R s * mrgStepEff f c B R s) / (w * B))) * f S_opt ≤ f A_m`.
-/
theorem one_sub_exp_mul_le_mrgPrefixSet {f : Finset E → ℝ} (hf : IsWeakSubmodular f)
    (hf0 : f ∅ = 0) {w : ℝ} (hw1 : 1 ≤ w) (hw : weakSubmodularityConst f ≤ w)
    {c : E → ℝ} {B : ℝ} (hc0 : ∀ j, 0 < c j) (hB0 : 0 < B)
    (R : ℕ → Finset E) {S_opt : Finset E} (hS_opt : setCost c S_opt ≤ B) :
    let m := mrgBudgetStop f c B R
    (1 - Real.exp (-(∑ s ∈ Finset.range m, mrgStepCost f c B R s * mrgStepEff f c B R s) /
        (w * B))) * f S_opt ≤ f (mrgPrefixSet f c B R m) := by
  intro m
  have hc_nonneg : ∀ j, 0 ≤ c j := fun j ↦ (hc0 j).le
  have hSopt_nonneg : 0 ≤ f S_opt := hf0 ▸ hf.monotone (Finset.empty_subset S_opt)
  have hwB_pos : 0 < w * B := mul_pos (zero_lt_one.trans_le hw1) hB0
  by_cases hgap : f S_opt ≤ f (mrgPrefixSet f c B R m)
  · exact (mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (-(∑ s ∈ Finset.range m,
      mrgStepCost f c B R s * mrgStepEff f c B R s) / (w * B))]) hSopt_nonneg).trans
      ((one_mul _).le.trans hgap)
  · push Not at hgap
    suffices hrec : ∀ k ≤ m, f S_opt - f (mrgPrefixSet f c B R k) ≤
        Real.exp (-(∑ s ∈ Finset.range k, mrgStepCost f c B R s * mrgStepEff f c B R s) /
          (w * B)) * f S_opt by linarith [hrec m le_rfl]
    intro k hk; induction k with
    | zero => simp [hf0]
    | succ s ih =>
      have hs_lt_m : s < m := Nat.lt_of_succ_le hk
      have hs_lt_card : s < Fintype.card E := hs_lt_m.trans_le (mrgBudgetStop_le_card f c B R)
      have hX := (mrgState_snd_nonempty_iff f c B R s).mpr hs_lt_card
      have hS_eq := mrgState_fst_eq_mrgPrefixSet_of_sum_le f hc_nonneg R hs_lt_card.le
        (sum_lt_of_lt_mrgBudgetStop f c B R hs_lt_m).le
      let As := mrgPrefixSet f c B R s; let js := mrgChoice f c B R s hX
      let Cs := mrgStepCost f c B R s; let ηs := mrgStepEff f c B R s
      have hCs_eq : Cs = c js := mrgStepCost_of_nonempty f c B R hX
      have hCs_pos : 0 < Cs := hCs_eq ▸ hc0 js
      have hrem_pos : 0 ≤ f S_opt - f As := by
        linarith [hf.monotone (monotone_mrgPrefixSet f c B R hs_lt_m.le)]
      have hunion : f S_opt - f As ≤ w * ∑ j ∈ S_opt \ As, marginalReturn f j As :=
        (sub_le_sub_right (hf.monotone Finset.subset_union_right) _).trans
          (hf.union_sub_le_mul_sum_sdiff hw As S_opt)
      have hpt : ∀ j ∈ S_opt \ As,
          ηs * marginalReturn f j As ≤ c j * (marginalReturn f js As / Cs) := fun j hj ↦ by
        have hjX : j ∈ (mrgState f c B R s).2 := by
          rw [mrgState_snd_eq_univ_sdiff]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, (Finset.mem_sdiff.mp hj).2⟩
        have hrat := mrgStepEff_mul_div_le hf.monotone hc0 B R hX hjX
        rw [hS_eq, ← hCs_eq] at hrat
        have hmul := mul_le_mul_of_nonneg_left hrat (hc0 j).le
        rwa [← mul_assoc, mul_comm (c j) ηs, mul_assoc, mul_div_cancel₀ _ (hc0 j).ne'] at hmul
      have hsum_bound : ηs * (f S_opt - f As) ≤ w * B * (marginalReturn f js As / Cs) := by
        calc
          ηs * (f S_opt - f As) ≤ ηs * (w * ∑ j ∈ S_opt \ As, marginalReturn f j As) :=
            mul_le_mul_of_nonneg_left hunion (mrgStepEff_mem_Icc hf.monotone hc0 B R s).1
          _ = w * ∑ j ∈ S_opt \ As, ηs * marginalReturn f j As := by
            rw [← mul_assoc, mul_comm ηs w, mul_assoc, Finset.mul_sum]
          _ ≤ w * ∑ j ∈ S_opt \ As, c j * (marginalReturn f js As / Cs) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (zero_le_one.trans hw1)
          _ = w * (setCost c (S_opt \ As)) * (marginalReturn f js As / Cs) := by
            rw [← Finset.sum_mul, ← setCost_def, mul_assoc]
          _ ≤ w * B * (marginalReturn f js As / Cs) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              ((setCost_sdiff_le hc_nonneg S_opt As).trans hS_opt) (zero_le_one.trans hw1))
              (div_nonneg (hf.marginalReturn_nonneg _ _) hCs_pos.le)
      have hgain_ge : Cs * ηs / (w * B) * (f S_opt - f As) ≤ marginalReturn f js As := by
        have hmul := mul_le_mul_of_nonneg_left hsum_bound (div_nonneg hCs_pos.le hwB_pos.le)
        have h1 : Cs / (w * B) * (ηs * (f S_opt - f As)) =
            Cs * ηs / (w * B) * (f S_opt - f As) := by ring
        have h2 : Cs / (w * B) * (w * B * (marginalReturn f js As / Cs)) =
            marginalReturn f js As := by field_simp [hwB_pos.ne', hCs_pos.ne']
        rwa [h1, h2] at hmul
      have hstep_eq : f (mrgPrefixSet f c B R (s + 1)) - f As = marginalReturn f js As := by
        rw [mrgPrefixSet_succ_of_nonempty f c B R hX, ← marginalReturn_def]
      calc
        f S_opt - f (mrgPrefixSet f c B R (s + 1))
            = (f S_opt - f As) - (f (mrgPrefixSet f c B R (s + 1)) - f As) := by ring
        _ ≤ (1 - Cs * ηs / (w * B)) * (f S_opt - f As) := by rw [hstep_eq]; linarith
        _ ≤ Real.exp (-(Cs * ηs / (w * B))) * (f S_opt - f As) :=
            mul_le_mul_of_nonneg_right
              (by linarith [Real.add_one_le_exp (-(Cs * ηs / (w * B)))]) hrem_pos
        _ ≤ Real.exp (-(Cs * ηs / (w * B))) *
              (Real.exp (-(∑ r ∈ Finset.range s,
                mrgStepCost f c B R r * mrgStepEff f c B R r) / (w * B)) * f S_opt) :=
            mul_le_mul_of_nonneg_left (ih hs_lt_m.le) (Real.exp_pos _).le
        _ = Real.exp (-(∑ r ∈ Finset.range (s + 1),
              mrgStepCost f c B R r * mrgStepEff f c B R r) / (w * B)) * f S_opt := by
            rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ]; congr 2; dsimp [Cs, ηs]; ring

/-- **Singleton-augmented combination bound**: under `IsWeakSubmodular f`, `f ∅ = 0`,
`weakSubmodularityConst f ≤ w` (`1 ≤ w`), `0 ≤ c j ≤ B`, and `0 < B`, the prefix value at
`mrgBudgetStop` satisfies `f (mrgPrefixSet f c B R m) ≤ 2 * w ^ 2 * f (mrgRun f c B R)`. -/
theorem mrgPrefixSet_mrgBudgetStop_le_two_mul_sq_mrgRun {f : Finset E → ℝ} (hf : IsWeakSubmodular f)
    (hf0 : f ∅ = 0) {w : ℝ} (hw1 : 1 ≤ w) (hw : weakSubmodularityConst f ≤ w)
    {c : E → ℝ} {B : ℝ} (hc0 : ∀ j, 0 ≤ c j) (hcB : ∀ j, c j ≤ B) (hB0 : 0 < B)
    (R : ℕ → Finset E) :
    f (mrgPrefixSet f c B R (mrgBudgetStop f c B R)) ≤ 2 * w ^ 2 * f (mrgRun f c B R) := by
  let m := mrgBudgetStop f c B R
  have hm_card : m ≤ Fintype.card E := mrgBudgetStop_le_card f c B R
  have hrun_nonneg : 0 ≤ f (mrgRun f c B R) := hf0 ▸ hf.monotone (Finset.empty_subset _)
  by_cases hsum : ∑ s ∈ Finset.range m, mrgStepCost f c B R s ≤ B
  · have hA_eq := mrgState_fst_eq_mrgPrefixSet_of_sum_le f hc0 R hm_card hsum
    exact ((hA_eq ▸ hf.monotone (mrgState_fst_subset_mrgLoopSet f c B R hm_card)).trans
      (mrgLoopSet_le_mrgRun f c B R)).trans (le_mul_of_one_le_left hrun_nonneg (by nlinarith))
  · push Not at hsum
    have hm_pos : 1 ≤ m := by
      by_contra! h0
      rw [Nat.lt_one_iff.mp h0, Finset.range_zero, Finset.sum_empty] at hsum; linarith
    let k := m - 1; have hk_lt_m : k < m := by omega
    have hk_lt_card : k < Fintype.card E := hk_lt_m.trans_le hm_card
    have hX := (mrgState_snd_nonempty_iff f c B R k).mpr hk_lt_card
    have hSk_eq := mrgState_fst_eq_mrgPrefixSet_of_sum_le f hc0 R hk_lt_card.le
      (sum_lt_of_lt_mrgBudgetStop f c B R hk_lt_m).le
    have hAk_le_run : f (mrgPrefixSet f c B R k) ≤ f (mrgRun f c B R) :=
      (hSk_eq ▸ hf.monotone (mrgState_fst_subset_mrgLoopSet f c B R hk_lt_card.le)).trans
        (mrgLoopSet_le_mrgRun f c B R)
    let jk := mrgChoice f c B R k hX
    have hAm_eq : mrgPrefixSet f c B R m = insert jk (mrgPrefixSet f c B R k) := by
      rw [show m = k + 1 by omega, mrgPrefixSet_succ_of_nonempty f c B R hX]
    have hmg_le : marginalReturn f jk (mrgPrefixSet f c B R k) ≤ w * f {jk} := by
      simpa only [marginalReturn_empty_of_map_empty hf0] using
        hf.marginalReturn_le_mul_of_le hw (Finset.empty_subset _)
          (mrgChoice_notMem_mrgPrefixSet f c B R hX)
    calc
      f (mrgPrefixSet f c B R m)
          = f (mrgPrefixSet f c B R k) + marginalReturn f jk (mrgPrefixSet f c B R k) := by
            rw [hAm_eq, add_marginalReturn]
      _ ≤ f (mrgPrefixSet f c B R k) + w * f {jk} := add_le_add le_rfl hmg_le
      _ ≤ f (mrgRun f c B R) + w * f (mrgRun f c B R) := add_le_add hAk_le_run
            (mul_le_mul_of_nonneg_left (singleton_le_mrgRun f c R (hcB jk)) (zero_le_one.trans hw1))
      _ = (1 + w) * f (mrgRun f c B R) := by ring
      _ ≤ 2 * w ^ 2 * f (mrgRun f c B R) :=
            mul_le_mul_of_nonneg_right (by nlinarith : 1 + w ≤ 2 * w ^ 2) hrun_nonneg

/-- Whenever `0 ≤ B`, `mrgDetRun f c B` is budget-feasible. -/
theorem setCost_mrgDetRun_le (f : Finset E → ℝ) (c : E → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    setCost c (mrgDetRun f c B) ≤ B := setCost_mrgRun_le f c hB _

/-- **Deterministic weak-submodular Modified Greedy guarantee**: for any normalized weak-submodular
objective `f` with `1 ≤ weakSubmodularityConst f`, positive sensor costs `0 < c j ≤ B`, budget
`0 < B`, and budget-feasible `S_opt` with `0 < f S_opt`, deterministic Modified Greedy `mrgDetRun`
achieves approximation ratio at least `(1 - exp (-1 / w_f)) / (2 * w_f ^ 2)`. -/
theorem approx_le_mrgDetRun_div {f : Finset E → ℝ} (hf : IsWeakSubmodular f) (hf0 : f ∅ = 0)
    (hw1 : 1 ≤ weakSubmodularityConst f) {c : E → ℝ} {B : ℝ} (hc0 : ∀ j, 0 < c j)
    (hcB : ∀ j, c j ≤ B) (hB0 : 0 < B) {S_opt : Finset E} (hS_opt : setCost c S_opt ≤ B)
    (hf_pos : 0 < f S_opt) :
    (1 - Real.exp (-1 / weakSubmodularityConst f)) / (2 * weakSubmodularityConst f ^ 2) ≤
      f (mrgDetRun f c B) / f S_opt := by
  let w := weakSubmodularityConst f; have hc_nonneg : ∀ j, 0 ≤ c j := fun j ↦ (hc0 j).le
  have hw_pos : 0 < w := zero_lt_one.trans_le hw1; have hden_pos : 0 < 2 * w ^ 2 := by positivity
  by_cases hBuniv : B ≤ setCost c Finset.univ
  · let R0 : ℕ → Finset E := fun _ ↦ Finset.univ; let m := mrgBudgetStop f c B R0
    have hsum_B : B ≤ ∑ s ∈ Finset.range m, mrgStepCost f c B R0 s * mrgStepEff f c B R0 s := by
      dsimp only [m, R0]
      simpa only [mrgStepEff_univ, mul_one] using
        le_sum_mrgBudgetStop f c hBuniv (fun _ ↦ Finset.univ)
    have hcontr := one_sub_exp_mul_le_mrgPrefixSet hf hf0 hw1 le_rfl hc0 hB0 R0 hS_opt
    have hcomb := mrgPrefixSet_mrgBudgetStop_le_two_mul_sq_mrgRun hf hf0 hw1 le_rfl hc_nonneg hcB
      hB0 R0
    have hexp_le : Real.exp (-(∑ s ∈ Finset.range m,
          mrgStepCost f c B R0 s * mrgStepEff f c B R0 s) / (w * B)) ≤ Real.exp (-1 / w) := by
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff,
        div_le_div_iff₀ hw_pos (mul_pos hw_pos hB0)]; nlinarith
    have h1 : (1 - Real.exp (-1 / w)) * f S_opt ≤ 2 * w ^ 2 * f (mrgDetRun f c B) :=
      ((mul_le_mul_of_nonneg_right (by linarith) hf_pos.le).trans hcontr).trans hcomb
    rw [div_le_div_iff₀ hden_pos hf_pos]; linarith
  · push Not at hBuniv
    have hloop_univ : mrgLoopSet f c B (fun _ ↦ Finset.univ) = Finset.univ := by
      rw [mrgLoopSet_def, mrgState_fst_eq_mrgPrefixSet_of_sum_le f hc_nonneg _ le_rfl
        ((sum_range_card_mrgStepCost f c B _).trans_le hBuniv.le), mrgPrefixSet_card_eq_univ]
    have hge_opt := ((hf.monotone (Finset.subset_univ S_opt)).trans_eq
      (congrArg f hloop_univ.symm)).trans (mrgLoopSet_le_mrgRun f c B _)
    have hlhs_le_one : (1 - Real.exp (-1 / w)) / (2 * w ^ 2) ≤ 1 := by
      rw [div_le_one hden_pos]; nlinarith [Real.exp_pos (-1 / w)]
    exact hlhs_le_one.trans ((one_le_div hf_pos).mpr hge_opt)

/-- **Deterministic submodular Khuller–Moss–Naor specialization**: for any polymatroid rank function
`f` (`IsPolymatroidFn f`), positive sensor costs `0 < c j ≤ B`, budget `0 < B`, and budget-feasible
`S_opt` with `0 < f S_opt`, `mrgDetRun` achieves approximation ratio at least
`(1 - exp (-1)) / 2`. -/
theorem submodular_approx_le_mrgDetRun_div {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    {c : E → ℝ} {B : ℝ} (hc0 : ∀ j, 0 < c j) (hcB : ∀ j, c j ≤ B) (hB0 : 0 < B)
    {S_opt : Finset E} (hS_opt : setCost c S_opt ≤ B) (hf_pos : 0 < f S_opt) :
    (1 - Real.exp (-1)) / 2 ≤ f (mrgDetRun f c B) / f S_opt := by
  obtain ⟨j₀, _, hj₀⟩ : ∃ j ∈ S_opt, 0 < f {j} := by
    by_contra! hall; linarith [hf.le_sum_singleton S_opt, Finset.sum_nonpos hall]
  have hw_eq : weakSubmodularityConst f = 1 :=
    weakSubmodularityConst_eq_one_of_isSubmodular hf.submodular hf.monotone
      ⟨∅, j₀, Finset.notMem_empty j₀, by rwa [marginalReturn_empty_of_map_empty hf.map_empty]⟩
  simpa [hw_eq] using approx_le_mrgDetRun_div (IsWeakSubmodular.of_isPolymatroidFn hf)
    hf.map_empty hw_eq.ge hc0 hcB
    hB0 hS_opt hf_pos
end MRGRunAndContraction

section PrefixCausality
variable {E : Type*} [Fintype E] [DecidableEq E]
private lemma mrgState_congr (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) {R₁ R₂ : ℕ → Finset E}
    {t : ℕ} (h : ∀ s < t, R₁ s = R₂ s) : mrgState f c B R₁ t = mrgState f c B R₂ t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have hk := ih fun s hs ↦ h s (Nat.lt_succ_of_lt hs); have hRk := h k (Nat.lt_succ_self k)
    dsimp only [mrgState]; simp only [hk, hRk]

/-- `mrgStepCost f c B R t` depends on `R` only through steps `s ≤ t`. -/
theorem mrgStepCost_congr (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) {R₁ R₂ : ℕ → Finset E}
    {t : ℕ} (h : ∀ s ≤ t, R₁ s = R₂ s) : mrgStepCost f c B R₁ t = mrgStepCost f c B R₂ t := by
  have hst := mrgState_congr f c B fun s hs ↦ h s hs.le; have hRt := h t le_rfl
  dsimp only [mrgStepCost, mrgChoice]; simp only [hst, hRt]

/-- `mrgStepEff f c B R t` depends on `R` only through steps `s ≤ t`. -/
theorem mrgStepEff_congr (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) {R₁ R₂ : ℕ → Finset E}
    {t : ℕ} (h : ∀ s ≤ t, R₁ s = R₂ s) : mrgStepEff f c B R₁ t = mrgStepEff f c B R₂ t := by
  have hst := mrgState_congr f c B fun s hs ↦ h s hs.le; have hRt := h t le_rfl
  dsimp only [mrgStepEff, mrgChoice]; simp only [hst, hRt]

/-- Characterization of `{t < mrgBudgetStop f c B R}` via prefix step-cost sums below `B`. -/
theorem lt_mrgBudgetStop_iff (f : Finset E → ℝ) (c : E → ℝ) {B : ℝ}
    (hBuniv : B ≤ setCost c Finset.univ) (R : ℕ → Finset E) (t : ℕ) :
    t < mrgBudgetStop f c B R ↔
      ∀ m ≤ t, m ≤ Fintype.card E → ∑ s ∈ Finset.range m, mrgStepCost f c B R s < B := by
  refine ⟨fun ht m hmt _ ↦ sum_lt_of_lt_mrgBudgetStop f c B R (hmt.trans_lt ht), fun hall ↦ ?_⟩
  by_contra! hle
  linarith [hall _ hle (mrgBudgetStop_le_card f c B R), le_sum_mrgBudgetStop f c hBuniv R]
end PrefixCausality

end Papers.arxiv_2404_03740

end
