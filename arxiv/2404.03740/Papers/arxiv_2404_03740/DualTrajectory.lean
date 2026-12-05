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

public import Papers.arxiv_2404_03740.SelectionCosts
public import Papers.arxiv_2404_03740.SetFunctionClosure

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Dual Randomized Greedy Algorithm and Step-Efficiency Trajectory

Defines the concrete Dual Randomized Greedy (`DRG`) algorithm, its stopping
time `drgSteps`, selected subset `drgRun`, deterministic specialization `drgDetRun`, and per-step
efficiency ratio `drgStepEff` on finite ground sets.

## Main declarations

* `Papers.arxiv_2404_03740.drgPool`, `Papers.arxiv_2404_03740.drgPick`,
  `Papers.arxiv_2404_03740.drgNext`, `Papers.arxiv_2404_03740.drgSeq`,
  `Papers.arxiv_2404_03740.drgSteps`, `Papers.arxiv_2404_03740.drgRun`,
  `Papers.arxiv_2404_03740.drgChoice`, `Papers.arxiv_2404_03740.drgDetSteps`,
  `Papers.arxiv_2404_03740.drgDetRun`, `Papers.arxiv_2404_03740.drgStepEff`

## Source correspondence

Formalizes `\label{alg:dg}` (`main.tex:515–532`) and `\label{eq:fmax:dual}` (`main.tex:538–543`)
of `main.tex` (`arXiv:2404.03740v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03740

open scoped ENNReal

section PoolDefs

variable {E : Type*} [DecidableEq E]

/-- Effective nonempty candidate pool at a DRG iteration: restricts `cand` to the remaining
elements `rem` when `cand ∩ rem` is nonempty, and falls back to `rem` otherwise. -/
def drgPool (cand rem : Finset E) : Finset E :=
  if (cand ∩ rem).Nonempty then cand ∩ rem else rem

/-- Definitional formula for `drgPool`. -/
theorem drgPool_def (cand rem : Finset E) :
    drgPool cand rem = if (cand ∩ rem).Nonempty then cand ∩ rem else rem := by rfl

/-- `drgPool cand rem` is always a subset of `rem`. -/
theorem drgPool_subset (cand rem : Finset E) : drgPool cand rem ⊆ rem := by
  rw [drgPool_def]; split_ifs <;> [exact Finset.inter_subset_right; exact Finset.Subset.refl rem]

/-- Whenever `rem` is nonempty, `drgPool cand rem` is nonempty. -/
theorem drgPool_nonempty (cand : Finset E) {rem : Finset E} (hrem : rem.Nonempty) :
    (drgPool cand rem).Nonempty := by
  rw [drgPool_def]; split_ifs with h <;> assumption

/-- When `cand` is a nonempty subset of `rem`, `drgPool cand rem` equals `cand`. -/
theorem drgPool_eq_left {cand rem : Finset E} (hsub : cand ⊆ rem) (hne : cand.Nonempty) :
    drgPool cand rem = cand := by
  rw [drgPool_def, Finset.inter_eq_left.mpr hsub, ite_eq_left_iff.mpr fun h ↦ absurd hne h]

@[simp, grind =] theorem drgPool_univ_left [Fintype E] (rem : Finset E) :
    drgPool Finset.univ rem = rem := by
  rw [drgPool_def, Finset.univ_inter]; split_ifs <;> rfl

end PoolDefs

section DualGreedyAlg

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Element chosen from `drgPool cand (Finset.univ \ S)` maximizing `marginalReturn f j S / c j`. -/
noncomputable def drgPick (f : Finset E → ℝ) (c : E → ℝ) (cand S : Finset E)
    (hrem : (Finset.univ \ S).Nonempty) : E :=
  Classical.choose
    (Finset.exists_max_image (drgPool cand (Finset.univ \ S))
      (fun j ↦ marginalReturn f j S / c j) (drgPool_nonempty cand hrem))

/-- `drgPick` belongs to the effective candidate pool `drgPool cand (Finset.univ \ S)`. -/
theorem drgPick_mem_drgPool (f : Finset E → ℝ) (c : E → ℝ) (cand S : Finset E)
    (hrem : (Finset.univ \ S).Nonempty) :
    drgPick f c cand S hrem ∈ drgPool cand (Finset.univ \ S) :=
  (Classical.choose_spec
    (Finset.exists_max_image (drgPool cand (Finset.univ \ S))
      (fun j ↦ marginalReturn f j S / c j) (drgPool_nonempty cand hrem))).1

/-- `drgPick` belongs to `Finset.univ \ S`. -/
theorem drgPick_mem_sdiff (f : Finset E → ℝ) (c : E → ℝ) (cand S : Finset E)
    (hrem : (Finset.univ \ S).Nonempty) :
    drgPick f c cand S hrem ∈ Finset.univ \ S :=
  drgPool_subset cand (Finset.univ \ S) (drgPick_mem_drgPool f c cand S hrem)

private lemma drgPick_notMem (f : Finset E → ℝ) (c : E → ℝ) (cand S : Finset E)
    (hrem : (Finset.univ \ S).Nonempty) :
    drgPick f c cand S hrem ∉ S :=
  (Finset.mem_sdiff.mp (drgPick_mem_sdiff f c cand S hrem)).2

/-- `drgPick` achieves at least the marginal-return-to-cost ratio of every candidate in
`drgPool cand (Finset.univ \ S)`. -/
theorem le_drgPick_ratio (f : Finset E → ℝ) (c : E → ℝ) (cand S : Finset E)
    (hrem : (Finset.univ \ S).Nonempty) {j : E} (hj : j ∈ drgPool cand (Finset.univ \ S)) :
    marginalReturn f j S / c j ≤
      marginalReturn f (drgPick f c cand S hrem) S / c (drgPick f c cand S hrem) :=
  (Classical.choose_spec
    (Finset.exists_max_image (drgPool cand (Finset.univ \ S))
      (fun k ↦ marginalReturn f k S / c k) (drgPool_nonempty cand hrem))).2 j hj

/-- One-step transition of Dual Randomized Greedy: if `f S < A` and `Finset.univ \ S` is nonempty,
adjoins `drgPick f c cand S hrem` to `S`; otherwise leaves `S` unchanged. -/
noncomputable def drgNext (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (cand S : Finset E) :
    Finset E :=
  @dite (Finset E) (f S < A) (Classical.dec _)
    (fun _ ↦ if hrem : (Finset.univ \ S).Nonempty then insert (drgPick f c cand S hrem) S else S)
    (fun _ ↦ S)

/-- Definitional formula for `drgNext`. -/
theorem drgNext_def (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (cand S : Finset E) :
    drgNext f c A cand S =
      @dite (Finset E) (f S < A) (Classical.dec _)
        (fun _ ↦ if hrem : (Finset.univ \ S).Nonempty then insert (drgPick f c cand S hrem) S
          else S)
        (fun _ ↦ S) := by rfl

private lemma drgNext_of_active {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ} {cand S : Finset E}
    (hA : f S < A) (hrem : (Finset.univ \ S).Nonempty) :
    drgNext f c A cand S = insert (drgPick f c cand S hrem) S := by
  rw [drgNext, dite_eq_left_of_eq_true (eq_true hA), dite_eq_left_of_eq_true (eq_true hrem)]

private lemma drgNext_of_not_active {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ} {cand S : Finset E}
    (h : ¬ (f S < A ∧ (Finset.univ \ S).Nonempty)) :
    drgNext f c A cand S = S := by
  classical
  rw [drgNext]; split_ifs with hA hrem; · exact absurd ⟨hA, hrem⟩ h
  all_goals rfl

/-- Subset sequence `S^{(t)}` generated by Dual Randomized Greedy from `S^{(0)} = ∅`. -/
noncomputable def drgSeq (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E) :
    ℕ → Finset E
  | 0 => ∅
  | t + 1 => drgNext f c A (R t) (drgSeq f c A R t)

@[simp, grind =] theorem drgSeq_zero (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ)
    (R : ℕ → Finset E) : drgSeq f c A R 0 = ∅ := by rfl

/-- Definitional recursion step for `drgSeq` at `t + 1`. -/
@[simp, grind =] theorem drgSeq_succ (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ)
    (R : ℕ → Finset E) (t : ℕ) :
    drgSeq f c A R (t + 1) = drgNext f c A (R t) (drgSeq f c A R t) := by rfl

/-- `drgSeq f c A R` is monotone with respect to step index. -/
theorem drgSeq_mono (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E) :
    Monotone (drgSeq f c A R) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  classical
  simp only [drgSeq, drgNext]
  split_ifs <;> [exact Finset.subset_insert _ _; exact Finset.Subset.refl _;
    exact Finset.Subset.refl _]

private lemma drgSeq_eq_of_not_active {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ} {R : ℕ → Finset E}
    {t₀ : ℕ} (h0 : ¬ (f (drgSeq f c A R t₀) < A ∧ (Finset.univ \ drgSeq f c A R t₀).Nonempty))
    {t : ℕ} (ht : t₀ ≤ t) :
    drgSeq f c A R t = drgSeq f c A R t₀ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.add_succ, drgSeq, ih, drgNext_of_not_active h0]

private lemma card_drgSeq_of_forall_active {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ}
    {R : ℕ → Finset E} {k : ℕ}
    (hact : ∀ t < k, f (drgSeq f c A R t) < A ∧ (Finset.univ \ drgSeq f c A R t).Nonempty) :
    (drgSeq f c A R k).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hA, hrem⟩ := hact k (Nat.lt_succ_self k)
    rw [drgSeq, drgNext_of_active hA hrem,
      Finset.card_insert_of_notMem (drgPick_notMem f c (R k) _ hrem),
      ih fun t ht ↦ hact t (Nat.lt_succ_of_lt ht)]

private lemma drgSeq_halts_at_card (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E) :
    ¬ (f (drgSeq f c A R (Fintype.card E)) < A ∧
        (Finset.univ \ drgSeq f c A R (Fintype.card E)).Nonempty) := by
  rintro ⟨hA, hrem⟩
  have hall : ∀ t < Fintype.card E,
      f (drgSeq f c A R t) < A ∧ (Finset.univ \ drgSeq f c A R t).Nonempty := fun t ht ↦ by
    by_contra hnot
    exact hnot (drgSeq_eq_of_not_active hnot ht.le ▸ ⟨hA, hrem⟩)
  have huniv : drgSeq f c A R (Fintype.card E) = Finset.univ :=
    Finset.eq_univ_of_card _ (card_drgSeq_of_forall_active hall)
  rw [huniv, Finset.sdiff_self] at hrem
  exact Finset.not_nonempty_empty hrem

private lemma drgSeq_halts_exists (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E) :
    ∃ t, ¬ (f (drgSeq f c A R t) < A ∧ (Finset.univ \ drgSeq f c A R t).Nonempty) :=
  ⟨Fintype.card E, drgSeq_halts_at_card f c A R⟩

/-- Number of active selection iterations `L ≤ Fintype.card E` executed by Dual Randomized Greedy
before reaching `A ≤ f S_t` or exhausting `Finset.univ`. -/
noncomputable def drgSteps (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E) : ℕ :=
  @Nat.find _ (Classical.decPred _) (drgSeq_halts_exists f c A R)

/-- `drgSteps f c A R` never exceeds `Fintype.card E`. -/
theorem drgSteps_le_card (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E) :
    drgSteps f c A R ≤ Fintype.card E :=
  @Nat.find_min' _ (Classical.decPred _) (drgSeq_halts_exists f c A R) (Fintype.card E)
    (drgSeq_halts_at_card f c A R)

/-- Step `t` is strictly prior to `drgSteps f c A R` if and only if `f (drgSeq f c A R t) < A` and
`Finset.univ \ drgSeq f c A R t` is nonempty. -/
@[simp, grind =] theorem lt_drgSteps_iff {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ}
    {R : ℕ → Finset E} {t : ℕ} :
    t < drgSteps f c A R ↔
      f (drgSeq f c A R t) < A ∧ (Finset.univ \ drgSeq f c A R t).Nonempty := by
  refine ⟨fun ht ↦ Classical.not_not.mp
    (@Nat.find_min _ (Classical.decPred _) (drgSeq_halts_exists f c A R) t ht), fun hact ↦ ?_⟩
  by_contra! hle
  have hspec := @Nat.find_spec _ (Classical.decPred _) (drgSeq_halts_exists f c A R)
  change ¬ (f (drgSeq f c A R (drgSteps f c A R)) < A ∧ _) at hspec
  exact hspec (drgSeq_eq_of_not_active hspec hle ▸ hact)

/-- At step `drgSteps f c A R`, either `A ≤ f (drgSeq ...)` or the ground set is exhausted. -/
theorem not_active_at_drgSteps (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E) :
    ¬ (f (drgSeq f c A R (drgSteps f c A R)) < A ∧
        (Finset.univ \ drgSeq f c A R (drgSteps f c A R)).Nonempty) :=
  mt lt_drgSteps_iff.mpr (lt_irrefl _)

/-- For `t ≥ drgSteps f c A R`, `drgSeq f c A R t` equals `drgSeq f c A R (drgSteps f c A R)`. -/
theorem drgSeq_eq_of_drgSteps_le {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ} {R : ℕ → Finset E}
    {t : ℕ} (ht : drgSteps f c A R ≤ t) :
    drgSeq f c A R t = drgSeq f c A R (drgSteps f c A R) := by
  have hspec := @Nat.find_spec _ (Classical.decPred _) (drgSeq_halts_exists f c A R)
  exact drgSeq_eq_of_not_active hspec ht

/-- For every `k ≤ drgSteps f c A R`, `(drgSeq f c A R k).card = k`. -/
theorem card_drgSeq_of_le_drgSteps {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ} {R : ℕ → Finset E}
    {k : ℕ} (hk : k ≤ drgSteps f c A R) :
    (drgSeq f c A R k).card = k :=
  card_drgSeq_of_forall_active fun _ ht ↦ lt_drgSteps_iff.mp (ht.trans_le hk)

/-- Subset `S_drg` returned by Dual Randomized Greedy. -/
noncomputable def drgRun (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E) : Finset E :=
  drgSeq f c A R (Fintype.card E)

/-- Definitional formula for `drgRun`. -/
theorem drgRun_def (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E) :
    drgRun f c A R = drgSeq f c A R (Fintype.card E) := by rfl

/-- `drgRun` coincides with `drgSeq` at step `drgSteps f c A R`. -/
theorem drgRun_eq_drgSeq_drgSteps (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E) :
    drgRun f c A R = drgSeq f c A R (drgSteps f c A R) :=
  drgSeq_eq_of_drgSteps_le (drgSteps_le_card f c A R)

/-- The cardinality of `drgRun f c A R` equals `drgSteps f c A R`. -/
@[simp, grind =] theorem card_drgRun (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E) :
    (drgRun f c A R).card = drgSteps f c A R := by
  rw [drgRun_eq_drgSeq_drgSteps, card_drgSeq_of_le_drgSteps le_rfl]

/-- **Feasibility of Dual Randomized Greedy**: whenever `A ≤ f Finset.univ`, the subset
`drgRun f c A R` satisfies `A ≤ f (drgRun f c A R)`. -/
theorem le_map_drgRun {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ} (hA : A ≤ f Finset.univ)
    (R : ℕ → Finset E) :
    A ≤ f (drgRun f c A R) := by
  rw [drgRun_eq_drgSeq_drgSteps]
  have hspec := @Nat.find_spec _ (Classical.decPred _) (drgSeq_halts_exists f c A R)
  change ¬ (f (drgSeq f c A R (drgSteps f c A R)) < A ∧ _) at hspec
  by_cases hlt : f (drgSeq f c A R (drgSteps f c A R)) < A
  · have hnotrem : ¬ (Finset.univ \ drgSeq f c A R (drgSteps f c A R)).Nonempty :=
      fun hrem ↦ hspec ⟨hlt, hrem⟩
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hnotrem
    rwa [Finset.Subset.antisymm (Finset.subset_univ _) hnotrem]
  · exact le_of_not_gt hlt

/-- Running DRG on `truncSetFn f A` returns a subset feasible for `f` when `A ≤ f Finset.univ`. -/
theorem le_map_of_drgRun_truncSetFn {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ}
    (hA : A ≤ f Finset.univ) (R : ℕ → Finset E) :
    A ≤ f (drgRun (truncSetFn f A) c A R) :=
  (le_map_drgRun (f := truncSetFn f A) (c := c) (le_min hA le_rfl) R).trans (min_le_left _ _)

/-- Element selected at step `t` of Dual Randomized Greedy (falling back to `Classical.arbitrary E`
once `Finset.univ` is exhausted). -/
noncomputable def drgChoice [Nonempty E] (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ)
    (R : ℕ → Finset E) (t : ℕ) : E :=
  if hrem : (Finset.univ \ drgSeq f c A R t).Nonempty then
    drgPick f c (R t) (drgSeq f c A R t) hrem
  else
    Classical.arbitrary E

/-- Definitional formula for `drgChoice`. -/
theorem drgChoice_def [Nonempty E] (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E)
    (t : ℕ) :
    drgChoice f c A R t =
      if hrem : (Finset.univ \ drgSeq f c A R t).Nonempty then
        drgPick f c (R t) (drgSeq f c A R t) hrem
      else Classical.arbitrary E := by rfl

/-- When `(Finset.univ \ drgSeq f c A R t).Nonempty`, `drgChoice` equals `drgPick`. -/
theorem drgChoice_eq_drgPick [Nonempty E] (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ)
    (R : ℕ → Finset E) (t : ℕ) (hrem : (Finset.univ \ drgSeq f c A R t).Nonempty) :
    drgChoice f c A R t = drgPick f c (R t) (drgSeq f c A R t) hrem := by
  rw [drgChoice_def, dite_eq_left_of_eq_true (eq_true hrem)]

/-- For every active step `t < drgSteps f c A R`, `drgChoice f c A R t` is not in
`drgSeq f c A R t`. -/
theorem drgChoice_notMem_of_lt_drgSteps [Nonempty E] {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ}
    {R : ℕ → Finset E} {t : ℕ} (ht : t < drgSteps f c A R) :
    drgChoice f c A R t ∉ drgSeq f c A R t := by
  obtain ⟨_, hrem⟩ := lt_drgSteps_iff.mp ht
  rw [drgChoice_eq_drgPick f c A R t hrem]
  exact drgPick_notMem f c (R t) (drgSeq f c A R t) hrem

/-- For every active step `t < drgSteps f c A R`, `drgSeq f c A R (t + 1)` inserts
`drgChoice f c A R t` into `drgSeq f c A R t`. -/
theorem drgSeq_succ_of_lt_drgSteps [Nonempty E] {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ}
    {R : ℕ → Finset E} {t : ℕ} (ht : t < drgSteps f c A R) :
    drgSeq f c A R (t + 1) = insert (drgChoice f c A R t) (drgSeq f c A R t) := by
  obtain ⟨hA, hrem⟩ := lt_drgSteps_iff.mp ht
  rw [drgSeq, drgNext_of_active hA hrem, drgChoice_eq_drgPick f c A R t hrem]

/-- When `R t = {x}` for an element `x ∉ drgSeq f c A R t`, `drgChoice` selects `x`. -/
theorem drgChoice_of_singleton [Nonempty E] {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ}
    {R : ℕ → Finset E} {t : ℕ} {x : E} (hRt : R t = {x}) (hx : x ∉ drgSeq f c A R t) :
    drgChoice f c A R t = x := by
  have hx_sdiff : x ∈ Finset.univ \ drgSeq f c A R t := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
  have hrem : (Finset.univ \ drgSeq f c A R t).Nonempty := ⟨x, hx_sdiff⟩
  rw [drgChoice_eq_drgPick f c A R t hrem]
  have hmem := drgPick_mem_drgPool f c (R t) (drgSeq f c A R t) hrem
  have hpool : drgPool (R t) (Finset.univ \ drgSeq f c A R t) = {x} := by
    rw [hRt]; exact drgPool_eq_left (Finset.singleton_subset_iff.mpr hx_sdiff)
      (Finset.singleton_nonempty x)
  rw [hpool, Finset.mem_singleton] at hmem
  exact hmem

/-- For every `k ≤ drgSteps f c A R`, `drgSeq f c A R k` equals
`(Finset.range k).image (drgChoice f c A R)`. -/
theorem drgSeq_eq_image_drgChoice [Nonempty E] {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ}
    {R : ℕ → Finset E} {k : ℕ} (hk : k ≤ drgSteps f c A R) :
    drgSeq f c A R k = (Finset.range k).image (drgChoice f c A R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [drgSeq_succ_of_lt_drgSteps (Nat.lt_of_succ_le hk), ih (Nat.le_of_succ_le hk),
      Finset.range_add_one, Finset.image_insert]

/-- All choices `drgChoice f c A R t` across `t < drgSteps f c A R` are pairwise distinct. -/
theorem injOn_drgChoice_range_drgSteps [Nonempty E] (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ)
    (R : ℕ → Finset E) :
    Set.InjOn (drgChoice f c A R) ↑(Finset.range (drgSteps f c A R)) := by
  intro s hs t ht hst
  rw [Finset.mem_coe, Finset.mem_range] at hs ht
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · have hmem : drgChoice f c A R s ∈ drgSeq f c A R t :=
      drgSeq_mono f c A R (Nat.succ_le_of_lt hlt)
        (drgSeq_succ_of_lt_drgSteps hs ▸ Finset.mem_insert_self _ _)
    exact absurd (hst ▸ hmem) (drgChoice_notMem_of_lt_drgSteps ht)
  · rfl
  · have hmem : drgChoice f c A R t ∈ drgSeq f c A R s :=
      drgSeq_mono f c A R (Nat.succ_le_of_lt hgt)
        (drgSeq_succ_of_lt_drgSteps ht ▸ Finset.mem_insert_self _ _)
    exact absurd (hst.symm ▸ hmem) (drgChoice_notMem_of_lt_drgSteps hs)

/-- Additive selection cost of `drgRun f c A R` as a sum over `Finset.range (drgSteps f c A R)`. -/
theorem setCost_drgRun [Nonempty E] (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E) :
    setCost c (drgRun f c A R) =
      ∑ t ∈ Finset.range (drgSteps f c A R), c (drgChoice f c A R t) := by
  rw [drgRun_eq_drgSeq_drgSteps, drgSeq_eq_image_drgChoice le_rfl, setCost_def,
    Finset.sum_image (injOn_drgChoice_range_drgSteps f c A R)]

/-- Squared selection cost of `drgRun f c A R` as a sum over `Finset.range (drgSteps f c A R)`. -/
theorem setCostSq_drgRun [Nonempty E] (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E) :
    setCostSq c (drgRun f c A R) =
      ∑ t ∈ Finset.range (drgSteps f c A R), c (drgChoice f c A R t) ^ 2 := by
  rw [drgRun_eq_drgSeq_drgSteps, drgSeq_eq_image_drgChoice le_rfl, setCostSq_def,
    Finset.sum_image (injOn_drgChoice_range_drgSteps f c A R)]

/-- Deterministic Greedy iteration count (`R = fun _ ↦ Finset.univ`). -/
noncomputable def drgDetSteps (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) : ℕ :=
  drgSteps f c A (fun _ ↦ Finset.univ)

/-- Definitional formula for `drgDetSteps`. -/
theorem drgDetSteps_def (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) :
    drgDetSteps f c A = drgSteps f c A (fun _ ↦ Finset.univ) := by rfl

/-- Deterministic Greedy selected subset (`R = fun _ ↦ Finset.univ`). -/
noncomputable def drgDetRun (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) : Finset E :=
  drgRun f c A (fun _ ↦ Finset.univ)

/-- Definitional formula for `drgDetRun`. -/
theorem drgDetRun_def (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) :
    drgDetRun f c A = drgRun f c A (fun _ ↦ Finset.univ) := by rfl

@[simp, grind =] theorem card_drgDetRun (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) :
    (drgDetRun f c A).card = drgDetSteps f c A :=
  card_drgRun f c A (fun _ ↦ Finset.univ)

/-- Whenever `A ≤ f Finset.univ`, deterministic Greedy satisfies `A ≤ f (drgDetRun f c A)`. -/
theorem le_map_drgDetRun {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ} (hA : A ≤ f Finset.univ) :
    A ≤ f (drgDetRun f c A) :=
  le_map_drgRun hA (fun _ ↦ Finset.univ)

/-- Running deterministic Greedy on `truncSetFn f A` returns a feasible subset for `f`. -/
theorem le_map_of_drgDetRun_truncSetFn {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ}
    (hA : A ≤ f Finset.univ) :
    A ≤ f (drgDetRun (truncSetFn f A) c A) :=
  le_map_of_drgRun_truncSetFn hA (fun _ ↦ Finset.univ)

/-- Step efficiency `η_t ∈ [0, 1]` of Dual Randomized Greedy at step `t`: ratio of the achieved
marginal-return-to-cost ratio in `drgPool (R t) (Finset.univ \ S_t)` to the full-ground-set
maximum over `Finset.univ \ S_t` when that maximum is positive, and `1` otherwise. -/
noncomputable def drgStepEff (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E)
    (t : ℕ) : ℝ :=
  let S := drgSeq f c A R t
  if hrem : (Finset.univ \ S).Nonempty then
    let j_t := drgPick f c (R t) S hrem
    let gotR := marginalReturn f j_t S / c j_t
    let maxR := (Finset.univ \ S).sup' hrem (fun j ↦ marginalReturn f j S / c j)
    @dite ℝ (0 < maxR) (Classical.dec _) (fun _ ↦ gotR / maxR) (fun _ ↦ 1)
  else
    1

/-- Definitional formula for `drgStepEff`. -/
theorem drgStepEff_def (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E) (t : ℕ) :
    drgStepEff f c A R t =
      let S := drgSeq f c A R t
      if hrem : (Finset.univ \ S).Nonempty then
        let j_t := drgPick f c (R t) S hrem
        let gotR := marginalReturn f j_t S / c j_t
        let maxR := (Finset.univ \ S).sup' hrem (fun j ↦ marginalReturn f j S / c j)
        @dite ℝ (0 < maxR) (Classical.dec _) (fun _ ↦ gotR / maxR) (fun _ ↦ 1)
      else 1 := by rfl

/-- For any monotone objective `f` and strictly positive costs `0 < c j`, `drgStepEff f c A R t`
lies in `[0, 1]` at every step `t`. -/
theorem drgStepEff_mem_Icc {f : Finset E → ℝ} {c : E → ℝ} (hf : Monotone f) (hc : ∀ j, 0 < c j)
    (A : ℝ) (R : ℕ → Finset E) (t : ℕ) :
    drgStepEff f c A R t ∈ Set.Icc 0 1 := by
  classical
  rw [drgStepEff]; dsimp only
  split_ifs with hrem hmax
  · set S := drgSeq f c A R t
    set j_t := drgPick f c (R t) S hrem
    exact ⟨div_nonneg (div_nonneg (hf.marginalReturn_nonneg j_t S) (hc j_t).le) hmax.le,
      div_le_one_of_le₀ (Finset.le_sup' (fun j ↦ marginalReturn f j S / c j)
        (drgPick_mem_sdiff f c (R t) S hrem)) hmax.le⟩
  all_goals exact ⟨zero_le_one, le_rfl⟩

/-- **Step-efficiency comparison inequality**: for a monotone objective `f` and positive costs `c`,
at any step `t` and any `j ∉ drgSeq f c A R t`, the selected sensor achieves at least
`drgStepEff f c A R t` times `marginalReturn f j S_t / c j`. -/
theorem drgStepEff_mul_div_le [Nonempty E] {f : Finset E → ℝ} {c : E → ℝ} (hf : Monotone f)
    (hc : ∀ j, 0 < c j) (A : ℝ) (R : ℕ → Finset E) {t : ℕ} {j : E}
    (hj : j ∉ drgSeq f c A R t) :
    drgStepEff f c A R t * (marginalReturn f j (drgSeq f c A R t) / c j) ≤
      marginalReturn f (drgChoice f c A R t) (drgSeq f c A R t) / c (drgChoice f c A R t) := by
  classical
  set S := drgSeq f c A R t
  have hj_mem : j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
  have hrem : (Finset.univ \ S).Nonempty := ⟨j, hj_mem⟩
  rw [drgChoice, dite_eq_left_of_eq_true (eq_true hrem),
    drgStepEff, dite_eq_left_of_eq_true (eq_true hrem)]
  set j_t := drgPick f c (R t) S hrem
  set gotR := marginalReturn f j_t S / c j_t
  set maxR := (Finset.univ \ S).sup' hrem (fun k ↦ marginalReturn f k S / c k)
  have hgot0 : 0 ≤ gotR := div_nonneg (hf.marginalReturn_nonneg j_t S) (hc j_t).le
  have hj_le : marginalReturn f j S / c j ≤ maxR :=
    Finset.le_sup' (fun k ↦ marginalReturn f k S / c k) hj_mem
  dsimp only
  split_ifs with hmax
  · exact (mul_le_mul_of_nonneg_left hj_le (div_nonneg hgot0 hmax.le)).trans_eq
      (div_mul_cancel₀ gotR hmax.ne')
  · push Not at hmax; rw [one_mul]; exact (hj_le.trans hmax).trans hgot0

/-- Under full-ground-set sampling `R = fun _ ↦ Finset.univ`, `drgStepEff` is identically `1`. -/
@[simp, grind =] theorem drgStepEff_univ (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (t : ℕ) :
    drgStepEff f c A (fun _ ↦ Finset.univ) t = 1 := by
  classical
  rw [drgStepEff]; dsimp only
  split_ifs with hrem hmax
  · set S := drgSeq f c A (fun _ ↦ Finset.univ) t
    set j_t := drgPick f c Finset.univ S hrem
    have heq : marginalReturn f j_t S / c j_t =
        (Finset.univ \ S).sup' hrem (fun j ↦ marginalReturn f j S / c j) :=
      le_antisymm (Finset.le_sup' (fun j ↦ marginalReturn f j S / c j)
          (drgPick_mem_sdiff f c Finset.univ S hrem))
        (Finset.sup'_le hrem _ fun j hj ↦
          le_drgPick_ratio f c Finset.univ S hrem (by simpa using hj))
    rw [heq]; exact div_self hmax.ne'
  all_goals rfl

/-- Whenever `f` is weak submodular with `A ≤ f Finset.univ` and `f S < A`, there exists an
element `j ∈ Finset.univ \ S` with strictly positive marginal return `0 < marginalReturn f j S`. -/
theorem exists_pos_marginalReturn_of_lt {f : Finset E → ℝ} (hf : IsWeakSubmodular f)
    {A : ℝ} (hA : A ≤ f Finset.univ) {S : Finset E} (hS : f S < A) :
    ∃ j ∈ Finset.univ \ S, 0 < marginalReturn f j S := by
  by_contra! hle
  linarith [hf.sub_le_weakSubmodularityConst_mul_sum_sdiff (Finset.subset_univ S),
    mul_nonpos_of_nonneg_of_nonpos (weakSubmodularityConst_nonneg f)
      (Finset.sum_nonpos fun j hj ↦ hle j hj)]

/-- For a weak-submodular objective with `A ≤ f Finset.univ` and positive costs, if an active step
`t < drgSteps f c A R` selects a zero-marginal-return element, then `drgStepEff f c A R t = 0`. -/
theorem drgStepEff_eq_zero_of_marginalReturn_eq_zero [Nonempty E] {f : Finset E → ℝ}
    {c : E → ℝ} (hf : IsWeakSubmodular f) (hc : ∀ j, 0 < c j) {A : ℝ} (hA : A ≤ f Finset.univ)
    {R : ℕ → Finset E} {t : ℕ} (ht : t < drgSteps f c A R)
    (hzero : marginalReturn f (drgChoice f c A R t) (drgSeq f c A R t) = 0) :
    drgStepEff f c A R t = 0 := by
  obtain ⟨hS_lt, hrem⟩ := lt_drgSteps_iff.mp ht
  obtain ⟨j₀, hj₀, hpos₀⟩ := exists_pos_marginalReturn_of_lt hf hA hS_lt
  have hmax : 0 < (Finset.univ \ drgSeq f c A R t).sup' hrem
      (fun j ↦ marginalReturn f j (drgSeq f c A R t) / c j) :=
    (div_pos hpos₀ (hc j₀)).trans_le
      (Finset.le_sup' (fun j ↦ marginalReturn f j (drgSeq f c A R t) / c j) hj₀)
  rw [drgChoice, dite_eq_left_of_eq_true (eq_true hrem)] at hzero
  rw [drgStepEff, dite_eq_left_of_eq_true (eq_true hrem), dite_eq_left_of_eq_true (eq_true hmax)]
  simp [hzero]

/-- Whenever `drgPool (R t) (Finset.univ \ S_t)` contains an element of strictly positive marginal
return at an active step `t < drgSteps f c A R`, both the chosen marginal return and `drgStepEff`
are strictly positive. -/
theorem drgStepEff_pos_of_exists_pos [Nonempty E] {f : Finset E → ℝ} {c : E → ℝ}
    (hf : Monotone f) (hc : ∀ j, 0 < c j) {A : ℝ} {R : ℕ → Finset E} {t : ℕ}
    (ht : t < drgSteps f c A R)
    (hpool_pos : ∃ j ∈ drgPool (R t) (Finset.univ \ drgSeq f c A R t),
      0 < marginalReturn f j (drgSeq f c A R t)) :
    0 < marginalReturn f (drgChoice f c A R t) (drgSeq f c A R t) ∧
      0 < drgStepEff f c A R t := by
  classical
  obtain ⟨_, hrem⟩ := lt_drgSteps_iff.mp ht
  obtain ⟨j₀, hj₀, hpos₀⟩ := hpool_pos
  have hgot_pos : 0 < marginalReturn f (drgPick f c (R t) (drgSeq f c A R t) hrem)
      (drgSeq f c A R t) / c (drgPick f c (R t) (drgSeq f c A R t) hrem) :=
    (div_pos hpos₀ (hc j₀)).trans_le (le_drgPick_ratio f c (R t) _ hrem hj₀)
  have hmrg_pos : 0 < marginalReturn f (drgPick f c (R t) (drgSeq f c A R t) hrem)
      (drgSeq f c A R t) := by
    by_contra! hle
    simp [le_antisymm hle (hf.marginalReturn_nonneg _ _)] at hgot_pos
  rw [drgChoice, dite_eq_left_of_eq_true (eq_true hrem)]
  refine ⟨hmrg_pos, ?_⟩
  rw [drgStepEff, dite_eq_left_of_eq_true (eq_true hrem)]; dsimp only
  split_ifs with hmax <;> [exact div_pos hgot_pos hmax; exact zero_lt_one]

/-- For deterministic Greedy (`R = fun _ ↦ Finset.univ`) on a weak-submodular objective with
`A ≤ f Finset.univ` and positive costs, every active step achieves positive marginal return. -/
theorem marginalReturn_drgChoice_univ_pos [Nonempty E] {f : Finset E → ℝ} {c : E → ℝ}
    (hf : IsWeakSubmodular f) (hc : ∀ j, 0 < c j) {A : ℝ} (hA : A ≤ f Finset.univ) {t : ℕ}
    (ht : t < drgDetSteps f c A) :
    0 < marginalReturn f (drgChoice f c A (fun _ ↦ Finset.univ) t)
      (drgSeq f c A (fun _ ↦ Finset.univ) t) := by
  obtain ⟨hS_lt, _⟩ := lt_drgSteps_iff.mp ht
  obtain ⟨j₀, hj₀, hpos₀⟩ := exists_pos_marginalReturn_of_lt hf hA hS_lt
  exact (drgStepEff_pos_of_exists_pos hf.monotone hc ht ⟨j₀, by simpa using hj₀, hpos₀⟩).1

end DualGreedyAlg

end Papers.arxiv_2404_03740

end
