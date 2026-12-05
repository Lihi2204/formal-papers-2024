module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Influential Slot and Tag Selection in Billboard Advertisement", arXiv:2401.10601,
   https://arxiv.org/abs/2401.10601. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Greedy
public import CslibFrontier.Probability.PMF.Expect
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2401_10601.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthant-Wise Incremental, Lazy, and Stochastic Greedy Algorithms

Formalization of Section 3 ("Proposed Solution Approach") of *Influential Slot and Tag Selection
in Billboard Advertisement* (`arXiv:2401.10601`, `main.tex:122-242`), covering:

* Orthant-wise Incremental Greedy (`main.tex:127-143`, Eqs. 5–8) built directly on
  `Cslib.Algorithms.Lean.Submodular.submodularGreedy`, with the exact `(1 - 1/e)` single-pass
  guarantees (`Cslib.Algorithms.Lean.Submodular.one_sub_exp_neg_one_mul_le_submodularGreedy`).
* Lazy Greedy marginal-gain skipping correctness (`main.tex:146-147`).
* Stochastic Greedy (Algorithm 1, `Algo:4`, `main.tex:151-187`) as an explicit finite `PMF` over
  uniformly sampled subsets without replacement, with the corrected Loop 2 update
  `H' ← H' ∪ {h*}` (noting the pseudocode typo `H'' ← H'' ∪ {h*}` on `main.tex:165`).
* Lemma 1 (`lemma:4`, `main.tex:192-194`): exact and asymptotic `O((a + b) log (1 / ε))`
  influence-function evaluation counts for Algorithm 1.
* Lemma 2 (`Lemma:5`, `main.tex:197-199`): one-step expected marginal gain lower bound
  `((1 - ε) / k) * ∑_{s* ∈ OPT \ S'} Δ(s* | S', {h'})`, together with the resulting
  `(1 - 1/e - ε)` expected approximation guarantee for each individual coordinate-wise loop.

## Main definitions

* `orthantIncrementalGreedy`: four-pass orthant-wise incremental greedy algorithm.
* `stochasticSampleSize`, `stochasticGreedyStepPMF`, `stochasticGreedyLoopPMF`:
  single-pass Stochastic Greedy probability mass functions.
* `algorithm1Branch1PMF`, `algorithm1Branch2PMF`, `algorithm1PMF`: full Algorithm 1 (`Algo:4`).
* `pmfExpect`: real-valued expectation over a finite `PMF`.
* `algorithm1LoopEvalCount`, `algorithm1TotalEvalCount`: influence-function evaluation counts
  for Lemma 1 (`lemma:4`).

## Main results

* `orthantIncrementalGreedy_pass1_approx` .. `orthantIncrementalGreedy_pass4_approx`:
  single-coordinate `(1 - 1/e)` guarantees for each of the four incremental greedy passes.
* `lazyGreedy_skip_correct`, `lazyGreedy_skip_slots`, `lazyGreedy_skip_tags`: correctness of
  Lazy Greedy marginal-gain pruning (`main.tex:146-147`).
* `lemma_4_eval_count_exact`, `lemma_4_eval_count_bigO`: exact continuous evaluation count and
  discrete `O((a + b) log (1 / ε))` bound (Lemma 1, `lemma:4`, `main.tex:192-194`).
* `stochasticGreedyStep_expected_gain_ge`, `lemma_5_first_loop_expected_gain`: expected
  one-step marginal gain bound (Lemma 2, `Lemma:5`, `main.tex:197-199`).
* `stochasticGreedyLoop_expected_approx`, `algorithm1_first_loop_expected_approx`: single-loop
  `(1 - 1/e - ε)` expected approximation guarantee (`main.tex:208-229`).
-/

public section

namespace Papers.arxiv_2401_10601

open Cslib.Algorithms.Lean.Submodular Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Shifted Submodular Functions and Orthant-Wise Incremental Greedy -/

section IncrementalAndLazy

/-- Shifting a submodular function by a fixed base set `S₀` preserves submodularity. -/
theorem isSubmodular_union_base {α β : Type*} [DecidableEq α] [AddCommMonoid β] [Preorder β]
    {f : Finset α → β} (hf : IsSubmodular f) (S₀ : Finset α) :
    IsSubmodular (fun S => f (S ∪ S₀)) := by
  intro A B
  have hu : (A ∪ B) ∪ S₀ = (A ∪ S₀) ∪ (B ∪ S₀) := by
    ext x
    simp [or_left_comm, or_comm]
  have hi : (A ∩ B) ∪ S₀ = (A ∪ S₀) ∩ (B ∪ S₀) := Finset.inter_union_distrib_right A B S₀
  dsimp only
  rw [hu, hi]
  exact hf (A ∪ S₀) (B ∪ S₀)

/-- Shifting a monotone function by a fixed base set `S₀` preserves monotonicity. -/
theorem monotone_union_base {α β : Type*} [DecidableEq α] [Preorder β]
    {f : Finset α → β} (hmono : Monotone f) (S₀ : Finset α) :
    Monotone (fun S => f (S ∪ S₀)) :=
  fun _ _ hAB => hmono (Finset.union_subset_union_left hAB)

/-- First branch of the Orthant-Wise Incremental Greedy algorithm (`main.tex:128-135`, Eqs. 5–6):
select `k` slots given `{s'}` and `{h'}`, then select `ℓ` tags given the resulting slots and
`{h'}`. -/
noncomputable def orthantIncrementalBranch1 {U B H : Type*} [DecidableEq B] [DecidableEq H]
    (users : Finset U) (pr : U → B → H → ℝ) (slotList : List B) (tagList : List H)
    (s₀ : B) (h₀ : H) (k ℓ : ℕ) : Finset B × Finset H :=
  let S₁ := submodularGreedy (fun S => aggregatedInfluence users pr (S ∪ {s₀}) {h₀}) slotList k
  let S' := S₁ ∪ {s₀}
  let H₁ := submodularGreedy (fun H' => aggregatedInfluence users pr S' (H' ∪ {h₀})) tagList ℓ
  (S', H₁ ∪ {h₀})

/-- Second branch of the Orthant-Wise Incremental Greedy algorithm (`main.tex:128, 137-143`,
Eqs. 7–8): select `ℓ` tags given `{s'}` and `{h'}`, then select `k` slots given `{s'}` and the
resulting tags. -/
noncomputable def orthantIncrementalBranch2 {U B H : Type*} [DecidableEq B] [DecidableEq H]
    (users : Finset U) (pr : U → B → H → ℝ) (slotList : List B) (tagList : List H)
    (s₀ : B) (h₀ : H) (k ℓ : ℕ) : Finset B × Finset H :=
  let H₂ := submodularGreedy (fun H' => aggregatedInfluence users pr {s₀} (H' ∪ {h₀})) tagList ℓ
  let H'' := H₂ ∪ {h₀}
  let S₂ := submodularGreedy (fun S => aggregatedInfluence users pr (S ∪ {s₀}) H'') slotList k
  (S₂ ∪ {s₀}, H'')

/-- Full **Orthant-Wise Incremental Greedy** algorithm (`main.tex:127-143`): runs both branches
and returns the slot-tag pair attaining larger aggregated influence `Φ`. -/
noncomputable def orthantIncrementalGreedy {U B H : Type*} [DecidableEq B] [DecidableEq H]
    (users : Finset U) (pr : U → B → H → ℝ) (slotList : List B) (tagList : List H)
    (s₀ : B) (h₀ : H) (k ℓ : ℕ) : Finset B × Finset H :=
  let b1 := orthantIncrementalBranch1 users pr slotList tagList s₀ h₀ k ℓ
  let b2 := orthantIncrementalBranch2 users pr slotList tagList s₀ h₀ k ℓ
  if aggregatedInfluence users pr b2.1 b2.2 < aggregatedInfluence users pr b1.1 b1.2 then b1
  else b2

/-- Influence value of `orthantIncrementalGreedy` equals the maximum of its two branches. -/
theorem aggregatedInfluence_orthantIncrementalGreedy {U B H : Type*}
    [DecidableEq B] [DecidableEq H] (users : Finset U) (pr : U → B → H → ℝ)
    (slotList : List B) (tagList : List H) (s₀ : B) (h₀ : H) (k ℓ : ℕ) :
    let res := orthantIncrementalGreedy users pr slotList tagList s₀ h₀ k ℓ
    let b1 := orthantIncrementalBranch1 users pr slotList tagList s₀ h₀ k ℓ
    let b2 := orthantIncrementalBranch2 users pr slotList tagList s₀ h₀ k ℓ
    aggregatedInfluence users pr res.1 res.2 =
      max (aggregatedInfluence users pr b1.1 b1.2) (aggregatedInfluence users pr b2.1 b2.2) := by
  dsimp only [orthantIncrementalGreedy]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (le_of_not_gt h)).symm

/-- Explicit form of `orthantIncrementalBranch1`. -/
theorem orthantIncrementalBranch1_eq {U B H : Type*} [DecidableEq B] [DecidableEq H]
    (users : Finset U) (pr : U → B → H → ℝ) (slotList : List B) (tagList : List H)
    (s₀ : B) (h₀ : H) (k ℓ : ℕ) :
    let S₁ := submodularGreedy (fun S => aggregatedInfluence users pr (S ∪ {s₀}) {h₀}) slotList k
    let H₁ :=
      submodularGreedy (fun H' => aggregatedInfluence users pr (S₁ ∪ {s₀}) (H' ∪ {h₀})) tagList ℓ
    orthantIncrementalBranch1 users pr slotList tagList s₀ h₀ k ℓ = (S₁ ∪ {s₀}, H₁ ∪ {h₀}) := by
  rfl

/-- Explicit form of `orthantIncrementalBranch2`. -/
theorem orthantIncrementalBranch2_eq {U B H : Type*} [DecidableEq B] [DecidableEq H]
    (users : Finset U) (pr : U → B → H → ℝ) (slotList : List B) (tagList : List H)
    (s₀ : B) (h₀ : H) (k ℓ : ℕ) :
    let H₂ := submodularGreedy (fun H' => aggregatedInfluence users pr {s₀} (H' ∪ {h₀})) tagList ℓ
    let S₂ :=
      submodularGreedy (fun S => aggregatedInfluence users pr (S ∪ {s₀}) (H₂ ∪ {h₀})) slotList k
    orthantIncrementalBranch2 users pr slotList tagList s₀ h₀ k ℓ = (S₂ ∪ {s₀}, H₂ ∪ {h₀}) := by
  rfl

/-- Single-coordinate `(1 - 1/e)` approximation guarantee for Pass 1 (Eq. 5) of Orthant-Wise
Incremental Greedy. -/
theorem orthantIncrementalGreedy_pass1_approx {U B H : Type*} [DecidableEq B] [DecidableEq H]
    {users : Finset U} {pr : U → B → H → ℝ}
    (h0 : ∀ u b c, 0 ≤ pr u b c) (h1 : ∀ u b c, pr u b c ≤ 1)
    (slotList : List B) (tagList : List H) (s₀ : B) (h₀ : H) (k ℓ : ℕ)
    {Sopt : Finset B} (hsub : Sopt ⊆ slotList.toFinset) (hcard : Sopt.card ≤ k) :
    (1 - Real.exp (-1)) * aggregatedInfluence users pr (Sopt ∪ {s₀}) {h₀} ≤
      aggregatedInfluence users pr
        (orthantIncrementalBranch1 users pr slotList tagList s₀ h₀ k ℓ).1 {h₀} := by
  unfold orthantIncrementalBranch1
  exact one_sub_exp_neg_one_mul_le_submodularGreedy
    (isSubmodular_union_base (isSubmodular_aggregatedInfluence_slots h0 h1 {h₀}) {s₀})
    (monotone_union_base (monotone_aggregatedInfluence_slots h0 h1 {h₀}) {s₀})
    (aggregatedInfluence_nonneg h0 h1 (∅ ∪ {s₀}) {h₀})
    slotList k hsub hcard

/-- Single-coordinate `(1 - 1/e)` approximation guarantee for Pass 2 (Eq. 6) of Orthant-Wise
Incremental Greedy. -/
theorem orthantIncrementalGreedy_pass2_approx {U B H : Type*} [DecidableEq B] [DecidableEq H]
    {users : Finset U} {pr : U → B → H → ℝ}
    (h0 : ∀ u b c, 0 ≤ pr u b c) (h1 : ∀ u b c, pr u b c ≤ 1)
    (slotList : List B) (tagList : List H) (s₀ : B) (h₀ : H) (k ℓ : ℕ)
    {Hopt : Finset H} (hsub : Hopt ⊆ tagList.toFinset) (hcard : Hopt.card ≤ ℓ) :
    let b1 := orthantIncrementalBranch1 users pr slotList tagList s₀ h₀ k ℓ
    (1 - Real.exp (-1)) * aggregatedInfluence users pr b1.1 (Hopt ∪ {h₀}) ≤
      aggregatedInfluence users pr b1.1 b1.2 := by
  unfold orthantIncrementalBranch1
  dsimp only
  set S' :=
    submodularGreedy (fun S => aggregatedInfluence users pr (S ∪ {s₀}) {h₀}) slotList k ∪ {s₀}
  exact one_sub_exp_neg_one_mul_le_submodularGreedy
    (isSubmodular_union_base (isSubmodular_aggregatedInfluence_tags h0 h1 S') {h₀})
    (monotone_union_base (monotone_aggregatedInfluence_tags h0 h1 S') {h₀})
    (aggregatedInfluence_nonneg h0 h1 S' (∅ ∪ {h₀}))
    tagList ℓ hsub hcard

/-- Single-coordinate `(1 - 1/e)` approximation guarantee for Pass 3 (Eq. 7) of Orthant-Wise
Incremental Greedy. -/
theorem orthantIncrementalGreedy_pass3_approx {U B H : Type*} [DecidableEq B] [DecidableEq H]
    {users : Finset U} {pr : U → B → H → ℝ}
    (h0 : ∀ u b c, 0 ≤ pr u b c) (h1 : ∀ u b c, pr u b c ≤ 1)
    (slotList : List B) (tagList : List H) (s₀ : B) (h₀ : H) (k ℓ : ℕ)
    {Hopt : Finset H} (hsub : Hopt ⊆ tagList.toFinset) (hcard : Hopt.card ≤ ℓ) :
    (1 - Real.exp (-1)) * aggregatedInfluence users pr {s₀} (Hopt ∪ {h₀}) ≤
      aggregatedInfluence users pr {s₀}
        (orthantIncrementalBranch2 users pr slotList tagList s₀ h₀ k ℓ).2 := by
  unfold orthantIncrementalBranch2
  exact one_sub_exp_neg_one_mul_le_submodularGreedy
    (isSubmodular_union_base (isSubmodular_aggregatedInfluence_tags h0 h1 {s₀}) {h₀})
    (monotone_union_base (monotone_aggregatedInfluence_tags h0 h1 {s₀}) {h₀})
    (aggregatedInfluence_nonneg h0 h1 {s₀} (∅ ∪ {h₀}))
    tagList ℓ hsub hcard

/-- Single-coordinate `(1 - 1/e)` approximation guarantee for Pass 4 (Eq. 8) of Orthant-Wise
Incremental Greedy. -/
theorem orthantIncrementalGreedy_pass4_approx {U B H : Type*} [DecidableEq B] [DecidableEq H]
    {users : Finset U} {pr : U → B → H → ℝ}
    (h0 : ∀ u b c, 0 ≤ pr u b c) (h1 : ∀ u b c, pr u b c ≤ 1)
    (slotList : List B) (tagList : List H) (s₀ : B) (h₀ : H) (k ℓ : ℕ)
    {Sopt : Finset B} (hsub : Sopt ⊆ slotList.toFinset) (hcard : Sopt.card ≤ k) :
    let b2 := orthantIncrementalBranch2 users pr slotList tagList s₀ h₀ k ℓ
    (1 - Real.exp (-1)) * aggregatedInfluence users pr (Sopt ∪ {s₀}) b2.2 ≤
      aggregatedInfluence users pr b2.1 b2.2 := by
  unfold orthantIncrementalBranch2
  dsimp only
  set H'' :=
    submodularGreedy (fun H' => aggregatedInfluence users pr {s₀} (H' ∪ {h₀})) tagList ℓ ∪ {h₀}
  exact one_sub_exp_neg_one_mul_le_submodularGreedy
    (isSubmodular_union_base (isSubmodular_aggregatedInfluence_slots h0 h1 H'') {s₀})
    (monotone_union_base (monotone_aggregatedInfluence_slots h0 h1 H'') {s₀})
    (aggregatedInfluence_nonneg h0 h1 (∅ ∪ {s₀}) H'')
    slotList k hsub hcard

/-- **Lazy Greedy skipping correctness (`main.tex:146-147`)**: for a monotone submodular function
`f`, if `S₀ ⊆ S`, candidates `c` are ordered by nonincreasing stale marginal gains relative to
`S₀`, and candidate `i`'s recomputed marginal gain relative to `S` is at least candidate `j`'s
stale marginal gain, then every candidate `t ≥ j` has recomputed marginal gain at most candidate
`i`'s and can be safely skipped. -/
theorem lazyGreedy_skip_correct {α : Type*} [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f)
    {S₀ S : Finset α} (hsub : S₀ ⊆ S) {m : ℕ} (c : Fin m → α)
    (hsorted : Antitone fun idx => marginalGain f S₀ (c idx))
    {i j : Fin m} (hdom : marginalGain f S₀ (c j) ≤ marginalGain f S (c i)) :
    ∀ t : Fin m, j ≤ t → marginalGain f S (c t) ≤ marginalGain f S (c i) := by
  intro t hjt
  calc
    marginalGain f S (c t) ≤ marginalGain f S₀ (c t) :=
      hf.marginalGain_le_of_monotone hmono (c t) hsub
    _ ≤ marginalGain f S₀ (c j) := hsorted hjt
    _ ≤ marginalGain f S (c i) := hdom

/-- Lazy Greedy skipping correctness instantiated for billboard slots with fixed tags `H'`. -/
theorem lazyGreedy_skip_slots {U B H : Type*} [DecidableEq B]
    {users : Finset U} {pr : U → B → H → ℝ}
    (h0 : ∀ u b c, 0 ≤ pr u b c) (h1 : ∀ u b c, pr u b c ≤ 1) (H' : Finset H)
    {S₀ S : Finset B} (hsub : S₀ ⊆ S) {m : ℕ} (c : Fin m → B)
    (hsorted : Antitone fun idx =>
      marginalGain (fun T => aggregatedInfluence users pr T H') S₀ (c idx))
    {i j : Fin m}
    (hdom : marginalGain (fun T => aggregatedInfluence users pr T H') S₀ (c j) ≤
      marginalGain (fun T => aggregatedInfluence users pr T H') S (c i)) :
    ∀ t : Fin m, j ≤ t →
      marginalGain (fun T => aggregatedInfluence users pr T H') S (c t) ≤
        marginalGain (fun T => aggregatedInfluence users pr T H') S (c i) :=
  lazyGreedy_skip_correct (isSubmodular_aggregatedInfluence_slots h0 h1 H')
    (monotone_aggregatedInfluence_slots h0 h1 H') hsub c hsorted hdom

/-- Lazy Greedy skipping correctness instantiated for tags with fixed slots `S`. -/
theorem lazyGreedy_skip_tags {U B H : Type*} [DecidableEq H]
    {users : Finset U} {pr : U → B → H → ℝ}
    (h0 : ∀ u b c, 0 ≤ pr u b c) (h1 : ∀ u b c, pr u b c ≤ 1) (S : Finset B)
    {H₀ H' : Finset H} (hsub : H₀ ⊆ H') {m : ℕ} (c : Fin m → H)
    (hsorted : Antitone fun idx =>
      marginalGain (fun T => aggregatedInfluence users pr S T) H₀ (c idx))
    {i j : Fin m}
    (hdom : marginalGain (fun T => aggregatedInfluence users pr S T) H₀ (c j) ≤
      marginalGain (fun T => aggregatedInfluence users pr S T) H' (c i)) :
    ∀ t : Fin m, j ≤ t →
      marginalGain (fun T => aggregatedInfluence users pr S T) H' (c t) ≤
        marginalGain (fun T => aggregatedInfluence users pr S T) H' (c i) :=
  lazyGreedy_skip_correct (isSubmodular_aggregatedInfluence_tags h0 h1 S)
    (monotone_aggregatedInfluence_tags h0 h1 S) hsub c hsorted hdom

end IncrementalAndLazy

/-! ### Finite `PMF` Expectation Helpers -/

section PmfExpect

/-- Real-valued expectation `𝔼_{x ~ p}[g x]` for a `PMF` on a finite type. -/
noncomputable def pmfExpect {α : Type*} [Fintype α] (p : PMF α) (g : α → ℝ) : ℝ :=
  ∑ x, (p x).toReal * g x

/-- Expectation under a point mass `PMF.pure a` evaluates `g a`. -/
@[simp]
theorem pmfExpect_pure {α : Type*} [Fintype α] (a : α) (g : α → ℝ) :
    pmfExpect (PMF.pure a) g = g a := by
  classical
  unfold pmfExpect
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hxa
    simp [PMF.pure_apply_of_ne _ _ hxa]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- Expectation pushforward under `PMF.map`. -/
theorem pmfExpect_map {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    pmfExpect (p.map f) g = pmfExpect p (fun a => g (f a)) :=
  Cslib.Probability.PMF.sum_map_mul p f g

/-- Law of total expectation under `PMF.bind`. -/
theorem pmfExpect_bind {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (k : α → PMF β) (g : β → ℝ) :
    pmfExpect (p.bind k) g = pmfExpect p (fun a => pmfExpect (k a) g) :=
  Cslib.Probability.PMF.sum_bind_mul p k g

/-- Expectation under `uniformOfFinset` equals the uniform average over `E`. -/
theorem pmfExpect_uniformOfFinset {α : Type*} [Fintype α]
    (E : Finset α) (hE : E.Nonempty) (g : α → ℝ) :
    pmfExpect (uniformOfFinset E hE) g = (E.card : ℝ)⁻¹ * ∑ x ∈ E, g x := by
  classical
  unfold pmfExpect
  rw [Finset.mul_sum]
  calc
    ∑ x : α, (uniformOfFinset E hE x).toReal * g x =
        ∑ x ∈ E, (uniformOfFinset E hE x).toReal * g x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ E) fun x _ hx => ?_
      simp [uniformOfFinset_apply, hx]
    _ = ∑ x ∈ E, (E.card : ℝ)⁻¹ * g x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [uniformOfFinset_apply, hx]

/-- Expectation of a constant function equals that constant. -/
@[simp]
theorem pmfExpect_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    pmfExpect p (fun _ => c) = c := by
  unfold pmfExpect
  rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- Linearity of `pmfExpect` under subtraction. -/
theorem pmfExpect_sub {α : Type*} [Fintype α] (p : PMF α) (g h : α → ℝ) :
    pmfExpect p (fun x => g x - h x) = pmfExpect p g - pmfExpect p h := by
  unfold pmfExpect
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- Monotonicity of `pmfExpect` on the support of `p`. -/
theorem pmfExpect_mono_on_support {α : Type*} [Fintype α] (p : PMF α) {g h : α → ℝ}
    (hgh : ∀ x ∈ p.support, g x ≤ h x) :
    pmfExpect p g ≤ pmfExpect p h := by
  unfold pmfExpect
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : p x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (hgh x ((PMF.mem_support_iff p x).mpr hx)) ENNReal.toReal_nonneg

/-- Pointwise upper bound on the support of `p` bounds `pmfExpect`. -/
theorem pmfExpect_le_of_support {α : Type*} [Fintype α] (p : PMF α) {g : α → ℝ} {B : ℝ}
    (hB : ∀ x ∈ p.support, g x ≤ B) :
    pmfExpect p g ≤ B := by
  calc
    pmfExpect p g ≤ pmfExpect p (fun _ => B) := pmfExpect_mono_on_support p hB
    _ = B := pmfExpect_const p B

end PmfExpect

/-! ### Algorithm 1: Stochastic Greedy and Lemma 1 (Evaluation Count) -/

section StochasticGreedyAlgorithm

/-- Discrete sample size `min remSize ⌈(groundSize / budget) * log (1 / ε)⌉₊` for one step of
Algorithm 1 (`Algo:4`, `main.tex:158, 163, 169, 175`). -/
noncomputable def stochasticSampleSize (remSize groundSize budget : ℕ) (ε : ℝ) : ℕ :=
  min remSize ⌈(groundSize : ℝ) / (budget : ℝ) * Real.log (1 / ε)⌉₊

/-- Lower bound characterization for `stochasticSampleSize`. -/
theorem le_stochasticSampleSize_iff {n remSize groundSize budget : ℕ} {ε : ℝ} :
    n ≤ stochasticSampleSize remSize groundSize budget ε ↔
      n ≤ remSize ∧ n ≤ ⌈(groundSize : ℝ) / (budget : ℝ) * Real.log (1 / ε)⌉₊ := by
  exact le_min_iff

/-- Uncapped ceiling sample size `⌈(groundSize / budget) * log (1 / ε)⌉₊` in Algorithm 1. -/
noncomputable def uncappedSampleSize (groundSize budget : ℕ) (ε : ℝ) : ℕ :=
  ⌈(groundSize : ℝ) / (budget : ℝ) * Real.log (1 / ε)⌉₊

/-- One randomized iteration of Stochastic Greedy (`Algo:4`, `main.tex:157-161`): draws a uniform
random subset `R` of size `stochasticSampleSize (ground \ S).card ground.card budget ε` without
replacement from `ground \ S`, then inserts the element `x ∈ R` maximizing `f (insert x S) - f S`
(equivalently `f (insert x S)`), breaking ties by the order of `xs`. -/
noncomputable def stochasticGreedyStepPMF {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (xs : List α) (budget : ℕ) (ε : ℝ) (S : Finset α) : PMF (Finset α) :=
  let ground := xs.toFinset
  let rem := ground \ S
  let r := stochasticSampleSize rem.card ground.card budget ε
  let ℱ := rem.powersetCard r
  have hℱ : ℱ.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos (min_le_left _ _)
  (uniformOfFinset ℱ hℱ).map fun R => submodularGreedyStep f (xs.filter (· ∈ R)) S

/-- Support characterization for `stochasticGreedyStepPMF`. -/
theorem mem_support_stochasticGreedyStepPMF {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {xs : List α} {budget : ℕ} {ε : ℝ} {S S' : Finset α}
    (hmem : S' ∈ (stochasticGreedyStepPMF f xs budget ε S).support) :
    ∃ R ∈ (xs.toFinset \ S).powersetCard
        (stochasticSampleSize (xs.toFinset \ S).card xs.toFinset.card budget ε),
      S' = submodularGreedyStep f (xs.filter (· ∈ R)) S := by
  unfold stochasticGreedyStepPMF at hmem
  rw [PMF.mem_support_map_iff] at hmem
  obtain ⟨R, hRsup, hEq⟩ := hmem
  rw [PMF.mem_support_iff, uniformOfFinset_apply] at hRsup
  have hRmem : R ∈ (xs.toFinset \ S).powersetCard
      (stochasticSampleSize (xs.toFinset \ S).card xs.toFinset.card budget ε) := by
    by_contra hnot
    simp [hnot] at hRsup
  exact ⟨R, hRmem, hEq.symm⟩

/-- `steps` iterated rounds of Stochastic Greedy starting from initial set `S₀`. -/
noncomputable def stochasticGreedyLoopPMF {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (xs : List α) (budget : ℕ) (ε : ℝ) : ℕ → Finset α → PMF (Finset α)
  | 0, S => PMF.pure S
  | m + 1, S =>
    (stochasticGreedyLoopPMF f xs budget ε m S).bind (stochasticGreedyStepPMF f xs budget ε)

/-- Zero-step Stochastic Greedy returns the initial set deterministically. -/
@[simp]
theorem stochasticGreedyLoopPMF_zero {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (xs : List α) (budget : ℕ) (ε : ℝ) (S : Finset α) :
    stochasticGreedyLoopPMF f xs budget ε 0 S = PMF.pure S := by
  rfl

/-- One-step Stochastic Greedy equals `stochasticGreedyStepPMF`. -/
@[simp]
theorem stochasticGreedyLoopPMF_one {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (xs : List α) (budget : ℕ) (ε : ℝ) (S : Finset α) :
    stochasticGreedyLoopPMF f xs budget ε 1 S = stochasticGreedyStepPMF f xs budget ε S := by
  simp [stochasticGreedyLoopPMF]

/-- First branch of **Algorithm 1 (`Algo:4`, `main.tex:155-166`)** (with Loop 2's target updated
consistently to `H' ← H' ∪ {h*}`, cf. `main.tex:134, 163-165, 232`): Loop 1 selects `k` slots
with fixed `{h₀}`, then Loop 2 selects `ℓ` tags with the resulting slot set `S'`. -/
noncomputable def algorithm1Branch1PMF {U B H : Type*} [DecidableEq B] [DecidableEq H]
    (users : Finset U) (pr : U → B → H → ℝ) (slotList : List B) (tagList : List H)
    (s₀ : B) (h₀ : H) (k ℓ : ℕ) (ε : ℝ) : PMF (Finset B × Finset H) :=
  (stochasticGreedyLoopPMF (fun S => aggregatedInfluence users pr S {h₀}) slotList k ε k {s₀}).bind
    fun S' =>
      (stochasticGreedyLoopPMF (fun H' => aggregatedInfluence users pr S' H') tagList ℓ ε ℓ
        {h₀}).map fun H' => (S', H')

/-- Support membership for Branch 1 of Algorithm 1. -/
theorem mem_support_algorithm1Branch1PMF {U B H : Type*} [DecidableEq B] [DecidableEq H]
    {users : Finset U} {pr : U → B → H → ℝ} {slotList : List B} {tagList : List H}
    {s₀ : B} {h₀ : H} {k ℓ : ℕ} {ε : ℝ} {p : Finset B × Finset H}
    (hp : p ∈ (algorithm1Branch1PMF users pr slotList tagList s₀ h₀ k ℓ ε).support) :
    p.1 ∈ (stochasticGreedyLoopPMF (fun S => aggregatedInfluence users pr S {h₀})
        slotList k ε k {s₀}).support ∧
      p.2 ∈ (stochasticGreedyLoopPMF (fun H' => aggregatedInfluence users pr p.1 H')
        tagList ℓ ε ℓ {h₀}).support := by
  unfold algorithm1Branch1PMF at hp
  rw [PMF.mem_support_bind_iff] at hp
  obtain ⟨S', hS', hmap⟩ := hp
  rw [PMF.mem_support_map_iff] at hmap
  obtain ⟨H', hH', rfl⟩ := hmap
  exact ⟨hS', hH'⟩

/-- Second branch of **Algorithm 1 (`Algo:4`, `main.tex:155, 168-178`)**: Loop 3 selects `ℓ` tags
with fixed `{s₀}`, then Loop 4 selects `k` slots with the resulting tag set `H''`. -/
noncomputable def algorithm1Branch2PMF {U B H : Type*} [DecidableEq B] [DecidableEq H]
    (users : Finset U) (pr : U → B → H → ℝ) (slotList : List B) (tagList : List H)
    (s₀ : B) (h₀ : H) (k ℓ : ℕ) (ε : ℝ) : PMF (Finset B × Finset H) :=
  (stochasticGreedyLoopPMF (fun H' => aggregatedInfluence users pr {s₀} H') tagList ℓ ε ℓ {h₀}).bind
    fun H'' =>
      (stochasticGreedyLoopPMF (fun S => aggregatedInfluence users pr S H'') slotList k ε k
        {s₀}).map fun S'' => (S'', H'')

/-- Support membership for Branch 2 of Algorithm 1. -/
theorem mem_support_algorithm1Branch2PMF {U B H : Type*} [DecidableEq B] [DecidableEq H]
    {users : Finset U} {pr : U → B → H → ℝ} {slotList : List B} {tagList : List H}
    {s₀ : B} {h₀ : H} {k ℓ : ℕ} {ε : ℝ} {p : Finset B × Finset H}
    (hp : p ∈ (algorithm1Branch2PMF users pr slotList tagList s₀ h₀ k ℓ ε).support) :
    p.2 ∈ (stochasticGreedyLoopPMF (fun H' => aggregatedInfluence users pr {s₀} H')
        tagList ℓ ε ℓ {h₀}).support ∧
      p.1 ∈ (stochasticGreedyLoopPMF (fun S => aggregatedInfluence users pr S p.2)
        slotList k ε k {s₀}).support := by
  unfold algorithm1Branch2PMF at hp
  rw [PMF.mem_support_bind_iff] at hp
  obtain ⟨H'', hH'', hmap⟩ := hp
  rw [PMF.mem_support_map_iff] at hmap
  obtain ⟨S'', hS'', rfl⟩ := hmap
  exact ⟨hH'', hS''⟩

/-- Full **Algorithm 1 (`Algo:4`, `main.tex:151-187`)**: runs both orthant-wise Stochastic Greedy
branches independently and returns whichever pair `(S', H')` or `(S'', H'')` attains larger
aggregated influence `Φ`. -/
noncomputable def algorithm1PMF {U B H : Type*} [DecidableEq B] [DecidableEq H]
    (users : Finset U) (pr : U → B → H → ℝ) (slotList : List B) (tagList : List H)
    (s₀ : B) (h₀ : H) (k ℓ : ℕ) (ε : ℝ) : PMF (Finset B × Finset H) :=
  (algorithm1Branch1PMF users pr slotList tagList s₀ h₀ k ℓ ε).bind fun b1 =>
    (algorithm1Branch2PMF users pr slotList tagList s₀ h₀ k ℓ ε).map fun b2 =>
      if aggregatedInfluence users pr b2.1 b2.2 < aggregatedInfluence users pr b1.1 b1.2 then b1
      else b2

/-- Every outcome in the support of `algorithm1PMF` comes from Branch 1 or Branch 2. -/
theorem mem_support_algorithm1PMF {U B H : Type*} [DecidableEq B] [DecidableEq H]
    {users : Finset U} {pr : U → B → H → ℝ} {slotList : List B} {tagList : List H}
    {s₀ : B} {h₀ : H} {k ℓ : ℕ} {ε : ℝ} {p : Finset B × Finset H}
    (hp : p ∈ (algorithm1PMF users pr slotList tagList s₀ h₀ k ℓ ε).support) :
    p ∈ (algorithm1Branch1PMF users pr slotList tagList s₀ h₀ k ℓ ε).support ∨
      p ∈ (algorithm1Branch2PMF users pr slotList tagList s₀ h₀ k ℓ ε).support := by
  unfold algorithm1PMF at hp
  rw [PMF.mem_support_bind_iff] at hp
  obtain ⟨b1, hb1, hmap⟩ := hp
  rw [PMF.mem_support_map_iff] at hmap
  obtain ⟨b2, hb2, rfl⟩ := hmap
  split_ifs
  · exact Or.inl hb1
  · exact Or.inr hb2

/-- Number of influence-function evaluations performed across the four `for` loops of Algorithm 1
when each slot sample has size `rS` and each tag sample has size `rH`, with `2` evaluations per
marginal-gain difference (`main.tex:157-178, 189, 192-194`). -/
def algorithm1LoopEvalCount (k ℓ rS rH : ℕ) : ℕ :=
  2 * k * rS + 2 * ℓ * rH + 2 * ℓ * rH + 2 * k * rS

/-- Total number of influence-function evaluations in Algorithm 1 including the `2` evaluations in
the final comparison on `main.tex:179`. -/
def algorithm1TotalEvalCount (k ℓ rS rH : ℕ) : ℕ :=
  algorithm1LoopEvalCount k ℓ rS rH + 2

/-- Closed form `algorithm1LoopEvalCount k ℓ rS rH = 4 * (k * rS + ℓ * rH)`. -/
theorem algorithm1LoopEvalCount_eq (k ℓ rS rH : ℕ) :
    algorithm1LoopEvalCount k ℓ rS rH = 4 * (k * rS + ℓ * rH) := by
  unfold algorithm1LoopEvalCount
  ring

/-- **Lemma 1 (`lemma:4`, exact continuous count, `main.tex:192-194`)**: in the idealized
unrounded model where the slot and tag sample sizes equal `(a / k) * log (1 / ε)` and
`(b / ℓ) * log (1 / ε)` exactly, the four loops of Algorithm 1 perform exactly
`4 * (a + b) * log (1 / ε)` influence evaluations. -/
theorem lemma_4_eval_count_exact {a b k ℓ : ℕ} {ε : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    2 * (k : ℝ) * ((a : ℝ) / k * Real.log (1 / ε)) +
      2 * (ℓ : ℝ) * ((b : ℝ) / ℓ * Real.log (1 / ε)) +
      2 * (ℓ : ℝ) * ((b : ℝ) / ℓ * Real.log (1 / ε)) +
      2 * (k : ℝ) * ((a : ℝ) / k * Real.log (1 / ε)) =
    4 * ((a : ℝ) + (b : ℝ)) * Real.log (1 / ε) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  field_simp [hk0, hℓ0]
  ring

/-- **Lemma 1 (`lemma:4`, discrete `O((a + b) log (1 / ε))` bound, `main.tex:192-194`)**:
using discrete ceiling sample sizes `rS = ⌈(a / k) * log (1 / ε)⌉₊` and
`rH = ⌈(b / ℓ) * log (1 / ε)⌉₊`, for all `1 ≤ k ≤ a`, `1 ≤ ℓ ≤ b`, and `0 < ε ≤ exp (-1)`
(which includes Algorithm 1's `ε = 0.01`), the total evaluation count (including the two final
comparison evaluations on `main.tex:179`) satisfies
`4 * (a + b) * log (1 / ε) ≤ loopEvals ≤ totalEvals ≤ 10 * (a + b) * log (1 / ε)`. -/
theorem lemma_4_eval_count_bigO {a b k ℓ : ℕ} {ε : ℝ}
    (hk : 0 < k) (hℓ : 0 < ℓ) (hka : k ≤ a) (hℓb : ℓ ≤ b)
    (hε0 : 0 < ε) (hεe : ε ≤ Real.exp (-1)) :
    let rS := uncappedSampleSize a k ε
    let rH := uncappedSampleSize b ℓ ε
    4 * ((a : ℝ) + (b : ℝ)) * Real.log (1 / ε) ≤ (algorithm1LoopEvalCount k ℓ rS rH : ℝ) ∧
      (algorithm1TotalEvalCount k ℓ rS rH : ℝ) ≤
        10 * ((a : ℝ) + (b : ℝ)) * Real.log (1 / ε) := by
  intro rS rH
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hlog_ge : (1 : ℝ) ≤ Real.log (1 / ε) := by
    have hinv : Real.exp 1 ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]
      calc
        Real.exp 1 * ε ≤ Real.exp 1 * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left hεe (Real.exp_pos 1).le
        _ = 1 := by rw [← Real.exp_add]; simp
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos 1) hinv
  have hS_nonneg : 0 ≤ (a : ℝ) / k * Real.log (1 / ε) := by positivity
  have hH_nonneg : 0 ≤ (b : ℝ) / ℓ * Real.log (1 / ε) := by positivity
  have hrS_lo : (a : ℝ) / k * Real.log (1 / ε) ≤ (rS : ℝ) := Nat.le_ceil _
  have hrH_lo : (b : ℝ) / ℓ * Real.log (1 / ε) ≤ (rH : ℝ) := Nat.le_ceil _
  have hrS_hi : (rS : ℝ) < (a : ℝ) / k * Real.log (1 / ε) + 1 := Nat.ceil_lt_add_one hS_nonneg
  have hrH_hi : (rH : ℝ) < (b : ℝ) / ℓ * Real.log (1 / ε) + 1 := Nat.ceil_lt_add_one hH_nonneg
  have hkrS_lo : (a : ℝ) * Real.log (1 / ε) ≤ (k : ℝ) * (rS : ℝ) := by
    calc
      (a : ℝ) * Real.log (1 / ε) = (k : ℝ) * ((a : ℝ) / k * Real.log (1 / ε)) := by
        field_simp [hkpos.ne']
      _ ≤ (k : ℝ) * (rS : ℝ) := mul_le_mul_of_nonneg_left hrS_lo hkpos.le
  have hℓrH_lo : (b : ℝ) * Real.log (1 / ε) ≤ (ℓ : ℝ) * (rH : ℝ) := by
    calc
      (b : ℝ) * Real.log (1 / ε) = (ℓ : ℝ) * ((b : ℝ) / ℓ * Real.log (1 / ε)) := by
        field_simp [hℓpos.ne']
      _ ≤ (ℓ : ℝ) * (rH : ℝ) := mul_le_mul_of_nonneg_left hrH_lo hℓpos.le
  have hkrS_hi : (k : ℝ) * (rS : ℝ) ≤ (a : ℝ) * Real.log (1 / ε) + (k : ℝ) := by
    calc
      (k : ℝ) * (rS : ℝ) ≤ (k : ℝ) * ((a : ℝ) / k * Real.log (1 / ε) + 1) :=
        mul_le_mul_of_nonneg_left hrS_hi.le hkpos.le
      _ = (a : ℝ) * Real.log (1 / ε) + (k : ℝ) := by field_simp [hkpos.ne']
  have hℓrH_hi : (ℓ : ℝ) * (rH : ℝ) ≤ (b : ℝ) * Real.log (1 / ε) + (ℓ : ℝ) := by
    calc
      (ℓ : ℝ) * (rH : ℝ) ≤ (ℓ : ℝ) * ((b : ℝ) / ℓ * Real.log (1 / ε) + 1) :=
        mul_le_mul_of_nonneg_left hrH_hi.le hℓpos.le
      _ = (b : ℝ) * Real.log (1 / ε) + (ℓ : ℝ) := by field_simp [hℓpos.ne']
  have hkaR : (k : ℝ) ≤ a := Nat.cast_le.mpr hka
  have hℓbR : (ℓ : ℝ) ≤ b := Nat.cast_le.mpr hℓb
  have hab2 : (2 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by
    have : 2 ≤ a + b := by omega
    exact_mod_cast this
  have hab_le_log : (a : ℝ) + (b : ℝ) ≤ ((a : ℝ) + (b : ℝ)) * Real.log (1 / ε) :=
    le_mul_of_one_le_right (by positivity) hlog_ge
  rw [algorithm1TotalEvalCount, algorithm1LoopEvalCount_eq]
  push_cast
  constructor <;> linarith

end StochasticGreedyAlgorithm

/-! ### Lemma 2 (`Lemma:5`): One-Step Expected Gain and Single-Loop Approximation -/

section ExpectedGainAndSingleLoop

/-- Combinatorial ratio inequality for sampling `r` elements without replacement from `N`
elements avoiding an `M`-element target set:
`((N - M) choose r) / (N choose r) ≤ (1 - M / N) ^ r`. -/
private theorem choose_sub_div_choose_le_pow {N M r : ℕ} (hM : M ≤ N) (hr : r ≤ N - M) :
    ((N - M).choose r : ℝ) / (N.choose r : ℝ) ≤ (1 - (M : ℝ) / (N : ℝ)) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ N - M := Nat.le_of_succ_le hr
    have hNr_pos : 0 < N - r := by omega
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hNr_posR : (0 : ℝ) < (N - r : ℕ) := Nat.cast_pos.mpr hNr_pos
    have hchooseN : (N.choose r : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hchooseN1 : (N.choose (r + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    have hrec1 : ((N - M).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
        ((N - M).choose r : ℝ) * ((N - M - r : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (N - M) r
    have hrec2 : (N.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
        (N.choose r : ℝ) * ((N - r : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N r
    have hstep_eq :
        ((N - M).choose (r + 1) : ℝ) / (N.choose (r + 1) : ℝ) =
          (((N - M).choose r : ℝ) / (N.choose r : ℝ)) *
            (((N - M - r : ℕ) : ℝ) / ((N - r : ℕ) : ℝ)) := by
      field_simp [hchooseN, hchooseN1, hNr_posR.ne']
      have hmul :
          ((N - M).choose (r + 1) : ℝ) * (N.choose r : ℝ) * ((N - r : ℕ) : ℝ) *
              ((r + 1 : ℕ) : ℝ) =
            (N.choose (r + 1) : ℝ) * ((N - M).choose r : ℝ) * ((N - M - r : ℕ) : ℝ) *
              ((r + 1 : ℕ) : ℝ) := by
        calc
          ((N - M).choose (r + 1) : ℝ) * (N.choose r : ℝ) * ((N - r : ℕ) : ℝ) *
              ((r + 1 : ℕ) : ℝ) =
            (((N - M).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
              ((N.choose r : ℝ) * ((N - r : ℕ) : ℝ)) := by ring
          _ = (((N - M).choose r : ℝ) * ((N - M - r : ℕ) : ℝ)) *
              ((N.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ)) := by rw [hrec1, ← hrec2]
          _ = (N.choose (r + 1) : ℝ) * ((N - M).choose r : ℝ) * ((N - M - r : ℕ) : ℝ) *
              ((r + 1 : ℕ) : ℝ) := by ring
      exact mul_right_cancel₀ hr1_ne hmul
    have hfrac_le : ((N - M - r : ℕ) : ℝ) / ((N - r : ℕ) : ℝ) ≤ 1 - (M : ℝ) / (N : ℝ) := by
      have hsub : ((N - M - r : ℕ) : ℝ) = ((N - r : ℕ) : ℝ) - (M : ℝ) := by
        have h1 : N - M - r = N - r - M := Nat.sub_right_comm N M r
        rw [h1, Nat.cast_sub (by omega)]
      rw [hsub, sub_div, div_self hNr_posR.ne']
      have hle : (M : ℝ) / (N : ℝ) ≤ (M : ℝ) / ((N - r : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg M) hNr_posR
        exact_mod_cast Nat.sub_le N r
      linarith
    have hnonneg_base : 0 ≤ 1 - (M : ℝ) / (N : ℝ) := by
      have hle1 : (M : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hM)
      linarith
    rw [hstep_eq, pow_succ]
    exact mul_le_mul (ih hr') hfrac_le (by positivity) (pow_nonneg hnonneg_base r)

/-- Concavity inequality `1 - (1 - ε) * t ≥ ε ^ t` for `ε ∈ (0, 1)` and `t ∈ [0, 1]`. -/
private theorem exp_mul_log_le_one_sub_mul {ε t : ℝ}
    (hε0 : 0 < ε) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t * Real.log ε) ≤ 1 - (1 - ε) * t := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log ε))
    (sub_nonneg.mpr ht1) ht0 (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_log hε0] at hconv
  linarith

/-- Elementary bound `exp (-(1 - ε)) ≤ exp (-1) + ε` for `ε ∈ [0, 1]`. -/
private theorem exp_neg_one_sub_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.exp (-(1 - ε)) ≤ Real.exp (-1) + ε := by
  have hconv := convexOn_exp.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (0 : ℝ))
    (sub_nonneg.mpr hε1) hε0 (by ring : (1 - ε) + ε = 1)
  have harg : (1 - ε) * (-1 : ℝ) + ε * 0 = -(1 - ε) := by ring
  simp only [smul_eq_mul, harg, Real.exp_zero, mul_one] at hconv
  have hpos : 0 ≤ ε * Real.exp (-1) := mul_nonneg hε0 (Real.exp_pos (-1)).le
  linarith

/-- Symmetry of the inverse-intersection weight across elements of `A ⊆ rem` under uniform
sampling of `r`-element subsets of `rem`. -/
private theorem sum_inv_inter_card_eq {α : Type*} [DecidableEq α]
    {rem A : Finset α} (hA : A ⊆ rem) (r : ℕ) {x y : α} (hx : x ∈ A) (hy : y ∈ A) :
    ∑ R ∈ rem.powersetCard r, (if x ∈ R then ((R ∩ A).card : ℝ)⁻¹ else 0) =
      ∑ R ∈ rem.powersetCard r, (if y ∈ R then ((R ∩ A).card : ℝ)⁻¹ else 0) := by
  let σ : α ≃ α := Equiv.swap x y
  have hσ_rem : ∀ z, σ z ∈ rem ↔ z ∈ rem := by
    intro z
    by_cases hzx : z = x
    · subst hzx; simp [σ, hA hx, hA hy]
    · by_cases hzy : z = y
      · subst hzy; simp [σ, hA hx, hA hy]
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have hσ_A : ∀ z, σ z ∈ A ↔ z ∈ A := by
    intro z
    by_cases hzx : z = x
    · subst hzx; simp [σ, hx, hy]
    · by_cases hzy : z = y
      · subst hzy; simp [σ, hx, hy]
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hzx hzy]
  refine Finset.sum_bij (fun R _ => R.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro R hR
    rw [Finset.mem_powersetCard] at hR ⊢
    refine ⟨fun z hz => ?_, by rw [Finset.card_map, hR.2]⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    exact (hσ_rem w).mpr (hR.1 hw)
  · intro R₁ _ R₂ _ hEq
    exact Finset.map_injective σ.toEmbedding hEq
  · intro R hR
    refine ⟨R.map σ.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powersetCard] at hR ⊢
      refine ⟨fun z hz => ?_, by rw [Finset.card_map, hR.2]⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      exact (hσ_rem w).mpr (hR.1 hw)
    · ext z
      simp [σ]
  · intro R _
    have hyR : y ∈ R.map σ.toEmbedding ↔ x ∈ R := by
      simp [σ]
    have hinter : R.map σ.toEmbedding ∩ A = (R ∩ A).map σ.toEmbedding := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨⟨w, hwR, rfl⟩, hσw⟩
        exact ⟨w, ⟨hwR, (hσ_A w).mp hσw⟩, rfl⟩
      · rintro ⟨w, ⟨hwR, hwA⟩, rfl⟩
        exact ⟨⟨w, hwR, rfl⟩, (hσ_A w).mpr hwA⟩
    simp only [hyR, hinter, Finset.card_map]

/-- Hit-probability lower bound: a uniform random `r`-element subset `R` of `rem ⊆ ground` with
`r = stochasticSampleSize rem.card ground.card k ε` meets any `A ⊆ rem` of size `≤ k` with
probability at least `(1 - ε) * (A.card / k)`. -/
private theorem hit_prob_ge {α : Type*} [DecidableEq α]
    {rem A : Finset α} (hA : A ⊆ rem) {groundSize k : ℕ}
    (hrem_le : rem.card ≤ groundSize) (hk : 0 < k) (hAk : A.card ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) :
    let r := stochasticSampleSize rem.card groundSize k ε
    let ℱ := rem.powersetCard r
    (1 - ε) * ((A.card : ℝ) / (k : ℝ)) ≤
      ((ℱ.filter fun R => (R ∩ A).Nonempty).card : ℝ) / (ℱ.card : ℝ) := by
  intro r ℱ
  have hℱ_pos : (0 : ℝ) < ℱ.card := by
    rw [Finset.card_powersetCard]
    exact Nat.cast_pos.mpr (Nat.choose_pos (min_le_left _ _))
  have hpart :
      (ℱ.filter fun R => (R ∩ A).Nonempty).card + (ℱ.filter fun R => ¬ (R ∩ A).Nonempty).card =
        ℱ.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not ℱ _ _),
      Finset.filter_union_filter_not_eq]
  have hmiss_eq : (ℱ.filter fun R => ¬ (R ∩ A).Nonempty) = (rem \ A).powersetCard r := by
    ext R
    simp only [ℱ, Finset.mem_filter, Finset.mem_powersetCard, Finset.not_nonempty_iff_eq_empty]
    constructor
    · rintro ⟨⟨hRrem, hRcard⟩, hinter⟩
      refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨hRrem hx, fun hxA => ?_⟩, hRcard⟩
      have : x ∈ R ∩ A := Finset.mem_inter.mpr ⟨hx, hxA⟩
      rw [hinter] at this
      exact Finset.notMem_empty x this
    · rintro ⟨hRsub, hRcard⟩
      refine ⟨⟨hRsub.trans Finset.sdiff_subset, hRcard⟩, ?_⟩
      ext x
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hxR hxA
      exact (Finset.mem_sdiff.mp (hRsub hxR)).2 hxA
  have hhit_eq :
      ((ℱ.filter fun R => (R ∩ A).Nonempty).card : ℝ) / (ℱ.card : ℝ) =
        1 - (((rem.card - A.card).choose r : ℝ) / (rem.card.choose r : ℝ)) := by
    have hmiss_card :
        (ℱ.filter fun R => ¬ (R ∩ A).Nonempty).card = (rem.card - A.card).choose r := by
      rw [hmiss_eq, Finset.card_powersetCard, Finset.card_sdiff_of_subset hA]
    have hℱ_card : ℱ.card = rem.card.choose r := Finset.card_powersetCard r rem
    have hsub :
        ((ℱ.filter fun R => (R ∩ A).Nonempty).card : ℝ) =
          (ℱ.card : ℝ) - ((rem.card - A.card).choose r : ℝ) := by
      have : (ℱ.filter fun R => (R ∩ A).Nonempty).card + (rem.card - A.card).choose r = ℱ.card := by
        rwa [← hmiss_card]
      have hR : ((ℱ.filter fun R => (R ∩ A).Nonempty).card : ℝ) +
          ((rem.card - A.card).choose r : ℝ) = (ℱ.card : ℝ) := by exact_mod_cast this
      linarith
    rw [hsub, sub_div, div_self hℱ_pos.ne', hℱ_card]
  rw [hhit_eq]
  have ht0 : 0 ≤ (A.card : ℝ) / (k : ℝ) := by positivity
  have ht1 : (A.card : ℝ) / (k : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hk)).mpr (Nat.cast_le.mpr hAk)
  have hconc := exp_mul_log_le_one_sub_mul hε0 ht0 ht1
  suffices hmiss_le :
      ((rem.card - A.card).choose r : ℝ) / (rem.card.choose r : ℝ) ≤
        Real.exp (((A.card : ℝ) / (k : ℝ)) * Real.log ε) by
    linarith
  by_cases hA0 : A.card = 0
  · simp only [hA0, Nat.sub_zero, Nat.cast_zero, zero_div, zero_mul, Real.exp_zero]
    exact div_le_one_of_le₀ le_rfl (Nat.cast_nonneg _)
  · by_cases hle : r ≤ rem.card - A.card
    · have hA_le_rem : A.card ≤ rem.card := Finset.card_le_card hA
      have hrem_pos : (0 : ℝ) < rem.card := Nat.cast_pos.mpr (by omega)
      have hgs_pos : (0 : ℝ) < groundSize := Nat.cast_pos.mpr (by omega)
      have hr_lt_rem : r < rem.card := by omega
      have hr_eq : r = ⌈(groundSize : ℝ) / (k : ℝ) * Real.log (1 / ε)⌉₊ := by
        unfold r stochasticSampleSize at hr_lt_rem ⊢
        exact min_eq_right (le_of_lt (lt_of_eq_of_lt rfl (by
          by_contra hnot
          push Not at hnot
          have : min rem.card ⌈(groundSize : ℝ) / (k : ℝ) * Real.log (1 / ε)⌉₊ = rem.card :=
            min_eq_left hnot
          omega)))
      have hr_ge : (groundSize : ℝ) / (k : ℝ) * Real.log (1 / ε) ≤ (r : ℝ) := by
        rw [hr_eq]
        exact Nat.le_ceil _
      have hcomb := choose_sub_div_choose_le_pow hA_le_rem hle
      have hbase_le : 1 - (A.card : ℝ) / (rem.card : ℝ) ≤ 1 - (A.card : ℝ) / (groundSize : ℝ) := by
        have hdiv : (A.card : ℝ) / (groundSize : ℝ) ≤ (A.card : ℝ) / (rem.card : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hrem_pos (Nat.cast_le.mpr hrem_le)
        linarith
      have hbase_nonneg : 0 ≤ 1 - (A.card : ℝ) / (rem.card : ℝ) := by
        have hle1 : (A.card : ℝ) / (rem.card : ℝ) ≤ 1 :=
          (div_le_one hrem_pos).mpr (Nat.cast_le.mpr hA_le_rem)
        linarith
      have hexp1 :
          1 - (A.card : ℝ) / (groundSize : ℝ) ≤ Real.exp (-((A.card : ℝ) / groundSize)) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-((A.card : ℝ) / groundSize))
      have hpow : (1 - (A.card : ℝ) / (rem.card : ℝ)) ^ r ≤
          Real.exp ((r : ℝ) * (-((A.card : ℝ) / groundSize))) := by
        calc
          (1 - (A.card : ℝ) / (rem.card : ℝ)) ^ r ≤
              (Real.exp (-((A.card : ℝ) / groundSize))) ^ r :=
            pow_le_pow_left₀ hbase_nonneg (hbase_le.trans hexp1) r
          _ = Real.exp ((r : ℝ) * (-((A.card : ℝ) / groundSize))) := (Real.exp_nat_mul _ r).symm
      have hlog_inv : Real.log (1 / ε) = -Real.log ε := by
        rw [one_div, Real.log_inv]
      have harg_le : (r : ℝ) * (-((A.card : ℝ) / groundSize)) ≤
          ((A.card : ℝ) / (k : ℝ)) * Real.log ε := by
        have hmul :
            ((groundSize : ℝ) / (k : ℝ) * Real.log (1 / ε)) * ((A.card : ℝ) / groundSize) ≤
              (r : ℝ) * ((A.card : ℝ) / groundSize) :=
          mul_le_mul_of_nonneg_right hr_ge (by positivity)
        have hsimp :
            ((groundSize : ℝ) / (k : ℝ) * Real.log (1 / ε)) * ((A.card : ℝ) / groundSize) =
              -((A.card : ℝ) / (k : ℝ) * Real.log ε) := by
          rw [hlog_inv]
          field_simp [hgs_pos.ne']
        linarith
      exact hcomb.trans (hpow.trans (Real.exp_le_exp.mpr harg_le))
    · have hzero : (rem.card - A.card).choose r = 0 := Nat.choose_eq_zero_of_lt (not_le.mp hle)
      simp only [hzero, Nat.cast_zero, zero_div]
      exact (Real.exp_pos _).le

/-- **General one-step expected gain bound for Stochastic Greedy (Mirzasoleiman et al. 2015,
Lemma 2; paper Lemma 2 `Lemma:5`, `main.tex:197-199`)**: for any monotone objective `f`, ground
list `xs`, budget `k ≥ 1`, accuracy `ε ∈ (0, 1)`, current set `S`, and benchmark `OPT ⊆ xs.toFinset`
with `OPT.card ≤ k`, the expected marginal gain of one Stochastic Greedy step is at least
`((1 - ε) / k) * ∑_{x ∈ OPT \ S} (f (insert x S) - f S)`. -/
theorem stochasticGreedyStep_expected_gain_ge {α : Type*} [Fintype α] [DecidableEq α]
    {f : Finset α → ℝ} (hmono : Monotone f) (xs : List α)
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε)
    (S : Finset α) {OPT : Finset α} (hOPT_sub : OPT ⊆ xs.toFinset) (hOPT_card : OPT.card ≤ k) :
    ((1 - ε) / (k : ℝ)) * ∑ x ∈ OPT \ S, marginalGain f S x ≤
      pmfExpect (stochasticGreedyStepPMF f xs k ε S) (fun S' => f S' - f S) := by
  set U := xs.toFinset
  set rem := U \ S
  set r := stochasticSampleSize rem.card U.card k ε
  set ℱ := rem.powersetCard r
  set A := OPT \ S
  have hℱ : ℱ.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos (min_le_left _ _)
  have hℱ_pos : (0 : ℝ) < ℱ.card := Nat.cast_pos.mpr hℱ.card_pos
  have hexp :
      pmfExpect (stochasticGreedyStepPMF f xs k ε S) (fun S' => f S' - f S) =
        (ℱ.card : ℝ)⁻¹ *
          ∑ R ∈ ℱ, (f (submodularGreedyStep f (xs.filter (· ∈ R)) S) - f S) := by
    unfold stochasticGreedyStepPMF
    rw [pmfExpect_map (α := Finset α), pmfExpect_uniformOfFinset]
  rw [hexp]
  have hgain_nonneg : ∀ R ∈ ℱ, 0 ≤ f (submodularGreedyStep f (xs.filter (· ∈ R)) S) - f S :=
    fun R _ => sub_nonneg.mpr (hmono (subset_submodularGreedyStep f _ S))
  by_cases hA_empty : A = ∅
  · rw [hA_empty, Finset.sum_empty, mul_zero]
    exact mul_nonneg (inv_nonneg.mpr hℱ_pos.le) (Finset.sum_nonneg hgain_nonneg)
  have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA_empty
  have hA_sub : A ⊆ rem := Finset.sdiff_subset_sdiff hOPT_sub (Finset.Subset.refl S)
  have hA_card_le : A.card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans hOPT_card
  have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA_ne.card_pos
  have hpointwise : ∀ R ∈ ℱ,
      ∑ x ∈ R ∩ A, ((R ∩ A).card : ℝ)⁻¹ * marginalGain f S x ≤
        f (submodularGreedyStep f (xs.filter (· ∈ R)) S) - f S := by
    intro R hR
    by_cases hRA : (R ∩ A).Nonempty
    · have hRA_pos : (0 : ℝ) < (R ∩ A).card := Nat.cast_pos.mpr hRA.card_pos
      have hterm : ∀ x ∈ R ∩ A,
          marginalGain f S x ≤ f (submodularGreedyStep f (xs.filter (· ∈ R)) S) - f S := by
        intro x hx
        have hxR : x ∈ R := (Finset.mem_inter.mp hx).1
        have hxA : x ∈ A := (Finset.mem_inter.mp hx).2
        have hx_xs : x ∈ xs := List.mem_toFinset.mp (hOPT_sub (Finset.mem_sdiff.mp hxA).1)
        have hxS : x ∉ S := (Finset.mem_sdiff.mp hxA).2
        have hx_filt : x ∈ xs.filter (· ∈ R) := List.mem_filter.mpr ⟨hx_xs, decide_eq_true hxR⟩
        exact sub_le_sub_right (submodularGreedyStep_max f (xs.filter (· ∈ R)) S hx_filt hxS) (f S)
      calc
        ∑ x ∈ R ∩ A, ((R ∩ A).card : ℝ)⁻¹ * marginalGain f S x =
            ((R ∩ A).card : ℝ)⁻¹ * ∑ x ∈ R ∩ A, marginalGain f S x := by
          rw [← Finset.mul_sum]
        _ ≤ ((R ∩ A).card : ℝ)⁻¹ *
            ∑ _x ∈ R ∩ A, (f (submodularGreedyStep f (xs.filter (· ∈ R)) S) - f S) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hRA_pos.le)
        _ = f (submodularGreedyStep f (xs.filter (· ∈ R)) S) - f S := by
          rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hRA_pos.ne']
    · have hRA_emp : R ∩ A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRA
      rw [hRA_emp, Finset.sum_empty]
      exact hgain_nonneg R hR
  have hsum_swap :
      ∑ R ∈ ℱ, ∑ x ∈ R ∩ A, ((R ∩ A).card : ℝ)⁻¹ * marginalGain f S x =
        ∑ x ∈ A, (∑ R ∈ ℱ, if x ∈ R then ((R ∩ A).card : ℝ)⁻¹ else 0) * marginalGain f S x := by
    calc
      ∑ R ∈ ℱ, ∑ x ∈ R ∩ A, ((R ∩ A).card : ℝ)⁻¹ * marginalGain f S x =
          ∑ R ∈ ℱ, ∑ x ∈ A, (if x ∈ R then ((R ∩ A).card : ℝ)⁻¹ * marginalGain f S x else 0) := by
        refine Finset.sum_congr rfl fun R _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x
        simp [and_comm]
      _ = ∑ x ∈ A, ∑ R ∈ ℱ,
            (if x ∈ R then ((R ∩ A).card : ℝ)⁻¹ * marginalGain f S x else 0) := Finset.sum_comm
      _ = ∑ x ∈ A, (∑ R ∈ ℱ, if x ∈ R then ((R ∩ A).card : ℝ)⁻¹ else 0) * marginalGain f S x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun R _ => ?_
        split_ifs <;> ring
  have hweight : ∀ x ∈ A,
      (∑ R ∈ ℱ, if x ∈ R then ((R ∩ A).card : ℝ)⁻¹ else 0) =
        ((ℱ.filter fun R => (R ∩ A).Nonempty).card : ℝ) / (A.card : ℝ) := by
    intro x hx
    have htotal :
        ∑ y ∈ A, (∑ R ∈ ℱ, if y ∈ R then ((R ∩ A).card : ℝ)⁻¹ else 0) =
          ((ℱ.filter fun R => (R ∩ A).Nonempty).card : ℝ) := by
      rw [Finset.sum_comm]
      calc
        ∑ R ∈ ℱ, ∑ y ∈ A, (if y ∈ R then ((R ∩ A).card : ℝ)⁻¹ else 0) =
            ∑ R ∈ ℱ, (if (R ∩ A).Nonempty then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [← Finset.sum_filter]
          have hfilt : A.filter (· ∈ R) = R ∩ A := by
            ext z
            simp [and_comm]
          rw [hfilt, Finset.sum_const, nsmul_eq_mul]
          by_cases hRA : (R ∩ A).Nonempty
          · have hpos : ((R ∩ A).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hRA.card_ne_zero
            simp [hRA, mul_inv_cancel₀ hpos]
          · have hemp : R ∩ A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRA
            simp [hemp]
        _ = ((ℱ.filter fun R => (R ∩ A).Nonempty).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hconst :
        ∑ y ∈ A, (∑ R ∈ ℱ, if y ∈ R then ((R ∩ A).card : ℝ)⁻¹ else 0) =
          (A.card : ℝ) * (∑ R ∈ ℱ, if x ∈ R then ((R ∩ A).card : ℝ)⁻¹ else 0) := by
      calc
        ∑ y ∈ A, (∑ R ∈ ℱ, if y ∈ R then ((R ∩ A).card : ℝ)⁻¹ else 0) =
            ∑ _y ∈ A, (∑ R ∈ ℱ, if x ∈ R then ((R ∩ A).card : ℝ)⁻¹ else 0) :=
          Finset.sum_congr rfl fun y hy => sum_inv_inter_card_eq hA_sub r hy hx
        _ = (A.card : ℝ) * (∑ R ∈ ℱ, if x ∈ R then ((R ∩ A).card : ℝ)⁻¹ else 0) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    rw [eq_div_iff hA_pos.ne', mul_comm, ← hconst, htotal]
  have hhit := hit_prob_ge hA_sub (Finset.card_le_card Finset.sdiff_subset) hk hA_card_le hε0
  have hcoef :
      (1 - ε) / (k : ℝ) ≤
        ((ℱ.filter fun R => (R ∩ A).Nonempty).card : ℝ) / ((ℱ.card : ℝ) * (A.card : ℝ)) := by
    rw [div_mul_eq_div_div, le_div_iff₀ hA_pos]
    have hmul : (1 - ε) / (k : ℝ) * (A.card : ℝ) = (1 - ε) * ((A.card : ℝ) / (k : ℝ)) := by ring
    rw [hmul]
    exact hhit
  have hmg_nonneg : 0 ≤ ∑ x ∈ A, marginalGain f S x :=
    Finset.sum_nonneg fun x _ => marginalGain_nonneg_of_monotone hmono S x
  calc
    ((1 - ε) / (k : ℝ)) * ∑ x ∈ A, marginalGain f S x ≤
        (((ℱ.filter fun R => (R ∩ A).Nonempty).card : ℝ) / ((ℱ.card : ℝ) * (A.card : ℝ))) *
          ∑ x ∈ A, marginalGain f S x :=
      mul_le_mul_of_nonneg_right hcoef hmg_nonneg
    _ = (ℱ.card : ℝ)⁻¹ *
          ∑ x ∈ A, (((ℱ.filter fun R => (R ∩ A).Nonempty).card : ℝ) / (A.card : ℝ)) *
            marginalGain f S x := by
      rw [← Finset.mul_sum]
      field_simp [hℱ_pos.ne', hA_pos.ne']
    _ = (ℱ.card : ℝ)⁻¹ *
          ∑ R ∈ ℱ, ∑ x ∈ R ∩ A, ((R ∩ A).card : ℝ)⁻¹ * marginalGain f S x := by
      rw [hsum_swap]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hweight x hx]
    _ ≤ (ℱ.card : ℝ)⁻¹ *
          ∑ R ∈ ℱ, (f (submodularGreedyStep f (xs.filter (· ∈ R)) S) - f S) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpointwise) (inv_nonneg.mpr hℱ_pos.le)

/-- **Lemma 2 (`Lemma:5`, `main.tex:197-199`)**: for the first `for` loop of Algorithm 1 (with
fixed tag set `{h₀}`), given current slot set `S'` after `i` iterations and any `k`-sized
candidate set `Sopt ⊆ slotList.toFinset`, the expected influence gain in step `i + 1` is at least
`((1 - ε) / k) * ∑_{s* ∈ Sopt \ S'} (Φ(insert s* S', {h₀}) - Φ(S', {h₀}))`. -/
theorem lemma_5_first_loop_expected_gain {U B H : Type*} [Fintype B] [DecidableEq B]
    {users : Finset U} {pr : U → B → H → ℝ}
    (h0 : ∀ u b c, 0 ≤ pr u b c) (h1 : ∀ u b c, pr u b c ≤ 1)
    (slotList : List B) (h₀ : H)
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε)
    (S' : Finset B) {Sopt : Finset B}
    (hOPT_sub : Sopt ⊆ slotList.toFinset) (hOPT_card : Sopt.card ≤ k) :
    ((1 - ε) / (k : ℝ)) *
        ∑ s ∈ Sopt \ S',
          (aggregatedInfluence users pr (insert s S') {h₀} -
            aggregatedInfluence users pr S' {h₀}) ≤
      pmfExpect
        (stochasticGreedyStepPMF (fun S => aggregatedInfluence users pr S {h₀}) slotList k ε S')
        (fun Snext => aggregatedInfluence users pr Snext {h₀} -
          aggregatedInfluence users pr S' {h₀}) :=
  stochasticGreedyStep_expected_gain_ge
    (monotone_aggregatedInfluence_slots h0 h1 {h₀}) slotList hk hε0 S' hOPT_sub hOPT_card

/-- One-step expected residual contraction for Stochastic Greedy on a monotone submodular
function (`main.tex:212-225`). -/
theorem stochasticGreedyStep_expected_sub_le {α : Type*} [Fintype α] [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (xs : List α)
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (S : Finset α) {OPT : Finset α} (hOPT_sub : OPT ⊆ xs.toFinset) (hOPT_card : OPT.card ≤ k) :
    f OPT - pmfExpect (stochasticGreedyStepPMF f xs k ε S) f ≤
      (1 - (1 - ε) / (k : ℝ)) * (f OPT - f S) := by
  have hgain := stochasticGreedyStep_expected_gain_ge hmono xs hk hε0 S hOPT_sub hOPT_card
  have hsubmod := hf.sub_le_sum_marginalGain_of_monotone hmono S OPT
  have hcoef_nonneg : 0 ≤ (1 - ε) / (k : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg k)
  have hexp_sub :
      pmfExpect (stochasticGreedyStepPMF f xs k ε S) (fun S' => f S' - f S) =
        pmfExpect (stochasticGreedyStepPMF f xs k ε S) f - f S := by
    rw [pmfExpect_sub, pmfExpect_const]
  rw [hexp_sub] at hgain
  have hle : ((1 - ε) / (k : ℝ)) * (f OPT - f S) ≤
      pmfExpect (stochasticGreedyStepPMF f xs k ε S) f - f S :=
    (mul_le_mul_of_nonneg_left hsubmod hcoef_nonneg).trans hgain
  linarith

/-- **`m`-step residual contraction for Stochastic Greedy (`main.tex:226-229`)**:
after `m` rounds from initial set `S₀`,
`f OPT - 𝔼[f S_m] ≤ (1 - (1 - ε) / k) ^ m * (f OPT - f S₀)`. -/
theorem stochasticGreedyLoop_expected_sub_le {α : Type*} [Fintype α] [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (xs : List α)
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (m : ℕ) (S₀ : Finset α) {OPT : Finset α}
    (hOPT_sub : OPT ⊆ xs.toFinset) (hOPT_card : OPT.card ≤ k) :
    f OPT - pmfExpect (stochasticGreedyLoopPMF f xs k ε m S₀) f ≤
      (1 - (1 - ε) / (k : ℝ)) ^ m * (f OPT - f S₀) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hfac_nonneg : 0 ≤ 1 - (1 - ε) / (k : ℝ) := by
    have hle1 : (1 - ε) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
    linarith
  induction m with
  | zero =>
    simp [stochasticGreedyLoopPMF]
  | succ m ih =>
    rw [stochasticGreedyLoopPMF, pmfExpect_bind, pow_succ', mul_assoc]
    set μ := stochasticGreedyLoopPMF f xs k ε m S₀
    have hstep :
        f OPT - pmfExpect μ (fun S => pmfExpect (stochasticGreedyStepPMF f xs k ε S) f) ≤
          (1 - (1 - ε) / (k : ℝ)) * (f OPT - pmfExpect μ f) := by
      have hpw : ∀ S : Finset α,
          f OPT - pmfExpect (stochasticGreedyStepPMF f xs k ε S) f ≤
            (1 - (1 - ε) / (k : ℝ)) * (f OPT - f S) :=
        fun S => stochasticGreedyStep_expected_sub_le hf hmono xs hk hε0 hε1 S hOPT_sub hOPT_card
      have havg :
          pmfExpect μ (fun S => f OPT - pmfExpect (stochasticGreedyStepPMF f xs k ε S) f) ≤
            pmfExpect μ (fun S => (1 - (1 - ε) / (k : ℝ)) * (f OPT - f S)) :=
        pmfExpect_mono_on_support μ fun S _ => hpw S
      have hlhs :
          pmfExpect μ (fun S => f OPT - pmfExpect (stochasticGreedyStepPMF f xs k ε S) f) =
            f OPT - pmfExpect μ (fun S => pmfExpect (stochasticGreedyStepPMF f xs k ε S) f) := by
        rw [pmfExpect_sub, pmfExpect_const]
      have hrhs :
          pmfExpect μ (fun S => (1 - (1 - ε) / (k : ℝ)) * (f OPT - f S)) =
            (1 - (1 - ε) / (k : ℝ)) * (f OPT - pmfExpect μ f) := by
        unfold pmfExpect
        calc
          ∑ S, (μ S).toReal * ((1 - (1 - ε) / (k : ℝ)) * (f OPT - f S)) =
              (1 - (1 - ε) / (k : ℝ)) * ∑ S, (μ S).toReal * (f OPT - f S) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => by ring
          _ = (1 - (1 - ε) / (k : ℝ)) * (f OPT - ∑ S, (μ S).toReal * f S) := by
            congr 1
            have hsub := pmfExpect_sub μ (fun _ => f OPT) f
            rw [pmfExpect_const] at hsub
            exact hsub
      rw [hlhs, hrhs] at havg
      exact havg
    exact hstep.trans (mul_le_mul_of_nonneg_left ih hfac_nonneg)

/-- **Single-loop `(1 - 1/e - ε)` expected approximation guarantee for Stochastic Greedy**
(Mirzasoleiman et al. 2015, Theorem 1; `main.tex:226-229`):
after `k` iterations from `S₀` with `0 ≤ f S₀`,
`(1 - Real.exp (-1) - ε) * f OPT ≤ 𝔼[f S_k]`. -/
theorem stochasticGreedyLoop_expected_approx {α : Type*} [Fintype α] [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (xs : List α)
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {S₀ OPT : Finset α} (hS₀ : 0 ≤ f S₀) (hOPT0 : 0 ≤ f OPT)
    (hOPT_sub : OPT ⊆ xs.toFinset) (hOPT_card : OPT.card ≤ k) :
    (1 - Real.exp (-1) - ε) * f OPT ≤
      pmfExpect (stochasticGreedyLoopPMF f xs k ε k S₀) f := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hfac_nonneg : 0 ≤ 1 - (1 - ε) / (k : ℝ) := by
    have hle1 : (1 - ε) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
    linarith
  have hrec := stochasticGreedyLoop_expected_sub_le hf hmono xs hk hε0 hε1 k S₀ hOPT_sub hOPT_card
  have hpow_le : (1 - (1 - ε) / (k : ℝ)) ^ k ≤ Real.exp (-1) + ε := by
    have hexp1 : 1 - (1 - ε) / (k : ℝ) ≤ Real.exp (-((1 - ε) / (k : ℝ))) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-((1 - ε) / (k : ℝ)))
    calc
      (1 - (1 - ε) / (k : ℝ)) ^ k ≤ (Real.exp (-((1 - ε) / (k : ℝ)))) ^ k :=
        pow_le_pow_left₀ hfac_nonneg hexp1 k
      _ = Real.exp ((k : ℝ) * (-((1 - ε) / (k : ℝ)))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-(1 - ε)) := by congr 1; field_simp [hk_pos.ne']
      _ ≤ Real.exp (-1) + ε := exp_neg_one_sub_le hε0.le hε1.le
  have hdrop :
      (1 - (1 - ε) / (k : ℝ)) ^ k * (f OPT - f S₀) ≤ (Real.exp (-1) + ε) * f OPT := by
    calc
      (1 - (1 - ε) / (k : ℝ)) ^ k * (f OPT - f S₀) ≤
          (1 - (1 - ε) / (k : ℝ)) ^ k * f OPT :=
        mul_le_mul_of_nonneg_left (sub_le_self (f OPT) hS₀) (pow_nonneg hfac_nonneg k)
      _ ≤ (Real.exp (-1) + ε) * f OPT :=
        mul_le_mul_of_nonneg_right hpow_le hOPT0
  linarith

/-- **Loop 1 single-coordinate approximation guarantee (`main.tex:208-229`)**:
the first `for` loop of Algorithm 1 achieves expected influence at least
`(1 - 1/e - ε) * Φ(Sopt, {h₀})` with fixed default tag `{h₀}`.
(As proved in `Refutation.lean`, this single-coordinate bound does **not** chain to a joint
`(1 - 1/e - ε)² * Φ(Sopt, Hopt)` guarantee over `(Sopt, Hopt)`.) -/
theorem algorithm1_first_loop_expected_approx {U B H : Type*} [Fintype B] [DecidableEq B]
    {users : Finset U} {pr : U → B → H → ℝ}
    (h0 : ∀ u b c, 0 ≤ pr u b c) (h1 : ∀ u b c, pr u b c ≤ 1)
    (slotList : List B) (s₀ : B) (h₀ : H)
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Sopt : Finset B} (hOPT_sub : Sopt ⊆ slotList.toFinset) (hOPT_card : Sopt.card ≤ k) :
    (1 - Real.exp (-1) - ε) * aggregatedInfluence users pr Sopt {h₀} ≤
      pmfExpect
        (stochasticGreedyLoopPMF (fun S => aggregatedInfluence users pr S {h₀}) slotList k ε k {s₀})
        (fun S => aggregatedInfluence users pr S {h₀}) :=
  stochasticGreedyLoop_expected_approx
    (isSubmodular_aggregatedInfluence_slots h0 h1 {h₀})
    (monotone_aggregatedInfluence_slots h0 h1 {h₀})
    slotList hk hε0 hε1
    (aggregatedInfluence_nonneg h0 h1 {s₀} {h₀})
    (aggregatedInfluence_nonneg h0 h1 Sopt {h₀})
    hOPT_sub hOPT_card

end ExpectedGainAndSingleLoop

end Papers.arxiv_2401_10601
