module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Csaba, Judit Nagy-György, "On the
   Advice Complexity of Online Matching on the Line", arXiv:2408.11161,
   https://arxiv.org/abs/2408.11161, DOI: https://doi.org/10.46298/dmtcs.14125. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Matching on the Line with Advice: Core Definitions and Structure

Core definitions and structural results for Csaba and Nagy-György,
*On the Advice Complexity of Online Matching on the Line* (`arXiv:2408.11161`).

## Main definitions

- `Papers.arxiv_2408_11161.matchingCost`: total matching cost `∑ i, |r i - s (π i)|` for
  server positions `s`, request positions `r`, and matching permutation `π`.
- `Papers.arxiv_2408_11161.optimalCost`: minimum cost over all matchings.
- `Papers.arxiv_2408_11161.IsOptimalMatching`: optimality predicate on permutations.
- `Papers.arxiv_2408_11161.monotoneMatching`: the order-preserving matching `(Tuple.sort r)⁻¹`.
- `Papers.arxiv_2408_11161.OnlineAlg`: deterministic online matching algorithm without advice.
- `Papers.arxiv_2408_11161.OnlineAdviceAlg`: deterministic online matching algorithm in the
  Böckenhauer–Komm–Královič–Královič–Mömke advice-tape model.

## Main results

- `Papers.arxiv_2408_11161.proposition_order`: Proposition 1 (`\label{order}`, `main.tex:75-81`).
- `Papers.arxiv_2408_11161.proposition_switch`: Proposition 2 (`\label{switch}`,
  `main.tex:99-103`).
- `Papers.arxiv_2408_11161.isOptimalMatching_monotoneMatching` and
  `Papers.arxiv_2408_11161.exists_monotone_optimal_matching`: existence of a monotone optimal
  matching (`main.tex:181`).
- `Papers.arxiv_2408_11161.OnlineAdviceAlg.hasRun_agree_on_prefix`: causality and
  prefix-consistency of advice-tape executions.
-/

public section

namespace Papers.arxiv_2408_11161

/-! ### Matching cost and optimal matchings -/

/-- Total cost of matching request `r i` to server `s (π i)` on the real line. -/
noncomputable def matchingCost {n : ℕ} (s r : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, |r i - s (π i)|

/-- Minimum total matching cost over all permutations of `Fin n`. -/
noncomputable def optimalCost {n : ℕ} (s r : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (matchingCost s r)

/-- A matching permutation `π` is optimal if its cost is minimal among all permutations. -/
def IsOptimalMatching {n : ℕ} (s r : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), matchingCost s r π ≤ matchingCost s r σ

/-- Characterization of `IsOptimalMatching`. -/
theorem isOptimalMatching_iff {n : ℕ} {s r : Fin n → ℝ} {π : Equiv.Perm (Fin n)} :
    IsOptimalMatching s r π ↔ ∀ σ : Equiv.Perm (Fin n), matchingCost s r π ≤ matchingCost s r σ :=
  Iff.rfl

/-- An optimal matching has cost at most that of any permutation `σ`. -/
theorem IsOptimalMatching.le {n : ℕ} {s r : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    (hπ : IsOptimalMatching s r π) (σ : Equiv.Perm (Fin n)) :
    matchingCost s r π ≤ matchingCost s r σ :=
  hπ σ

/-- The cost of a matching written explicitly as a sum of absolute differences. -/
theorem matchingCost_eq_sum {n : ℕ} (s r : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    matchingCost s r π = ∑ i : Fin n, |r i - s (π i)| := by
  rfl

/-- Matching cost is always nonnegative. -/
theorem matchingCost_nonneg {n : ℕ} (s r : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    0 ≤ matchingCost s r π :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- On zero servers and requests, every matching has cost `0`. -/
@[simp]
theorem matchingCost_zero (s r : Fin 0 → ℝ) (π : Equiv.Perm (Fin 0)) :
    matchingCost s r π = 0 := by
  simp [matchingCost]

/-- Every matching has cost at least `optimalCost`. -/
theorem optimalCost_le {n : ℕ} (s r : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    optimalCost s r ≤ matchingCost s r π :=
  Finset.inf'_le (matchingCost s r) (Finset.mem_univ π)

/-- Optimal matching cost is nonnegative. -/
theorem optimalCost_nonneg {n : ℕ} (s r : Fin n → ℝ) : 0 ≤ optimalCost s r := by
  obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (matchingCost s r)
  rw [optimalCost, hπ]
  exact matchingCost_nonneg s r π

/-- On zero servers and requests, the optimal matching cost is `0`. -/
@[simp]
theorem optimalCost_zero (s r : Fin 0 → ℝ) : optimalCost s r = 0 := by
  apply le_antisymm
  · simpa using optimalCost_le s r 1
  · exact optimalCost_nonneg s r

/-- An optimal matching always exists on `Fin n`. -/
theorem exists_optimalMatching {n : ℕ} (s r : Fin n → ℝ) :
    ∃ π : Equiv.Perm (Fin n), IsOptimalMatching s r π := by
  obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (matchingCost s r)
  exact ⟨π, fun σ ↦ by rw [← hπ]; exact optimalCost_le s r σ⟩

/-- A matching is optimal if and only if its cost equals `optimalCost`. -/
theorem isOptimalMatching_iff_cost_eq {n : ℕ} {s r : Fin n → ℝ} {π : Equiv.Perm (Fin n)} :
    IsOptimalMatching s r π ↔ matchingCost s r π = optimalCost s r := by
  constructor
  · intro h
    refine le_antisymm ?_ (optimalCost_le s r π)
    obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (matchingCost s r)
    rw [optimalCost, hσ]
    exact h σ
  · intro h σ
    rw [h]
    exact optimalCost_le s r σ

/-- Reindexing requests by a permutation preserves matching cost. -/
theorem matchingCost_comp_perm {n : ℕ} (s r : Fin n → ℝ) (π τ : Equiv.Perm (Fin n)) :
    matchingCost s (r ∘ τ) (π * τ) = matchingCost s r π := by
  unfold matchingCost
  refine Fintype.sum_equiv τ _ _ fun i ↦ ?_
  simp [Equiv.Perm.mul_apply]

/-- Reindexing servers by a permutation preserves matching cost. -/
theorem matchingCost_server_comp_perm {n : ℕ} (s r : Fin n → ℝ) (π σ : Equiv.Perm (Fin n)) :
    matchingCost (s ∘ σ) r (σ⁻¹ * π) = matchingCost s r π := by
  unfold matchingCost
  congr 1
  ext i
  simp [Equiv.Perm.mul_apply]

/-- Reindexing requests by a permutation preserves optimal cost. -/
theorem optimalCost_comp_perm {n : ℕ} (s r : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) :
    optimalCost s (r ∘ τ) = optimalCost s r := by
  obtain ⟨π₁, hπ₁⟩ := exists_optimalMatching s (r ∘ τ)
  obtain ⟨π₂, hπ₂⟩ := exists_optimalMatching s r
  rw [← isOptimalMatching_iff_cost_eq.mp hπ₁, ← isOptimalMatching_iff_cost_eq.mp hπ₂]
  apply le_antisymm
  · calc matchingCost s (r ∘ τ) π₁
        ≤ matchingCost s (r ∘ τ) (π₂ * τ) := hπ₁ _
      _ = matchingCost s r π₂ := matchingCost_comp_perm s r π₂ τ
  · calc matchingCost s r π₂
        ≤ matchingCost s r (π₁ * τ⁻¹) := hπ₂ _
      _ = matchingCost s (r ∘ τ) ((π₁ * τ⁻¹) * τ) := (matchingCost_comp_perm s r (π₁ * τ⁻¹) τ).symm
      _ = matchingCost s (r ∘ τ) π₁ := by simp [mul_assoc]

/-- Difference in matching cost when swapping the servers matched to two distinct requests `i ≠ j`.
-/
theorem matchingCost_swap_sub {n : ℕ} (s r : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i ≠ j) :
    matchingCost s r (π * Equiv.swap i j) - matchingCost s r π =
      (|r i - s (π j)| + |r j - s (π i)|) - (|r i - s (π i)| + |r j - s (π j)|) := by
  unfold matchingCost
  rw [← Finset.sum_sub_distrib]
  have hzero : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ ({i, j} : Finset (Fin n)) →
      |r k - s ((π * Equiv.swap i j) k)| - |r k - s (π k)| = 0 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n))) hzero]
  rw [Finset.sum_pair hij]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-! ### Propositions 1 and 2 (`\label{order}` and `\label{switch}`) -/

/-- First bullet of Proposition 1 (`\label{order}`, `main.tex:75-81`):
if `r i ≤ s (π j) < s (π i)` in an optimal matching `π`, then `r j ≤ s (π j)`. -/
theorem optimal_matching_order_left {n : ℕ} {s r : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    (hπ : IsOptimalMatching s r π) {i j : Fin n}
    (h1 : r i ≤ s (π j)) (h2 : s (π j) < s (π i)) :
    r j ≤ s (π j) := by
  by_contra hlt
  push Not at hlt
  have hij : i ≠ j := by
    intro heq
    subst heq
    exact lt_irrefl _ h2
  have hle : 0 ≤ matchingCost s r (π * Equiv.swap i j) - matchingCost s r π :=
    sub_nonneg.mpr (hπ (π * Equiv.swap i j))
  rw [matchingCost_swap_sub s r π hij] at hle
  have habs1 : |r i - s (π j)| = s (π j) - r i := by
    rw [abs_of_nonpos (by linarith)]; ring
  have habs2 : |r i - s (π i)| = s (π i) - r i := by
    rw [abs_of_nonpos (by linarith)]; ring
  have habs3 : |r j - s (π j)| = r j - s (π j) := abs_of_pos (by linarith)
  rcases le_or_gt (r j) (s (π i)) with hji | hji
  · have habs4 : |r j - s (π i)| = s (π i) - r j := by
      rw [abs_of_nonpos (by linarith)]; ring
    linarith
  · have habs4 : |r j - s (π i)| = r j - s (π i) := abs_of_pos (by linarith)
    linarith

/-- Second bullet of Proposition 1 (`\label{order}`, `main.tex:75-81`):
if `r i ≥ s (π j) > s (π i)` in an optimal matching `π`, then `r j ≥ s (π j)`. -/
theorem optimal_matching_order_right {n : ℕ} {s r : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    (hπ : IsOptimalMatching s r π) {i j : Fin n}
    (h1 : s (π j) ≤ r i) (h2 : s (π i) < s (π j)) :
    s (π j) ≤ r j := by
  by_contra hlt
  push Not at hlt
  have hij : i ≠ j := by
    intro heq
    subst heq
    exact lt_irrefl _ h2
  have hle : 0 ≤ matchingCost s r (π * Equiv.swap i j) - matchingCost s r π :=
    sub_nonneg.mpr (hπ (π * Equiv.swap i j))
  rw [matchingCost_swap_sub s r π hij] at hle
  have habs1 : |r i - s (π j)| = r i - s (π j) := abs_of_nonneg (by linarith)
  have habs2 : |r i - s (π i)| = r i - s (π i) := abs_of_pos (by linarith)
  have habs3 : |r j - s (π j)| = s (π j) - r j := by
    rw [abs_of_nonpos (by linarith)]; ring
  rcases le_or_gt (s (π i)) (r j) with hji | hji
  · have habs4 : |r j - s (π i)| = r j - s (π i) := abs_of_nonneg (by linarith)
    linarith
  · have habs4 : |r j - s (π i)| = s (π i) - r j := by
      rw [abs_of_nonpos (by linarith)]; ring
    linarith

/-- Proposition 1 (`\label{order}`, `main.tex:75-81`): directional order constraint on every
optimal matching on the real line. -/
theorem proposition_order {n : ℕ} {s r : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    (hπ : IsOptimalMatching s r π) :
    (∀ i j, r i ≤ s (π j) → s (π j) < s (π i) → r j ≤ s (π j)) ∧
    (∀ i j, s (π j) ≤ r i → s (π i) < s (π j) → s (π j) ≤ r j) :=
  ⟨fun _ _ h1 h2 ↦ optimal_matching_order_left hπ h1 h2,
   fun _ _ h1 h2 ↦ optimal_matching_order_right hπ h1 h2⟩

/-- Proposition 2 (`\label{switch}`, `main.tex:99-103`): swapping the servers of two requests
preserves optimality whenever both requests lie to the same side of both servers. -/
theorem proposition_switch {n : ℕ} {s r : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    (hπ : IsOptimalMatching s r π) {i j : Fin n}
    (hsep : max (r i) (r j) ≤ min (s (π i)) (s (π j)) ∨
      max (s (π i)) (s (π j)) ≤ min (r i) (r j)) :
    IsOptimalMatching s r (π * Equiv.swap i j) := by
  by_cases hij : i = j
  · subst hij
    have hsw : π * Equiv.swap i i = π := by
      rw [Equiv.swap_self]
      exact mul_one π
    rw [hsw]
    exact hπ
  · have hdiff : matchingCost s r (π * Equiv.swap i j) - matchingCost s r π = 0 := by
      rw [matchingCost_swap_sub s r π hij]
      rcases hsep with hL | hR
      · have h1 : r i ≤ s (π i) := le_trans (le_max_left _ _) (le_trans hL (min_le_left _ _))
        have h2 : r i ≤ s (π j) := le_trans (le_max_left _ _) (le_trans hL (min_le_right _ _))
        have h3 : r j ≤ s (π i) := le_trans (le_max_right _ _) (le_trans hL (min_le_left _ _))
        have h4 : r j ≤ s (π j) := le_trans (le_max_right _ _) (le_trans hL (min_le_right _ _))
        rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr h3),
          abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr h4)]
        ring
      · have h1 : s (π i) ≤ r i := le_trans (le_max_left _ _) (le_trans hR (min_le_left _ _))
        have h2 : s (π j) ≤ r i := le_trans (le_max_right _ _) (le_trans hR (min_le_left _ _))
        have h3 : s (π i) ≤ r j := le_trans (le_max_left _ _) (le_trans hR (min_le_right _ _))
        have h4 : s (π j) ≤ r j := le_trans (le_max_right _ _) (le_trans hR (min_le_right _ _))
        rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr h3),
          abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr h4)]
        ring
    intro σ
    have heq : matchingCost s r (π * Equiv.swap i j) = matchingCost s r π := sub_eq_zero.mp hdiff
    rw [heq]
    exact hπ σ

/-! ### Monotone optimal matchings (`main.tex:181`) -/

/-- Two-point 1D rearrangement inequality for absolute distance. -/
theorem abs_rearrangement_le {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    |x₁ - y₁| + |x₂ - y₂| ≤ |x₁ - y₂| + |x₂ - y₁| := by
  rcases abs_cases (x₁ - y₁) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (x₂ - y₂) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases (x₁ - y₂) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases (x₂ - y₁) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
  linarith

/-- Number of inversions of a permutation of `Fin n`. -/
private def invCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ π p.2 < π p.1).card

/-- Swapping an adjacent inverted pair strictly decreases the inversion count. -/
private theorem invCount_swap_adj_lt {n : ℕ} (π : Equiv.Perm (Fin n))
    (a b : Fin n) (hab : a.1 + 1 = b.1) (hinv : π b < π a) :
    invCount (π * Equiv.swap a b) < invCount π := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap a b
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ π p.2 < π p.1
  let T : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ (π * τ) p.2 < (π * τ) p.1
  let f : Fin n × Fin n → Fin n × Fin n := fun p ↦ (τ p.1, τ p.2)
  have hf_inj : Function.Injective f := fun p q h ↦
    Prod.ext (τ.injective (congrArg Prod.fst h)) (τ.injective (congrArg Prod.snd h))
  have hab_lt : a < b := Fin.mk_lt_mk.mpr (by omega)
  have hsub : T.image f ⊆ S.erase (a, b) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨x, y⟩, hxy, rfl⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    have hneq_ab : (x, y) ≠ (a, b) := by
      intro heq
      have hx : x = a := congrArg Prod.fst heq
      have hy : y = b := congrArg Prod.snd heq
      rw [hx, hy] at hxy
      have h1 : (π * τ) b = π a := by simp [τ]
      have h2 : (π * τ) a = π b := by simp [τ]
      rw [h1, h2] at hxy
      exact lt_asymm hinv hxy.2
    have hneq_ba : (x, y) ≠ (b, a) := by
      intro heq
      have hx : x = b := congrArg Prod.fst heq
      have hy : y = a := congrArg Prod.snd heq
      rw [hx, hy] at hxy
      exact lt_asymm hab_lt hxy.1
    have hlt_img : τ x < τ y := by
      by_cases hxa : x = a
      · have hyb : y ≠ b := fun hy ↦ hneq_ab (Prod.ext hxa hy)
        have hya : y ≠ a := by
          rw [hxa] at hxy
          exact ne_of_gt hxy.1
        have hy_gt_b : b < y := Fin.mk_lt_mk.mpr (by
          have h1 : a.1 < y.1 := by rw [← hxa]; exact hxy.1
          have h2 : y.1 ≠ b.1 := fun h ↦ hyb (Fin.ext h)
          omega)
        rw [hxa, show τ a = b from Equiv.swap_apply_left a b,
          show τ y = y from Equiv.swap_apply_of_ne_of_ne hya hyb]
        exact hy_gt_b
      · by_cases hxb : x = b
        · have hya : y ≠ a := fun hy ↦ hneq_ba (Prod.ext hxb hy)
          have hyb : y ≠ b := by
            rw [hxb] at hxy
            exact ne_of_gt hxy.1
          rw [hxb, show τ b = a from Equiv.swap_apply_right a b,
            show τ y = y from Equiv.swap_apply_of_ne_of_ne hya hyb]
          have hby : b < y := by rw [← hxb]; exact hxy.1
          exact lt_trans hab_lt hby
        · rw [show τ x = x from Equiv.swap_apply_of_ne_of_ne hxa hxb]
          by_cases hya : y = a
          · rw [hya, show τ a = b from Equiv.swap_apply_left a b]
            have hxa' : x < a := by rw [← hya]; exact hxy.1
            exact lt_trans hxa' hab_lt
          · by_cases hyb : y = b
            · rw [hyb, show τ b = a from Equiv.swap_apply_right a b]
              exact Fin.mk_lt_mk.mpr (by
                have h1 : x.1 < b.1 := by rw [← hyb]; exact hxy.1
                have h2 : x.1 ≠ a.1 := fun h ↦ hxa (Fin.ext h)
                omega)
            · rw [show τ y = y from Equiv.swap_apply_of_ne_of_ne hya hyb]
              exact hxy.1
    have hne_pair : (τ x, τ y) ≠ (a, b) := by
      intro heq
      have hx : τ x = a := congrArg Prod.fst heq
      have hy : τ y = b := congrArg Prod.snd heq
      have hx' : x = b := by
        have := congrArg τ hx
        simpa [τ] using this
      have hy' : y = a := by
        have := congrArg τ hy
        simpa [τ] using this
      exact hneq_ba (Prod.ext hx' hy')
    refine Finset.mem_erase.mpr ⟨hne_pair, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hlt_img, hxy.2⟩
  have hab_mem : (a, b) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hab_lt, hinv⟩
  calc invCount (π * τ) = T.card := rfl
    _ = (T.image f).card := (Finset.card_image_of_injective T hf_inj).symm
    _ ≤ (S.erase (a, b)).card := Finset.card_le_card hsub
    _ < S.card := Finset.card_erase_lt_of_mem hab_mem
    _ = invCount π := rfl

/-- If a permutation of `Fin n` is not the identity, it has an adjacent inversion. -/
private theorem exists_adj_inversion {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : π ≠ 1) :
    ∃ a b : Fin n, a.1 + 1 = b.1 ∧ π b < π a := by
  by_contra h
  push Not at h
  have hmono : Monotone π := by
    intro i j hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    change i ≤ j at hij
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      exact le_rfl
    | succ k ih =>
      by_cases hik : i ≤ k
      · exact le_trans (ih (by omega) hik) (h ⟨k, by omega⟩ ⟨k + 1, hj⟩ rfl)
      · have hik' : i = k + 1 := by omega
        subst hik'
        exact le_rfl
  exact hπ ((Equiv.Perm.monotone_iff π).mp hmono)

/-- When both `s` and `r` are monotone, the identity permutation is optimal. -/
theorem isOptimalMatching_one_of_monotone {n : ℕ} {s r : Fin n → ℝ}
    (hs : Monotone s) (hr : Monotone r) :
    IsOptimalMatching s r 1 := by
  intro π
  suffices ∀ m (π : Equiv.Perm (Fin n)), invCount π = m →
      matchingCost s r 1 ≤ matchingCost s r π from this (invCount π) π rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro π hm
    by_cases hπ : π = 1
    · subst hπ
      exact le_rfl
    · obtain ⟨a, b, hab, hinv⟩ := exists_adj_inversion hπ
      have hlt : invCount (π * Equiv.swap a b) < m := by
        rw [← hm]
        exact invCount_swap_adj_lt π a b hab hinv
      have hne : a ≠ b := fun h ↦ by
        have := congrArg Fin.val h
        omega
      have hcost : matchingCost s r (π * Equiv.swap a b) ≤ matchingCost s r π := by
        have hsub := matchingCost_swap_sub s r π hne
        have hra : r a ≤ r b := hr (Fin.mk_le_mk.mpr (by omega))
        have hsb : s (π b) ≤ s (π a) := hs (le_of_lt hinv)
        have hrearr := abs_rearrangement_le hra hsb
        linarith
      exact le_trans (ih _ hlt (π * Equiv.swap a b) rfl) hcost

/-- Canonical order-preserving matching `(Tuple.sort r)⁻¹` assigning the `k`-th smallest request
to the `k`-th server. -/
noncomputable def monotoneMatching {n : ℕ} (r : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  (Tuple.sort r)⁻¹

/-- `monotoneMatching r` strictly preserves strict order on request positions. -/
theorem monotoneMatching_lt_of_lt {n : ℕ} {r : Fin n → ℝ} {i j : Fin n} (hij : r i < r j) :
    monotoneMatching r i < monotoneMatching r j := by
  by_contra hle
  push Not at hle
  have hmono := Tuple.monotone_sort r hle
  simp only [Function.comp_apply, monotoneMatching, Equiv.Perm.inv_def,
    Equiv.apply_symm_apply] at hmono
  exact not_lt_of_ge hmono hij

/-- For monotone servers `s`, `monotoneMatching r` is always an optimal matching. -/
theorem isOptimalMatching_monotoneMatching {n : ℕ} {s r : Fin n → ℝ} (hs : Monotone s) :
    IsOptimalMatching s r (monotoneMatching r) := by
  intro σ
  have h1 := isOptimalMatching_one_of_monotone hs (Tuple.monotone_sort r) (σ * Tuple.sort r)
  have hleft : matchingCost s (r ∘ Tuple.sort r) 1 = matchingCost s r (monotoneMatching r) := by
    have := matchingCost_comp_perm s r (monotoneMatching r) (Tuple.sort r)
    simpa [monotoneMatching] using this
  have hright : matchingCost s (r ∘ Tuple.sort r) (σ * Tuple.sort r) = matchingCost s r σ :=
    matchingCost_comp_perm s r σ (Tuple.sort r)
  linarith

/-- Existence of a monotone optimal matching (`main.tex:181`): for monotone servers `s`, there is
an optimal matching `π` with `π i < π j` whenever `r i < r j`. -/
theorem exists_monotone_optimal_matching {n : ℕ} {s r : Fin n → ℝ} (hs : Monotone s) :
    ∃ π : Equiv.Perm (Fin n), IsOptimalMatching s r π ∧ ∀ i j, r i < r j → π i < π j :=
  ⟨monotoneMatching r, isOptimalMatching_monotoneMatching hs,
   fun _ _ h ↦ monotoneMatching_lt_of_lt h⟩

/-- For monotone servers, the optimal matching cost equals the sorted-pairing sum. -/
theorem optimalCost_eq_sum_sort {n : ℕ} {s r : Fin n → ℝ} (hs : Monotone s) :
    optimalCost s r = ∑ k : Fin n, |r (Tuple.sort r k) - s k| := by
  rw [← isOptimalMatching_iff_cost_eq.mp (isOptimalMatching_monotoneMatching hs)]
  have := matchingCost_comp_perm s r (monotoneMatching r) (Tuple.sort r)
  simp only [monotoneMatching, inv_mul_cancel, matchingCost, Function.comp_apply,
    Equiv.Perm.coe_one, id_eq] at this
  exact this.symm

/-! ### Advice-free and advice-tape online matching models -/

/-- Deterministic online matching algorithm without advice (`main.tex:45-53`).
At step `i`, knowing the server array `s` and requests `r 0, ..., r i`, it selects a server index
in `Fin n`. -/
@[ext]
structure OnlineAlg where
  /-- Decision function at step `i` given servers `s` and the prefix of requests `r 0, ..., r i`. -/
  step : ∀ {n : ℕ} (i : Fin n), (Fin n → ℝ) → (Fin (i.1 + 1) → ℝ) → Fin n

/-- Full sequence of server assignments produced by an advice-free online algorithm `A`. -/
def OnlineAlg.run (A : OnlineAlg) {n : ℕ} (s r : Fin n → ℝ) : Fin n → Fin n :=
  fun i ↦ A.step i s (fun j ↦ r ⟨j.1, by omega⟩)

/-- An advice-free online algorithm is valid if it always assigns each request to a distinct
unmatched server (forming a bijection) on monotone server configurations. -/
def OnlineAlg.Valid (A : OnlineAlg) : Prop :=
  ∀ {n : ℕ} (s r : Fin n → ℝ), Monotone s → Function.Bijective (A.run s r)

/-- Characterization of `OnlineAlg.Valid`. -/
theorem OnlineAlg.valid_iff {A : OnlineAlg} :
    A.Valid ↔ ∀ {n : ℕ} (s r : Fin n → ℝ), Monotone s → Function.Bijective (A.run s r) :=
  Iff.rfl

/-- Characterization of `OnlineAlg.run`. -/
theorem OnlineAlg.run_apply (A : OnlineAlg) {n : ℕ} (s r : Fin n → ℝ) (i : Fin n) :
    A.run s r i = A.step i s (fun j ↦ r ⟨j.1, by omega⟩) := by
  rfl

/-- Matching permutation produced by a valid advice-free online algorithm. -/
noncomputable def OnlineAlg.matching (A : OnlineAlg) (hA : A.Valid) {n : ℕ}
    (s r : Fin n → ℝ) (hs : Monotone s) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (A.run s r) (hA s r hs)

/-- The permutation returned by `A.matching` agrees pointwise with `A.run`. -/
@[simp]
theorem OnlineAlg.matching_apply (A : OnlineAlg) (hA : A.Valid) {n : ℕ}
    (s r : Fin n → ℝ) (hs : Monotone s) (i : Fin n) :
    A.matching hA s r hs i = A.run s r i := by
  rfl

/-- An advice-free online algorithm `A` is `(c, b)`-competitive (weak competitive ratio `c(n)`
with additive constant `b ≥ 0`, `main.tex:52-53`) if it is valid and on every monotone `n`-server
instance `(s, r)` its cost is at most `c n * optimalCost s r + b`. -/
def OnlineAlg.IsCompetitive (A : OnlineAlg) (c : ℕ → ℝ) (b : ℝ) : Prop :=
  ∃ hA : A.Valid, 0 ≤ b ∧ ∀ {n : ℕ} (s r : Fin n → ℝ) (hs : Monotone s),
    matchingCost s r (A.matching hA s r hs) ≤ c n * optimalCost s r + b

/-- Characterization of `OnlineAlg.IsCompetitive`. -/
theorem OnlineAlg.isCompetitive_iff {A : OnlineAlg} {c : ℕ → ℝ} {b : ℝ} :
    A.IsCompetitive c b ↔ ∃ hA : A.Valid, 0 ≤ b ∧ ∀ {n : ℕ} (s r : Fin n → ℝ) (hs : Monotone s),
      matchingCost s r (A.matching hA s r hs) ≤ c n * optimalCost s r + b :=
  Iff.rfl

/-- Any `(c, b)`-competitive online algorithm satisfies `1 ≤ c n` for every `n ≥ 1`. -/
theorem OnlineAlg.IsCompetitive.one_le_ratio {A : OnlineAlg} {c : ℕ → ℝ} {b : ℝ}
    (hcomp : A.IsCompetitive c b) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ c n := by
  obtain ⟨hA, hb, hbound⟩ := hcomp
  by_contra hlt
  push Not at hlt
  have h1 : 0 < 1 - c n := by linarith
  let t : ℝ := (b + 1) / (1 - c n) + 1
  have ht_pos : 0 < t := by
    have : 0 < (b + 1) / (1 - c n) := div_pos (by linarith) h1
    linarith
  let s : Fin n → ℝ := fun _ ↦ 0
  let r : Fin n → ℝ := fun _ ↦ t
  have hs : Monotone s := fun _ _ _ ↦ le_rfl
  have hcost : ∀ π : Equiv.Perm (Fin n), matchingCost s r π = (n : ℝ) * t := by
    intro π
    simp [matchingCost, s, r, abs_of_pos ht_pos]
  have hopt : optimalCost s r = (n : ℝ) * t := by
    obtain ⟨π, hπ⟩ := exists_optimalMatching s r
    rw [← isOptimalMatching_iff_cost_eq.mp hπ, hcost]
  have hle := hbound s r hs
  rw [hcost, hopt] at hle
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul_eq : (1 - c n) * t = b + 1 + (1 - c n) := by
    dsimp [t]
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt h1), mul_one]
  have hmul : b + 1 < (1 - c n) * t := by linarith
  have hmul' : (1 - c n) * t ≤ (1 - c n) * ((n : ℝ) * t) := by
    have : t ≤ (n : ℝ) * t := by nlinarith
    nlinarith
  nlinarith

/-- Contiguous slice `[pos, pos + len)` read from an infinite binary advice tape `φ : ℕ → Bool`. -/
def tapeSlice (φ : ℕ → Bool) (pos len : ℕ) : List Bool :=
  List.ofFn fun j : Fin len ↦ φ (pos + j.1)

/-- Length of a tape slice. -/
@[simp]
theorem tapeSlice_length (φ : ℕ → Bool) (pos len : ℕ) :
    (tapeSlice φ pos len).length = len := by
  simp [tapeSlice]

/-- A tape slice of length `0` is empty. -/
@[simp]
theorem tapeSlice_zero (φ : ℕ → Bool) (pos : ℕ) : tapeSlice φ pos 0 = [] := by
  simp [tapeSlice]

/-- A tape slice of length `1` is the singleton `[φ pos]`. -/
@[simp]
theorem tapeSlice_one (φ : ℕ → Bool) (pos : ℕ) : tapeSlice φ pos 1 = [φ pos] := by
  simp [tapeSlice]

/-- Element lookup in a tape slice. -/
theorem tapeSlice_getElem (φ : ℕ → Bool) (pos len : ℕ) {i : ℕ}
    (hi : i < (tapeSlice φ pos len).length) :
    (tapeSlice φ pos len)[i] = φ (pos + i) := by
  simp [tapeSlice]

/-- Two tape slices at possibly different offsets are equal if their bits match pointwise. -/
theorem tapeSlice_eq_of_shift {φ φ' : ℕ → Bool} {pos pos' len : ℕ}
    (h : ∀ j < len, φ (pos + j) = φ' (pos' + j)) :
    tapeSlice φ pos len = tapeSlice φ' pos' len := by
  unfold tapeSlice
  congr 1
  ext ⟨j, hj⟩
  exact h j hj

/-- Two tapes agreeing on `[pos, pos + len)` have identical slices. -/
theorem tapeSlice_congr {φ φ' : ℕ → Bool} {pos len : ℕ}
    (h : ∀ j < len, φ (pos + j) = φ' (pos + j)) :
    tapeSlice φ pos len = tapeSlice φ' pos len :=
  tapeSlice_eq_of_shift h

/-- Concatenation of adjacent tape slices. -/
theorem tapeSlice_append (φ : ℕ → Bool) (pos a b : ℕ) :
    tapeSlice φ pos a ++ tapeSlice φ (pos + a) b = tapeSlice φ pos (a + b) := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  rw [List.getElem_append]
  split_ifs with hi
  · simp [tapeSlice]
  · simp only [tapeSlice_length] at hi h2
    simp only [tapeSlice, List.getElem_ofFn, List.length_ofFn]
    congr 1
    omega

/-- A shorter prefix slice is a list prefix of a longer slice. -/
theorem tapeSlice_isPrefix_of_le (φ : ℕ → Bool) (pos : ℕ) {a b : ℕ} (hab : a ≤ b) :
    tapeSlice φ pos a <+: tapeSlice φ pos b := by
  refine ⟨tapeSlice φ (pos + a) (b - a), ?_⟩
  rw [tapeSlice_append, Nat.add_sub_cancel' hab]

/-- If `tapeSlice φ 0 a <+: tapeSlice φ' 0 b`, then `φ` and `φ'` agree on all indices `< a`. -/
theorem eq_of_tapeSlice_isPrefix {φ φ' : ℕ → Bool} {a b : ℕ}
    (hpre : tapeSlice φ 0 a <+: tapeSlice φ' 0 b) {j : ℕ} (hj : j < a) :
    φ j = φ' j := by
  obtain ⟨t, ht⟩ := hpre
  have hlen : a + t.length = b := by
    have := congrArg List.length ht
    simpa only [List.length_append, tapeSlice_length] using this
  have hj1 : j < (tapeSlice φ 0 a).length := by simp [hj]
  have hj2 : j < (tapeSlice φ' 0 b).length := by simp; omega
  have hget := congrArg (fun l : List Bool ↦ l[j]?) ht
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hj2,
    List.getElem_append_left hj1] at hget
  simp only [tapeSlice, List.getElem_ofFn, zero_add, Option.some.injEq] at hget
  exact hget

/-- Prefix-free sequential tape-reading semantics: starting at position `pos` on tape `φ`,
`reader` stops at the minimal `len` for which `reader (tapeSlice φ pos len) = some a`. -/
def ReadsFrom {α : Type*} (reader : List Bool → Option α) (φ : ℕ → Bool)
    (pos len : ℕ) (a : α) : Prop :=
  reader (tapeSlice φ pos len) = some a ∧
  ∀ len' < len, reader (tapeSlice φ pos len') = none

/-- Characterization of `ReadsFrom`. -/
theorem readsFrom_iff {α : Type*} {reader : List Bool → Option α} {φ : ℕ → Bool}
    {pos len : ℕ} {a : α} :
    ReadsFrom reader φ pos len a ↔
      reader (tapeSlice φ pos len) = some a ∧
      ∀ len' < len, reader (tapeSlice φ pos len') = none :=
  Iff.rfl

/-- Constructor for `ReadsFrom`. -/
theorem ReadsFrom.mk {α : Type*} {reader : List Bool → Option α} {φ : ℕ → Bool}
    {pos len : ℕ} {a : α}
    (hsome : reader (tapeSlice φ pos len) = some a)
    (hnone : ∀ len' < len, reader (tapeSlice φ pos len') = none) :
    ReadsFrom reader φ pos len a :=
  ⟨hsome, hnone⟩

/-- The reader returns `some a` on the slice of length `len`. -/
theorem ReadsFrom.eq_some {α : Type*} {reader : List Bool → Option α} {φ : ℕ → Bool}
    {pos len : ℕ} {a : α} (h : ReadsFrom reader φ pos len a) :
    reader (tapeSlice φ pos len) = some a :=
  h.1

/-- The reader returns `none` on every strictly shorter slice. -/
theorem ReadsFrom.eq_none {α : Type*} {reader : List Bool → Option α} {φ : ℕ → Bool}
    {pos len : ℕ} {a : α} (h : ReadsFrom reader φ pos len a) {len' : ℕ} (hlt : len' < len) :
    reader (tapeSlice φ pos len') = none :=
  h.2 len' hlt

/-- Sequential tape reading is deterministic in both bit count and returned value. -/
theorem readsFrom_unique {α : Type*} {reader : List Bool → Option α} {φ : ℕ → Bool}
    {pos len₁ len₂ : ℕ} {a₁ a₂ : α}
    (h1 : ReadsFrom reader φ pos len₁ a₁) (h2 : ReadsFrom reader φ pos len₂ a₂) :
    len₁ = len₂ ∧ a₁ = a₂ := by
  rcases lt_trichotomy len₁ len₂ with hlt | rfl | hgt
  · have hnone := h2.2 len₁ hlt
    rw [h1.1] at hnone
    exact nomatch hnone
  · exact ⟨rfl, Option.some.inj (h1.1.symm.trans h2.1)⟩
  · have hnone := h1.2 len₂ hgt
    rw [h2.1] at hnone
    exact nomatch hnone

/-- `ReadsFrom` depends only on the bits read in `[pos, pos + len)`. -/
theorem readsFrom_congr {α : Type*} {reader : List Bool → Option α} {φ φ' : ℕ → Bool}
    {pos len : ℕ} {a : α}
    (h : ∀ j < len, φ (pos + j) = φ' (pos + j)) :
    ReadsFrom reader φ pos len a ↔ ReadsFrom reader φ' pos len a := by
  constructor <;> intro hr
  · refine ⟨?_, fun len' hlt ↦ ?_⟩
    · rw [← tapeSlice_congr h]; exact hr.1
    · rw [← tapeSlice_congr (fun j hj ↦ h j (lt_trans hj hlt))]; exact hr.2 len' hlt
  · refine ⟨?_, fun len' hlt ↦ ?_⟩
    · rw [tapeSlice_congr h]; exact hr.1
    · rw [tapeSlice_congr (fun j hj ↦ h j (lt_trans hj hlt))]; exact hr.2 len' hlt

/-- Deterministic online matching algorithm in the advice-tape model (`main.tex:60-61`).
At step `i`, knowing the servers `s`, requests `r 0, ..., r i`, all previously read advice bits
`pastBits`, and the advice bits `curBits` read so far at step `i`, it returns `none` to read
another advice bit or `some j` to irrevocably match request `r i` to server `s j`. -/
@[ext]
structure OnlineAdviceAlg where
  /-- Step reader at request index `i`. -/
  step : ∀ {n : ℕ} (i : Fin n),
    (Fin n → ℝ) → (Fin (i.1 + 1) → ℝ) → List Bool → List Bool → Option (Fin n)

/-- Execution relation of `alg : OnlineAdviceAlg` on instance `(s, r)` with infinite tape `φ`,
recording cumulative tape-head positions `pos : Fin (n + 1) → ℕ` (`pos (Fin.last n)` is the total
number of advice bits read) and output matching permutation `π : Equiv.Perm (Fin n)`. -/
def OnlineAdviceAlg.HasRun (alg : OnlineAdviceAlg) {n : ℕ} (s r : Fin n → ℝ)
    (φ : ℕ → Bool) (pos : Fin (n + 1) → ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  pos 0 = 0 ∧
  (∀ i : Fin n, pos i.castSucc ≤ pos i.succ) ∧
  ∀ i : Fin n,
    ReadsFrom
      (alg.step i s (fun j ↦ r ⟨j.1, by omega⟩) (tapeSlice φ 0 (pos i.castSucc)))
      φ (pos i.castSucc) (pos i.succ - pos i.castSucc) (π i)

/-- Constructor for `OnlineAdviceAlg.HasRun`. -/
theorem OnlineAdviceAlg.HasRun.mk {alg : OnlineAdviceAlg} {n : ℕ} {s r : Fin n → ℝ}
    {φ : ℕ → Bool} {pos : Fin (n + 1) → ℕ} {π : Equiv.Perm (Fin n)}
    (h0 : pos 0 = 0)
    (hle : ∀ i : Fin n, pos i.castSucc ≤ pos i.succ)
    (hstep : ∀ i : Fin n,
      ReadsFrom
        (alg.step i s (fun j ↦ r ⟨j.1, by omega⟩) (tapeSlice φ 0 (pos i.castSucc)))
        φ (pos i.castSucc) (pos i.succ - pos i.castSucc) (π i)) :
    alg.HasRun s r φ pos π :=
  ⟨h0, hle, hstep⟩

/-- Initial tape head position of a run is `0`. -/
theorem OnlineAdviceAlg.HasRun.pos_zero {alg : OnlineAdviceAlg} {n : ℕ} {s r : Fin n → ℝ}
    {φ : ℕ → Bool} {pos : Fin (n + 1) → ℕ} {π : Equiv.Perm (Fin n)}
    (h : alg.HasRun s r φ pos π) : pos 0 = 0 :=
  h.1

/-- Tape head position is non-decreasing at each step. -/
theorem OnlineAdviceAlg.HasRun.pos_step_le {alg : OnlineAdviceAlg} {n : ℕ} {s r : Fin n → ℝ}
    {φ : ℕ → Bool} {pos : Fin (n + 1) → ℕ} {π : Equiv.Perm (Fin n)}
    (h : alg.HasRun s r φ pos π) (i : Fin n) : pos i.castSucc ≤ pos i.succ :=
  h.2.1 i

/-- Stepwise `ReadsFrom` specification along a run. -/
theorem OnlineAdviceAlg.HasRun.step_readsFrom {alg : OnlineAdviceAlg} {n : ℕ} {s r : Fin n → ℝ}
    {φ : ℕ → Bool} {pos : Fin (n + 1) → ℕ} {π : Equiv.Perm (Fin n)}
    (h : alg.HasRun s r φ pos π) (i : Fin n) :
    ReadsFrom
      (alg.step i s (fun j ↦ r ⟨j.1, by omega⟩) (tapeSlice φ 0 (pos i.castSucc)))
      φ (pos i.castSucc) (pos i.succ - pos i.castSucc) (π i) :=
  h.2.2 i

/-- Monotonicity of cumulative tape-head positions along a run. -/
theorem OnlineAdviceAlg.HasRun.pos_mono {alg : OnlineAdviceAlg} {n : ℕ} {s r : Fin n → ℝ}
    {φ : ℕ → Bool} {pos : Fin (n + 1) → ℕ} {π : Equiv.Perm (Fin n)}
    (hrun : alg.HasRun s r φ pos π) : Monotone pos := by
  intro a b hab
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  change a ≤ b at hab
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact le_rfl
  | succ k ih =>
    by_cases hak : a ≤ k
    · exact le_trans (ih (by omega) hak) (hrun.2.1 ⟨k, by omega⟩)
    · have hak' : a = k + 1 := by omega
      subst hak'
      exact le_rfl

/-- Causality and prefix-consistency of advice-tape executions: if two inputs share the same
servers `s` and agree on the first `m` requests, and the total advice word read on one run is a
prefix of the total advice word read on the other, then both runs have identical tape-head
positions up to step `m` and make identical matching decisions on the first `m` requests. -/
theorem OnlineAdviceAlg.hasRun_agree_on_prefix {alg : OnlineAdviceAlg} {n m : ℕ}
    {s r r' : Fin n → ℝ} {φ φ' : ℕ → Bool}
    {pos pos' : Fin (n + 1) → ℕ} {π π' : Equiv.Perm (Fin n)}
    (hrun : alg.HasRun s r φ pos π) (hrun' : alg.HasRun s r' φ' pos' π')
    (hr : ∀ i : Fin n, i.1 < m → r i = r' i)
    (hpre : tapeSlice φ 0 (pos (Fin.last n)) <+: tapeSlice φ' 0 (pos' (Fin.last n)) ∨
      tapeSlice φ' 0 (pos' (Fin.last n)) <+: tapeSlice φ 0 (pos (Fin.last n))) :
    (∀ i : Fin (n + 1), i.1 ≤ m → pos i = pos' i) ∧
    (∀ i : Fin n, i.1 < m → π i = π' i) := by
  have hbits : ∀ j < min (pos (Fin.last n)) (pos' (Fin.last n)), φ j = φ' j := by
    intro j hj
    rcases hpre with h1 | h2
    · exact eq_of_tapeSlice_isPrefix h1 (lt_of_lt_of_le hj (min_le_left _ _))
    · exact (eq_of_tapeSlice_isPrefix h2 (lt_of_lt_of_le hj (min_le_right _ _))).symm
  have hpos : ∀ t (ht : t ≤ n), t ≤ m → pos ⟨t, by omega⟩ = pos' ⟨t, by omega⟩ := by
    intro t
    induction t with
    | zero =>
      intro _ _
      exact hrun.1.trans hrun'.1.symm
    | succ k ih =>
      intro hkn hkm
      let i : Fin n := ⟨k, by omega⟩
      have hk : pos i.castSucc = pos' i.castSucc := ih (by omega) (by omega)
      have hrf1 := hrun.2.2 i
      have hrf2 := hrun'.2.2 i
      have hreq_eq : (fun j : Fin (i.1 + 1) ↦ r ⟨j.1, by omega⟩) =
          (fun j : Fin (i.1 + 1) ↦ r' ⟨j.1, by omega⟩) := by
        ext j
        exact hr ⟨j.1, by omega⟩ (show j.1 < m by have := j.2; dsimp [i] at this; omega)
      have hpast_le1 : pos i.castSucc ≤ pos (Fin.last n) :=
        hrun.pos_mono (Fin.le_last _)
      have hpast_le2 : pos' i.castSucc ≤ pos' (Fin.last n) :=
        hrun'.pos_mono (Fin.le_last _)
      have hpast_eq : tapeSlice φ 0 (pos i.castSucc) = tapeSlice φ' 0 (pos' i.castSucc) := by
        rw [hk]
        refine tapeSlice_congr fun j hj ↦ ?_
        rw [zero_add]
        exact hbits j (lt_min (by omega) (by omega))
      rw [hreq_eq, hpast_eq, hk] at hrf1
      have hsucc1 : pos i.succ ≤ pos (Fin.last n) := hrun.pos_mono (Fin.le_last _)
      have hsucc2 : pos' i.succ ≤ pos' (Fin.last n) := hrun'.pos_mono (Fin.le_last _)
      have hstep1 : pos i.castSucc ≤ pos i.succ := hrun.2.1 i
      have hstep2 : pos' i.castSucc ≤ pos' i.succ := hrun'.2.1 i
      by_cases hlen : pos i.succ - pos' i.castSucc ≤ pos' i.succ - pos' i.castSucc
      · have hrf1' : ReadsFrom
            (alg.step i s (fun j ↦ r' ⟨j.1, by omega⟩) (tapeSlice φ' 0 (pos' i.castSucc)))
            φ' (pos' i.castSucc) (pos i.succ - pos' i.castSucc) (π i) :=
          (readsFrom_congr (fun j hj ↦ hbits _ (lt_min (by omega) (by omega)))).mp hrf1
        have heq := (readsFrom_unique hrf1' hrf2).1
        change pos i.succ = pos' i.succ
        omega
      · have hrf2' : ReadsFrom
            (alg.step i s (fun j ↦ r' ⟨j.1, by omega⟩) (tapeSlice φ' 0 (pos' i.castSucc)))
            φ (pos' i.castSucc) (pos' i.succ - pos' i.castSucc) (π' i) :=
          (readsFrom_congr (fun j hj ↦ (hbits _ (lt_min (by omega) (by omega))).symm)).mp hrf2
        have heq := (readsFrom_unique hrf1 hrf2').1
        change pos i.succ = pos' i.succ
        omega
  refine ⟨fun ⟨t, ht⟩ htm ↦ hpos t (by omega) htm, fun i him ↦ ?_⟩
  have hk : pos i.castSucc = pos' i.castSucc := hpos i.1 (by omega) (by omega)
  have hks : pos i.succ = pos' i.succ := hpos (i.1 + 1) (by omega) (by omega)
  have hrf1 := hrun.2.2 i
  have hrf2 := hrun'.2.2 i
  have hreq_eq : (fun j : Fin (i.1 + 1) ↦ r ⟨j.1, by omega⟩) =
      (fun j : Fin (i.1 + 1) ↦ r' ⟨j.1, by omega⟩) := by
    ext j
    exact hr ⟨j.1, by omega⟩ (show j.1 < m by have := j.2; omega)
  have hpast_le1 : pos i.castSucc ≤ pos (Fin.last n) := hrun.pos_mono (Fin.le_last _)
  have hpast_le2 : pos' i.castSucc ≤ pos' (Fin.last n) := hrun'.pos_mono (Fin.le_last _)
  have hsucc1 : pos i.succ ≤ pos (Fin.last n) := hrun.pos_mono (Fin.le_last _)
  have hsucc2 : pos' i.succ ≤ pos' (Fin.last n) := hrun'.pos_mono (Fin.le_last _)
  have hstep1 : pos i.castSucc ≤ pos i.succ := hrun.2.1 i
  have hpast_eq : tapeSlice φ 0 (pos i.castSucc) = tapeSlice φ' 0 (pos' i.castSucc) := by
    rw [hk]
    refine tapeSlice_congr fun j hj ↦ ?_
    rw [zero_add]
    exact hbits j (lt_min (by omega) (by omega))
  rw [hreq_eq, hpast_eq, hk, hks] at hrf1
  have hrf1' : ReadsFrom
      (alg.step i s (fun j ↦ r' ⟨j.1, by omega⟩) (tapeSlice φ' 0 (pos' i.castSucc)))
      φ' (pos' i.castSucc) (pos' i.succ - pos' i.castSucc) (π i) :=
    (readsFrom_congr (fun j hj ↦ hbits _ (lt_min (by omega) (by omega)))).mp hrf1
  exact (readsFrom_unique hrf1' hrf2).2

/-- Determinism of `OnlineAdviceAlg.HasRun`: on the same input `(s, r)` and tape `φ`, the head
positions and output matching are uniquely determined. -/
theorem OnlineAdviceAlg.hasRun_unique {alg : OnlineAdviceAlg} {n : ℕ} {s r : Fin n → ℝ}
    {φ : ℕ → Bool} {pos pos' : Fin (n + 1) → ℕ} {π π' : Equiv.Perm (Fin n)}
    (hrun : alg.HasRun s r φ pos π) (hrun' : alg.HasRun s r φ pos' π') :
    pos = pos' ∧ π = π' := by
  have hpre : tapeSlice φ 0 (pos (Fin.last n)) <+: tapeSlice φ 0 (pos' (Fin.last n)) ∨
      tapeSlice φ 0 (pos' (Fin.last n)) <+: tapeSlice φ 0 (pos (Fin.last n)) := by
    rcases le_total (pos (Fin.last n)) (pos' (Fin.last n)) with h | h
    · exact Or.inl (tapeSlice_isPrefix_of_le φ 0 h)
    · exact Or.inr (tapeSlice_isPrefix_of_le φ 0 h)
  have hag := hasRun_agree_on_prefix (m := n) hrun hrun' (fun _ _ ↦ rfl) hpre
  exact ⟨funext fun i ↦ hag.1 i (Nat.le_of_lt_succ i.2), Equiv.ext fun i ↦ hag.2 i i.2⟩

end Papers.arxiv_2408_11161
