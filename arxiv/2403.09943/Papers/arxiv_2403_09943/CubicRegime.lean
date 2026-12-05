module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kada Williams, "The Width of a Ball in a
   Hypercube", arXiv:2403.09943, https://arxiv.org/abs/2403.09943v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09943.LayerCriterion

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cubic Regime for Unique Largest Antichains in Hypercube Balls and Layer Examples

This module formalizes the cubic-regime proof of `BallUniqueLargestAntichain` and the concrete
layer-width computations from Kada Williams, *"The Width of a Ball in a Hypercube"*
(`arXiv:2403.09943v1`), under standard Lean axioms:

1. **Grid-flow chain criterion**: canonical representatives `stdSet p q i j` in $X_{i,j}$ lift
   monotone grid paths to chains in `↥(ball p q r)`, yielding `BallUniqueLargestAntichain` from a
   conserved sublayer flow matching $|X_{i,j}|$ on $h_0$ and strictly exceeding $|X_{i,j}|$ off
   $h_0$.
2. **Small radii (`r = 0, 1`)**: `ballUniqueLargestAntichain_zero` and
   `ballUniqueLargestAntichain_one`.
3. **Shifted peak and cubic surplus**: `shiftedPeakI`, `shiftedPeakJ`, `sublayer_down_surplus`,
   `sublayer_up_surplus`, and `sublayer_diag_split_surplus`.
4. **Headline cubic-regime theorems**: `ballUniqueLargestAntichain_of_cubic_bound`,
   `ballUniqueLargestAntichain_of_cube_le`, `isSpernerPoset_ball_of_cube_le`, and
   `exists_const_ballUniqueLargestAntichain`.
5. **Concrete layer evaluations**: exact height-layer maxima on $B_4[5,8]$ and $B_{10}[9,17]$,
   showing the unique largest layer of $B_{10}[9,17]$ is disjoint from that of $S_{10}[9,17]$.

## Main declarations

- `Papers.arxiv_2403_09943.ballUniqueLargestAntichain_zero`, `ballUniqueLargestAntichain_one`
- `Papers.arxiv_2403_09943.shiftedPeakI`, `shiftedPeakJ`, `sublayer_down_surplus`,
  `sublayer_up_surplus`, `sublayer_diag_split_surplus`
- `Papers.arxiv_2403_09943.ballUniqueLargestAntichain_of_cubic_bound`,
  `ballUniqueLargestAntichain_of_cube_le`, `isSpernerPoset_ball_of_cube_le`,
  `exists_const_ballUniqueLargestAntichain`
- `Papers.arxiv_2403_09943.maxHeightLayerCard_ball_5_8_4`, `maxHeightLayerCard_ball_9_17_10`,
  `antichainWidth_sphere_9_17_10`, `exists_ball_largest_layer_ne_sphere_largest_layer`

## Source correspondence

- `main.tex` (`arXiv:2403.09943v1`): Figure 1 (`main.tex:52-83`:
  `card_heightLayer_ball_5_8_4_four`, `maxHeightLayerCard_ball_5_8_4`); Section 2
  (`main.tex:130-173`, Figure 2: `card_heightLayer_ball_9_17_10_eleven`,
  `card_heightLayer_ball_9_17_10_thirteen`, `maxHeightLayerCard_ball_9_17_10`,
  `antichainWidth_sphere_9_17_10`, `exists_ball_largest_layer_ne_sphere_largest_layer`); Section 3
  Theorem, second part (`main.tex:182`, proof `main.tex:190-195`: `shiftedPeakI`, `shiftedPeakJ`,
  `sublayer_down_surplus`, `sublayer_up_surplus`, `sublayer_diag_split_surplus`,
  `ballUniqueLargestAntichain_of_cubic_bound`, `ballUniqueLargestAntichain_of_cube_le`,
  `exists_const_ballUniqueLargestAntichain`).

## Formalization Notes

When `p = q` and `r` is odd, `swapDual` pairs two distinct maximum-size middle height layers of
$B_r[p,p]$, so uniqueness of the largest antichain requires `p ≠ q ∨ Even r` (see
`README.md#formalization-notes`). When adjacent sphere sublayers tie (`p < q`),
`(shiftedPeakI, shiftedPeakJ)` selects `(i₀ + 1, j₀ - 1)` and splits surplus from
`(i_* - 1, j_* - 1)` to maintain strict weight excess outside $h_0$.
-/

public section

namespace Papers.arxiv_2403_09943

open Finset Order

/-! ### Standard sublayer representatives and nonempty height-layer bounds -/

section StdSetAndFlow

private def stdSet (p q i j : ℕ) : Finset (Fin p ⊕ Fin q) :=
  ((Finset.univ.filter fun a : Fin p ↦ i ≤ a.1).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
    ((Finset.univ.filter fun b : Fin q ↦ b.1 < j).map ⟨Sum.inr, Sum.inr_injective⟩)

private lemma card_filter_fin_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun a : Fin n ↦ a.1 < k).card = k := by
  rw [show (Finset.univ.filter fun a : Fin n ↦ a.1 < k).card = (Finset.range k).card from
    Finset.card_bij (fun a _ ↦ a.1) (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩, Finset.card_range]

private lemma removedCount_stdSet {p q i j : ℕ} (hi : i ≤ p) :
    removedCount p q (stdSet p q i j) = i := by
  rw [removedCount_def, show removedElems p q (stdSet p q i j) =
    Finset.univ.filter fun a : Fin p ↦ a.1 < i by ext a; simp [stdSet]]
  exact card_filter_fin_lt p i hi

private lemma addedCount_stdSet {p q i j : ℕ} (hj : j ≤ q) :
    addedCount p q (stdSet p q i j) = j := by
  rw [addedCount_def, show addedElems p q (stdSet p q i j) =
    Finset.univ.filter fun b : Fin q ↦ b.1 < j by ext b; simp [stdSet]]
  exact card_filter_fin_lt q j hj

private lemma stdSet_mem_sublayer {p q i j : ℕ} (hi : i ≤ p) (hj : j ≤ q) :
    stdSet p q i j ∈ sublayer p q i j :=
  mem_sublayer_iff.mpr ⟨removedCount_stdSet hi, addedCount_stdSet hj⟩

private lemma stdSet_mem_ball {p q r i j : ℕ} (hi : i ≤ p) (hj : j ≤ q) (hij : i + j ≤ r) :
    stdSet p q i j ∈ ball p q r := sublayer_subset_ball hij (stdSet_mem_sublayer hi hj)

private lemma stdSet_subset {p q i₁ j₁ i₂ j₂ : ℕ} (hi : i₂ ≤ i₁) (hj : j₁ ≤ j₂) :
    stdSet p q i₁ j₁ ⊆ stdSet p q i₂ j₂ := by
  rintro (a | b) hx <;> simp only [stdSet, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx ⊢
  · rcases hx with ⟨a', _, heq⟩ | ⟨_, _, heq⟩ <;>
      [exact (by injection heq with h; exact Or.inl ⟨a', by omega, congrArg Sum.inl h⟩); cases heq]
  · rcases hx with ⟨_, _, heq⟩ | ⟨b', _, heq⟩ <;>
      [cases heq; exact (by injection heq with h; exact Or.inr ⟨b', by omega, congrArg Sum.inr h⟩)]

private lemma heightLayer_ball_nonempty_iff {p q r h : ℕ} :
    (heightLayer ↥(ball p q r) h).Nonempty ↔ h ≤ min r p + min r q := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hh ↦ ?_⟩
  · have := mem_heightLayer_ball_iff.mp hx; have := mem_ball_iff.mp x.2
    have : addedCount p q x.1 ≤ min r q := le_min (by omega) (addedCount_le p q x.1); omega
  · rcases le_or_gt h (min r p) with hle | hgt
    · refine ⟨⟨stdSet p q (min r p - h) 0, stdSet_mem_ball (by omega) (Nat.zero_le q) (by omega)⟩,
        mem_heightLayer_ball_iff.mpr ?_⟩
      rw [removedCount_stdSet (by omega), addedCount_stdSet (Nat.zero_le q)]; omega
    · refine ⟨⟨stdSet p q 0 (h - min r p), stdSet_mem_ball (Nat.zero_le p) (by omega) (by omega)⟩,
        mem_heightLayer_ball_iff.mpr ?_⟩
      rw [removedCount_stdSet (Nat.zero_le p), addedCount_stdSet (by omega)]; omega

private def IsValidGrid (p q r i j : ℕ) : Prop := i ≤ p ∧ j ≤ q ∧ i + j ≤ r

private instance instDecidableIsValidGrid (p q r i j : ℕ) : Decidable (IsValidGrid p q r i j) := by
  unfold IsValidGrid; infer_instance

private lemma isValidGrid_iff {p q r i j : ℕ} :
    IsValidGrid p q r i j ↔ (sublayer p q i j).Nonempty ∧ i + j ≤ r := by
  rw [IsValidGrid, sublayer_nonempty_iff, and_assoc]

private def stepGridUp (p q r : ℕ) (v : ℕ × ℕ) : Bool → ℕ × ℕ
  | true => if 1 ≤ v.1 then (v.1 - 1, v.2) else (v.1, v.2 + 1)
  | false => if IsValidGrid p q r v.1 (v.2 + 1) then (v.1, v.2 + 1) else (v.1 - 1, v.2)

private lemma stepGridUp_valid {p q r k : ℕ} {v : ℕ × ℕ} (hv : IsValidGrid p q r v.1 v.2)
    (hh : min r p - v.1 + v.2 = k) (hk : k < min r p + min r q) (b : Bool) :
    IsValidGrid p q r (stepGridUp p q r v b).1 (stepGridUp p q r v b).2 ∧
      min r p - (stepGridUp p q r v b).1 + (stepGridUp p q r v b).2 = k + 1 ∧
      (stepGridUp p q r v b).1 ≤ v.1 ∧ v.2 ≤ (stepGridUp p q r v b).2 := by
  obtain ⟨hip, hjq, hij⟩ := hv; have him : v.1 ≤ min r p := le_min (by omega) hip
  cases b <;> dsimp only [stepGridUp]
  · split_ifs with hval
    · exact ⟨⟨hip, hval.2.1, hval.2.2⟩, by omega, le_rfl, Nat.le_succ _⟩
    · have hi1 : 1 ≤ v.1 := by by_contra h0; exact hval ⟨hip, by omega, by omega⟩
      exact ⟨⟨by omega, hjq, by omega⟩, by omega, Nat.sub_le _ _, le_rfl⟩
  · split_ifs with hi1 <;> [exact ⟨⟨by omega, hjq, by omega⟩, by omega, Nat.sub_le _ _, le_rfl⟩;
      exact ⟨⟨hip, by omega, by omega⟩, by omega, le_rfl, Nat.le_succ _⟩]

private lemma gridFlow_sum_true {p q r d i j : ℕ} {ι : Type*} [Fintype ι]
    {W fL : ℕ → ℕ → ℚ} {γ : ι → ℕ → ℕ × ℕ} {w : ι → ℚ}
    (hW_pos : ∀ u v, IsValidGrid p q r u v → 0 < W u v) (hfL_zero : ∀ v, fL 0 v = 0)
    (hval : ∀ c, IsValidGrid p q r (γ c d).1 (γ c d).2)
    (hsum : ∀ u v, IsValidGrid p q r u v → min r p - u + v = d →
      (∑ c : ι, if γ c d = (u, v) then w c else 0) = W u v) (hht : min r p - i + j = d + 1) :
    (∑ c : ι, if stepGridUp p q r (γ c d) true = (i, j) then
        w c * (fL (γ c d).1 (γ c d).2 / W (γ c d).1 (γ c d).2) else 0) =
      if IsValidGrid p q r (i + 1) j then fL (i + 1) j else 0 := by
  have hcongr : ∀ c : ι, (if stepGridUp p q r (γ c d) true = (i, j) then
        w c * (fL (γ c d).1 (γ c d).2 / W (γ c d).1 (γ c d).2) else 0) =
      if γ c d = (i + 1, j) then w c * (fL (i + 1) j / W (i + 1) j) else 0 := fun c ↦ by
    by_cases h1 : 1 ≤ (γ c d).1
    · simp only [stepGridUp, h1, ↓reduceIte]; split_ifs with heq hγ hγ
      · rw [hγ]
      · exfalso; apply hγ; ext <;>
          [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;> dsimp at this <;> omega
      · exact (heq (by rw [hγ]; simp)).elim
      · rfl
    · have h0 : (γ c d).1 = 0 := by omega
      simp [stepGridUp, h0, hfL_zero, show γ c d ≠ (i + 1, j) from
        fun h ↦ by have := congrArg Prod.fst h; omega]
  rw [Finset.sum_congr rfl fun c _ ↦ hcongr c, show
    (∑ c : ι, if γ c d = (i + 1, j) then w c * (fL (i + 1) j / W (i + 1) j) else 0) =
      (∑ c : ι, if γ c d = (i + 1, j) then w c else 0) * (fL (i + 1) j / W (i + 1) j) by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ ↦ ?_; split_ifs <;> ring]
  split_ifs with hv1
  · have him1 : i + 1 ≤ min r p := le_min (by have := hv1.2.2; omega) hv1.1
    rw [hsum (i + 1) j hv1 (by omega), mul_div_cancel₀ _ (hW_pos (i + 1) j hv1).ne']
  · rw [Finset.sum_eq_zero fun c _ ↦ ?_, zero_mul]
    split_ifs with hγ <;> [exact (hv1 (by have hc := hval c; rwa [hγ] at hc)).elim; rfl]

private lemma gridFlow_sum_false {p q r d i j : ℕ} {ι : Type*} [Fintype ι]
    {W fR : ℕ → ℕ → ℚ} {γ : ι → ℕ → ℕ × ℕ} {w : ι → ℚ}
    (hW_pos : ∀ u v, IsValidGrid p q r u v → 0 < W u v)
    (hfR_invalid : ∀ u v, ¬ IsValidGrid p q r u (v + 1) → fR u v = 0) (hij : IsValidGrid p q r i j)
    (hsum : ∀ u v, IsValidGrid p q r u v → min r p - u + v = d →
      (∑ c : ι, if γ c d = (u, v) then w c else 0) = W u v) (hht : min r p - i + j = d + 1) :
    (∑ c : ι, if stepGridUp p q r (γ c d) false = (i, j) then
        w c * (fR (γ c d).1 (γ c d).2 / W (γ c d).1 (γ c d).2) else 0) =
      if 1 ≤ j then fR i (j - 1) else 0 := by
  have hcongr : ∀ c : ι, (if stepGridUp p q r (γ c d) false = (i, j) then
        w c * (fR (γ c d).1 (γ c d).2 / W (γ c d).1 (γ c d).2) else 0) =
      if 1 ≤ j ∧ γ c d = (i, j - 1) then w c * (fR i (j - 1) / W i (j - 1)) else 0 := fun c ↦ by
    by_cases hvg : IsValidGrid p q r (γ c d).1 ((γ c d).2 + 1)
    · simp only [stepGridUp, hvg, ↓reduceIte]; split_ifs with heq hγ hγ
      · rw [hγ.2]
      · exfalso; apply hγ; refine ⟨by have := congrArg Prod.snd heq; dsimp at this; omega, ?_⟩
        ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
          dsimp at this <;> omega
      · exact (heq (by have := hγ.1; rw [hγ.2]; exact Prod.ext rfl (by omega))).elim
      · rfl
    · have hne : ¬ (1 ≤ j ∧ γ c d = (i, j - 1)) := fun ⟨hj1, h⟩ ↦
        hvg (by rw [h]; dsimp only; rwa [show j - 1 + 1 = j by omega])
      simp [hfR_invalid _ _ hvg, hne]
  rw [Finset.sum_congr rfl fun c _ ↦ hcongr c]; split_ifs with hj1
  · obtain ⟨hip, _, hijr⟩ := hij
    have hv1 : IsValidGrid p q r i (j - 1) := ⟨hip, by omega, by omega⟩
    have him : i ≤ min r p := le_min (by omega) hip
    rw [show (∑ c : ι, if 1 ≤ j ∧ γ c d = (i, j - 1) then
          w c * (fR i (j - 1) / W i (j - 1)) else 0) =
        (∑ c : ι, if γ c d = (i, j - 1) then w c else 0) * (fR i (j - 1) / W i (j - 1)) by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ ↦ ?_; simp [hj1]]
    rw [hsum i (j - 1) hv1 (by omega), mul_div_cancel₀ _ (hW_pos i (j - 1) hv1).ne']
  · exact Finset.sum_eq_zero fun c _ ↦ by simp [hj1]

private lemma exists_gridFlow_chains {p q r : ℕ} (W fL fR : ℕ → ℕ → ℚ)
    (hW_pos : ∀ i j, IsValidGrid p q r i j → 0 < W i j)
    (hfL_nonneg : ∀ i j, IsValidGrid p q r i j → 0 ≤ fL i j)
    (hfR_nonneg : ∀ i j, IsValidGrid p q r i j → 0 ≤ fR i j) (hfL_zero : ∀ j, fL 0 j = 0)
    (hfR_invalid : ∀ i j, ¬ IsValidGrid p q r i (j + 1) → fR i j = 0)
    (hout : ∀ i j, IsValidGrid p q r i j → min r p - i + j < min r p + min r q →
      fL i j + fR i j = W i j)
    (hin : ∀ i j, IsValidGrid p q r i j → 0 < min r p - i + j →
      (if IsValidGrid p q r (i + 1) j then fL (i + 1) j else 0) +
        (if 1 ≤ j then fR i (j - 1) else 0) = W i j) :
    ∀ d ≤ min r p + min r q,
      ∃ (ι : Type) (_ : Fintype ι) (γ : ι → ℕ → ℕ × ℕ) (w : ι → ℚ),
        (∀ c, 0 ≤ w c) ∧
        (∀ c k, k ≤ d → IsValidGrid p q r (γ c k).1 (γ c k).2 ∧
          min r p - (γ c k).1 + (γ c k).2 = k) ∧
        (∀ c k, k < d → (γ c (k + 1)).1 ≤ (γ c k).1 ∧ (γ c k).2 ≤ (γ c (k + 1)).2) ∧
        (∀ k ≤ d, ∀ i j, IsValidGrid p q r i j → min r p - i + j = k →
          (∑ c : ι, if γ c k = (i, j) then w c else 0) = W i j) := by
  intro d hd; induction d with
  | zero =>
    have hv0 : IsValidGrid p q r (min r p) 0 := ⟨min_le_right r p, Nat.zero_le q, by omega⟩
    refine ⟨Unit, inferInstance, fun _ _ ↦ (min r p, 0), fun _ ↦ W (min r p) 0,
      fun _ ↦ (hW_pos _ _ hv0).le, fun _ k hk ↦ ⟨hv0, by simp [show k = 0 by omega]⟩,
      fun _ _ hk ↦ by omega, fun k hk i j ⟨hip, _, hijr⟩ hht ↦ ?_⟩
    have him : i ≤ min r p := le_min (by omega) hip
    obtain ⟨rfl, rfl⟩ : i = min r p ∧ j = 0 := ⟨by omega, by omega⟩; simp
  | succ d ih =>
    obtain ⟨ι, hfin, γ, w, hw, hval, hmono, hsum⟩ := ih (Nat.le_of_succ_le hd)
    let prob (v : ℕ × ℕ) (b : Bool) : ℚ :=
      match b with | true => fL v.1 v.2 / W v.1 v.2 | false => fR v.1 v.2 / W v.1 v.2
    let γ' (p_idx : ι × Bool) (k : ℕ) : ℕ × ℕ :=
      if k ≤ d then γ p_idx.1 k else stepGridUp p q r (γ p_idx.1 d) p_idx.2
    let w' (p_idx : ι × Bool) : ℚ := w p_idx.1 * prob (γ p_idx.1 d) p_idx.2
    refine ⟨ι × Bool, inferInstance, γ', w', fun ⟨c, b⟩ ↦ ?_, fun ⟨c, b⟩ k hk ↦ ?_,
      fun ⟨c, b⟩ k hk ↦ ?_, fun k hk i j hij hht ↦ ?_⟩
    · obtain ⟨hvd, _⟩ := hval c d le_rfl; have hWp := hW_pos _ _ hvd
      cases b <;> exact mul_nonneg (hw c) (div_nonneg (by first | exact hfR_nonneg _ _ hvd |
        exact hfL_nonneg _ _ hvd) hWp.le)
    · dsimp only [γ']; split_ifs with hkd
      · exact hval c k hkd
      · obtain rfl : k = d + 1 := by omega
        obtain ⟨hvd, hhtd⟩ := hval c d le_rfl
        have hst := stepGridUp_valid hvd hhtd (by omega) b; exact ⟨hst.1, hst.2.1⟩
    · dsimp only [γ']; rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
      · split_ifs <;> first | exact hmono c k hlt | omega
      · subst heq; simp only [le_rfl, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]
        obtain ⟨hvd, hhtd⟩ := hval c k le_rfl; exact (stepGridUp_valid hvd hhtd (by omega) b).2.2
    · rcases lt_or_eq_of_le hk with hlt | rfl
      · have hkd : k ≤ d := Nat.le_of_lt_succ hlt
        have hprob_sum : ∀ c : ι, prob (γ c d) true + prob (γ c d) false = 1 := fun c ↦ by
          obtain ⟨hvd, hhtd⟩ := hval c d le_rfl
          dsimp only [prob]; rw [← add_div, hout _ _ hvd (by omega), div_self (hW_pos _ _ hvd).ne']
        rw [Fintype.sum_prod_type, show (∑ c : ι, ∑ b : Bool,
              if γ' (c, b) k = (i, j) then w' (c, b) else 0) =
            ∑ c : ι, if γ c k = (i, j) then w c else 0 by
          refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Fintype.sum_bool]
          simp only [γ', w', hkd, ↓reduceIte]
          split_ifs <;> [rw [← mul_add, hprob_sum c, mul_one]; simp]]
        exact hsum k hkd i j hij hht
      · have hsplit : (∑ p_idx : ι × Bool, if γ' p_idx (d + 1) = (i, j) then w' p_idx else 0) =
            (∑ c : ι, if stepGridUp p q r (γ c d) true = (i, j) then
                w c * (fL (γ c d).1 (γ c d).2 / W (γ c d).1 (γ c d).2) else 0) +
              (∑ c : ι, if stepGridUp p q r (γ c d) false = (i, j) then
                w c * (fR (γ c d).1 (γ c d).2 / W (γ c d).1 (γ c d).2) else 0) := by
          rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Fintype.sum_bool]
          simp only [γ', w', prob, show ¬ (d + 1 ≤ d) by omega, ↓reduceIte]
        rw [hsplit,
          gridFlow_sum_true hW_pos hfL_zero (fun c ↦ (hval c d le_rfl).1) (hsum d le_rfl) hht,
          gridFlow_sum_false hW_pos hfR_invalid hij (hsum d le_rfl) hht]
        exact hin i j hij (by omega)

private theorem ballUniqueLargestAntichain_of_sublayerFlow {p q r h₀ : ℕ}
    (hh₀ : h₀ ≤ min r p + min r q) (W fL fR : ℕ → ℕ → ℚ)
    (hfL_nonneg : ∀ i j, IsValidGrid p q r i j → 0 ≤ fL i j)
    (hfR_nonneg : ∀ i j, IsValidGrid p q r i j → 0 ≤ fR i j) (hfL_zero : ∀ j, fL 0 j = 0)
    (hfR_invalid : ∀ i j, ¬ IsValidGrid p q r i (j + 1) → fR i j = 0)
    (hout : ∀ i j, IsValidGrid p q r i j → min r p - i + j < min r p + min r q →
      fL i j + fR i j = W i j)
    (hin : ∀ i j, IsValidGrid p q r i j → 0 < min r p - i + j →
      (if IsValidGrid p q r (i + 1) j then fL (i + 1) j else 0) +
        (if 1 ≤ j then fR i (j - 1) else 0) = W i j)
    (hW_in : ∀ i j, IsValidGrid p q r i j → min r p + j = h₀ + i → W i j = (sublayer p q i j).card)
    (hW_out : ∀ i j, IsValidGrid p q r i j → min r p + j ≠ h₀ + i →
      ((sublayer p q i j).card : ℚ) < W i j) :
    (heightLayer ↥(ball p q r) h₀).card = maxHeightLayerCard ↥(ball p q r) ∧
      BallUniqueLargestAntichain p q r := by
  let M := min r p + min r q
  have hW_pos : ∀ i j, IsValidGrid p q r i j → 0 < W i j := fun i j hij ↦ by
    have hc : (0 : ℚ) < (sublayer p q i j).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (isValidGrid_iff.mp hij).1)
    by_cases hh : min r p + j = h₀ + i <;>
      [rwa [hW_in i j hij hh]; exact hc.trans (hW_out i j hij hh)]
  obtain ⟨ι, hfin, γ, w, hw, hval, hmono, hsum⟩ := exists_gridFlow_chains W fL fR hW_pos
    hfL_nonneg hfR_nonneg hfL_zero hfR_invalid hout hin M le_rfl
  have hmono_le : ∀ (c : ι) (k₁ k₂ : ℕ), k₁ ≤ k₂ → k₂ ≤ M →
      (γ c k₂).1 ≤ (γ c k₁).1 ∧ (γ c k₁).2 ≤ (γ c k₂).2 := fun c k₁ k₂ hk12 ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk12; induction d with
    | zero => intro _; exact ⟨le_rfl, le_rfl⟩
    | succ d ihd =>
      intro hk2; obtain ⟨hp1, hp2⟩ := ihd (Nat.le_add_right k₁ d) (by omega)
      obtain ⟨hs1, hs2⟩ := hmono c (k₁ + d) (by omega); exact ⟨hs1.trans hp1, hp2.trans hs2⟩
  let nodePt (c : ι) (k : {k : ℕ // k ≤ M}) : ↥(ball p q r) :=
    ⟨stdSet p q (γ c k.1).1 (γ c k.1).2,
      let hv := (hval c k.1 k.2).1; stdSet_mem_ball hv.1 hv.2.1 hv.2.2⟩
  let C (c : ι) : Finset ↥(ball p q r) := (Finset.range (M + 1)).attach.image fun hk ↦
    nodePt c ⟨hk.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk.2)⟩
  have hchain : ∀ c, IsChain (· ≤ ·) (C c : Set ↥(ball p q r)) := fun c x hx y hy _ ↦ by
    obtain ⟨⟨k₁, hk₁⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨⟨k₂, hk₂⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    rcases le_total k₁ k₂ with h12 | h21
    · obtain ⟨hi, hj⟩ := hmono_le c k₁ k₂ h12 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂))
      exact Or.inl (stdSet_subset hi hj)
    · obtain ⟨hi, hj⟩ := hmono_le c k₂ k₁ h21 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁))
      exact Or.inr (stdSet_subset hi hj)
  have hhit : ∀ c h, (heightLayer ↥(ball p q r) h).Nonempty →
      ∃ x ∈ C c, x ∈ heightLayer ↥(ball p q r) h := fun c h hne ↦ by
    have hhM : h ≤ M := heightLayer_ball_nonempty_iff.mp hne
    refine ⟨nodePt c ⟨h, hhM⟩, Finset.mem_image.mpr
      ⟨⟨h, Finset.mem_range.mpr (Nat.lt_succ_of_le hhM)⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    obtain ⟨⟨hip, hjq, hijr⟩, hht⟩ := hval c h hhM
    rw [mem_heightLayer_ball_iff, removedCount_stdSet hip, addedCount_stdSet hjq]
    have him : (γ c h).1 ≤ min r p := le_min (by omega) hip; omega
  have hcw : ∀ i j, IsValidGrid p q r i j → sublayerChainWeight C w i j = W i j := by
    intro i j ⟨hip, hjq, hijr⟩
    have him : i ≤ min r p := le_min (by omega) hip; have hjm : j ≤ min r q := le_min (by omega) hjq
    let k := min r p - i + j; have hkM : k ≤ M := by omega
    rw [sublayerChainWeight_def, ← hsum k hkM i j ⟨hip, hjq, hijr⟩ rfl]
    refine Finset.sum_congr rfl fun c _ ↦ if_ctx_congr ⟨?_, ?_⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
    · rintro ⟨x, hxC, hxS⟩; obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_image.mp hxC
      obtain ⟨⟨hmip, hmjq, _⟩, hhtm⟩ := hval c m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      change stdSet p q (γ c m).1 (γ c m).2 ∈ sublayer p q i j at hxS
      rw [mem_sublayer_iff, removedCount_stdSet hmip, addedCount_stdSet hmjq] at hxS
      obtain rfl : m = k := by omega
      exact Prod.ext hxS.1 hxS.2
    · intro hγ; refine ⟨nodePt c ⟨k, hkM⟩, Finset.mem_image.mpr
        ⟨⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkM)⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
      change stdSet p q (γ c k).1 (γ c k).2 ∈ sublayer p q i j
      rw [hγ]; exact stdSet_mem_sublayer hip hjq
  exact ballUniqueLargestAntichain_of_sublayerChainWeight hchain hw hhit
    (heightLayer_ball_nonempty_iff.mpr hh₀)
    (fun i j hij hne hh ↦ by
      have hvg := isValidGrid_iff.mpr ⟨hne, hij⟩; rw [hcw i j hvg, hW_in i j hvg hh])
    (fun i j hij hne hh ↦ by
      have hvg := isValidGrid_iff.mpr ⟨hne, hij⟩; rw [hcw i j hvg]; exact hW_out i j hvg hh)

end StdSetAndFlow

/-! ### Small-radius base cases (`r = 0` and `r = 1`) -/

section SmallRadius

/-- At radius `0`, `ball p q 0` is a singleton and its single height layer `0` is the unique
largest antichain. -/
theorem ballUniqueLargestAntichain_zero (p q : ℕ) : BallUniqueLargestAntichain p q 0 := by
  let c₀ : Finset (Fin p ⊕ Fin q) := (Finset.univ : Finset (Fin p)).map ⟨Sum.inl, Sum.inl_injective⟩
  have hball : ball p q 0 = {c₀} := ball_zero_eq_singleton p q
  let x₀ : ↥(ball p q 0) := ⟨c₀, hball ▸ Finset.mem_singleton_self c₀⟩
  have huniv : (Finset.univ : Finset ↥(ball p q 0)) = {x₀} := by
    ext ⟨s, hs⟩; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp (hball ▸ hs))
  have hL0 : heightLayer ↥(ball p q 0) 0 = Finset.univ := by
    ext x; obtain rfl : x = x₀ := Finset.mem_singleton.mp (huniv ▸ Finset.mem_univ x)
    simp only [Finset.mem_univ, iff_true, mem_heightLayer_ball_iff]
    have h0 : removedCount p q c₀ + addedCount p q c₀ ≤ 0 := mem_ball_iff.mp x₀.2
    change min 0 p + addedCount p q c₀ = 0 + removedCount p q c₀; omega
  have hcu : Fintype.card ↥(ball p q 0) = 1 := by
    rw [← Finset.card_univ, huniv, Finset.card_singleton]
  have hc0 : (heightLayer ↥(ball p q 0) 0).card = 1 := by rw [hL0, Finset.card_univ, hcu]
  have hmax : maxHeightLayerCard ↥(ball p q 0) = 1 := le_antisymm
    (by obtain ⟨h, _, hc⟩ := exists_heightLayer_card_eq_maxHeightLayerCard ↥(ball p q 0)
        rw [← hc, ← hcu, ← Finset.card_univ]; exact Finset.card_le_univ _)
    (hc0 ▸ card_heightLayer_le_maxHeightLayerCard 0)
  have hw_ge : 1 ≤ antichainWidth ↥(ball p q 0) := hmax ▸ maxHeightLayerCard_le_antichainWidth
  refine (ballUniqueLargestAntichain_def p q 0).mpr ⟨0, by rw [hc0, hmax], fun A _ hAc ↦ ?_⟩
  rw [hL0]; apply Finset.eq_univ_of_card
  have hle_u : A.card ≤ 1 := hcu ▸ Finset.card_le_univ A; rw [hcu]; omega

private lemma ballUniqueLargestAntichain_one_zero_left {q : ℕ} (hq : 2 ≤ q) :
    BallUniqueLargestAntichain 0 q 1 := by
  let fR : ℕ → ℕ → ℚ := fun i j ↦ if IsValidGrid 0 q 1 i (j + 1) then q else 0
  exact (ballUniqueLargestAntichain_of_sublayerFlow (p := 0) (q := q) (r := 1) (h₀ := 1)
    (by omega) (fun _ _ ↦ q) (fun _ _ ↦ 0) fR (fun _ _ _ ↦ le_rfl)
    (fun i j _ ↦ by dsimp only [fR]; split_ifs <;> positivity)
    (fun _ ↦ rfl) (fun i j hinv ↦ by simp [fR, hinv])
    (fun i j ⟨hi0, _, hij1⟩ _ ↦ by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩
      simp [fR, show IsValidGrid 0 q 1 0 1 from ⟨le_rfl, by omega, le_rfl⟩])
    (fun i j ⟨hi0, _, hij1⟩ _ ↦ by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := ⟨by omega, by omega⟩
      simp [fR, show ¬ IsValidGrid 0 q 1 1 1 from fun h ↦ by have := h.1; omega,
        show IsValidGrid 0 q 1 0 1 from ⟨le_rfl, by omega, le_rfl⟩])
    (fun i j ⟨hi0, _, _⟩ _ ↦ by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := ⟨by omega, by omega⟩; simp [card_sublayer])
    (fun i j ⟨hi0, _, _⟩ _ ↦ by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩
      simp only [card_sublayer, Nat.choose_zero_right, mul_one, Nat.cast_one]; exact_mod_cast hq)).2

private lemma ballUniqueLargestAntichain_one_pos_lt {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) :
    BallUniqueLargestAntichain p q 1 := by
  let fL : ℕ → ℕ → ℚ := fun i _ ↦ if 1 ≤ i then q else 0
  let fR : ℕ → ℕ → ℚ := fun i j ↦ if i = 0 ∧ IsValidGrid p q 1 0 (j + 1) then q else 0
  have hmp : min 1 p = 1 := by omega
  have hmq : min 1 q = 1 := by omega
  exact (ballUniqueLargestAntichain_of_sublayerFlow (p := p) (q := q) (r := 1) (h₀ := 2)
    (by omega) (fun _ _ ↦ q) fL fR
    (fun i _ _ ↦ by dsimp only [fL]; split_ifs <;> positivity)
    (fun i j _ ↦ by dsimp only [fR]; split_ifs <;> positivity) (fun _ ↦ by simp [fL])
    (fun i j hinv ↦ by
      dsimp only [fR]; split_ifs with h <;> [exact (hinv (h.1.symm ▸ h.2)).elim; rfl])
    (fun i j ⟨_, _, hij1⟩ _ ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | _
      · obtain rfl : j = 0 := by omega
        simp [fL, fR, show IsValidGrid p q 1 0 1 from ⟨Nat.zero_le p, by omega, le_rfl⟩]
      · obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := ⟨by omega, by omega⟩; simp [fL, fR])
    (fun i j ⟨_, _, hij1⟩ _ ↦ by
      obtain rfl : i = 0 := by omega
      rcases Nat.eq_zero_or_pos j with rfl | _
      · simp [fL, fR, show IsValidGrid p q 1 1 0 from ⟨hp, Nat.zero_le q, le_rfl⟩]
      · obtain rfl : j = 1 := by omega
        simp [fL, fR, show ¬ IsValidGrid p q 1 1 1 from fun h ↦ by have := h.2.2; omega,
          show IsValidGrid p q 1 0 1 from ⟨Nat.zero_le p, by omega, le_rfl⟩])
    (fun i j ⟨_, _, hij1⟩ _ ↦ by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := ⟨by omega, by omega⟩; simp [card_sublayer])
    (fun i j ⟨_, _, hij1⟩ _ ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | _
      · obtain rfl : j = 0 := by omega
        simp only [card_sublayer, Nat.choose_zero_right, mul_one, Nat.cast_one]
        exact_mod_cast lt_of_le_of_lt hp hpq
      · obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := ⟨by omega, by omega⟩
        simp only [card_sublayer, Nat.choose_one_right, Nat.choose_zero_right, mul_one]
        exact_mod_cast hpq)).2

/-- At radius `1` with `2 ≤ p + q` and `p ≠ q`, the unique largest antichain of `ball p q 1` is
its largest height layer. -/
theorem ballUniqueLargestAntichain_one {p q : ℕ} (hr : 2 ≤ p + q) (hne : p ≠ q) :
    BallUniqueLargestAntichain p q 1 := by
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · rcases Nat.eq_zero_or_pos p with rfl | hp <;>
      [exact ballUniqueLargestAntichain_one_zero_left (by omega);
       exact ballUniqueLargestAntichain_one_pos_lt hp hpq]
  · exact (hne rfl).elim
  · rw [ballUniqueLargestAntichain_comm]; rcases Nat.eq_zero_or_pos q with rfl | hq <;>
      [exact ballUniqueLargestAntichain_one_zero_left (by omega);
       exact ballUniqueLargestAntichain_one_pos_lt hq hqp]

end SmallRadius

/-! ### Shifted sphere-peak indices and cubic binomial surplus bounds -/

section ShiftedPeakAndSurplus

/-- Tie-adjusted `removedCount` index on `sphere p q r`: shifts `spherePeakI p q r` up by `1`
when the adjacent sphere sublayer `(spherePeakI + 1, spherePeakJ - 1)` ties in cardinality. -/
def shiftedPeakI (p q r : ℕ) : ℕ :=
  if (q + 1) * (spherePeakI p q r + 1) = (p + 1) * spherePeakJ p q r then spherePeakI p q r + 1
  else spherePeakI p q r

/-- Tie-adjusted `addedCount` index on `sphere p q r`: shifts `spherePeakJ p q r` down by `1`
when the adjacent sphere sublayer `(spherePeakI + 1, spherePeakJ - 1)` ties in cardinality. -/
def shiftedPeakJ (p q r : ℕ) : ℕ :=
  if (q + 1) * (spherePeakI p q r + 1) = (p + 1) * spherePeakJ p q r then spherePeakJ p q r - 1
  else spherePeakJ p q r

/-- Definitional characterization of `shiftedPeakI`. -/
theorem shiftedPeakI_def (p q r : ℕ) : shiftedPeakI p q r =
    if (q + 1) * (spherePeakI p q r + 1) = (p + 1) * spherePeakJ p q r then spherePeakI p q r + 1
    else spherePeakI p q r := by
  unfold shiftedPeakI; rfl

/-- Definitional characterization of `shiftedPeakJ`. -/
theorem shiftedPeakJ_def (p q r : ℕ) : shiftedPeakJ p q r =
    if (q + 1) * (spherePeakI p q r + 1) = (p + 1) * spherePeakJ p q r then spherePeakJ p q r - 1
    else spherePeakJ p q r := by
  unfold shiftedPeakJ; rfl

private lemma spherePeakI_le_spherePeakJ {p q r : ℕ} (hpq : p ≤ q) :
    spherePeakI p q r ≤ spherePeakJ p q r := by
  by_contra hlt; have hsum := spherePeakI_add_spherePeakJ p q r
  have h2j : 2 * (spherePeakJ p q r + 1) ≤ r + 1 := by omega
  have hnot : ¬ (spherePeakJ p q r + 1 ≤ ((q + 1) * (r + 1)) / (p + q + 2)) := by
    rw [← spherePeakJ_def]; omega
  rw [Nat.le_div_iff_mul_le (by omega), not_le] at hnot; nlinarith

private lemma spherePeak_linear_le (p q r : ℕ) :
    (p + 1) * spherePeakJ p q r ≤ (q + 1) * (spherePeakI p q r + 1) := by
  have hsum := spherePeakI_add_spherePeakJ p q r
  have hdiv : spherePeakJ p q r * (p + q + 2) ≤ (q + 1) * (r + 1) :=
    (Nat.le_div_iff_mul_le (by omega)).mp (spherePeakJ_def p q r ▸ le_rfl)
  nlinarith

private lemma spherePeak_linear_lt (p q r : ℕ) :
    (q + 1) * spherePeakI p q r < (p + 1) * (spherePeakJ p q r + 1) := by
  have hsum := spherePeakI_add_spherePeakJ p q r
  have hnot : ¬ (spherePeakJ p q r + 1 ≤ ((q + 1) * (r + 1)) / (p + q + 2)) := by
    rw [← spherePeakJ_def]; omega
  rw [Nat.le_div_iff_mul_le (by omega), not_le] at hnot; nlinarith

private lemma one_le_spherePeakJ {p q r : ℕ} (hpq : p ≤ q) (hr1 : 1 ≤ r) :
    1 ≤ spherePeakJ p q r := by
  have := spherePeakI_le_spherePeakJ hpq (r := r); have := spherePeakI_add_spherePeakJ p q r; omega

/-- When `p ≤ q` and `1 ≤ r`, `shiftedPeakI p q r + shiftedPeakJ p q r = r`. -/
theorem shiftedPeakI_add_shiftedPeakJ {p q r : ℕ} (hpq : p ≤ q) (hr1 : 1 ≤ r) :
    shiftedPeakI p q r + shiftedPeakJ p q r = r := by
  have := one_le_spherePeakJ hpq hr1; have := spherePeakI_add_spherePeakJ p q r
  rw [shiftedPeakI_def, shiftedPeakJ_def]; split_ifs <;> omega

/-- When `p ≤ q`, `1 ≤ r`, and `p < q ∨ Even r`, `shiftedPeakI p q r ≤ shiftedPeakJ p q r`. -/
theorem shiftedPeakI_le_shiftedPeakJ {p q r : ℕ} (hpq : p ≤ q) (hr1 : 1 ≤ r)
    (hpar : p < q ∨ Even r) : shiftedPeakI p q r ≤ shiftedPeakJ p q r := by
  have hle := spherePeakI_le_spherePeakJ hpq (r := r)
  have hj1 := one_le_spherePeakJ hpq hr1; have hsum := spherePeakI_add_spherePeakJ p q r
  rw [shiftedPeakI_def, shiftedPeakJ_def]; split_ifs with htie
  · rcases eq_or_lt_of_le hpq with rfl | hlt
    · have hij : spherePeakI p p r + 1 = spherePeakJ p p r := by nlinarith
      rcases hpar with hlt | ⟨m, hm⟩ <;> omega
    · by_contra hgt; nlinarith [show spherePeakJ p q r ≤ spherePeakI p q r + 1 by omega]
  · exact hle

private lemma two_mul_r_le_q_of_cubic {q r : ℕ} (hr2 : 2 ≤ r)
    (hcub : (2 * r + 1) ^ 3 + 54 ≤ 54 * (q - r + 2)) : 2 * r ≤ q := by
  have : 54 * (r + 1) < (2 * r + 1) ^ 3 + 54 := by nlinarith [sq_nonneg r]
  omega

private lemma choose_lt_of_two_mul_le {n k₁ k₂ : ℕ} (hk : k₁ < k₂) (h2n : 2 * k₂ ≤ n) :
    n.choose k₁ < n.choose k₂ := by
  induction k₂ with
  | zero => omega
  | succ m ih =>
    have hstep : n.choose m < n.choose (m + 1) := Nat.lt_of_mul_lt_mul_right (by
      rw [Nat.choose_succ_right_eq]
      exact (Nat.mul_lt_mul_left (Nat.choose_pos (by omega))).mpr (by omega))
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt <;>
      [exact hstep; exact (ih hlt (by omega)).trans hstep]

private lemma card_sublayer_lt_of_lt_right {p q u v₁ v₂ : ℕ} (hu : u ≤ p) (hv : v₁ < v₂)
    (h2q : 2 * v₂ ≤ q) : (sublayer p q u v₁).card < (sublayer p q u v₂).card := by
  rw [card_sublayer, card_sublayer]
  exact (Nat.mul_lt_mul_left (Nat.choose_pos hu)).mpr (choose_lt_of_two_mul_le hv h2q)

private lemma card_sublayer_lt_of_lt_left {p q u₁ u₂ v : ℕ} (hu : u₁ < u₂) (h2p : 2 * u₂ ≤ p)
    (hv : v ≤ q) : (sublayer p q u₁ v).card < (sublayer p q u₂ v).card := by
  rw [card_sublayer, card_sublayer]
  exact (Nat.mul_lt_mul_right (Nat.choose_pos hv)).mpr (choose_lt_of_two_mul_le hu h2p)

/-- Under the cubic lower bound with `p ≤ q`, `2 ≤ r`, and `2 * r ≤ p + q`,
`2 * shiftedPeakI p q r ≤ p`. -/
theorem two_mul_shiftedPeakI_le {p q r : ℕ} (hpq : p ≤ q) (hr2 : 2 ≤ r) (hr : 2 * r ≤ p + q)
    (hcub : (2 * r + 1) ^ 3 + 54 ≤ 54 * (q - r + 2)) : 2 * shiftedPeakI p q r ≤ p := by
  have hsum := spherePeakI_add_spherePeakJ p q r; have hlin_lt := spherePeak_linear_lt p q r
  rw [shiftedPeakI_def]; split_ifs with htie
  · have hmul : 2 * (spherePeakI p q r + 1) * (p + q + 2) = 2 * (p + 1) * (r + 1) := by nlinarith
    rcases lt_or_eq_of_le (show 2 * (spherePeakI p q r + 1) ≤ p + 1 by nlinarith) with hlt | heq
    · omega
    · exfalso; have hq_eq : q + 1 = 2 * spherePeakJ p q r := by nlinarith
      nlinarith [sq_nonneg r, hcub.trans (show 54 * (q - r + 2) ≤ 54 * (r + 1) by omega)]
  · have hmul : 2 * spherePeakI p q r * (p + q + 2) < 2 * (p + 1) * (r + 1) := by nlinarith
    have : 2 * spherePeakI p q r < p + 1 := by nlinarith
    omega

/-- The shifted peak sublayer `(shiftedPeakI p q r, shiftedPeakJ p q r)` achieves the same
maximum sphere sublayer cardinality as `(spherePeakI p q r, spherePeakJ p q r)`. -/
theorem card_sublayer_shiftedPeak_eq {p q r : ℕ} (hpq : p ≤ q) (hr1 : 1 ≤ r) (hr : r ≤ p + q)
    (hrq : r ≤ q) : (sublayer p q (shiftedPeakI p q r) (shiftedPeakJ p q r)).card =
      (sublayer p q (spherePeakI p q r) (spherePeakJ p q r)).card := by
  rw [shiftedPeakI_def, shiftedPeakJ_def]; split_ifs with htie
  · have hj1 := one_le_spherePeakJ hpq hr1; have hip := spherePeakI_le_p p q r hr
    have hjq : spherePeakJ p q r ≤ q := (spherePeakJ_le_r p q r).trans hrq
    refine le_antisymm ((card_sublayer_le_adj_iff p q _ _ hip hj1 hjq).mpr htie.symm.le) ?_
    by_contra hgt; push Not at hgt
    have := (card_sublayer_lt_adj_iff p q _ _ hip hj1 hjq).mp hgt; omega
  · rfl

/-- Strict linear inequality `(p + 1) * b < (q + 1) * (a + 1)` for all `a ≥ shiftedPeakI p q r`
and `b ≤ shiftedPeakJ p q r`. -/
theorem shiftedPeak_down_linear_lt {p q r a b : ℕ} (ha : shiftedPeakI p q r ≤ a)
    (hb : b ≤ shiftedPeakJ p q r) : (p + 1) * b < (q + 1) * (a + 1) := by
  have hle := spherePeak_linear_le p q r
  rw [shiftedPeakI_def] at ha; rw [shiftedPeakJ_def] at hb; split_ifs at ha hb with htie
  · have : 1 ≤ spherePeakJ p q r := by nlinarith
    nlinarith [show b + 1 ≤ spherePeakJ p q r by omega]
  · nlinarith [lt_of_le_of_ne hle (Ne.symm htie)]

/-- Uniform linear gap `(q + 1) * a + q + 1 ≤ (p + 1) * (b + 1)` for all `a < shiftedPeakI p q r`
and `shiftedPeakJ p q r ≤ b` (when `p ≤ q` and `1 ≤ r`). -/
theorem shiftedPeak_up_linear_le {p q r a b : ℕ} (hpq : p ≤ q) (hr1 : 1 ≤ r)
    (ha : a < shiftedPeakI p q r) (hb : shiftedPeakJ p q r ≤ b) :
    (q + 1) * a + q + 1 ≤ (p + 1) * (b + 1) := by
  have hj1 := one_le_spherePeakJ hpq hr1; have hlt := spherePeak_linear_lt p q r
  rw [shiftedPeakI_def] at ha; rw [shiftedPeakJ_def] at hb; split_ifs at ha hb with htie
  · nlinarith [show a ≤ spherePeakI p q r by omega, show spherePeakJ p q r ≤ b + 1 by omega]
  · nlinarith [show a + 1 ≤ spherePeakI p q r by omega]

private lemma four_mul_le_sq_add (u v : ℕ) : 4 * u * v ≤ (u + v) ^ 2 := by
  have hZ : 4 * (u : ℤ) * v ≤ ((u : ℤ) + v) ^ 2 := by nlinarith [sq_nonneg ((u : ℤ) - v)]
  exact_mod_cast hZ

private lemma am_gm_cube_nat (x y z : ℕ) : 27 * x * y * z ≤ (x + y + z) ^ 3 := by
  rcases Nat.eq_zero_or_pos (x + y + z) with h0 | hpos
  · simp [show x = 0 by omega]
  · have h1 : 4 * (3 * x) * (3 * y) ≤ (3 * x + 3 * y) ^ 2 := by
      simpa [mul_assoc] using four_mul_le_sq_add (3 * x) (3 * y)
    have h2 : 4 * (3 * z) * (x + y + z) ≤ (x + y + 4 * z) ^ 2 := by
      simpa [show 3 * z + (x + y + z) = x + y + 4 * z by ring] using
        four_mul_le_sq_add (3 * z) (x + y + z)
    have h3 : 4 * (3 * x + 3 * y) * (x + y + 4 * z) ≤ (4 * (x + y + z)) ^ 2 := by
      simpa [show 3 * x + 3 * y + (x + y + 4 * z) = 4 * (x + y + z) by ring] using
        four_mul_le_sq_add (3 * x + 3 * y) (x + y + 4 * z)
    have h12 : 16 * (27 * x * y * z * (x + y + z)) ≤ ((3 * x + 3 * y) * (x + y + 4 * z)) ^ 2 := by
      calc 16 * (27 * x * y * z * (x + y + z))
          = (4 * (3 * x) * (3 * y)) * (4 * (3 * z) * (x + y + z)) := by ring
        _ ≤ (3 * x + 3 * y) ^ 2 * (x + y + 4 * z) ^ 2 := Nat.mul_le_mul h1 h2
        _ = ((3 * x + 3 * y) * (x + y + 4 * z)) ^ 2 := by ring
    have hsq := Nat.pow_le_pow_left h3 2
    exact Nat.le_of_mul_le_mul_left
      (show 256 * (x + y + z) * (27 * x * y * z) ≤ 256 * (x + y + z) * (x + y + z) ^ 3 by nlinarith)
      (by positivity)

private lemma choose_mul_two_step (n k : ℕ) (hk : 2 ≤ k) (_hkn : k ≤ n) :
    n.choose k * (k * (k - 1)) = n.choose (k - 2) * ((n - k + 2) * (n - k + 1)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show t + 2 - 1 = t + 1 by omega, show t + 2 - 2 = t by omega,
    show n - (t + 2) + 2 = n - t by omega, show n - (t + 2) + 1 = n - (t + 1) by omega]
  calc n.choose (t + 2) * ((t + 2) * (t + 1))
      = (n.choose (t + 1 + 1) * (t + 1 + 1)) * (t + 1) := by ring_nf
    _ = (n.choose (t + 1) * (t + 1)) * (n - (t + 1)) := by rw [Nat.choose_succ_right_eq]; ring
    _ = n.choose t * ((n - t) * (n - (t + 1))) := by rw [Nat.choose_succ_right_eq]; ring

private lemma choose_mul_one_step (n k : ℕ) (hk : 1 ≤ k) (_hkn : k ≤ n) :
    n.choose k * k = n.choose (k - 1) * (n - k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, show n - (m + 1) + 1 = n - m by omega]; exact Nat.choose_succ_right_eq n m

/-- **Downward cubic binomial surplus bound**: for `shiftedPeakI p q r ≤ a < p`,
`2 ≤ b ≤ shiftedPeakJ p q r`, and `a + b ≤ r`, sublayer `sublayer p q a b` strictly exceeds the
combined cardinalities of `sublayer p q (a + 1) (b - 1)` and `sublayer p q a (b - 2)`. -/
theorem sublayer_down_surplus {p q r a b : ℕ} (hr2 : 2 ≤ r)
    (hcub : (2 * r + 1) ^ 3 + 54 ≤ 54 * (q - r + 2)) (ha : shiftedPeakI p q r ≤ a) (hap : a < p)
    (hb2 : 2 ≤ b) (hb : b ≤ shiftedPeakJ p q r) (hab : a + b ≤ r) :
    (sublayer p q (a + 1) (b - 1)).card + (sublayer p q a (b - 2)).card + 1 ≤
      (sublayer p q a b).card := by
  have h2r := two_mul_r_le_q_of_cubic hr2 hcub; let M := p.choose a * q.choose (b - 2)
  have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hXab : (sublayer p q a b).card * ((a + 1) * b * (b - 1)) =
      M * ((a + 1) * (q - b + 2) * (q - b + 1)) := by
    rw [card_sublayer, show p.choose a * q.choose b * ((a + 1) * b * (b - 1)) =
      p.choose a * (q.choose b * (b * (b - 1))) * (a + 1) by ring,
      choose_mul_two_step q b hb2 (by omega)]; dsimp [M]; ring
  have hXadj : (sublayer p q (a + 1) (b - 1)).card * ((a + 1) * b * (b - 1)) =
      M * (b * (p - a) * (q - b + 2)) := by
    have hpa := choose_mul_one_step p (a + 1) (by omega) hap
    rw [Nat.add_sub_cancel, show p - (a + 1) + 1 = p - a by omega] at hpa
    have hqb := choose_mul_one_step q (b - 1) (by omega) (by omega)
    rw [show b - 1 - 1 = b - 2 by omega, show q - (b - 1) + 1 = q - b + 2 by omega] at hqb
    rw [card_sublayer, show p.choose (a + 1) * q.choose (b - 1) * ((a + 1) * b * (b - 1)) =
      (p.choose (a + 1) * (a + 1)) * (q.choose (b - 1) * (b - 1)) * b by ring, hpa, hqb]
    dsimp [M]; ring
  have hX2 : (sublayer p q a (b - 2)).card * ((a + 1) * b * (b - 1)) =
      M * ((a + 1) * b * (b - 1)) := by rw [card_sublayer]
  have hlin := shiftedPeak_down_linear_lt ha hb
  have hamgm : 54 * ((a + 1) * b * (b - 1)) ≤ (2 * r + 1) ^ 3 := by
    nlinarith [am_gm_cube_nat (2 * (a + 1)) b (b - 1),
      Nat.pow_le_pow_left (show 2 * (a + 1) + b + (b - 1) ≤ 2 * r + 1 by omega) 3]
  have hdom : (a + 1) * b * (b - 1) + 1 ≤ q - b + 2 := by omega
  have hstep_lin : b * (p - a) + 1 ≤ (a + 1) * (q - b + 1) := by
    have h1 : b * (p - a) + (a + 1) * b = (p + 1) * b := by
      rw [mul_comm b (p - a), ← add_mul, show p - a + (a + 1) = p + 1 by omega]
    have h2 : (a + 1) * (q - b + 1) + (a + 1) * b = (q + 1) * (a + 1) := by
      rw [← mul_add, show q - b + 1 + b = q + 1 by omega, mul_comm]
    omega
  refine Nat.lt_of_mul_lt_mul_right (a := (a + 1) * b * (b - 1)) ?_
  rw [add_mul, hXadj, hX2, hXab, ← mul_add]; exact (Nat.mul_lt_mul_left hM_pos).mpr (by nlinarith)

/-- **Upward cubic binomial surplus bound**: for `2 ≤ a < shiftedPeakI p q r`,
`shiftedPeakJ p q r ≤ b`, and `a + b ≤ r`, sublayer `sublayer p q a b` strictly exceeds the
combined cardinalities of `sublayer p q (a - 1) (b + 1)` and `sublayer p q (a - 2) b`. -/
theorem sublayer_up_surplus {p q r a b : ℕ} (hpq : p ≤ q) (hr2 : 2 ≤ r) (hr : 2 * r ≤ p + q)
    (hcub : (2 * r + 1) ^ 3 + 54 ≤ 54 * (q - r + 2)) (ha2 : 2 ≤ a) (ha : a < shiftedPeakI p q r)
    (hb : shiftedPeakJ p q r ≤ b) (hab : a + b ≤ r) :
    (sublayer p q (a - 1) (b + 1)).card + (sublayer p q (a - 2) b).card + 1 ≤
      (sublayer p q a b).card := by
  have h2r := two_mul_r_le_q_of_cubic hr2 hcub; have h2i := two_mul_shiftedPeakI_le hpq hr2 hr hcub
  have hap : a < p := by omega
  have hbq : b < q := by omega
  let M := p.choose (a - 2) * q.choose b
  have hM_pos : 1 ≤ M :=
    Nat.mul_pos (Nat.choose_pos (show a - 2 ≤ p by omega)) (Nat.choose_pos hbq.le)
  have hXab : (sublayer p q a b).card * ((b + 1) * a * (a - 1)) =
      M * ((b + 1) * (p - a + 2) * (p - a + 1)) := by
    rw [card_sublayer, show p.choose a * q.choose b * ((b + 1) * a * (a - 1)) =
      (p.choose a * (a * (a - 1))) * q.choose b * (b + 1) by ring,
      choose_mul_two_step p a ha2 hap.le]; dsimp [M]; ring
  have hXadj : (sublayer p q (a - 1) (b + 1)).card * ((b + 1) * a * (a - 1)) =
      M * (a * (p - a + 2) * (q - b)) := by
    have hpa := choose_mul_one_step p (a - 1) (by omega) (by omega)
    rw [show a - 1 - 1 = a - 2 by omega, show p - (a - 1) + 1 = p - a + 2 by omega] at hpa
    have hqb := choose_mul_one_step q (b + 1) (by omega) hbq
    rw [Nat.add_sub_cancel, show q - (b + 1) + 1 = q - b by omega] at hqb
    rw [card_sublayer, show p.choose (a - 1) * q.choose (b + 1) * ((b + 1) * a * (a - 1)) =
      (p.choose (a - 1) * (a - 1)) * (q.choose (b + 1) * (b + 1)) * a by ring, hpa, hqb]
    dsimp [M]; ring
  have hX2 : (sublayer p q (a - 2) b).card * ((b + 1) * a * (a - 1)) =
      M * ((b + 1) * a * (a - 1)) := by rw [card_sublayer]
  have hlin := shiftedPeak_up_linear_le hpq (by omega) ha hb
  have hamgm : 54 * ((b + 1) * a * (a - 1)) ≤ (2 * r + 1) ^ 3 := by
    nlinarith [am_gm_cube_nat (2 * (b + 1)) a (a - 1),
      Nat.pow_le_pow_left (show 2 * (b + 1) + a + (a - 1) ≤ 2 * r + 1 by omega) 3]
  have hdom : (b + 1) * a * (a - 1) + 1 ≤ q + 1 := by omega
  have hstep_lin : a * (q - b) + (q + 1) ≤ (b + 1) * (p - a + 1) := by
    have h1 : a * (q - b) + a * (b + 1) = (q + 1) * a := by
      rw [← mul_add, show q - b + (b + 1) = q + 1 by omega, mul_comm]
    have h2 : (b + 1) * (p - a + 1) + a * (b + 1) = (p + 1) * (b + 1) := by
      rw [mul_comm (b + 1), ← add_mul, show p - a + 1 + a = p + 1 by omega]
    omega
  refine Nat.lt_of_mul_lt_mul_right (a := (b + 1) * a * (a - 1)) ?_
  rw [add_mul, hXadj, hX2, hXab, ← mul_add]; exact (Nat.mul_lt_mul_left hM_pos).mpr (by nlinarith)

/-- **Diagonal split surplus bound on layer `h₀`**: when `2 ≤ shiftedPeakI p q r`, the diagonal
neighbor `sublayer p q (shiftedPeakI - 1) (shiftedPeakJ - 1)` strictly exceeds the combined
cardinalities of `sublayer p q (shiftedPeakI - 2) shiftedPeakJ` and
`sublayer p q (shiftedPeakI - 2) (shiftedPeakJ - 1)`. -/
theorem sublayer_diag_split_surplus {p q r : ℕ} (hpq : p ≤ q) (hr2 : 2 ≤ r)
    (hr : 2 * r ≤ p + q) (hpar : p < q ∨ Even r)
    (hcub : (2 * r + 1) ^ 3 + 54 ≤ 54 * (q - r + 2)) (hi2 : 2 ≤ shiftedPeakI p q r) :
    (sublayer p q (shiftedPeakI p q r - 2) (shiftedPeakJ p q r)).card +
      (sublayer p q (shiftedPeakI p q r - 2) (shiftedPeakJ p q r - 1)).card + 1 ≤
      (sublayer p q (shiftedPeakI p q r - 1) (shiftedPeakJ p q r - 1)).card := by
  let a := shiftedPeakI p q r; let b := shiftedPeakJ p q r
  have hab_eq : a + b = r := shiftedPeakI_add_shiftedPeakJ hpq (by omega)
  have hab_le : a ≤ b := shiftedPeakI_le_shiftedPeakJ hpq (by omega) hpar
  have h2a : 2 * a ≤ p := two_mul_shiftedPeakI_le hpq hr2 hr hcub
  have h2r := two_mul_r_le_q_of_cubic hr2 hcub
  have hlin_ab : (q + 1) * a ≤ (p + 1) * (b + 1) := by
    have hlt := spherePeak_linear_lt p q r
    dsimp only [a, b]; rw [shiftedPeakI_def, shiftedPeakJ_def]; split_ifs with htie
    · have hj1 := one_le_spherePeakJ (r := r) hpq (by omega)
      rw [show spherePeakJ p q r - 1 + 1 = spherePeakJ p q r by omega]; exact htie.le
    · nlinarith
  let M := p.choose (a - 2) * q.choose (b - 1)
  have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.choose_pos (show a - 2 ≤ p by omega))
    (Nat.choose_pos (show b - 1 ≤ q by omega))
  have hXdiag : (sublayer p q (a - 1) (b - 1)).card * ((a - 1) * b) = M * ((p - a + 2) * b) := by
    have hpa := choose_mul_one_step p (a - 1) (by omega) (by omega)
    rw [show a - 1 - 1 = a - 2 by omega, show p - (a - 1) + 1 = p - a + 2 by omega] at hpa
    rw [card_sublayer, show p.choose (a - 1) * q.choose (b - 1) * ((a - 1) * b) =
      (p.choose (a - 1) * (a - 1)) * q.choose (b - 1) * b by ring, hpa]; dsimp [M]; ring
  have hXup : (sublayer p q (a - 2) b).card * ((a - 1) * b) = M * ((q - b + 1) * (a - 1)) := by
    rw [card_sublayer, show p.choose (a - 2) * q.choose b * ((a - 1) * b) =
      p.choose (a - 2) * (q.choose b * b) * (a - 1) by ring,
      choose_mul_one_step q b (by omega) (by omega)]; dsimp [M]; ring
  have hXlf : (sublayer p q (a - 2) (b - 1)).card * ((a - 1) * b) = M * ((a - 1) * b) := by
    rw [card_sublayer]
  have hamgm : 54 * ((b + 1) * b * (a - 1)) ≤ (2 * r + 1) ^ 3 := by
    nlinarith [am_gm_cube_nat (b + 1) b (2 * (a - 1)),
      Nat.pow_le_pow_left (show (b + 1) + b + 2 * (a - 1) ≤ 2 * r + 1 by omega) 3]
  have hdom : (b + 1) * b * (a - 1) + 1 ≤ q + 1 := by omega
  have hinner : (q - b + 1) * (a - 1) + (a - 1) * b < (p - a + 2) * b := by
    rw [mul_comm (a - 1) b, ← add_mul, show q - b + 1 + b = q + 1 by omega]
    suffices hmul : a * (b + 1) * ((q + 1) * (a - 1)) < a * (b + 1) * ((p - a + 2) * b) from
      Nat.lt_of_mul_lt_mul_left hmul
    have h1 : a * (b + 1) * ((q + 1) * (a - 1)) ≤ (p + 1) * (b + 1) * ((b + 1) * (a - 1)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        Nat.mul_le_mul_right ((b + 1) * (a - 1)) hlin_ab
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show u ≤ b by omega)
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show a ≤ p + 2 by omega)
    have h2 : (p + 1) * (b + 1) * ((b + 1) * (a - 1)) + (p + 1) * (b + 1) * (b - a + 1) =
        a * (b + 1) * ((p - a + 2) * b) + a * ((b + 1) * b * (a - 1)) := by
      rw [show b - a + 1 = k by omega, show p - a + 2 = v by omega, show a - 1 = u by omega,
        show p + 1 = u + v by omega, hk, hu]; ring
    have hlt1 : a * ((b + 1) * b * (a - 1)) < (q + 1) * a := by
      simpa [mul_comm] using (Nat.mul_lt_mul_left (show 0 < a by omega)).mpr hdom
    have hle2 : (q + 1) * a ≤ (p + 1) * (b + 1) * (b - a + 1) :=
      hlin_ab.trans (Nat.le_mul_of_pos_right _ (by omega))
    omega
  refine Nat.lt_of_mul_lt_mul_right (a := (a - 1) * b) ?_
  rw [add_mul, hXup, hXlf, hXdiag, ← mul_add]; exact (Nat.mul_lt_mul_left hM_pos).mpr hinner

end ShiftedPeakAndSurplus

/-! ### Explicit cubic-regime sublayer flow and headline theorems -/

section CubicRegimeFlow

local notation "pkI" => shiftedPeakI
local notation "pkJ" => shiftedPeakJ
local notation "sC(" p ", " q ", " i ", " j ")" => (Finset.card (sublayer p q i j) : ℚ)

private def cubicDnStep (p q r : ℕ) (W : ℕ → ℕ → ℚ) (i j : ℕ) : ℚ × ℚ :=
  if IsValidGrid p q r (i + 1) j then
    if 1 ≤ j then
      if i < pkI p q r then (W i j, 0)
      else if (r - (i + j)) % 2 = 1 then
        let cJ := sC(p, q, i, j - 1); let cI := sC(p, q, i + 1, j)
        (cJ + (W i j - cI - cJ) / 2, cI + (W i j - cI - cJ) / 2)
      else (W i j, 0)
    else (0, W i j)
  else (W i j, 0)

private def cubicDnW (p q r : ℕ) : ℕ → ℕ → ℕ → ℚ
  | 0, i, j => sC(p, q, i, j)
  | d + 1, i, j =>
      (if IsValidGrid p q r i (j + 1) then (cubicDnStep p q r (cubicDnW p q r d) i (j + 1)).1
       else 0) + (if 1 ≤ i then (cubicDnStep p q r (cubicDnW p q r d) (i - 1) j).2 else 0)

private lemma cubicDnStep_add (p q r : ℕ) (W : ℕ → ℕ → ℚ) (i j : ℕ) :
    (cubicDnStep p q r W i j).1 + (cubicDnStep p q r W i j).2 = W i j := by
  dsimp only [cubicDnStep]; split_ifs <;> ring

private lemma shiftedPeak_bounds {p q r : ℕ} (hpq : p ≤ q) (hr2 : 2 ≤ r) (hr : 2 * r ≤ p + q)
    (hpar : p < q ∨ Even r) (hcub : (2 * r + 1) ^ 3 + 54 ≤ 54 * (q - r + 2)) :
    2 * r ≤ q ∧ pkI p q r + pkJ p q r = r ∧ pkI p q r ≤ pkJ p q r ∧ 2 * pkI p q r ≤ p ∧
      pkI p q r ≤ min r p := by
  have h2r := two_mul_r_le_q_of_cubic hr2 hcub
  have hsum := shiftedPeakI_add_shiftedPeakJ (r := r) hpq (by omega)
  have hle := shiftedPeakI_le_shiftedPeakJ (r := r) hpq (by omega) hpar
  have h2i := two_mul_shiftedPeakI_le hpq hr2 hr hcub
  exact ⟨h2r, hsum, hle, h2i, le_min (by omega) (by omega)⟩

private lemma cubicDnStep_fst_pass {p q r i j : ℕ} (W : ℕ → ℕ → ℚ) (hj : 1 ≤ j)
    (h : i < pkI p q r ∨ (r - (i + j)) % 2 ≠ 1) : (cubicDnStep p q r W i j).1 = W i j := by
  simp only [cubicDnStep, hj, ↓reduceIte]
  split_ifs with h1 h2 h3 <;> first | rfl | exact (h.elim h2 (fun hne ↦ hne h3)).elim

private def CubicDnInv (p q r d : ℕ) : Prop :=
  1 ≤ d → ∀ i j, IsValidGrid p q r i j →
    min r p - i + j + d = min r p - pkI p q r + pkJ p q r →
    sC(p, q, i, j) < cubicDnW p q r d i j ∧
    (i < pkI p q r → sC(p, q, i, i + pkJ p q r - pkI p q r) ≤ cubicDnW p q r d i j) ∧
    (pkI p q r ≤ i → (r - (i + j)) % 2 = 1 → sC(p, q, i, j + 1) ≤ cubicDnW p q r d i j)

private lemma cubicDnStep_odd {p q r d u v : ℕ} (hpq : p ≤ q) (hr2 : 2 ≤ r)
    (hr : 2 * r ≤ p + q) (hpar : p < q ∨ Even r)
    (hcub : (2 * r + 1) ^ 3 + 54 ≤ 54 * (q - r + 2)) (hinv : CubicDnInv p q r d)
    (huv : IsValidGrid p q r u v) (hht : min r p - u + v + d = min r p - pkI p q r + pkJ p q r)
    (hvI : IsValidGrid p q r (u + 1) v) (hv1 : 1 ≤ v) (hu_ge : pkI p q r ≤ u)
    (hodd : (r - (u + v)) % 2 = 1) :
    sC(p, q, u, v - 1) + 1 / 2 ≤ (cubicDnStep p q r (cubicDnW p q r d) u v).1 ∧
    sC(p, q, u + 1, v) + 1 / 2 ≤ (cubicDnStep p q r (cubicDnW p q r d) u v).2 := by
  obtain ⟨_, hsum, _, _, hist_m⟩ := shiftedPeak_bounds hpq hr2 hr hpar hcub
  have hum : u ≤ min r p := le_min (by omega) huv.1
  have hvI_p : u + 1 ≤ p := hvI.1; have hvI_r : (u + 1) + v ≤ r := hvI.2.2
  have hW_ge := (hinv (by omega) u v huv hht).2.2 hu_ge hodd
  have hs := sublayer_down_surplus (a := u) (b := v + 1) hr2 hcub hu_ge (by omega) (by omega)
    (by omega) (by omega)
  have hsurp : sC(p, q, u + 1, v) + sC(p, q, u, v - 1) + 1 ≤ sC(p, q, u, v + 1) := by
    simpa [Nat.add_sub_cancel, show v + 1 - 2 = v - 1 by omega] using (by exact_mod_cast hs :
      sC(p, q, u + 1, v + 1 - 1) + sC(p, q, u, v + 1 - 2) + 1 ≤ sC(p, q, u, v + 1))
  dsimp only [cubicDnStep]; simp only [hvI, hv1, show ¬ u < pkI p q r by omega, hodd, ↓reduceIte]
  constructor <;> linarith

private lemma cubicDnStep_nonneg {p q r d u v : ℕ} (hpq : p ≤ q) (hr2 : 2 ≤ r)
    (hr : 2 * r ≤ p + q) (hpar : p < q ∨ Even r)
    (hcub : (2 * r + 1) ^ 3 + 54 ≤ 54 * (q - r + 2)) (hinv : CubicDnInv p q r d)
    (huv : IsValidGrid p q r u v) (hht : min r p - u + v + d = min r p - pkI p q r + pkJ p q r) :
    0 ≤ (cubicDnStep p q r (cubicDnW p q r d) u v).1 ∧
      0 ≤ (cubicDnStep p q r (cubicDnW p q r d) u v).2 := by
  have hW_nn : 0 ≤ cubicDnW p q r d u v := by
    rcases Nat.eq_zero_or_pos d with rfl | hd <;>
      [exact Nat.cast_nonneg _; exact (Nat.cast_nonneg _).trans (hinv hd u v huv hht).1.le]
  by_cases hsp : IsValidGrid p q r (u + 1) v ∧ 1 ≤ v ∧ ¬ u < pkI p q r ∧ (r - (u + v)) % 2 = 1
  · obtain ⟨hb1, hb2⟩ := cubicDnStep_odd hpq hr2 hr hpar hcub hinv huv hht hsp.1 hsp.2.1
      (not_lt.mp hsp.2.2.1) hsp.2.2.2
    exact ⟨le_trans (by positivity) hb1, le_trans (by positivity) hb2⟩
  · dsimp only [cubicDnStep]; split_ifs with h1 h2 h3 h4 <;>
      first | exact ⟨hW_nn, le_rfl⟩ | exact ⟨le_rfl, hW_nn⟩ | exact (hsp ⟨h1, h2, h3, h4⟩).elim

private lemma cubicDnInv_all {p q r : ℕ} (hpq : p ≤ q) (hr2 : 2 ≤ r) (hr : 2 * r ≤ p + q)
    (hpar : p < q ∨ Even r) (hcub : (2 * r + 1) ^ 3 + 54 ≤ 54 * (q - r + 2)) :
    ∀ d, CubicDnInv p q r d
  | 0 => fun h ↦ by omega
  | d + 1 => by
    have ih := cubicDnInv_all hpq hr2 hr hpar hcub d
    obtain ⟨h2r, hsum, hle_ij, h2i, hist_m⟩ := shiftedPeak_bounds hpq hr2 hr hpar hcub
    intro _ i j hij hht; have ⟨hip, hjq, hijr⟩ := hij
    have him : i ≤ min r p := le_min (by omega) hip
    have hnn1 : 0 ≤ (if IsValidGrid p q r i (j + 1) then
        (cubicDnStep p q r (cubicDnW p q r d) i (j + 1)).1 else 0) := by
      split_ifs with hv <;>
        [exact (cubicDnStep_nonneg hpq hr2 hr hpar hcub ih hv (by omega)).1; exact le_rfl]
    have hnn2 : 0 ≤ (if 1 ≤ i then
        (cubicDnStep p q r (cubicDnW p q r d) (i - 1) j).2 else 0) := by
      split_ifs with hi1 <;> [exact (cubicDnStep_nonneg hpq hr2 hr hpar hcub ih
        ⟨by omega, hjq, by omega⟩ (by omega)).2; exact le_rfl]
    rcases lt_or_ge i (pkI p q r) with hilt | hige
    · have hvJ : IsValidGrid p q r i (j + 1) := ⟨hip, by omega, by omega⟩
      have hge_prev : sC(p, q, i, i + pkJ p q r - pkI p q r) ≤ cubicDnW p q r d i (j + 1) := by
        rcases Nat.eq_zero_or_pos d with rfl | hd <;>
          [simp [cubicDnW, show j + 1 = i + pkJ p q r - pkI p q r by omega];
           exact (ih hd i (j + 1) hvJ (by omega)).2.1 hilt]
      have hW_ge : sC(p, q, i, i + pkJ p q r - pkI p q r) ≤ cubicDnW p q r (d + 1) i j := by
        rw [cubicDnW, ite_eq_left hvJ, cubicDnStep_fst_pass _ (by omega) (Or.inl hilt)]; linarith
      have hlt_c : sC(p, q, i, j) < sC(p, q, i, i + pkJ p q r - pkI p q r) := by
        exact_mod_cast card_sublayer_lt_of_lt_right hip (by omega) (by omega)
      exact ⟨hlt_c.trans_le hW_ge, fun _ ↦ hW_ge, fun hge _ ↦ (not_lt_of_ge hge hilt).elim⟩
    · rcases eq_or_lt_of_le hijr with hij_eq | hij_lt
      · have hi1 : 1 ≤ i := by omega
        have hd1 : 1 ≤ d := by omega
        have hvI : IsValidGrid p q r (i - 1) j := ⟨by omega, hjq, by omega⟩
        have hlt_W : sC(p, q, i, j) < cubicDnW p q r (d + 1) i j := by
          rw [cubicDnW, ite_eq_left hi1]; rcases Nat.eq_zero_or_pos j with rfl | hj1
          · have hir : i = r := by omega
            have hv_r0 : IsValidGrid p q r (r - 1 + 1) 0 := by
              rw [show r - 1 + 1 = r by omega]; exact ⟨hir ▸ hip, hjq, le_rfl⟩
            have hstep2 : (cubicDnStep p q r (cubicDnW p q r d) (i - 1) 0).2 =
                cubicDnW p q r d (r - 1) 0 := by rw [hir]; simp [cubicDnStep, hv_r0]
            have hge_ih := (ih hd1 (r - 1) 0 (hir ▸ hvI) (by omega)).2.2 (by omega) (by omega)
            have hlt_adj : sC(p, q, i, 0) < sC(p, q, r - 1, 1) := by
              rw [hir]; have hlin := shiftedPeak_down_linear_lt (p := p) (q := q) (r := r)
                (a := r - 1) (b := 1) (by omega) (by omega)
              have hadj := (card_sublayer_lt_adj_iff p q (r - 1) 1 (by omega) le_rfl
                (by omega)).mpr (by simpa [show r - 1 + 1 = r by omega] using hlin)
              exact_mod_cast (by simpa [show r - 1 + 1 = r by omega] using hadj :
                (sublayer p q r 0).card < (sublayer p q (r - 1) 1).card)
            linarith
          · have hb2 := (cubicDnStep_odd hpq hr2 hr hpar hcub ih hvI (by omega)
              (by simpa [show i - 1 + 1 = i by omega] using hij) hj1 (by omega) (by omega)).2
            rw [show i - 1 + 1 = i by omega] at hb2; linarith
        exact ⟨hlt_W, fun hlt ↦ (not_lt_of_ge hige hlt).elim, fun _ _ ↦ by omega⟩
      · have hvJ : IsValidGrid p q r i (j + 1) := ⟨hip, by omega, by omega⟩
        by_cases hodd : (r - (i + j)) % 2 = 1
        · have hge_prev : sC(p, q, i, j + 1) ≤ cubicDnW p q r d i (j + 1) := by
            rcases Nat.eq_zero_or_pos d with rfl | hd <;>
              [simp [cubicDnW]; exact (ih hd i (j + 1) hvJ (by omega)).1.le]
          have hW_ge : sC(p, q, i, j + 1) ≤ cubicDnW p q r (d + 1) i j := by
            rw [cubicDnW, ite_eq_left hvJ, cubicDnStep_fst_pass _ (by omega) (Or.inr (by omega))]
            linarith
          have hlt_c : sC(p, q, i, j) < sC(p, q, i, j + 1) := by
            exact_mod_cast card_sublayer_lt_of_lt_right hip (by omega) (by omega)
          exact ⟨hlt_c.trans_le hW_ge, fun hlt ↦ (not_lt_of_ge hige hlt).elim, fun _ _ ↦ hW_ge⟩
        · have hd1 : 1 ≤ d := by omega
          have hlt_W : sC(p, q, i, j) < cubicDnW p q r (d + 1) i j := by
            rw [cubicDnW, ite_eq_left hvJ]; by_cases hip1 : IsValidGrid p q r (i + 1) (j + 1)
            · have hb1 := (cubicDnStep_odd hpq hr2 hr hpar hcub ih hvJ (by omega) hip1
                (by omega) hige (by omega)).1
              simp only [Nat.add_sub_cancel] at hb1; linarith
            · have hfst : (cubicDnStep p q r (cubicDnW p q r d) i (j + 1)).1 =
                  cubicDnW p q r d i (j + 1) := by simp [cubicDnStep, hip1]
              have hge_ih := (ih hd1 i (j + 1) hvJ (by omega)).1.le
              have hlt_c : sC(p, q, i, j) < sC(p, q, i, j + 1) := by
                exact_mod_cast card_sublayer_lt_of_lt_right hip (by omega) (by omega)
              linarith
          exact ⟨hlt_W, fun hlt ↦ (not_lt_of_ge hige hlt).elim, fun _ ho ↦ (hodd ho).elim⟩

private def cubicUpStep (p q r d : ℕ) (W : ℕ → ℕ → ℚ) (i j : ℕ) : ℚ × ℚ :=
  if IsValidGrid p q r i (j + 1) then
    if 1 ≤ i then
      if d = 0 ∧ i = pkI p q r - 1 ∧ j = pkJ p q r - 1 ∧ 2 ≤ pkI p q r then
        let cL := sC(p, q, pkI p q r - 2, pkJ p q r - 1)
        let cR := sC(p, q, pkI p q r - 2, pkJ p q r)
        (cL + (W i j - cR - cL) / 2, cR + (W i j - cR - cL) / 2)
      else if j < pkJ p q r then (W i j, 0)
      else if (r - (i + j)) % 2 = 1 then
        let cL := sC(p, q, i - 1, j); let cR := sC(p, q, i, j + 1)
        (cL + (W i j - cR - cL) / 2, cR + (W i j - cR - cL) / 2)
      else (W i j, 0)
    else (0, W i j)
  else if 1 ≤ i then (W i j, 0) else (0, 0)

private def cubicUpW (p q r : ℕ) : ℕ → ℕ → ℕ → ℚ
  | 0, i, j => sC(p, q, i, j)
  | d + 1, i, j =>
      (if IsValidGrid p q r (i + 1) j then (cubicUpStep p q r d (cubicUpW p q r d) (i + 1) j).1
       else 0) + (if 1 ≤ j then (cubicUpStep p q r d (cubicUpW p q r d) i (j - 1)).2 else 0)

private lemma cubicUpStep_add {p q r d i j : ℕ} (W : ℕ → ℕ → ℚ)
    (h : 1 ≤ i ∨ IsValidGrid p q r i (j + 1)) :
    (cubicUpStep p q r d W i j).1 + (cubicUpStep p q r d W i j).2 = W i j := by
  dsimp only [cubicUpStep]
  split_ifs with h1 h2 _ _ _ hi <;> first | exact (h.elim hi h1).elim | ring

private lemma cubicUpStep_fst_pass {p q r d i j : ℕ} (W : ℕ → ℕ → ℚ) (hi : 1 ≤ i)
    (hndiag : ¬ (d = 0 ∧ i = pkI p q r - 1 ∧ j = pkJ p q r - 1 ∧ 2 ≤ pkI p q r))
    (h : j < pkJ p q r ∨ (r - (i + j)) % 2 ≠ 1) : (cubicUpStep p q r d W i j).1 = W i j := by
  simp only [cubicUpStep, hi, hndiag, ↓reduceIte]
  split_ifs with h1 h2 h3 <;> first | rfl | exact (h.elim h2 (fun hne ↦ hne h3)).elim

private def CubicUpInv (p q r d : ℕ) : Prop :=
  1 ≤ d → ∀ i j, IsValidGrid p q r i j →
    min r p - i + j = min r p - pkI p q r + pkJ p q r + d →
    sC(p, q, i, j) < cubicUpW p q r d i j ∧
    (j < pkJ p q r →
      (if j = pkJ p q r - 1 then sC(p, q, pkI p q r - 2, pkJ p q r - 1) + 1 / 2
       else sC(p, q, pkI p q r - (pkJ p q r - j), j)) ≤ cubicUpW p q r d i j) ∧
    (pkJ p q r ≤ j → (r - (i + j)) % 2 = 1 →
      (if i = pkI p q r - 1 ∧ j = pkJ p q r then
         sC(p, q, pkI p q r, pkJ p q r) +
           (if 2 ≤ pkI p q r then sC(p, q, pkI p q r - 2, pkJ p q r) + 1 / 2 else 1)
       else sC(p, q, i + 1, j)) ≤ cubicUpW p q r d i j)

private lemma cubicUpStep_diag {p q r : ℕ} (hpq : p ≤ q) (hr2 : 2 ≤ r) (hr : 2 * r ≤ p + q)
    (hpar : p < q ∨ Even r) (hcub : (2 * r + 1) ^ 3 + 54 ≤ 54 * (q - r + 2))
    (hi2 : 2 ≤ pkI p q r) :
    sC(p, q, pkI p q r - 2, pkJ p q r - 1) + 1 / 2 ≤
      (cubicUpStep p q r 0 (cubicUpW p q r 0) (pkI p q r - 1) (pkJ p q r - 1)).1 ∧
    sC(p, q, pkI p q r - 2, pkJ p q r) + 1 / 2 ≤
      (cubicUpStep p q r 0 (cubicUpW p q r 0) (pkI p q r - 1) (pkJ p q r - 1)).2 := by
  obtain ⟨h2r, hsum, hle_ij, h2i, _⟩ := shiftedPeak_bounds hpq hr2 hr hpar hcub
  have hvJ : IsValidGrid p q r (pkI p q r - 1) (pkJ p q r - 1 + 1) := ⟨by omega, by omega, by omega⟩
  have hsurp : sC(p, q, pkI p q r - 2, pkJ p q r) + sC(p, q, pkI p q r - 2, pkJ p q r - 1) + 1 ≤
      sC(p, q, pkI p q r - 1, pkJ p q r - 1) := by
    exact_mod_cast sublayer_diag_split_surplus hpq hr2 hr hpar hcub hi2
  simp only [cubicUpStep, cubicUpW, hvJ, show 1 ≤ pkI p q r - 1 by omega, hi2, and_self, ↓reduceIte]
  constructor <;> linarith

private lemma cubicUpStep_odd {p q r d u v : ℕ} (hpq : p ≤ q) (hr2 : 2 ≤ r)
    (hr : 2 * r ≤ p + q) (hpar : p < q ∨ Even r)
    (hcub : (2 * r + 1) ^ 3 + 54 ≤ 54 * (q - r + 2)) (hinv : CubicUpInv p q r d)
    (huv : IsValidGrid p q r u v) (hht : min r p - u + v = min r p - pkI p q r + pkJ p q r + d)
    (hd1 : 1 ≤ d) (hvJ : IsValidGrid p q r u (v + 1)) (hu1 : 1 ≤ u)
    (hv_ge : pkJ p q r ≤ v) (hodd : (r - (u + v)) % 2 = 1) :
    sC(p, q, u - 1, v) + 1 / 4 ≤ (cubicUpStep p q r d (cubicUpW p q r d) u v).1 ∧
    sC(p, q, u, v + 1) + 1 / 4 ≤ (cubicUpStep p q r d (cubicUpW p q r d) u v).2 := by
  obtain ⟨h2r, hsum, hle_ij, h2i, hist_m⟩ := shiftedPeak_bounds hpq hr2 hr hpar hcub
  have hum : u ≤ min r p := le_min (by have := huv.2.2; omega) huv.1
  have hW_ge := (hinv hd1 u v huv hht).2.2 hv_ge hodd
  have hgap : sC(p, q, u, v + 1) + sC(p, q, u - 1, v) + 1 / 2 ≤ cubicUpW p q r d u v := by
    by_cases hpk : u = pkI p q r - 1 ∧ v = pkJ p q r
    · obtain ⟨rfl, rfl⟩ := hpk; have hi2 : 2 ≤ pkI p q r := by omega
      simp only [and_self, hi2, ↓reduceIte] at hW_ge
      have h1 := card_sublayer_le_spherePeak p q r (pkI p q r - 1) (pkJ p q r + 1) (by omega)
        (by omega)
      rw [← card_sublayer_shiftedPeak_eq (r := r) hpq (by omega) (by omega) (by omega)] at h1
      have hsph : sC(p, q, pkI p q r - 1, pkJ p q r + 1) ≤ sC(p, q, pkI p q r, pkJ p q r) := by
        exact_mod_cast h1
      rw [show pkI p q r - 1 - 1 = pkI p q r - 2 by omega]; linarith
    · simp only [hpk, ↓reduceIte] at hW_ge
      have hs := sublayer_up_surplus hpq hr2 hr hcub (a := u + 1) (b := v)
        (by omega) (by omega) hv_ge (by have := hvJ.2.2; omega)
      have hsurp : sC(p, q, u, v + 1) + sC(p, q, u - 1, v) + 1 ≤ sC(p, q, u + 1, v) := by
        simpa [Nat.add_sub_cancel, show u + 1 - 2 = u - 1 by omega] using (by exact_mod_cast hs :
          sC(p, q, u + 1 - 1, v + 1) + sC(p, q, u + 1 - 2, v) + 1 ≤ sC(p, q, u + 1, v))
      linarith
  have hd_ne : ¬ (d = 0 ∧ u = pkI p q r - 1 ∧ v = pkJ p q r - 1 ∧ 2 ≤ pkI p q r) := by omega
  simp only [cubicUpStep, hvJ, hu1, hd_ne, show ¬ v < pkJ p q r by omega, hodd, ↓reduceIte]
  constructor <;> linarith

private lemma cubicUpStep_nonneg {p q r d u v : ℕ} (hpq : p ≤ q) (hr2 : 2 ≤ r)
    (hr : 2 * r ≤ p + q) (hpar : p < q ∨ Even r)
    (hcub : (2 * r + 1) ^ 3 + 54 ≤ 54 * (q - r + 2)) (hinv : CubicUpInv p q r d)
    (huv : IsValidGrid p q r u v) (hht : min r p - u + v = min r p - pkI p q r + pkJ p q r + d) :
    0 ≤ (cubicUpStep p q r d (cubicUpW p q r d) u v).1 ∧
      0 ≤ (cubicUpStep p q r d (cubicUpW p q r d) u v).2 := by
  obtain ⟨_, hsum, hle_ij, h2i, hist_m⟩ := shiftedPeak_bounds hpq hr2 hr hpar hcub
  have hum : u ≤ min r p := le_min (by have := huv.2.2; omega) huv.1
  have hW_nn : 0 ≤ cubicUpW p q r d u v := by
    rcases Nat.eq_zero_or_pos d with rfl | hd <;>
      [exact Nat.cast_nonneg _; exact (Nat.cast_nonneg _).trans (hinv hd u v huv hht).1.le]
  by_cases hdg : d = 0 ∧ u = pkI p q r - 1 ∧ v = pkJ p q r - 1 ∧ 2 ≤ pkI p q r
  · obtain ⟨rfl, rfl, rfl, hi2⟩ := hdg
    obtain ⟨hb1, hb2⟩ := cubicUpStep_diag hpq hr2 hr hpar hcub hi2
    exact ⟨le_trans (by positivity) hb1, le_trans (by positivity) hb2⟩
  · by_cases hod : IsValidGrid p q r u (v + 1) ∧ 1 ≤ u ∧ ¬ v < pkJ p q r ∧ (r - (u + v)) % 2 = 1
    · obtain ⟨hb1, hb2⟩ := cubicUpStep_odd hpq hr2 hr hpar hcub hinv huv hht (by omega)
        hod.1 hod.2.1 (not_lt.mp hod.2.2.1) hod.2.2.2
      exact ⟨le_trans (by positivity) hb1, le_trans (by positivity) hb2⟩
    · simp only [cubicUpStep, hdg, ↓reduceIte]; split_ifs with h1 h2 h4 h5 <;>
        first | exact ⟨hW_nn, le_rfl⟩ | exact ⟨le_rfl, hW_nn⟩ | exact ⟨le_rfl, le_rfl⟩ |
          exact (hod ⟨h1, h2, h4, h5⟩).elim

private lemma cubicUpInv_succ_lt {p q r d i j : ℕ} (hpq : p ≤ q) (hr2 : 2 ≤ r)
    (hr : 2 * r ≤ p + q) (hpar : p < q ∨ Even r)
    (hcub : (2 * r + 1) ^ 3 + 54 ≤ 54 * (q - r + 2)) (ih : CubicUpInv p q r d)
    (hij : IsValidGrid p q r i j)
    (hht : min r p - i + j = min r p - pkI p q r + pkJ p q r + (d + 1)) (hjlt : j < pkJ p q r) :
    sC(p, q, i, j) < cubicUpW p q r (d + 1) i j ∧
    (if j = pkJ p q r - 1 then sC(p, q, pkI p q r - 2, pkJ p q r - 1) + 1 / 2
     else sC(p, q, pkI p q r - (pkJ p q r - j), j)) ≤ cubicUpW p q r (d + 1) i j := by
  obtain ⟨h2r, hsum, hle_ij, h2i, hist_m⟩ := shiftedPeak_bounds hpq hr2 hr hpar hcub
  obtain ⟨hip, hjq, hijr⟩ := hij; have him : i ≤ min r p := le_min (by omega) hip
  have hi2 : 2 ≤ pkI p q r := by omega
  have hvI : IsValidGrid p q r (i + 1) j := ⟨by omega, hjq, by omega⟩
  have hnn2 : 0 ≤ (if 1 ≤ j then (cubicUpStep p q r d (cubicUpW p q r d) i (j - 1)).2 else 0) := by
    split_ifs with hj1 <;> [exact (cubicUpStep_nonneg hpq hr2 hr hpar hcub ih
      ⟨hip, by omega, by omega⟩ (by omega)).2; exact le_rfl]
  by_cases hjeq : j = pkJ p q r - 1
  · subst hjeq
    have hW_ge : sC(p, q, pkI p q r - 2, pkJ p q r - 1) + 1 / 2 ≤
        cubicUpW p q r (d + 1) i (pkJ p q r - 1) := by
      rw [cubicUpW, ite_eq_left hvI]; rcases Nat.eq_zero_or_pos d with rfl | hd1
      · rw [show i + 1 = pkI p q r - 1 by omega]
        have hb1 := (cubicUpStep_diag hpq hr2 hr hpar hcub hi2).1; linarith
      · have hpass := cubicUpStep_fst_pass (p := p) (q := q) (r := r) (d := d)
          (cubicUpW p q r d) (show 1 ≤ i + 1 by omega) (by omega) (Or.inl hjlt)
        have hge_ih := (ih hd1 (i + 1) (pkJ p q r - 1) hvI (by omega)).2.1 hjlt
        simp only [↓reduceIte] at hge_ih; linarith
    have hle_c : sC(p, q, i, pkJ p q r - 1) ≤ sC(p, q, pkI p q r - 2, pkJ p q r - 1) := by
      rcases eq_or_lt_of_le (show i ≤ pkI p q r - 2 by omega) with rfl | hlt_i <;>
        [exact le_rfl; exact_mod_cast (card_sublayer_lt_of_lt_left hlt_i (by omega) hjq).le]
    exact ⟨by linarith, by simpa using hW_ge⟩
  · have hpass := cubicUpStep_fst_pass (p := p) (q := q) (r := r) (d := d)
      (cubicUpW p q r d) (show 1 ≤ i + 1 by omega) (by omega) (Or.inl hjlt)
    have hge_prev : sC(p, q, pkI p q r - (pkJ p q r - j), j) ≤ cubicUpW p q r d (i + 1) j := by
      rcases Nat.eq_zero_or_pos d with rfl | hd1 <;>
        [simp [cubicUpW, show i + 1 = pkI p q r - (pkJ p q r - j) by omega];
         simpa [hjeq] using (ih hd1 (i + 1) j hvI (by omega)).2.1 hjlt]
    have hW_ge : sC(p, q, pkI p q r - (pkJ p q r - j), j) ≤ cubicUpW p q r (d + 1) i j := by
      rw [cubicUpW, ite_eq_left hvI, hpass]; linarith
    have hlt_c : sC(p, q, i, j) < sC(p, q, pkI p q r - (pkJ p q r - j), j) := by
      exact_mod_cast card_sublayer_lt_of_lt_left (by omega) (by omega) hjq
    exact ⟨hlt_c.trans_le hW_ge, by simpa [hjeq] using hW_ge⟩

private lemma cubicUpInv_succ_ge {p q r d i j : ℕ} (hpq : p ≤ q) (hr2 : 2 ≤ r)
    (hr : 2 * r ≤ p + q) (hpar : p < q ∨ Even r)
    (hcub : (2 * r + 1) ^ 3 + 54 ≤ 54 * (q - r + 2)) (ih : CubicUpInv p q r d)
    (hij : IsValidGrid p q r i j)
    (hht : min r p - i + j = min r p - pkI p q r + pkJ p q r + (d + 1)) (hjge : pkJ p q r ≤ j) :
    sC(p, q, i, j) < cubicUpW p q r (d + 1) i j ∧
    (pkJ p q r ≤ j → (r - (i + j)) % 2 = 1 →
      (if i = pkI p q r - 1 ∧ j = pkJ p q r then
         sC(p, q, pkI p q r, pkJ p q r) +
           (if 2 ≤ pkI p q r then sC(p, q, pkI p q r - 2, pkJ p q r) + 1 / 2 else 1)
       else sC(p, q, i + 1, j)) ≤ cubicUpW p q r (d + 1) i j) := by
  obtain ⟨h2r, hsum, hle_ij, h2i, hist_m⟩ := shiftedPeak_bounds hpq hr2 hr hpar hcub
  have ⟨hip, hjq, hijr⟩ := hij; have him : i ≤ min r p := le_min (by omega) hip
  have hilt : i < pkI p q r := by omega
  have hnn1 : 0 ≤ (if IsValidGrid p q r (i + 1) j then
      (cubicUpStep p q r d (cubicUpW p q r d) (i + 1) j).1 else 0) := by
    split_ifs with hv <;>
      [exact (cubicUpStep_nonneg hpq hr2 hr hpar hcub ih hv (by omega)).1; exact le_rfl]
  have hnn2 : 0 ≤ (if 1 ≤ j then (cubicUpStep p q r d (cubicUpW p q r d) i (j - 1)).2 else 0) := by
    split_ifs with hj1 <;> [exact (cubicUpStep_nonneg hpq hr2 hr hpar hcub ih
      ⟨hip, by omega, by omega⟩ (by omega)).2; exact le_rfl]
  rcases eq_or_lt_of_le hijr with hij_eq | hij_lt
  · have hj1 : 1 ≤ j := by omega
    have hd1 : 1 ≤ d := by omega
    have hvJ : IsValidGrid p q r i (j - 1) := ⟨hip, by omega, by omega⟩
    have hlt_W : sC(p, q, i, j) < cubicUpW p q r (d + 1) i j := by
      rw [cubicUpW, ite_eq_left hj1]; rcases Nat.eq_zero_or_pos i with rfl | hi1
      · have hjr : j = r := by omega
        have hv0r : IsValidGrid p q r 0 (r - 1 + 1) := by
          rw [show r - 1 + 1 = r by omega]; exact ⟨hip, by omega, by omega⟩
        have hsnd : (cubicUpStep p q r d (cubicUpW p q r d) 0 (j - 1)).2 =
            cubicUpW p q r d 0 (r - 1) := by rw [hjr]; simp [cubicUpStep, hv0r]
        have hge_ih := (ih hd1 0 (r - 1) (hjr ▸ hvJ) (by omega)).2.2 (by omega) (by omega)
        by_cases hpk : 0 = pkI p q r - 1 ∧ r - 1 = pkJ p q r
        · have hist1 : pkI p q r = 1 := by omega
          rw [ite_eq_left hpk, hist1, ← hpk.2, ite_eq_right (by omega)] at hge_ih
          have hsph : sC(p, q, 0, j) ≤ sC(p, q, 1, r - 1) := by
            rw [hjr]; have h1 := card_sublayer_le_spherePeak p q r 0 r (by omega) (by omega)
            have hpk_eq := card_sublayer_shiftedPeak_eq (r := r) hpq (by omega) (by omega)
              (by omega)
            rw [hist1, ← hpk.2] at hpk_eq; rw [← hpk_eq] at h1; exact_mod_cast h1
          linarith
        · rw [ite_eq_right hpk] at hge_ih
          have hlin := shiftedPeak_up_linear_le (r := r) hpq (by omega) (a := 1) (b := r - 1)
            (by omega) (by omega)
          have hlt_adj : sC(p, q, 0, j) < sC(p, q, 1, r - 1) := by
            rw [hjr]; norm_cast
            rw [card_sublayer, card_sublayer, Nat.choose_zero_right, one_mul, Nat.choose_one_right]
            refine Nat.lt_of_mul_lt_mul_right (a := r) ?_
            rw [choose_mul_one_step q r (by omega) (by omega),
              show p * q.choose (r - 1) * r = q.choose (r - 1) * (p * r) by ring]
            refine (Nat.mul_lt_mul_left (Nat.choose_pos (by omega))).mpr ?_
            have hpr : p * r + r = (p + 1) * r := by ring
            rw [show r - 1 + 1 = r by omega] at hlin; omega
          linarith
      · have hb2 := (cubicUpStep_odd hpq hr2 hr hpar hcub ih hvJ (by omega) hd1
          (by simpa [show j - 1 + 1 = j by omega] using hij) hi1 (by omega) (by omega)).2
        rw [show j - 1 + 1 = j by omega] at hb2; linarith
    exact ⟨hlt_W, fun _ _ ↦ by omega⟩
  · have hvI : IsValidGrid p q r (i + 1) j := ⟨by omega, hjq, by omega⟩
    by_cases hodd : (r - (i + j)) % 2 = 1
    · have hpass := cubicUpStep_fst_pass (p := p) (q := q) (r := r) (d := d)
        (cubicUpW p q r d) (show 1 ≤ i + 1 by omega) (by omega)
        (Or.inr (show (r - (i + 1 + j)) % 2 ≠ 1 by omega))
      have hge_prev : sC(p, q, i + 1, j) ≤ cubicUpW p q r d (i + 1) j := by
        rcases Nat.eq_zero_or_pos d with rfl | hd1 <;>
          [simp [cubicUpW]; exact (ih hd1 (i + 1) j hvI (by omega)).1.le]
      have hlt_c : sC(p, q, i, j) < sC(p, q, i + 1, j) := by
        exact_mod_cast card_sublayer_lt_of_lt_left (Nat.lt_succ_self i) (by omega) hjq
      by_cases hpk : i = pkI p q r - 1 ∧ j = pkJ p q r
      · obtain ⟨rfl, rfl⟩ := hpk; obtain rfl : d = 0 := by omega
        have hj1 : 1 ≤ pkJ p q r := by omega
        have hi_eq : pkI p q r - 1 + 1 = pkI p q r := by omega
        have hgoal3 : sC(p, q, pkI p q r, pkJ p q r) +
            (if 2 ≤ pkI p q r then sC(p, q, pkI p q r - 2, pkJ p q r) + 1 / 2 else 1) ≤
            cubicUpW p q r 1 (pkI p q r - 1) (pkJ p q r) := by
          rw [cubicUpW, ite_eq_left hvI, ite_eq_left hj1, hpass, cubicUpW, hi_eq]
          split_ifs with hi2
          · have hb2 := (cubicUpStep_diag hpq hr2 hr hpar hcub hi2).2; linarith
          · have hist1 : pkI p q r = 1 := by omega
            have hv0 : IsValidGrid p q r 0 (pkJ p q r - 1 + 1) :=
              ⟨Nat.zero_le p, by omega, by omega⟩
            have hsnd : (cubicUpStep p q r 0 (cubicUpW p q r 0) (pkI p q r - 1)
                (pkJ p q r - 1)).2 = sC(p, q, 0, pkJ p q r - 1) := by
              rw [hist1]; simp [cubicUpStep, cubicUpW, hv0]
            have hc1 : (1 : ℚ) ≤ sC(p, q, 0, pkJ p q r - 1) := by
              rw [card_sublayer, Nat.choose_zero_right, one_mul]
              exact_mod_cast Nat.choose_pos (show pkJ p q r - 1 ≤ q by omega)
            linarith
        have hbonus_nn : (0 : ℚ) ≤
            (if 2 ≤ pkI p q r then sC(p, q, pkI p q r - 2, pkJ p q r) + 1 / 2 else 1) := by
          split_ifs <;> positivity
        rw [hi_eq] at hlt_c; exact ⟨by linarith, fun _ _ ↦ by simpa [and_self] using hgoal3⟩
      · have hW_ge : sC(p, q, i + 1, j) ≤ cubicUpW p q r (d + 1) i j := by
          rw [cubicUpW, ite_eq_left hvI, hpass]; linarith
        exact ⟨hlt_c.trans_le hW_ge, fun _ _ ↦ by simpa [hpk] using hW_ge⟩
    · have hvIJ : IsValidGrid p q r (i + 1) (j + 1) := ⟨by omega, by omega, by omega⟩
      have hb1 := (cubicUpStep_odd hpq hr2 hr hpar hcub ih hvI (by omega) (by omega) hvIJ
        (show 1 ≤ i + 1 by omega) hjge (show (r - (i + 1 + j)) % 2 = 1 by omega)).1
      simp only [Nat.add_sub_cancel] at hb1
      exact ⟨by rw [cubicUpW, ite_eq_left hvI]; linarith, fun _ ho ↦ (hodd ho).elim⟩

private lemma cubicUpInv_all {p q r : ℕ} (hpq : p ≤ q) (hr2 : 2 ≤ r) (hr : 2 * r ≤ p + q)
    (hpar : p < q ∨ Even r) (hcub : (2 * r + 1) ^ 3 + 54 ≤ 54 * (q - r + 2)) :
    ∀ d, CubicUpInv p q r d
  | 0 => fun h ↦ by omega
  | d + 1 => fun _ i j hij hht ↦ by
    have ih := cubicUpInv_all hpq hr2 hr hpar hcub d
    rcases lt_or_ge j (pkJ p q r) with hjlt | hjge
    · obtain ⟨h1, h2⟩ := cubicUpInv_succ_lt hpq hr2 hr hpar hcub ih hij hht hjlt
      exact ⟨h1, fun _ ↦ h2, fun hge _ ↦ (not_lt_of_ge hge hjlt).elim⟩
    · obtain ⟨h1, h3⟩ := cubicUpInv_succ_ge hpq hr2 hr hpar hcub ih hij hht hjge
      exact ⟨h1, fun hlt ↦ (not_lt_of_ge hjge hlt).elim, h3⟩

private def cubicFlowW (p q r h₀ i j : ℕ) : ℚ :=
  if min r p - i + j ≤ h₀ then cubicDnW p q r (h₀ - (min r p - i + j)) i j
  else cubicUpW p q r (min r p - i + j - h₀) i j

private def cubicFlowFL (p q r h₀ i j : ℕ) : ℚ :=
  if min r p - i + j < h₀ then
    if 1 ≤ i then (cubicDnStep p q r (cubicDnW p q r (h₀ - (min r p - i + j) - 1)) (i - 1) j).2
    else 0
  else (cubicUpStep p q r (min r p - i + j - h₀) (cubicUpW p q r (min r p - i + j - h₀)) i j).1

private def cubicFlowFR (p q r h₀ i j : ℕ) : ℚ :=
  if min r p - i + j < h₀ then
    if IsValidGrid p q r i (j + 1) then
      (cubicDnStep p q r (cubicDnW p q r (h₀ - (min r p - i + j) - 1)) i (j + 1)).1
    else 0
  else (cubicUpStep p q r (min r p - i + j - h₀) (cubicUpW p q r (min r p - i + j - h₀)) i j).2

/-- Ordered cubic-regime theorem (`p ≤ q`, `2 ≤ r`): height layer
`min r p - shiftedPeakI p q r + shiftedPeakJ p q r` achieves `maxHeightLayerCard ↥(ball p q r)`
and is the unique largest antichain of `↥(ball p q r)`. -/
theorem ballUniqueLargestAntichain_of_cubic_le_ordered {p q r : ℕ} (hpq : p ≤ q) (hr2 : 2 ≤ r)
    (hr : 2 * r ≤ p + q) (hpar : p < q ∨ Even r)
    (hcub : (2 * r + 1) ^ 3 + 54 ≤ 54 * (q - r + 2)) :
    (heightLayer ↥(ball p q r) (min r p - shiftedPeakI p q r + shiftedPeakJ p q r)).card =
      maxHeightLayerCard ↥(ball p q r) ∧ BallUniqueLargestAntichain p q r := by
  obtain ⟨h2r, hsum, hle_ij, h2i, hist_m⟩ := shiftedPeak_bounds hpq hr2 hr hpar hcub
  have hminq : min r q = r := min_eq_left (by omega)
  let h₀ := min r p - pkI p q r + pkJ p q r
  have hh₀_eq : h₀ = min r p - pkI p q r + pkJ p q r := rfl
  have hdn := cubicDnInv_all hpq hr2 hr hpar hcub; have hup := cubicUpInv_all hpq hr2 hr hpar hcub
  refine ballUniqueLargestAntichain_of_sublayerFlow (h₀ := h₀) (by omega)
    (cubicFlowW p q r h₀) (cubicFlowFL p q r h₀) (cubicFlowFR p q r h₀)
    (fun i j hij ↦ ?_) (fun i j hij ↦ ?_) (fun j ↦ ?_) (fun i j hinv ↦ ?_)
    (fun i j hij hlt ↦ ?_) (fun i j hij hpos ↦ ?_) (fun i j hij hh ↦ ?_) (fun i j hij hh ↦ ?_)
  · have ⟨hip, hjq, hijr⟩ := hij; have him : i ≤ min r p := le_min (by omega) hip
    dsimp only [cubicFlowFL]; split_ifs with h1 h2
    · exact (cubicDnStep_nonneg hpq hr2 hr hpar hcub (hdn _) ⟨by omega, hjq, by omega⟩ (by omega)).2
    · exact le_rfl
    · exact (cubicUpStep_nonneg hpq hr2 hr hpar hcub (hup _) hij (by omega)).1
  · have ⟨hip, hjq, hijr⟩ := hij; have him : i ≤ min r p := le_min (by omega) hip
    dsimp only [cubicFlowFR]; split_ifs with h1 h2
    · exact (cubicDnStep_nonneg hpq hr2 hr hpar hcub (hdn _) h2 (by omega)).1
    · exact le_rfl
    · exact (cubicUpStep_nonneg hpq hr2 hr hpar hcub (hup _) hij (by omega)).2
  · simp only [cubicFlowFL, cubicUpStep, show ¬ (1 ≤ 0) by omega, ↓reduceIte]; split_ifs <;> rfl
  · dsimp only [cubicFlowFR, cubicUpStep]; split_ifs with h1 h2 <;> simp [hinv] at *
  · have ⟨hip, hjq, hijr⟩ := hij; have him : i ≤ min r p := le_min (by omega) hip
    dsimp only [cubicFlowFL, cubicFlowFR, cubicFlowW]
    rcases lt_or_ge (min r p - i + j) h₀ with hlt₀ | hge₀
    · simp only [hlt₀, hlt₀.le, ↓reduceIte]
      have hd_eq : h₀ - (min r p - i + j) = (h₀ - (min r p - i + j) - 1) + 1 := by omega
      conv_rhs => rw [hd_eq, cubicDnW]; exact add_comm _ _
    · simp only [not_lt_of_ge hge₀, ↓reduceIte]
      have h1 : 1 ≤ i ∨ IsValidGrid p q r i (j + 1) := by
        by_cases hi1 : 1 ≤ i <;> [exact Or.inl hi1; exact Or.inr ⟨hip, by omega, by omega⟩]
      rw [cubicUpStep_add _ h1]; rcases eq_or_lt_of_le hge₀ with heq | hgt₀ <;>
        [simp [← heq, cubicDnW, cubicUpW]; simp [not_le_of_gt hgt₀]]
  · have ⟨hip, hjq, hijr⟩ := hij; have him : i ≤ min r p := le_min (by omega) hip
    rcases le_or_gt (min r p - i + j) h₀ with hle₀ | hgt₀
    · let d' := h₀ - (min r p - i + j); have hd' : d' = h₀ - (min r p - i + j) := rfl
      have ht1 : (if IsValidGrid p q r (i + 1) j then cubicFlowFL p q r h₀ (i + 1) j else 0) =
          (cubicDnStep p q r (cubicDnW p q r d') i j).2 := by
        dsimp only [cubicFlowFL]; split_ifs with hvI hltI hi1
        · have him1 : i + 1 ≤ min r p := le_min (by have := hvI.2.2; omega) hvI.1
          rw [Nat.add_sub_cancel, show h₀ - (min r p - (i + 1) + j) - 1 = d' by omega]
        · omega
        · have him1 : i + 1 ≤ min r p := le_min (by have := hvI.2.2; omega) hvI.1; omega
        · simp [cubicDnStep, hvI]
      have ht2 : (if 1 ≤ j then cubicFlowFR p q r h₀ i (j - 1) else 0) =
          (cubicDnStep p q r (cubicDnW p q r d') i j).1 := by
        dsimp only [cubicFlowFR]; split_ifs with hj1 hltJ hvJ
        · rw [show j - 1 + 1 = j by omega, show h₀ - (min r p - i + (j - 1)) - 1 = d' by omega]
        · exfalso; apply hvJ; rwa [show j - 1 + 1 = j by omega]
        · omega
        · obtain rfl : j = 0 := by omega
          simp [cubicDnStep, show IsValidGrid p q r (i + 1) 0 from ⟨by omega, hjq, by omega⟩]
      rw [ht1, ht2, add_comm, cubicDnStep_add]; simp [cubicFlowW, hle₀, d']
    · let d' := min r p - i + j - 1 - h₀; have hd' : d' = min r p - i + j - 1 - h₀ := rfl
      have ht1 : (if IsValidGrid p q r (i + 1) j then cubicFlowFL p q r h₀ (i + 1) j else 0) =
          if IsValidGrid p q r (i + 1) j then
            (cubicUpStep p q r d' (cubicUpW p q r d') (i + 1) j).1 else 0 := by
        dsimp only [cubicFlowFL]; split_ifs with hvI hltI
        · have him1 : i + 1 ≤ min r p := le_min (by have := hvI.2.2; omega) hvI.1; omega
        · have him1 : i + 1 ≤ min r p := le_min (by have := hvI.2.2; omega) hvI.1; omega
        · have him1 : i + 1 ≤ min r p := le_min (by have := hvI.2.2; omega) hvI.1
          rw [show min r p - (i + 1) + j - h₀ = d' by omega]
        · rfl
      have ht2 : (if 1 ≤ j then cubicFlowFR p q r h₀ i (j - 1) else 0) =
          if 1 ≤ j then (cubicUpStep p q r d' (cubicUpW p q r d') i (j - 1)).2 else 0 := by
        dsimp only [cubicFlowFR]; split_ifs with hj1 hltJ <;>
          [omega; omega; rw [show min r p - i + (j - 1) - h₀ = d' by omega]; rfl]
      rw [ht1, ht2]; conv_rhs => rw [cubicFlowW, ite_eq_right (not_le_of_gt hgt₀),
        show min r p - i + j - h₀ = d' + 1 by omega, cubicUpW]
  · have ⟨hip, _, hijr⟩ := hij; have him : i ≤ min r p := le_min (by omega) hip
    simp [cubicFlowW, show min r p - i + j = h₀ by omega, cubicDnW]
  · have ⟨hip, _, hijr⟩ := hij; have him : i ≤ min r p := le_min (by omega) hip
    dsimp only [cubicFlowW]; split_ifs with hle₀
    · exact (hdn (h₀ - (min r p - i + j)) (by omega) i j hij (by omega)).1
    · exact (hup (min r p - i + j - h₀) (by omega) i j hij (by omega)).1

/-- **Explicit cubic-regime unique-largest-antichain theorem**: for all `p, q, r : ℕ` with
`2 * r ≤ p + q`, `p ≠ q ∨ Even r`, and `(2 * r + 1) ^ 3 + 54 ≤ 54 * (max p q - r + 2)` whenever
`2 ≤ r`, `BallUniqueLargestAntichain p q r` holds. -/
theorem ballUniqueLargestAntichain_of_cubic_bound {p q r : ℕ} (hr : 2 * r ≤ p + q)
    (hpar : p ≠ q ∨ Even r)
    (hcub : 2 ≤ r → (2 * r + 1) ^ 3 + 54 ≤ 54 * (max p q - r + 2)) :
    BallUniqueLargestAntichain p q r := by
  rcases r with _ | _ | r'
  · exact ballUniqueLargestAntichain_zero p q
  · refine ballUniqueLargestAntichain_one (by omega) ?_
    rcases hpar with hne | ⟨m, hm⟩ <;> [exact hne; omega]
  · have hr2 : 2 ≤ r' + 2 := by omega
    rcases le_or_gt p q with hpq | hqp
    · exact (ballUniqueLargestAntichain_of_cubic_le_ordered hpq hr2 hr
        (hpar.imp (lt_of_le_of_ne hpq) id) (by simpa [Nat.max_eq_right hpq] using hcub hr2)).2
    · rw [ballUniqueLargestAntichain_comm]
      exact (ballUniqueLargestAntichain_of_cubic_le_ordered hqp.le hr2 (by omega) (Or.inl hqp)
        (by simpa [Nat.max_eq_left hqp.le] using hcub hr2)).2

/-- **Cubic-regime theorem (`r ^ 3 ≤ max p q`)**: whenever `2 * r ≤ p + q`, `p ≠ q ∨ Even r`,
and `r ^ 3 ≤ max p q`, the largest height layer of `↥(ball p q r)` is its unique largest
antichain. -/
theorem ballUniqueLargestAntichain_of_cube_le {p q r : ℕ} (hr : 2 * r ≤ p + q)
    (hpar : p ≠ q ∨ Even r) (hcub : r ^ 3 ≤ max p q) : BallUniqueLargestAntichain p q r := by
  refine ballUniqueLargestAntichain_of_cubic_bound hr hpar fun hr2 ↦ ?_
  have hr_sq : 4 ≤ r ^ 2 := by nlinarith
  have hr_cb : 2 * r ^ 2 ≤ r ^ 3 := (Nat.mul_le_mul_right (r ^ 2) hr2).trans_eq (by ring)
  have hr_lin : 4 * r ≤ r ^ 3 := (Nat.mul_le_mul_right r hr_sq).trans_eq (by ring)
  have hexp : (2 * r + 1) ^ 3 + 54 + 54 * r = 8 * r ^ 3 + 12 * r ^ 2 + 60 * r + 55 := by ring
  have hm_ge : r ≤ max p q := le_trans (by omega) hcub
  omega

/-- Whenever `2 * r ≤ p + q`, `p ≠ q ∨ Even r`, and `r ^ 3 ≤ max p q`, `↥(ball p q r)` is a
Sperner poset. -/
theorem isSpernerPoset_ball_of_cube_le {p q r : ℕ} (hr : 2 * r ≤ p + q)
    (hpar : p ≠ q ∨ Even r) (hcub : r ^ 3 ≤ max p q) : IsSpernerPoset ↥(ball p q r) :=
  (ballUniqueLargestAntichain_of_cube_le hr hpar hcub).isSpernerPoset

/-- **Asymptotic cubic-regime theorem**: there exists a positive constant `C : ℕ` (in fact
`C = 1`) such that for all `p, q, r : ℕ` with `2 * r ≤ p + q`, `p ≠ q ∨ Even r`, and
`C * r ^ 3 ≤ max p q`, `BallUniqueLargestAntichain p q r` holds. -/
theorem exists_const_ballUniqueLargestAntichain :
    ∃ C : ℕ, 0 < C ∧ ∀ p q r : ℕ, 2 * r ≤ p + q → (p ≠ q ∨ Even r) →
      C * r ^ 3 ≤ max p q → BallUniqueLargestAntichain p q r :=
  ⟨1, Nat.one_pos, fun _ _ _ hr hpar hcub ↦
    ballUniqueLargestAntichain_of_cube_le hr hpar (by simpa using hcub)⟩

end CubicRegimeFlow

/-! ### Concrete layer evaluations and divergence of ball vs. sphere maxima -/

section LayerExamples

private lemma maxHeightLayerCard_ball_eq_of_le {p q r h₀ m : ℕ}
    (hcard : (heightLayer ↥(ball p q r) h₀).card = m)
    (hle : ∀ h ≤ min r p + min r q, (heightLayer ↥(ball p q r) h).card ≤ m) :
    maxHeightLayerCard ↥(ball p q r) = m := by
  refine le_antisymm ?_ (hcard ▸ card_heightLayer_le_maxHeightLayerCard h₀)
  obtain ⟨h, _, hc⟩ := exists_heightLayer_card_eq_maxHeightLayerCard ↥(ball p q r)
  rw [← hc]; by_cases hh : h ≤ min r p + min r q
  · exact hle h hh
  · rw [Finset.not_nonempty_iff_eq_empty.mp (mt heightLayer_ball_nonempty_iff.mp hh)]
    exact Nat.zero_le m

/-- Height layer `4` of `ball 5 8 4` has cardinality `321`. -/
theorem card_heightLayer_ball_5_8_4_four : (heightLayer ↥(ball 5 8 4) 4).card = 321 := by
  rw [card_heightLayer_ball_eq_sum]; decide

/-- The maximum height-layer cardinality of `ball 5 8 4` is `321`. -/
theorem maxHeightLayerCard_ball_5_8_4 : maxHeightLayerCard ↥(ball 5 8 4) = 321 := by
  refine maxHeightLayerCard_ball_eq_of_le card_heightLayer_ball_5_8_4_four fun h hh ↦ ?_
  have hh' : h ∈ Finset.range 9 :=
    Finset.mem_range.mpr (by rw [show min 4 5 + min 4 8 = 8 by rfl] at hh; omega)
  rw [card_heightLayer_ball_eq_sum]; revert h hh'; decide

/-- Height layer `11` of `ball 9 17 10` (`j - i = 2`) has cardinality `2171104`. -/
theorem card_heightLayer_ball_9_17_10_eleven :
    (heightLayer ↥(ball 9 17 10) 11).card = 2171104 := by
  rw [card_heightLayer_ball_eq_sum]; decide

/-- Height layer `13` of `ball 9 17 10` (`j - i = 4`) has cardinality `2137240`. -/
theorem card_heightLayer_ball_9_17_10_thirteen :
    (heightLayer ↥(ball 9 17 10) 13).card = 2137240 := by
  rw [card_heightLayer_ball_eq_sum]; decide

/-- The maximum height-layer cardinality of `ball 9 17 10` is `2171104`, achieved at height `11`. -/
theorem maxHeightLayerCard_ball_9_17_10 : maxHeightLayerCard ↥(ball 9 17 10) = 2171104 := by
  refine maxHeightLayerCard_ball_eq_of_le card_heightLayer_ball_9_17_10_eleven fun h hh ↦ ?_
  have hh' : h ∈ Finset.range 20 :=
    Finset.mem_range.mpr (by rw [show min 10 9 + min 10 17 = 19 by rfl] at hh; omega)
  rw [card_heightLayer_ball_eq_sum]; revert h hh'; decide

/-- The sphere peak indices for `sphere 9 17 10` are `(spherePeakI, spherePeakJ) = (3, 7)`. -/
theorem spherePeak_9_17_10 : spherePeakI 9 17 10 = 3 ∧ spherePeakJ 9 17 10 = 7 := by
  rw [spherePeakI_def, spherePeakJ_def]; decide

/-- The antichain width of `sphere 9 17 10` is `1633632`. -/
theorem antichainWidth_sphere_9_17_10 : antichainWidth ↥(sphere 9 17 10) = 1633632 := by
  rw [antichainWidth_sphere_eq_choose 9 17 10 (by omega), spherePeak_9_17_10.1,
    spherePeak_9_17_10.2]; decide

/-- Sublayer `(4, 6)` has cardinality `1559376` while `(3, 7)` has cardinality `1633632` on
`sphere 9 17 10`. -/
theorem card_sublayer_9_17_four_six_lt_three_seven :
    (sublayer 9 17 4 6).card = 1559376 ∧ (sublayer 9 17 3 7).card = 1633632 := by
  rw [card_sublayer, card_sublayer]; decide

/-- **Divergence of ball and sphere largest height layers**: there exist `p, q, r : ℕ` with
`2 * r ≤ p + q` (witnessed by `(9, 17, 10)`) for which every maximum-cardinality height layer of
`↥(ball p q r)` is disjoint (as subsets of `Finset (Fin p ⊕ Fin q)`) from every
maximum-cardinality height layer of `↥(sphere p q r)`. -/
theorem exists_ball_largest_layer_ne_sphere_largest_layer :
    ∃ p q r : ℕ, 2 * r ≤ p + q ∧
      ∀ hB hS : ℕ,
        (heightLayer ↥(ball p q r) hB).card = maxHeightLayerCard ↥(ball p q r) →
        (heightLayer ↥(sphere p q r) hS).card = maxHeightLayerCard ↥(sphere p q r) →
        Disjoint ((heightLayer ↥(ball p q r) hB).image Subtype.val)
          ((heightLayer ↥(sphere p q r) hS).image Subtype.val) := by
  refine ⟨9, 17, 10, by omega, fun hB hS hhB hhS ↦ ?_⟩
  rw [maxHeightLayerCard_ball_9_17_10] at hhB
  rw [maxHeightLayerCard_sphere_eq_sublayer 9 17 10 (by omega), spherePeak_9_17_10.1,
    spherePeak_9_17_10.2, card_sublayer_9_17_four_six_lt_three_seven.2] at hhS
  have hhB20 : hB ∈ Finset.range 20 := Finset.mem_range.mpr (by
    by_contra hgt; have h0 := Finset.not_nonempty_iff_eq_empty.mp
      (mt (heightLayer_ball_nonempty_iff (p := 9) (q := 17) (r := 10) (h := hB)).mp
        (by rw [show min 10 9 + min 10 17 = 19 by rfl]; omega))
    rw [h0, Finset.card_empty] at hhB; omega)
  have rfl_B : hB = 11 := by
    rw [card_heightLayer_ball_eq_sum] at hhB; revert hhB; revert hB hhB20; decide
  have hhS9 : hS ≤ min 10 9 := by
    by_contra hgt; have h0 := Finset.eq_empty_iff_forall_notMem.mpr
      fun (x : ↥(sphere 9 17 10)) hx ↦ hgt (mem_heightLayer_sphere_iff.mp hx).1
    rw [h0, Finset.card_empty] at hhS; omega
  have hhS10 : hS ∈ Finset.range 10 :=
    Finset.mem_range.mpr (by rw [show min 10 9 = 9 by rfl] at hhS9; omega)
  have rfl_S : hS = 6 := by
    rw [card_heightLayer_sphere_eq 9 17 10 hS hhS9, card_sublayer] at hhS
    clear hhS9; revert hhS; revert hS hhS10; decide
  subst rfl_B rfl_S; rw [Finset.disjoint_left]; intro s hsB hsS
  obtain ⟨xB, hxB, rfl⟩ := Finset.mem_image.mp hsB
  obtain ⟨xS, hxS, hval⟩ := Finset.mem_image.mp hsS
  have hB_eq := mem_heightLayer_ball_iff.mp hxB
  obtain ⟨hSr, hSa⟩ := mem_sublayer_iff.mp (mem_heightLayer_sphere_iff.mp hxS).2
  rw [hval] at hSr hSa; rw [show min 10 9 = 9 by rfl] at hB_eq hSr hSa; omega

end LayerExamples

end Papers.arxiv_2403_09943
