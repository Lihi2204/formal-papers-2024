module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliette Favereau, Mathieu Hoyrup, "Local
   generation of tilings: the even bicolor Wang tilesets", arXiv:2411.08939,
   https://arxiv.org/abs/2411.08939. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08939.Defs
public import Papers.arxiv_2411_08939.TransitionsNotL1
public import Papers.arxiv_2411_08939.Section4Tilesets

import Mathlib.Tactic.FinCases

/-!
# The Zigzag Subshifts `Z`, `Z_0` and Non-`L^1` Theorem for All Seven Even Tilesets

This module completes Section 4 of `arXiv:2411.08939` under standard Lean axioms:
it constructs the two-dimensional zigzag subshift `Z` conjugate to `wangSubshift sec4T7`,
defines its weakly mixing weak factor `Z_0` (which weak factors onto `zBarSubshift`), and proves
that all seven symmetry classes `sec4T1`..`sec4T7` induce subshifts outside `L^1` (and hence
outside `L^0`).

## Main declarations

* `Papers.arxiv_2411_08939.zigzagSubshiftZ`, `zigzagSubshiftZ0`: the `ℤ^2`-subshifts of finite
  type `Z` (step-size `|n_{j+1} - n_j| = 1`) and `Z_0` (step-size `|n_{j+1} - n_j| ≤ 1`).
* `Papers.arxiv_2411_08939.zigzagSubshiftZ_equiv_sec4T7`: conjugacy `Z ≃ wangSubshift sec4T7`.
* `Papers.arxiv_2411_08939.weakFactor_zigzagZ_to_Z0`: weak factor map `Z → Z_0` via
  `φ(p) = 2 • p`.
* `Papers.arxiv_2411_08939.weakFactor_zBar_zigzagZ0`, `isWeaklyMixing_zigzagZ0`: `Z_0` weak
  factors onto `zBarSubshift` and is weakly mixing.
* `Papers.arxiv_2411_08939.not_inL1_sec4T1`..`not_inL1_sec4T7`,
  `Papers.arxiv_2411_08939.sec4_tilesets_not_inL1`,
  `Papers.arxiv_2411_08939.sec4_tilesets_not_inL0`: none of the seven tilesets `sec4T1`..`sec4T7`
  induce a subshift in `L^1` (or `L^0`).

## Source correspondence

* `arXiv:2411.08939` (`content2.tex`, Section 4, Theorem 4.2 and the `T_7` zigzag argument):
  complete formalization of `Z`, `Z_0`, the conjugacy `Z ≃ X_{T_7}`, and `X_{T_k} ∉ L^1` for all
  `k ∈ {1, …, 7}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_08939

open Set SymbolicDynamics.FullShift

/-! ### The Zigzag Subshift `Z` and Relaxed Zigzag Subshift `Z_0` -/

/-- The `ℤ^2`-subshift `Z` on `Bool` forbidding the horizontal `10` transition and the `2 × 2`
blocks `(1,1)/(0,0)`, `(0,0)/(1,1)`, `(0,1)/(0,1)`. Its configurations are the constant `false`
and `true` configurations together with step configurations `z(i, j) = (n_j ≤ i)` for sequences
`(n_j)_{j ∈ ℤ}` with `|n_{j+1} - n_j| = 1`. -/
def zigzagSubshiftZ : Subshift Bool (Zd 2) where
  carrier := {y : Zd 2 → Bool |
    (∀ i j : ℤ, y (vec2 i j) = true → y (vec2 (i + 1) j) = true) ∧
    (∀ i j : ℤ,
      ¬ (y (vec2 i (j + 1)) = true ∧ y (vec2 (i + 1) (j + 1)) = true ∧
         y (vec2 i j) = false ∧ y (vec2 (i + 1) j) = false) ∧
      ¬ (y (vec2 i (j + 1)) = false ∧ y (vec2 (i + 1) (j + 1)) = false ∧
         y (vec2 i j) = true ∧ y (vec2 (i + 1) j) = true) ∧
      ¬ (y (vec2 i (j + 1)) = false ∧ y (vec2 (i + 1) (j + 1)) = true ∧
         y (vec2 i j) = false ∧ y (vec2 (i + 1) j) = true))}
  isClosed := by
    let P1 : ℤ × ℤ → Set (Zd 2 → Bool) := fun p ↦
      {y | y (vec2 p.1 p.2) = false} ∪ {y | y (vec2 (p.1 + 1) p.2) = true}
    let B : Bool → Bool → Bool → Bool → ℤ × ℤ → Set (Zd 2 → Bool) := fun a b c d p ↦
      {y | y (vec2 p.1 (p.2 + 1)) = !a} ∪ {y | y (vec2 (p.1 + 1) (p.2 + 1)) = !b} ∪
      {y | y (vec2 p.1 p.2) = !c} ∪ {y | y (vec2 (p.1 + 1) p.2) = !d}
    have hBc : ∀ a b c d p, IsClosed (B a b c d p) := fun a b c d p ↦
      (((isClosed_eq (continuous_apply _) continuous_const).union
        (isClosed_eq (continuous_apply _) continuous_const)).union
        (isClosed_eq (continuous_apply _) continuous_const)).union
        (isClosed_eq (continuous_apply _) continuous_const)
    have hP1c : ∀ p, IsClosed (P1 p) := fun p ↦
      (isClosed_eq (continuous_apply _) continuous_const).union
        (isClosed_eq (continuous_apply _) continuous_const)
    have heq : {y : Zd 2 → Bool |
        (∀ i j : ℤ, y (vec2 i j) = true → y (vec2 (i + 1) j) = true) ∧
        (∀ i j : ℤ,
          ¬ (y (vec2 i (j + 1)) = true ∧ y (vec2 (i + 1) (j + 1)) = true ∧
             y (vec2 i j) = false ∧ y (vec2 (i + 1) j) = false) ∧
          ¬ (y (vec2 i (j + 1)) = false ∧ y (vec2 (i + 1) (j + 1)) = false ∧
             y (vec2 i j) = true ∧ y (vec2 (i + 1) j) = true) ∧
          ¬ (y (vec2 i (j + 1)) = false ∧ y (vec2 (i + 1) (j + 1)) = true ∧
             y (vec2 i j) = false ∧ y (vec2 (i + 1) j) = true))} =
        (⋂ p : ℤ × ℤ, P1 p) ∩
        (⋂ p : ℤ × ℤ, B true true false false p ∩
          B false false true true p ∩ B false true false true p) := by
      ext y
      simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_iInter, Prod.forall, P1, B, mem_union]
      refine and_congr (forall₂_congr fun i j ↦ by cases y (vec2 i j) <;> simp)
        (forall₂_congr fun i j ↦ ?_)
      cases y (vec2 i (j + 1)) <;> cases y (vec2 (i + 1) (j + 1)) <;>
        cases y (vec2 i j) <;> cases y (vec2 (i + 1) j) <;> simp
    rw [heq]
    exact (isClosed_iInter hP1c).inter
      (isClosed_iInter fun p ↦ ((hBc _ _ _ _ p).inter (hBc _ _ _ _ p)).inter (hBc _ _ _ _ p))
  mapsTo := fun g y ⟨h1, h2⟩ ↦ by
    have hs : ∀ a b : ℤ, shift g y (vec2 a b) = y (vec2 (g 0 + a) (g 1 + b)) := fun a b ↦ by
      rw [shift_apply]; congr 1; ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx]
    refine ⟨fun i j h ↦ ?_, fun i j ↦ ?_⟩
    · rw [hs] at h ⊢; rw [show g 0 + (i + 1) = g 0 + i + 1 by omega]; exact h1 _ _ h
    · simpa only [hs, show g 0 + (i + 1) = g 0 + i + 1 by omega,
        show g 1 + (j + 1) = g 1 + j + 1 by omega] using h2 (g 0 + i) (g 1 + j)

/-- Membership characterization for `zigzagSubshiftZ`. -/
@[simp, grind =] theorem mem_zigzagSubshiftZ_iff {y : Zd 2 → Bool} :
    y ∈ zigzagSubshiftZ ↔
      (∀ i j : ℤ, y (vec2 i j) = true → y (vec2 (i + 1) j) = true) ∧
      (∀ i j : ℤ,
        ¬ (y (vec2 i (j + 1)) = true ∧ y (vec2 (i + 1) (j + 1)) = true ∧
           y (vec2 i j) = false ∧ y (vec2 (i + 1) j) = false) ∧
        ¬ (y (vec2 i (j + 1)) = false ∧ y (vec2 (i + 1) (j + 1)) = false ∧
           y (vec2 i j) = true ∧ y (vec2 (i + 1) j) = true) ∧
        ¬ (y (vec2 i (j + 1)) = false ∧ y (vec2 (i + 1) (j + 1)) = true ∧
           y (vec2 i j) = false ∧ y (vec2 (i + 1) j) = true)) := Iff.rfl

/-- The relaxed zigzag `ℤ^2`-subshift `Z_0` on `Bool` forbidding horizontal `10` and the `2 × 2`
blocks `(1,1)/(0,0)` and `(0,0)/(1,1)`. Its configurations are constant `false`/`true` together
with step configurations `z(i, j) = (n_j ≤ i)` for sequences `(n_j)` with `|n_{j+1} - n_j| ≤ 1`. -/
def zigzagSubshiftZ0 : Subshift Bool (Zd 2) where
  carrier := {y : Zd 2 → Bool |
    (∀ i j : ℤ, y (vec2 i j) = true → y (vec2 (i + 1) j) = true) ∧
    (∀ i j : ℤ,
      ¬ (y (vec2 i (j + 1)) = true ∧ y (vec2 (i + 1) (j + 1)) = true ∧
         y (vec2 i j) = false ∧ y (vec2 (i + 1) j) = false) ∧
      ¬ (y (vec2 i (j + 1)) = false ∧ y (vec2 (i + 1) (j + 1)) = false ∧
         y (vec2 i j) = true ∧ y (vec2 (i + 1) j) = true))}
  isClosed := by
    let P1 : ℤ × ℤ → Set (Zd 2 → Bool) := fun p ↦
      {y | y (vec2 p.1 p.2) = false} ∪ {y | y (vec2 (p.1 + 1) p.2) = true}
    let B : Bool → Bool → Bool → Bool → ℤ × ℤ → Set (Zd 2 → Bool) := fun a b c d p ↦
      {y | y (vec2 p.1 (p.2 + 1)) = !a} ∪ {y | y (vec2 (p.1 + 1) (p.2 + 1)) = !b} ∪
      {y | y (vec2 p.1 p.2) = !c} ∪ {y | y (vec2 (p.1 + 1) p.2) = !d}
    have hBc : ∀ a b c d p, IsClosed (B a b c d p) := fun a b c d p ↦
      (((isClosed_eq (continuous_apply _) continuous_const).union
        (isClosed_eq (continuous_apply _) continuous_const)).union
        (isClosed_eq (continuous_apply _) continuous_const)).union
        (isClosed_eq (continuous_apply _) continuous_const)
    have hP1c : ∀ p, IsClosed (P1 p) := fun p ↦
      (isClosed_eq (continuous_apply _) continuous_const).union
        (isClosed_eq (continuous_apply _) continuous_const)
    have heq : {y : Zd 2 → Bool |
        (∀ i j : ℤ, y (vec2 i j) = true → y (vec2 (i + 1) j) = true) ∧
        (∀ i j : ℤ,
          ¬ (y (vec2 i (j + 1)) = true ∧ y (vec2 (i + 1) (j + 1)) = true ∧
             y (vec2 i j) = false ∧ y (vec2 (i + 1) j) = false) ∧
          ¬ (y (vec2 i (j + 1)) = false ∧ y (vec2 (i + 1) (j + 1)) = false ∧
             y (vec2 i j) = true ∧ y (vec2 (i + 1) j) = true))} =
        (⋂ p : ℤ × ℤ, P1 p) ∩
        (⋂ p : ℤ × ℤ, B true true false false p ∩ B false false true true p) := by
      ext y
      simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_iInter, Prod.forall, P1, B, mem_union]
      refine and_congr (forall₂_congr fun i j ↦ by cases y (vec2 i j) <;> simp)
        (forall₂_congr fun i j ↦ ?_)
      cases y (vec2 i (j + 1)) <;> cases y (vec2 (i + 1) (j + 1)) <;>
        cases y (vec2 i j) <;> cases y (vec2 (i + 1) j) <;> simp
    rw [heq]
    exact (isClosed_iInter hP1c).inter
      (isClosed_iInter fun p ↦ (hBc _ _ _ _ p).inter (hBc _ _ _ _ p))
  mapsTo := fun g y ⟨h1, h2⟩ ↦ by
    have hs : ∀ a b : ℤ, shift g y (vec2 a b) = y (vec2 (g 0 + a) (g 1 + b)) := fun a b ↦ by
      rw [shift_apply]; congr 1; ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx]
    refine ⟨fun i j h ↦ ?_, fun i j ↦ ?_⟩
    · rw [hs] at h ⊢; rw [show g 0 + (i + 1) = g 0 + i + 1 by omega]; exact h1 _ _ h
    · simpa only [hs, show g 0 + (i + 1) = g 0 + i + 1 by omega,
        show g 1 + (j + 1) = g 1 + j + 1 by omega] using h2 (g 0 + i) (g 1 + j)

/-- Membership characterization for `zigzagSubshiftZ0`. -/
@[simp, grind =] theorem mem_zigzagSubshiftZ0_iff {y : Zd 2 → Bool} :
    y ∈ zigzagSubshiftZ0 ↔
      (∀ i j : ℤ, y (vec2 i j) = true → y (vec2 (i + 1) j) = true) ∧
      (∀ i j : ℤ,
        ¬ (y (vec2 i (j + 1)) = true ∧ y (vec2 (i + 1) (j + 1)) = true ∧
           y (vec2 i j) = false ∧ y (vec2 (i + 1) j) = false) ∧
        ¬ (y (vec2 i (j + 1)) = false ∧ y (vec2 (i + 1) (j + 1)) = false ∧
           y (vec2 i j) = true ∧ y (vec2 (i + 1) j) = true)) := Iff.rfl

/-- Step configuration in `Z` / `Z_0` determined by a sequence `n : ℤ → ℤ` of row transition
positions. -/
def zigzagStep (n : ℤ → ℤ) : Zd 2 → Bool := fun p ↦ decide (n (p 1) ≤ p 0)

@[simp, grind =] theorem zigzagStep_apply (n : ℤ → ℤ) (p : Zd 2) :
    zigzagStep n p = decide (n (p 1) ≤ p 0) := rfl

theorem zigzagStep_mem_Z {n : ℤ → ℤ} (hn : ∀ j : ℤ, (n (j + 1) - n j).natAbs = 1) :
    zigzagStep n ∈ zigzagSubshiftZ := by
  rw [mem_zigzagSubshiftZ_iff]
  refine ⟨fun i j hi ↦ ?_, fun i j ↦ ?_⟩
  · change decide (n j ≤ i) = true at hi
    change decide (n j ≤ i + 1) = true
    rw [decide_eq_true_eq] at hi ⊢; omega
  · have hstep := hn j
    change ¬ (decide (n (j + 1) ≤ i) = true ∧ decide (n (j + 1) ≤ i + 1) = true ∧
        decide (n j ≤ i) = false ∧ decide (n j ≤ i + 1) = false) ∧
      ¬ (decide (n (j + 1) ≤ i) = false ∧ decide (n (j + 1) ≤ i + 1) = false ∧
        decide (n j ≤ i) = true ∧ decide (n j ≤ i + 1) = true) ∧
      ¬ (decide (n (j + 1) ≤ i) = false ∧ decide (n (j + 1) ≤ i + 1) = true ∧
        decide (n j ≤ i) = false ∧ decide (n j ≤ i + 1) = true)
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]; omega

theorem zigzagStep_mem_Z0 {n : ℤ → ℤ} (hn : ∀ j : ℤ, (n (j + 1) - n j).natAbs ≤ 1) :
    zigzagStep n ∈ zigzagSubshiftZ0 := by
  rw [mem_zigzagSubshiftZ0_iff]
  refine ⟨fun i j hi ↦ ?_, fun i j ↦ ?_⟩
  · change decide (n j ≤ i) = true at hi
    change decide (n j ≤ i + 1) = true
    rw [decide_eq_true_eq] at hi ⊢; omega
  · have hstep := hn j
    change ¬ (decide (n (j + 1) ≤ i) = true ∧ decide (n (j + 1) ≤ i + 1) = true ∧
        decide (n j ≤ i) = false ∧ decide (n j ≤ i + 1) = false) ∧
      ¬ (decide (n (j + 1) ≤ i) = false ∧ decide (n (j + 1) ≤ i + 1) = false ∧
        decide (n j ≤ i) = true ∧ decide (n j ≤ i + 1) = true)
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]; omega

theorem zigzagConstFalse_mem_Z : (fun _ : Zd 2 ↦ false) ∈ zigzagSubshiftZ :=
  ⟨fun _ _ h ↦ Bool.noConfusion h, fun _ _ ↦ by simp⟩

theorem zigzagConstTrue_mem_Z : (fun _ : Zd 2 ↦ true) ∈ zigzagSubshiftZ :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ by simp⟩

theorem zigzagConstFalse_mem_Z0 : (fun _ : Zd 2 ↦ false) ∈ zigzagSubshiftZ0 :=
  ⟨fun _ _ h ↦ Bool.noConfusion h, fun _ _ ↦ by simp⟩

theorem zigzagConstTrue_mem_Z0 : (fun _ : Zd 2 ↦ true) ∈ zigzagSubshiftZ0 :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ by simp⟩

/-- Complete classification of configurations in `zigzagSubshiftZ0`: all-`false`, all-`true`, or
`zigzagStep n` for a sequence `n : ℤ → ℤ` with `|n(j + 1) - n(j)| ≤ 1`. -/
theorem mem_zigzagSubshiftZ0_cases {y : Zd 2 → Bool} (hy : y ∈ zigzagSubshiftZ0) :
    y = (fun _ ↦ false) ∨ y = (fun _ ↦ true) ∨
      ∃ n : ℤ → ℤ, (∀ j : ℤ, (n (j + 1) - n j).natAbs ≤ 1) ∧ y = zigzagStep n := by
  have hrow_mem : ∀ j : ℤ, (fun q : Zd 1 ↦ y (vec2 (q 0) j)) ∈ zBarSubshift := fun j ↦ by
    rw [mem_zBarSubshift_iff]; intro i hi; exact hy.1 i j hi
  have hadj : ∀ j : ℤ,
      ((∀ i, y (vec2 i j) = false) → (∀ i, y (vec2 i (j + 1)) = false)) ∧
      ((∀ i, y (vec2 i (j + 1)) = false) → (∀ i, y (vec2 i j) = false)) ∧
      ((∀ i, y (vec2 i j) = true) → (∀ i, y (vec2 i (j + 1)) = true)) ∧
      ((∀ i, y (vec2 i (j + 1)) = true) → (∀ i, y (vec2 i j) = true)) := fun j ↦ by
    refine ⟨fun hF i ↦ ?_, fun hF i ↦ ?_, fun hT i ↦ ?_, fun hT i ↦ ?_⟩
    · by_contra hne
      have ht : y (vec2 i (j + 1)) = true := by cases h : y (vec2 i (j + 1)) <;> simp_all
      exact (hy.2 i j).1 ⟨ht, hy.1 i (j + 1) ht, hF i, hF (i + 1)⟩
    · by_contra hne
      have ht : y (vec2 i j) = true := by cases h : y (vec2 i j) <;> simp_all
      exact (hy.2 i j).2 ⟨hF i, hF (i + 1), ht, hy.1 i j ht⟩
    · by_contra hne
      have hf : y (vec2 i (j + 1)) = false := by cases h : y (vec2 i (j + 1)) <;> simp_all
      have hf' : y (vec2 (i - 1) (j + 1)) = false :=
        mem_zBarSubshift_false_mono (hrow_mem (j + 1)) (by omega : i - 1 ≤ i) hf
      have hbad := (hy.2 (i - 1) j).2
      rw [show i - 1 + 1 = i by omega] at hbad
      exact hbad ⟨hf', hf, hT (i - 1), hT i⟩
    · by_contra hne
      have hf : y (vec2 i j) = false := by cases h : y (vec2 i j) <;> simp_all
      have hf' : y (vec2 (i - 1) j) = false :=
        mem_zBarSubshift_false_mono (hrow_mem j) (by omega : i - 1 ≤ i) hf
      have hbad := (hy.2 (i - 1) j).1
      rw [show i - 1 + 1 = i by omega] at hbad
      exact hbad ⟨hT (i - 1), hT i, hf', hf⟩
  have hprop_all : ∀ P : ℤ → Prop, (∀ j, P j → P (j + 1)) → (∀ j, P (j + 1) → P j) →
      P 0 → ∀ j : ℤ, P j := fun P hup hdn h0 j ↦ by
    by_cases hj : 0 ≤ j
    · suffices ∀ k : ℕ, P (k : ℤ) by simpa [Int.toNat_of_nonneg hj] using this j.toNat
      intro k; induction k with
      | zero => exact h0
      | succ k ih => exact hup k ih
    · suffices ∀ k : ℕ, P (-(k : ℤ)) by
        have h := this (-j).toNat; rwa [Int.toNat_of_nonneg (by omega), neg_neg] at h
      intro k; induction k with
      | zero => simpa using h0
      | succ k ih =>
        apply hdn (-((k + 1 : ℕ) : ℤ))
        rwa [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by omega]
  rcases mem_zBarSubshift_cases (hrow_mem 0) with h0F | h0T | ⟨m₀, h0S⟩
  · refine Or.inl (funext fun p ↦ ?_)
    have hall : ∀ j i : ℤ, y (vec2 i j) = false :=
      hprop_all (fun j ↦ ∀ i, y (vec2 i j) = false) (fun j ↦ (hadj j).1) (fun j ↦ (hadj j).2.1)
        fun i ↦ congrFun h0F (vec1 i)
    rw [← eta_vec2 p]; exact hall (p 1) (p 0)
  · refine Or.inr (Or.inl (funext fun p ↦ ?_))
    have hall : ∀ j i : ℤ, y (vec2 i j) = true :=
      hprop_all (fun j ↦ ∀ i, y (vec2 i j) = true) (fun j ↦ (hadj j).2.2.1) (fun j ↦ (hadj j).2.2.2)
        fun i ↦ congrFun h0T (vec1 i)
    rw [← eta_vec2 p]; exact hall (p 1) (p 0)
  · have hrow_step : ∀ j : ℤ, ∃ m : ℤ, ∀ i : ℤ, y (vec2 i j) = decide (m ≤ i) := by
      intro j
      rcases mem_zBarSubshift_cases (hrow_mem j) with hjF | hjT | ⟨m, hjS⟩
      · exfalso
        have hF0 : ∀ i, y (vec2 i 0) = false := by
          have hall := hprop_all (fun k ↦ ∀ i, y (vec2 i (j + k)) = false)
            (fun k hk ↦ by rw [show j + (k + 1) = j + k + 1 by omega]; exact (hadj (j + k)).1 hk)
            (fun k hk ↦ (hadj (j + k)).2.1 (by rwa [show j + k + 1 = j + (k + 1) by omega]))
            (fun i ↦ by simpa using congrFun hjF (vec1 i)) (-j)
          intro i; simpa using hall i
        have ht0 : y (vec2 m₀ 0) = decide (m₀ ≤ m₀) := congrFun h0S (vec1 m₀)
        rw [hF0 m₀, decide_eq_true (le_refl _)] at ht0; cases ht0
      · exfalso
        have hT0 : ∀ i, y (vec2 i 0) = true := by
          have hall := hprop_all (fun k ↦ ∀ i, y (vec2 i (j + k)) = true)
            (fun k hk ↦ by
              rw [show j + (k + 1) = j + k + 1 by omega]; exact (hadj (j + k)).2.2.1 hk)
            (fun k hk ↦ (hadj (j + k)).2.2.2 (by rwa [show j + k + 1 = j + (k + 1) by omega]))
            (fun i ↦ by simpa using congrFun hjT (vec1 i)) (-j)
          intro i; simpa using hall i
        have hf0 : y (vec2 (m₀ - 1) 0) = decide (m₀ ≤ m₀ - 1) := congrFun h0S (vec1 (m₀ - 1))
        rw [hT0 (m₀ - 1), decide_eq_false (by omega : ¬ m₀ ≤ m₀ - 1)] at hf0; cases hf0
      · exact ⟨m, fun i ↦ congrFun hjS (vec1 i)⟩
    choose n hn_eq using hrow_step
    refine Or.inr (Or.inr ⟨n, fun j ↦ ?_, funext fun p ↦ ?_⟩)
    · by_contra hgt
      rcases (by omega : n (j + 1) + 2 ≤ n j ∨ n j + 2 ≤ n (j + 1)) with h1 | h2
      · have hbad := (hy.2 (n (j + 1)) j).1
        rw [hn_eq (j + 1), hn_eq (j + 1), hn_eq j, hn_eq j] at hbad
        exact hbad ⟨decide_eq_true (by omega), decide_eq_true (by omega),
          decide_eq_false (by omega), decide_eq_false (by omega)⟩
      · have hbad := (hy.2 (n j) j).2
        rw [hn_eq (j + 1), hn_eq (j + 1), hn_eq j, hn_eq j] at hbad
        exact hbad ⟨decide_eq_false (by omega), decide_eq_false (by omega),
          decide_eq_true (by omega), decide_eq_true (by omega)⟩
    · rw [← eta_vec2 p, zigzagStep_apply, vec2_zero_idx, vec2_one_idx]; exact hn_eq (p 1) (p 0)

/-- Complete classification of configurations in `zigzagSubshiftZ`: all-`false`, all-`true`, or
`zigzagStep n` with `|n(j + 1) - n(j)| = 1`. -/
theorem mem_zigzagSubshiftZ_cases {y : Zd 2 → Bool} (hy : y ∈ zigzagSubshiftZ) :
    y = (fun _ ↦ false) ∨ y = (fun _ ↦ true) ∨
      ∃ n : ℤ → ℤ, (∀ j : ℤ, (n (j + 1) - n j).natAbs = 1) ∧ y = zigzagStep n := by
  have hy0 : y ∈ zigzagSubshiftZ0 := ⟨hy.1, fun i j ↦ ⟨(hy.2 i j).1, (hy.2 i j).2.1⟩⟩
  rcases mem_zigzagSubshiftZ0_cases hy0 with hF | hT | ⟨n, hn, rfl⟩
  · exact Or.inl hF
  · exact Or.inr (Or.inl hT)
  · refine Or.inr (Or.inr ⟨n, fun j ↦ ?_, rfl⟩)
    have hle := hn j
    by_contra hne
    have heq : n (j + 1) = n j := by omega
    have hbad := (hy.2 (n j - 1) j).2.2
    simp only [zigzagStep_apply, vec2_zero_idx, vec2_one_idx, heq] at hbad
    exact hbad ⟨decide_eq_false (by omega), decide_eq_true (by omega),
      decide_eq_false (by omega), decide_eq_true (by omega)⟩

/-! ### Conjugacy Between `zigzagSubshiftZ` and `wangSubshift sec4T7` -/

/-- Local rule `F : Z → X_{T_7}` assigning to each cell `p` the tile whose four edges are the
conjunctions of the corresponding adjacent corner bits in the `2 × 2` window at `p`. -/
def zigzagToT7 (y : Zd 2 → Bool) (p : Zd 2) : BicolorTile where
  left := y p && y (p + vec2 0 1)
  top := y (p + vec2 0 1) && y (p + vec2 1 1)
  right := y (p + vec2 1 0) && y (p + vec2 1 1)
  bottom := y p && y (p + vec2 1 0)

/-- Inverse local rule `G : X_{T_7} → Z` extracting the bottom edge color at each cell. -/
def t7ToZigzag (x : Zd 2 → BicolorTile) (p : Zd 2) : Bool := (x p).bottom

private theorem zigzagToT7_mem {y : Zd 2 → Bool} (hy : y ∈ zigzagSubshiftZ) :
    zigzagToT7 y ∈ wangSubshift (sec4T7 : Set BicolorTile) := by
  rw [mem_wangSubshift_iff, isValidWangConfig_iff]
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · have h1 := hy.1 (p 0) (p 1)
    have h2 := hy.1 (p 0) (p 1 + 1)
    have h3 := hy.2 (p 0) (p 1)
    have hp00 : vec2 (p 0) (p 1) = p := eta_vec2 p
    have hp10 : vec2 (p 0 + 1) (p 1) = p + vec2 1 0 := by
      ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx]
    have hp01 : vec2 (p 0) (p 1 + 1) = p + vec2 0 1 := by
      ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx]
    have hp11 : vec2 (p 0 + 1) (p 1 + 1) = p + vec2 1 1 := by
      ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx]
    rw [hp00, hp10] at h1
    rw [hp01, hp11] at h2
    rw [hp00, hp10, hp01, hp11] at h3
    simp only [Finset.mem_coe, sec4T7, Finset.mem_insert, Finset.mem_singleton, zigzagToT7]
    cases ha : y p <;> cases hb : y (p + vec2 1 0) <;>
      cases hc : y (p + vec2 0 1) <;> cases hd : y (p + vec2 1 1)
    all_goals first | decide | simp_all
  · change (y (p + vec2 1 0) && y (p + vec2 1 1)) =
      (y (p + vec2 1 0) && y (p + vec2 1 0 + vec2 0 1))
    have heq : p + vec2 1 0 + vec2 0 1 = p + vec2 1 1 := by
      ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx]
    rw [heq]
  · change (y (p + vec2 0 1) && y (p + vec2 1 1)) =
      (y (p + vec2 0 1) && y (p + vec2 0 1 + vec2 1 0))
    have heq : p + vec2 0 1 + vec2 1 0 = p + vec2 1 1 := by
      ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx]
    rw [heq]

private theorem t7ToZigzag_mem {x : Zd 2 → BicolorTile}
    (hx : x ∈ wangSubshift (sec4T7 : Set BicolorTile)) :
    t7ToZigzag x ∈ zigzagSubshiftZ := by
  rw [mem_wangSubshift_iff, isValidWangConfig_iff] at hx
  rw [mem_zigzagSubshiftZ_iff]
  have hpair : ∀ i j : ℤ,
      ((x (vec2 i j)).bottom = true → (x (vec2 (i + 1) j)).bottom = true) ∧
      ¬ ((x (vec2 i (j + 1))).bottom = true ∧ (x (vec2 (i + 1) (j + 1))).bottom = true ∧
         (x (vec2 i j)).bottom = false ∧ (x (vec2 (i + 1) j)).bottom = false) ∧
      ¬ ((x (vec2 i (j + 1))).bottom = false ∧ (x (vec2 (i + 1) (j + 1))).bottom = false ∧
         (x (vec2 i j)).bottom = true ∧ (x (vec2 (i + 1) j)).bottom = true) ∧
      ¬ ((x (vec2 i (j + 1))).bottom = false ∧ (x (vec2 (i + 1) (j + 1))).bottom = true ∧
         (x (vec2 i j)).bottom = false ∧ (x (vec2 (i + 1) j)).bottom = true) := by
    intro i j
    have htop1 : (x (vec2 i (j + 1))).bottom = (x (vec2 i j)).top := by
      have hv := hx.2.2 (vec2 i j); rw [← vec2_add, add_zero] at hv; exact hv.symm
    have htop2 : (x (vec2 (i + 1) (j + 1))).bottom = (x (vec2 (i + 1) j)).top := by
      have hv := hx.2.2 (vec2 (i + 1) j); rw [← vec2_add, add_zero] at hv; exact hv.symm
    have hmatch : (x (vec2 i j)).right = (x (vec2 (i + 1) j)).left := by
      have hh := hx.2.1 (vec2 i j); rwa [← vec2_add, add_zero] at hh
    rw [htop1, htop2]
    have ht1 := hx.1 (vec2 i j)
    have ht2 := hx.1 (vec2 (i + 1) j)
    simp only [Finset.mem_coe, sec4T7, Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
    rcases ht1 with h1 | h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2 | h2 <;>
      rw [h1, h2] at hmatch ⊢ <;> first | decide | cases hmatch
  exact ⟨fun i j ↦ (hpair i j).1, fun i j ↦ (hpair i j).2⟩

private theorem t7ToZigzag_zigzagToT7 {y : Zd 2 → Bool} (hy : y ∈ zigzagSubshiftZ) :
    t7ToZigzag (zigzagToT7 y) = y := by
  funext p
  change (y p && y (p + vec2 1 0)) = y p
  have h1 := hy.1 (p 0) (p 1)
  have hp00 : vec2 (p 0) (p 1) = p := eta_vec2 p
  have hp10 : vec2 (p 0 + 1) (p 1) = p + vec2 1 0 := by
    ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx]
  rw [hp00, hp10] at h1
  cases ha : y p <;> simp_all

private theorem zigzagToT7_t7ToZigzag {x : Zd 2 → BicolorTile}
    (hx : x ∈ wangSubshift (sec4T7 : Set BicolorTile)) :
    zigzagToT7 (t7ToZigzag x) = x := by
  rw [mem_wangSubshift_iff, isValidWangConfig_iff] at hx
  funext p
  have htop1 : (x (p + vec2 0 1)).bottom = (x p).top := (hx.2.2 p).symm
  have htop2 : (x (p + vec2 1 1)).bottom = (x (p + vec2 1 0)).top := by
    have hv := hx.2.2 (p + vec2 1 0)
    have heq : p + vec2 1 0 + vec2 0 1 = p + vec2 1 1 := by
      ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx]
    rw [heq] at hv; exact hv.symm
  have hmatch : (x p).right = (x (p + vec2 1 0)).left := hx.2.1 p
  have ht1 := hx.1 p
  have ht2 := hx.1 (p + vec2 1 0)
  simp only [Finset.mem_coe, sec4T7, Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
  change WangTile.mk ((x p).bottom && (x (p + vec2 0 1)).bottom)
      ((x (p + vec2 0 1)).bottom && (x (p + vec2 1 1)).bottom)
      ((x (p + vec2 1 0)).bottom && (x (p + vec2 1 1)).bottom)
      ((x p).bottom && (x (p + vec2 1 0)).bottom) = x p
  rw [htop1, htop2]
  rcases ht1 with h1 | h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] at hmatch ⊢ <;> first | rfl | cases hmatch

/-- Conjugacy between `zigzagSubshiftZ` and `wangSubshift sec4T7`. -/
def zigzagSubshiftZ_equiv_sec4T7 :
    SubshiftEquiv zigzagSubshiftZ (wangSubshift (sec4T7 : Set BicolorTile)) where
  toFun y := ⟨zigzagToT7 y.1, by exact zigzagToT7_mem y.2⟩
  invFun x := ⟨t7ToZigzag x.1, by exact t7ToZigzag_mem x.2⟩
  left_inv y := by exact Subtype.ext (t7ToZigzag_zigzagToT7 y.2)
  right_inv x := by exact Subtype.ext (zigzagToT7_t7ToZigzag x.2)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun p ↦ ?_) _
    have h0 : Continuous fun y : zigzagSubshiftZ ↦ y.1 p :=
      (continuous_apply p).comp continuous_subtype_val
    have h1 : Continuous fun y : zigzagSubshiftZ ↦ y.1 (p + vec2 1 0) :=
      (continuous_apply (p + vec2 1 0)).comp continuous_subtype_val
    have h2 : Continuous fun y : zigzagSubshiftZ ↦ y.1 (p + vec2 0 1) :=
      (continuous_apply (p + vec2 0 1)).comp continuous_subtype_val
    have h3 : Continuous fun y : zigzagSubshiftZ ↦ y.1 (p + vec2 1 1) :=
      (continuous_apply (p + vec2 1 1)).comp continuous_subtype_val
    let g : ((Bool × Bool) × (Bool × Bool)) → BicolorTile := fun q ↦
      ⟨q.1.1 && q.2.1, q.2.1 && q.2.2, q.1.2 && q.2.2, q.1.1 && q.1.2⟩
    exact (continuous_of_discreteTopology (f := g)).comp ((h0.prodMk h1).prodMk (h2.prodMk h3))
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun p ↦ ?_) _
    exact (continuous_of_discreteTopology (f := fun t : BicolorTile ↦ t.bottom)).comp
      ((continuous_apply p).comp continuous_subtype_val)
  map_shift' g y := by
    refine Subtype.ext <| funext fun p ↦ ?_
    change WangTile.mk
        (y.1 (g + p) && y.1 (g + (p + vec2 0 1)))
        (y.1 (g + (p + vec2 0 1)) && y.1 (g + (p + vec2 1 1)))
        (y.1 (g + (p + vec2 1 0)) && y.1 (g + (p + vec2 1 1)))
        (y.1 (g + p) && y.1 (g + (p + vec2 1 0))) =
      WangTile.mk
        (y.1 (g + p) && y.1 (g + p + vec2 0 1))
        (y.1 (g + p + vec2 0 1) && y.1 (g + p + vec2 1 1))
        (y.1 (g + p + vec2 1 0) && y.1 (g + p + vec2 1 1))
        (y.1 (g + p) && y.1 (g + p + vec2 1 0))
    simp [add_assoc]

/-! ### Weak Factor Map `Z → Z_0`, Weak Factor `Z_0 → \overline{ℤ}`, and Weak Mixing of `Z_0` -/

private def mul2Hom : Zd 2 →+ Zd 2 where
  toFun p := vec2 (2 * p 0) (2 * p 1)
  map_zero' := by ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx]
  map_add' p q := by ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx] <;> omega

/-- Weak factor map from `zigzagSubshiftZ` onto `zigzagSubshiftZ0` given by subsampling on the
even sublattice `(i, j) ↦ y(2i + 1, 2j)`, which maps a transition sequence `(n_j)` to
`n'_j = ⌊n_{2j} / 2⌋` and intertwines shifts via `φ(p) = 2 • p`. -/
theorem weakFactor_zigzagZ_to_Z0 :
    IsSubshiftWeakFactor zigzagSubshiftZ zigzagSubshiftZ0 := by
  let sub : (Zd 2 → Bool) → (Zd 2 → Bool) := fun y p ↦ y (vec2 (2 * p 0 + 1) (2 * p 1))
  have hmem : ∀ y : zigzagSubshiftZ, sub y.1 ∈ zigzagSubshiftZ0 := fun y ↦ by
    rcases mem_zigzagSubshiftZ_cases y.2 with hF | hT | ⟨n, hn, hy⟩
    · have heq : sub y.1 = fun _ ↦ false := funext fun p ↦ by simp [sub, hF]
      rw [heq]; exact zigzagConstFalse_mem_Z0
    · have heq : sub y.1 = fun _ ↦ true := funext fun p ↦ by simp [sub, hT]
      rw [heq]; exact zigzagConstTrue_mem_Z0
    · let n' : ℤ → ℤ := fun j ↦ n (2 * j) / 2
      have hn' : ∀ j : ℤ, (n' (j + 1) - n' j).natAbs ≤ 1 := fun j ↦ by
        have h1 := hn (2 * j)
        have h2 := hn (2 * j + 1)
        have hdiff : (n (2 * (j + 1)) - n (2 * j)).natAbs ≤ 2 := by
          have : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
          rw [this]; omega
        dsimp only [n']; omega
      have heq : sub y.1 = zigzagStep n' := funext fun p ↦ by
        dsimp only [sub]; rw [hy]
        change decide (n (2 * p 1) ≤ 2 * p 0 + 1) = decide (n (2 * p 1) / 2 ≤ p 0)
        by_cases h : n (2 * p 1) ≤ 2 * p 0 + 1
        · rw [decide_eq_true h, decide_eq_true (by omega : n (2 * p 1) / 2 ≤ p 0)]
        · rw [decide_eq_false h, decide_eq_false (by omega : ¬ n (2 * p 1) / 2 ≤ p 0)]
      rw [heq]; exact zigzagStep_mem_Z0 hn'
  let f : zigzagSubshiftZ → zigzagSubshiftZ0 := fun y ↦ ⟨sub y.1, hmem y⟩
  have hf_cont : Continuous f := Continuous.subtype_mk (continuous_pi fun p ↦
    (continuous_apply (vec2 (2 * p 0 + 1) (2 * p 1))).comp continuous_subtype_val) _
  refine ⟨f, mul2Hom, hf_cont, fun z ↦ ?_, fun g y ↦ Subtype.ext <| funext fun p ↦ ?_⟩
  · rcases mem_zigzagSubshiftZ0_cases z.2 with hzF | hzT | ⟨m, hm, hz⟩
    · refine ⟨⟨fun _ ↦ false, zigzagConstFalse_mem_Z⟩, Subtype.ext <| funext fun p ↦ ?_⟩
      rw [hzF]
    · refine ⟨⟨fun _ ↦ true, zigzagConstTrue_mem_Z⟩, Subtype.ext <| funext fun p ↦ ?_⟩
      rw [hzT]
    · let n : ℤ → ℤ := fun k ↦
        if k % 2 = 0 then 2 * m (k / 2)
        else if m (k / 2 + 1) = m (k / 2) + 1 then 2 * m (k / 2) + 1
        else if m (k / 2 + 1) = m (k / 2) - 1 then 2 * m (k / 2) - 1
        else 2 * m (k / 2) + 1
      have hn : ∀ k : ℤ, (n (k + 1) - n k).natAbs = 1 := fun k ↦ by
        dsimp only [n]
        by_cases hev : k % 2 = 0
        · have hodd : (k + 1) % 2 ≠ 0 := by omega
          have hdiv : (k + 1) / 2 = k / 2 := by omega
          rw [ite_eq_left hev, ite_eq_right hodd, hdiv]
          split_ifs <;> omega
        · have hodd : (k + 1) % 2 = 0 := by omega
          have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
          have hstep := hm (k / 2)
          rw [ite_eq_right hev, ite_eq_left hodd, hdiv]
          split_ifs <;> omega
      refine ⟨⟨zigzagStep n, zigzagStep_mem_Z hn⟩, Subtype.ext <| funext fun p ↦ ?_⟩
      rw [hz]
      change decide (n (2 * p 1) ≤ 2 * p 0 + 1) = decide (m (p 1) ≤ p 0)
      have hev : (2 * p 1) % 2 = 0 := by omega
      have hdiv : (2 * p 1) / 2 = p 1 := by omega
      have hnv : n (2 * p 1) = 2 * m (p 1) := by dsimp only [n]; rw [ite_eq_left hev, hdiv]
      rw [hnv]
      by_cases h : m (p 1) ≤ p 0
      · rw [decide_eq_true h, decide_eq_true (by omega : 2 * m (p 1) ≤ 2 * p 0 + 1)]
      · rw [decide_eq_false h, decide_eq_false (by omega : ¬ 2 * m (p 1) ≤ 2 * p 0 + 1)]
  · change y.1 (vec2 (2 * (g 0 + p 0) + 1) (2 * (g 1 + p 1))) =
      y.1 (vec2 (2 * g 0) (2 * g 1) + vec2 (2 * p 0 + 1) (2 * p 1))
    rw [← vec2_add]
    exact congrArg y.1 (by ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx] <;> omega)

private def row0HomZ0 : Zd 1 →+ Zd 2 where
  toFun p := vec2 (p 0) 0
  map_zero' := vec2_zero
  map_add' p q := by simpa using vec2_add (p 0) 0 (q 0) 0

/-- `zigzagSubshiftZ0` has `zBarSubshift` as a weak factor via extraction of row `0`. -/
theorem weakFactor_zBar_zigzagZ0 :
    IsSubshiftWeakFactor zigzagSubshiftZ0 zBarSubshift := by
  have hmem : ∀ y : zigzagSubshiftZ0, (fun q : Zd 1 ↦ y.1 (vec2 (q 0) 0)) ∈ zBarSubshift :=
    fun y ↦ by rw [mem_zBarSubshift_iff]; intro i hi; exact y.2.1 i 0 hi
  let g : zigzagSubshiftZ0 → zBarSubshift := fun y ↦ ⟨fun q ↦ y.1 (vec2 (q 0) 0), hmem y⟩
  have hg_cont : Continuous g := Continuous.subtype_mk (continuous_pi fun q ↦
    (continuous_apply (vec2 (q 0) 0)).comp continuous_subtype_val) _
  refine ⟨g, row0HomZ0, hg_cont, fun z ↦ ?_, fun p y ↦ Subtype.ext <| funext fun q ↦ ?_⟩
  · rcases mem_zBarSubshift_cases z.2 with hzF | hzT | ⟨m, hz⟩
    · exact ⟨⟨fun _ ↦ false, zigzagConstFalse_mem_Z0⟩, Subtype.ext <| funext fun q ↦ by rw [hzF]⟩
    · exact ⟨⟨fun _ ↦ true, zigzagConstTrue_mem_Z0⟩, Subtype.ext <| funext fun q ↦ by rw [hzT]⟩
    · refine ⟨⟨zigzagStep (fun _ ↦ m), zigzagStep_mem_Z0 (fun _ ↦ by simp)⟩,
        Subtype.ext <| funext fun q ↦ ?_⟩
      rw [hz]; rfl
  · change y.1 (vec2 (p 0 + q 0) 0) = y.1 (vec2 (p 0) 0 + vec2 (q 0) 0)
    rw [← vec2_add, add_zero]

/-- Helper: given any `a, b : ℤ` and `k : ℕ` with `|b - a| ≤ k`, there exists a sequence
`s : ℤ → ℤ` with `s 0 = a`, `s k = b`, and `|s (j + 1) - s j| ≤ 1` for all `j : ℤ`. -/
private theorem exists_lipschitz_bridge (a b : ℤ) (k : ℕ) (hk : (b - a).natAbs ≤ k) :
    ∃ s : ℤ → ℤ, s 0 = a ∧ s (k : ℤ) = b ∧ ∀ j : ℤ, (s (j + 1) - s j).natAbs ≤ 1 := by
  let s : ℤ → ℤ := fun j ↦
    if j ≤ 0 then a
    else if a ≤ b then min b (a + j)
    else max b (a - j)
  refine ⟨s, by simp [s], ?_, fun j ↦ ?_⟩
  · dsimp only [s]; split_ifs <;> omega
  · dsimp only [s]; split_ifs <;> omega

/-- `zigzagSubshiftZ0` is weakly mixing: for every `m ≥ 1`, the cubes `S_m` and
`(0, 2m - 1) + S_m` are independent. -/
theorem isWeaklyMixing_zigzagZ0 : IsWeaklyMixing zigzagSubshiftZ0 := by
  refine isWeaklyMixing_of_forall_cubeS_independent (by omega) fun m hm ↦ ?_
  let off : Zd 2 := vec2 0 (2 * (m : ℤ) - 1)
  have hdisj : Disjoint (cubeS 2 m : Set (Zd 2)) (shiftSet off (cubeS 2 m : Set (Zd 2))) :=
    Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      have h1 := mem_cubeS_iff.mp (Finset.mem_coe.mp hp₁) 1
      have h2 := mem_cubeS_iff.mp (Finset.mem_coe.mp (mem_shiftSet_iff.mp hp₂)) 1
      have hsub : (p - off) 1 = p 1 - (2 * (m : ℤ) - 1) := rfl
      rw [hsub] at h2; omega
  refine ⟨off, hdisj, fun π₁ π₂ ⟨x₁, hx₁, hπ₁⟩ ⟨x₂, hx₂, hπ₂⟩ ↦ ?_⟩
  have hclamp : ∀ x ∈ zigzagSubshiftZ0,
      ∃ n : ℤ → ℤ, (∀ j, (n (j + 1) - n j).natAbs ≤ 1) ∧
        (∀ j, 0 ≤ n j ∧ n j ≤ (m : ℤ)) ∧
        ∀ p : Zd 2, 0 ≤ p 0 → p 0 < (m : ℤ) → zigzagStep n p = x p := by
    intro x hx
    rcases mem_zigzagSubshiftZ0_cases hx with rfl | rfl | ⟨n, hn, rfl⟩
    · exact ⟨fun _ ↦ (m : ℤ), fun _ ↦ by simp, fun _ ↦ ⟨Int.natCast_nonneg m, le_refl _⟩,
        fun p _ hp0 ↦ by simp [zigzagStep, show ¬ (m : ℤ) ≤ p 0 by omega]⟩
    · exact ⟨fun _ ↦ 0, fun _ ↦ by simp, fun _ ↦ ⟨le_refl _, Int.natCast_nonneg m⟩,
        fun p hp0 _ ↦ by simp [zigzagStep, hp0]⟩
    · let c : ℤ → ℤ := fun j ↦ max 0 (min (m : ℤ) (n j))
      refine ⟨c, fun j ↦ by have := hn j; dsimp only [c]; omega,
        fun j ↦ by dsimp only [c]; omega, fun p hp0 hp0m ↦ ?_⟩
      simp only [zigzagStep_apply, c]
      by_cases h : n (p 1) ≤ p 0
      · rw [decide_eq_true h, decide_eq_true (by omega)]
      · rw [decide_eq_false h, decide_eq_false (by omega)]
  obtain ⟨n₁, hn₁, hb₁, hx₁_eq⟩ := hclamp x₁ hx₁
  obtain ⟨n₂, hn₂, hb₂, hx₂_eq⟩ := hclamp x₂ hx₂
  have hab : (n₂ (2 * (m : ℤ) - 1) - n₁ ((m : ℤ) - 1)).natAbs ≤ m := by
    have h1 := hb₁ ((m : ℤ) - 1)
    have h2 := hb₂ (2 * (m : ℤ) - 1)
    omega
  obtain ⟨s, hs0, hsm, hs_lip⟩ :=
    exists_lipschitz_bridge (n₁ ((m : ℤ) - 1)) (n₂ (2 * (m : ℤ) - 1)) m hab
  let n : ℤ → ℤ := fun j ↦
    if j ≤ (m : ℤ) - 1 then n₁ j
    else if j ≤ 2 * (m : ℤ) - 1 then s (j - ((m : ℤ) - 1))
    else n₂ j
  have hn_lip : ∀ j : ℤ, (n (j + 1) - n j).natAbs ≤ 1 := fun j ↦ by
    dsimp only [n]
    by_cases h1 : j < (m : ℤ) - 1
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact hn₁ j
    · by_cases h2 : j = (m : ℤ) - 1
      · subst h2
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (le_refl _)]
        have hstep := hs_lip 0
        rw [hs0, show (0 : ℤ) + 1 = 1 by omega] at hstep
        simpa [show (m : ℤ) - 1 + 1 - ((m : ℤ) - 1) = 1 by omega] using hstep
      · by_cases h3 : j < 2 * (m : ℤ) - 1
        · rw [ite_eq_right (by omega), ite_eq_left (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]
          have hstep := hs_lip (j - ((m : ℤ) - 1))
          rwa [show j - ((m : ℤ) - 1) + 1 = j + 1 - ((m : ℤ) - 1) by omega] at hstep
        · by_cases h4 : j = 2 * (m : ℤ) - 1
          · subst h4
            rw [ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left (le_refl _)]
            have heq : 2 * (m : ℤ) - 1 - ((m : ℤ) - 1) = (m : ℤ) := by omega
            rw [heq, hsm]
            exact hn₂ (2 * (m : ℤ) - 1)
          · rw [ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega)]
            exact hn₂ j
  refine ⟨zigzagStep n, zigzagStep_mem_Z0 hn_lip, fun q ↦ ?_, fun r ↦ ?_⟩
  · have hq0 := mem_cubeS_iff.mp (Finset.mem_coe.mp q.2) 0
    have hq1 := mem_cubeS_iff.mp (Finset.mem_coe.mp q.2) 1
    rw [← hπ₁ q, ← hx₁_eq q.1 hq0.1 hq0.2]
    simp only [zigzagStep_apply, n, ite_eq_left (by omega : q.1 1 ≤ (m : ℤ) - 1)]
  · have hr_mem : r.1 - off ∈ cubeS 2 m := Finset.mem_coe.mp (mem_shiftSet_iff.mp r.2)
    have hr0 := mem_cubeS_iff.mp hr_mem 0
    have hr1 := mem_cubeS_iff.mp hr_mem 1
    have hsub0 : (r.1 - off) 0 = r.1 0 := by change r.1 0 - 0 = r.1 0; omega
    have hsub1 : (r.1 - off) 1 = r.1 1 - (2 * (m : ℤ) - 1) := rfl
    rw [hsub0] at hr0; rw [hsub1] at hr1
    rw [← hπ₂ r, ← hx₂_eq r.1 hr0.1 hr0.2]
    simp only [zigzagStep_apply, n]
    by_cases hbot : r.1 1 = 2 * (m : ℤ) - 1
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), hbot,
        show 2 * (m : ℤ) - 1 - ((m : ℤ) - 1) = (m : ℤ) by omega, hsm]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ### Non-`L^1` and Non-`L^0` Theorems for All Seven Tilesets -/

/-- `wangSubshift sec4T1` does not belong to `L^1`. -/
theorem not_inL1_sec4T1 :
    ¬ InL1 (wangSubshift (sec4T1 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) :=
  not_inL1_of_isWeaklyMixing_of_weakFactor_zBar isWeaklyMixing_sec4T1 weakFactor_zBar_sec4T1

/-- `wangSubshift sec4T2` does not belong to `L^1`. -/
theorem not_inL1_sec4T2 :
    ¬ InL1 (wangSubshift (sec4T2 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) :=
  not_inL1_of_isWeaklyMixing_of_weakFactor_zBar isWeaklyMixing_sec4T2 weakFactor_zBar_sec4T2

/-- `wangSubshift sec4T3` does not belong to `L^1`. -/
theorem not_inL1_sec4T3 :
    ¬ InL1 (wangSubshift (sec4T3 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) :=
  not_inL1_of_isWeaklyMixing_of_weakFactor_zBar isWeaklyMixing_sec4T3 weakFactor_zBar_sec4T3

/-- `wangSubshift sec4T4` does not belong to `L^1`. -/
theorem not_inL1_sec4T4 :
    ¬ InL1 (wangSubshift (sec4T4 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) :=
  not_inL1_of_isWeaklyMixing_of_weakFactor_zBar isWeaklyMixing_sec4T4 weakFactor_zBar_sec4T4

/-- `wangSubshift sec4T5` does not belong to `L^1`. -/
theorem not_inL1_sec4T5 :
    ¬ InL1 (wangSubshift (sec4T5 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) :=
  not_inL1_of_isWeaklyMixing_of_weakFactor_zBar isWeaklyMixing_sec4T5 weakFactor_zBar_sec4T5

/-- `wangSubshift sec4T6` does not belong to `L^1`. -/
theorem not_inL1_sec4T6 :
    ¬ InL1 (wangSubshift (sec4T6 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) :=
  not_inL1_of_isWeaklyMixing_of_weakFactor_zBar isWeaklyMixing_sec4T6 weakFactor_zBar_sec4T6

/-- `wangSubshift sec4T7` does not belong to `L^1`. -/
theorem not_inL1_sec4T7 :
    ¬ InL1 (wangSubshift (sec4T7 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) := by
  intro hL1
  have hZ : InL1 (zigzagSubshiftZ : Set (Zd 2 → Bool)) :=
    hL1.of_isSubshiftWeakFactor (IsSubshiftWeakFactor.of_isFactorMap
      zigzagSubshiftZ_equiv_sec4T7.symm.isFactorMap)
  have hZ0 : InL1 (zigzagSubshiftZ0 : Set (Zd 2 → Bool)) :=
    hZ.of_isSubshiftWeakFactor weakFactor_zigzagZ_to_Z0
  exact not_inL1_of_isWeaklyMixing_of_weakFactor_zBar
    isWeaklyMixing_zigzagZ0 weakFactor_zBar_zigzagZ0 hZ0

/-- All seven representative even bicolor Wang tilesets `sec4T1`..`sec4T7` induce subshifts
outside `L^1`. -/
theorem sec4_tilesets_not_inL1 :
    ¬ InL1 (wangSubshift (sec4T1 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) ∧
    ¬ InL1 (wangSubshift (sec4T2 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) ∧
    ¬ InL1 (wangSubshift (sec4T3 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) ∧
    ¬ InL1 (wangSubshift (sec4T4 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) ∧
    ¬ InL1 (wangSubshift (sec4T5 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) ∧
    ¬ InL1 (wangSubshift (sec4T6 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) ∧
    ¬ InL1 (wangSubshift (sec4T7 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) :=
  ⟨not_inL1_sec4T1, not_inL1_sec4T2, not_inL1_sec4T3, not_inL1_sec4T4,
   not_inL1_sec4T5, not_inL1_sec4T6, not_inL1_sec4T7⟩

/-- All seven representative even bicolor Wang tilesets `sec4T1`..`sec4T7` induce subshifts
outside `L^0`. -/
theorem sec4_tilesets_not_inL0 :
    ¬ InL0 2 (wangSubshift (sec4T1 : Set BicolorTile)) ∧
    ¬ InL0 2 (wangSubshift (sec4T2 : Set BicolorTile)) ∧
    ¬ InL0 2 (wangSubshift (sec4T3 : Set BicolorTile)) ∧
    ¬ InL0 2 (wangSubshift (sec4T4 : Set BicolorTile)) ∧
    ¬ InL0 2 (wangSubshift (sec4T5 : Set BicolorTile)) ∧
    ¬ InL0 2 (wangSubshift (sec4T6 : Set BicolorTile)) ∧
    ¬ InL0 2 (wangSubshift (sec4T7 : Set BicolorTile)) :=
  ⟨fun h ↦ not_inL1_sec4T1 h.inL1, fun h ↦ not_inL1_sec4T2 h.inL1,
   fun h ↦ not_inL1_sec4T3 h.inL1, fun h ↦ not_inL1_sec4T4 h.inL1,
   fun h ↦ not_inL1_sec4T5 h.inL1, fun h ↦ not_inL1_sec4T6 h.inL1,
   fun h ↦ not_inL1_sec4T7 h.inL1⟩

end Papers.arxiv_2411_08939
