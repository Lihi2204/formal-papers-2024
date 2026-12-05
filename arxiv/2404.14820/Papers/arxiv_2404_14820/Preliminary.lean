module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori, Kazuyuki Sekitani, "Variants
   of the slacks-based measure with assurance region and zeros in input-output data",
   arXiv:2404.14820, https://arxiv.org/abs/2404.14820. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14820.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminary Results: Theorems 1–2, Thompson AR, and Section 2 Counterexample

Formalizes Section 2 of Hori and Sekitani (`arXiv:2404.14820`):
- `theorem1`, `theorem2`: strong Pareto efficiency of SBM-AR and BRWZ-AR projection points
  whenever `d^{-*} < x`.
- `thompsonARMat_satisfiesVcon`, `thompsonARMat_satisfiesVconNonempty`,
  `thompsonARMat_satisfiesUcon`: verification of `\eqref{Vcon}` and `\eqref{Ucon}` for
  Thompson et al. (1986) assurance-region matrices `\eqref{MatP}`–`\eqref{MatQ}`.
- `sbmAR_weak_duality` and the five-DMU Table 1 counterexample (`dmuB_sbmARVal_eq`,
  `dmuB_brwzARVal_eq`, `dmuE_mem_strongFrontier`, `dmuA_notMem_strongFrontier`,
  `dmuB_notMem_strongFrontier`, `dmuD_notMem_strongFrontier`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2404_14820

section Theorems1And2

private lemma gMinus_pos_of_lt {m : ℕ} [NeZero m] {x dMinus : Fin m → ℝ}
    (hx : IsPosVec x) (hd : ∀ i, dMinus i < x i) :
    0 < gMinus x dMinus := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hSum : ∑ i : Fin m, dMinus i / x i < (m : ℝ) := by
    calc ∑ i : Fin m, dMinus i / x i
        < ∑ _i : Fin m, (1 : ℝ) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
          exact (div_lt_one (hx i)).mpr (hd i)
      _ = (m : ℝ) := by simp
  rw [gMinus_def, sub_pos, div_lt_one hm]
  exact hSum

private lemma gMinus_le_of_le {m : ℕ} {x d₁ d₂ : Fin m → ℝ}
    (hx : IsPosVec x) (hle : d₁ ≤ d₂) :
    gMinus x d₂ ≤ gMinus x d₁ := by
  rw [gMinus_def, gMinus_def]
  refine sub_le_sub_left ?_ 1
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hm.le
    exact div_le_div_of_nonneg_right (hle i) (hx i).le

private lemma gMinus_lt_of_lt {m : ℕ} [NeZero m] {x d₁ d₂ : Fin m → ℝ}
    (hx : IsPosVec x) (hle : d₁ ≤ d₂) (hne : d₁ ≠ d₂) :
    gMinus x d₂ < gMinus x d₁ := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hex : ∃ i₀ : Fin m, d₁ i₀ < d₂ i₀ := by
    by_contra hAll
    push Not at hAll
    exact hne (funext fun i ↦ le_antisymm (hle i) (hAll i))
  obtain ⟨i₀, hi₀⟩ := hex
  have hSum : ∑ i : Fin m, d₁ i / x i < ∑ i : Fin m, d₂ i / x i := by
    refine Finset.sum_lt_sum (fun i _ ↦ div_le_div_of_nonneg_right (hle i) (hx i).le)
      ⟨i₀, Finset.mem_univ _, div_lt_div_of_pos_right hi₀ (hx i₀)⟩
  rw [gMinus_def, gMinus_def]
  exact sub_lt_sub_left (div_lt_div_of_pos_right hSum hm) 1

private lemma gPlus_pos_of_nonneg {s : ℕ} [NeZero s] {y dPlus : Fin s → ℝ}
    (hy : IsPosVec y) (hd : IsNonnegVec dPlus) :
    0 < gPlus y dPlus := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hDen : (0 : ℝ) < ∑ r : Fin s, (1 + dPlus r / y r) := by
    refine Finset.sum_pos (fun r _ ↦ ?_) Finset.univ_nonempty
    have hr : 0 ≤ dPlus r / y r := div_nonneg (hd r) (hy r).le
    linarith
  exact div_pos hs hDen

private lemma gPlus_le_of_le {s : ℕ} [NeZero s] {y d₁ d₂ : Fin s → ℝ}
    (hy : IsPosVec y) (hd₁ : IsNonnegVec d₁) (hle : d₁ ≤ d₂) :
    gPlus y d₂ ≤ gPlus y d₁ := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hDen₁ : (0 : ℝ) < ∑ r : Fin s, (1 + d₁ r / y r) :=
    Finset.sum_pos (fun r _ ↦ by linarith [div_nonneg (hd₁ r) (hy r).le]) Finset.univ_nonempty
  have hDenLe : ∑ r : Fin s, (1 + d₁ r / y r) ≤ ∑ r : Fin s, (1 + d₂ r / y r) :=
    Finset.sum_le_sum fun r _ ↦ by
      linarith [div_le_div_of_nonneg_right (hle r) (hy r).le]
  exact div_le_div_of_nonneg_left hs.le hDen₁ hDenLe

private lemma gPlus_lt_of_lt {s : ℕ} [NeZero s] {y d₁ d₂ : Fin s → ℝ}
    (hy : IsPosVec y) (hd₁ : IsNonnegVec d₁) (hle : d₁ ≤ d₂) (hne : d₁ ≠ d₂) :
    gPlus y d₂ < gPlus y d₁ := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hDen₁ : (0 : ℝ) < ∑ r : Fin s, (1 + d₁ r / y r) :=
    Finset.sum_pos (fun r _ ↦ by linarith [div_nonneg (hd₁ r) (hy r).le]) Finset.univ_nonempty
  have hex : ∃ r₀ : Fin s, d₁ r₀ < d₂ r₀ := by
    by_contra hAll
    push Not at hAll
    exact hne (funext fun r ↦ le_antisymm (hle r) (hAll r))
  obtain ⟨r₀, hr₀⟩ := hex
  have hDenLt : ∑ r : Fin s, (1 + d₁ r / y r) < ∑ r : Fin s, (1 + d₂ r / y r) :=
    Finset.sum_lt_sum
      (fun r _ ↦ by linarith [div_le_div_of_nonneg_right (hle r) (hy r).le])
      ⟨r₀, Finset.mem_univ _, by linarith [div_lt_div_of_pos_right hr₀ (hy r₀)]⟩
  exact div_lt_div_of_pos_left hs hDen₁ hDenLt

private lemma hPlus_pos_of_nonneg {s : ℕ} [NeZero s] {y dPlus : Fin s → ℝ}
    (hy : IsPosVec y) (hd : IsNonnegVec dPlus) :
    0 < hPlus y dPlus := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  refine div_pos (Finset.sum_pos (fun r _ ↦ ?_) Finset.univ_nonempty) hs
  have hr : 0 < 1 + dPlus r / y r := by linarith [div_nonneg (hd r) (hy r).le]
  exact one_div_pos.mpr hr

private lemma hPlus_le_of_le {s : ℕ} [NeZero s] {y d₁ d₂ : Fin s → ℝ}
    (hy : IsPosVec y) (hd₁ : IsNonnegVec d₁) (hle : d₁ ≤ d₂) :
    hPlus y d₂ ≤ hPlus y d₁ := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ ↦ ?_) hs.le
  have hr₁ : 0 < 1 + d₁ r / y r := by linarith [div_nonneg (hd₁ r) (hy r).le]
  exact one_div_le_one_div_of_le hr₁
    (by linarith [div_le_div_of_nonneg_right (hle r) (hy r).le])

private lemma hPlus_lt_of_lt {s : ℕ} [NeZero s] {y d₁ d₂ : Fin s → ℝ}
    (hy : IsPosVec y) (hd₁ : IsNonnegVec d₁) (hle : d₁ ≤ d₂) (hne : d₁ ≠ d₂) :
    hPlus y d₂ < hPlus y d₁ := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hex : ∃ r₀ : Fin s, d₁ r₀ < d₂ r₀ := by
    by_contra hAll
    push Not at hAll
    exact hne (funext fun r ↦ le_antisymm (hle r) (hAll r))
  obtain ⟨r₀, hr₀⟩ := hex
  refine div_lt_div_of_pos_right (Finset.sum_lt_sum (fun r _ ↦ ?_) ⟨r₀, Finset.mem_univ _, ?_⟩) hs
  · have hr : 0 < 1 + d₁ r / y r := by linarith [div_nonneg (hd₁ r) (hy r).le]
    exact one_div_le_one_div_of_le hr
      (by linarith [div_le_div_of_nonneg_right (hle r) (hy r).le])
  · have hr₀Pos : 0 < 1 + d₁ r₀ / y r₀ := by linarith [div_nonneg (hd₁ r₀) (hy r₀).le]
    exact one_div_lt_one_div_of_lt hr₀Pos
      (by linarith [div_lt_div_of_pos_right hr₀ (hy r₀)])

private lemma mem_pps_of_sbmARFeasible {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {x : Fin m → ℝ} {y : Fin s → ℝ}
    {lam : Fin n → ℝ} {alpha : Fin p → ℝ} {beta : Fin q → ℝ}
    {dMinus : Fin m → ℝ} {dPlus : Fin s → ℝ}
    (hf : SBMARFeasible X Y P Q x y lam alpha beta dMinus dPlus) :
    (x - dMinus, y + dPlus) ∈ pps X Y P Q := by
  obtain ⟨hlam, ha, hb, _, _, hxEq, hyEq⟩ := hf
  refine ⟨lam, alpha, beta, hlam, ha, hb, fun i ↦ ?_, fun r ↦ ?_⟩
  · have h := hxEq i; change x i - dMinus i ≥ _; linarith
  · have h := hyEq r; change y r + dPlus r ≤ _; linarith

/-- **Theorem 1** (`\label{Theorem1}`, `manuscript_0419.tex:293-297`):
If `(lam*, alpha*, beta*, d^{-*}, d^{+*})` is optimal for SBM-AR at `(x, y) ∈ T ∩ ℝ^{m+s}_{++}`
and `d^{-*} < x`, then the projection point `(x - d^{-*}, y + d^{+*})` lies in `∂^s(T)`. -/
theorem theorem1 {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {x : Fin m → ℝ} {y : Fin s → ℝ}
    {lam : Fin n → ℝ} {alpha : Fin p → ℝ} {beta : Fin q → ℝ}
    {dMinus : Fin m → ℝ} {dPlus : Fin s → ℝ}
    (hx : IsPosVec x) (hy : IsPosVec y)
    (hOpt : IsSBMAROptimal X Y P Q x y lam alpha beta dMinus dPlus)
    (hdLt : ∀ i, dMinus i < x i) :
    (x - dMinus, y + dPlus) ∈ strongFrontier (pps X Y P Q) := by
  obtain ⟨hFeas, hMin⟩ := hOpt
  refine ⟨mem_pps_of_sbmARFeasible hFeas, fun ⟨x', y'⟩ hx' hy' hNe hx'T ↦ ?_⟩
  obtain ⟨lam', alpha', beta', hlam', ha', hb', hx'Le, hy'Le⟩ := hx'T
  let dM' : Fin m → ℝ := fun i ↦ x i - ((∑ j, lam' j * X j i) - (P *ᵥ alpha') i)
  let dP' : Fin s → ℝ := fun r ↦ ((∑ j, lam' j * Y j r) + (Q *ᵥ beta') r) - y r
  have hdM'Ge : dMinus ≤ dM' := fun i ↦ by
    have h1 : (∑ j, lam' j * X j i) - (P *ᵥ alpha') i ≤ x' i := hx'Le i
    have h2 : x' i ≤ x i - dMinus i := hx' i
    dsimp [dM']; linarith
  have hdP'Ge : dPlus ≤ dP' := fun r ↦ by
    have h1 : y' r ≤ (∑ j, lam' j * Y j r) + (Q *ᵥ beta') r := hy'Le r
    have h2 : y r + dPlus r ≤ y' r := hy' r
    dsimp [dP']; linarith
  have hdFeas' : SBMARFeasible X Y P Q x y lam' alpha' beta' dM' dP' :=
    ⟨hlam', ha', hb', fun i ↦ (hFeas.2.2.2.1 i).trans (hdM'Ge i),
      fun r ↦ (hFeas.2.2.2.2.1 r).trans (hdP'Ge r),
      fun i ↦ by dsimp [dM']; ring, fun r ↦ by dsimp [dP']; ring⟩
  have hValLe : gMinus x dMinus * gPlus y dPlus ≤ gMinus x dM' * gPlus y dP' :=
    hMin lam' alpha' beta' dM' dP' hdFeas'
  have hgMPos : 0 < gMinus x dMinus := gMinus_pos_of_lt hx hdLt
  have hgPPos : 0 < gPlus y dPlus := gPlus_pos_of_nonneg hy hFeas.2.2.2.2.1
  have hgPPos' : 0 < gPlus y dP' := gPlus_pos_of_nonneg hy hdFeas'.2.2.2.2.1
  have hNeSlack : dMinus ≠ dM' ∨ dPlus ≠ dP' := by
    by_contra hEq
    rw [not_or] at hEq
    push Not at hEq
    rcases hEq with ⟨hEqM, hEqP⟩
    rcases hNe with hNex | hNey
    · apply hNex; ext i
      have hi1 : x' i ≤ x i - dMinus i := hx' i
      have hi2 : x i - dM' i ≤ x' i := by dsimp [dM']; linarith [hx'Le i]
      rw [← hEqM] at hi2
      exact le_antisymm hi1 hi2
    · apply hNey; ext r
      have hr1 : y r + dPlus r ≤ y' r := hy' r
      have hr2 : y' r ≤ y r + dP' r := by dsimp [dP']; linarith [hy'Le r]
      rw [← hEqP] at hr2
      exact le_antisymm hr2 hr1
  have hStrict : gMinus x dM' * gPlus y dP' < gMinus x dMinus * gPlus y dPlus := by
    rcases le_or_gt (gMinus x dM') 0 with hmLe | _
    · exact (mul_nonpos_of_nonpos_of_nonneg hmLe hgPPos'.le).trans_lt (mul_pos hgMPos hgPPos)
    · rcases hNeSlack with hNeM | hNeP
      · exact lt_of_lt_of_le
          (mul_lt_mul_of_pos_right (gMinus_lt_of_lt hx hdM'Ge hNeM) hgPPos')
          (mul_le_mul_of_nonneg_left (gPlus_le_of_le hy hFeas.2.2.2.2.1 hdP'Ge) hgMPos.le)
      · exact lt_of_le_of_lt
          (mul_le_mul_of_nonneg_right (gMinus_le_of_le hx hdM'Ge) hgPPos'.le)
          (mul_lt_mul_of_pos_left (gPlus_lt_of_lt hy hFeas.2.2.2.2.1 hdP'Ge hNeP) hgMPos)
  linarith

/-- **Theorem 2** (`\label{Theorem2}`, `manuscript_0419.tex:300-304`):
If `(lam*, alpha*, beta*, d^{-*}, d^{+*})` is optimal for BRWZ-AR at `(x, y) ∈ T ∩ ℝ^{m+s}_{++}`
and `d^{-*} < x`, then `(x - d^{-*}, y + d^{+*}) ∈ ∂^s(T)`. -/
theorem theorem2 {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {x : Fin m → ℝ} {y : Fin s → ℝ}
    {lam : Fin n → ℝ} {alpha : Fin p → ℝ} {beta : Fin q → ℝ}
    {dMinus : Fin m → ℝ} {dPlus : Fin s → ℝ}
    (hx : IsPosVec x) (hy : IsPosVec y)
    (hOpt : IsBRWZAROptimal X Y P Q x y lam alpha beta dMinus dPlus)
    (hdLt : ∀ i, dMinus i < x i) :
    (x - dMinus, y + dPlus) ∈ strongFrontier (pps X Y P Q) := by
  obtain ⟨hFeas, hMin⟩ := hOpt
  refine ⟨mem_pps_of_sbmARFeasible hFeas, fun ⟨x', y'⟩ hx' hy' hNe hx'T ↦ ?_⟩
  obtain ⟨lam', alpha', beta', hlam', ha', hb', hx'Le, hy'Le⟩ := hx'T
  let dM' : Fin m → ℝ := fun i ↦ x i - ((∑ j, lam' j * X j i) - (P *ᵥ alpha') i)
  let dP' : Fin s → ℝ := fun r ↦ ((∑ j, lam' j * Y j r) + (Q *ᵥ beta') r) - y r
  have hdM'Ge : dMinus ≤ dM' := fun i ↦ by
    have h1 : (∑ j, lam' j * X j i) - (P *ᵥ alpha') i ≤ x' i := hx'Le i
    have h2 : x' i ≤ x i - dMinus i := hx' i
    dsimp [dM']; linarith
  have hdP'Ge : dPlus ≤ dP' := fun r ↦ by
    have h1 : y' r ≤ (∑ j, lam' j * Y j r) + (Q *ᵥ beta') r := hy'Le r
    have h2 : y r + dPlus r ≤ y' r := hy' r
    dsimp [dP']; linarith
  have hdFeas' : SBMARFeasible X Y P Q x y lam' alpha' beta' dM' dP' :=
    ⟨hlam', ha', hb', fun i ↦ (hFeas.2.2.2.1 i).trans (hdM'Ge i),
      fun r ↦ (hFeas.2.2.2.2.1 r).trans (hdP'Ge r),
      fun i ↦ by dsimp [dM']; ring, fun r ↦ by dsimp [dP']; ring⟩
  have hValLe : gMinus x dMinus * hPlus y dPlus ≤ gMinus x dM' * hPlus y dP' :=
    hMin lam' alpha' beta' dM' dP' hdFeas'
  have hgMPos : 0 < gMinus x dMinus := gMinus_pos_of_lt hx hdLt
  have hhPPos : 0 < hPlus y dPlus := hPlus_pos_of_nonneg hy hFeas.2.2.2.2.1
  have hhPPos' : 0 < hPlus y dP' := hPlus_pos_of_nonneg hy hdFeas'.2.2.2.2.1
  have hNeSlack : dMinus ≠ dM' ∨ dPlus ≠ dP' := by
    by_contra hEq
    rw [not_or] at hEq
    push Not at hEq
    rcases hEq with ⟨hEqM, hEqP⟩
    rcases hNe with hNex | hNey
    · apply hNex; ext i
      have hi1 : x' i ≤ x i - dMinus i := hx' i
      have hi2 : x i - dM' i ≤ x' i := by dsimp [dM']; linarith [hx'Le i]
      rw [← hEqM] at hi2
      exact le_antisymm hi1 hi2
    · apply hNey; ext r
      have hr1 : y r + dPlus r ≤ y' r := hy' r
      have hr2 : y' r ≤ y r + dP' r := by dsimp [dP']; linarith [hy'Le r]
      rw [← hEqP] at hr2
      exact le_antisymm hr2 hr1
  have hStrict : gMinus x dM' * hPlus y dP' < gMinus x dMinus * hPlus y dPlus := by
    rcases le_or_gt (gMinus x dM') 0 with hmLe | _
    · exact (mul_nonpos_of_nonpos_of_nonneg hmLe hhPPos'.le).trans_lt (mul_pos hgMPos hhPPos)
    · rcases hNeSlack with hNeM | hNeP
      · exact lt_of_lt_of_le
          (mul_lt_mul_of_pos_right (gMinus_lt_of_lt hx hdM'Ge hNeM) hhPPos')
          (mul_le_mul_of_nonneg_left (hPlus_le_of_le hy hFeas.2.2.2.2.1 hdP'Ge) hgMPos.le)
      · exact lt_of_le_of_lt
          (mul_le_mul_of_nonneg_right (gMinus_le_of_le hx hdM'Ge) hhPPos'.le)
          (mul_lt_mul_of_pos_left (hPlus_lt_of_lt hy hFeas.2.2.2.2.1 hdP'Ge hNeP) hgMPos)
  linarith

end Theorems1And2

section ThompsonAR

private lemma sum_eq_add_two_of_zero {m : ℕ} [NeZero m] (k : Fin m) (hk : (0 : Fin m) ≠ k)
    (f : Fin m → ℝ) (hf : ∀ i, i ≠ 0 → i ≠ k → f i = 0) :
    ∑ i : Fin m, f i = f 0 + f k := by
  have hkMem : k ∈ Finset.univ.erase (0 : Fin m) :=
    Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ k⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0),
    ← Finset.add_sum_erase (Finset.univ.erase 0) f hkMem]
  have hZero : ∑ i ∈ (Finset.univ.erase 0).erase k, f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : i ≠ k := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    exact hf i hi0 hi1
  rw [hZero, add_zero]

private lemma thompsonARMat_transpose_zero_apply {m : ℕ} [NeZero m]
    (low up : Fin m → ℝ) (j : Fin (2 * (m - 1))) :
    (thompsonARMat low up)ᵀ j 0 =
      if j.1 % 2 = 0 then low ⟨j.1 / 2 + 1, by omega⟩ else -up ⟨j.1 / 2 + 1, by omega⟩ := by
  simp [Matrix.transpose_apply, thompsonARMat_apply]

private lemma thompsonARMat_transpose_self_apply {m : ℕ}
    (low up : Fin m → ℝ) (j : Fin (2 * (m - 1))) {k : Fin m}
    (hkEq : k.1 = j.1 / 2 + 1) :
    (thompsonARMat low up)ᵀ j k = if j.1 % 2 = 0 then -1 else 1 := by
  rw [Matrix.transpose_apply, thompsonARMat_apply]
  dsimp only
  have hPos : j.1 / 2 + 1 ≠ 0 := by omega
  simp only [hkEq, hPos, ↓reduceIte]

private lemma thompsonARMat_transpose_other_apply {m : ℕ}
    (low up : Fin m → ℝ) (j : Fin (2 * (m - 1))) {i : Fin m}
    (hi0 : i.1 ≠ 0) (hik : i.1 ≠ j.1 / 2 + 1) :
    (thompsonARMat low up)ᵀ j i = 0 := by
  rw [Matrix.transpose_apply, thompsonARMat_apply]
  dsimp only
  simp only [hi0, ↓reduceIte, hik]

lemma thompsonARMat_transpose_mulVec_le_iff {m : ℕ} [NeZero m]
    (low up v : Fin m → ℝ) :
    (∀ j : Fin (2 * (m - 1)), ((thompsonARMat low up)ᵀ *ᵥ v) j ≤ 0) ↔
      ∀ k : Fin m, k.1 ≠ 0 → low k * v 0 ≤ v k ∧ v k ≤ up k * v 0 := by
  constructor
  · intro h k hk0
    have hkPos : 1 ≤ k.1 := Nat.pos_of_ne_zero hk0
    have hlt : k.1 - 1 < m - 1 := Nat.sub_lt_sub_right hkPos k.2
    have h0k : (0 : Fin m) ≠ k := fun hEq ↦ hk0 (Fin.ext_iff.mp hEq.symm)
    let jEven : Fin (2 * (m - 1)) := ⟨2 * (k.1 - 1), by omega⟩
    let jOdd : Fin (2 * (m - 1)) := ⟨2 * (k.1 - 1) + 1, by omega⟩
    have hEven := h jEven
    have hOdd := h jOdd
    have hSumEven : ((thompsonARMat low up)ᵀ *ᵥ v) jEven = low k * v 0 - v k := by
      rw [Matrix.mulVec, dotProduct]
      have hkEq : jEven.1 / 2 + 1 = k.1 := by dsimp [jEven]; omega
      have hjMod : jEven.1 % 2 = 0 := by dsimp [jEven]; omega
      have hFinEq : (⟨jEven.1 / 2 + 1, by omega⟩ : Fin m) = k := Fin.ext hkEq
      rw [sum_eq_add_two_of_zero k h0k _ fun i hi0 hik ↦ ?_]
      · rw [thompsonARMat_transpose_zero_apply,
          thompsonARMat_transpose_self_apply low up jEven hkEq.symm]
        simp [hjMod, hFinEq]; ring
      · have hi0' : i.1 ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0)
        have hik' : i.1 ≠ jEven.1 / 2 + 1 := fun hEq ↦ hik (Fin.ext (by rw [hEq, hkEq]))
        rw [thompsonARMat_transpose_other_apply low up jEven hi0' hik', zero_mul]
    have hSumOdd : ((thompsonARMat low up)ᵀ *ᵥ v) jOdd = v k - up k * v 0 := by
      rw [Matrix.mulVec, dotProduct]
      have hkEq : jOdd.1 / 2 + 1 = k.1 := by dsimp [jOdd]; omega
      have hjMod : jOdd.1 % 2 ≠ 0 := by dsimp [jOdd]; omega
      have hFinEq : (⟨jOdd.1 / 2 + 1, by omega⟩ : Fin m) = k := Fin.ext hkEq
      rw [sum_eq_add_two_of_zero k h0k _ fun i hi0 hik ↦ ?_]
      · rw [thompsonARMat_transpose_zero_apply,
          thompsonARMat_transpose_self_apply low up jOdd hkEq.symm]
        simp [hjMod, hFinEq]; ring
      · have hi0' : i.1 ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0)
        have hik' : i.1 ≠ jOdd.1 / 2 + 1 := fun hEq ↦ hik (Fin.ext (by rw [hEq, hkEq]))
        rw [thompsonARMat_transpose_other_apply low up jOdd hi0' hik', zero_mul]
    rw [hSumEven] at hEven
    rw [hSumOdd] at hOdd
    exact ⟨sub_nonpos.mp hEven, sub_nonpos.mp hOdd⟩
  · intro h j
    let k : Fin m := ⟨j.1 / 2 + 1, by omega⟩
    have hk0 : k.1 ≠ 0 := by dsimp [k]; omega
    have h0k : (0 : Fin m) ≠ k := fun hEq ↦ hk0 (Fin.ext_iff.mp hEq.symm)
    have hBound := h k hk0
    rw [Matrix.mulVec, dotProduct, sum_eq_add_two_of_zero k h0k _ fun i hi0 hik ↦ ?_]
    · rw [thompsonARMat_transpose_zero_apply,
        thompsonARMat_transpose_self_apply low up j rfl]
      by_cases hmod : j.1 % 2 = 0
      · simp only [hmod, ↓reduceIte]; change low k * v 0 + (-1) * v k ≤ 0; linarith [hBound.1]
      · simp only [hmod, ↓reduceIte]; change -up k * v 0 + 1 * v k ≤ 0; linarith [hBound.2]
    · have hi0' : i.1 ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0)
      have hik' : i.1 ≠ j.1 / 2 + 1 := fun hEq ↦ hik (Fin.ext hEq)
      rw [thompsonARMat_transpose_other_apply low up j hi0' hik', zero_mul]

/-- Thompson AR matrix `\eqref{MatP}` satisfies `\eqref{Vcon}` whenever `0 < low k`
for all `k ≥ 1`. -/
theorem thompsonARMat_satisfiesVcon {m : ℕ} [NeZero m] {low up : Fin m → ℝ}
    (hLow : ∀ k : Fin m, k.1 ≠ 0 → 0 < low k) :
    SatisfiesVcon (thompsonARMat low up) := by
  intro v hv0 hvMat
  have hIneq := (thompsonARMat_transpose_mulVec_le_iff low up v).mp hvMat
  rcases eq_or_lt_of_le (hv0 0) with hv0Eq | hv0Pos
  · right
    ext i
    rcases eq_or_ne i.1 0 with hi0 | hi0
    · have hi : i = 0 := Fin.ext hi0
      rw [hi, ← hv0Eq, Pi.zero_apply]
    · have hi1 : low i * v 0 ≤ v i ∧ v i ≤ up i * v 0 := hIneq i hi0
      rw [← hv0Eq] at hi1
      simp only [Pi.zero_apply]
      linarith [hi1.2, hv0 i]
  · left
    intro i
    rcases eq_or_ne i.1 0 with hi0 | hi0
    · have hi : i = 0 := Fin.ext hi0
      rw [hi]; exact hv0Pos
    · have hi1 := (hIneq i hi0).1
      exact lt_of_lt_of_le (mul_pos (hLow i hi0) hv0Pos) hi1

/-- Thompson AR matrix `\eqref{MatP}` satisfies `VconNonempty` whenever `0 < low k ≤ up k`
for all `k ≥ 1`. -/
theorem thompsonARMat_satisfiesVconNonempty {m : ℕ} [NeZero m] {low up : Fin m → ℝ}
    (hLow : ∀ k : Fin m, k.1 ≠ 0 → 0 < low k)
    (hBound : ∀ k : Fin m, k.1 ≠ 0 → low k ≤ up k) :
    SatisfiesVconNonempty (thompsonARMat low up) := by
  let v : Fin m → ℝ := fun i ↦ if i.1 = 0 then 1 else low i
  refine ⟨v, fun i ↦ ?_, (thompsonARMat_transpose_mulVec_le_iff low up v).mpr ?_, ?_⟩
  · dsimp [v]
    split_ifs with hi0
    · exact zero_le_one
    · exact (hLow i hi0).le
  · intro k hk0
    have h0 : v 0 = 1 := by simp [v]
    have hk : v k = low k := by
      dsimp [v]; split_ifs with hk0'
      · exact absurd hk0' hk0
      · rfl
    rw [h0, hk, mul_one, mul_one]
    exact ⟨le_rfl, hBound k hk0⟩
  · intro h0
    have hZero : v 0 = 0 := congrFun h0 0
    have hOne : v 0 = 1 := by simp [v]
    linarith

/-- Thompson AR matrix `\eqref{MatQ}` satisfies `\eqref{Ucon}` whenever `0 < low k ≤ up k`
for all `k ≥ 1`. -/
theorem thompsonARMat_satisfiesUcon {s : ℕ} [NeZero s] {low up : Fin s → ℝ}
    (hLow : ∀ k : Fin s, k.1 ≠ 0 → 0 < low k)
    (hBound : ∀ k : Fin s, k.1 ≠ 0 → low k ≤ up k) :
    SatisfiesUcon (thompsonARMat low up) := by
  refine ⟨thompsonARMat_satisfiesVconNonempty hLow hBound, fun u hu0 huMat hne ↦ ?_⟩
  rcases thompsonARMat_satisfiesVcon hLow u hu0 huMat with hPos | h0
  · exact hPos
  · exact False.elim (hne h0)

end ThompsonAR

section Section2Counterexample

private lemma sum_mul_mulVec_eq {a b : ℕ} (v : Fin a → ℝ) (A : Matrix (Fin a) (Fin b) ℝ)
    (w : Fin b → ℝ) :
    ∑ i : Fin a, v i * (A *ᵥ w) i = w ⬝ᵥ (Aᵀ *ᵥ v) := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Weak duality between primal SBM-AR `\eqref{P0}`–`\eqref{P3}` and dual `\eqref{D0}`–`\eqref{D3}`.
Holds unconditionally regardless of the sign of `1 + u ⬝ᵥ y - v ⬝ᵥ x`. -/
theorem sbmAR_weak_duality {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {x : Fin m → ℝ} {y : Fin s → ℝ}
    {lam : Fin n → ℝ} {alpha : Fin p → ℝ} {beta : Fin q → ℝ}
    {dMinus : Fin m → ℝ} {dPlus : Fin s → ℝ} {v : Fin m → ℝ} {u : Fin s → ℝ}
    (hx : IsPosVec x) (hy : IsPosVec y)
    (hP : SBMARFeasible X Y P Q x y lam alpha beta dMinus dPlus)
    (hD : SBMARDualFeasible X Y P Q x y v u) :
    u ⬝ᵥ y - v ⬝ᵥ x + 1 ≤ gMinus x dMinus * gPlus y dPlus := by
  obtain ⟨hlam, ha, hb, hdM, hdP, hxEq, hyEq⟩ := hP
  obtain ⟨hD1, hD2, hD3, hD4, hD5⟩ := hD
  have hLhsLe : (u ⬝ᵥ y - v ⬝ᵥ x) + u ⬝ᵥ dPlus + v ⬝ᵥ dMinus ≤ 0 := by
    have hvx : v ⬝ᵥ x - v ⬝ᵥ dMinus =
        (∑ j, lam j * (v ⬝ᵥ X j)) - alpha ⬝ᵥ (Pᵀ *ᵥ v) := by
      have h1 : v ⬝ᵥ x - v ⬝ᵥ dMinus = ∑ i, v i * (x i - dMinus i) := by
        simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
      have h2 : ∑ i, v i * (x i - dMinus i) =
          ∑ i, v i * ((∑ j, lam j * X j i) - (P *ᵥ alpha) i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have := hxEq i
        congr 1; linarith
      have h3 : ∑ i, v i * ((∑ j, lam j * X j i) - (P *ᵥ alpha) i) =
          (∑ j, lam j * (v ⬝ᵥ X j)) - alpha ⬝ᵥ (Pᵀ *ᵥ v) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, sum_mul_mulVec_eq]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have huy : u ⬝ᵥ y + u ⬝ᵥ dPlus =
        (∑ j, lam j * (u ⬝ᵥ Y j)) + beta ⬝ᵥ (Qᵀ *ᵥ u) := by
      have h1 : u ⬝ᵥ y + u ⬝ᵥ dPlus = ∑ r, u r * (y r + dPlus r) := by
        simp [dotProduct, mul_add, Finset.sum_add_distrib]
      have h2 : ∑ r, u r * (y r + dPlus r) =
          ∑ r, u r * ((∑ j, lam j * Y j r) + (Q *ᵥ beta) r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have := hyEq r
        congr 1; linarith
      have h3 : ∑ r, u r * ((∑ j, lam j * Y j r) + (Q *ᵥ beta) r) =
          (∑ j, lam j * (u ⬝ᵥ Y j)) + beta ⬝ᵥ (Qᵀ *ᵥ u) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, sum_mul_mulVec_eq]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      linarith
    have hLamSum : ∑ j, lam j * (u ⬝ᵥ Y j - v ⬝ᵥ X j) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam j) (hD1 j)
    have hAlpha : alpha ⬝ᵥ (Pᵀ *ᵥ v) ≤ 0 :=
      Finset.sum_nonpos fun a _ ↦ mul_nonpos_of_nonneg_of_nonpos (ha a) (hD4 a)
    have hBeta : beta ⬝ᵥ (Qᵀ *ᵥ u) ≤ 0 :=
      Finset.sum_nonpos fun b _ ↦ mul_nonpos_of_nonneg_of_nonpos (hb b) (hD5 b)
    have hComb : (u ⬝ᵥ y - v ⬝ᵥ x) + u ⬝ᵥ dPlus + v ⬝ᵥ dMinus =
        (∑ j, lam j * (u ⬝ᵥ Y j - v ⬝ᵥ X j)) + alpha ⬝ᵥ (Pᵀ *ᵥ v) + beta ⬝ᵥ (Qᵀ *ᵥ u) := by
      have hsub : ∑ j, lam j * (u ⬝ᵥ Y j - v ⬝ᵥ X j) =
          (∑ j, lam j * (u ⬝ᵥ Y j)) - ∑ j, lam j * (v ⬝ᵥ X j) := by
        simp [mul_sub, Finset.sum_sub_distrib]
      linarith
    linarith
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hvDot : 1 - gMinus x dMinus ≤ v ⬝ᵥ dMinus := by
    rw [gMinus_def, sub_sub_cancel]
    calc (∑ i, dMinus i / x i) / (m : ℝ)
        = ∑ i, dMinus i * (1 / ((m : ℝ) * x i)) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          field_simp [hm.ne', (hx i).ne']
      _ ≤ ∑ i, dMinus i * v i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hD2 i) (hdM i)
      _ = v ⬝ᵥ dMinus := by simp [dotProduct, mul_comm]
  let theta : ℝ := 1 + u ⬝ᵥ y - v ⬝ᵥ x
  let denom : ℝ := (∑ r : Fin s, (1 + dPlus r / y r)) / (s : ℝ)
  have hDenomPos : 0 < denom := by
    dsimp [denom]
    refine div_pos (Finset.sum_pos (fun r _ ↦ ?_) Finset.univ_nonempty) hs
    linarith [div_nonneg (hdP r) (hy r).le]
  have hgPEq : gPlus y dPlus = 1 / denom := by
    rw [gPlus_def]
    dsimp [denom]
    field_simp [hs.ne']
  have hDenomSub : denom - 1 = (∑ r : Fin s, dPlus r / y r) / (s : ℝ) := by
    dsimp [denom]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, add_div, div_self hs.ne']
    ring
  have huDot : theta * (denom - 1) ≤ u ⬝ᵥ dPlus := by
    rw [hDenomSub]
    calc theta * ((∑ r, dPlus r / y r) / (s : ℝ))
        = ∑ r, dPlus r * (theta / ((s : ℝ) * y r)) := by
          rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          field_simp [hs.ne', (hy r).ne']
      _ ≤ ∑ r, dPlus r * u r :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hD3 r) (hdP r)
      _ = u ⬝ᵥ dPlus := by simp [dotProduct, mul_comm]
  have hMul : theta * denom ≤ gMinus x dMinus := by
    have h1 : theta - 1 + theta * (denom - 1) + (1 - gMinus x dMinus) ≤ 0 := by
      have : theta - 1 = u ⬝ᵥ y - v ⬝ᵥ x := by dsimp [theta]; ring
      linarith
    linarith
  rw [hgPEq, mul_one_div, le_div_iff₀ hDenomPos]
  have hThetaEq : u ⬝ᵥ y - v ⬝ᵥ x + 1 = theta := by dsimp [theta]; ring
  rwa [hThetaEq]

/-- Five-DMU Table 1 input vectors (`manuscript_0419.tex:313-378`). -/
@[expose] def table1X : Fin 5 → Fin 2 → ℝ
  | 0 => ![4, 3]
  | 1 => ![6, 20]
  | 2 => ![8, 1]
  | 3 => ![8, 1]
  | 4 => ![2, 4]

/-- Definitional unfolding of `table1X`. -/
lemma table1X_def :
    table1X = ![ ![4, 3], ![6, 20], ![8, 1], ![8, 1], ![2, 4] ] := by
  ext j i
  fin_cases j <;> fin_cases i <;> rfl

/-- Five-DMU Table 1 output vectors (`manuscript_0419.tex:313-378`). -/
@[expose] def table1Y : Fin 5 → Fin 2 → ℝ
  | 0 => ![2, 3]
  | 1 => ![1, 1]
  | 2 => ![6, 2]
  | 3 => ![6, 1]
  | 4 => ![1, 4]

/-- Definitional unfolding of `table1Y`. -/
lemma table1Y_def :
    table1Y = ![ ![2, 3], ![1, 1], ![6, 2], ![6, 1], ![1, 4] ] := by
  ext j r
  fin_cases j <;> fin_cases r <;> rfl

/-- Assurance-region matrix `P = Q = [[1, -2], [-1, 1]]` (`\eqref{eqPQ}`). -/
@[expose] def table1PQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -2], ![-1, 1]]

/-- Definitional unfolding of `table1PQ`. -/
lemma table1PQ_def : table1PQ = Matrix.of ![![1, -2], ![-1, 1]] := rfl

lemma table1PQ_eq_thompson :
    table1PQ = thompsonARMat ![0, 1] ![0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [table1PQ]

lemma table1PQ_satisfiesVcon : SatisfiesVcon table1PQ := by
  rw [table1PQ_eq_thompson]
  exact thompsonARMat_satisfiesVcon fun k hk ↦ by
    fin_cases k
    · exact absurd rfl hk
    · norm_num

lemma table1PQ_satisfiesVconNonempty : SatisfiesVconNonempty table1PQ := by
  rw [table1PQ_eq_thompson]
  refine thompsonARMat_satisfiesVconNonempty ?_ ?_
  · intro k hk; fin_cases k
    · exact absurd rfl hk
    · norm_num
  · intro k hk; fin_cases k
    · exact absurd rfl hk
    · norm_num

lemma table1PQ_satisfiesUcon : SatisfiesUcon table1PQ := by
  rw [table1PQ_eq_thompson]
  refine thompsonARMat_satisfiesUcon ?_ ?_
  · intro k hk; fin_cases k
    · exact absurd rfl hk
    · norm_num
  · intro k hk; fin_cases k
    · exact absurd rfl hk
    · norm_num

/-- Positivity of Table 1 DMU inputs. -/
lemma table1X_pos (j : Fin 5) : IsPosVec (table1X j) := fun i ↦ by
  fin_cases j <;> fin_cases i <;> norm_num [table1X]

/-- Positivity of Table 1 DMU outputs. -/
lemma table1Y_pos (j : Fin 5) : IsPosVec (table1Y j) := fun r ↦ by
  fin_cases j <;> fin_cases r <;> norm_num [table1Y]

private lemma dmuB_primal_witness :
    let lam : Fin 5 → ℝ := ![0, 0, 3 / 22, 0, 2 / 11]
    let alpha : Fin 2 → ℝ := ![421 / 22, 0]
    let beta : Fin 2 → ℝ := ![0, 0]
    let dM : Fin 2 → ℝ := ![521 / 22, 0]
    let dP : Fin 2 → ℝ := ![0, 0]
    SBMARFeasible table1X table1Y table1PQ table1PQ (table1X 1) (table1Y 1)
      lam alpha beta dM dP ∧
      gMinus (table1X 1) dM * gPlus (table1Y 1) dP = -257 / 264 ∧
      gMinus (table1X 1) dM * hPlus (table1Y 1) dP = -257 / 264 := by
  intro lam alpha beta dM dP
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [lam]
  · intro a; fin_cases a <;> norm_num [alpha]
  · intro b; fin_cases b <;> norm_num [beta]
  · intro i; fin_cases i <;> norm_num [dM]
  · intro r; fin_cases r <;> norm_num [dP]
  · intro i; fin_cases i <;>
      norm_num [lam, alpha, dM, table1X, table1PQ, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        Fin.sum_univ_two]
  · intro r; fin_cases r <;>
      norm_num [lam, beta, dP, table1Y, table1PQ, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        Fin.sum_univ_two]
  · norm_num [gMinus_def, gPlus_def, dM, dP, table1X, table1Y, Fin.sum_univ_two]
  · norm_num [gMinus_def, hPlus_def, dM, dP, table1X, table1Y, Fin.sum_univ_two]

private lemma dmuB_dual_witness :
    let v : Fin 2 → ℝ := ![1 / 12, 1 / 12]
    let u : Fin 2 → ℝ := ![1 / 11, 9 / 88]
    SBMARDualFeasible table1X table1Y table1PQ table1PQ (table1X 1) (table1Y 1) v u ∧
      u ⬝ᵥ table1Y 1 - v ⬝ᵥ table1X 1 + 1 = -257 / 264 := by
  intro v u
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j; fin_cases j <;>
      norm_num [v, u, table1X, table1Y, dotProduct, Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num [v, table1X]
  · intro r; fin_cases r <;>
      norm_num [v, u, table1X, table1Y, dotProduct, Fin.sum_univ_two]
  · intro a; fin_cases a <;>
      norm_num [v, table1PQ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro b; fin_cases b <;>
      norm_num [u, table1PQ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [v, u, table1X, table1Y, dotProduct, Fin.sum_univ_two]

/-- **Section 2 counterexample (`manuscript_0419.tex:329-341`)**: SBM-AR attains the negative
optimal efficiency score `-257/264 < 0` at `DMU_B`. -/
theorem dmuB_sbmARVal_eq :
    sbmARVal table1X table1Y table1PQ table1PQ (table1X 1) (table1Y 1) = -257 / 264 := by
  obtain ⟨hP, hVal, _⟩ := dmuB_primal_witness
  obtain ⟨hD, hDVal⟩ := dmuB_dual_witness
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨-257 / 264, ?_⟩ ⟨_, _, _, _, _, hP, hVal.symm⟩
    rintro _ ⟨lam', alpha', beta', dM', dP', hP', rfl⟩
    linarith [sbmAR_weak_duality (table1X_pos 1) (table1Y_pos 1) hP' hD]
  · refine le_csInf ⟨_, _, _, _, _, _, hP, hVal.symm⟩ ?_
    rintro _ ⟨lam', alpha', beta', dM', dP', hP', rfl⟩
    linarith [sbmAR_weak_duality (table1X_pos 1) (table1Y_pos 1) hP' hD]

/-- **Section 2 counterexample (`manuscript_0419.tex:339-341`)**: BRWZ-AR also attains the
negative optimal efficiency score `-257/264 < 0` at `DMU_B`. -/
theorem dmuB_brwzARVal_eq :
    brwzARVal table1X table1Y table1PQ table1PQ (table1X 1) (table1Y 1) = -257 / 264 := by
  obtain ⟨hP, _, hVal⟩ := dmuB_primal_witness
  obtain ⟨hD, hDVal⟩ := dmuB_dual_witness
  let v : Fin 2 → ℝ := ![1 / 12, 1 / 12]
  let u : Fin 2 → ℝ := ![1 / 11, 9 / 88]
  have hBound : ∀ lam' alpha' beta' dM' dP',
      SBMARFeasible table1X table1Y table1PQ table1PQ (table1X 1) (table1Y 1)
        lam' alpha' beta' dM' dP' →
      -257 / 264 ≤ gMinus (table1X 1) dM' * hPlus (table1Y 1) dP' := by
    intro lam' alpha' beta' dM' dP' hP'
    obtain ⟨hlam, ha, hb, hdM, hdP, hxEq, hyEq⟩ := hP'
    have hVdot : v ⬝ᵥ dM' + u ⬝ᵥ dP' ≤ 521 / 264 := by
      have hvx : v ⬝ᵥ table1X 1 - v ⬝ᵥ dM' =
          (∑ j, lam' j * (v ⬝ᵥ table1X j)) - alpha' ⬝ᵥ (table1PQᵀ *ᵥ v) := by
        have h1 : v ⬝ᵥ table1X 1 - v ⬝ᵥ dM' = ∑ i, v i * (table1X 1 i - dM' i) := by
          simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
        have h2 : ∑ i, v i * (table1X 1 i - dM' i) =
            ∑ i, v i * ((∑ j, lam' j * table1X j i) - (table1PQ *ᵥ alpha') i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have := hxEq i; congr 1; linarith
        have h3 : ∑ i, v i * ((∑ j, lam' j * table1X j i) - (table1PQ *ᵥ alpha') i) =
            (∑ j, lam' j * (v ⬝ᵥ table1X j)) - alpha' ⬝ᵥ (table1PQᵀ *ᵥ v) := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, sum_mul_mulVec_eq]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      have huy : u ⬝ᵥ table1Y 1 + u ⬝ᵥ dP' =
          (∑ j, lam' j * (u ⬝ᵥ table1Y j)) + beta' ⬝ᵥ (table1PQᵀ *ᵥ u) := by
        have h1 : u ⬝ᵥ table1Y 1 + u ⬝ᵥ dP' = ∑ r, u r * (table1Y 1 r + dP' r) := by
          simp [dotProduct, mul_add, Finset.sum_add_distrib]
        have h2 : ∑ r, u r * (table1Y 1 r + dP' r) =
            ∑ r, u r * ((∑ j, lam' j * table1Y j r) + (table1PQ *ᵥ beta') r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have := hyEq r; congr 1; linarith
        have h3 : ∑ r, u r * ((∑ j, lam' j * table1Y j r) + (table1PQ *ᵥ beta') r) =
            (∑ j, lam' j * (u ⬝ᵥ table1Y j)) + beta' ⬝ᵥ (table1PQᵀ *ᵥ u) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, sum_mul_mulVec_eq]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        linarith
      have hLam : ∑ j, lam' j * (u ⬝ᵥ table1Y j - v ⬝ᵥ table1X j) ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam j) (hD.1 j)
      have hA : alpha' ⬝ᵥ (table1PQᵀ *ᵥ v) ≤ 0 :=
        Finset.sum_nonpos fun a _ ↦ mul_nonpos_of_nonneg_of_nonpos (ha a) (hD.2.2.2.1 a)
      have hB : beta' ⬝ᵥ (table1PQᵀ *ᵥ u) ≤ 0 :=
        Finset.sum_nonpos fun b _ ↦ mul_nonpos_of_nonneg_of_nonpos (hb b) (hD.2.2.2.2 b)
      have hsub : ∑ j, lam' j * (u ⬝ᵥ table1Y j - v ⬝ᵥ table1X j) =
          (∑ j, lam' j * (u ⬝ᵥ table1Y j)) - ∑ j, lam' j * (v ⬝ᵥ table1X j) := by
        simp [mul_sub, Finset.sum_sub_distrib]
      have hObj : v ⬝ᵥ table1X 1 - u ⬝ᵥ table1Y 1 = 521 / 264 := by
        norm_num [v, u, table1X, table1Y, dotProduct, Fin.sum_univ_two]
      linarith
    have huDot : 0 ≤ u ⬝ᵥ dP' := by
      refine Finset.sum_nonneg fun r _ ↦ mul_nonneg ?_ (hdP r)
      fin_cases r <;> norm_num [u]
    have hgMGe : -257 / 264 ≤ gMinus (table1X 1) dM' := by
      have hd0 := hdM 0
      have hd1 := hdM 1
      have hvd : v ⬝ᵥ dM' = dM' 0 / 12 + dM' 1 / 12 := by
        norm_num [v, dotProduct, Fin.sum_univ_two]; ring
      have hgm : gMinus (table1X 1) dM' = 1 - (dM' 0 / 12 + dM' 1 / 40) := by
        norm_num [gMinus_def, table1X, Fin.sum_univ_two]; ring
      linarith
    have hhPPos : 0 < hPlus (table1Y 1) dP' := hPlus_pos_of_nonneg (table1Y_pos 1) hdP
    have hhPLe : hPlus (table1Y 1) dP' ≤ 1 := by
      have h := hPlus_le_of_le (table1Y_pos 1) (d₁ := 0) (fun _ ↦ le_rfl) hdP
      simpa using h
    rcases le_or_gt (gMinus (table1X 1) dM') 0 with hmLe | hmPos
    · calc -257 / 264 = (-257 / 264) * 1 := by ring
        _ ≤ gMinus (table1X 1) dM' * 1 := by linarith
        _ ≤ gMinus (table1X 1) dM' * hPlus (table1Y 1) dP' := by
          nlinarith
    · exact le_trans (by norm_num) (mul_pos hmPos hhPPos).le
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨-257 / 264, ?_⟩ ⟨_, _, _, _, _, hP, hVal.symm⟩
    rintro _ ⟨lam', alpha', beta', dM', dP', hP', rfl⟩
    exact hBound lam' alpha' beta' dM' dP' hP'
  · refine le_csInf ⟨_, _, _, _, _, _, hP, hVal.symm⟩ ?_
    rintro _ ⟨lam', alpha', beta', dM', dP', hP', rfl⟩
    exact hBound lam' alpha' beta' dM' dP' hP'

/-- `DMU_E` in Table 1 lies on the strongly efficient frontier `∂^s(T)` (`manuscript_0419.tex:327`).
-/
theorem dmuE_mem_strongFrontier :
    (table1X 4, table1Y 4) ∈ strongFrontier (pps table1X table1Y table1PQ table1PQ) := by
  refine ⟨dmu_mem_pps table1X table1Y table1PQ table1PQ 4, ?_⟩
  rintro ⟨x', y'⟩ hx' hy' hNe ⟨lam, alpha, beta, hlam, ha, hb, hxLe, hyLe⟩
  let v : Fin 2 → ℝ := ![753 / 1000, 7535 / 10000]
  let u : Fin 2 → ℝ := ![52 / 100, 1]
  have hvPos : IsPosVec v := fun i ↦ by fin_cases i <;> norm_num [v]
  have huPos : IsPosVec u := fun r ↦ by fin_cases r <;> norm_num [u]
  have hDiff : 0 ≤ v ⬝ᵥ x' - u ⬝ᵥ y' := by
    have hvx : v ⬝ᵥ x' ≥ (∑ j, lam j * (v ⬝ᵥ table1X j)) - alpha ⬝ᵥ (table1PQᵀ *ᵥ v) := by
      have h1 : ∑ i, v i * ((∑ j, lam j * table1X j i) - (table1PQ *ᵥ alpha) i) ≤
          ∑ i, v i * x' i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hxLe i) (hvPos i).le
      have h2 : ∑ i, v i * ((∑ j, lam j * table1X j i) - (table1PQ *ᵥ alpha) i) =
          (∑ j, lam j * (v ⬝ᵥ table1X j)) - alpha ⬝ᵥ (table1PQᵀ *ᵥ v) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, sum_mul_mulVec_eq]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith [show v ⬝ᵥ x' = ∑ i, v i * x' i from rfl]
    have huy : u ⬝ᵥ y' ≤ (∑ j, lam j * (u ⬝ᵥ table1Y j)) + beta ⬝ᵥ (table1PQᵀ *ᵥ u) := by
      have h1 : ∑ r, u r * y' r ≤
          ∑ r, u r * ((∑ j, lam j * table1Y j r) + (table1PQ *ᵥ beta) r) :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hyLe r) (huPos r).le
      have h2 : ∑ r, u r * ((∑ j, lam j * table1Y j r) + (table1PQ *ᵥ beta) r) =
          (∑ j, lam j * (u ⬝ᵥ table1Y j)) + beta ⬝ᵥ (table1PQᵀ *ᵥ u) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, sum_mul_mulVec_eq]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      linarith [show u ⬝ᵥ y' = ∑ r, u r * y' r from rfl]
    have hLam : ∑ j, lam j * (u ⬝ᵥ table1Y j - v ⬝ᵥ table1X j) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam j) (by
        fin_cases j <;> norm_num [v, u, table1X, table1Y, dotProduct, Fin.sum_univ_two])
    have hA : alpha ⬝ᵥ (table1PQᵀ *ᵥ v) ≤ 0 :=
      Finset.sum_nonpos fun a _ ↦ mul_nonpos_of_nonneg_of_nonpos (ha a) (by
        fin_cases a <;> norm_num [v, table1PQ, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    have hB : beta ⬝ᵥ (table1PQᵀ *ᵥ u) ≤ 0 :=
      Finset.sum_nonpos fun b _ ↦ mul_nonpos_of_nonneg_of_nonpos (hb b) (by
        fin_cases b <;> norm_num [u, table1PQ, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    have hsub : ∑ j, lam j * (u ⬝ᵥ table1Y j - v ⬝ᵥ table1X j) =
        (∑ j, lam j * (u ⬝ᵥ table1Y j)) - ∑ j, lam j * (v ⬝ᵥ table1X j) := by
      simp [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hE : v ⬝ᵥ table1X 4 - u ⬝ᵥ table1Y 4 = 0 := by
    norm_num [v, u, table1X, table1Y, dotProduct, Fin.sum_univ_two]
  have hStrict : v ⬝ᵥ x' - u ⬝ᵥ y' < v ⬝ᵥ table1X 4 - u ⬝ᵥ table1Y 4 := by
    have hvLe : v ⬝ᵥ x' ≤ v ⬝ᵥ table1X 4 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx' i) (hvPos i).le
    have huLe : u ⬝ᵥ table1Y 4 ≤ u ⬝ᵥ y' :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hy' r) (huPos r).le
    rcases hNe with hNex | hNey
    · have hex : ∃ i, x' i < table1X 4 i := by
        by_contra hAll; push Not at hAll
        exact hNex (funext fun i ↦ le_antisymm (hx' i) (hAll i))
      obtain ⟨i₀, hi₀⟩ := hex
      have hvLt : v ⬝ᵥ x' < v ⬝ᵥ table1X 4 :=
        Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hx' i) (hvPos i).le)
          ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hi₀ (hvPos i₀)⟩
      linarith
    · have hex : ∃ r, table1Y 4 r < y' r := by
        by_contra hAll; push Not at hAll
        exact hNey (funext fun r ↦ le_antisymm (hAll r) (hy' r))
      obtain ⟨r₀, hr₀⟩ := hex
      have huLt : u ⬝ᵥ table1Y 4 < u ⬝ᵥ y' :=
        Finset.sum_lt_sum (fun r _ ↦ mul_le_mul_of_nonneg_left (hy' r) (huPos r).le)
          ⟨r₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hr₀ (huPos r₀)⟩
      linarith
  linarith

/-- `DMU_A` in Table 1 is inefficient (`∉ ∂^s(T)`, `manuscript_0419.tex:325`). -/
theorem dmuA_notMem_strongFrontier :
    (table1X 0, table1Y 0) ∉ strongFrontier (pps table1X table1Y table1PQ table1PQ) := by
  intro h
  have hDom : (![4, 3], ![8 / 3, 10 / 3]) ∈ pps table1X table1Y table1PQ table1PQ := by
    refine ⟨![0, 0, 1 / 3, 0, 2 / 3], 0, 0,
      fun j ↦ by fin_cases j <;> norm_num, fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_, ?_⟩
    · intro i; fin_cases i <;>
        norm_num [table1X, Fin.sum_univ_five]
    · intro r; fin_cases r <;>
        norm_num [table1Y, Fin.sum_univ_five]
  refine h.2 (![4, 3], ![8 / 3, 10 / 3]) ?_ ?_ ?_ hDom
  · intro i; fin_cases i <;> norm_num [table1X]
  · intro r; fin_cases r <;> norm_num [table1Y]
  · right; intro hEq; have h0 := congrFun hEq 0; norm_num [table1Y] at h0

/-- `DMU_B` in Table 1 is inefficient (`∉ ∂^s(T)`, `manuscript_0419.tex:324`). -/
theorem dmuB_notMem_strongFrontier :
    (table1X 1, table1Y 1) ∉ strongFrontier (pps table1X table1Y table1PQ table1PQ) := by
  intro h
  refine h.2 (table1X 4, table1Y 4) ?_ ?_ ?_ (dmu_mem_pps _ _ _ _ 4)
  · intro i; fin_cases i <;> norm_num [table1X]
  · intro r; fin_cases r <;> norm_num [table1Y]
  · left; intro hEq; have h0 := congrFun hEq 0; norm_num [table1X] at h0

/-- `DMU_D` in Table 1 is inefficient (`∉ ∂^s(T)`, `manuscript_0419.tex:325`). -/
theorem dmuD_notMem_strongFrontier :
    (table1X 3, table1Y 3) ∉ strongFrontier (pps table1X table1Y table1PQ table1PQ) := by
  intro h
  refine h.2 (table1X 2, table1Y 2) ?_ ?_ ?_ (dmu_mem_pps _ _ _ _ 2)
  · intro i; fin_cases i <;> norm_num [table1X]
  · intro r; fin_cases r <;> norm_num [table1Y]
  · right; intro hEq; have h1 := congrFun hEq 1; norm_num [table1Y] at h1

end Section2Counterexample

end Papers.arxiv_2404_14820
