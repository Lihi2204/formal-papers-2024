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

public import Papers.arxiv_2404_14820.EfficiencyTheorems

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotonicity Properties and Section 6 Nonnegativity Invariance

Formalizes the sound monotonicity results, repaired `(WM)` theorems, and Section 6 frontier
invariance from Hori and Sekitani (`arXiv:2404.14820`):

- `DNatPlus_weaklyMonotoneOn`, `DNatPlus_lt_of_ne`, `DPlus_weaklyMonotoneOn`,
  `DPlus_lt_of_ne`: unconditional `(WM)` and strict monotonicity of `D^{♮+}` and `D^+`.
- `DNatMinus_le_of_le_one`, `DNatMinus_lt_of_lt_one`, `DMinus_le_of_le_one`,
  `DMinus_lt_of_lt_one`: `(WM)` and strict monotonicity of `D^{♮-}` / `D^-` whenever the
  dominated point satisfies `D^{♮-} ≤ 1` (resp. `< 1`).
- `theorem10_sm_of_nonneg`, `theorem10_sm`, `theorem5_sm_of_nonneg`, `theorem5_sm`: `(SM)` and
  `(WM)` for `F_B^♮` and `F_B` when `m ≤ s`.
- Repaired `(WM)` theorems: `F_SNat_wm_of_m_eq_one`, `F_S_wm_of_m_eq_one`,
  `F_SNat_le_of_DNatMinus_le_one`, `F_S_le_of_DMinus_le_one`,
  `F_BNat_le_of_DNatMinus_le_one`, `F_B_le_of_DMinus_le_one`.
- Section 6 (`manuscript_0419.tex:888-900`): `nonnegQuad`, `strongFrontier_pps_inter_nonneg`,
  `theorem5_nonneg_pps_invariant`, and `F_BNat_nonneg_pps_invariant`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2404_14820

section DistanceMonotonicity

private lemma rayMaxOut_mono {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x x' : Fin m → ℝ} {y y' : Fin s → ℝ}
    (hxT : (x, y) ∈ pps X Y P Q) (hx'T : (x', y') ∈ pps X Y P Q)
    (hy : IsNonnegVec y) (hy' : IsNonnegVec y')
    (hxLe : x ≤ x') (hyLe : y' ≤ y) {r : Fin s} (hy'r : 0 < y' r) :
    rayMaxOut X Y P Q x y r ≤ rayMaxOut X Y P Q x' y' r ∧
      ((x ≠ x' ∨ y ≠ y') → rayMaxOut X Y P Q x y r < rayMaxOut X Y P Q x' y' r) := by
  have hyr : 0 < y r := lt_of_lt_of_le hy'r (hyLe r)
  let d := rayMaxOut X Y P Q x y r
  let d' := rayMaxOut X Y P Q x' y' r
  obtain ⟨hd0, hpStrong, _⟩ :=
    rayMaxOut_attained_and_mem_strongFrontier hX hV hVne hU hxT hy hyr
  obtain ⟨_, hqStrong, _⟩ :=
    rayMaxOut_attained_and_mem_strongFrontier hX hV hVne hU hx'T hy' hy'r
  have hpMem : (x, y + (d * y r) • Pi.single r 1) ∈ pps X Y P Q := hpStrong.1
  have hGe : (1 + d) * y r ≤ (1 + d') * y' r := by
    by_contra hLt
    push Not at hLt
    refine hqStrong.2 (x, y + (d * y r) • Pi.single r 1) hxLe (fun l ↦ ?_) ?_ hpMem
    · by_cases hl : l = r
      · subst hl
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hl, mul_zero,
          add_zero]
        exact hyLe l
    · right; intro hEq
      have hrEq := congrFun hEq r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hrEq
      linarith
  have hWeak : d ≤ d' := by
    have hMul : (1 + d) * y' r ≤ (1 + d') * y' r := by
      have h1 : (1 + d) * y' r ≤ (1 + d) * y r :=
        mul_le_mul_of_nonneg_left (hyLe r) (by linarith)
      exact h1.trans hGe
    have h1 : 1 + d ≤ 1 + d' := le_of_mul_le_mul_right hMul hy'r
    linarith
  refine ⟨hWeak, fun hNe ↦ ?_⟩
  rcases eq_or_lt_of_le hGe with hEq | hLt
  · have hEqPt : x = x' ∧ y' + (d' * y' r) • Pi.single r 1 = y + (d * y r) • Pi.single r 1 := by
      by_contra hNotEq
      rw [not_and_or] at hNotEq
      refine hqStrong.2 (x, y + (d * y r) • Pi.single r 1) hxLe (fun l ↦ ?_) ?_ hpMem
      · by_cases hl : l = r
        · subst hl
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
          linarith
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hl, mul_zero,
            add_zero]
          exact hyLe l
      · rcases hNotEq with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Ne.symm h2)
    have hyNe : y' ≠ y := by
      rcases hNe with h1 | h2
      · exact absurd hEqPt.1 h1
      · exact h2.symm
    have hyLt : ∃ l₀ : Fin s, y' l₀ < y l₀ := by
      by_contra hAll
      push Not at hAll
      exact hyNe (funext fun l ↦ le_antisymm (hyLe l) (hAll l))
    obtain ⟨l₀, hl₀⟩ := hyLt
    by_cases hlr : l₀ = r
    · subst hlr
      have h1 : (1 + d) * y' l₀ < (1 + d) * y l₀ := mul_lt_mul_of_pos_left hl₀ (by linarith)
      have h2 : (1 + d) * y' l₀ < (1 + d') * y' l₀ := by linarith
      have h3 : 1 + d < 1 + d' := lt_of_mul_lt_mul_right h2 hy'r.le
      linarith
    · have hlEq := congrFun hEqPt.2 l₀
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hlr, mul_zero,
        add_zero] at hlEq
      linarith
  · have h1 : (1 + d) * y' r < (1 + d') * y' r :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hyLe r) (by linarith)) hLt
    have h2 : 1 + d < 1 + d' := lt_of_mul_lt_mul_right h1 hy'r.le
    linarith

/-- Unconditional weak monotonicity `(WM)` of `D^{♮+}` on `nonnegNzDomain`. -/
theorem DNatPlus_weaklyMonotoneOn {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x x' : Fin m → ℝ} {y y' : Fin s → ℝ}
    (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) (hx'y' : (x', y') ∈ nonnegNzDomain X Y P Q)
    (hxLe : x ≤ x') (hyLe : y' ≤ y) :
    DNatPlus X Y P Q x y ≤ DNatPlus X Y P Q x' y' := by
  have hy'S := supportIdx_nonempty_of_isNonnegVec_ne_zero hx'y'.2.2.2.1 hx'y'.2.2.2.2
  have h8 := lemma8 hX hV hVne hU hxy
  have h8' := lemma8 hX hV hVne hU hx'y'
  dsimp only at h8 h8'
  obtain ⟨r', hr'Mem, hr'Eq⟩ := Finset.exists_mem_eq_inf' hy'S (rayMaxOut X Y P Q x' y')
  dsimp only at hr'Mem hr'Eq
  have hy'r' : 0 < y' r' := mem_supportIdx_iff.mp hr'Mem
  have hyr'Mem : r' ∈ supportIdx y := mem_supportIdx_iff.mpr (lt_of_lt_of_le hy'r' (hyLe r'))
  have hMono := (rayMaxOut_mono hX hV hVne hU hxy.1 hx'y'.1 hxy.2.2.2.1 hx'y'.2.2.2.1
    hxLe hyLe hy'r').1
  rw [h8.2.2, h8'.2.2, hr'Eq]
  exact (Finset.inf'_le (rayMaxOut X Y P Q x y) hyr'Mem).trans hMono

/-- Strict monotonicity of `D^{♮+}` on `nonnegNzDomain` whenever `(x, y) ≠ (x', y')`. -/
theorem DNatPlus_lt_of_ne {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x x' : Fin m → ℝ} {y y' : Fin s → ℝ}
    (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) (hx'y' : (x', y') ∈ nonnegNzDomain X Y P Q)
    (hxLe : x ≤ x') (hyLe : y' ≤ y) (hNe : x ≠ x' ∨ y ≠ y') :
    DNatPlus X Y P Q x y < DNatPlus X Y P Q x' y' := by
  have hy'S := supportIdx_nonempty_of_isNonnegVec_ne_zero hx'y'.2.2.2.1 hx'y'.2.2.2.2
  have h8 := lemma8 hX hV hVne hU hxy
  have h8' := lemma8 hX hV hVne hU hx'y'
  dsimp only at h8 h8'
  obtain ⟨r', hr'Mem, hr'Eq⟩ := Finset.exists_mem_eq_inf' hy'S (rayMaxOut X Y P Q x' y')
  dsimp only at hr'Mem hr'Eq
  have hy'r' : 0 < y' r' := mem_supportIdx_iff.mp hr'Mem
  have hyr'Mem : r' ∈ supportIdx y := mem_supportIdx_iff.mpr (lt_of_lt_of_le hy'r' (hyLe r'))
  have hMono := (rayMaxOut_mono hX hV hVne hU hxy.1 hx'y'.1 hxy.2.2.2.1 hx'y'.2.2.2.1
    hxLe hyLe hy'r').2 hNe
  rw [h8.2.2, h8'.2.2, hr'Eq]
  exact lt_of_le_of_lt (Finset.inf'_le (rayMaxOut X Y P Q x y) hyr'Mem) hMono

/-- Unconditional weak monotonicity `(WM)` of `D^+` on `posDomain`. -/
theorem DPlus_weaklyMonotoneOn {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x x' : Fin m → ℝ} {y y' : Fin s → ℝ}
    (hxy : (x, y) ∈ posDomain X Y P Q) (hx'y' : (x', y') ∈ posDomain X Y P Q)
    (hxLe : x ≤ x') (hyLe : y' ≤ y) :
    DPlus X Y P Q x y ≤ DPlus X Y P Q x' y' := by
  rw [DPlus_eq_DNatPlus_of_pos X Y P Q x hxy.2.2,
    DPlus_eq_DNatPlus_of_pos X Y P Q x' hx'y'.2.2]
  exact DNatPlus_weaklyMonotoneOn hX hV hVne hU
    (posDomain_subset_nonnegNzDomain X Y P Q hxy)
    (posDomain_subset_nonnegNzDomain X Y P Q hx'y') hxLe hyLe

/-- Strict monotonicity of `D^+` on `posDomain` whenever `(x, y) ≠ (x', y')`. -/
theorem DPlus_lt_of_ne {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x x' : Fin m → ℝ} {y y' : Fin s → ℝ}
    (hxy : (x, y) ∈ posDomain X Y P Q) (hx'y' : (x', y') ∈ posDomain X Y P Q)
    (hxLe : x ≤ x') (hyLe : y' ≤ y) (hNe : x ≠ x' ∨ y ≠ y') :
    DPlus X Y P Q x y < DPlus X Y P Q x' y' := by
  rw [DPlus_eq_DNatPlus_of_pos X Y P Q x hxy.2.2,
    DPlus_eq_DNatPlus_of_pos X Y P Q x' hx'y'.2.2]
  exact DNatPlus_lt_of_ne hX hV hVne hU
    (posDomain_subset_nonnegNzDomain X Y P Q hxy)
    (posDomain_subset_nonnegNzDomain X Y P Q hx'y') hxLe hyLe hNe

private lemma pos_at_rayMaxIn_of_lt_one {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x x' : Fin m → ℝ} {y y' : Fin s → ℝ}
    (hxT : (x, y) ∈ pps X Y P Q) (hx'T : (x', y') ∈ pps X Y P Q)
    (hx : IsNonnegVec x) (hy' : IsNonnegVec y') (hy'Ne : y' ≠ 0)
    (hxLe : x ≤ x') (hyLe : y' ≤ y) {i : Fin m} (hx'i : 0 < x' i)
    (hd'Lt : rayMaxIn X Y P Q x' y' i < 1) :
    0 < x i := by
  let d' := rayMaxIn X Y P Q x' y' i
  obtain ⟨_, hqStrong, _⟩ :=
    rayMaxIn_attained_and_mem_strongFrontier hX hV hVne hU hx'T hy' hy'Ne hx'i
  by_contra hLe0
  have hxi0 : x i = 0 := le_antisymm (not_lt.mp hLe0) (hx i)
  refine hqStrong.2 (x, y) (fun k ↦ ?_) hyLe ?_ hxT
  · by_cases hk : k = i
    · subst hk
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      have : 0 < (1 - d') * x' k := mul_pos (sub_pos.mpr hd'Lt) hx'i
      linarith
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hk, mul_zero,
        sub_zero]
      exact hxLe k
  · left; intro hEq
    have hiEq := congrFun hEq i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hiEq
    have : 0 < (1 - d') * x' i := mul_pos (sub_pos.mpr hd'Lt) hx'i
    linarith

private lemma rayMaxIn_mono_of_pos_le_one {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x x' : Fin m → ℝ} {y y' : Fin s → ℝ}
    (hxT : (x, y) ∈ pps X Y P Q) (hx'T : (x', y') ∈ pps X Y P Q)
    (hy : IsNonnegVec y) (hyNe : y ≠ 0) (hy' : IsNonnegVec y') (hy'Ne : y' ≠ 0)
    (hxLe : x ≤ x') (hyLe : y' ≤ y) {i : Fin m} (hxi : 0 < x i) (hx'i : 0 < x' i)
    (hd'Le : rayMaxIn X Y P Q x' y' i ≤ 1) :
    rayMaxIn X Y P Q x y i ≤ rayMaxIn X Y P Q x' y' i ∧
      (rayMaxIn X Y P Q x' y' i < 1 → (x ≠ x' ∨ y ≠ y') →
        rayMaxIn X Y P Q x y i < rayMaxIn X Y P Q x' y' i) := by
  let d := rayMaxIn X Y P Q x y i
  let d' := rayMaxIn X Y P Q x' y' i
  obtain ⟨_, hpStrong, _⟩ :=
    rayMaxIn_attained_and_mem_strongFrontier hX hV hVne hU hxT hy hyNe hxi
  obtain ⟨_, hqStrong, _⟩ :=
    rayMaxIn_attained_and_mem_strongFrontier hX hV hVne hU hx'T hy' hy'Ne hx'i
  have hpMem : (x - (d * x i) • Pi.single i 1, y) ∈ pps X Y P Q := hpStrong.1
  have hGe : (1 - d') * x' i ≤ (1 - d) * x i := by
    by_contra hLt
    push Not at hLt
    refine hqStrong.2 (x - (d * x i) • Pi.single i 1, y) (fun k ↦ ?_) hyLe ?_ hpMem
    · by_cases hk : k = i
      · subst hk
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        linarith
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hk, mul_zero,
          sub_zero]
        exact hxLe k
    · left; intro hEq
      have hiEq := congrFun hEq i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hiEq
      linarith
  have hWeak : d ≤ d' := by
    have hMul : (1 - d') * x i ≤ (1 - d) * x i := by
      have h1 : (1 - d') * x i ≤ (1 - d') * x' i :=
        mul_le_mul_of_nonneg_left (hxLe i) (sub_nonneg.mpr hd'Le)
      exact h1.trans hGe
    have h1 : 1 - d' ≤ 1 - d := le_of_mul_le_mul_right hMul hxi
    linarith
  refine ⟨hWeak, fun hd'Lt hNe ↦ ?_⟩
  rcases eq_or_lt_of_le hGe with hEq | hLt
  · have hEqPt : x - (d * x i) • Pi.single i 1 = x' - (d' * x' i) • Pi.single i 1 ∧ y = y' := by
      by_contra hNotEq
      rw [not_and_or] at hNotEq
      refine hqStrong.2 (x - (d * x i) • Pi.single i 1, y) (fun k ↦ ?_) hyLe ?_ hpMem
      · by_cases hk : k = i
        · subst hk
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
          linarith
        · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hk, mul_zero,
            sub_zero]
          exact hxLe k
      · rcases hNotEq with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2
    have hxNe : x ≠ x' := by
      rcases hNe with h1 | h2
      · exact h1
      · exact absurd hEqPt.2 h2
    have hxLt : ∃ k₀ : Fin m, x k₀ < x' k₀ := by
      by_contra hAll
      push Not at hAll
      exact hxNe (funext fun k ↦ le_antisymm (hxLe k) (hAll k))
    obtain ⟨k₀, hk₀⟩ := hxLt
    by_cases hki : k₀ = i
    · subst hki
      have h1 : (1 - d') * x k₀ < (1 - d') * x' k₀ :=
        mul_lt_mul_of_pos_left hk₀ (sub_pos.mpr hd'Lt)
      have h2 : (1 - d') * x k₀ < (1 - d) * x k₀ := by linarith
      have h3 : 1 - d' < 1 - d := lt_of_mul_lt_mul_right h2 hxi.le
      linarith
    · have hkEq := congrFun hEqPt.1 k₀
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hki, mul_zero,
        sub_zero] at hkEq
      linarith
  · have h1 : (1 - d') * x i < (1 - d) * x i :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hxLe i) (sub_nonneg.mpr hd'Lt.le)) hLt
    have h2 : 1 - d' < 1 - d := lt_of_mul_lt_mul_right h1 hxi.le
    linarith

/-- Monotonicity of `D^{♮-}` on `nonnegNzDomain` whenever `D^{♮-}(x', y') ≤ 1`. -/
theorem DNatMinus_le_of_le_one {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x x' : Fin m → ℝ} {y y' : Fin s → ℝ}
    (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) (hx'y' : (x', y') ∈ nonnegNzDomain X Y P Q)
    (hxLe : x ≤ x') (hyLe : y' ≤ y)
    (hd'Le : DNatMinus X Y P Q x' y' ≤ 1) :
    DNatMinus X Y P Q x y ≤ DNatMinus X Y P Q x' y' := by
  have hx'S := supportIdx_nonempty_of_isNonnegVec_ne_zero hx'y'.2.1 hx'y'.2.2.1
  have h8 := lemma8 hX hV hVne hU hxy
  have h8' := lemma8 hX hV hVne hU hx'y'
  dsimp only at h8 h8'
  obtain ⟨i', hi'Mem, hi'Eq⟩ := Finset.exists_mem_eq_inf' hx'S (rayMaxIn X Y P Q x' y')
  dsimp only at hi'Mem hi'Eq
  have hx'i' : 0 < x' i' := mem_supportIdx_iff.mp hi'Mem
  have hd'RayLe : rayMaxIn X Y P Q x' y' i' ≤ 1 := by linarith [h8'.1.2, hi'Eq]
  by_cases hxi' : 0 < x i'
  · have hxi'Mem : i' ∈ supportIdx x := mem_supportIdx_iff.mpr hxi'
    have hMono := (rayMaxIn_mono_of_pos_le_one hX hV hVne hU hxy.1 hx'y'.1
      hxy.2.2.2.1 hxy.2.2.2.2 hx'y'.2.2.2.1 hx'y'.2.2.2.2 hxLe hyLe hxi' hx'i' hd'RayLe).1
    rw [h8.1.2, h8'.1.2, hi'Eq]
    exact (Finset.inf'_le (rayMaxIn X Y P Q x y) hxi'Mem).trans hMono
  · have hNotLt : ¬ rayMaxIn X Y P Q x' y' i' < 1 := fun hLt ↦
      hxi' (pos_at_rayMaxIn_of_lt_one hX hV hVne hU hxy.1 hx'y'.1 hxy.2.1
        hx'y'.2.2.2.1 hx'y'.2.2.2.2 hxLe hyLe hx'i' hLt)
    have hd'Eq1 : rayMaxIn X Y P Q x' y' i' = 1 := le_antisymm hd'RayLe (not_lt.mp hNotLt)
    have hxi'0 : x i' = 0 := le_antisymm (not_lt.mp hxi') (hxy.2.1 i')
    obtain ⟨_, hqStrong, _⟩ := rayMaxIn_attained_and_mem_strongFrontier hX hV hVne hU
      hx'y'.1 hx'y'.2.2.2.1 hx'y'.2.2.2.2 hx'i'
    have hFrontXY : (x, y) ∈ strongFrontier (pps X Y P Q) := by
      have hEqPt : x = x' - (rayMaxIn X Y P Q x' y' i' * x' i') • Pi.single i' 1 ∧ y = y' := by
        by_contra hNotEq
        rw [not_and_or] at hNotEq
        refine hqStrong.2 (x, y) (fun k ↦ ?_) hyLe ?_ hxy.1
        · by_cases hk : k = i'
          · subst hk
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
              hd'Eq1, one_mul, sub_self, hxi'0, le_refl]
          · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hk, mul_zero,
              sub_zero]
            exact hxLe k
        · rcases hNotEq with h1 | h2
          · exact Or.inl h1
          · exact Or.inr h2
      rw [hEqPt.1, hEqPt.2]
      exact hqStrong
    have hDM0 := (DNatMinus_eq_zero_iff_mem_strongFrontier hX hV hVne hU hxy).mpr hFrontXY
    have hDM'Nonneg := DNatMinus_nonneg hX hV hVne hU hx'y'
    linarith

/-- Strict monotonicity of `D^{♮-}` on `nonnegNzDomain` whenever `D^{♮-}(x', y') < 1` and
`(x, y) ≠ (x', y')`. -/
theorem DNatMinus_lt_of_lt_one {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x x' : Fin m → ℝ} {y y' : Fin s → ℝ}
    (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) (hx'y' : (x', y') ∈ nonnegNzDomain X Y P Q)
    (hxLe : x ≤ x') (hyLe : y' ≤ y) (hNe : x ≠ x' ∨ y ≠ y')
    (hd'Lt : DNatMinus X Y P Q x' y' < 1) :
    DNatMinus X Y P Q x y < DNatMinus X Y P Q x' y' := by
  have hx'S := supportIdx_nonempty_of_isNonnegVec_ne_zero hx'y'.2.1 hx'y'.2.2.1
  have h8 := lemma8 hX hV hVne hU hxy
  have h8' := lemma8 hX hV hVne hU hx'y'
  dsimp only at h8 h8'
  obtain ⟨i', hi'Mem, hi'Eq⟩ := Finset.exists_mem_eq_inf' hx'S (rayMaxIn X Y P Q x' y')
  dsimp only at hi'Mem hi'Eq
  have hx'i' : 0 < x' i' := mem_supportIdx_iff.mp hi'Mem
  have hd'RayLt : rayMaxIn X Y P Q x' y' i' < 1 := by linarith [h8'.1.2, hi'Eq]
  have hxi' : 0 < x i' := pos_at_rayMaxIn_of_lt_one hX hV hVne hU hxy.1 hx'y'.1 hxy.2.1
    hx'y'.2.2.2.1 hx'y'.2.2.2.2 hxLe hyLe hx'i' hd'RayLt
  have hxi'Mem : i' ∈ supportIdx x := mem_supportIdx_iff.mpr hxi'
  have hMono := (rayMaxIn_mono_of_pos_le_one hX hV hVne hU hxy.1 hx'y'.1
    hxy.2.2.2.1 hxy.2.2.2.2 hx'y'.2.2.2.1 hx'y'.2.2.2.2 hxLe hyLe hxi' hx'i' hd'RayLt.le).2
    hd'RayLt hNe
  rw [h8.1.2, h8'.1.2, hi'Eq]
  exact lt_of_le_of_lt (Finset.inf'_le (rayMaxIn X Y P Q x y) hxi'Mem) hMono

/-- Monotonicity of `D^-` on `posDomain` whenever `D^-(x', y') ≤ 1`. -/
theorem DMinus_le_of_le_one {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x x' : Fin m → ℝ} {y y' : Fin s → ℝ}
    (hxy : (x, y) ∈ posDomain X Y P Q) (hx'y' : (x', y') ∈ posDomain X Y P Q)
    (hxLe : x ≤ x') (hyLe : y' ≤ y)
    (hd'Le : DMinus X Y P Q x' y' ≤ 1) :
    DMinus X Y P Q x y ≤ DMinus X Y P Q x' y' := by
  rw [DMinus_eq_DNatMinus_of_pos X Y P Q y hxy.2.1]
  rw [DMinus_eq_DNatMinus_of_pos X Y P Q y' hx'y'.2.1] at hd'Le ⊢
  exact DNatMinus_le_of_le_one hX hV hVne hU
    (posDomain_subset_nonnegNzDomain X Y P Q hxy)
    (posDomain_subset_nonnegNzDomain X Y P Q hx'y') hxLe hyLe hd'Le

/-- Strict monotonicity of `D^-` on `posDomain` whenever `D^-(x', y') < 1` and
`(x, y) ≠ (x', y')`. -/
theorem DMinus_lt_of_lt_one {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x x' : Fin m → ℝ} {y y' : Fin s → ℝ}
    (hxy : (x, y) ∈ posDomain X Y P Q) (hx'y' : (x', y') ∈ posDomain X Y P Q)
    (hxLe : x ≤ x') (hyLe : y' ≤ y) (hNe : x ≠ x' ∨ y ≠ y')
    (hd'Lt : DMinus X Y P Q x' y' < 1) :
    DMinus X Y P Q x y < DMinus X Y P Q x' y' := by
  rw [DMinus_eq_DNatMinus_of_pos X Y P Q y hxy.2.1]
  rw [DMinus_eq_DNatMinus_of_pos X Y P Q y' hx'y'.2.1] at hd'Lt ⊢
  exact DNatMinus_lt_of_lt_one hX hV hVne hU
    (posDomain_subset_nonnegNzDomain X Y P Q hxy)
    (posDomain_subset_nonnegNzDomain X Y P Q hx'y') hxLe hyLe hNe hd'Lt

end DistanceMonotonicity

section MeasureMonotonicity

private lemma brwz_rhs_lt_of_lt {s : ℕ} [NeZero s] {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    1 - b / ((s : ℝ) * (1 + b)) < 1 - a / ((s : ℝ) * (1 + a)) := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have h1 : 0 < (s : ℝ) * (1 + b) := mul_pos hs (by linarith)
  have h2 : 0 < (s : ℝ) * (1 + a) := mul_pos hs (by linarith)
  have hFrac : a / ((s : ℝ) * (1 + a)) < b / ((s : ℝ) * (1 + b)) := by
    rw [div_lt_div_iff₀ h2 h1]
    nlinarith
  linarith

private lemma brwz_rhs_le_of_le {s : ℕ} [NeZero s] {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    1 - b / ((s : ℝ) * (1 + b)) ≤ 1 - a / ((s : ℝ) * (1 + a)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (brwz_rhs_lt_of_lt ha hlt).le

/-- Strong monotonicity `(SM)` of `F_B^♮` on `nonnegNzDomain` whenever `m ≤ s`, under nonnegative
nonzero DMU inputs `X j` and repaired `\eqref{Vcon}` + `VconNonempty` + `\eqref{Ucon}`
(`\label{Theorem10}`, `manuscript_0419.tex:634-639`). -/
theorem theorem10_sm_of_nonneg {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    (hms : m ≤ s) :
    IsStronglyMonotoneOn (nonnegNzDomain X Y P Q) (F_BNat X Y P Q) := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hmsR : (m : ℝ) ≤ (s : ℝ) := by exact_mod_cast hms
  rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hx'y' hxLe hyLe hNe
  dsimp only at hxLe hyLe hNe ⊢
  have h9 := (lemma9 hX hV hVne hU hxy).2
  have h9' := (lemma9 hX hV hVne hU hx'y').2
  have hDP := DNatPlus_nonneg hX hV hVne hU hxy
  rw [h9'.1]
  rcases max_choice (1 - DNatMinus X Y P Q x' y' / (m : ℝ))
      (1 - DNatPlus X Y P Q x' y' / ((s : ℝ) * (1 + DNatPlus X Y P Q x' y'))) with
      hLeft | hRight
  · rw [hLeft]
    have hGtS : 1 - 1 / (s : ℝ) < 1 - DNatMinus X Y P Q x' y' / (m : ℝ) := by
      linarith [h9'.2.1, h9'.1]
    have hInvLe : 1 / (s : ℝ) ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm hmsR
    have hDM'Lt1 : DNatMinus X Y P Q x' y' < 1 := by
      have hDivLt : DNatMinus X Y P Q x' y' / (m : ℝ) < 1 / (m : ℝ) := by linarith
      exact (div_lt_div_iff_of_pos_right hm).mp hDivLt
    have hDMLt := DNatMinus_lt_of_lt_one hX hV hVne hU hxy hx'y' hxLe hyLe hNe hDM'Lt1
    have hInLt : 1 - DNatMinus X Y P Q x' y' / (m : ℝ) < 1 - DNatMinus X Y P Q x y / (m : ℝ) := by
      linarith [(div_lt_div_iff_of_pos_right hm).mpr hDMLt]
    rw [h9.1]
    exact lt_of_lt_of_le hInLt (le_max_left _ _)
  · rw [hRight]
    have hDPLt := DNatPlus_lt_of_ne hX hV hVne hU hxy hx'y' hxLe hyLe hNe
    have hOutLt := brwz_rhs_lt_of_lt (s := s) hDP hDPLt
    rw [h9.1]
    exact lt_of_lt_of_le hOutLt (le_max_right _ _)

/-- **Theorem 10** `(SM)` and `(WM)` of `F_B^♮` on `nonnegNzDomain` when `m ≤ s` under standing
positive DMU data `(∀ j, IsPosVec (X j))` (`\label{Theorem10}`, `manuscript_0419.tex:634-639`). -/
theorem theorem10_sm {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsPosVec (X j))
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    (hms : m ≤ s) :
    IsStronglyMonotoneOn (nonnegNzDomain X Y P Q) (F_BNat X Y P Q) ∧
      IsWeaklyMonotoneOn (nonnegNzDomain X Y P Q) (F_BNat X Y P Q) :=
  let hSM := theorem10_sm_of_nonneg
    (fun j ↦ ⟨(hX j).to_isNonnegVec, (hX j).ne_zero⟩) hV hVne hU hms
  ⟨hSM, hSM.to_isWeaklyMonotoneOn⟩

/-- Strong monotonicity `(SM)` of `F_B` on `posDomain` whenever `m ≤ s` under nonnegative nonzero
DMU inputs `X j` (`\label{Theorem5}`, `manuscript_0419.tex:499-506`). -/
theorem theorem5_sm_of_nonneg {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    (hms : m ≤ s) :
    IsStronglyMonotoneOn (posDomain X Y P Q) (F_B X Y P Q) := by
  rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hx'y' hxLe hyLe hNe
  dsimp only at hxLe hyLe hNe ⊢
  rw [F_B_eq_F_BNat_of_pos X Y P Q hxy.2.1 hxy.2.2,
    F_B_eq_F_BNat_of_pos X Y P Q hx'y'.2.1 hx'y'.2.2]
  exact theorem10_sm_of_nonneg hX hV hVne hU hms
    ⟨x, y⟩ (posDomain_subset_nonnegNzDomain X Y P Q hxy)
    ⟨x', y'⟩ (posDomain_subset_nonnegNzDomain X Y P Q hx'y') hxLe hyLe hNe

/-- **Theorem 5** `(SM)` and `(WM)` of `F_B` on `posDomain` when `m ≤ s` under standing positive
DMU data `(∀ j, IsPosVec (X j))` (`\label{Theorem5}`, `manuscript_0419.tex:499-506`). -/
theorem theorem5_sm {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsPosVec (X j))
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    (hms : m ≤ s) :
    IsStronglyMonotoneOn (posDomain X Y P Q) (F_B X Y P Q) ∧
      IsWeaklyMonotoneOn (posDomain X Y P Q) (F_B X Y P Q) :=
  let hSM := theorem5_sm_of_nonneg
    (fun j ↦ ⟨(hX j).to_isNonnegVec, (hX j).ne_zero⟩) hV hVne hU hms
  ⟨hSM, hSM.to_isWeaklyMonotoneOn⟩

private lemma sbm_rhs_le_of_le {s : ℕ} [NeZero s] {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    1 / (1 + b / (s : ℝ)) ≤ 1 / (1 + a / (s : ℝ)) := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hDen : 0 < 1 + a / (s : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg ha hs.le)
  exact one_div_le_one_div_of_le hDen (add_le_add_right (div_le_div_of_nonneg_right hab hs.le) 1)

/-- Repaired `(WM)` inequality for `F_S^♮` when the dominated point satisfies `D^{♮-}(x', y') ≤ 1`.
-/
theorem F_SNat_le_of_DNatMinus_le_one {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x x' : Fin m → ℝ} {y y' : Fin s → ℝ}
    (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) (hx'y' : (x', y') ∈ nonnegNzDomain X Y P Q)
    (hxLe : x ≤ x') (hyLe : y' ≤ y)
    (hd'Le : DNatMinus X Y P Q x' y' ≤ 1) :
    F_SNat X Y P Q x' y' ≤ F_SNat X Y P Q x y := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have h9 := (lemma9 hX hV hVne hU hxy).1
  have h9' := (lemma9 hX hV hVne hU hx'y').1
  have hDP := DNatPlus_nonneg hX hV hVne hU hxy
  have hDMLe := DNatMinus_le_of_le_one hX hV hVne hU hxy hx'y' hxLe hyLe hd'Le
  have hDPLe := DNatPlus_weaklyMonotoneOn hX hV hVne hU hxy hx'y' hxLe hyLe
  rw [h9.1, h9'.1]
  exact max_le_max (sub_le_sub_left (div_le_div_of_nonneg_right hDMLe hm.le) 1)
    (sbm_rhs_le_of_le hDP hDPLe)

/-- Repaired `(WM)` inequality for `F_S` when the dominated point satisfies `D^-(x', y') ≤ 1`. -/
theorem F_S_le_of_DMinus_le_one {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x x' : Fin m → ℝ} {y y' : Fin s → ℝ}
    (hxy : (x, y) ∈ posDomain X Y P Q) (hx'y' : (x', y') ∈ posDomain X Y P Q)
    (hxLe : x ≤ x') (hyLe : y' ≤ y)
    (hd'Le : DMinus X Y P Q x' y' ≤ 1) :
    F_S X Y P Q x' y' ≤ F_S X Y P Q x y := by
  rw [F_S_eq_F_SNat_of_pos X Y P Q hxy.2.1 hxy.2.2,
    F_S_eq_F_SNat_of_pos X Y P Q hx'y'.2.1 hx'y'.2.2]
  rw [DMinus_eq_DNatMinus_of_pos X Y P Q y' hx'y'.2.1] at hd'Le
  exact F_SNat_le_of_DNatMinus_le_one hX hV hVne hU
    (posDomain_subset_nonnegNzDomain X Y P Q hxy)
    (posDomain_subset_nonnegNzDomain X Y P Q hx'y') hxLe hyLe hd'Le

/-- Repaired `(WM)` inequality for `F_B^♮` when the dominated point satisfies `D^{♮-}(x', y') ≤ 1`.
-/
theorem F_BNat_le_of_DNatMinus_le_one {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x x' : Fin m → ℝ} {y y' : Fin s → ℝ}
    (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) (hx'y' : (x', y') ∈ nonnegNzDomain X Y P Q)
    (hxLe : x ≤ x') (hyLe : y' ≤ y)
    (hd'Le : DNatMinus X Y P Q x' y' ≤ 1) :
    F_BNat X Y P Q x' y' ≤ F_BNat X Y P Q x y := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have h9 := (lemma9 hX hV hVne hU hxy).2
  have h9' := (lemma9 hX hV hVne hU hx'y').2
  have hDP := DNatPlus_nonneg hX hV hVne hU hxy
  have hDMLe := DNatMinus_le_of_le_one hX hV hVne hU hxy hx'y' hxLe hyLe hd'Le
  have hDPLe := DNatPlus_weaklyMonotoneOn hX hV hVne hU hxy hx'y' hxLe hyLe
  rw [h9.1, h9'.1]
  exact max_le_max (sub_le_sub_left (div_le_div_of_nonneg_right hDMLe hm.le) 1)
    (brwz_rhs_le_of_le (s := s) hDP hDPLe)

/-- Repaired `(WM)` inequality for `F_B` when the dominated point satisfies `D^-(x', y') ≤ 1`. -/
theorem F_B_le_of_DMinus_le_one {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x x' : Fin m → ℝ} {y y' : Fin s → ℝ}
    (hxy : (x, y) ∈ posDomain X Y P Q) (hx'y' : (x', y') ∈ posDomain X Y P Q)
    (hxLe : x ≤ x') (hyLe : y' ≤ y)
    (hd'Le : DMinus X Y P Q x' y' ≤ 1) :
    F_B X Y P Q x' y' ≤ F_B X Y P Q x y := by
  rw [F_B_eq_F_BNat_of_pos X Y P Q hxy.2.1 hxy.2.2,
    F_B_eq_F_BNat_of_pos X Y P Q hx'y'.2.1 hx'y'.2.2]
  rw [DMinus_eq_DNatMinus_of_pos X Y P Q y' hx'y'.2.1] at hd'Le
  exact F_BNat_le_of_DNatMinus_le_one hX hV hVne hU
    (posDomain_subset_nonnegNzDomain X Y P Q hxy)
    (posDomain_subset_nonnegNzDomain X Y P Q hx'y') hxLe hyLe hd'Le

/-- Repaired `(WM)` for `F_S^♮` when `m = 1` (single input). -/
theorem F_SNat_wm_of_m_eq_one {n s p q : ℕ} [NeZero s]
    {X : Fin n → Fin 1 → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin 1) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q) :
    IsWeaklyMonotoneOn (nonnegNzDomain X Y P Q) (F_SNat X Y P Q) := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hx'y' hxLe hyLe
  dsimp only at hxLe hyLe ⊢
  rcases le_or_gt (DNatMinus X Y P Q x' y') 1 with hd'Le | hd'Gt
  · exact F_SNat_le_of_DNatMinus_le_one hX hV hVne hU hxy hx'y' hxLe hyLe hd'Le
  · have h9 := (lemma9 hX hV hVne hU hxy).1
    have h9' := (lemma9 hX hV hVne hU hx'y').1
    have hDP := DNatPlus_nonneg hX hV hVne hU hxy
    have hDP' := DNatPlus_nonneg hX hV hVne hU hx'y'
    have hDPLe := DNatPlus_weaklyMonotoneOn hX hV hVne hU hxy hx'y' hxLe hyLe
    have hDenPos' : 0 < 1 + DNatPlus X Y P Q x' y' / (s : ℝ) :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hDP' hs.le)
    have hOutPos' : 0 < 1 / (1 + DNatPlus X Y P Q x' y' / (s : ℝ)) :=
      one_div_pos.mpr hDenPos'
    have hInNeg' : 1 - DNatMinus X Y P Q x' y' / ((1 : ℕ) : ℝ) < 0 := by
      simp only [Nat.cast_one, div_one]; linarith
    rw [h9'.1, max_eq_right (hInNeg'.le.trans hOutPos'.le), h9.1]
    exact (sbm_rhs_le_of_le hDP hDPLe).trans (le_max_right _ _)

/-- Repaired `(WM)` for `F_S` when `m = 1` (single input). -/
theorem F_S_wm_of_m_eq_one {n s p q : ℕ} [NeZero s]
    {X : Fin n → Fin 1 → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin 1) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q) :
    IsWeaklyMonotoneOn (posDomain X Y P Q) (F_S X Y P Q) := by
  rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hx'y' hxLe hyLe
  dsimp only at hxLe hyLe ⊢
  rw [F_S_eq_F_SNat_of_pos X Y P Q hxy.2.1 hxy.2.2,
    F_S_eq_F_SNat_of_pos X Y P Q hx'y'.2.1 hx'y'.2.2]
  exact F_SNat_wm_of_m_eq_one hX hV hVne hU
    ⟨x, y⟩ (posDomain_subset_nonnegNzDomain X Y P Q hxy)
    ⟨x', y'⟩ (posDomain_subset_nonnegNzDomain X Y P Q hx'y') hxLe hyLe

end MeasureMonotonicity

section Section6Invariance

/-- Nonnegative orthant `ℝ^{m+s}_+ = {(x, y) | x ≥ 0 ∧ y ≥ 0}` (Section 6). -/
@[expose] def nonnegQuad (m s : ℕ) : Set ((Fin m → ℝ) × (Fin s → ℝ)) :=
  {xy | IsNonnegVec xy.1 ∧ IsNonnegVec xy.2}

lemma nonnegQuad_def (m s : ℕ) :
    nonnegQuad m s = {xy | IsNonnegVec xy.1 ∧ IsNonnegVec xy.2} := rfl

@[simp]
lemma mem_nonnegQuad_iff {m s : ℕ} {xy : (Fin m → ℝ) × (Fin s → ℝ)} :
    xy ∈ nonnegQuad m s ↔ IsNonnegVec xy.1 ∧ IsNonnegVec xy.2 := .rfl

private lemma zero_mem_pps {n m s p q : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ) :
    ((0 : Fin m → ℝ), (0 : Fin s → ℝ)) ∈ pps X Y P Q :=
  ⟨0, 0, 0, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun _ ↦ by simp, fun _ ↦ by simp⟩

private lemma exists_pos_coneDualValid {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} (Y : Fin n → Fin s → ℝ)
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q) :
    ∃ (v : Fin m → ℝ) (u : Fin s → ℝ), IsPosVec v ∧ IsPosVec u ∧ ConeDualValid X Y P Q v u := by
  obtain ⟨v₀, hv₀Pos, hv₀P⟩ := exists_v_pos_of_vcon hV hVne
  obtain ⟨u₀, hu₀Pos, hu₀Q⟩ := exists_u_pos_of_ucon hU
  let M : ℝ := (∑ j : Fin n, |u₀ ⬝ᵥ Y j| / (v₀ ⬝ᵥ X j)) + 1
  have hMPos : 0 < M := by
    have hSumNonneg : 0 ≤ ∑ j : Fin n, |u₀ ⬝ᵥ Y j| / (v₀ ⬝ᵥ X j) :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (abs_nonneg _)
        (dotProduct_pos_of_isPosVec_nonneg_ne_zero hv₀Pos (hX j).1 (hX j).2).le
    linarith
  let v : Fin m → ℝ := M • v₀
  refine ⟨v, u₀, fun i ↦ mul_pos hMPos (hv₀Pos i), hu₀Pos,
    fun i ↦ (mul_pos hMPos (hv₀Pos i)).le, fun r ↦ (hu₀Pos r).le,
    fun j ↦ ?_, fun a ↦ ?_, hu₀Q⟩
  · have hvxPos : 0 < v₀ ⬝ᵥ X j :=
      dotProduct_pos_of_isPosVec_nonneg_ne_zero hv₀Pos (hX j).1 (hX j).2
    have hTermLe : |u₀ ⬝ᵥ Y j| / (v₀ ⬝ᵥ X j) ≤ M := by
      have h1 : |u₀ ⬝ᵥ Y j| / (v₀ ⬝ᵥ X j) ≤ ∑ j' : Fin n, |u₀ ⬝ᵥ Y j'| / (v₀ ⬝ᵥ X j') :=
        Finset.single_le_sum (f := fun j' ↦ |u₀ ⬝ᵥ Y j'| / (v₀ ⬝ᵥ X j'))
          (fun j' _ ↦ div_nonneg (abs_nonneg _)
            (dotProduct_pos_of_isPosVec_nonneg_ne_zero hv₀Pos (hX j').1 (hX j').2).le)
          (Finset.mem_univ j)
      linarith
    have hMul := (div_le_iff₀ hvxPos).mp hTermLe
    have hDot : v ⬝ᵥ X j = M * (v₀ ⬝ᵥ X j) := by
      simp [v, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hDot]
    exact (le_abs_self _).trans hMul
  · rw [Matrix.mulVec_smul]
    exact mul_nonpos_of_nonneg_of_nonpos hMPos.le (hv₀P a)

private abbrev Sec6Row (n m s p q : ℕ) :=
  Fin m ⊕ Fin s ⊕ Fin n ⊕ Fin p ⊕ Fin q

private abbrev Sec6Col (n p q : ℕ) :=
  Fin n ⊕ Fin p ⊕ Fin q ⊕ Unit

private noncomputable def sec6LPMatrix {n m s p q : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (dIn : Fin m → ℝ) (dOut : Fin s → ℝ) :
    Matrix (Sec6Row n m s p q) (Sec6Col n p q) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | .inl i, .inl j => -X j i
    | .inl i, .inr (.inl a) => P i a
    | .inl _, .inr (.inr (.inl _)) => 0
    | .inl i, .inr (.inr (.inr ())) => -dIn i
    | .inr (.inl r), .inl j => Y j r
    | .inr (.inl _), .inr (.inl _) => 0
    | .inr (.inl r), .inr (.inr (.inl b)) => Q r b
    | .inr (.inl r), .inr (.inr (.inr ())) => -dOut r
    | .inr (.inr (.inl j)), .inl j' => if j = j' then 1 else 0
    | .inr (.inr (.inl _)), .inr _ => 0
    | .inr (.inr (.inr (.inl a))), .inr (.inl a') => if a = a' then 1 else 0
    | .inr (.inr (.inr (.inl _))), .inl _ => 0
    | .inr (.inr (.inr (.inl _))), .inr (.inr _) => 0
    | .inr (.inr (.inr (.inr b))), .inr (.inr (.inl b')) => if b = b' then 1 else 0
    | .inr (.inr (.inr (.inr _))), .inl _ => 0
    | .inr (.inr (.inr (.inr _))), .inr (.inl _) => 0
    | .inr (.inr (.inr (.inr _))), .inr (.inr (.inr ())) => 0

private def sec6LPRhs {n m s p q : ℕ} (x : Fin m → ℝ) (y : Fin s → ℝ) :
    Sec6Row n m s p q → ℝ
  | .inl i => -x i
  | .inr (.inl r) => y r
  | .inr (.inr _) => 0

private def sec6LPCost {n p q : ℕ} : Sec6Col n p q → ℝ
  | .inr (.inr (.inr ())) => -1
  | _ => 0

private def mkSec6Primal {n p q : ℕ} (lam : Fin n → ℝ) (alpha : Fin p → ℝ)
    (beta : Fin q → ℝ) (delta : ℝ) : Sec6Col n p q → ℝ
  | .inl j => lam j
  | .inr (.inl a) => alpha a
  | .inr (.inr (.inl b)) => beta b
  | .inr (.inr (.inr ())) => delta

private lemma sec6LPCost_dot_mk {n p q : ℕ} (lam : Fin n → ℝ)
    (alpha : Fin p → ℝ) (beta : Fin q → ℝ) (delta : ℝ) :
    (sec6LPCost : Sec6Col n p q → ℝ) ⬝ᵥ mkSec6Primal lam alpha beta delta = -delta := by
  simp [dotProduct, Fintype.sum_sum_type, sec6LPCost, mkSec6Primal]

private lemma sec6LPCost_dot_eq_neg {n p q : ℕ} (w : Sec6Col n p q → ℝ) :
    (sec6LPCost : Sec6Col n p q → ℝ) ⬝ᵥ w = -w (.inr (.inr (.inr ()))) := by
  have hwEq : w = mkSec6Primal (fun j ↦ w (.inl j)) (fun a ↦ w (.inr (.inl a)))
      (fun b ↦ w (.inr (.inr (.inl b)))) (w (.inr (.inr (.inr ())))) := by
    ext (j | a | b | u) <;> simp [mkSec6Primal]
  nth_rw 1 [hwEq]
  exact sec6LPCost_dot_mk _ _ _ _

private lemma sec6_sum_neg_mul {k : ℕ} (a b : Fin k → ℝ) :
    ∑ i : Fin k, -a i * b i = -(b ⬝ᵥ a) := by
  simp only [neg_mul, Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma sec6_sum_mul_comm {k : ℕ} (a b : Fin k → ℝ) :
    ∑ i : Fin k, a i * b i = b ⬝ᵥ a :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma mem_pps_of_sec6Primal {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {x dIn : Fin m → ℝ} {y dOut : Fin s → ℝ} {w : Sec6Col n p q → ℝ}
    (hw : LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (sec6LPMatrix X Y P Q dIn dOut) (sec6LPRhs x y) w) :
    (x - w (.inr (.inr (.inr ()))) • dIn, y + w (.inr (.inr (.inr ()))) • dOut) ∈
      pps X Y P Q := by
  let lam : Fin n → ℝ := fun j ↦ w (.inl j)
  let alpha : Fin p → ℝ := fun a ↦ w (.inr (.inl a))
  let beta : Fin q → ℝ := fun b ↦ w (.inr (.inr (.inl b)))
  let delta : ℝ := w (.inr (.inr (.inr ())))
  have hwEq : w = mkSec6Primal lam alpha beta delta := by
    ext (j | a | b | u) <;> simp [lam, alpha, beta, delta, mkSec6Primal]
  rw [hwEq, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff] at hw
  refine ⟨lam, alpha, beta, fun j ↦ ?_, fun a ↦ ?_, fun b ↦ ?_, fun i ↦ ?_, fun r ↦ ?_⟩
  · simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sec6LPMatrix, mkSec6Primal,
      sec6LPRhs] using hw (.inr (.inr (.inl j)))
  · simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sec6LPMatrix, mkSec6Primal,
      sec6LPRhs] using hw (.inr (.inr (.inr (.inl a))))
  · simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sec6LPMatrix, mkSec6Primal,
      sec6LPRhs] using hw (.inr (.inr (.inr (.inr b))))
  · have hi := hw (.inl i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      sec6LPMatrix, Matrix.of_apply, mkSec6Primal, sec6LPRhs, zero_mul,
      Finset.sum_const_zero] at hi
    rw [sec6_sum_neg_mul] at hi
    have hP : ∑ a, P i a * alpha a = (P *ᵥ alpha) i := rfl
    change _ ≤ x i - delta * dIn i
    have hDot : lam ⬝ᵥ (fun j ↦ X j i) = ∑ j, lam j * X j i := rfl
    linarith [hP, hDot]
  · have hr := hw (.inr (.inl r))
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      sec6LPMatrix, Matrix.of_apply, mkSec6Primal, sec6LPRhs, zero_mul,
      Finset.sum_const_zero] at hr
    rw [sec6_sum_mul_comm] at hr
    have hQ : ∑ b, Q r b * beta b = (Q *ᵥ beta) r := rfl
    have hDot : lam ⬝ᵥ (fun j ↦ Y j r) = ∑ j, lam j * Y j r := rfl
    change y r + delta * dOut r ≤ _
    linarith [hQ, hDot]

private lemma strongFrontier_inter_nonneg_separating_weights {n m s p q : ℕ} [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ}
    (hSF : (x, y) ∈ strongFrontier (pps X Y P Q ∩ nonnegQuad m s))
    (hyNe : y ≠ 0) :
    ∃ (v : Fin m → ℝ) (u : Fin s → ℝ),
      IsPosVec v ∧ IsPosVec u ∧ ConeDualValid X Y P Q v u ∧ v ⬝ᵥ x = u ⬝ᵥ y := by
  classical
  have ⟨hxT, hxNonneg, hyNonneg⟩ := hSF.1
  have hMin := hSF.2
  have ⟨lam₀, α₀, β₀, hlam₀, hα₀, hβ₀, hx₀, hy₀⟩ := hxT
  let dIn : Fin m → ℝ := fun i ↦ if 0 < x i then 1 else 0
  let dOut : Fin s → ℝ := fun _ ↦ 1
  have hP0 : LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (sec6LPMatrix X Y P Q dIn dOut) (sec6LPRhs x y)
      (mkSec6Primal lam₀ α₀ β₀ 0) := by
    rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
    rintro (i | r | j | a | b)
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        sec6LPMatrix, Matrix.of_apply, mkSec6Primal, sec6LPRhs, zero_mul, Finset.sum_const_zero,
        add_zero, mul_zero]
      rw [sec6_sum_neg_mul]
      have hP : ∑ a, P i a * α₀ a = (P *ᵥ α₀) i := rfl
      have hDot : lam₀ ⬝ᵥ (fun j ↦ X j i) = ∑ j, lam₀ j * X j i := rfl
      linarith [hx₀ i, hP, hDot]
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        sec6LPMatrix, Matrix.of_apply, mkSec6Primal, sec6LPRhs, zero_mul, Finset.sum_const_zero,
        add_zero, mul_zero]
      rw [sec6_sum_mul_comm]
      have hQ : ∑ b, Q r b * β₀ b = (Q *ᵥ β₀) r := rfl
      have hDot : lam₀ ⬝ᵥ (fun j ↦ Y j r) = ∑ j, lam₀ j * Y j r := rfl
      linarith [hy₀ r, hQ, hDot]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sec6LPMatrix, mkSec6Primal,
        sec6LPRhs, hlam₀ j]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sec6LPMatrix, mkSec6Primal,
        sec6LPRhs, hα₀ a]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sec6LPMatrix, mkSec6Primal,
        sec6LPRhs, hβ₀ b]
  have hBdd : ∀ w, LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (sec6LPMatrix X Y P Q dIn dOut) (sec6LPRhs x y) w → 0 ≤ sec6LPCost ⬝ᵥ w := by
    intro w hw
    let phi : ℝ := w (.inr (.inr (.inr ())))
    rw [sec6LPCost_dot_eq_neg w]
    by_contra hNeg
    push Not at hNeg
    have hPhi : 0 < phi := by linarith
    have hPhiT := mem_pps_of_sec6Primal hw
    let t : ℝ := if h : (supportIdx x).Nonempty then
      min 1 ((supportIdx x).inf' h fun i ↦ x i / (2 * phi)) else 1
    have htPos : 0 < t := by
      dsimp [t]
      split_ifs with h
      · refine lt_min zero_lt_one ?_
        rw [Finset.lt_inf'_iff]
        intro i hi
        exact div_pos (mem_supportIdx_iff.mp hi) (by linarith)
      · exact zero_lt_one
    have htLe1 : t ≤ 1 := by
      dsimp [t]; split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hConv := (convex_pps X Y P Q) hxT hPhiT (sub_nonneg.mpr htLe1) htPos.le
      (sub_add_cancel 1 t)
    have hConvEq : (1 - t) • (x, y) + t • (x - phi • dIn, y + phi • dOut) =
        (x - (t * phi) • dIn, y + (t * phi) • dOut) := by
      ext k <;> simp <;> ring
    rw [hConvEq] at hConv
    have hxNewNonneg : IsNonnegVec (x - (t * phi) • dIn) := by
      intro i
      by_cases hi : i ∈ supportIdx x
      · have hxi : 0 < x i := mem_supportIdx_iff.mp hi
        have hd : dIn i = 1 := by simp [dIn, hxi]
        have htLe : t ≤ x i / (2 * phi) := by
          dsimp [t]
          simp only [show (supportIdx x).Nonempty from ⟨i, hi⟩, ↓reduceDIte]
          exact (min_le_right _ _).trans (Finset.inf'_le _ hi)
        have hMul : t * (2 * phi) ≤ x i := (le_div_iff₀ (by linarith)).mp htLe
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hd, mul_one]
        nlinarith [htPos]
      · have hxi0 : x i = 0 := le_antisymm (not_lt.mp (by simpa using hi)) (hxNonneg i)
        have hd : dIn i = 0 := by simp [dIn, hxi0]
        simp [hxi0, hd]
    have hyNewNonneg : IsNonnegVec (y + (t * phi) • dOut) := fun r ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dOut, mul_one]
      linarith [hyNonneg r, mul_pos htPos hPhi]
    refine hMin (x - (t * phi) • dIn, y + (t * phi) • dOut) (fun i ↦ ?_) (fun r ↦ ?_) ?_
      ⟨hConv, hxNewNonneg, hyNewNonneg⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have : 0 ≤ dIn i := by dsimp [dIn]; split_ifs <;> linarith
      nlinarith [mul_pos htPos hPhi]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dOut, mul_one]
      linarith [mul_pos htPos hPhi]
    · right; intro hEq
      have hr0 := congrFun hEq 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dOut, mul_one] at hr0
      linarith [mul_pos htPos hPhi]
  obtain ⟨z, hzD, hzVal⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualFeasible_le_dotProduct_of_forall_le
      ⟨_, hP0⟩ hBdd
  have hLe0 : (sec6LPRhs x y : Sec6Row n m s p q → ℝ) ⬝ᵥ z ≤
      sec6LPCost ⬝ᵥ mkSec6Primal lam₀ α₀ β₀ 0 :=
    LinearProgramming.unrestrictedIneq_weak_duality hP0 hzD
  rw [sec6LPCost_dot_mk, neg_zero] at hLe0
  rw [LinearProgramming.isUnrestrictedIneqDualFeasible_iff] at hzD
  obtain ⟨hEqMat, hNonneg⟩ := hzD
  let v : Fin m → ℝ := fun i ↦ z (.inl i)
  let u : Fin s → ℝ := fun r ↦ z (.inr (.inl r))
  have hCone : ConeDualValid X Y P Q v u := by
    refine ⟨fun i ↦ hNonneg (.inl i), fun r ↦ hNonneg (.inr (.inl r)), fun j ↦ ?_,
      fun a ↦ ?_, fun b ↦ ?_⟩
    · have hj := congrFun hEqMat (.inl j)
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
        sec6LPMatrix, Matrix.of_apply, sec6LPCost, zero_mul, ite_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero] at hj
      have hs := hNonneg (.inr (.inr (.inl j)))
      have h1 : ∑ i, -X j i * z (.inl i) = -(v ⬝ᵥ X j) := sec6_sum_neg_mul (X j) v
      have h2 : ∑ r, Y j r * z (.inr (.inl r)) = u ⬝ᵥ Y j := sec6_sum_mul_comm (Y j) u
      linarith
    · have ha := congrFun hEqMat (.inr (.inl a))
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
        sec6LPMatrix, Matrix.of_apply, sec6LPCost, zero_mul, ite_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero] at ha
      have hs := hNonneg (.inr (.inr (.inr (.inl a))))
      have h1 : ∑ i, P i a * z (.inl i) = (Pᵀ *ᵥ v) a := by
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, v]
      linarith
    · have hb := congrFun hEqMat (.inr (.inr (.inl b)))
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
        sec6LPMatrix, Matrix.of_apply, sec6LPCost, zero_mul, ite_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add] at hb
      have hs := hNonneg (.inr (.inr (.inr (.inr b))))
      have h1 : ∑ r, Q r b * z (.inr (.inl r)) = (Qᵀ *ᵥ u) b := by
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, u]
      linarith
  have hNorm : v ⬝ᵥ dIn + u ⬝ᵥ dOut = 1 := by
    have hu := congrFun hEqMat (.inr (.inr (.inr ())))
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
      sec6LPMatrix, Matrix.of_apply, sec6LPCost, zero_mul, Finset.sum_const_zero,
      add_zero] at hu
    have h1 : ∑ i, -dIn i * z (.inl i) = -(v ⬝ᵥ dIn) := sec6_sum_neg_mul dIn v
    have h2 : ∑ r, -dOut r * z (.inr (.inl r)) = -(u ⬝ᵥ dOut) := sec6_sum_neg_mul dOut u
    linarith
  have hObj : (sec6LPRhs x y : Sec6Row n m s p q → ℝ) ⬝ᵥ z = u ⬝ᵥ y - v ⬝ᵥ x := by
    simp only [dotProduct, Fintype.sum_sum_type, sec6LPRhs, zero_mul, Finset.sum_const_zero,
      add_zero]
    rw [sec6_sum_neg_mul x v, sec6_sum_mul_comm y u]
    simp only [dotProduct]
    ring
  rw [hObj] at hzVal hLe0
  have hEq : v ⬝ᵥ x = u ⬝ᵥ y := by linarith
  have hvNe : v ≠ 0 := by
    intro hv0
    have hSumU : ∑ r, u r = 1 := by simpa [dotProduct, dOut, hv0] using hNorm
    have huNe : u ≠ 0 := fun hu0 ↦ by simp [hu0] at hSumU
    have huPos : IsPosVec u := hU.2 u hCone.2.1 hCone.2.2.2.2 huNe
    have huy : 0 < u ⬝ᵥ y := dotProduct_pos_of_isPosVec_nonneg_ne_zero huPos hyNonneg hyNe
    have hEq0 : v ⬝ᵥ x = 0 := by simp [hv0]
    linarith
  have hvPos : IsPosVec v := (hV v hCone.1 hCone.2.2.2.1).resolve_right hvNe
  have huNe : u ≠ 0 := by
    intro hu0
    have hvx : v ⬝ᵥ x = 0 := by
      have : u ⬝ᵥ y = 0 := by simp [hu0]
      linarith
    obtain ⟨uBar, huBarPos, huBarQ⟩ := exists_u_pos_of_ucon hU
    let t : ℝ := if hn : n = 0 then 1 else
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩)
        fun j ↦ (v ⬝ᵥ X j) / max 1 (uBar ⬝ᵥ Y j)
    have htPos : 0 < t := by
      dsimp [t]
      split_ifs with hn
      · exact zero_lt_one
      · rw [Finset.lt_inf'_iff]
        intro j _
        refine div_pos (dotProduct_pos_of_isPosVec_nonneg_ne_zero hvPos (hX j).1 (hX j).2) ?_
        exact lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have htLe : ∀ j : Fin n, (t • uBar) ⬝ᵥ Y j ≤ v ⬝ᵥ X j := by
      intro j
      have hn : n ≠ 0 := Nat.ne_of_gt (Fin.pos j)
      have htJ : t ≤ (v ⬝ᵥ X j) / max 1 (uBar ⬝ᵥ Y j) := by
        dsimp [t]
        split_ifs with h0
        · exact absurd h0 hn
        · exact Finset.inf'_le _ (Finset.mem_univ j)
      have hMaxPos : 0 < max 1 (uBar ⬝ᵥ Y j) :=
        lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      have h1 : t * max 1 (uBar ⬝ᵥ Y j) ≤ v ⬝ᵥ X j := (le_div_iff₀ hMaxPos).mp htJ
      have h2 : (t • uBar) ⬝ᵥ Y j = t * (uBar ⬝ᵥ Y j) := by
        simp [dotProduct, Finset.mul_sum, mul_assoc]
      rw [h2]
      exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) htPos.le).trans h1
    have hBarValid : ConeDualValid X Y P Q v (t • uBar) :=
      ⟨hCone.1, fun r ↦ mul_nonneg htPos.le (huBarPos r).le, htLe, hCone.2.2.2.1, fun b ↦ by
        have hEqQ : (Qᵀ *ᵥ (t • uBar)) b = t * (Qᵀ *ᵥ uBar) b := by
          simp [Matrix.mulVec_smul]
        rw [hEqQ]
        exact mul_nonpos_of_nonneg_of_nonpos htPos.le (huBarQ b)⟩
    have hLeDot := coneDualValid_pps_le hBarValid hxT
    have huyPos : 0 < (t • uBar) ⬝ᵥ y := by
      have : (t • uBar) ⬝ᵥ y = t * (uBar ⬝ᵥ y) := by
        simp [dotProduct, Finset.mul_sum, mul_assoc]
      rw [this]
      exact mul_pos htPos (dotProduct_pos_of_isPosVec_nonneg_ne_zero huBarPos hyNonneg hyNe)
    linarith
  have huPos : IsPosVec u := hU.2 u hCone.2.1 hCone.2.2.2.2 huNe
  exact ⟨v, u, hvPos, huPos, hCone, hEq⟩

/-- **Section 6 frontier identity** (`manuscript_0419.tex:890`):
`∂^s(T ∩ ℝ^{m+s}_+) = ∂^s(T) ∩ ℝ^{m+s}_+` under `\eqref{Vcon}` + `VconNonempty` + `\eqref{Ucon}`.
-/
theorem strongFrontier_pps_inter_nonneg {n m s p q : ℕ} [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q) :
    strongFrontier (pps X Y P Q ∩ nonnegQuad m s) =
      strongFrontier (pps X Y P Q) ∩ nonnegQuad m s := by
  ext ⟨x, y⟩
  constructor
  · intro hSF
    have hxT := hSF.1.1
    have hxNonneg := hSF.1.2.1
    have hyNonneg := hSF.1.2.2
    refine ⟨⟨hxT, fun ⟨x', y'⟩ hx' hy' hNe hx'T ↦ ?_⟩, hxNonneg, hyNonneg⟩
    by_cases hy0 : y = 0
    · subst hy0
      have hx0 : x = 0 := by
        by_contra hNe0
        exact hSF.2 (0, 0) hxNonneg (fun _ ↦ le_rfl) (Or.inl fun hEq ↦ hNe0 hEq.symm)
          ⟨zero_mem_pps X Y P Q, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
      subst hx0
      obtain ⟨v, u, hvPos, huPos, hCone⟩ := exists_pos_coneDualValid Y hX hV hVne hU
      have hGe := coneDualValid_pps_le hCone hx'T
      rcases hNe with hNex | hNey
      · have hex : ∃ i, x' i < 0 := by
          by_contra hAll; push Not at hAll
          exact hNex (funext fun i ↦ le_antisymm (hx' i) (hAll i))
        obtain ⟨i₀, hi₀⟩ := hex
        have hvLt : v ⬝ᵥ x' < 0 := by
          change ∑ i, v i * x' i < 0
          simpa using Finset.sum_lt_sum
            (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hvPos i).le (hx' i))
            ⟨i₀, Finset.mem_univ _, mul_neg_of_pos_of_neg (hvPos i₀) hi₀⟩
        have huNonneg : 0 ≤ u ⬝ᵥ y' :=
          Finset.sum_nonneg fun r _ ↦ mul_nonneg (huPos r).le (hy' r)
        linarith
      · have hex : ∃ r, 0 < y' r := by
          by_contra hAll; push Not at hAll
          exact hNey (funext fun r ↦ le_antisymm (hAll r) (hy' r))
        obtain ⟨r₀, hr₀⟩ := hex
        have huPosDot : 0 < u ⬝ᵥ y' :=
          Finset.sum_pos' (fun r _ ↦ mul_nonneg (huPos r).le (hy' r))
            ⟨r₀, Finset.mem_univ _, mul_pos (huPos r₀) hr₀⟩
        have hvNonpos : v ⬝ᵥ x' ≤ 0 :=
          Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hvPos i).le (hx' i)
        linarith
    · obtain ⟨v, u, hvPos, huPos, hCone, hEq⟩ :=
        strongFrontier_inter_nonneg_separating_weights hX hV hU hSF hy0
      have hGe := coneDualValid_pps_le hCone hx'T
      have hvLe : v ⬝ᵥ x' ≤ v ⬝ᵥ x :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx' i) (hvPos i).le
      have huLe : u ⬝ᵥ y ≤ u ⬝ᵥ y' :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hy' r) (huPos r).le
      rcases hNe with hNex | hNey
      · have hex : ∃ i, x' i < x i := by
          by_contra hAll; push Not at hAll
          exact hNex (funext fun i ↦ le_antisymm (hx' i) (hAll i))
        obtain ⟨i₀, hi₀⟩ := hex
        have hvLt : v ⬝ᵥ x' < v ⬝ᵥ x :=
          Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hx' i) (hvPos i).le)
            ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hi₀ (hvPos i₀)⟩
        linarith
      · have hex : ∃ r, y r < y' r := by
          by_contra hAll; push Not at hAll
          exact hNey (funext fun r ↦ le_antisymm (hAll r) (hy' r))
        obtain ⟨r₀, hr₀⟩ := hex
        have huLt : u ⬝ᵥ y < u ⬝ᵥ y' :=
          Finset.sum_lt_sum (fun r _ ↦ mul_le_mul_of_nonneg_left (hy' r) (huPos r).le)
            ⟨r₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hr₀ (huPos r₀)⟩
        linarith
  · rintro ⟨⟨hxT, hStrong⟩, hxNonneg, hyNonneg⟩
    exact ⟨⟨hxT, hxNonneg, hyNonneg⟩, fun xy' hx' hy' hNe hx'T ↦ hStrong xy' hx' hy' hNe hx'T.1⟩

/-- **Section 6 BRWZ-AR invariance** (`manuscript_0419.tex:888-900`): when `m ≤ s`, the natural
zero-handling max BRWZ-AR score `F_B^♮(x, y)` is invariant under replacing `∂^s(T)` with
`∂^s(T ∩ ℝ^{m+s}_+)`. -/
theorem F_BNat_nonneg_pps_invariant {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    (hms : m ≤ s) {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) :
    F_BNat X Y P Q x y =
      sSup {val : ℝ | ∃ deltaMinus deltaPlus,
        IsNonnegVec deltaMinus ∧ IsNonnegVec deltaPlus ∧
        (∀ i, i ∉ supportIdx x → deltaMinus i = 0) ∧
        (∀ r, r ∉ supportIdx y → deltaPlus r = 0) ∧
        (fun i ↦ x i - deltaMinus i * x i, fun r ↦ y r + deltaPlus r * y r) ∈
          strongFrontier (pps X Y P Q ∩ nonnegQuad m s) ∧
        val = gNatMinus x deltaMinus * hNatPlus y deltaPlus} := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hmsR : (m : ℝ) ≤ (s : ℝ) := by exact_mod_cast hms
  let SRest := {val : ℝ | ∃ deltaMinus deltaPlus,
    IsNonnegVec deltaMinus ∧ IsNonnegVec deltaPlus ∧
    (∀ i, i ∉ supportIdx x → deltaMinus i = 0) ∧
    (∀ r, r ∉ supportIdx y → deltaPlus r = 0) ∧
    (fun i ↦ x i - deltaMinus i * x i, fun r ↦ y r + deltaPlus r * y r) ∈
      strongFrontier (pps X Y P Q ∩ nonnegQuad m s) ∧
    val = gNatMinus x deltaMinus * hNatPlus y deltaPlus}
  have hSub : SRest ⊆ {val : ℝ | ∃ deltaMinus deltaPlus,
      NatSlackFeasible X Y P Q x y deltaMinus deltaPlus ∧
      val = gNatMinus x deltaMinus * hNatPlus y deltaPlus} := by
    rintro val ⟨dM, dP, hdM, hdP, hsM, hsP, hSF, rfl⟩
    rw [strongFrontier_pps_inter_nonneg hX hV hVne hU] at hSF
    exact ⟨dM, dP, ⟨hdM, hdP, hsM, hsP, hSF.1⟩, rfl⟩
  have hBddFull : BddAbove {val : ℝ | ∃ deltaMinus deltaPlus,
      NatSlackFeasible X Y P Q x y deltaMinus deltaPlus ∧
      val = gNatMinus x deltaMinus * hNatPlus y deltaPlus} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨dM, dP, ⟨hdM, hdP, _, _, _⟩, rfl⟩
    have hm1 : gNatMinus x dM ≤ 1 := by
      rw [gNatMinus_def]
      linarith [div_nonneg (Finset.sum_nonneg (s := supportIdx x) fun i _ ↦ hdM i) hm.le]
    have hpPos : 0 < hNatPlus y dP := by
      rw [hNatPlus_def]
      have hyS := supportIdx_nonempty_of_isNonnegVec_ne_zero hxy.2.2.2.1 hxy.2.2.2.2
      have hS : 0 < (∑ r ∈ supportIdx y, 1 / (1 + dP r)) / (s : ℝ) :=
        div_pos (Finset.sum_pos (fun r _ ↦ one_div_pos.mpr (by linarith [hdP r])) hyS) hs
      have hC : ((supportIdx y).card : ℝ) ≤ (s : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (supportIdx y)).trans_eq (Fintype.card_fin s)
      linarith [(div_le_one hs).mpr hC]
    have hp1 : hNatPlus y dP ≤ 1 := by
      rw [hNatPlus_def]
      have hS : ∑ r ∈ supportIdx y, 1 / (1 + dP r) ≤ ((supportIdx y).card : ℝ) := by
        calc ∑ r ∈ supportIdx y, 1 / (1 + dP r)
            ≤ ∑ _r ∈ supportIdx y, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦
              div_le_one_of_le₀ (by linarith [hdP r]) (by linarith [hdP r])
          _ = ((supportIdx y).card : ℝ) := by simp
      linarith [div_le_div_of_nonneg_right hS hs.le]
    rcases le_or_gt (gNatMinus x dM) 0 with hm0 | hmPos
    · exact (mul_nonpos_of_nonpos_of_nonneg hm0 hpPos.le).trans zero_le_one
    · exact (mul_le_mul_of_nonneg_right hm1 hpPos.le).trans (by linarith)
  have h9 := (lemma9 hX hV hVne hU hxy).2
  have h8 := lemma8 hX hV hVne hU hxy
  dsimp only at h8
  have hxS := supportIdx_nonempty_of_isNonnegVec_ne_zero hxy.2.1 hxy.2.2.1
  have hyS := supportIdx_nonempty_of_isNonnegVec_ne_zero hxy.2.2.2.1 hxy.2.2.2.2
  obtain ⟨iMin, hiMin, hiMinEq⟩ := Finset.exists_mem_eq_inf' hxS (rayMaxIn X Y P Q x y)
  obtain ⟨rMin, hrMin, hrMinEq⟩ := Finset.exists_mem_eq_inf' hyS (rayMaxOut X Y P Q x y)
  dsimp only at hiMin hiMinEq hrMin hrMinEq
  have hAtt : F_BNat X Y P Q x y ∈ SRest := by
    classical
    rcases max_choice (1 - DNatMinus X Y P Q x y / (m : ℝ))
        (1 - DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y))) with
        hLeft | hRight
    · have hGtS : 1 - 1 / (s : ℝ) < 1 - DNatMinus X Y P Q x y / (m : ℝ) := by
        linarith [h9.2.1, h9.1, hLeft]
      have hInvLe : 1 / (s : ℝ) ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm hmsR
      have hDMLt1 : DNatMinus X Y P Q x y < 1 := by
        have hDivLt : DNatMinus X Y P Q x y / (m : ℝ) < 1 / (m : ℝ) := by linarith
        exact (div_lt_div_iff_of_pos_right hm).mp hDivLt
      let dIn := rayMaxIn X Y P Q x y iMin
      have hdInLt1 : dIn < 1 := by dsimp [dIn]; linarith [h8.1.2, hiMinEq, hDMLt1]
      obtain ⟨hdIn0, hSF, _⟩ := rayMaxIn_attained_and_mem_strongFrontier hX hV hVne hU
        hxy.1 hxy.2.2.2.1 hxy.2.2.2.2 (mem_supportIdx_iff.mp hiMin)
      let deltaM : Fin m → ℝ := dIn • Pi.single iMin 1
      have hPtX : (fun i ↦ x i - deltaM i * x i) = x - (dIn * x iMin) • Pi.single iMin 1 := by
        ext k; by_cases hk : k = iMin <;> simp [deltaM, hk]
      have hPtY : (fun r ↦ y r + (0 : Fin s → ℝ) r * y r) = y := by ext r; simp
      have hQuad : (fun i ↦ x i - deltaM i * x i, y) ∈ nonnegQuad m s := by
        refine ⟨fun k ↦ ?_, hxy.2.2.2.1⟩
        rw [hPtX]
        by_cases hk : k = iMin
        · subst hk
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
          nlinarith [hxy.2.1 k]
        · simp [hk, hxy.2.1 k]
      have hSFRest : (fun i ↦ x i - deltaM i * x i, fun r ↦ y r + (0 : Fin s → ℝ) r * y r) ∈
          strongFrontier (pps X Y P Q ∩ nonnegQuad m s) := by
        rw [strongFrontier_pps_inter_nonneg hX hV hVne hU, hPtY]
        exact ⟨by rwa [hPtX], hQuad⟩
      refine ⟨deltaM, 0,
        fun k ↦ (if hk : k = iMin then by simpa [deltaM, hk] using hdIn0
          else by simp [deltaM, hk]),
        fun _ ↦ le_rfl,
        fun k hk ↦ by have hne : k ≠ iMin := fun hEq ↦ hk (hEq ▸ hiMin); simp [deltaM, hne],
        fun _ _ ↦ rfl, hSFRest, ?_⟩
      rw [h9.1, hLeft, hNatPlus_zero, mul_one, gNatMinus_def, h8.1.2, hiMinEq]
      simp [deltaM, Pi.single_apply, Finset.sum_ite_eq', hiMin, dIn]
    · let dOut := rayMaxOut X Y P Q x y rMin
      obtain ⟨hdOut0, hSF, _⟩ := rayMaxOut_attained_and_mem_strongFrontier hX hV hVne hU
        hxy.1 hxy.2.2.2.1 (mem_supportIdx_iff.mp hrMin)
      let deltaP : Fin s → ℝ := dOut • Pi.single rMin 1
      have hPtX : (fun i ↦ x i - (0 : Fin m → ℝ) i * x i) = x := by ext i; simp
      have hPtY : (fun r ↦ y r + deltaP r * y r) = y + (dOut * y rMin) • Pi.single rMin 1 := by
        ext l; by_cases hl : l = rMin <;> simp [deltaP, hl]
      have hQuad : (x, fun r ↦ y r + deltaP r * y r) ∈ nonnegQuad m s := by
        refine ⟨hxy.2.1, fun l ↦ ?_⟩
        rw [hPtY]
        by_cases hl : l = rMin
        · subst hl
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
          nlinarith [hxy.2.2.2.1 l]
        · simp [hl, hxy.2.2.2.1 l]
      have hSFRest : (fun i ↦ x i - (0 : Fin m → ℝ) i * x i, fun r ↦ y r + deltaP r * y r) ∈
          strongFrontier (pps X Y P Q ∩ nonnegQuad m s) := by
        rw [strongFrontier_pps_inter_nonneg hX hV hVne hU, hPtX]
        exact ⟨by rwa [hPtY], hQuad⟩
      refine ⟨0, deltaP, fun _ ↦ le_rfl,
        fun l ↦ (if hl : l = rMin then by simpa [deltaP, hl] using hdOut0
          else by simp [deltaP, hl]),
        fun _ _ ↦ rfl,
        fun l hl ↦ by have hne : l ≠ rMin := fun hEq ↦ hl (hEq ▸ hrMin); simp [deltaP, hne],
        hSFRest, ?_⟩
      rw [h9.1, hRight, gNatMinus_zero, one_mul, hNatPlus_def, h8.2.2, hrMinEq]
      have hSumRest : ∑ r ∈ (supportIdx y).erase rMin, 1 / (1 + deltaP r) =
          ((supportIdx y).card : ℝ) - 1 := by
        have hCardPos : 1 ≤ (supportIdx y).card := Finset.card_pos.mpr ⟨rMin, hrMin⟩
        have hEq : ∑ r ∈ (supportIdx y).erase rMin, 1 / (1 + deltaP r) =
            ∑ _r ∈ (supportIdx y).erase rMin, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          simp [deltaP, Pi.single_eq_of_ne (Finset.mem_erase.mp hr).1]
        rw [hEq, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hrMin,
          Nat.cast_sub hCardPos, Nat.cast_one]
      rw [← Finset.add_sum_erase (supportIdx y) _ hrMin, hSumRest]
      have hSelf : deltaP rMin = dOut := by simp [deltaP]
      rw [hSelf]
      have hd1 : 1 + dOut ≠ 0 := by linarith
      field_simp [hs.ne', hd1]; ring
  refine le_antisymm (le_csSup (hBddFull.mono hSub) hAtt) ?_
  rw [F_BNat_def]
  exact csSup_le_csSup hBddFull ⟨_, hAtt⟩ hSub

/-- **Section 6 BRWZ-AR invariance** (`manuscript_0419.tex:888-900`): when `m ≤ s`, the max
BRWZ-AR score `F_B(x, y)` on `posDomain` is invariant under restricting projection targets from
`∂^s(T)` to `∂^s(T ∩ ℝ^{m+s}_+)`. -/
theorem theorem5_nonneg_pps_invariant {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsPosVec (X j))
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    (hms : m ≤ s) {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ posDomain X Y P Q) :
    F_B X Y P Q x y =
      sSup {val : ℝ | ∃ dMinus dPlus,
        IsNonnegVec dMinus ∧ IsNonnegVec dPlus ∧
        (x - dMinus, y + dPlus) ∈ strongFrontier (pps X Y P Q ∩ nonnegQuad m s) ∧
        val = gMinus x dMinus * hPlus y dPlus} := by
  have hx := hxy.2.1
  have hy := hxy.2.2
  have hSx : supportIdx x = Finset.univ := supportIdx_eq_univ_of_isPosVec hx
  have hSy : supportIdx y = Finset.univ := supportIdx_eq_univ_of_isPosVec hy
  have hEq :
      {val : ℝ | ∃ dMinus dPlus, IsNonnegVec dMinus ∧ IsNonnegVec dPlus ∧
        (x - dMinus, y + dPlus) ∈ strongFrontier (pps X Y P Q ∩ nonnegQuad m s) ∧
        val = gMinus x dMinus * hPlus y dPlus} =
      {val : ℝ | ∃ deltaMinus deltaPlus,
        IsNonnegVec deltaMinus ∧ IsNonnegVec deltaPlus ∧
        (∀ i, i ∉ supportIdx x → deltaMinus i = 0) ∧
        (∀ r, r ∉ supportIdx y → deltaPlus r = 0) ∧
        (fun i ↦ x i - deltaMinus i * x i, fun r ↦ y r + deltaPlus r * y r) ∈
          strongFrontier (pps X Y P Q ∩ nonnegQuad m s) ∧
        val = gNatMinus x deltaMinus * hNatPlus y deltaPlus} := by
    ext val
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨dM, dP, hdM, hdP, hSF, rfl⟩
      refine ⟨fun i ↦ dM i / x i, fun r ↦ dP r / y r,
        fun i ↦ div_nonneg (hdM i) (hx i).le, fun r ↦ div_nonneg (hdP r) (hy r).le,
        fun i hi ↦ absurd (by simp [hSx]) hi, fun r hr ↦ absurd (by simp [hSy]) hr, ?_, ?_⟩
      · have hXEq : (fun i ↦ x i - dM i / x i * x i) = x - dM := by
          ext i; simp [div_mul_cancel₀ _ (hx i).ne']
        have hYEq : (fun r ↦ y r + dP r / y r * y r) = y + dP := by
          ext r; simp [div_mul_cancel₀ _ (hy r).ne']
        rwa [hXEq, hYEq]
      · rw [gMinus_eq_gNatMinus_div dM hx, hPlus_eq_hNatPlus_div_of_pos dP hy]
    · rintro ⟨dM, dP, hdM, hdP, _, _, hSF, rfl⟩
      refine ⟨fun i ↦ dM i * x i, fun r ↦ dP r * y r,
        fun i ↦ mul_nonneg (hdM i) (hx i).le, fun r ↦ mul_nonneg (hdP r) (hy r).le, hSF, ?_⟩
      rw [gMinus_mul_eq_gNatMinus hx, hPlus_mul_eq_hNatPlus_of_pos hy]
  rw [hEq, F_B_eq_F_BNat_of_pos X Y P Q hx hy]
  exact F_BNat_nonneg_pps_invariant
    (fun j ↦ ⟨(hX j).to_isNonnegVec, (hX j).ne_zero⟩) hV hVne hU hms
    (posDomain_subset_nonnegNzDomain X Y P Q hxy)

end Section6Invariance

end Papers.arxiv_2404_14820
