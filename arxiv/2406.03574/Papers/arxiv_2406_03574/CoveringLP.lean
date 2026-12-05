module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Young-San Lin, Maoyuan
   Song, "A Simple Learning-Augmented Algorithm for Online Packing with Concave Objectives",
   arXiv:2406.03574 (v1), https://arxiv.org/abs/2406.03574. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03574.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 5: Dual Online Covering LP and Causal Round-by-Round Switching

This module formalizes Section 5 / Equation (8) (`\label{opt:covering}`,
`arXiv_discussions.tex:6–22`) from Grigorescu, Lin, and Song (`arXiv:2406.03574v1`) under
standard Lean axioms, establishing weak LP duality via `LinearProgramming.ineq_weak_duality`
together with the causal online covering switching algorithm (following Grigorescu et al. 2022,
Appendix B), its exact horizon-agnostic row-prefix causality, `1`-feasibility for arbitrary
non-negative advice, `2`-robustness, `2`-consistency, and a concrete `2 × 2` delayed-switching
non-vacuity witness.

## Source correspondence

* Equation (8) (`\label{opt:covering}`, `arXiv_discussions.tex:6–14`):
  `CoveringLP.weak_duality`, `CoveringLP.cost_nonneg`, `CoveringLP.cost_mono`,
  `CoveringLP.mulVec_mono`, `CoveringLP.isFeasible_of_le`.
* Causal covering switching algorithm (`arXiv_discussions.tex:16–22`):
  `CoveringLP.maxSol`, `CoveringLP.prefixSwitchCond`, `CoveringLP.coveringSwitchStep`,
  `CoveringLP.coveringSwitchFinal`, `CoveringLP.coveringSwitchStep_mono`,
  `CoveringLP.coveringSwitchStep_horizon_eq_of_row_prefix_eq`,
  `CoveringLP.coveringSwitchFinal_isFeasible`, `CoveringLP.coveringSwitchFinal_robust`,
  `CoveringLP.coveringSwitchFinal_consistent`.
* Concrete non-vacuity witness: `benchmarkCoveringLP`, `coveringLP_nonvacuous`.
-/

public section

namespace Papers.arxiv_2406_03574

open Matrix Finset

namespace CoveringLP

variable {m n : ℕ}

/-- Linear weak LP duality for covering LP `C` (`LinearProgramming.ineq_weak_duality`): for any
covering-feasible `x` and dual-feasible `y >= 0`, `sum_i y_i <= C.cost x`. -/
theorem weak_duality (C : CoveringLP m n) {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : C.IsFeasible x) (hy : LinearProgramming.IsIneqDualFeasible C.A C.c y) :
    (∑ i : Fin m, y i) ≤ C.cost x := by
  have hd := LinearProgramming.ineq_weak_duality hx.to_isIneqPrimalFeasible hy
  rw [C.cost_eq_dotProduct]
  have hdot : (∑ i : Fin m, y i) = (fun _ : Fin m => (1 : ℝ)) ⬝ᵥ y := by
    simp [dotProduct]
  rwa [hdot]

theorem cost_nonneg (C : CoveringLP m n) {x : Fin n → ℝ} (hx : 0 ≤ x) : 0 ≤ C.cost x := by
  rw [C.cost_def]
  exact sum_nonneg fun j _ => mul_nonneg (C.c_nonneg j) (hx j)

theorem cost_mono (C : CoveringLP m n) {x y : Fin n → ℝ} (hxy : x ≤ y) :
    C.cost x ≤ C.cost y := by
  rw [C.cost_def, C.cost_def]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (C.c_nonneg j)

theorem mulVec_mono (C : CoveringLP m n) {x y : Fin n → ℝ} (hxy : x ≤ y) :
    C.A *ᵥ x ≤ C.A *ᵥ y := by
  intro i
  change (∑ j : Fin n, C.A i j * x j) ≤ ∑ j : Fin n, C.A i j * y j
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (C.A_nonneg i j)

theorem isFeasible_of_le (C : CoveringLP m n) {x y : Fin n → ℝ}
    (hx : C.IsFeasible x) (hxy : x ≤ y) : C.IsFeasible y :=
  CoveringLP.IsFeasible.mk' (fun j => (hx.nonneg j).trans (hxy j))
    fun i => (hx.one_le_mulVec i).trans (C.mulVec_mono hxy i)

/-- Coordinatewise-maximum combination `j ↦ max (xO j) (x' j)`. -/
def maxSol (xO x' : Fin n → ℝ) : Fin n → ℝ :=
  fun j => max (xO j) (x' j)

theorem le_maxSol_left (xO x' : Fin n → ℝ) : xO ≤ maxSol xO x' :=
  fun j => le_max_left (xO j) (x' j)

theorem le_maxSol_right (xO x' : Fin n → ℝ) : x' ≤ maxSol xO x' :=
  fun j => le_max_right (xO j) (x' j)

theorem cost_maxSol_le_add (C : CoveringLP m n) {xO x' : Fin n → ℝ}
    (hxO : 0 ≤ xO) (hx' : 0 ≤ x') :
    C.cost (maxSol xO x') ≤ C.cost xO + C.cost x' := by
  rw [← C.cost_add]
  refine C.cost_mono fun j => ?_
  dsimp [maxSol]
  have h1 : 0 ≤ xO j := hxO j
  have h2 : 0 ≤ x' j := hx' j
  exact max_le (by linarith) (by linarith)

/-- Prefix switching trigger condition at covering constraint `s`: the advice `x'` satisfies all
arrived rows `i <= s` and has cost `C.cost x' <= C.cost (xO s)`. -/
def prefixSwitchCond (C : CoveringLP m n) (xO : Fin m → Fin n → ℝ) (x' : Fin n → ℝ)
    (s : Fin m) : Prop :=
  (∀ i ≤ s, 1 ≤ (C.A *ᵥ x') i) ∧ C.cost x' ≤ C.cost (xO s)

/-- Round-by-round causal covering switching sequence (Grigorescu et al. 2022, Appendix B /
Section 5, `arXiv_discussions.tex:14–18`): after rows `0, ..., k - 1` arrive, maintains a
non-decreasing vector `x` following `xO` until a round `s` occurs where `x'` is prefix-feasible
and `C.cost x' <= C.cost (xO s)`, then switching to `x'` (and falling back to `maxSol (xO r) x'` if
a later constraint falsifies `x'`), taking coordinatewise maximum with the previous iterate. -/
noncomputable def coveringSwitchStep (C : CoveringLP m n) (xO : Fin m → Fin n → ℝ)
    (x' : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => 0
  | k + 1 =>
    have := Classical.propDecidable
    if hk : k < m then
      let r : Fin m := ⟨k, hk⟩
      let prev := C.coveringSwitchStep xO x' k
      let switched := ∃ s : Fin m, s ≤ r ∧ C.prefixSwitchCond xO x' s
      let advOkHere := ∀ i ≤ r, 1 ≤ (C.A *ᵥ x') i
      let target :=
        if switched then
          if advOkHere then x' else maxSol (xO r) x'
        else xO r
      maxSol prev target
    else C.coveringSwitchStep xO x' k

/-- Final output of the causal covering switching algorithm after all `m` constraints arrive. -/
noncomputable def coveringSwitchFinal (C : CoveringLP m n) (xO : Fin m → Fin n → ℝ)
    (x' : Fin n → ℝ) : Fin n → ℝ :=
  C.coveringSwitchStep xO x' m

theorem coveringSwitchStep_zero (C : CoveringLP m n) (xO : Fin m → Fin n → ℝ)
    (x' : Fin n → ℝ) : C.coveringSwitchStep xO x' 0 = 0 := by
  unfold coveringSwitchStep
  rfl

theorem coveringSwitchStep_succ_of_lt (C : CoveringLP m n) (xO : Fin m → Fin n → ℝ)
    (x' : Fin n → ℝ) (k : ℕ) (hk : k < m) :
    C.coveringSwitchStep xO x' (k + 1) =
      have := Classical.propDecidable
      let r : Fin m := ⟨k, hk⟩
      let prev := C.coveringSwitchStep xO x' k
      let switched := ∃ s : Fin m, s ≤ r ∧ C.prefixSwitchCond xO x' s
      let advOkHere := ∀ i ≤ r, 1 ≤ (C.A *ᵥ x') i
      let target :=
        if switched then
          if advOkHere then x' else maxSol (xO r) x'
        else xO r
      maxSol prev target := by
  dsimp only [coveringSwitchStep]
  simp only [hk, ↓reduceDIte]

theorem coveringSwitchStep_succ_of_not_lt (C : CoveringLP m n) (xO : Fin m → Fin n → ℝ)
    (x' : Fin n → ℝ) (k : ℕ) (hk : ¬ k < m) :
    C.coveringSwitchStep xO x' (k + 1) = C.coveringSwitchStep xO x' k := by
  dsimp only [coveringSwitchStep]
  simp only [hk, ↓reduceDIte]

theorem coveringSwitchStep_mono_succ (C : CoveringLP m n) (xO : Fin m → Fin n → ℝ)
    (x' : Fin n → ℝ) (k : ℕ) :
    C.coveringSwitchStep xO x' k ≤ C.coveringSwitchStep xO x' (k + 1) := by
  by_cases hk : k < m
  · rw [C.coveringSwitchStep_succ_of_lt xO x' k hk]
    exact le_maxSol_left _ _
  · rw [C.coveringSwitchStep_succ_of_not_lt xO x' k hk]

/-- Coordinatewise monotonicity of the online covering updates: `k₁ <= k₂` implies
`x(k₁) <= x(k₂)`. -/
theorem coveringSwitchStep_mono (C : CoveringLP m n) (xO : Fin m → Fin n → ℝ)
    (x' : Fin n → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    C.coveringSwitchStep xO x' k₁ ≤ C.coveringSwitchStep xO x' k₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc]
    exact (ih (Nat.le_add_right k₁ d)).trans (C.coveringSwitchStep_mono_succ xO x' (k₁ + d))

theorem coveringSwitchStep_nonneg (C : CoveringLP m n) (xO : Fin m → Fin n → ℝ)
    (x' : Fin n → ℝ) (k : ℕ) : 0 ≤ C.coveringSwitchStep xO x' k := by
  rw [← C.coveringSwitchStep_zero xO x']
  exact C.coveringSwitchStep_mono xO x' (Nat.zero_le k)

/-- Horizon-agnostic row-prefix causality of `coveringSwitchStep`: for two covering LPs with the
same offline cost vector `c` agreeing on rows `0, ..., K` and online states `xO₁, xO₂` agreeing on
rounds `0, ..., K`, step `K + 1` outputs the identical vector regardless of future rows `> K` or
unknown constraint count `m₁, m₂`. -/
theorem coveringSwitchStep_horizon_eq_of_row_prefix_eq {m₁ m₂ : ℕ}
    {C₁ : CoveringLP m₁ n} {C₂ : CoveringLP m₂ n} (hc : C₁.c = C₂.c)
    {xO₁ : Fin m₁ → Fin n → ℝ} {xO₂ : Fin m₂ → Fin n → ℝ} (x' : Fin n → ℝ)
    {K : ℕ} (hK₁ : K < m₁) (hK₂ : K < m₂)
    (hA : ∀ i (hi₁ : i < m₁) (hi₂ : i < m₂), i ≤ K → ∀ j, C₁.A ⟨i, hi₁⟩ j = C₂.A ⟨i, hi₂⟩ j)
    (hxO : ∀ r (hr₁ : r < m₁) (hr₂ : r < m₂), r ≤ K → xO₁ ⟨r, hr₁⟩ = xO₂ ⟨r, hr₂⟩) :
    C₁.coveringSwitchStep xO₁ x' (K + 1) = C₂.coveringSwitchStep xO₂ x' (K + 1) := by
  classical
  have hcost_eq : C₁.cost = C₂.cost := by
    funext x; simp only [CoveringLP.cost_def, hc]
  have hmul_eq : ∀ i (hi₁ : i < m₁) (hi₂ : i < m₂), i ≤ K →
      (C₁.A *ᵥ x') ⟨i, hi₁⟩ = (C₂.A *ᵥ x') ⟨i, hi₂⟩ := by
    intro i hi₁ hi₂ hiK
    change (∑ j : Fin n, C₁.A ⟨i, hi₁⟩ j * x' j) = ∑ j : Fin n, C₂.A ⟨i, hi₂⟩ j * x' j
    refine sum_congr rfl fun j _ => ?_
    rw [hA i hi₁ hi₂ hiK j]
  have hprefix : ∀ k ≤ K + 1,
      C₁.coveringSwitchStep xO₁ x' k = C₂.coveringSwitchStep xO₂ x' k := by
    intro k
    induction k with
    | zero => intro _; rw [C₁.coveringSwitchStep_zero, C₂.coveringSwitchStep_zero]
    | succ k ih =>
      intro hk
      have hk_le : k ≤ K := Nat.le_of_lt_succ hk
      have hk₁ : k < m₁ := Nat.lt_of_le_of_lt hk_le hK₁
      have hk₂ : k < m₂ := Nat.lt_of_le_of_lt hk_le hK₂
      have ih' := ih (Nat.le_of_succ_le hk)
      rw [C₁.coveringSwitchStep_succ_of_lt _ _ k hk₁,
        C₂.coveringSwitchStep_succ_of_lt _ _ k hk₂, ih']
      dsimp only
      have hcond_iff : ∀ s (hs₁ : s < m₁) (hs₂ : s < m₂), s ≤ k →
          (C₁.prefixSwitchCond xO₁ x' ⟨s, hs₁⟩ ↔ C₂.prefixSwitchCond xO₂ x' ⟨s, hs₂⟩) := by
        intro s hs₁ hs₂ hsk
        unfold prefixSwitchCond
        refine and_congr ?_ ?_
        · constructor
          · intro h i hi
            have hiK : i.val ≤ K := (show i.val ≤ s from hi).trans (hsk.trans hk_le)
            have hi₁ : i.val < m₁ := Nat.lt_of_le_of_lt hiK hK₁
            have hi_m := h ⟨i.val, hi₁⟩ hi
            have heq := hmul_eq i.val hi₁ i.isLt hiK
            have hmk : (⟨i.val, i.isLt⟩ : Fin m₂) = i := Fin.ext rfl
            rwa [heq, hmk] at hi_m
          · intro h i hi
            have hiK : i.val ≤ K := (show i.val ≤ s from hi).trans (hsk.trans hk_le)
            have hi₂ : i.val < m₂ := Nat.lt_of_le_of_lt hiK hK₂
            have hi_m := h ⟨i.val, hi₂⟩ hi
            have heq := hmul_eq i.val i.isLt hi₂ hiK
            have hmk : (⟨i.val, i.isLt⟩ : Fin m₁) = i := Fin.ext rfl
            rwa [← heq, hmk] at hi_m
        · have hxOs := hxO s hs₁ hs₂ (hsk.trans hk_le)
          rw [hxOs, hcost_eq]
      have hsw_iff :
          (∃ s : Fin m₁, s ≤ ⟨k, hk₁⟩ ∧ C₁.prefixSwitchCond xO₁ x' s) ↔
            (∃ s : Fin m₂, s ≤ ⟨k, hk₂⟩ ∧ C₂.prefixSwitchCond xO₂ x' s) := by
        constructor
        · rintro ⟨s, hs, hsc⟩
          have hs₂ : s.val < m₂ := Nat.lt_of_le_of_lt ((show s.val ≤ k from hs).trans hk_le) hK₂
          exact ⟨⟨s.val, hs₂⟩, hs, (hcond_iff s.val s.isLt hs₂ hs).mp hsc⟩
        · rintro ⟨s, hs, hsc⟩
          have hs₁ : s.val < m₁ := Nat.lt_of_le_of_lt ((show s.val ≤ k from hs).trans hk_le) hK₁
          exact ⟨⟨s.val, hs₁⟩, hs, (hcond_iff s.val hs₁ s.isLt hs).mpr hsc⟩
      have hadv_iff :
          (∀ i ≤ (⟨k, hk₁⟩ : Fin m₁), 1 ≤ (C₁.A *ᵥ x') i) ↔
            (∀ i ≤ (⟨k, hk₂⟩ : Fin m₂), 1 ≤ (C₂.A *ᵥ x') i) := by
        constructor
        · intro h i hi
          have hik : i.val ≤ k := hi
          have hi₁ : i.val < m₁ := Nat.lt_of_le_of_lt (hik.trans hk_le) hK₁
          have h1 := h ⟨i.val, hi₁⟩ hi
          have heq := hmul_eq i.val hi₁ i.isLt (hik.trans hk_le)
          have hmk : (⟨i.val, i.isLt⟩ : Fin m₂) = i := Fin.ext rfl
          rwa [heq, hmk] at h1
        · intro h i hi
          have hik : i.val ≤ k := hi
          have hi₂ : i.val < m₂ := Nat.lt_of_le_of_lt (hik.trans hk_le) hK₂
          have h2 := h ⟨i.val, hi₂⟩ hi
          have heq := hmul_eq i.val i.isLt hi₂ (hik.trans hk_le)
          have hmk : (⟨i.val, i.isLt⟩ : Fin m₁) = i := Fin.ext rfl
          rwa [← heq, hmk] at h2
      refine congrArg (maxSol (C₂.coveringSwitchStep xO₂ x' k)) ?_
      have hxOk := hxO k hk₁ hk₂ hk_le
      by_cases hsw1 : ∃ s : Fin m₁, s ≤ ⟨k, hk₁⟩ ∧ C₁.prefixSwitchCond xO₁ x' s
      · have hsw2 : ∃ s : Fin m₂, s ≤ ⟨k, hk₂⟩ ∧ C₂.prefixSwitchCond xO₂ x' s := hsw_iff.mp hsw1
        simp only [hsw1, hsw2, ↓reduceIte]
        by_cases hadv1 : ∀ i ≤ (⟨k, hk₁⟩ : Fin m₁), 1 ≤ (C₁.A *ᵥ x') i
        · have hadv2 : ∀ i ≤ (⟨k, hk₂⟩ : Fin m₂), 1 ≤ (C₂.A *ᵥ x') i := hadv_iff.mp hadv1
          split_ifs
          rfl
        · have hadv2 : ¬ ∀ i ≤ (⟨k, hk₂⟩ : Fin m₂), 1 ≤ (C₂.A *ᵥ x') i :=
            fun h => hadv1 (hadv_iff.mpr h)
          split_ifs
          exact congrArg (fun v => maxSol v x') hxOk
      · have hsw2 : ¬ ∃ s : Fin m₂, s ≤ ⟨k, hk₂⟩ ∧ C₂.prefixSwitchCond xO₂ x' s :=
          fun h => hsw1 (hsw_iff.mpr h)
        simp only [hsw1, hsw2, ↓reduceIte, hxOk]
  exact hprefix (K + 1) le_rfl

/-- Every arrived covering constraint `i.val < k` is satisfied by step `k`, hence
`coveringSwitchFinal` is covering-feasible for arbitrary advice `x' : Fin n -> ℝ` (even when `x'`
violates constraints). -/
theorem coveringSwitchStep_prefix_feasible (C : CoveringLP m n)
    {xO : Fin m → Fin n → ℝ}
    (hxO_prefix : ∀ r : Fin m, ∀ i ≤ r, 1 ≤ (C.A *ᵥ (xO r)) i)
    (x' : Fin n → ℝ) {k : ℕ} (hk : k ≤ m) :
    ∀ i : Fin m, i.val < k → 1 ≤ (C.A *ᵥ (C.coveringSwitchStep xO x' k)) i := by
  classical
  induction k with
  | zero => intro i hi; exact (Nat.not_lt_zero i.val hi).elim
  | succ k ih =>
    intro i hi
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have ih_i := ih (Nat.le_of_succ_le hk) i hlt
      exact ih_i.trans (C.mulVec_mono (C.coveringSwitchStep_mono_succ xO x' k) i)
    · have hi_eq : i = ⟨k, hk_lt⟩ := Fin.ext heq
      subst hi_eq
      rw [C.coveringSwitchStep_succ_of_lt _ _ k hk_lt]
      dsimp only
      split_ifs with hsw hadv
      · exact (hadv ⟨k, hk_lt⟩ le_rfl).trans
          (C.mulVec_mono (le_maxSol_right _ x') ⟨k, hk_lt⟩)
      · exact (hxO_prefix ⟨k, hk_lt⟩ ⟨k, hk_lt⟩ le_rfl).trans
          (C.mulVec_mono ((le_maxSol_left _ x').trans (le_maxSol_right _ _)) ⟨k, hk_lt⟩)
      · exact (hxO_prefix ⟨k, hk_lt⟩ ⟨k, hk_lt⟩ le_rfl).trans
          (C.mulVec_mono (le_maxSol_right _ _) ⟨k, hk_lt⟩)

theorem coveringSwitchFinal_isFeasible (C : CoveringLP m n)
    {xO : Fin m → Fin n → ℝ}
    (hxO_prefix : ∀ r : Fin m, ∀ i ≤ r, 1 ≤ (C.A *ᵥ (xO r)) i)
    (x' : Fin n → ℝ) :
    C.IsFeasible (C.coveringSwitchFinal xO x') :=
  CoveringLP.IsFeasible.mk' (C.coveringSwitchStep_nonneg xO x' m) fun i =>
    C.coveringSwitchStep_prefix_feasible hxO_prefix x' le_rfl i i.isLt

private theorem coveringSwitchStep_le_of_not_switched (C : CoveringLP m n)
    {xO : Fin m → Fin n → ℝ} (hxO_nonneg : ∀ r, 0 ≤ xO r) (hxO_mono : Monotone xO)
    (x' : Fin n → ℝ) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ m)
    (hnot : ∀ s : Fin m, s.val < k → ¬ C.prefixSwitchCond xO x' s) :
    C.coveringSwitchStep xO x' k ≤ xO ⟨k - 1, (Nat.sub_lt hk0 zero_lt_one).trans_le hk⟩ := by
  classical
  induction k with
  | zero => exact (Nat.lt_irrefl 0 hk0).elim
  | succ k ih =>
    have hkm : k < m := Nat.lt_of_succ_le hk
    rw [C.coveringSwitchStep_succ_of_lt _ _ k hkm]
    dsimp only
    have hnot_r : ¬ ∃ s : Fin m, s ≤ ⟨k, hkm⟩ ∧ C.prefixSwitchCond xO x' s := by
      rintro ⟨s, hs, hsc⟩
      exact hnot s (Nat.lt_succ_of_le hs) hsc
    simp only [hnot_r, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hk_zero : k = 0
    · subst hk_zero
      rw [C.coveringSwitchStep_zero]
      intro j
      change max 0 (xO ⟨0, hkm⟩ j) ≤ xO ⟨0, hkm⟩ j
      exact max_le (hxO_nonneg _ j) le_rfl
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_zero
      have ih' := ih hk_pos hkm.le fun s hs => hnot s (Nat.lt_succ_of_lt hs)
      have hmono := hxO_mono (show (⟨k - 1, (Nat.sub_lt hk_pos zero_lt_one).trans hkm⟩ : Fin m) ≤
        ⟨k, hkm⟩ by exact Nat.sub_le k 1)
      intro j
      exact max_le ((ih' j).trans (hmono j)) le_rfl

private theorem coveringSwitchStep_le_maxSol (C : CoveringLP m n)
    {xO : Fin m → Fin n → ℝ} (hxO_nonneg : ∀ r, 0 ≤ xO r) (hxO_mono : Monotone xO)
    (x' : Fin n → ℝ) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ m) :
    C.coveringSwitchStep xO x' k ≤
      maxSol (xO ⟨k - 1, (Nat.sub_lt hk0 zero_lt_one).trans_le hk⟩) x' := by
  classical
  induction k with
  | zero => exact (Nat.lt_irrefl 0 hk0).elim
  | succ k ih =>
    have hkm : k < m := Nat.lt_of_succ_le hk
    rw [C.coveringSwitchStep_succ_of_lt _ _ k hkm]
    dsimp only
    simp only [Nat.add_sub_cancel]
    have hprev : C.coveringSwitchStep xO x' k ≤ maxSol (xO ⟨k, hkm⟩) x' := by
      by_cases hk_zero : k = 0
      · subst hk_zero
        rw [C.coveringSwitchStep_zero]
        intro j
        exact (hxO_nonneg _ j).trans (le_max_left _ _)
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_zero
        have ih' := ih hk_pos hkm.le
        have hmono := hxO_mono (show (⟨k - 1, (Nat.sub_lt hk_pos zero_lt_one).trans hkm⟩ : Fin m) ≤
          ⟨k, hkm⟩ by exact Nat.sub_le k 1)
        intro j
        exact (ih' j).trans (max_le_max_right (x' j) (hmono j))
    intro j
    refine max_le (hprev j) ?_
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
    · exact le_max_left _ _

private theorem coveringSwitchStep_le_of_switched_from (C : CoveringLP m n)
    {xO : Fin m → Fin n → ℝ} {x' : Fin n → ℝ} (hx' : ∀ r i, i ≤ r → 1 ≤ (C.A *ᵥ x') i)
    {s₀ : ℕ} (hs₀ : s₀ < m) (hcond : C.prefixSwitchCond xO x' ⟨s₀, hs₀⟩)
    {k : ℕ} (hk_ge : s₀ ≤ k) (hk_le : k ≤ m) :
    C.coveringSwitchStep xO x' k ≤ maxSol (C.coveringSwitchStep xO x' s₀) x' := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
  induction d with
  | zero => exact le_maxSol_left _ x'
  | succ d ih =>
    rw [← add_assoc]
    have hprev := ih (Nat.le_add_right s₀ d) (Nat.le_of_succ_le hk_le)
    have hkm : s₀ + d < m := Nat.lt_of_succ_le hk_le
    rw [C.coveringSwitchStep_succ_of_lt _ _ (s₀ + d) hkm]
    dsimp only
    have hsw : ∃ s : Fin m, s ≤ ⟨s₀ + d, hkm⟩ ∧ C.prefixSwitchCond xO x' s :=
      ⟨⟨s₀, hs₀⟩, Nat.le_add_right s₀ d, hcond⟩
    have hadv : ∀ i ≤ (⟨s₀ + d, hkm⟩ : Fin m), 1 ≤ (C.A *ᵥ x') i :=
      fun i hi => hx' ⟨s₀ + d, hkm⟩ i hi
    intro j
    refine max_le (hprev j) ?_
    split_ifs
    exact le_max_right _ _

/-- `2`-robustness of `coveringSwitchFinal`: for any monotone prefix-feasible online sequence
`xO` and ANY non-negative advice `x'` (even infeasible), the cost at termination is at most twice
the final online cost `xO_final`. -/
theorem coveringSwitchFinal_robust (C : CoveringLP m n)
    {xO : Fin m → Fin n → ℝ} (hxO_nonneg : ∀ r, 0 ≤ xO r) (hxO_mono : Monotone xO)
    {x' : Fin n → ℝ} (hx' : 0 ≤ x') :
    let xO_final := if hm : 0 < m then xO ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ else 0
    C.cost (C.coveringSwitchFinal xO x') ≤ 2 * C.cost xO_final := by
  classical
  dsimp only [coveringSwitchFinal]
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceDIte]
    by_cases hsw : ∃ s : Fin m, C.prefixSwitchCond xO x' s
    · rcases hsw with ⟨s, hs⟩
      have hle_max := C.coveringSwitchStep_le_maxSol hxO_nonneg hxO_mono x' hm le_rfl
      have hcost_max :=
        C.cost_maxSol_le_add (hxO_nonneg ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) hx'
      have hcost_s : C.cost (xO s) ≤ C.cost (xO ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) :=
        C.cost_mono (hxO_mono (show s ≤ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ from
          Nat.le_pred_of_lt s.isLt))
      have hcost_x' : C.cost x' ≤ C.cost (xO ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) :=
        hs.2.trans hcost_s
      linarith [C.cost_mono hle_max]
    · push Not at hsw
      have hle := C.coveringSwitchStep_le_of_not_switched hxO_nonneg hxO_mono x' hm le_rfl
        fun s _ => hsw s
      have hnonneg := C.cost_nonneg (hxO_nonneg ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
      linarith [C.cost_mono hle]
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    rw [C.coveringSwitchStep_zero, C.cost_zero]
    simp

/-- `2`-consistency of `coveringSwitchFinal`: whenever the advice `x'` is covering-feasible
(`C.IsFeasible x'`), the causal online covering switching algorithm achieves cost at most
`2 * C.cost x'`. -/
theorem coveringSwitchFinal_consistent (C : CoveringLP m n)
    {xO : Fin m → Fin n → ℝ} (hxO_nonneg : ∀ r, 0 ≤ xO r) (hxO_mono : Monotone xO)
    {x' : Fin n → ℝ} (hx' : C.IsFeasible x') :
    C.cost (C.coveringSwitchFinal xO x') ≤ 2 * C.cost x' := by
  classical
  dsimp only [coveringSwitchFinal]
  by_cases hm : 0 < m
  · by_cases hsw : ∃ s : ℕ, ∃ hs : s < m, C.prefixSwitchCond xO x' ⟨s, hs⟩
    · let s₀ := Nat.find hsw
      obtain ⟨hs₀, hcond⟩ := Nat.find_spec hsw
      have hadv : ∀ r (i : Fin m), i ≤ r → 1 ≤ (C.A *ᵥ x') i :=
        fun _ i _ => hx'.one_le_mulVec i
      have hle_sw := C.coveringSwitchStep_le_of_switched_from hadv hs₀ hcond
        (le_of_lt hs₀) le_rfl
      have hstep_s₀ : C.cost (C.coveringSwitchStep xO x' s₀) ≤ C.cost x' := by
        by_cases hs0 : s₀ = 0
        · rw [hs0, C.coveringSwitchStep_zero, C.cost_zero]
          exact C.cost_nonneg hx'.nonneg
        · have hs0_pos : 0 < s₀ := Nat.pos_of_ne_zero hs0
          have hnot_lt : ∀ s : Fin m, s.val < s₀ → ¬ C.prefixSwitchCond xO x' s := by
            intro s hslt hsc
            exact Nat.find_min hsw hslt ⟨s.isLt, hsc⟩
          have hle_prev := C.coveringSwitchStep_le_of_not_switched hxO_nonneg hxO_mono x'
            hs0_pos (le_of_lt hs₀) hnot_lt
          have hprev_lt : s₀ - 1 < m := Nat.lt_of_le_of_lt (Nat.sub_le s₀ 1) hs₀
          have hnot_prev : ¬ C.prefixSwitchCond xO x' ⟨s₀ - 1, hprev_lt⟩ :=
            hnot_lt ⟨s₀ - 1, hprev_lt⟩ (Nat.sub_lt hs0_pos zero_lt_one)
          have hadv_prev : ∀ i ≤ (⟨s₀ - 1, hprev_lt⟩ : Fin m), 1 ≤ (C.A *ᵥ x') i :=
            fun i _ => hx'.one_le_mulVec i
          have hcost_lt : C.cost (xO ⟨s₀ - 1, hprev_lt⟩) < C.cost x' := by
            by_contra hge
            exact hnot_prev ⟨hadv_prev, not_lt.mp hge⟩
          exact (C.cost_mono hle_prev).trans hcost_lt.le
      have hmax_cost := C.cost_maxSol_le_add (C.coveringSwitchStep_nonneg xO x' s₀) hx'.nonneg
      linarith [C.cost_mono hle_sw]
    · have hnot : ∀ s : Fin m, s.val < m → ¬ C.prefixSwitchCond xO x' s := by
        intro s _ hsc; exact hsw ⟨s.val, s.isLt, hsc⟩
      have hle := C.coveringSwitchStep_le_of_not_switched hxO_nonneg hxO_mono x' hm le_rfl hnot
      let rLast : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      have hnot_last := hnot rLast rLast.isLt
      have hadv_last : ∀ i ≤ rLast, 1 ≤ (C.A *ᵥ x') i := fun i _ => hx'.one_le_mulVec i
      have hcost_lt : C.cost (xO rLast) < C.cost x' := by
        by_contra hge
        exact hnot_last ⟨hadv_last, not_lt.mp hge⟩
      have hnonneg := C.cost_nonneg hx'.nonneg
      linarith [C.cost_mono hle]
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    have hnonneg := C.cost_nonneg hx'.nonneg
    rw [C.coveringSwitchStep_zero, C.cost_zero]
    linarith

end CoveringLP

/-! ### Covering LP Delayed-Switching Non-Vacuity Witness -/

/-- Concrete `2 × 2` online covering LP witnessing causal delayed switching at round `1` (advice
cost `2` exceeds `xO(0)` cost `1` at round `0`, then drops below `xO(1)` cost `3` at round `1`). -/
def benchmarkCoveringLP : CoveringLP 2 2 where
  A := !![1, 1; 0, 1]
  c := ![1, 2]
  A_nonneg := fun i j => by fin_cases i <;> fin_cases j <;> norm_num
  c_pos := fun j => by fin_cases j <;> norm_num

/-- Non-vacuity witness for `CoveringLP.coveringSwitchFinal`, `coveringSwitchFinal_isFeasible`,
`coveringSwitchFinal_robust`, and `coveringSwitchFinal_consistent`, exhibiting nontrivial
delayed switching (`0` does not trigger; `1` triggers switch yielding `![1, 1]`). -/
theorem coveringLP_nonvacuous :
    let xO : Fin 2 → Fin 2 → ℝ := fun r => if r = 0 then ![1, 0] else ![1, 1]
    let x' : Fin 2 → ℝ := ![0, 1]
    benchmarkCoveringLP.IsFeasible x' ∧
      ¬ benchmarkCoveringLP.prefixSwitchCond xO x' 0 ∧
      benchmarkCoveringLP.prefixSwitchCond xO x' 1 ∧
      benchmarkCoveringLP.coveringSwitchFinal xO x' = ![1, 1] ∧
      benchmarkCoveringLP.IsFeasible (benchmarkCoveringLP.coveringSwitchFinal xO x') ∧
      benchmarkCoveringLP.cost (benchmarkCoveringLP.coveringSwitchFinal xO x') ≤
        2 * benchmarkCoveringLP.cost (xO 1) ∧
      benchmarkCoveringLP.cost (benchmarkCoveringLP.coveringSwitchFinal xO x') ≤
        2 * benchmarkCoveringLP.cost x' := by
  classical
  dsimp only
  let xO : Fin 2 → Fin 2 → ℝ := fun r => if r = 0 then ![1, 0] else ![1, 1]
  let x' : Fin 2 → ℝ := ![0, 1]
  have hxO_nonneg : ∀ r, 0 ≤ xO r := fun r j => by
    fin_cases r <;> fin_cases j <;> dsimp [xO] <;> norm_num
  have hxO_mono : Monotone xO := by
    intro r₁ r₂ hr j
    fin_cases r₁ <;> fin_cases r₂
    · exact le_rfl
    · fin_cases j <;> dsimp [xO] <;> norm_num
    · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hr)
    · exact le_rfl
  have hxO_pref : ∀ r : Fin 2, ∀ i ≤ r, 1 ≤ (benchmarkCoveringLP.A *ᵥ (xO r)) i := by
    intro r i hir
    fin_cases r <;> fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, benchmarkCoveringLP, xO]
    · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hir)
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, benchmarkCoveringLP, xO]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, benchmarkCoveringLP, xO]
  have hx'_feas : benchmarkCoveringLP.IsFeasible x' :=
    CoveringLP.IsFeasible.mk' (fun j => by fin_cases j <;> norm_num [x'])
      fun i => by
        fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, benchmarkCoveringLP, x']
  have hcond0 : ¬ benchmarkCoveringLP.prefixSwitchCond xO x' 0 := by
    intro hcond
    have hc := hcond.2
    rw [CoveringLP.cost_def, CoveringLP.cost_def, Fin.sum_univ_two, Fin.sum_univ_two] at hc
    dsimp [benchmarkCoveringLP, xO, x'] at hc
    norm_num at hc
  have hcond1 : benchmarkCoveringLP.prefixSwitchCond xO x' 1 := by
    refine ⟨fun i _ => hx'_feas.one_le_mulVec i, ?_⟩
    rw [CoveringLP.cost_def, CoveringLP.cost_def, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [benchmarkCoveringLP, xO, x']
    norm_num
  have hnot0 : ¬ ∃ s : Fin 2, s ≤ 0 ∧ benchmarkCoveringLP.prefixSwitchCond xO x' s := by
    rintro ⟨s, hs, hsc⟩
    have hs0 : s = 0 := Fin.le_zero_iff.mp hs
    exact hcond0 (hs0 ▸ hsc)
  have hsw1 : ∃ s : Fin 2, s ≤ 1 ∧ benchmarkCoveringLP.prefixSwitchCond xO x' s :=
    ⟨1, le_rfl, hcond1⟩
  have hadv1 : ∀ i ≤ (1 : Fin 2), 1 ≤ (benchmarkCoveringLP.A *ᵥ x') i :=
    fun i _ => hx'_feas.one_le_mulVec i
  have hfinal : benchmarkCoveringLP.coveringSwitchFinal xO x' = ![1, 1] := by
    rw [CoveringLP.coveringSwitchFinal,
      CoveringLP.coveringSwitchStep_succ_of_lt _ _ _ _ (by decide : 1 < 2),
      CoveringLP.coveringSwitchStep_succ_of_lt _ _ _ _ (by decide : 0 < 2),
      CoveringLP.coveringSwitchStep_zero]
    dsimp only
    split_ifs
    all_goals first
      | contradiction
      | (ext j; fin_cases j <;> simp [CoveringLP.maxSol, xO, x'])
  have hfeas := benchmarkCoveringLP.coveringSwitchFinal_isFeasible hxO_pref x'
  have hrob := benchmarkCoveringLP.coveringSwitchFinal_robust hxO_nonneg hxO_mono hx'_feas.nonneg
  have hcons := benchmarkCoveringLP.coveringSwitchFinal_consistent hxO_nonneg hxO_mono hx'_feas
  have hxO_fin :
      (if hm : 0 < 2 then xO ⟨2 - 1, Nat.sub_lt hm zero_lt_one⟩ else 0) = xO 1 := by
    simp only [zero_lt_two, ↓reduceDIte]
    rfl
  rw [hxO_fin] at hrob
  exact ⟨hx'_feas, hcond0, hcond1, hfinal, hfeas, hrob, hcons⟩

end Papers.arxiv_2406_03574
