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

public import Papers.arxiv_2404_14820.MonotonicityAndInvariance
public import Papers.arxiv_2404_14820.Preliminary

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Standing Non-Vacuity, Weak Monotonicity Refutations, and Section 5 AR LPs

Formalizes:
- Helper lemmas for dual bounds, ray maximization, and Table 1 witnesses used in refutations
  and Section 5 examples.
- `standing_hypotheses_nonempty`: joint satisfiability of all standing positive-data and
  assurance-region hypotheses on Table 1.
- Disproofs of literal `(WM)` under standard Lean axioms:
  - `not_weakMonotone_FS` and `not_weakMonotone_FSNat` (Section 3 `\label{Theorem4}`, Section 4
    `\label{Theorem10}`), even when `m = s = 2`.
  - `not_weakMonotone_FB_of_gt` and `not_weakMonotone_FBNat_of_gt` (`\label{Theorem5}`,
    `\label{Theorem10}` when `s < m`, using `m = 2, s = 1`).
- Section 5 LP verification (`\eqref{eqVC}`–`\eqref{eqUC}`, `manuscript_0419.tex:696-707`):
  `arSimplex`, `satisfiesVcon_iff_not_isLeast_zero`,
  `satisfiesVcon_and_nonempty_iff_exists_pos_isLeast`, `satisfiesUcon_iff_exists_pos_isLeast`,
  and `table1PQ_eqVC_eqUC_pos`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2404_14820

section RayAndTable1Helpers

/-- Nonnegativity and nonzero property for every Table 1 DMU input vector. -/
lemma table1X_nonneg_ne : ∀ j : Fin 5, IsNonnegVec (table1X j) ∧ table1X j ≠ 0 :=
  fun j ↦ ⟨(table1X_pos j).to_isNonnegVec, (table1X_pos j).ne_zero⟩

/-- Separating-hyperplane sufficiency for membership in `strongFrontier (pps X Y P Q)`. -/
lemma mem_pps_strongFrontier_of_dual_eq {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {v : Fin m → ℝ} {u : Fin s → ℝ}
    (hMem : (x, y) ∈ pps X Y P Q) (hCone : ConeDualValid X Y P Q v u)
    (hvPos : IsPosVec v) (huPos : IsPosVec u) (hEq : v ⬝ᵥ x = u ⬝ᵥ y) :
    (x, y) ∈ strongFrontier (pps X Y P Q) := by
  refine ⟨hMem, fun ⟨x', y'⟩ hx' hy' hNe hx'T ↦ ?_⟩
  have hLe := coneDualValid_pps_le hCone hx'T
  have hvLe : v ⬝ᵥ x' ≤ v ⬝ᵥ x :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx' i) (hvPos i).le
  have huLe : u ⬝ᵥ y ≤ u ⬝ᵥ y' :=
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hy' r) (huPos r).le
  rcases hNe with hNex | hNey
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀, x' i₀ < x i₀ := by
      by_contra hAll; push Not at hAll
      exact hNex (funext fun i ↦ le_antisymm (hx' i) (hAll i))
    have hvLt : v ⬝ᵥ x' < v ⬝ᵥ x :=
      Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hx' i) (hvPos i).le)
        ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hi₀ (hvPos i₀)⟩
    linarith
  · obtain ⟨r₀, hr₀⟩ : ∃ r₀, y r₀ < y' r₀ := by
      by_contra hAll; push Not at hAll
      exact hNey (funext fun r ↦ le_antisymm (hAll r) (hy' r))
    have huLt : u ⬝ᵥ y < u ⬝ᵥ y' :=
      Finset.sum_lt_sum (fun r _ ↦ mul_le_mul_of_nonneg_left (hy' r) (huPos r).le)
        ⟨r₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hr₀ (huPos r₀)⟩
    linarith

/-- Dual upper bound on `rayMaxIn` from any `ConeDualValid` pair `(v, u)` with `v i = 1`. -/
lemma rayMaxIn_le_of_dual {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxT : (x, y) ∈ pps X Y P Q)
    (hy : IsNonnegVec y) (hyNe : y ≠ 0) {i : Fin m} (hxi : 0 < x i)
    {v : Fin m → ℝ} {u : Fin s → ℝ} (hCone : ConeDualValid X Y P Q v u) (hvi : v i = 1)
    {bound : ℝ} (hBound : (v ⬝ᵥ x - u ⬝ᵥ y) / x i ≤ bound) :
    rayMaxIn X Y P Q x y i ≤ bound := by
  obtain ⟨_, hSF, _⟩ := rayMaxIn_attained_and_mem_strongFrontier hX hV hVne hU hxT hy hyNe hxi
  have hLe := coneDualValid_pps_le hCone hSF.1
  have hDot : v ⬝ᵥ (x - (rayMaxIn X Y P Q x y i * x i) • Pi.single i 1) =
      v ⬝ᵥ x - rayMaxIn X Y P Q x y i * x i := by
    classical
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
    congr 1
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp [hvi]
  rw [hDot] at hLe
  exact ((le_div_iff₀ hxi).mpr (by linarith)).trans hBound

/-- Dual upper bound on `rayMaxOut` from any `ConeDualValid` pair `(v, u)` with `u r = 1`. -/
lemma rayMaxOut_le_of_dual {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxT : (x, y) ∈ pps X Y P Q)
    (hy : IsNonnegVec y) {r : Fin s} (hyr : 0 < y r)
    {v : Fin m → ℝ} {u : Fin s → ℝ} (hCone : ConeDualValid X Y P Q v u) (hur : u r = 1)
    {bound : ℝ} (hBound : (v ⬝ᵥ x - u ⬝ᵥ y) / y r ≤ bound) :
    rayMaxOut X Y P Q x y r ≤ bound := by
  obtain ⟨_, hSF, _⟩ := rayMaxOut_attained_and_mem_strongFrontier hX hV hVne hU hxT hy hyr
  have hLe := coneDualValid_pps_le hCone hSF.1
  have hDot : u ⬝ᵥ (y + (rayMaxOut X Y P Q x y r * y r) • Pi.single r 1) =
      u ⬝ᵥ y + rayMaxOut X Y P Q x y r * y r := by
    classical
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
    congr 1
    rw [Finset.sum_eq_single r (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ r) h)]
    simp [hur]
  rw [hDot] at hLe
  exact ((le_div_iff₀ hyr).mpr (by linarith)).trans hBound

/-- Primal lower bound on `rayMaxIn` from an explicit PPS point along input ray `i`. -/
lemma le_rayMaxIn_of_mem {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxT : (x, y) ∈ pps X Y P Q)
    (hy : IsNonnegVec y) (hyNe : y ≠ 0) {i : Fin m} (hxi : 0 < x i) {c : ℝ}
    (hcMem : (x - (c * x i) • Pi.single i 1, y) ∈ pps X Y P Q) :
    c ≤ rayMaxIn X Y P Q x y i :=
  (rayMaxIn_attained_and_mem_strongFrontier hX hV hVne hU hxT hy hyNe hxi).2.2 c hcMem

/-- Primal lower bound on `rayMaxOut` from an explicit PPS point along output ray `r`. -/
lemma le_rayMaxOut_of_mem {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxT : (x, y) ∈ pps X Y P Q)
    (hy : IsNonnegVec y) {r : Fin s} (hyr : 0 < y r) {c : ℝ}
    (hcMem : (x, y + (c * y r) • Pi.single r 1) ∈ pps X Y P Q) :
    c ≤ rayMaxOut X Y P Q x y r :=
  (rayMaxOut_attained_and_mem_strongFrontier hX hV hVne hU hxT hy hyr).2.2 c hcMem

/-- Explicit PPS membership certificate for Table 1 generated solely from DMUs `C`, `E`, and
trade-offs `(a0, a1)` and `(b0, b1)`. -/
lemma mem_table1_pps_of_CE {lamC lamE a0 a1 b0 b1 : ℝ}
    (hC : 0 ≤ lamC) (hE : 0 ≤ lamE)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    {x0 x1 y0 y1 : ℝ}
    (hx0 : 8 * lamC + 2 * lamE - (a0 - 2 * a1) ≤ x0)
    (hx1 : lamC + 4 * lamE - (-a0 + a1) ≤ x1)
    (hy0 : y0 ≤ 6 * lamC + lamE + (b0 - 2 * b1))
    (hy1 : y1 ≤ 2 * lamC + 4 * lamE + (-b0 + b1)) :
    (![x0, x1], ![y0, y1]) ∈ pps table1X table1Y table1PQ table1PQ := by
  refine ⟨![0, 0, lamC, 0, lamE], ![a0, a1], ![b0, b1],
    fun j ↦ by fin_cases j <;> simp [hC, hE],
    fun a ↦ by fin_cases a <;> simp [ha0, ha1],
    fun b ↦ by fin_cases b <;> simp [hb0, hb1], fun i ↦ ?_, fun r ↦ ?_⟩
  · fin_cases i <;>
      simp [table1X_def, table1PQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        Fin.sum_univ_two] <;> linarith
  · fin_cases r <;>
      simp [table1Y_def, table1PQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        Fin.sum_univ_two] <;> linarith

/-- Certificate for `ConeDualValid` on Table 1: only `DMU_C` and `DMU_E` inequalities need
explicit verification because `A`, `B`, `D` follow automatically under `table1PQ`. -/
lemma coneDualValid_table1 {v0 v1 u0 u1 : ℝ}
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1)
    (hvLo : v0 ≤ v1) (hvHi : v1 ≤ 2 * v0)
    (huLo : u0 ≤ u1) (huHi : u1 ≤ 2 * u0)
    (hC : 6 * u0 + 2 * u1 ≤ 8 * v0 + v1)
    (hE : u0 + 4 * u1 ≤ 2 * v0 + 4 * v1) :
    ConeDualValid table1X table1Y table1PQ table1PQ ![v0, v1] ![u0, u1] := by
  refine ⟨fun i ↦ by fin_cases i <;> simp [hv0, hv1],
    fun r ↦ by fin_cases r <;> simp [hu0, hu1], fun j ↦ ?_, fun a ↦ ?_, fun b ↦ ?_⟩
  · fin_cases j <;>
      simp [table1X_def, table1Y_def, dotProduct, Fin.sum_univ_two] <;> linarith
  · fin_cases a <;>
      simp [table1PQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  · fin_cases b <;>
      simp [table1PQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith

/-- Exact evaluation of `DMinus` on Table 1 from two primal ray-membership witnesses and one
dual certificate. -/
lemma table1_DMinus_eq_of_witnesses {x y : Fin 2 → ℝ}
    (hx : IsPosVec x) (hy : IsPosVec y) (hxyT : (x, y) ∈ pps table1X table1Y table1PQ table1PQ)
    (dM : ℝ)
    (hm0 : (x - (dM * x 0) • Pi.single 0 1, y) ∈ pps table1X table1Y table1PQ table1PQ)
    (hm1 : (x - (dM * x 1) • Pi.single 1 1, y) ∈ pps table1X table1Y table1PQ table1PQ)
    {i₀ : Fin 2} {v u : Fin 2 → ℝ} (hCone : ConeDualValid table1X table1Y table1PQ table1PQ v u)
    (hvi : v i₀ = 1) (hBound : (v ⬝ᵥ x - u ⬝ᵥ y) / x i₀ ≤ dM) :
    DMinus table1X table1Y table1PQ table1PQ x y = dM := by
  have h3 := (lemma3_of_nonneg table1X_nonneg_ne table1PQ_satisfiesVcon
    table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon ⟨hxyT, hx, hy⟩).1.2
  rw [h3]
  refine le_antisymm ?_ ?_
  · exact (Finset.inf'_le (rayMaxIn table1X table1Y table1PQ table1PQ x y)
      (Finset.mem_univ i₀)).trans (rayMaxIn_le_of_dual table1X_nonneg_ne
      table1PQ_satisfiesVcon table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon
      hxyT hy.to_isNonnegVec hy.ne_zero (hx i₀) hCone hvi hBound)
  · rw [Finset.le_inf'_iff]
    intro i _
    fin_cases i
    · exact le_rayMaxIn_of_mem table1X_nonneg_ne table1PQ_satisfiesVcon
        table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon hxyT hy.to_isNonnegVec hy.ne_zero
        (hx 0) hm0
    · exact le_rayMaxIn_of_mem table1X_nonneg_ne table1PQ_satisfiesVcon
        table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon hxyT hy.to_isNonnegVec hy.ne_zero
        (hx 1) hm1

/-- Exact evaluation of `DPlus` on Table 1 from two primal ray-membership witnesses and one
dual certificate. -/
lemma table1_DPlus_eq_of_witnesses {x y : Fin 2 → ℝ}
    (hx : IsPosVec x) (hy : IsPosVec y) (hxyT : (x, y) ∈ pps table1X table1Y table1PQ table1PQ)
    (dP : ℝ)
    (hp0 : (x, y + (dP * y 0) • Pi.single 0 1) ∈ pps table1X table1Y table1PQ table1PQ)
    (hp1 : (x, y + (dP * y 1) • Pi.single 1 1) ∈ pps table1X table1Y table1PQ table1PQ)
    {r₀ : Fin 2} {v u : Fin 2 → ℝ} (hCone : ConeDualValid table1X table1Y table1PQ table1PQ v u)
    (hur : u r₀ = 1) (hBound : (v ⬝ᵥ x - u ⬝ᵥ y) / y r₀ ≤ dP) :
    DPlus table1X table1Y table1PQ table1PQ x y = dP := by
  have h3 := (lemma3_of_nonneg table1X_nonneg_ne table1PQ_satisfiesVcon
    table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon ⟨hxyT, hx, hy⟩).2.2
  rw [h3]
  refine le_antisymm ?_ ?_
  · exact (Finset.inf'_le (rayMaxOut table1X table1Y table1PQ table1PQ x y)
      (Finset.mem_univ r₀)).trans (rayMaxOut_le_of_dual table1X_nonneg_ne
      table1PQ_satisfiesVcon table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon
      hxyT hy.to_isNonnegVec (hy r₀) hCone hur hBound)
  · rw [Finset.le_inf'_iff]
    intro r _
    fin_cases r
    · exact le_rayMaxOut_of_mem table1X_nonneg_ne table1PQ_satisfiesVcon
        table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon hxyT hy.to_isNonnegVec (hy 0) hp0
    · exact le_rayMaxOut_of_mem table1X_nonneg_ne table1PQ_satisfiesVcon
        table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon hxyT hy.to_isNonnegVec (hy 1) hp1

end RayAndTable1Helpers

section NonVacuityAndWeakMonotonicityRefutations

/-- **Standing-hypothesis non-vacuity**: the Table 1 DEA-AR dataset and `table1PQ` jointly
inhabit all standing positive-data, `\eqref{Vcon}`, `VconNonempty`, `\eqref{Ucon}`, and
`posDomain` assumptions. -/
theorem standing_hypotheses_nonempty :
    ∃ (n m s p q : ℕ) (_ : NeZero n) (_ : NeZero m) (_ : NeZero s)
      (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
      (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
      (x : Fin m → ℝ) (y : Fin s → ℝ),
      (∀ j, IsPosVec (X j) ∧ IsPosVec (Y j)) ∧
      SatisfiesVcon P ∧ SatisfiesVconNonempty P ∧ SatisfiesUcon Q ∧
      (x, y) ∈ posDomain X Y P Q :=
  ⟨5, 2, 2, 2, 2, inferInstance, inferInstance, inferInstance,
    table1X, table1Y, table1PQ, table1PQ, table1X 0, table1Y 0,
    fun j ↦ ⟨table1X_pos j, table1Y_pos j⟩,
    table1PQ_satisfiesVcon, table1PQ_satisfiesVconNonempty, table1PQ_satisfiesUcon,
    ⟨dmu_mem_pps table1X table1Y table1PQ table1PQ 0, table1X_pos 0, table1Y_pos 0⟩⟩

private lemma wm_ce_input_witnesses {s q : ℕ}
    (Y : Fin 1 → Fin s → ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    {y : Fin s → ℝ} (hyEq : y = fun _ ↦ 1 / 10) (hY1 : ∀ r, Y 0 r = 1) :
    let X : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let x : Fin 2 → ℝ := ![10, 8]
    let x' : Fin 2 → ℝ := ![10, 10]
    (x, y) ∈ pps X Y table1PQ Q ∧ (x', y) ∈ pps X Y table1PQ Q ∧
      (x - ((257 / 160 : ℝ) * x 0) • Pi.single 0 1, y) ∈ pps X Y table1PQ Q ∧
      (x - ((257 / 160 : ℝ) * x 1) • Pi.single 1 1, y) ∈ pps X Y table1PQ Q ∧
      (∀ r : Fin s, (x, y + ((257 / 3 : ℝ) * y r) • Pi.single r 1) ∈ pps X Y table1PQ Q) := by
  intro X x x'
  refine ⟨?_, ?_, ?_, ?_, fun r₀ ↦ ?_⟩
  · refine ⟨![1 / 10], 0, 0, fun j ↦ by fin_cases j; norm_num,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun i ↦ ?_, fun r ↦ ?_⟩
    · fin_cases i <;> norm_num [X, x]
    · simp [hY1 r, hyEq]
  · refine ⟨![1 / 10], 0, 0, fun j ↦ by fin_cases j; norm_num,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun i ↦ ?_, fun r ↦ ?_⟩
    · fin_cases i <;> norm_num [X, x']
    · simp [hY1 r, hyEq]
  · refine ⟨![1 / 10], ![493 / 80, 0], 0, fun j ↦ by fin_cases j; norm_num,
      fun a ↦ by fin_cases a <;> norm_num, fun _ ↦ le_rfl, fun i ↦ ?_, fun r ↦ ?_⟩
    · fin_cases i <;>
        norm_num [X, x, table1PQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [hY1 r, hyEq]
  · refine ⟨![1 / 10], ![0, 99 / 20], 0, fun j ↦ by fin_cases j; norm_num,
      fun a ↦ by fin_cases a <;> norm_num, fun _ ↦ le_rfl, fun i ↦ ?_, fun r ↦ ?_⟩
    · fin_cases i <;>
        norm_num [X, x, table1PQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [hY1 r, hyEq]
  · refine ⟨![26 / 3], ![0, 2 / 3], 0, fun j ↦ by fin_cases j; norm_num,
      fun a ↦ by fin_cases a <;> norm_num, fun _ ↦ le_rfl, fun i ↦ ?_, fun r ↦ ?_⟩
    · fin_cases i <;>
        norm_num [X, x, table1PQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · classical
      simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, hY1 r, hyEq,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Matrix.mulVec_zero,
        Pi.zero_apply, add_zero, mul_ite, mul_one, mul_zero]
      split_ifs <;> norm_num

private lemma wm_ce_common_bounds {s q : ℕ} [NeZero s]
    (Y : Fin 1 → Fin s → ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (hU : SatisfiesUcon Q) (hY1 : ∀ r, Y 0 r = 1) {y : Fin s → ℝ} (hyEq : y = fun _ ↦ 1 / 10) :
    let X : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let x : Fin 2 → ℝ := ![10, 8]
    let x' : Fin 2 → ℝ := ![10, 10]
    (∀ j, IsPosVec (X j) ∧ IsPosVec (Y j)) ∧
      (x, y) ∈ posDomain X Y table1PQ Q ∧
      (x', y) ∈ posDomain X Y table1PQ Q ∧
      x ≤ x' ∧
      257 / 160 ≤ DMinus X Y table1PQ Q x y ∧
      257 / 3 ≤ DPlus X Y table1PQ Q x y := by
  intro X x x'
  have hXYPos : ∀ j : Fin 1, IsPosVec (X j) ∧ IsPosVec (Y j) := fun j ↦ by
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact ⟨fun _ ↦ zero_lt_one, fun r ↦ by rw [hY1 r]; exact zero_lt_one⟩
  have hXnn : ∀ j : Fin 1, IsNonnegVec (X j) ∧ X j ≠ 0 :=
    fun j ↦ ⟨(hXYPos j).1.to_isNonnegVec, (hXYPos j).1.ne_zero⟩
  have hxPos : IsPosVec x := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx'Pos : IsPosVec x' := fun i ↦ by fin_cases i <;> norm_num [x']
  have hyPos : IsPosVec y := fun r ↦ by rw [hyEq]; norm_num
  obtain ⟨hxyT, hx'yT, hm0, hm1, hpAll⟩ := wm_ce_input_witnesses Y Q hyEq hY1
  have hxyDom : (x, y) ∈ posDomain X Y table1PQ Q := ⟨hxyT, hxPos, hyPos⟩
  have hx'yDom : (x', y) ∈ posDomain X Y table1PQ Q := ⟨hx'yT, hx'Pos, hyPos⟩
  have hxLe : x ≤ x' := fun i ↦ by fin_cases i <;> norm_num [x, x']
  have hDMGe : 257 / 160 ≤ DMinus X Y table1PQ Q x y := by
    have h3 := (lemma3 (hXYPos · |>.1) table1PQ_satisfiesVcon table1PQ_satisfiesVconNonempty
      hU hxyDom).1.2
    rw [h3, Finset.le_inf'_iff]
    intro i _
    fin_cases i
    · exact le_rayMaxIn_of_mem hXnn table1PQ_satisfiesVcon table1PQ_satisfiesVconNonempty
        hU hxyT hyPos.to_isNonnegVec hyPos.ne_zero (hxPos 0) hm0
    · exact le_rayMaxIn_of_mem hXnn table1PQ_satisfiesVcon table1PQ_satisfiesVconNonempty
        hU hxyT hyPos.to_isNonnegVec hyPos.ne_zero (hxPos 1) hm1
  have hDPGe : 257 / 3 ≤ DPlus X Y table1PQ Q x y := by
    have h3 := (lemma3 (hXYPos · |>.1) table1PQ_satisfiesVcon table1PQ_satisfiesVconNonempty
      hU hxyDom).2.2
    rw [h3, Finset.le_inf'_iff]
    intro r _
    exact le_rayMaxOut_of_mem hXnn table1PQ_satisfiesVcon table1PQ_satisfiesVconNonempty
      hU hxyT hyPos.to_isNonnegVec (hyPos r) (hpAll r)
  exact ⟨hXYPos, hxyDom, hx'yDom, hxLe, hDMGe, hDPGe⟩

private lemma wm_ce_FS_pair :
    let X : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let Y : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let x : Fin 2 → ℝ := ![10, 8]
    let x' : Fin 2 → ℝ := ![10, 10]
    let y : Fin 2 → ℝ := ![1 / 10, 1 / 10]
    (∀ j, IsPosVec (X j) ∧ IsPosVec (Y j)) ∧
      (x, y) ∈ posDomain X Y table1PQ table1PQ ∧
      (x', y) ∈ posDomain X Y table1PQ table1PQ ∧
      x ≤ x' ∧
      F_S X Y table1PQ table1PQ x y ≤ 63 / 320 ∧
      103 / 400 ≤ F_S X Y table1PQ table1PQ x' y := by
  intro X Y x x' y
  have hyEq : y = fun _ ↦ 1 / 10 := by ext r; fin_cases r <;> norm_num [y]
  obtain ⟨hXYPos, hxyDom, hx'yDom, hxLe, hDMGe, hDPGe⟩ :=
    wm_ce_common_bounds Y table1PQ table1PQ_satisfiesUcon (fun _ ↦ rfl) hyEq
  have hXnn : ∀ j : Fin 1, IsNonnegVec (X j) ∧ X j ≠ 0 :=
    fun j ↦ ⟨(hXYPos j).1.to_isNonnegVec, (hXYPos j).1.ne_zero⟩
  have hFSxy : F_S X Y table1PQ table1PQ x y ≤ 63 / 320 := by
    have hF := (theorem4_formula_and_indication (fun j ↦ (hXYPos j).1) table1PQ_satisfiesVcon
      table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon).2 _ hxyDom
    rw [hF.1, max_le_iff]
    have hCast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hCast2]
    constructor
    · linarith
    · have hDen : 263 / 6 ≤ 1 + DPlus X Y table1PQ table1PQ x y / 2 := by linarith
      have hInv := one_div_le_one_div_of_le (by norm_num) hDen
      linarith
  have hCone : ConeDualValid X Y table1PQ table1PQ ![1 / 2, 1] ![3 / 4, 3 / 4] := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun r ↦ by fin_cases r <;> norm_num,
      fun j ↦ by fin_cases j; norm_num [X, Y, dotProduct, Fin.sum_univ_two],
      fun a ↦ by fin_cases a <;>
        norm_num [table1PQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      fun b ↦ by fin_cases b <;>
        norm_num [table1PQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hDM'Le : DMinus X Y table1PQ table1PQ x' y ≤ 297 / 200 := by
    have h3 := (lemma3 (hXYPos · |>.1) table1PQ_satisfiesVcon table1PQ_satisfiesVconNonempty
      table1PQ_satisfiesUcon hx'yDom).1.2
    rw [h3]
    refine (Finset.inf'_le (rayMaxIn X Y table1PQ table1PQ x' y) (Finset.mem_univ 1)).trans ?_
    refine rayMaxIn_le_of_dual hXnn table1PQ_satisfiesVcon table1PQ_satisfiesVconNonempty
      table1PQ_satisfiesUcon hx'yDom.1 hx'yDom.2.2.to_isNonnegVec hx'yDom.2.2.ne_zero
      (hx'yDom.2.1 1) hCone rfl ?_
    norm_num [x', y, dotProduct, Fin.sum_univ_two]
  have hFSx'y : 103 / 400 ≤ F_S X Y table1PQ table1PQ x' y := by
    have hF := (theorem4_formula_and_indication (fun j ↦ (hXYPos j).1) table1PQ_satisfiesVcon
      table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon).2 _ hx'yDom
    rw [hF.1]
    refine le_trans ?_ (le_max_left _ _)
    simp only [Nat.cast_ofNat]
    linarith
  exact ⟨hXYPos, hxyDom, hx'yDom, hxLe, hFSxy, hFSx'y⟩

/-- Disproof of literal `(WM)` for `F_S` (`\label{Theorem4}`,
`manuscript_0419.tex:480`): even when `m = s = 2` under all standing positive-data and
assurance-region hypotheses, `F_S` fails weak monotonicity `(WM)` on `posDomain`. -/
theorem not_weakMonotone_FS :
    ∃ (n m s p q : ℕ) (_ : NeZero n) (_ : NeZero m) (_ : NeZero s)
      (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
      (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ),
      (∀ j, IsPosVec (X j) ∧ IsPosVec (Y j)) ∧
      SatisfiesVcon P ∧ SatisfiesVconNonempty P ∧ SatisfiesUcon Q ∧
      m ≤ s ∧ ¬ IsWeaklyMonotoneOn (posDomain X Y P Q) (F_S X Y P Q) := by
  obtain ⟨hXYPos, hxyDom, hx'yDom, hxLe, hFSxy, hFSx'y⟩ := wm_ce_FS_pair
  refine ⟨1, 2, 2, 2, 2, inferInstance, inferInstance, inferInstance,
    (fun _ _ ↦ 1), (fun _ _ ↦ 1), table1PQ, table1PQ, hXYPos,
    table1PQ_satisfiesVcon, table1PQ_satisfiesVconNonempty, table1PQ_satisfiesUcon,
    le_rfl, fun hWM ↦ ?_⟩
  have hLe := hWM _ hxyDom _ hx'yDom hxLe le_rfl
  linarith

/-- Disproof of literal `(WM)` for `F_S^♮` (`\label{Theorem10}`,
`manuscript_0419.tex:635-637`): even when `m = s = 2` under all standing hypotheses,
`F_S^♮` fails weak monotonicity `(WM)` on `nonnegNzDomain`. -/
theorem not_weakMonotone_FSNat :
    ∃ (n m s p q : ℕ) (_ : NeZero n) (_ : NeZero m) (_ : NeZero s)
      (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
      (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ),
      (∀ j, IsPosVec (X j) ∧ IsPosVec (Y j)) ∧
      SatisfiesVcon P ∧ SatisfiesVconNonempty P ∧ SatisfiesUcon Q ∧
      m ≤ s ∧ ¬ IsWeaklyMonotoneOn (nonnegNzDomain X Y P Q) (F_SNat X Y P Q) := by
  obtain ⟨hXYPos, hxyDom, hx'yDom, hxLe, hFSxy, hFSx'y⟩ := wm_ce_FS_pair
  refine ⟨1, 2, 2, 2, 2, inferInstance, inferInstance, inferInstance,
    (fun _ _ ↦ 1), (fun _ _ ↦ 1), table1PQ, table1PQ, hXYPos,
    table1PQ_satisfiesVcon, table1PQ_satisfiesVconNonempty, table1PQ_satisfiesUcon,
    le_rfl, fun hWM ↦ ?_⟩
  have hLe := hWM _ (posDomain_subset_nonnegNzDomain _ _ _ _ hxyDom)
    _ (posDomain_subset_nonnegNzDomain _ _ _ _ hx'yDom) hxLe le_rfl
  rw [← F_S_eq_F_SNat_of_pos _ _ _ _ hxyDom.2.1 hxyDom.2.2,
    ← F_S_eq_F_SNat_of_pos _ _ _ _ hx'yDom.2.1 hx'yDom.2.2] at hLe
  linarith

private lemma negOneQ_satisfiesUcon : SatisfiesUcon (Matrix.of ![![(-1 : ℝ)]]) := by
  refine ⟨⟨![1], fun r ↦ by fin_cases r; norm_num, fun b ↦ ?_, fun h ↦ by
      have := congrFun h 0; norm_num at this⟩,
    fun u hu _ hne r ↦ ?_⟩
  · fin_cases b; norm_num [Matrix.mulVec, dotProduct]
  · have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    exact lt_of_le_of_ne (hu 0) fun h0 ↦ hne (funext fun r' ↦ by
      have : r' = 0 := Subsingleton.elim r' 0; subst this; exact h0.symm)

private lemma wm_ce_FB_pair :
    let X : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let Y : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![-1]]
    let x : Fin 2 → ℝ := ![10, 8]
    let x' : Fin 2 → ℝ := ![10, 10]
    let y : Fin 1 → ℝ := ![1 / 10]
    (∀ j, IsPosVec (X j) ∧ IsPosVec (Y j)) ∧
      (x, y) ∈ posDomain X Y table1PQ Q ∧
      (x', y) ∈ posDomain X Y table1PQ Q ∧
      x ≤ x' ∧
      F_B X Y table1PQ Q x y ≤ 63 / 320 ∧
      103 / 400 ≤ F_B X Y table1PQ Q x' y := by
  intro X Y Q x x' y
  have hU : SatisfiesUcon Q := negOneQ_satisfiesUcon
  have hyEq : y = fun _ ↦ 1 / 10 := by ext r; fin_cases r; norm_num [y]
  obtain ⟨hXYPos, hxyDom, hx'yDom, hxLe, hDMGe, hDPGe⟩ :=
    wm_ce_common_bounds Y Q hU (fun _ ↦ rfl) hyEq
  have hXnn : ∀ j : Fin 1, IsNonnegVec (X j) ∧ X j ≠ 0 :=
    fun j ↦ ⟨(hXYPos j).1.to_isNonnegVec, (hXYPos j).1.ne_zero⟩
  have hFBxy : F_B X Y table1PQ Q x y ≤ 63 / 320 := by
    have hF := (theorem5_formula_and_indication (fun j ↦ (hXYPos j).1) table1PQ_satisfiesVcon
      table1PQ_satisfiesVconNonempty hU).2 _ hxyDom
    rw [hF.1, max_le_iff]
    constructor
    · simp only [Nat.cast_ofNat]; linarith
    · have hDenPos : 0 < 1 + DPlus X Y table1PQ Q x y := by linarith
      have hEq : 1 - DPlus X Y table1PQ Q x y / ((1 : ℕ) * (1 + DPlus X Y table1PQ Q x y)) =
          1 / (1 + DPlus X Y table1PQ Q x y) := by
        simp only [Nat.cast_one, one_mul]
        field_simp [hDenPos.ne']; ring
      rw [hEq]
      have hDen : 260 / 3 ≤ 1 + DPlus X Y table1PQ Q x y := by linarith
      have hInv := one_div_le_one_div_of_le (by norm_num) hDen
      linarith
  have hCone : ConeDualValid X Y table1PQ Q ![1 / 2, 1] ![3 / 2] := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun r ↦ by fin_cases r; norm_num,
      fun j ↦ by fin_cases j; norm_num [X, Y, dotProduct, Fin.sum_univ_two],
      fun a ↦ by fin_cases a <;>
        norm_num [table1PQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      fun b ↦ by fin_cases b; norm_num [Q, Matrix.mulVec, dotProduct]⟩
  have hDM'Le : DMinus X Y table1PQ Q x' y ≤ 297 / 200 := by
    have h3 := (lemma3 (hXYPos · |>.1) table1PQ_satisfiesVcon table1PQ_satisfiesVconNonempty
      hU hx'yDom).1.2
    rw [h3]
    refine (Finset.inf'_le (rayMaxIn X Y table1PQ Q x' y) (Finset.mem_univ 1)).trans ?_
    refine rayMaxIn_le_of_dual hXnn table1PQ_satisfiesVcon table1PQ_satisfiesVconNonempty
      hU hx'yDom.1 hx'yDom.2.2.to_isNonnegVec hx'yDom.2.2.ne_zero (hx'yDom.2.1 1) hCone rfl ?_
    norm_num [x', y, dotProduct, Fin.sum_univ_two]
  have hFBx'y : 103 / 400 ≤ F_B X Y table1PQ Q x' y := by
    have hF := (theorem5_formula_and_indication (fun j ↦ (hXYPos j).1) table1PQ_satisfiesVcon
      table1PQ_satisfiesVconNonempty hU).2 _ hx'yDom
    rw [hF.1]
    refine le_trans ?_ (le_max_left _ _)
    simp only [Nat.cast_ofNat]
    linarith
  exact ⟨hXYPos, hxyDom, hx'yDom, hxLe, hFBxy, hFBx'y⟩

/-- Disproof of literal `(WM)` for `F_B` when `m > s` (`\label{Theorem5}`,
`manuscript_0419.tex:500`): for `m = 2 > 1 = s` under all standing positive-data and
assurance-region hypotheses, `F_B` fails weak monotonicity `(WM)` on `posDomain`. -/
theorem not_weakMonotone_FB_of_gt :
    ∃ (n m s p q : ℕ) (_ : NeZero n) (_ : NeZero m) (_ : NeZero s)
      (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
      (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ),
      (∀ j, IsPosVec (X j) ∧ IsPosVec (Y j)) ∧
      SatisfiesVcon P ∧ SatisfiesVconNonempty P ∧ SatisfiesUcon Q ∧
      s < m ∧ ¬ IsWeaklyMonotoneOn (posDomain X Y P Q) (F_B X Y P Q) := by
  obtain ⟨hXYPos, hxyDom, hx'yDom, hxLe, hFBxy, hFBx'y⟩ := wm_ce_FB_pair
  refine ⟨1, 2, 1, 2, 1, inferInstance, inferInstance, inferInstance,
    (fun _ _ ↦ 1), (fun _ _ ↦ 1), table1PQ, Matrix.of ![![-1]], hXYPos,
    table1PQ_satisfiesVcon, table1PQ_satisfiesVconNonempty, negOneQ_satisfiesUcon,
    Nat.one_lt_two, fun hWM ↦ ?_⟩
  have hLe := hWM _ hxyDom _ hx'yDom hxLe le_rfl
  linarith

/-- Disproof of literal `(WM)` for `F_B^♮` when `m > s` (`\label{Theorem10}`,
`manuscript_0419.tex:635-637`): for `m = 2 > 1 = s` under all standing hypotheses,
`F_B^♮` fails weak monotonicity `(WM)` on `nonnegNzDomain`. -/
theorem not_weakMonotone_FBNat_of_gt :
    ∃ (n m s p q : ℕ) (_ : NeZero n) (_ : NeZero m) (_ : NeZero s)
      (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
      (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ),
      (∀ j, IsPosVec (X j) ∧ IsPosVec (Y j)) ∧
      SatisfiesVcon P ∧ SatisfiesVconNonempty P ∧ SatisfiesUcon Q ∧
      s < m ∧ ¬ IsWeaklyMonotoneOn (nonnegNzDomain X Y P Q) (F_BNat X Y P Q) := by
  obtain ⟨hXYPos, hxyDom, hx'yDom, hxLe, hFBxy, hFBx'y⟩ := wm_ce_FB_pair
  refine ⟨1, 2, 1, 2, 1, inferInstance, inferInstance, inferInstance,
    (fun _ _ ↦ 1), (fun _ _ ↦ 1), table1PQ, Matrix.of ![![-1]], hXYPos,
    table1PQ_satisfiesVcon, table1PQ_satisfiesVconNonempty, negOneQ_satisfiesUcon,
    Nat.one_lt_two, fun hWM ↦ ?_⟩
  have hLe := hWM _ (posDomain_subset_nonnegNzDomain _ _ _ _ hxyDom)
    _ (posDomain_subset_nonnegNzDomain _ _ _ _ hx'yDom) hxLe le_rfl
  rw [← F_B_eq_F_BNat_of_pos _ _ _ _ hxyDom.2.1 hxyDom.2.2,
    ← F_B_eq_F_BNat_of_pos _ _ _ _ hx'yDom.2.1 hx'yDom.2.2] at hLe
  linarith

end NonVacuityAndWeakMonotonicityRefutations

section Section5ARVerification

/-- Simplex-normalized dual assurance-region cone (`\eqref{eqVC}` and `\eqref{eqUC}`,
`manuscript_0419.tex:697-700`): `{v ≥ 0 | ∑ v_i = 1 ∧ Pᵀ *ᵥ v ≤ 0}`. -/
@[expose] def arSimplex {m p : ℕ} (P : Matrix (Fin m) (Fin p) ℝ) : Set (Fin m → ℝ) :=
  {v | IsNonnegVec v ∧ ∑ i : Fin m, v i = 1 ∧ ∀ a, (Pᵀ *ᵥ v) a ≤ 0}

lemma arSimplex_def {m p : ℕ} (P : Matrix (Fin m) (Fin p) ℝ) :
    arSimplex P = {v | IsNonnegVec v ∧ ∑ i : Fin m, v i = 1 ∧ ∀ a, (Pᵀ *ᵥ v) a ≤ 0} := rfl

@[simp]
lemma mem_arSimplex_iff {m p : ℕ} {P : Matrix (Fin m) (Fin p) ℝ} {v : Fin m → ℝ} :
    v ∈ arSimplex P ↔ IsNonnegVec v ∧ ∑ i : Fin m, v i = 1 ∧ ∀ a, (Pᵀ *ᵥ v) a ≤ 0 := .rfl

private lemma isCompact_arSimplex {m p : ℕ} (P : Matrix (Fin m) (Fin p) ℝ) :
    IsCompact (arSimplex P) := by
  have hBox : IsCompact (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hClosed : IsClosed (arSimplex P) := by
    have hS : arSimplex P =
        (⋂ i : Fin m, {v : Fin m → ℝ | 0 ≤ v i}) ∩
        {v : Fin m → ℝ | ∑ i : Fin m, v i = 1} ∩
        (⋂ a : Fin p, {v : Fin m → ℝ | (Pᵀ *ᵥ v) a ≤ 0}) := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, mem_arSimplex_iff,
        isNonnegVec_iff]
      tauto
    rw [hS]
    refine ((isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)).inter
      (isClosed_iInter fun a ↦ isClosed_le ?_ continuous_const)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  refine hBox.of_isClosed_subset hClosed fun v hv i _ ↦ ?_
  have hSum : v i ≤ ∑ k : Fin m, v k :=
    Finset.single_le_sum (fun k _ ↦ hv.1 k) (Finset.mem_univ i)
  exact ⟨hv.1 i, hSum.trans_eq hv.2.1⟩

/-- **Section 5 LP verification for `\eqref{Vcon}`** (`\eqref{eqVC}`,
`manuscript_0419.tex:697, 703`): `P` satisfies literal `SatisfiesVcon` iff for every coordinate `i`,
`0` is not the minimum value of the LP `\eqref{eqVC}`. -/
theorem satisfiesVcon_iff_not_isLeast_zero {m p : ℕ} (P : Matrix (Fin m) (Fin p) ℝ) :
    SatisfiesVcon P ↔ ∀ i : Fin m, ¬ IsLeast {val : ℝ | ∃ v ∈ arSimplex P, v i = val} 0 := by
  constructor
  · intro hV i ⟨⟨v, hv, hvi0⟩, _⟩
    have hvNe : v ≠ 0 := fun h0 ↦ by
      have := hv.2.1
      simp [h0] at this
    rcases hV v hv.1 hv.2.2 with hPos | h0
    · exact (hPos i).ne' hvi0
    · exact hvNe h0
  · intro hNo v hv hvP
    by_cases hv0 : v = 0
    · exact Or.inr hv0
    · left
      have hPosSum : 0 < ∑ i : Fin m, v i := by
        obtain ⟨i₀, hi₀⟩ : ∃ i₀, 0 < v i₀ := by
          by_contra hAll; push Not at hAll
          exact hv0 (funext fun i ↦ le_antisymm (hAll i) (hv i))
        exact Finset.sum_pos' (fun i _ ↦ hv i) ⟨i₀, Finset.mem_univ _, hi₀⟩
      let w : Fin m → ℝ := (1 / ∑ k : Fin m, v k) • v
      have hwMem : w ∈ arSimplex P := by
        refine ⟨fun i ↦ mul_nonneg (div_nonneg zero_le_one hPosSum.le) (hv i), ?_, fun a ↦ ?_⟩
        · simp only [w, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, one_div,
            inv_mul_cancel₀ hPosSum.ne']
        · rw [Matrix.mulVec_smul]
          exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hPosSum.le) (hvP a)
      intro i
      by_contra hLe0
      have hvi0 : v i = 0 := le_antisymm (not_lt.mp hLe0) (hv i)
      have hwi0 : w i = 0 := by simp [w, hvi0]
      refine hNo i ⟨⟨w, hwMem, hwi0⟩, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact hu.1 i

/-- **Section 5 LP verification for repaired `\eqref{Vcon}` + `VconNonempty`**:
`P` satisfies `SatisfiesVcon P ∧ SatisfiesVconNonempty P` iff every LP `\eqref{eqVC}` attains a
strictly positive minimum value. -/
theorem satisfiesVcon_and_nonempty_iff_exists_pos_isLeast {m p : ℕ} [NeZero m]
    (P : Matrix (Fin m) (Fin p) ℝ) :
    (SatisfiesVcon P ∧ SatisfiesVconNonempty P) ↔
      ∀ i : Fin m, ∃ val > 0, IsLeast {val : ℝ | ∃ v ∈ arSimplex P, v i = val} val := by
  constructor
  · rintro ⟨hV, ⟨v₀, hv₀, hv₀P, hv₀Ne⟩⟩ i
    have hPosSum : 0 < ∑ k : Fin m, v₀ k := by
      obtain ⟨k₀, hk₀⟩ : ∃ k₀, 0 < v₀ k₀ := by
        by_contra hAll; push Not at hAll
        exact hv₀Ne (funext fun k ↦ le_antisymm (hAll k) (hv₀ k))
      exact Finset.sum_pos' (fun k _ ↦ hv₀ k) ⟨k₀, Finset.mem_univ _, hk₀⟩
    let w₀ : Fin m → ℝ := (1 / ∑ k : Fin m, v₀ k) • v₀
    have hw₀ : w₀ ∈ arSimplex P := by
      refine ⟨fun k ↦ mul_nonneg (div_nonneg zero_le_one hPosSum.le) (hv₀ k), ?_, fun a ↦ ?_⟩
      · simp only [w₀, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, one_div,
          inv_mul_cancel₀ hPosSum.ne']
      · rw [Matrix.mulVec_smul]
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hPosSum.le) (hv₀P a)
    obtain ⟨vStar, hvStarMem, hvStarMin⟩ := (isCompact_arSimplex P).exists_isMinOn ⟨w₀, hw₀⟩
      (continuous_apply i).continuousOn
    have hvStarNe : vStar ≠ 0 := fun h0 ↦ by
      have := hvStarMem.2.1; simp [h0] at this
    have hvStarPos : 0 < vStar i := by
      rcases hV vStar hvStarMem.1 hvStarMem.2.2 with hPos | h0
      · exact hPos i
      · exact absurd h0 hvStarNe
    refine ⟨vStar i, hvStarPos, ⟨vStar, hvStarMem, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hvStarMin hu
  · intro hAll
    have hV : SatisfiesVcon P := by
      rw [satisfiesVcon_iff_not_isLeast_zero]
      intro i ⟨h0Mem, _⟩
      obtain ⟨val, hValPos, _, hLeast⟩ := hAll i
      have := hLeast h0Mem
      linarith
    obtain ⟨val, _, ⟨v, hv, _⟩, _⟩ := hAll 0
    have hvNe : v ≠ 0 := fun h0 ↦ by
      have := hv.2.1; simp [h0] at this
    exact ⟨hV, ⟨v, hv.1, hv.2.2, hvNe⟩⟩

/-- **Section 5 LP verification for `\eqref{Ucon}`** (`\eqref{eqUC}`,
`manuscript_0419.tex:699-700, 704`): `Q` satisfies `SatisfiesUcon Q` iff every LP `\eqref{eqUC}`
attains a strictly positive minimum value. -/
theorem satisfiesUcon_iff_exists_pos_isLeast {s q : ℕ} [NeZero s]
    (Q : Matrix (Fin s) (Fin q) ℝ) :
    SatisfiesUcon Q ↔
      ∀ r : Fin s, ∃ val > 0, IsLeast {val : ℝ | ∃ u ∈ arSimplex Q, u r = val} val := by
  have hEquiv : SatisfiesUcon Q ↔ SatisfiesVcon Q ∧ SatisfiesVconNonempty Q := by
    constructor
    · rintro ⟨hNe, hImp⟩
      exact ⟨fun u hu huQ ↦ by_cases (fun h0 ↦ Or.inr h0) fun hne ↦ Or.inl (hImp u hu huQ hne),
        hNe⟩
    · rintro ⟨hV, hNe⟩
      exact ⟨hNe, fun u hu huQ hne ↦ (hV u hu huQ).resolve_right hne⟩
  rw [hEquiv]
  exact satisfiesVcon_and_nonempty_iff_exists_pos_isLeast Q

/-- **Section 5 verification of `table1PQ`** (`manuscript_0419.tex:706-707`): the minimum values
of `\eqref{eqVC}` and `\eqref{eqUC}` for `table1PQ` are `1 / 3 > 0` (`i = 0`) and
`1 / 2 > 0` (`i = 1`). -/
theorem table1PQ_eqVC_eqUC_pos :
    (0 < (1 / 3 : ℝ) ∧ IsLeast {val : ℝ | ∃ v ∈ arSimplex table1PQ, v 0 = val} (1 / 3)) ∧
      (0 < (1 / 2 : ℝ) ∧ IsLeast {val : ℝ | ∃ v ∈ arSimplex table1PQ, v 1 = val} (1 / 2)) := by
  have hIneq : ∀ v ∈ arSimplex table1PQ, v 0 + v 1 = 1 ∧ v 0 ≤ v 1 ∧ v 1 ≤ 2 * v 0 := by
    intro v ⟨_, hSum, hMat⟩
    have h0 := hMat 0
    have h1 := hMat 1
    simp only [table1PQ_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    rw [Fin.sum_univ_two] at hSum
    exact ⟨hSum, by linarith, by linarith⟩
  refine ⟨⟨by norm_num, ⟨![1 / 3, 2 / 3], ⟨fun i ↦ by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_two]; norm_num, fun a ↦ by
        fin_cases a <;> norm_num [table1PQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩,
      by norm_num⟩, ?_⟩,
    ⟨by norm_num, ⟨![1 / 2, 1 / 2], ⟨fun i ↦ by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_two]; norm_num, fun a ↦ by
        fin_cases a <;> norm_num [table1PQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩,
      by norm_num⟩, ?_⟩⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hSum, _, hHi⟩ := hIneq v hv
    linarith
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hSum, hLo, _⟩ := hIneq v hv
    linarith

end Section5ARVerification

end Papers.arxiv_2404_14820
