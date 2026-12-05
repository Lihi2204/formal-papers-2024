module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Giovanni Bruccola,
   Jean-Christophe Pesquet, Krzysztof Rutkowski, "Outer Approximation Scheme for Weakly Convex
   Constrained Optimization Problems", arXiv:2409.14895, https://arxiv.org/abs/2409.14895v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2409_14895.OuterApproximation
public import Papers.arxiv_2409_14895.Reformulation

/-!
# Application: Circular Packing Problem

Formalizes the Circular Packing Problem (`Section 9.1`) and its minimum-norm reformulation via
`Reformulation`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_14895.cppContainConstr`, `Papers.arxiv_2409_14895.cppOverlapConstr`,
  `Papers.arxiv_2409_14895.cppOverlapFamily`, `Papers.arxiv_2409_14895.cppFeasible`,
  `Papers.arxiv_2409_14895.cppMaxFun`: Circular Packing Problem `(CPP)` and `(prob: packing)`
  carriers on `PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))`.
* `Papers.arxiv_2409_14895.cpp_contain_iff_sq`,
  `Papers.arxiv_2409_14895.counterexample_cpp_missing_square`,
  `Papers.arxiv_2409_14895.isMinOn_cpp_iff_mem_p0SolutionSet`: repaired squared-radius
  containment equivalence, concrete counterexample to the missing square in the source, and
  equivalence between `(CPP)` and `(prob: packing)`.
* `Papers.arxiv_2409_14895.cppMaxFun_ge_avg_norm_sq`,
  `Papers.arxiv_2409_14895.mem_p0SolutionSet_cpp_iff_exists_isMinOn_cpp2`,
  `Papers.arxiv_2409_14895.convexOn_cppMaxFun`,
  `Papers.arxiv_2409_14895.isWeaklyConvexEReal_cpp2_objConstr`,
  `Papers.arxiv_2409_14895.isWeaklyConvexEReal_cppOverlapConstr`,
  `Papers.arxiv_2409_14895.cppFourCenters`: quadratic lower bound, equivalence to `(CPP.2)`,
  weak convexity of all `(CPP.2)` constraints, and exact feasibility and objective value of the
  four-circle radius-1 configuration.

## Source correspondence

Formalizes Section 9.1 (`CopyWeakConv.tex:2214-2312`) of
`CopyWeakConv.tex` (`arXiv:2409.14895v1`):
* Circular Packing Problem , , ,
  , and four-circle configuration .

## Formalization notes

In `arXiv:2409.14895v1`, Section 9.1 (`CopyWeakConv.tex:2249` and `2294`) writes `r ≥ F(x, y)`
and `r^* = F(x^*, y^*)` where `F(x, y) = max_i (‖(x_i, y_i)‖ + r_i)^2`, omitting the square on
`r` (the true equivalence is `r^2 ≥ F(x, y)` with `r ≥ 0`, giving `(r^*)^2 = F(x^*, y^*)`).
Formalized with counterexample `counterexample_cpp_missing_square` and sharp repair
`cpp_contain_iff_sq` / `isMinOn_cpp_iff_mem_p0SolutionSet`.
-/

public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2409_14895

/-! ### Private Algebraic Helpers -/

section Helpers

private lemma convex_combo_sq_le {a b u₁ u₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u₁ + b * u₂) ^ 2 ≤ a * u₁ ^ 2 + b * u₂ ^ 2 := by
  have hdiff : a * u₁ ^ 2 + b * u₂ ^ 2 - (a * u₁ + b * u₂) ^ 2 = a * b * (u₁ - u₂) ^ 2 := by
    calc a * u₁ ^ 2 + b * u₂ ^ 2 - (a * u₁ + b * u₂) ^ 2
        = a * (a + b) * u₁ ^ 2 + b * (a + b) * u₂ ^ 2 - (a * u₁ + b * u₂) ^ 2 := by
          rw [hab, mul_one, mul_one]
      _ = a * b * (u₁ - u₂) ^ 2 := by ring
  nlinarith [mul_nonneg ha hb, sq_nonneg (u₁ - u₂)]

private lemma norm_convex_combo_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
  ring

end Helpers

/-! ### Circular Packing Problem -/

section CircularPacking

/-- Containment constraint `f_i(c, r) = ‖c i‖^2 - (r - r_i)^2` of circle `i` inside the
origin-centered disk of radius `r` in `(CPP)`. -/
def cppContainConstr {m : ℕ} (r_vec : Fin m → ℝ) (i : Fin m)
    (c : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))) (r : ℝ) : ℝ :=
  ‖c i‖ ^ 2 - (r - r_vec i) ^ 2

/-- Definitional unfolding of `cppContainConstr`. -/
theorem cppContainConstr_def {m : ℕ} (r_vec : Fin m → ℝ) (i : Fin m) :
    cppContainConstr r_vec i = fun c r ↦ ‖c i‖ ^ 2 - (r - r_vec i) ^ 2 := by rfl

/-- Pointwise evaluation of `cppContainConstr`. -/
@[simp]
theorem cppContainConstr_apply {m : ℕ} (r_vec : Fin m → ℝ) (i : Fin m)
    (c : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    cppContainConstr r_vec i c r = ‖c i‖ ^ 2 - (r - r_vec i) ^ 2 := by rfl

/-- Pairwise non-overlapping constraint `f_{i,j}(c) = -‖c i - c j‖^2 + (r_i + r_j)^2` of circles
`i` and `j` in `(CPP)`. -/
def cppOverlapConstr {m : ℕ} (r_vec : Fin m → ℝ) (i j : Fin m)
    (c : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))) : ℝ :=
  -‖c i - c j‖ ^ 2 + (r_vec i + r_vec j) ^ 2

/-- Definitional unfolding of `cppOverlapConstr`. -/
theorem cppOverlapConstr_def {m : ℕ} (r_vec : Fin m → ℝ) (i j : Fin m) :
    cppOverlapConstr r_vec i j = fun c ↦ -‖c i - c j‖ ^ 2 + (r_vec i + r_vec j) ^ 2 := by rfl

/-- Pointwise evaluation of `cppOverlapConstr`. -/
@[simp]
theorem cppOverlapConstr_apply {m : ℕ} (r_vec : Fin m → ℝ) (i j : Fin m)
    (c : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))) :
    cppOverlapConstr r_vec i j c = -‖c i - c j‖ ^ 2 + (r_vec i + r_vec j) ^ 2 := by rfl

/-- Extended-real family of non-overlapping constraints `f_{i,j}(c) ≤ 0` (`i < j`) for the
eliminated packing problem and `(CPP.2)`. -/
def cppOverlapFamily {m : ℕ} (r_vec : Fin m → ℝ) :
    {p : Fin m × Fin m // p.1 < p.2} →
      PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2)) → EReal :=
  fun p c ↦ (cppOverlapConstr r_vec p.1.1 p.1.2 c : EReal)

/-- Definitional unfolding of `cppOverlapFamily`. -/
theorem cppOverlapFamily_def {m : ℕ} (r_vec : Fin m → ℝ) :
    cppOverlapFamily r_vec = fun p c ↦ (cppOverlapConstr r_vec p.1.1 p.1.2 c : EReal) := by rfl

/-- Pointwise evaluation of `cppOverlapFamily`. -/
@[simp]
theorem cppOverlapFamily_apply {m : ℕ} (r_vec : Fin m → ℝ)
    (p : {p : Fin m × Fin m // p.1 < p.2})
    (c : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))) :
    cppOverlapFamily r_vec p c = (cppOverlapConstr r_vec p.1.1 p.1.2 c : EReal) := by rfl

/-- Feasibility for `cppOverlapFamily r_vec` is equivalent to pairwise non-overlapping of all
strict pairs `i < j`. -/
theorem mem_feasibleSet_cppOverlapFamily_iff {m : ℕ} {r_vec : Fin m → ℝ}
    {c : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))} :
    c ∈ feasibleSet (cppOverlapFamily r_vec) ↔
      ∀ i j : Fin m, i < j → cppOverlapConstr r_vec i j c ≤ 0 := by
  rw [mem_feasibleSet_iff]
  constructor
  · intro h i j hij
    have hp := h ⟨(i, j), hij⟩
    rw [cppOverlapFamily_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp
    exact hp
  · rintro h ⟨⟨i, j⟩, hij⟩
    rw [cppOverlapFamily_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact h i j hij

/-- Feasible set of the Circular Packing Problem `(CPP)`: center tuples `c` and enclosing radius
`r` satisfying containment, pairwise non-overlapping, and `r_i ≤ r`. -/
def cppFeasible {m : ℕ} (r_vec : Fin m → ℝ) :
    Set (PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2)) × ℝ) :=
  {p | (∀ i : Fin m, cppContainConstr r_vec i p.1 p.2 ≤ 0) ∧
    (∀ i j : Fin m, i < j → cppOverlapConstr r_vec i j p.1 ≤ 0) ∧
    (∀ i : Fin m, r_vec i ≤ p.2)}

/-- Definitional unfolding of `cppFeasible`. -/
theorem cppFeasible_def {m : ℕ} (r_vec : Fin m → ℝ) :
    cppFeasible r_vec =
      {p | (∀ i : Fin m, cppContainConstr r_vec i p.1 p.2 ≤ 0) ∧
        (∀ i j : Fin m, i < j → cppOverlapConstr r_vec i j p.1 ≤ 0) ∧
        (∀ i : Fin m, r_vec i ≤ p.2)} := by rfl

/-- Membership characterization of `cppFeasible`. -/
@[simp]
theorem mem_cppFeasible_iff {m : ℕ} {r_vec : Fin m → ℝ}
    {p : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2)) × ℝ} :
    p ∈ cppFeasible r_vec ↔
      (∀ i : Fin m, cppContainConstr r_vec i p.1 p.2 ≤ 0) ∧
      (∀ i j : Fin m, i < j → cppOverlapConstr r_vec i j p.1 ≤ 0) ∧
      (∀ i : Fin m, r_vec i ≤ p.2) := Iff.rfl

/-- Objective `F(c) = max_{i ∈ Fin m} (‖c i‖ + r_i)^2` of the eliminated packing problem. -/
def cppMaxFun {m : ℕ} [NeZero m] (r_vec : Fin m → ℝ)
    (c : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ (‖c i‖ + r_vec i) ^ 2)

/-- Definitional unfolding of `cppMaxFun`. -/
theorem cppMaxFun_def {m : ℕ} [NeZero m] (r_vec : Fin m → ℝ) :
    cppMaxFun r_vec =
      fun c ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ (‖c i‖ + r_vec i) ^ 2) := by
  rfl

/-- Pointwise evaluation of `cppMaxFun`. -/
@[simp]
theorem cppMaxFun_apply {m : ℕ} [NeZero m] (r_vec : Fin m → ℝ)
    (c : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))) :
    cppMaxFun r_vec c =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ (‖c i‖ + r_vec i) ^ 2) := by rfl

/-- Characterization of upper bounds on `cppMaxFun`. -/
theorem cppMaxFun_le_iff {m : ℕ} [NeZero m] {r_vec : Fin m → ℝ}
    {c : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))} {α : ℝ} :
    cppMaxFun r_vec c ≤ α ↔ ∀ i : Fin m, (‖c i‖ + r_vec i) ^ 2 ≤ α := by
  rw [cppMaxFun_apply, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, true_implies]

/-- Each circle term `(‖c i‖ + r_i)^2` is bounded above by `cppMaxFun r_vec c`. -/
theorem le_cppMaxFun {m : ℕ} [NeZero m] (r_vec : Fin m → ℝ)
    (c : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))) (i : Fin m) :
    (‖c i‖ + r_vec i) ^ 2 ≤ cppMaxFun r_vec c :=
  Finset.le_sup' (fun j : Fin m ↦ (‖c j‖ + r_vec j) ^ 2) (Finset.mem_univ i)

/-- `cppMaxFun` is everywhere nonnegative. -/
theorem cppMaxFun_nonneg {m : ℕ} [NeZero m] (r_vec : Fin m → ℝ)
    (c : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))) :
    0 ≤ cppMaxFun r_vec c :=
  le_trans (sq_nonneg _) (le_cppMaxFun r_vec c 0)

/-- Repaired containment equivalence: for nonnegative radii `r_vec`, the containment constraints
`f_i(c, r) ≤ 0` and `r_i ≤ r` hold for all `i` if and only if `0 ≤ r` and `F(c) ≤ r^2`. -/
theorem cpp_contain_iff_sq {m : ℕ} [NeZero m] {r_vec : Fin m → ℝ}
    (hr : ∀ i : Fin m, 0 ≤ r_vec i)
    (c : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    (∀ i : Fin m, cppContainConstr r_vec i c r ≤ 0 ∧ r_vec i ≤ r) ↔
      0 ≤ r ∧ cppMaxFun r_vec c ≤ r ^ 2 := by
  rw [cppMaxFun_le_iff]
  constructor
  · intro h
    refine ⟨le_trans (hr 0) (h 0).2, fun i ↦ ?_⟩
    obtain ⟨hcon, hri⟩ := h i
    rw [cppContainConstr_apply] at hcon
    have hnorm : ‖c i‖ ≤ r - r_vec i := by
      have hsq : ‖c i‖ ^ 2 ≤ (r - r_vec i) ^ 2 := by linarith
      nlinarith [norm_nonneg (c i)]
    have hsum : ‖c i‖ + r_vec i ≤ r := by linarith
    have hsum_nn : 0 ≤ ‖c i‖ + r_vec i := add_nonneg (norm_nonneg _) (hr i)
    nlinarith
  · rintro ⟨hr0, hle⟩ i
    have hsq := hle i
    have hsum_nn : 0 ≤ ‖c i‖ + r_vec i := add_nonneg (norm_nonneg _) (hr i)
    have hsum : ‖c i‖ + r_vec i ≤ r := by nlinarith
    have hri : r_vec i ≤ r := by linarith [norm_nonneg (c i)]
    have hnorm : ‖c i‖ ≤ r - r_vec i := by linarith
    refine ⟨?_, hri⟩
    rw [cppContainConstr_apply]
    nlinarith [norm_nonneg (c i)]

/-- Counterexample to the missing square on `r` in the unsquared inequalities `r ≥ F(x, y)` and
`r^* = F(x^*, y^*)`: for `m = 1` circle of positive radius `r_0 = 2`, `(c = 0, r = 2)` is feasible
and globally optimal for `(CPP)` (`r^* = 2`), yet `F(0) = 4`, so `¬ (F(0) ≤ 2)` and `2 ≠ F(0)`
while `2^2 = F(0)`. -/
theorem counterexample_cpp_missing_square :
    let r_vec : Fin 1 → ℝ := ![2]
    let c₀ : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) := 0
    (∀ i : Fin 1, 0 < r_vec i) ∧
      (c₀, (2 : ℝ)) ∈ cppFeasible r_vec ∧
      IsMinOn (fun p ↦ p.2 ^ 2) (cppFeasible r_vec) (c₀, (2 : ℝ)) ∧
      cppMaxFun r_vec c₀ = 4 ∧
      ¬ (cppMaxFun r_vec c₀ ≤ (2 : ℝ)) ∧
      (2 : ℝ) ≠ cppMaxFun r_vec c₀ ∧
      (2 : ℝ) ^ 2 = cppMaxFun r_vec c₀ := by
  intro r_vec c₀
  have hF : cppMaxFun r_vec c₀ = 4 := by
    rw [cppMaxFun_apply]
    have h0 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    simp only [h0, Finset.sup'_singleton, c₀, PiLp.zero_apply, norm_zero, zero_add, r_vec]
    norm_num
  have hfeas : (c₀, (2 : ℝ)) ∈ cppFeasible r_vec := by
    rw [mem_cppFeasible_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      simp only [cppContainConstr_apply, c₀, PiLp.zero_apply, norm_zero, zero_pow two_ne_zero,
        r_vec]
      norm_num
    · omega
    · fin_cases i
      simp [r_vec]
  have hmin : IsMinOn (fun p ↦ p.2 ^ 2) (cppFeasible r_vec) (c₀, (2 : ℝ)) := by
    rintro ⟨c, r⟩ hp
    have hr : (2 : ℝ) ≤ r := (mem_cppFeasible_iff.mp hp).2.2 0
    change (2 : ℝ) ^ 2 ≤ r ^ 2
    nlinarith
  refine ⟨fun i ↦ ?_, hfeas, hmin, hF, ?_, ?_, ?_⟩
  · fin_cases i; norm_num [r_vec]
  · rw [hF]; norm_num
  · rw [hF]; norm_num
  · rw [hF]; norm_num

/-- Exact optimality equivalence between `(CPP)` and the eliminated packing problem: `(c^*, r^*)`
solves `(CPP)` if and only if `c^*` minimizes `F` over `feasibleSet (cppOverlapFamily r_vec)`,
`0 ≤ r^*`, and `(r^*)^2 = F(c^*)`. -/
theorem isMinOn_cpp_iff_mem_p0SolutionSet {m : ℕ} [NeZero m] {r_vec : Fin m → ℝ}
    (hr : ∀ i : Fin m, 0 ≤ r_vec i)
    {cStar : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))} {rStar : ℝ} :
    ((cStar, rStar) ∈ cppFeasible r_vec ∧
        IsMinOn (fun p ↦ p.2 ^ 2) (cppFeasible r_vec) (cStar, rStar)) ↔
      cStar ∈ p0SolutionSet (fun c ↦ (cppMaxFun r_vec c : EReal)) (cppOverlapFamily r_vec) ∧
        0 ≤ rStar ∧ rStar ^ 2 = cppMaxFun r_vec cStar := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨hcon, hov, hrad⟩ := mem_cppFeasible_iff.mp hfeas
    obtain ⟨hrStar0, hFle⟩ :=
      (cpp_contain_iff_sq hr cStar rStar).mp (fun i ↦ ⟨hcon i, hrad i⟩)
    have hcStar_ov : cStar ∈ feasibleSet (cppOverlapFamily r_vec) :=
      mem_feasibleSet_cppOverlapFamily_iff.mpr hov
    let r₀ : ℝ := Real.sqrt (cppMaxFun r_vec cStar)
    have hr₀_sq : r₀ ^ 2 = cppMaxFun r_vec cStar := Real.sq_sqrt (cppMaxFun_nonneg r_vec cStar)
    have hr₀_con := (cpp_contain_iff_sq hr cStar r₀).mpr ⟨Real.sqrt_nonneg _, hr₀_sq.ge⟩
    have hr₀_feas : (cStar, r₀) ∈ cppFeasible r_vec :=
      ⟨fun i ↦ (hr₀_con i).1, hov, fun i ↦ (hr₀_con i).2⟩
    have hle_r₀ : rStar ^ 2 ≤ cppMaxFun r_vec cStar := by
      have h := hmin hr₀_feas
      change rStar ^ 2 ≤ r₀ ^ 2 at h
      rwa [hr₀_sq] at h
    have hrStar_sq : rStar ^ 2 = cppMaxFun r_vec cStar := le_antisymm hle_r₀ hFle
    refine ⟨mem_p0SolutionSet_iff.mpr
      ⟨hcStar_ov, EReal.coe_ne_bot _, EReal.coe_ne_top _, fun c hc ↦ ?_⟩, hrStar0, hrStar_sq⟩
    let rc : ℝ := Real.sqrt (cppMaxFun r_vec c)
    have hrc_sq : rc ^ 2 = cppMaxFun r_vec c := Real.sq_sqrt (cppMaxFun_nonneg r_vec c)
    have hrc_con := (cpp_contain_iff_sq hr c rc).mpr ⟨Real.sqrt_nonneg _, hrc_sq.ge⟩
    have hrc_feas : (c, rc) ∈ cppFeasible r_vec :=
      ⟨fun i ↦ (hrc_con i).1, mem_feasibleSet_cppOverlapFamily_iff.mp hc, fun i ↦ (hrc_con i).2⟩
    have hle_c := hmin hrc_feas
    change rStar ^ 2 ≤ rc ^ 2 at hle_c
    rw [EReal.coe_le_coe_iff, ← hrStar_sq, ← hrc_sq]
    exact hle_c
  · rintro ⟨hsol, hrStar0, hrStar_sq⟩
    obtain ⟨hcStar_ov, _, _, hmin_F⟩ := mem_p0SolutionSet_iff.mp hsol
    have hcon_rad := (cpp_contain_iff_sq hr cStar rStar).mpr ⟨hrStar0, hrStar_sq.ge⟩
    have hfeas : (cStar, rStar) ∈ cppFeasible r_vec :=
      ⟨fun i ↦ (hcon_rad i).1, mem_feasibleSet_cppOverlapFamily_iff.mp hcStar_ov,
        fun i ↦ (hcon_rad i).2⟩
    refine ⟨hfeas, ?_⟩
    rintro ⟨c, r⟩ hp
    obtain ⟨hcon, hov, hrad⟩ := mem_cppFeasible_iff.mp hp
    have hFle := ((cpp_contain_iff_sq hr c r).mp (fun i ↦ ⟨hcon i, hrad i⟩)).2
    have hFc : cppMaxFun r_vec cStar ≤ cppMaxFun r_vec c := by
      have h := hmin_F c (mem_feasibleSet_cppOverlapFamily_iff.mpr hov)
      exact EReal.coe_le_coe_iff.mp h
    change rStar ^ 2 ≤ r ^ 2
    linarith

/-- Quadratic lower bound: for `m > 0` and nonnegative radii `r_vec`,
`(1 / m) * ‖c‖^2 ≤ F(c)` for every center configuration `c`. -/
theorem cppMaxFun_ge_avg_norm_sq {m : ℕ} [NeZero m] {r_vec : Fin m → ℝ}
    (hr : ∀ i : Fin m, 0 ≤ r_vec i)
    (c : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))) :
    (1 / (m : ℝ)) * ‖c‖ ^ 2 ≤ cppMaxFun r_vec c := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hsum : ‖c‖ ^ 2 ≤ (m : ℝ) * cppMaxFun r_vec c := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin m, ‖c i‖ ^ 2
        ≤ ∑ _i : Fin m, cppMaxFun r_vec c := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : ‖c i‖ ^ 2 ≤ (‖c i‖ + r_vec i) ^ 2 := by
            nlinarith [norm_nonneg (c i), hr i]
          exact le_trans h1 (le_cppMaxFun r_vec c i)
      _ = (m : ℝ) * cppMaxFun r_vec c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [one_div, inv_mul_le_iff₀ hm]
  exact hsum

/-- With `ρ = 2 / m` and `η = 0`, the reformulation set `reformSetD` coincides with the entire
global solution set `p0SolutionSet` of the eliminated packing problem. -/
theorem reformSetD_cpp_eq_p0SolutionSet {m : ℕ} [NeZero m] {r_vec : Fin m → ℝ}
    (hr : ∀ i : Fin m, 0 ≤ r_vec i) :
    reformSetD (fun c ↦ (cppMaxFun r_vec c : EReal)) (cppOverlapFamily r_vec)
      (2 / (m : ℝ)) 0 =
      p0SolutionSet (fun c ↦ (cppMaxFun r_vec c : EReal)) (cppOverlapFamily r_vec) := by
  ext c
  rw [mem_reformSetD_iff, and_iff_left_iff_imp]
  intro _
  rw [EReal.coe_zero, add_zero, EReal.coe_le_coe_iff]
  have hring : (2 / (m : ℝ)) / 2 * ‖c‖ ^ 2 = (1 / (m : ℝ)) * ‖c‖ ^ 2 := by ring
  rw [hring]
  exact cppMaxFun_ge_avg_norm_sq hr c

/-- Explicit form `g(c, p) = F(c) - ‖(c, p)‖^2 / m` of the lifted objective constraint in
`(CPP.2)`. -/
theorem reformConstraint_cpp_none {m : ℕ} [NeZero m] (r_vec : Fin m → ℝ)
    (y : WithLp 2 (PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2)) × ℝ)) :
    reformConstraint (fun c ↦ (cppMaxFun r_vec c : EReal)) (cppOverlapFamily r_vec)
      (2 / (m : ℝ)) 0 none y =
      ((cppMaxFun r_vec y.fst - ‖y‖ ^ 2 / (m : ℝ) : ℝ) : EReal) := by
  rw [reformConstraint_none, ← EReal.coe_add]
  congr 1
  ring

/-- Equivalence between the eliminated packing problem and the minimum-norm problem `(CPP.2)` on
`WithLp 2 (PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2)) × ℝ)`, obtained by direct invocation
of `mem_reformSetD_iff_exists_isMinOn_norm_sq`. -/
theorem mem_p0SolutionSet_cpp_iff_exists_isMinOn_cpp2 {m : ℕ} [NeZero m] {r_vec : Fin m → ℝ}
    (hr : ∀ i : Fin m, 0 ≤ r_vec i)
    (hne : (p0SolutionSet (fun c ↦ (cppMaxFun r_vec c : EReal))
      (cppOverlapFamily r_vec)).Nonempty)
    {cStar : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))} :
    cStar ∈ p0SolutionSet (fun c ↦ (cppMaxFun r_vec c : EReal)) (cppOverlapFamily r_vec) ↔
      ∃ pStar : ℝ,
        WithLp.toLp 2 (cStar, pStar) ∈
          feasibleSet (reformConstraint (fun c ↦ (cppMaxFun r_vec c : EReal))
            (cppOverlapFamily r_vec) (2 / (m : ℝ)) 0) ∧
        IsMinOn
          (fun y : WithLp 2 (PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2)) × ℝ) ↦ ‖y‖ ^ 2)
          (feasibleSet (reformConstraint (fun c ↦ (cppMaxFun r_vec c : EReal))
            (cppOverlapFamily r_vec) (2 / (m : ℝ)) 0))
          (WithLp.toLp 2 (cStar, pStar)) := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hρ : 0 < 2 / (m : ℝ) := div_pos two_pos hm
  have hneD : (reformSetD (fun c ↦ (cppMaxFun r_vec c : EReal)) (cppOverlapFamily r_vec)
      (2 / (m : ℝ)) 0).Nonempty := by
    rwa [reformSetD_cpp_eq_p0SolutionSet hr]
  rw [← reformSetD_cpp_eq_p0SolutionSet hr]
  exact mem_reformSetD_iff_exists_isMinOn_norm_sq hρ (fun _ ↦ EReal.coe_ne_bot _) hneD

/-- Global convexity of `cppMaxFun r_vec` when all radii are nonnegative. -/
theorem convexOn_cppMaxFun {m : ℕ} [NeZero m] {r_vec : Fin m → ℝ}
    (hr : ∀ i : Fin m, 0 ≤ r_vec i) :
    ConvexOn ℝ Set.univ (cppMaxFun r_vec) := by
  refine ⟨convex_univ, fun c₁ _ c₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [cppMaxFun_le_iff]
  intro i
  have htri : ‖(a • c₁ + b • c₂) i‖ ≤ a * ‖c₁ i‖ + b * ‖c₂ i‖ := by
    calc ‖(a • c₁ + b • c₂) i‖
        = ‖a • c₁ i + b • c₂ i‖ := by rfl
      _ ≤ ‖a • c₁ i‖ + ‖b • c₂ i‖ := norm_add_le _ _
      _ = a * ‖c₁ i‖ + b * ‖c₂ i‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hr_split : r_vec i = a * r_vec i + b * r_vec i := by rw [← add_mul, hab, one_mul]
  have hlin : ‖(a • c₁ + b • c₂) i‖ + r_vec i ≤
      a * (‖c₁ i‖ + r_vec i) + b * (‖c₂ i‖ + r_vec i) := by linarith
  have hnn : 0 ≤ ‖(a • c₁ + b • c₂) i‖ + r_vec i := add_nonneg (norm_nonneg _) (hr i)
  have hsq1 : (‖(a • c₁ + b • c₂) i‖ + r_vec i) ^ 2 ≤
      (a * (‖c₁ i‖ + r_vec i) + b * (‖c₂ i‖ + r_vec i)) ^ 2 :=
    pow_le_pow_left₀ hnn hlin 2
  have hsq2 : (a * (‖c₁ i‖ + r_vec i) + b * (‖c₂ i‖ + r_vec i)) ^ 2 ≤
      a * (‖c₁ i‖ + r_vec i) ^ 2 + b * (‖c₂ i‖ + r_vec i) ^ 2 :=
    convex_combo_sq_le ha hb hab
  have hle1 : a * (‖c₁ i‖ + r_vec i) ^ 2 ≤ a * cppMaxFun r_vec c₁ :=
    mul_le_mul_of_nonneg_left (le_cppMaxFun r_vec c₁ i) ha
  have hle2 : b * (‖c₂ i‖ + r_vec i) ^ 2 ≤ b * cppMaxFun r_vec c₂ :=
    mul_le_mul_of_nonneg_left (le_cppMaxFun r_vec c₂ i) hb
  linarith

/-- Consequently, `cppMaxFun r_vec` is `0`-weakly convex as an extended-real function. -/
theorem isWeaklyConvexEReal_zero_cppMaxFun {m : ℕ} [NeZero m] {r_vec : Fin m → ℝ}
    (hr : ∀ i : Fin m, 0 ≤ r_vec i) :
    IsWeaklyConvexEReal 0 (fun c ↦ (cppMaxFun r_vec c : EReal)) :=
  isWeaklyConvexEReal_coe_iff.mpr ((convexOn_cppMaxFun hr).isWeaklyConvexOn le_rfl)

/-- The lifted constraint `g(c, p) = F(c) - ‖(c, p)‖^2 / m` of `(CPP.2)` is `(2 / m)`-weakly
convex. -/
theorem isWeaklyConvexEReal_cpp2_objConstr {m : ℕ} [NeZero m] {r_vec : Fin m → ℝ}
    (hr : ∀ i : Fin m, 0 ≤ r_vec i) :
    IsWeaklyConvexEReal (2 / (m : ℝ))
      (reformConstraint (fun c ↦ (cppMaxFun r_vec c : EReal)) (cppOverlapFamily r_vec)
        (2 / (m : ℝ)) 0 none) := by
  simpa using
    isWeaklyConvexEReal_reformConstraint_none (g := cppOverlapFamily r_vec) (ρ := 2 / (m : ℝ))
      (η := 0) (isWeaklyConvexEReal_zero_cppMaxFun hr) le_rfl

/-- Every non-overlapping constraint `cppOverlapConstr r_vec i j` is `4`-weakly convex on
`PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))`. -/
theorem isWeaklyConvex_cppOverlapConstr {m : ℕ} (r_vec : Fin m → ℝ) (i j : Fin m) :
    NonsmoothOptimization.IsWeaklyConvex 4 (cppOverlapConstr r_vec i j) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff_secant]
  intro c₁ c₂ a b ha hb hab
  simp only [cppOverlapConstr_apply]
  have hcomb : (a • c₁ + b • c₂) i - (a • c₁ + b • c₂) j =
      a • (c₁ i - c₁ j) + b • (c₂ i - c₂ j) := by
    change (a • c₁ i + b • c₂ i) - (a • c₁ j + b • c₂ j) = _
    module
  rw [hcomb, norm_convex_combo_sq _ _ ha hb hab]
  have hdiff : (c₁ i - c₁ j) - (c₂ i - c₂ j) = (c₁ - c₂) i - (c₁ - c₂) j := by
    change (c₁ i - c₁ j) - (c₂ i - c₂ j) = (c₁ i - c₂ i) - (c₁ j - c₂ j)
    abel
  rw [hdiff]
  have hbd : ‖(c₁ - c₂) i - (c₁ - c₂) j‖ ^ 2 ≤ 2 * ‖c₁ - c₂‖ ^ 2 := by
    by_cases hij : i = j
    · subst hij
      rw [sub_self, norm_zero, zero_pow two_ne_zero]
      positivity
    · have hpar : ‖(c₁ - c₂) i - (c₁ - c₂) j‖ ^ 2 ≤
          2 * ‖(c₁ - c₂) i‖ ^ 2 + 2 * ‖(c₁ - c₂) j‖ ^ 2 := by
        have h1 := norm_add_sq_real ((c₁ - c₂) i) ((c₁ - c₂) j)
        have h2 := norm_sub_sq_real ((c₁ - c₂) i) ((c₁ - c₂) j)
        nlinarith [sq_nonneg ‖(c₁ - c₂) i + (c₁ - c₂) j‖]
      have hpair : ‖(c₁ - c₂) i‖ ^ 2 + ‖(c₁ - c₂) j‖ ^ 2 ≤ ‖c₁ - c₂‖ ^ 2 := by
        have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        calc ‖(c₁ - c₂) i‖ ^ 2 + ‖(c₁ - c₂) j‖ ^ 2
            = ∑ k ∈ ({i, j} : Finset (Fin m)), ‖(c₁ - c₂) k‖ ^ 2 := by
              rw [Finset.sum_pair hij]
          _ ≤ ∑ k : Fin m, ‖(c₁ - c₂) k‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
          _ = ‖c₁ - c₂‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ (c₁ - c₂)).symm
      linarith
  have hconst : (r_vec i + r_vec j) ^ 2 =
      a * (r_vec i + r_vec j) ^ 2 + b * (r_vec i + r_vec j) ^ 2 := by
    rw [← add_mul, hab, one_mul]
  nlinarith [mul_nonneg ha hb]

/-- Extended-real `4`-weak convexity of each non-overlapping constraint `cppOverlapConstr`. -/
theorem isWeaklyConvexEReal_cppOverlapConstr {m : ℕ} (r_vec : Fin m → ℝ) (i j : Fin m) :
    IsWeaklyConvexEReal 4 (fun c ↦ (cppOverlapConstr r_vec i j c : EReal)) :=
  isWeaklyConvexEReal_coe_iff.mpr (isWeaklyConvex_cppOverlapConstr r_vec i j)

/-- Extended-real `4`-weak convexity of each lifted non-overlapping constraint in `(CPP.2)`. -/
theorem isWeaklyConvexEReal_cpp2_overlapConstr {m : ℕ} [NeZero m] (r_vec : Fin m → ℝ)
    (p : {p : Fin m × Fin m // p.1 < p.2}) :
    IsWeaklyConvexEReal 4
      (reformConstraint (fun c ↦ (cppMaxFun r_vec c : EReal)) (cppOverlapFamily r_vec)
        (2 / (m : ℝ)) 0 (some p)) :=
  isWeaklyConvexEReal_reformConstraint_some (β := fun _ ↦ 4)
    (isWeaklyConvexEReal_cppOverlapConstr r_vec p.1.1 p.1.2) (by norm_num)

/-! #### Four-Circle Radius-1 Configuration -/

/-- The four-circle radius-1 center configuration `(1, 1), (1, -1), (-1, 1), (-1, -1)`. -/
def cppFourCenters : PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 fun i : Fin 4 ↦
    match i with
    | ⟨0, _⟩ => WithLp.toLp 2 ![1, 1]
    | ⟨1, _⟩ => WithLp.toLp 2 ![1, -1]
    | ⟨2, _⟩ => WithLp.toLp 2 ![-1, 1]
    | ⟨3, _⟩ => WithLp.toLp 2 ![-1, -1]

/-- Definitional unfolding of `cppFourCenters`. -/
theorem cppFourCenters_def :
    cppFourCenters =
      WithLp.toLp 2 fun i : Fin 4 ↦
        match i with
        | ⟨0, _⟩ => WithLp.toLp 2 ![1, 1]
        | ⟨1, _⟩ => WithLp.toLp 2 ![1, -1]
        | ⟨2, _⟩ => WithLp.toLp 2 ![-1, 1]
        | ⟨3, _⟩ => WithLp.toLp 2 ![-1, -1] := by rfl

private lemma norm_sq_vec2 (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma norm_sq_vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    ‖(WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![a₂, b₂]‖ ^ 2 =
      (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

/-- Each center in `cppFourCenters` lies at Euclidean distance `√2` from the origin. -/
theorem norm_cppFourCenters_coord (i : Fin 4) : ‖cppFourCenters i‖ = Real.sqrt 2 := by
  have hsq : ‖cppFourCenters i‖ ^ 2 = 2 := by
    fin_cases i <;> simp only [cppFourCenters_def, WithLp.ofLp_toLp] <;>
      rw [norm_sq_vec2] <;> norm_num
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Total squared norm `‖cppFourCenters‖^2 = 8`. -/
theorem norm_sq_cppFourCenters : ‖cppFourCenters‖ ^ 2 = 8 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have h : ∀ i : Fin 4, ‖cppFourCenters i‖ ^ 2 = 2 := fun i ↦ by
    rw [norm_cppFourCenters_coord i, Real.sq_sqrt (by norm_num)]
  simp [h]
  norm_num

/-- Overlap feasibility of `cppFourCenters` for four unit-radius circles. -/
theorem cppFourCenters_mem_feasibleSet :
    cppFourCenters ∈ feasibleSet (cppOverlapFamily (fun _ : Fin 4 ↦ (1 : ℝ))) := by
  rw [mem_feasibleSet_cppOverlapFamily_iff]
  intro i j hij
  rw [cppOverlapConstr_apply]
  fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij <;> try omega
  all_goals
    simp only [cppFourCenters_def, WithLp.ofLp_toLp]
    rw [norm_sq_vec2_sub]
    norm_num

/-- Exact objective value `F(cppFourCenters) = (√2 + 1)^2` for four unit-radius circles. -/
theorem cppMaxFun_cppFourCenters :
    cppMaxFun (fun _ : Fin 4 ↦ (1 : ℝ)) cppFourCenters = (Real.sqrt 2 + 1) ^ 2 := by
  apply le_antisymm
  · rw [cppMaxFun_le_iff]
    intro i
    rw [norm_cppFourCenters_coord i]
  · have h := le_cppMaxFun (fun _ : Fin 4 ↦ (1 : ℝ)) cppFourCenters 0
    rwa [norm_cppFourCenters_coord 0] at h

/-- Exact lifted point `(cppFourCenters, √(4 + 8 √2))` is feasible for `(CPP.2)` with squared
norm `4 * (√2 + 1)^2 = 12 + 8 √2`. -/
theorem cppFourCenters_lifted_feasible :
    let pStar : ℝ := Real.sqrt (4 + 8 * Real.sqrt 2)
    let yStar : WithLp 2 (PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2)) × ℝ) :=
      WithLp.toLp 2 (cppFourCenters, pStar)
    yStar ∈ feasibleSet (reformConstraint (fun c ↦ (cppMaxFun (fun _ : Fin 4 ↦ (1 : ℝ)) c : EReal))
        (cppOverlapFamily (fun _ : Fin 4 ↦ (1 : ℝ))) (2 / (4 : ℝ)) 0) ∧
      ‖yStar‖ ^ 2 = 4 * (Real.sqrt 2 + 1) ^ 2 := by
  intro pStar yStar
  have hpos : 0 ≤ 4 + 8 * Real.sqrt 2 := by positivity
  have hnorm : ‖yStar‖ ^ 2 = 4 * (Real.sqrt 2 + 1) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖cppFourCenters‖ ^ 2 + ‖pStar‖ ^ 2 = 4 * (Real.sqrt 2 + 1) ^ 2
    rw [norm_sq_cppFourCenters, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hpos]
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination -4 * hs
  refine ⟨?_, hnorm⟩
  rw [mem_feasibleSet_iff, Option.forall]
  refine ⟨?_, fun q ↦ ?_⟩
  · have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, reformConstraint_cpp_none, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    change cppMaxFun (fun _ : Fin 4 ↦ (1 : ℝ)) cppFourCenters - ‖yStar‖ ^ 2 / ((4 : ℕ) : ℝ) ≤ 0
    rw [← h4, cppMaxFun_cppFourCenters, hnorm]
    ring_nf
    exact le_rfl
  · rw [reformConstraint_some]
    exact mem_feasibleSet_iff.mp cppFourCenters_mem_feasibleSet q

end CircularPacking

end Papers.arxiv_2409_14895
