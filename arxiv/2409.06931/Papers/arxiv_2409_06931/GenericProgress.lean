module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Braun, Jannis Halbey, Sebastian
   Pokutta, Zev Woodstock, "Flexible block-iterative analysis for the Frank-Wolfe algorithm",
   arXiv:2409.06931 (v3), https://arxiv.org/abs/2409.06931. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.HuberPerspective
public import Papers.arxiv_2409_06931.GapsAndSchedules

/-!
# Generic Block-Coordinate Frank–Wolfe Updates, Short-Steps, and Multi-Step Huber Progress

Coordinatewise block-coordinate Frank–Wolfe (BCFW) updates, lazy complement invariance, smooth
quadratic upper models, clipped coordinatewise short-step sizes, single-step and multi-step Huber
perspective progress bounds with reactivation gaps, and slice primal bounds under standard Lean
axioms.

## Main declarations

* `bcfwNext`, `IsBCFWSeq`, `bcfwNext_sub_le_sum_quad`: generic BCFW step, trajectory, and smooth
  coordinatewise quadratic upper bound.
* `coordShortStep`, `shortStepNext`, `shortStepBCFWIter`: clipped coordinatewise short-step,
  optimality on `[0, 1]`, single-step operator, and short-step BCFW trajectory.
* `progressP`, `extraGap`, `coord_quad_eq_huberPerspective`, `huberPerspective_le_progressP`,
  `huberPerspective_le_sum_progressP`, `sum_sub_sInf_blockSlice_le_extraGap`: composite progress
  `P_t`, reactivation gap `A_t`, single-step/`K`-step Huber bounds, and slice primal bound.

## Source correspondence

Sections 1.2 and 2.2 of Gábor Braun, Jannis Halbey,
Sebastian Pokutta, and Zev Woodstock, *Flexible block-iterative analysis for the Frank-Wolfe
algorithm*, `arXiv:2409.06931v3` (`block-arxiv3.tex`):
* Algorithm 1, Remark 1.1 (`\label{r:short-motiv}`, `\eqref{e:shortA}`), and
  Algorithm 3: `bcfwNext`, `IsBCFWSeq`, `bcfwNext_sub_le_sum_quad`,
  `coordShortStep`, `isMinOn_coordShortStep`, `shortStepNext`, `shortStepBCFWIter`.
* Lemma 1.4 (`\label{lem:short-progress}`, `\eqref{e:25}`) and Remark 1.2 (`\label{r:extra}`,
  `\eqref{e:extra}`): `progressP`, `extraGap`, `coord_quad_eq_huberPerspective`,
  `huberPerspective_le_progressP`, `huberPerspective_le_sum_progressP`,
  `sum_sub_sInf_blockSlice_le_extraGap`.
-/

public section
noncomputable section
open Filter Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2409_06931

/-! ### Generic block-coordinate Frank–Wolfe update and coordinatewise step API -/

section GenericBCFWCoord
variable {I : Type*} {H : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Coordinatewise BCFW update moving `i ∈ J` toward `lmo i (g x i)` with step size `γ i`. -/
def bcfwNext (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (J : Finset I) (γ : I → ℝ)
    (x : PiLp 2 H) : PiLp 2 H := by
  classical exact WithLp.toLp 2 fun i ↦ if i ∈ J then x i + γ i • (lmo i (g x i) - x i) else x i
/-- Defining formula for `bcfwNext` given decidable membership in `J`. -/
theorem bcfwNext_def (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (J : Finset I) (γ : I → ℝ)
    (x : PiLp 2 H) [DecidablePred (· ∈ J)] : bcfwNext lmo g J γ x =
      WithLp.toLp 2 fun i ↦ if i ∈ J then x i + γ i • (lmo i (g x i) - x i) else x i := by
  ext i; unfold bcfwNext; rw [PiLp.toLp_apply, PiLp.toLp_apply]; congr
/-- Coordinatewise evaluation of `bcfwNext lmo g J γ x` at `i : I`. -/
theorem bcfwNext_apply (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (J : Finset I)
    (γ : I → ℝ) (x : PiLp 2 H) (i : I) [Decidable (i ∈ J)] :
    bcfwNext lmo g J γ x i = if i ∈ J then x i + γ i • (lmo i (g x i) - x i) else x i := by
  unfold bcfwNext; rw [PiLp.toLp_apply]; congr
/-- Active-coordinate update formula for `bcfwNext lmo g J γ x` at `i ∈ J`. -/
@[simp, grind =] theorem bcfwNext_apply_of_mem (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H)
    {J : Finset I} {i : I} (hi : i ∈ J) (γ : I → ℝ) (x : PiLp 2 H) :
    bcfwNext lmo g J γ x i = x i + γ i • (lmo i (g x i) - x i) := by
  classical rw [bcfwNext_apply, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
/-- Lazy-coordinate invariance for `bcfwNext lmo g J γ x` at `i ∉ J`. -/
@[simp, grind =] theorem bcfwNext_apply_of_notMem (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H)
    {J : Finset I} {i : I} (hi : i ∉ J) (γ : I → ℝ) (x : PiLp 2 H) :
    bcfwNext lmo g J γ x i = x i := by
  classical rw [bcfwNext_apply, ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
/-- Projecting `bcfwNext lmo g J γ x` onto a disjoint block `J'` returns `blockProj J' x`. -/
theorem blockProj_disjoint_bcfwNext (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H)
    {J' J : Finset I} (h : Disjoint J' J) (γ : I → ℝ) (x : PiLp 2 H) :
    blockProj J' (bcfwNext lmo g J γ x) = blockProj J' x := by
  ext i; by_cases hi : i ∈ J' <;> simp [hi, fun h' : i ∈ J' ↦ Finset.disjoint_left.1 h h']
/-- Projecting `bcfwNext lmo g J γ x` onto `J' \ J` yields `blockProj (J' \ J) x`. -/
@[simp, grind =] theorem blockProj_sdiff_bcfwNext [DecidableEq I] (lmo : ∀ i, H i → H i)
    (g : PiLp 2 H → PiLp 2 H) (J' J : Finset I) (γ : I → ℝ) (x : PiLp 2 H) :
    blockProj (J' \ J) (bcfwNext lmo g J γ x) = blockProj (J' \ J) x :=
  blockProj_disjoint_bcfwNext lmo g disjoint_sdiff_self_left γ x
/-- Coordinatewise step displacement `(x - bcfwNext lmo g J γ x) i` on an active index `i ∈ J`. -/
theorem sub_bcfwNext_apply_of_mem (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H)
    {J : Finset I} {i : I} (hi : i ∈ J) (γ : I → ℝ) (x : PiLp 2 H) :
    (x - bcfwNext lmo g J γ x) i = γ i • (x i - lmo i (g x i)) := by
  rw [PiLp.sub_apply, bcfwNext_apply_of_mem lmo g hi]; module
/-- Coordinatewise step displacement `(x - bcfwNext lmo g J γ x) i` vanishes outside `J`. -/
theorem sub_bcfwNext_apply_of_notMem (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H)
    {J : Finset I} {i : I} (hi : i ∉ J) (γ : I → ℝ) (x : PiLp 2 H) :
    (x - bcfwNext lmo g J γ x) i = 0 := by simp [hi]
/-- The step displacement `x - bcfwNext lmo g J γ x` is supported entirely on `J`. -/
theorem blockProj_sub_bcfwNext (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (J : Finset I)
    (γ : I → ℝ) (x : PiLp 2 H) :
    blockProj J (x - bcfwNext lmo g J γ x) = x - bcfwNext lmo g J γ x := by
  ext i; by_cases hi : i ∈ J <;> simp [hi]
/-- Feasibility preservation of `bcfwNext` on `prodSet C` for convex active blocks. -/
theorem bcfwNext_mem_prodSet {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i}
    {g : PiLp 2 H → PiLp 2 H} {J : Finset I} {γ : I → ℝ} {x : PiLp 2 H}
    (hC : ∀ i ∈ J, Convex ℝ (C i)) (hlmo : ∀ i ∈ J, IsCoordLMO (C i) (lmo i))
    (hx : x ∈ prodSet C) (hγ : ∀ i ∈ J, γ i ∈ Icc (0 : ℝ) 1) :
    bcfwNext lmo g J γ x ∈ prodSet C := by
  rw [mem_prodSet_iff] at hx ⊢; intro i; by_cases hi : i ∈ J
  · rw [bcfwNext_apply_of_mem lmo g hi]
    exact (hC i hi).add_smul_sub_mem (hx i) ((hlmo i hi).mem (g x i)) (hγ i hi)
  · rw [bcfwNext_apply_of_notMem lmo g hi]; exact hx i
/-- Generic BCFW trajectory predicate with nonempty active blocks and step sizes `γ t`. -/
def IsBCFWSeq (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (blocks : ℕ → Finset I)
    (γ : ℕ → I → ℝ) (x : ℕ → PiLp 2 H) : Prop :=
  (∀ t, (blocks t).Nonempty) ∧ ∀ t, x (t + 1) = bcfwNext lmo g (blocks t) (γ t) (x t)
/-- Defining formula for `IsBCFWSeq`. -/
theorem isBCFWSeq_def (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (blocks : ℕ → Finset I)
    (γ : ℕ → I → ℝ) (x : ℕ → PiLp 2 H) :
    IsBCFWSeq lmo g blocks γ x =
      ((∀ t, (blocks t).Nonempty) ∧ ∀ t, x (t + 1) = bcfwNext lmo g (blocks t) (γ t) (x t)) := by
  rfl
/-- Unfolding equivalence for `IsBCFWSeq`. -/
@[simp, grind =] theorem isBCFWSeq_iff {lmo : ∀ i, H i → H i} {g : PiLp 2 H → PiLp 2 H}
    {blocks : ℕ → Finset I} {γ : ℕ → I → ℝ} {x : ℕ → PiLp 2 H} : IsBCFWSeq lmo g blocks γ x ↔
      (∀ t, (blocks t).Nonempty) ∧ ∀ t, x (t + 1) = bcfwNext lmo g (blocks t) (γ t) (x t) := by
  rfl
/-- Every iterate of an `IsBCFWSeq` trajectory with `γ t i ∈ [0, 1]` stays in `prodSet C`. -/
theorem mem_prodSet_of_isBCFWSeq {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i}
    {g : PiLp 2 H → PiLp 2 H} {blocks : ℕ → Finset I} {γ : ℕ → I → ℝ} {x : ℕ → PiLp 2 H}
    (hC : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i))
    (hseq : IsBCFWSeq lmo g blocks γ x) (hx₀ : x 0 ∈ prodSet C)
    (hγ : ∀ t, ∀ i ∈ blocks t, γ t i ∈ Icc (0 : ℝ) 1) (t : ℕ) : x t ∈ prodSet C := by
  induction t with | zero => exact hx₀ | succ k ih =>
    exact (isBCFWSeq_iff.1 hseq).2 k ▸
      bcfwNext_mem_prodSet (fun i _ ↦ hC i) (fun i _ ↦ hlmo i) ih (hγ k)

/-! ### Clipped coordinatewise short-steps and short-step BCFW trajectory -/

/-- Clipped coordinatewise short-step coefficient at coordinate `i` with curvature scale `M`. -/
def coordShortStep (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (M : ℝ) (x : PiLp 2 H)
    (i : I) : ℝ :=
  Optimization.shortStepCoeff ⟪g x i, x i - lmo i (g x i)⟫ M (‖x i - lmo i (g x i)‖ ^ 2)
/-- Defining formula for `coordShortStep` via `Optimization.shortStepCoeff`. -/
theorem coordShortStep_def (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (M : ℝ)
    (x : PiLp 2 H) (i : I) : coordShortStep lmo g M x i =
      Optimization.shortStepCoeff ⟪g x i, x i - lmo i (g x i)⟫ M (‖x i - lmo i (g x i)‖ ^ 2) := by
  rfl
/-- When `x i = lmo i (g x i)`, `coordShortStep` evaluates to `1`. -/
theorem coordShortStep_of_eq (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (M : ℝ)
    {x : PiLp 2 H} {i : I} (h : x i = lmo i (g x i)) : coordShortStep lmo g M x i = 1 := by
  simp [coordShortStep_def, h]
/-- Explicit `min 1 (...)` formula for `coordShortStep` when `x i ≠ lmo i (g x i)`. -/
theorem coordShortStep_of_ne_inner (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (M : ℝ)
    {x : PiLp 2 H} {i : I} (hne : x i ≠ lmo i (g x i)) : coordShortStep lmo g M x i =
      min 1 (⟪g x i, x i - lmo i (g x i)⟫ / (M * ‖x i - lmo i (g x i)‖ ^ 2)) := by
  rw [coordShortStep_def]
  exact Optimization.shortStepCoeff_of_ne_zero _ _
    (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hne)))
/-- Unconditional upper bound `coordShortStep lmo g M x i ≤ 1`. -/
theorem coordShortStep_le_one (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (M : ℝ)
    (x : PiLp 2 H) (i : I) : coordShortStep lmo g M x i ≤ 1 := by
  rw [coordShortStep_def]; exact Optimization.shortStepCoeff_le_one _ _ _
private lemma inner_sub_coordLMO_nonneg {i : I} {C_i : Set (H i)} {lmo_i : H i → H i}
    (hlmo : IsCoordLMO C_i lmo_i) {u c : H i} (hu : u ∈ C_i) : 0 ≤ ⟪c, u - lmo_i c⟫ := by
  rw [inner_sub_right, sub_nonneg]; exact hlmo.inner_le c hu
/-- Unit-interval membership `coordShortStep lmo g M x i ∈ [0, 1]` for `0 < M` and `x i ∈ C i`. -/
theorem coordShortStep_mem_Icc {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i}
    {g : PiLp 2 H → PiLp 2 H} {M : ℝ} {x : PiLp 2 H} {i : I}
    (hlmo : IsCoordLMO (C i) (lmo i)) (hx : x i ∈ C i) (hM : 0 < M) :
    coordShortStep lmo g M x i ∈ Icc (0 : ℝ) 1 := by
  rw [coordShortStep_def]
  exact Optimization.shortStepCoeff_mem_Icc (inner_sub_coordLMO_nonneg hlmo hx) hM (sq_nonneg _)
/-- Nonnegativity of `coordShortStep lmo g M x i` for `0 < M` and `x i ∈ C i`. -/
theorem coordShortStep_nonneg {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i}
    {g : PiLp 2 H → PiLp 2 H} {M : ℝ} {x : PiLp 2 H} {i : I}
    (hlmo : IsCoordLMO (C i) (lmo i)) (hx : x i ∈ C i) (hM : 0 < M) :
    0 ≤ coordShortStep lmo g M x i := (coordShortStep_mem_Icc hlmo hx hM).1
/-- Single-step BCFW update using `coordShortStep lmo g M x`. -/
def shortStepNext (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (J : Finset I) (M : ℝ)
    (x : PiLp 2 H) : PiLp 2 H := bcfwNext lmo g J (coordShortStep lmo g M x) x
/-- Defining formula for `shortStepNext`. -/
theorem shortStepNext_def (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (J : Finset I)
    (M : ℝ) (x : PiLp 2 H) :
    shortStepNext lmo g J M x = bcfwNext lmo g J (coordShortStep lmo g M x) x := by rfl
/-- Coordinatewise evaluation of `shortStepNext lmo g J M x` at `i : I`. -/
theorem shortStepNext_apply (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (J : Finset I)
    (M : ℝ) (x : PiLp 2 H) (i : I) [Decidable (i ∈ J)] : shortStepNext lmo g J M x i =
      if i ∈ J then x i + coordShortStep lmo g M x i • (lmo i (g x i) - x i) else x i := by
  rw [shortStepNext_def]; exact bcfwNext_apply lmo g J (coordShortStep lmo g M x) x i
/-- Active-coordinate evaluation of `shortStepNext lmo g J M x` at `i ∈ J`. -/
@[simp, grind =] theorem shortStepNext_apply_of_mem (lmo : ∀ i, H i → H i)
    (g : PiLp 2 H → PiLp 2 H) {J : Finset I} {i : I} (hi : i ∈ J) (M : ℝ) (x : PiLp 2 H) :
    shortStepNext lmo g J M x i = x i + coordShortStep lmo g M x i • (lmo i (g x i) - x i) := by
  rw [shortStepNext_def]; exact bcfwNext_apply_of_mem lmo g hi (coordShortStep lmo g M x) x
/-- Lazy-coordinate invariance of `shortStepNext lmo g J M x` at `i ∉ J`. -/
@[simp, grind =] theorem shortStepNext_apply_of_notMem (lmo : ∀ i, H i → H i)
    (g : PiLp 2 H → PiLp 2 H) {J : Finset I} {i : I} (hi : i ∉ J) (M : ℝ) (x : PiLp 2 H) :
    shortStepNext lmo g J M x i = x i := by
  rw [shortStepNext_def]; exact bcfwNext_apply_of_notMem lmo g hi (coordShortStep lmo g M x) x
/-- Projecting `shortStepNext lmo g J M x` onto a disjoint block `J'` returns `blockProj J' x`. -/
theorem blockProj_disjoint_shortStepNext (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H)
    {J' J : Finset I} (h : Disjoint J' J) (M : ℝ) (x : PiLp 2 H) :
    blockProj J' (shortStepNext lmo g J M x) = blockProj J' x := by
  rw [shortStepNext_def]; exact blockProj_disjoint_bcfwNext lmo g h (coordShortStep lmo g M x) x
/-- Projecting `shortStepNext lmo g J M x` onto `J' \ J` returns `blockProj (J' \ J) x`. -/
@[simp, grind =] theorem blockProj_sdiff_shortStepNext [DecidableEq I] (lmo : ∀ i, H i → H i)
    (g : PiLp 2 H → PiLp 2 H) (J' J : Finset I) (M : ℝ) (x : PiLp 2 H) :
    blockProj (J' \ J) (shortStepNext lmo g J M x) = blockProj (J' \ J) x := by
  rw [shortStepNext_def]; exact blockProj_sdiff_bcfwNext lmo g J' J (coordShortStep lmo g M x) x
/-- The step displacement `x - shortStepNext lmo g J M x` is supported on `J`. -/
theorem blockProj_sub_shortStepNext (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H)
    (J : Finset I) (M : ℝ) (x : PiLp 2 H) :
    blockProj J (x - shortStepNext lmo g J M x) = x - shortStepNext lmo g J M x := by
  rw [shortStepNext_def]; exact blockProj_sub_bcfwNext lmo g J (coordShortStep lmo g M x) x
/-- Feasibility preservation of `shortStepNext` on `prodSet C` when `0 < M`. -/
theorem shortStepNext_mem_prodSet {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i}
    {g : PiLp 2 H → PiLp 2 H} {J : Finset I} {M : ℝ} {x : PiLp 2 H}
    (hC : ∀ i ∈ J, Convex ℝ (C i)) (hlmo : ∀ i ∈ J, IsCoordLMO (C i) (lmo i)) (hM : 0 < M)
    (hx : x ∈ prodSet C) : shortStepNext lmo g J M x ∈ prodSet C := by
  rw [shortStepNext_def]
  exact bcfwNext_mem_prodSet hC hlmo hx fun i hi ↦
    coordShortStep_mem_Icc (hlmo i hi) (mem_prodSet_iff.1 hx i) hM
/-- Exact coordinatewise Huber perspective gain identity for `shortStepNext` on `i ∈ J`. -/
theorem coord_quad_eq_huberPerspective {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i}
    {g : PiLp 2 H → PiLp 2 H} {J : Finset I} {M : ℝ} {x : PiLp 2 H} {i : I}
    (hM : 0 < M) (hlmo : IsCoordLMO (C i) (lmo i)) (hx : x i ∈ C i) (hi : i ∈ J) :
    ⟪g x i, x i - shortStepNext lmo g J M x i⟫ - M * ‖x i - shortStepNext lmo g J M x i‖ ^ 2 / 2 =
      Optimization.huberPerspective ⟪g x i, x i - lmo i (g x i)⟫
        (M * ‖x i - lmo i (g x i)‖ ^ 2) := by
  rw [show x i - shortStepNext lmo g J M x i = coordShortStep lmo g M x i • (x i - lmo i (g x i))
      by rw [← PiLp.sub_apply, shortStepNext_def, sub_bcfwNext_apply_of_mem lmo g hi],
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have halg : coordShortStep lmo g M x i * ⟪g x i, x i - lmo i (g x i)⟫ -
      M * (coordShortStep lmo g M x i ^ 2 * ‖x i - lmo i (g x i)‖ ^ 2) / 2 =
      coordShortStep lmo g M x i * ⟪g x i, x i - lmo i (g x i)⟫ -
        M * ‖x i - lmo i (g x i)‖ ^ 2 / 2 * coordShortStep lmo g M x i ^ 2 := by ring
  rw [halg, coordShortStep_def]
  exact Optimization.shortStepCoeff_quad_eq_huberPerspective
    (inner_sub_coordLMO_nonneg hlmo hx) hM (sq_nonneg _) fun hd0 ↦ by
      rw [norm_eq_zero.1 (sq_eq_zero_iff.1 hd0), inner_zero_right]
/-- Short-step BCFW trajectory starting at `x₀` with smoothness scale `L`. -/
def shortStepBCFWIter (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (blocks : ℕ → Finset I)
    (L : ℝ) (x₀ : PiLp 2 H) : ℕ → PiLp 2 H :=
  fun t ↦ Nat.rec x₀ (fun k xk ↦ shortStepNext lmo g (blocks k) L xk) t
/-- Defining formula for `shortStepBCFWIter`. -/
theorem shortStepBCFWIter_def (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H)
    (blocks : ℕ → Finset I) (L : ℝ) (x₀ : PiLp 2 H) : shortStepBCFWIter lmo g blocks L x₀ =
      fun t ↦ Nat.rec x₀ (fun k xk ↦ shortStepNext lmo g (blocks k) L xk) t := by rfl
/-- Initial iterate of `shortStepBCFWIter`. -/
@[simp, grind =] theorem shortStepBCFWIter_zero (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H)
    (blocks : ℕ → Finset I) (L : ℝ) (x₀ : PiLp 2 H) :
    shortStepBCFWIter lmo g blocks L x₀ 0 = x₀ := by rfl
/-- One-step recursion of `shortStepBCFWIter`. -/
@[simp, grind =] theorem shortStepBCFWIter_succ (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H)
    (blocks : ℕ → Finset I) (L : ℝ) (x₀ : PiLp 2 H) (t : ℕ) :
    shortStepBCFWIter lmo g blocks L x₀ (t + 1) =
      shortStepNext lmo g (blocks t) L (shortStepBCFWIter lmo g blocks L x₀ t) := by rfl
/-- Every iterate of `shortStepBCFWIter` lies in `prodSet C` when `0 < L` and `x₀ ∈ prodSet C`. -/
theorem shortStepBCFWIter_mem_prodSet {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i}
    {g : PiLp 2 H → PiLp 2 H} {blocks : ℕ → Finset I} {L : ℝ} {x₀ : PiLp 2 H}
    (hC : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hL : 0 < L)
    (hx₀ : x₀ ∈ prodSet C) (t : ℕ) : shortStepBCFWIter lmo g blocks L x₀ t ∈ prodSet C := by
  induction t with | zero => exact hx₀ | succ _ ih =>
    exact shortStepNext_mem_prodSet (fun i _ ↦ hC i) (fun i _ ↦ hlmo i) hL ih
/-- For nonempty blocks `blocks t`, `shortStepBCFWIter` forms a valid `IsBCFWSeq` trajectory. -/
theorem isBCFWSeq_shortStepBCFWIter (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H)
    {blocks : ℕ → Finset I} (hblocks : ∀ t, (blocks t).Nonempty) (L : ℝ) (x₀ : PiLp 2 H) :
    IsBCFWSeq lmo g blocks
      (fun t ↦ coordShortStep lmo g L (shortStepBCFWIter lmo g blocks L x₀ t))
      (shortStepBCFWIter lmo g blocks L x₀) := by exact ⟨hblocks, fun _ ↦ rfl⟩
end GenericBCFWCoord

/-! ### Ambient inner products, smooth upper models, and multi-step Huber progress -/

private lemma huberPerspective_anti_right_of_zero {x b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁)
    (hz : b₁ = 0 → x = 0) (hle : b₁ ≤ b₂) :
    Optimization.huberPerspective x b₂ ≤ Optimization.huberPerspective x b₁ := by
  rcases eq_or_lt_of_le hb₁ with rfl | hb₁_pos
  · rw [hz rfl, Optimization.huberPerspective_zero_left, Optimization.huberPerspective_zero_left]
  · exact Optimization.huberPerspective_anti_right hb₁_pos hle

section AmbientProgress
variable {I : Type*} [Fintype I] {H : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Ambient inner product with the BCFW step displacement `x - bcfwNext lmo g J γ x`. -/
theorem inner_sub_bcfwNext (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (J : Finset I)
    (γ : I → ℝ) (x u : PiLp 2 H) :
    ⟪u, x - bcfwNext lmo g J γ x⟫ = ∑ i ∈ J, γ i * ⟪u i, x i - lmo i (g x i)⟫ := by
  rw [← blockProj_sub_bcfwNext, inner_blockProj_right]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [sub_bcfwNext_apply_of_mem lmo g hi, real_inner_smul_right]
/-- Squared ambient `L²` norm of the BCFW step displacement `x - bcfwNext lmo g J γ x`. -/
theorem norm_sub_bcfwNext_sq (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (J : Finset I)
    (γ : I → ℝ) (x : PiLp 2 H) :
    ‖x - bcfwNext lmo g J γ x‖ ^ 2 = ∑ i ∈ J, γ i ^ 2 * ‖x i - lmo i (g x i)‖ ^ 2 := by
  rw [← blockProj_sub_bcfwNext, norm_blockProj_sq]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [sub_bcfwNext_apply_of_mem lmo g hi, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
/-- Smoothness upper bound on a generic BCFW step decomposed into active-coordinate quadratics. -/
theorem bcfwNext_sub_le_sum_quad {C : ∀ i, Set (H i)} {L : ℝ} {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} {lmo : ∀ i, H i → H i} {J : Finset I} {γ : I → ℝ} {x : PiLp 2 H}
    (hsm : IsSmoothOn L f g (prodSet C)) (hC : ∀ i ∈ J, Convex ℝ (C i))
    (hlmo : ∀ i ∈ J, IsCoordLMO (C i) (lmo i)) (hx : x ∈ prodSet C)
    (hγ : ∀ i ∈ J, γ i ∈ Icc (0 : ℝ) 1) : f (bcfwNext lmo g J γ x) - f x ≤
      ∑ i ∈ J, (γ i * ⟪g x i, lmo i (g x i) - x i⟫ +
        L / 2 * γ i ^ 2 * ‖lmo i (g x i) - x i‖ ^ 2) := by
  have hquad := isSmoothOn_iff.1 hsm x hx _ (bcfwNext_mem_prodSet (g := g) hC hlmo hx hγ)
  have hinn : ⟪g x, bcfwNext lmo g J γ x - x⟫ =
      ∑ i ∈ J, γ i * ⟪g x i, lmo i (g x i) - x i⟫ := by
    rw [show bcfwNext lmo g J γ x - x = -(x - bcfwNext lmo g J γ x) by abel, inner_neg_right,
      inner_sub_bcfwNext, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show lmo i (g x i) - x i = -(x i - lmo i (g x i)) by abel, inner_neg_right]; ring
  have hnorm : L / 2 * ‖bcfwNext lmo g J γ x - x‖ ^ 2 =
      ∑ i ∈ J, L / 2 * γ i ^ 2 * ‖lmo i (g x i) - x i‖ ^ 2 := by
    rw [norm_sub_rev, norm_sub_bcfwNext_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]; ring
  rw [hinn, hnorm, ← Finset.sum_add_distrib] at hquad; exact hquad
/-- Formula for `coordShortStep` via `partialFWGap C g {i} x` when `x i ≠ lmo i (g x i)`. -/
theorem coordShortStep_of_ne {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i}
    {g : PiLp 2 H → PiLp 2 H} {M : ℝ} {x : PiLp 2 H} {i : I}
    (hlmo : IsCoordLMO (C i) (lmo i)) (hne : x i ≠ lmo i (g x i)) :
    coordShortStep lmo g M x i =
      min 1 (partialFWGap C g {i} x / (M * ‖x i - lmo i (g x i)‖ ^ 2)) := by
  rw [partialFWGap_singleton_eq_inner_coordLMO hlmo, coordShortStep_of_ne_inner lmo g M hne]
/-- Coordinatewise short-step optimality of `coordShortStep lmo g M x i` over `γ ∈ [0, 1]`. -/
theorem isMinOn_coordShortStep {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i}
    {g : PiLp 2 H → PiLp 2 H} {M : ℝ} {x : PiLp 2 H} {i : I}
    (hlmo : IsCoordLMO (C i) (lmo i)) (hx : x i ∈ C i) (hM : 0 < M) :
    IsMinOn
      (fun γ : ℝ ↦ -γ * partialFWGap C g {i} x + γ ^ 2 * (M / 2) * ‖lmo i (g x i) - x i‖ ^ 2)
      (Icc 0 1) (coordShortStep lmo g M x i) := by
  have hmin := Optimization.isMinOn_shortStepCoeff (x := ⟪g x i, x i - lmo i (g x i)⟫) (M := M)
    (d := ‖x i - lmo i (g x i)‖ ^ 2) (inner_sub_coordLMO_nonneg hlmo hx) hM (sq_nonneg _)
  rw [isMinOn_iff] at hmin ⊢; intro γ hγ
  rw [partialFWGap_singleton_eq_inner_coordLMO hlmo g x, norm_sub_rev (lmo i (g x i)) (x i),
    coordShortStep_def]
  linarith [hmin γ hγ]
/-- Curvature-displacement dominance for a short-step update `shortStepNext lmo g J M x`. -/
theorem mul_norm_sub_shortStepNext_sq_le {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i}
    {g : PiLp 2 H → PiLp 2 H} {J : Finset I} {M : ℝ} {x : PiLp 2 H}
    (hlmo : ∀ i ∈ J, IsCoordLMO (C i) (lmo i)) (hx : x ∈ prodSet C) (hM : 0 < M) :
    M * ‖x - shortStepNext lmo g J M x‖ ^ 2 ≤ ⟪g x, x - shortStepNext lmo g J M x⟫ := by
  rw [shortStepNext_def, norm_sub_bcfwNext_sq, inner_sub_bcfwNext, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hle := Optimization.mul_sq_shortStepCoeff_le (M := M) (d := ‖x i - lmo i (g x i)‖ ^ 2)
    (inner_sub_coordLMO_nonneg (hlmo i hi) (c := g x i) (mem_prodSet_iff.1 hx i)) hM (sq_nonneg _)
  rw [coordShortStep_def]; linarith
/-- Per-iteration composite progress `P_t` combining active descent and complement variation. -/
def progressP (g : PiLp 2 H → PiLp 2 H) (blocks : ℕ → Finset I) (M : ℕ → ℝ)
    (x : ℕ → PiLp 2 H) (t : ℕ) : ℝ := by
  classical
  exact ⟪g (x t), x t - x (t + 1)⟫ - M (t + 1) * ‖x t - x (t + 1)‖ ^ 2 / 2 +
    ‖blockProj (Finset.univ \ blocks t) (g (x t) - g (x (t + 1)))‖ ^ 2 / (2 * M (t + 1))
/-- Defining formula for `progressP` given decidable equality on `I`. -/
theorem progressP_def [DecidableEq I] (g : PiLp 2 H → PiLp 2 H) (blocks : ℕ → Finset I)
    (M : ℕ → ℝ) (x : ℕ → PiLp 2 H) (t : ℕ) : progressP g blocks M x t =
      ⟪g (x t), x t - x (t + 1)⟫ - M (t + 1) * ‖x t - x (t + 1)‖ ^ 2 / 2 +
        ‖blockProj (Finset.univ \ blocks t) (g (x t) - g (x (t + 1)))‖ ^ 2 / (2 * M (t + 1)) := by
  unfold progressP; congr!
/-- Multi-step extra Frank–Wolfe gap `A_t` accumulated over reactivated window coordinates. -/
def extraGap (C : ∀ i, Set (H i)) (g : PiLp 2 H → PiLp 2 H) (blocks : ℕ → Finset I) (K : ℕ)
    (x : ℕ → PiLp 2 H) (t : ℕ) : ℝ := by
  classical
  exact ∑ k ∈ Finset.Ico 1 K, partialFWGap C g
    (blocks (t + k - 1) ∩ (Finset.Ico k K).biUnion (fun j ↦ blocks (t + j))) (x (t + k))
/-- Defining formula for `extraGap` given decidable equality on `I`. -/
theorem extraGap_def [DecidableEq I] (C : ∀ i, Set (H i)) (g : PiLp 2 H → PiLp 2 H)
    (blocks : ℕ → Finset I) (K : ℕ) (x : ℕ → PiLp 2 H) (t : ℕ) : extraGap C g blocks K x t =
      ∑ k ∈ Finset.Ico 1 K, partialFWGap C g
        (blocks (t + k - 1) ∩ (Finset.Ico k K).biUnion (fun j ↦ blocks (t + j))) (x (t + k)) := by
  unfold extraGap; congr!
/-- Closed-interval `Finset.Icc 1 (K - 1)` representation of `extraGap` when `1 ≤ K`. -/
theorem extraGap_eq_sum_Icc [DecidableEq I] (C : ∀ i, Set (H i)) (g : PiLp 2 H → PiLp 2 H)
    (blocks : ℕ → Finset I) {K : ℕ} (hK : 1 ≤ K) (x : ℕ → PiLp 2 H) (t : ℕ) :
    extraGap C g blocks K x t = ∑ k ∈ Finset.Icc 1 (K - 1), partialFWGap C g
      (blocks (t + k - 1) ∩ (Finset.Icc k (K - 1)).biUnion (fun j ↦ blocks (t + j)))
      (x (t + k)) := by
  have hIco : ∀ a : ℕ, Finset.Ico a K = Finset.Icc a (K - 1) := fun a ↦ by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [extraGap_def, hIco 1]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hIco k]
/-- On an empty window `K = 0`, `extraGap` vanishes. -/
@[simp, grind =] theorem extraGap_zero (C : ∀ i, Set (H i)) (g : PiLp 2 H → PiLp 2 H)
    (blocks : ℕ → Finset I) (x : ℕ → PiLp 2 H) (t : ℕ) :
    extraGap C g blocks 0 x t = 0 := by classical rw [extraGap_def]; simp
/-- On a single-step window `K = 1`, `extraGap` vanishes. -/
@[simp, grind =] theorem extraGap_one (C : ∀ i, Set (H i)) (g : PiLp 2 H → PiLp 2 H)
    (blocks : ℕ → Finset I) (x : ℕ → PiLp 2 H) (t : ℕ) :
    extraGap C g blocks 1 x t = 0 := by classical rw [extraGap_def]; simp
/-- Nonnegativity of `extraGap` for bounded coordinate sets and feasible window iterates. -/
theorem extraGap_nonneg {C : ∀ i, Set (H i)} {g : PiLp 2 H → PiLp 2 H} {blocks : ℕ → Finset I}
    {K : ℕ} {x : ℕ → PiLp 2 H} {t : ℕ} (hC_bdd : ∀ i, Bornology.IsBounded (C i))
    (hx : ∀ k < K, x (t + k) ∈ prodSet C) : 0 ≤ extraGap C g blocks K x t := by
  classical rw [extraGap_def]
  exact Finset.sum_nonneg fun k hk ↦
    partialFWGap_nonneg (fun i _ ↦ hC_bdd i) g (hx k (Finset.mem_Ico.1 hk).2)
/-- When active blocks within `[t, t + K)` are pairwise disjoint, `extraGap` vanishes. -/
theorem extraGap_eq_zero_of_disjoint (C : ∀ i, Set (H i)) (g : PiLp 2 H → PiLp 2 H)
    {blocks : ℕ → Finset I} {K : ℕ} (x : ℕ → PiLp 2 H) {t : ℕ}
    (hdisj : ∀ i < K, ∀ j < K, i < j → Disjoint (blocks (t + i)) (blocks (t + j))) :
    extraGap C g blocks K x t = 0 := by
  classical
  rw [extraGap_def]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  obtain ⟨hk1, hkK⟩ := Finset.mem_Ico.1 hk
  have hempty : blocks (t + k - 1) ∩ (Finset.Ico k K).biUnion (fun j ↦ blocks (t + j)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
    rw [Finset.mem_inter, Finset.mem_biUnion] at ha
    obtain ⟨ha_prev, j, hj, ha_next⟩ := ha; obtain ⟨_, hjK⟩ := Finset.mem_Ico.1 hj
    rw [show t + k - 1 = t + (k - 1) by omega] at ha_prev
    exact Finset.disjoint_left.1 (hdisj (k - 1) (by omega) j hjK (by omega)) ha_prev ha_next
  rw [hempty, partialFWGap_empty]
private lemma norm_blockProj_sub_blockLMO_sq (lmo : ∀ i, H i → H i) (J : Finset I)
    (x c : PiLp 2 H) :
    ‖blockProj J x - blockLMO lmo J c‖ ^ 2 = ∑ i ∈ J, ‖x i - lmo i (c i)‖ ^ 2 := by
  rw [← show blockProj J (blockProj J x - blockLMO lmo J c) = blockProj J x - blockLMO lmo J c
      by ext i; by_cases hi : i ∈ J <;> simp [hi], norm_blockProj_sq]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
/-- Active-block Huber perspective lower bound on the quadratic short-step gain over `J`. -/
theorem huberPerspective_partialFWGap_le_shortStepNext_quad {C : ∀ i, Set (H i)}
    {lmo : ∀ i, H i → H i} {g : PiLp 2 H → PiLp 2 H} {J : Finset I} {M : ℝ} {x : PiLp 2 H}
    (hM : 0 < M) (hlmo : ∀ i ∈ J, IsCoordLMO (C i) (lmo i)) (hx : x ∈ prodSet C) :
    Optimization.huberPerspective (partialFWGap C g J x)
        (M * ‖blockProj J x - blockLMO lmo J (g x)‖ ^ 2) ≤
      ⟪g x, x - shortStepNext lmo g J M x⟫ - M * ‖x - shortStepNext lmo g J M x‖ ^ 2 / 2 := by
  have hsum_quad : ⟪g x, x - shortStepNext lmo g J M x⟫ -
      M * ‖x - shortStepNext lmo g J M x‖ ^ 2 / 2 = ∑ i ∈ J, Optimization.huberPerspective
        ⟪g x i, x i - lmo i (g x i)⟫ (M * ‖x i - lmo i (g x i)‖ ^ 2) := by
    rw [← blockProj_sub_shortStepNext lmo g J M x, inner_blockProj_right, norm_blockProj_sq,
      Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi ↦
      coord_quad_eq_huberPerspective hM (hlmo i hi) (mem_prodSet_iff.1 hx i) hi
  rw [hsum_quad, partialFWGap_eq_sum_inner_coordLMO hlmo, norm_blockProj_sub_blockLMO_sq,
    Finset.mul_sum]
  exact Optimization.huberPerspective_sum_le J _ _ (fun _ _ ↦ mul_nonneg hM.le (sq_nonneg _))
    fun i _ hbi ↦ by
      rw [norm_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 hbi).resolve_left hM.ne')),
        inner_zero_right]
/-- **Single-step Huber progress bound** for any disjoint auxiliary block `J`. -/
theorem huberPerspective_le_progressP_of_disjoint [DecidableEq I] {C : ∀ i, Set (H i)}
    {lmo : ∀ i, H i → H i} {g : PiLp 2 H → PiLp 2 H} {blocks : ℕ → Finset I} {M : ℕ → ℝ}
    {x : ℕ → PiLp 2 H} {t : ℕ} {J : Finset I}
    (hstep : x (t + 1) = shortStepNext lmo g (blocks t) (M (t + 1)) (x t)) (hM : 0 < M (t + 1))
    (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hx : x t ∈ prodSet C) (hJ : Disjoint J (blocks t)) :
    Optimization.huberPerspective
        |partialFWGap C g (blocks t ∪ J) (x t) -
          ⟪blockProj J (g (x (t + 1))), blockProj J (x t) - blockLMO lmo J (g (x t))⟫|
        (M (t + 1) *
          ‖blockProj (blocks t ∪ J) (x t) - blockLMO lmo (blocks t ∪ J) (g (x t))‖ ^ 2) ≤
      progressP g blocks M x t := by
  set I_t := blocks t; set M₁ := M (t + 1)
  set uJ := blockProj J (x t) - blockLMO lmo J (g (x t))
  set dgJ := blockProj J (g (x t) - g (x (t + 1)))
  have hsub_compl : J ⊆ Finset.univ \ I_t := fun i hi ↦
    Finset.mem_sdiff.2 ⟨Finset.mem_univ i, Finset.disjoint_left.1 hJ hi⟩
  have hA : Optimization.huberPerspective (partialFWGap C g I_t (x t))
      (M₁ * ‖blockProj I_t (x t) - blockLMO lmo I_t (g (x t))‖ ^ 2) ≤
      ⟪g (x t), x t - x (t + 1)⟫ - M₁ * ‖x t - x (t + 1)‖ ^ 2 / 2 :=
    hstep ▸ huberPerspective_partialFWGap_le_shortStepNext_quad hM (fun i _ ↦ hlmo i) hx
  have hB : Optimization.huberPerspective |⟪dgJ, uJ⟫| (M₁ * ‖uJ‖ ^ 2) ≤
      ‖blockProj (Finset.univ \ I_t) (g (x t) - g (x (t + 1)))‖ ^ 2 / (2 * M₁) := by
    rcases eq_or_lt_of_le (sq_nonneg ‖uJ‖) with hd0 | hd_pos
    · rw [← hd0, mul_zero, Optimization.huberPerspective_zero_right]; positivity
    · have hu_ne : ‖uJ‖ ≠ 0 := fun h0 ↦ hd_pos.ne' (by simp [h0])
      refine (Optimization.huberPerspective_le_sq_div (mul_pos hM hd_pos) |⟪dgJ, uJ⟫|).trans ?_
      have hcs : |⟪dgJ, uJ⟫| ^ 2 ≤ ‖dgJ‖ ^ 2 * ‖uJ‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm dgJ uJ) 2
      have hdiv : |⟪dgJ, uJ⟫| ^ 2 / (2 * (M₁ * ‖uJ‖ ^ 2)) ≤ ‖dgJ‖ ^ 2 / (2 * M₁) :=
        (div_le_div_of_nonneg_right hcs (by positivity)).trans_eq (by field_simp [hM.ne', hu_ne])
      exact hdiv.trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_blockProj_mono hsub_compl _) 2) (by positivity))
  have hadd : Optimization.huberPerspective (partialFWGap C g I_t (x t) + |⟪dgJ, uJ⟫|)
        (M₁ * ‖blockProj I_t (x t) - blockLMO lmo I_t (g (x t))‖ ^ 2 + M₁ * ‖uJ‖ ^ 2) ≤
      progressP g blocks M x t := by
    refine (Optimization.huberPerspective_add_le (mul_nonneg hM.le (sq_nonneg _))
      (mul_nonneg hM.le (sq_nonneg _)) (fun h0 ↦ ?_) (fun h0 ↦ ?_)).trans
      (by rw [progressP_def]; linarith)
    · rw [partialFWGap_eq_inner_apply_of_isBlockLMO (isBlockLMO_blockLMO fun i _ ↦ hlmo i),
        norm_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left hM.ne')),
        inner_zero_right]
    · rw [norm_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left hM.ne')),
        inner_zero_right, abs_zero]
  have hcurv : M₁ * ‖blockProj I_t (x t) - blockLMO lmo I_t (g (x t))‖ ^ 2 + M₁ * ‖uJ‖ ^ 2 =
      M₁ * ‖blockProj (I_t ∪ J) (x t) - blockLMO lmo (I_t ∪ J) (g (x t))‖ ^ 2 := by
    rw [← mul_add, norm_blockProj_sub_blockLMO_sq, norm_blockProj_sub_blockLMO_sq,
      norm_blockProj_sub_blockLMO_sq, Finset.sum_union hJ.symm]
  have hgap_split : partialFWGap C g (I_t ∪ J) (x t) - ⟪blockProj J (g (x (t + 1))), uJ⟫ =
      partialFWGap C g I_t (x t) + ⟪dgJ, uJ⟫ := by
    rw [partialFWGap_eq_sum_inner_coordLMO (fun i _ ↦ hlmo i), Finset.sum_union hJ.symm,
      ← partialFWGap_eq_sum_inner_coordLMO (fun i _ ↦ hlmo i),
      ← partialFWGap_eq_sum_inner_coordLMO (fun i _ ↦ hlmo i),
      partialFWGap_eq_inner_apply_of_isBlockLMO (J := J) (isBlockLMO_blockLMO fun i _ ↦ hlmo i)]
    linarith [show ⟪blockProj J (g (x t)), uJ⟫ - ⟪blockProj J (g (x (t + 1))), uJ⟫ = ⟪dgJ, uJ⟫ by
      rw [← inner_sub_left, ← blockProj_sub]]
  have hgap_nn : 0 ≤ partialFWGap C g I_t (x t) := by
    rw [partialFWGap_eq_sum_inner_coordLMO (fun i _ ↦ hlmo i)]
    exact Finset.sum_nonneg fun i _ ↦ inner_sub_coordLMO_nonneg (hlmo i) (mem_prodSet_iff.1 hx i)
  have habs : |partialFWGap C g (I_t ∪ J) (x t) - ⟪blockProj J (g (x (t + 1))), uJ⟫| ≤
      partialFWGap C g I_t (x t) + |⟪dgJ, uJ⟫| := by
    rw [hgap_split]; exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hgap_nn])
  rw [← hcurv]; exact (Optimization.huberPerspective_mono_left (abs_nonneg _) habs).trans hadd
/-- **Single-step Huber progress bound** for any subset `J ⊆ Finset.univ \ blocks t`. -/
theorem huberPerspective_le_progressP [DecidableEq I] {C : ∀ i, Set (H i)}
    {lmo : ∀ i, H i → H i} {g : PiLp 2 H → PiLp 2 H} {blocks : ℕ → Finset I} {M : ℕ → ℝ}
    {x : ℕ → PiLp 2 H} {t : ℕ} {J : Finset I}
    (hstep : x (t + 1) = shortStepNext lmo g (blocks t) (M (t + 1)) (x t)) (hM : 0 < M (t + 1))
    (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hx : x t ∈ prodSet C)
    (hJ : J ⊆ Finset.univ \ blocks t) :
    Optimization.huberPerspective
        |partialFWGap C g (blocks t ∪ J) (x t) -
          ⟪blockProj J (g (x (t + 1))), blockProj J (x t) - blockLMO lmo J (g (x t))⟫|
        (M (t + 1) *
          ‖blockProj (blocks t ∪ J) (x t) - blockLMO lmo (blocks t ∪ J) (g (x t))‖ ^ 2) ≤
      progressP g blocks M x t :=
  huberPerspective_le_progressP_of_disjoint hstep hM hlmo hx
    (Finset.disjoint_left.2 fun _ hi ↦ (Finset.mem_sdiff.1 (hJ hi)).2)
/-- Nonnegativity of `progressP` along any short-step update with `0 < M (t + 1)`. -/
theorem progressP_nonneg {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i} {g : PiLp 2 H → PiLp 2 H}
    {blocks : ℕ → Finset I} {M : ℕ → ℝ} {x : ℕ → PiLp 2 H} {t : ℕ}
    (hstep : x (t + 1) = shortStepNext lmo g (blocks t) (M (t + 1)) (x t)) (hM : 0 < M (t + 1))
    (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hx : x t ∈ prodSet C) :
    0 ≤ progressP g blocks M x t := by
  classical
  exact (Optimization.huberPerspective_nonneg _ _).trans
    (huberPerspective_le_progressP_of_disjoint (J := ∅) hstep hM hlmo hx
      (Finset.disjoint_empty_left _))
/-- **`K`-step Huber progress bound** lower-bounding `∑ k ∈ range K, progressP ... (t + k)` by
the Huber perspective at the window union gap plus `extraGap`. -/
theorem huberPerspective_le_sum_progressP [DecidableEq I] {C : ∀ i, Set (H i)}
    {lmo : ∀ i, H i → H i} {g : PiLp 2 H → PiLp 2 H} {blocks : ℕ → Finset I} {M : ℕ → ℝ}
    {x : ℕ → PiLp 2 H} {K t : ℕ} (hK : 0 < K) (hM : ∀ k ∈ Finset.Icc 1 K, 0 < M (t + k))
    (hstep : ∀ k < K,
      x (t + k + 1) = shortStepNext lmo g (blocks (t + k)) (M (t + k + 1)) (x (t + k)))
    (hC_ne : ∀ i, (C i).Nonempty) (hC_bdd : ∀ i, Bornology.IsBounded (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i))
    (hx : x t ∈ prodSet C) :
    Optimization.huberPerspective
        (partialFWGap C g ((Finset.range K).biUnion (fun k ↦ blocks (t + k))) (x t) +
          extraGap C g blocks K x t)
        (∑ k ∈ Finset.Icc 1 K, M (t + k) * fullDiam C ^ 2) ≤
      ∑ k ∈ Finset.range K, progressP g blocks M x (t + k) := by
  have hx_mem : ∀ k ≤ K, x (t + k) ∈ prodSet C := fun k hk ↦ by
    induction k with | zero => simpa using hx | succ m ih =>
      rw [show t + (m + 1) = t + m + 1 by omega, hstep m (by omega)]
      exact shortStepNext_mem_prodSet (fun i _ ↦ hC_conv i) (fun i _ ↦ hlmo i)
        (hM (m + 1) (Finset.mem_Icc.2 ⟨by omega, hk⟩)) (ih (by omega))
  rcases eq_or_lt_of_le (fullDiam_nonneg C) with hD0 | hD_pos
  · simp only [← hD0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero, Optimization.huberPerspective_zero_right]
    exact Finset.sum_nonneg fun k hk ↦ progressP_nonneg (hstep k (Finset.mem_range.1 hk))
      (hM (k + 1) (Finset.mem_Icc.2 ⟨by omega, Finset.mem_range.1 hk⟩)) hlmo
      (hx_mem k (Finset.mem_range.1 hk).le)
  · let J : ℕ → Finset I := fun k ↦ (Finset.Ico k K).biUnion (fun j ↦ blocks (t + j))
    let J' : ℕ → Finset I := fun k ↦ J k \ blocks (t + k)
    let gTerm : ℕ → ℝ := fun k ↦ partialFWGap C g (J k) (x (t + k)) -
      ⟪blockProj (J' k) (g (x (t + k + 1))),
        blockProj (J' k) (x (t + k)) - blockLMO lmo (J' k) (g (x (t + k)))⟫
    have hJ0 : J 0 = (Finset.range K).biUnion (fun k ↦ blocks (t + k)) := by
      simp [J, Nat.Ico_zero_eq_range]
    have hJK : J K = ∅ := by simp [J]
    have hJ_union : ∀ k < K, blocks (t + k) ∪ J' k = J k := fun k hk ↦
      Finset.union_sdiff_of_subset
        (Finset.subset_biUnion_of_mem (fun j ↦ blocks (t + j)) (Finset.mem_Ico.2 ⟨le_rfl, hk⟩))
    have hJ'_eq : ∀ k < K, J' k = J (k + 1) \ blocks (t + k) := fun k _ ↦ by
      have hsplit : Finset.Ico k K = insert k (Finset.Ico (k + 1) K) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      simp only [J', J, hsplit, Finset.biUnion_insert]
      ext i; by_cases hi : i ∈ blocks (t + k) <;> simp [hi]
    have hstep_bound : ∀ k ∈ Finset.range K,
        Optimization.huberPerspective |gTerm k| (M (t + k + 1) * fullDiam C ^ 2) ≤
          progressP g blocks M x (t + k) := by
      intro k hk; have hkK : k < K := Finset.mem_range.1 hk
      have hMk : 0 < M (t + k + 1) := hM (k + 1) (Finset.mem_Icc.2 ⟨by omega, hkK⟩)
      have hp := huberPerspective_le_progressP_of_disjoint (J := J' k) (hstep k hkK) hMk hlmo
        (hx_mem k hkK.le) disjoint_sdiff_self_left
      rw [hJ_union k hkK] at hp
      refine (huberPerspective_anti_right_of_zero (mul_nonneg hMk.le (sq_nonneg _))
        (fun h0 ↦ ?_) ?_).trans hp
      · have hu : blockProj (J k) (x (t + k)) - blockLMO lmo (J k) (g (x (t + k))) = 0 :=
          norm_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left hMk.ne'))
        have hu' : blockProj (J' k) (x (t + k)) - blockLMO lmo (J' k) (g (x (t + k))) = 0 := by
          have hproj := congr_arg (blockProj (J' k)) hu
          rwa [blockProj_zero, blockProj_sub, blockProj_blockProj, blockProj_blockLMO,
            Finset.inter_eq_left.2 (Finset.sdiff_subset : J' k ⊆ J k)] at hproj
        simp only [gTerm,
          partialFWGap_eq_inner_apply_of_isBlockLMO (isBlockLMO_blockLMO fun i _ ↦ hlmo i),
          hu, hu', inner_zero_right, sub_self, abs_zero]
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le_fullDiam_of_mem_partialProdSet hC_ne hC_bdd
            (blockProj_mem_partialProdSet (J k) (hx_mem k hkK.le))
            (blockLMO_mem_partialProdSet (fun i _ ↦ hlmo i) (g (x (t + k))))) 2) hMk.le
    have hcurv_sum : ∑ k ∈ Finset.range K, M (t + k + 1) * fullDiam C ^ 2 =
        ∑ k ∈ Finset.Icc 1 K, M (t + k) * fullDiam C ^ 2 :=
      Finset.sum_bij (fun k _ ↦ k + 1)
        (fun _ hk ↦ Finset.mem_Icc.2 ⟨by omega, Finset.mem_range.1 hk⟩) (by intros; omega)
        (fun b hb ↦ by obtain ⟨_, _⟩ := Finset.mem_Icc.1 hb; exact
          ⟨b - 1, Finset.mem_range.2 (by omega), by omega⟩)
        fun k _ ↦ by rw [show t + (k + 1) = t + k + 1 by omega]
    have hgTerm_rw : ∀ k < K,
        partialFWGap C g (J k) (x (t + k)) - partialFWGap C g (J' k) (x (t + k + 1)) ≤
          gTerm k := fun k hkK ↦ by
      have hgap_next := partialFWGap_eq_inner_apply_of_isBlockLMO (C := C) (J := J' k)
        (isBlockLMO_blockLMO fun i _ ↦ hlmo i) g (x (t + k + 1))
      rw [hstep k hkK, blockProj_sdiff_shortStepNext, ← hstep k hkK] at hgap_next
      have hlmo_min := inner_blockLMO_le (C := C) (J := J' k) (fun i _ ↦ hlmo i)
        (g (x (t + k + 1))) (blockLMO_mem_partialProdSet (fun i _ ↦ hlmo i) (g (x (t + k))))
      linarith [show gTerm k -
          (partialFWGap C g (J k) (x (t + k)) - partialFWGap C g (J' k) (x (t + k + 1))) =
          ⟪blockProj (J' k) (g (x (t + k + 1))), blockLMO lmo (J' k) (g (x (t + k)))⟫ -
            ⟪blockProj (J' k) (g (x (t + k + 1))), blockLMO lmo (J' k) (g (x (t + k + 1)))⟫ by
        simp only [gTerm, hgap_next, inner_sub_right]; ring]
    have htele : partialFWGap C g (J 0) (x t) + extraGap C g blocks K x t =
        ∑ k ∈ Finset.range K,
          (partialFWGap C g (J k) (x (t + k)) - partialFWGap C g (J' k) (x (t + k + 1))) := by
      have hsplit1 : ∑ k ∈ Finset.range K, partialFWGap C g (J k) (x (t + k)) =
          partialFWGap C g (J 0) (x t) +
            ∑ k ∈ Finset.Ico 1 K, partialFWGap C g (J k) (x (t + k)) := by
        rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hK]; simp
      have hsplit2 : ∑ k ∈ Finset.range K, partialFWGap C g (J' k) (x (t + k + 1)) =
          ∑ k ∈ Finset.Ico 1 K, partialFWGap C g (J k \ blocks (t + k - 1)) (x (t + k)) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
        rw [Finset.sum_range_succ, hJ'_eq m (Nat.lt_succ_self m), hJK, Finset.empty_sdiff,
          partialFWGap_empty, add_zero]
        refine Finset.sum_bij (fun k _ ↦ k + 1)
          (fun _ hk ↦ Finset.mem_Ico.2 ⟨by omega, Nat.succ_lt_succ (Finset.mem_range.1 hk)⟩)
          (by intros; omega)
          (fun b hb ↦ by obtain ⟨_, _⟩ := Finset.mem_Ico.1 hb; exact
            ⟨b - 1, Finset.mem_range.2 (by omega), by omega⟩)
          fun k hk ↦ by
            rw [hJ'_eq k (Nat.lt_succ_of_lt (Finset.mem_range.1 hk)),
              show t + (k + 1) - 1 = t + k by omega, show t + (k + 1) = t + k + 1 by omega]
      rw [Finset.sum_sub_distrib, hsplit1, hsplit2, add_sub_assoc, extraGap_def]
      congr 1; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦
        (partialFWGap_sub_sdiff hC_ne hC_bdd g (J k) (blocks (t + k - 1)) (x (t + k))).symm
    have hgap_le : partialFWGap C g ((Finset.range K).biUnion (fun k ↦ blocks (t + k))) (x t) +
        extraGap C g blocks K x t ≤ ∑ k ∈ Finset.range K, |gTerm k| := by
      rw [← hJ0, htele]; exact Finset.sum_le_sum fun k hk ↦
        (hgTerm_rw k (Finset.mem_range.1 hk)).trans (le_abs_self _)
    have hgap_nn :
        0 ≤ partialFWGap C g ((Finset.range K).biUnion (fun k ↦ blocks (t + k))) (x t) +
          extraGap C g blocks K x t :=
      add_nonneg (partialFWGap_nonneg (fun i _ ↦ hC_bdd i) g hx)
        (extraGap_nonneg hC_bdd fun k hk ↦ hx_mem k hk.le)
    have hsubadd := Optimization.huberPerspective_sum_le_of_pos (Finset.range K)
      (fun k ↦ |gTerm k|) (fun k ↦ M (t + k + 1) * fullDiam C ^ 2) fun k hk ↦
      mul_pos (hM (k + 1) (Finset.mem_Icc.2 ⟨by omega, Finset.mem_range.1 hk⟩))
        (sq_pos_of_pos hD_pos)
    rw [hcurv_sum] at hsubadd
    exact (Optimization.huberPerspective_mono_left hgap_nn hgap_le).trans
      (hsubadd.trans (Finset.sum_le_sum hstep_bound))
/-- **`K`-step full-gap Huber progress bound** under `IsBlockIterative K blocks`. -/
theorem huberPerspective_fwGap_le_sum_progressP {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i}
    {g : PiLp 2 H → PiLp 2 H} {blocks : ℕ → Finset I} {M : ℕ → ℝ} {x : ℕ → PiLp 2 H}
    {K t : ℕ} (hbi : IsBlockIterative K blocks) (hM : ∀ k ∈ Finset.Icc 1 K, 0 < M (t + k))
    (hstep : ∀ k < K,
      x (t + k + 1) = shortStepNext lmo g (blocks (t + k)) (M (t + k + 1)) (x (t + k)))
    (hC_ne : ∀ i, (C i).Nonempty) (hC_bdd : ∀ i, Bornology.IsBounded (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i))
    (hx : x t ∈ prodSet C) :
    Optimization.huberPerspective (fwGap C g (x t) + extraGap C g blocks K x t)
        (∑ k ∈ Finset.Icc 1 K, M (t + k) * fullDiam C ^ 2) ≤
      ∑ k ∈ Finset.range K, progressP g blocks M x (t + k) := by
  classical
  obtain ⟨hK, huniv⟩ := isBlockIterative_iff_biUnion.1 hbi
  simpa [huniv t, partialFWGap_univ] using
    huberPerspective_le_sum_progressP hK hM hstep hC_ne hC_bdd hC_conv hlmo hx
/-- **Coordinate-slice primal progress interpretation of `extraGap`:** each reactivated-block
slice improvement is nonnegative and their window sum is bounded above by `extraGap`. -/
theorem sum_sub_sInf_blockSlice_le_extraGap [DecidableEq I] {C : ∀ i, Set (H i)}
    (hC_comp : ∀ i, IsCompact (C i)) {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    (hf_conv : ConvexOn ℝ (prodSet C) f) (hg : HasGradOn f g (prodSet C))
    (blocks : ℕ → Finset I) (K : ℕ) {x : ℕ → PiLp 2 H} {t : ℕ}
    (hx : ∀ k < K, x (t + k) ∈ prodSet C) :
    (∀ k ∈ Finset.Ico 1 K, 0 ≤ f (x (t + k)) - sInf (f '' blockSlice C
        (blocks (t + k - 1) ∩ (Finset.Ico k K).biUnion (fun j ↦ blocks (t + j))) (x (t + k)))) ∧
      ∑ k ∈ Finset.Ico 1 K, (f (x (t + k)) - sInf (f '' blockSlice C
        (blocks (t + k - 1) ∩ (Finset.Ico k K).biUnion (fun j ↦ blocks (t + j))) (x (t + k)))) ≤
        extraGap C g blocks K x t :=
  ⟨fun k hk ↦ (sub_sInf_blockSlice_le_partialFWGap hC_comp hf_conv hg _
      (hx k (Finset.mem_Ico.1 hk).2)).1,
    extraGap_def C g blocks K x t ▸ Finset.sum_le_sum fun k hk ↦
      (sub_sInf_blockSlice_le_partialFWGap hC_comp hf_conv hg _ (hx k (Finset.mem_Ico.1 hk).2)).2⟩
end AmbientProgress

end Papers.arxiv_2409_06931
end
end
