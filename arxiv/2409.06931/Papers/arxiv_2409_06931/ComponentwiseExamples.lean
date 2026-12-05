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

public import Papers.arxiv_2409_06931.GenericProgress
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Convergent Componentwise Step-Size Counterexamples and Periodic Refresh Schedules

Counterexamples showing that full-block coordinatewise exact line search and coordinatewise
short-steps using single-coordinate smoothness constants can oscillate indefinitely without
converging in objective value on a smooth convex problem over `[-1, 1]²`, together with the
block-iterativeness of periodic full-refresh parallel-lazy activation schedules under standard
Lean axioms.

## Main declarations

* `twoCoordBoxSet`, `sumSqObj`, `sumSqGrad`, `twoCoordBoxLMO`, `oscillatingIter`: the concrete
  two-coordinate box `[-1, 1]²`, smooth convex objective `(x₀ + x₁)²` with sharp global
  smoothness constant `L = 4` and minimum value `0` along `x₀ = -x₁`, coordinatewise linear
  minimization oracle, and oscillating trajectory `((-1)^t, (-1)^t)`.
* `IsCoordLineSearchStep`, `bcfwNext_univ_coordLineSearch_sumSqObj`,
  `isBCFWSeq_coordLineSearch_sumSqObj_reflect`, `isCoordLineSearchStep_oscillatingIter_iff`,
  `not_tendsto_sumSqObj_oscillatingIter`: componentwise line-search step predicate, reflection
  law `(x₀, x₁) ↦ (-x₁, -x₀)`, unique unit step along `oscillatingIter`, and non-convergence to
  the optimal value `0`.
* `lipschitz_coord_sumSqGrad`, `sumSqObj_add_singleBlock_sub_le`,
  `shortStepBCFWIter_two_eq_oscillatingIter`, `not_tendsto_sumSqObj_shortStepBCFWIter_two`:
  sharp single-coordinate smoothness constant `βᵢ = 2 < 4` and coincidence of the `β = 2`
  componentwise short-step trajectory with `oscillatingIter`.
* `periodicRefreshBlocks`, `isBlockIterative_periodicRefreshBlocks`,
  `periodicRefreshBlocks_nonempty`: periodic full-refresh activation schedule performing a full
  `Finset.univ` update every `q` iterations and arbitrary lazy subsets otherwise.

## Source correspondence

Sections 1.2 and 4.2 of Gábor Braun, Jannis Halbey,
Sebastian Pokutta, and Zev Woodstock, *Flexible block-iterative analysis for the Frank-Wolfe
algorithm*, `arXiv:2409.06931v3` (`block-arxiv3.tex`):
* Example 1.1 (`\label{ex:nonconv}`, `\eqref{e:19}`, lines 832–862): `twoCoordBoxSet`,
  `sumSqObj`, `sumSqGrad`, `twoCoordBoxLMO`, `oscillatingIter`, `isSmoothOn_four_sumSqObj`,
  `not_isSmoothOn_sumSqObj_of_lt_four`, `isMinOn_sumSqObj_iff`, `sInf_sumSqObj`,
  `IsCoordLineSearchStep`, `bcfwNext_univ_coordLineSearch_sumSqObj`,
  `isBCFWSeq_coordLineSearch_sumSqObj_reflect`, `isCoordLineSearchStep_oscillatingIter_iff`,
  `bcfwNext_oscillatingIter`, `sumSqObj_oscillatingIter`, `not_tendsto_sumSqObj_oscillatingIter`.
* Example 1.2 (`\label{ex:nonconv2}`, lines 864–880): `lipschitz_coord_sumSqGrad`,
  `not_lipschitz_coord_sumSqGrad_of_lt_two`, `sumSqObj_add_singleBlock_sub_le`,
  `not_coord_smooth_sumSqObj_of_lt_two`, `coordShortStep_two_oscillatingIter`,
  `shortStepBCFWIter_two_eq_oscillatingIter`, `sumSqObj_shortStepBCFWIter_two`,
  `not_tendsto_sumSqObj_shortStepBCFWIter_two`.
* Customized parallel-lazy activation schedule `\eqref{e:bx2}` (lines 2648–2654):
  `periodicRefreshBlocks`, `isBlockIterative_periodicRefreshBlocks`,
  `periodicRefreshBlocks_nonempty`.
-/

public section
noncomputable section
open Filter Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2409_06931

/-! ### Concrete two-coordinate box problem and sharp `4`-smoothness -/

/-- Two-coordinate unit interval family `i ↦ [-1, 1]` on `Fin 2`. -/
def twoCoordBoxSet : Fin 2 → Set ℝ := fun _ ↦ Icc (-1 : ℝ) 1
/-- Defining formula for `twoCoordBoxSet`. -/
theorem twoCoordBoxSet_def : twoCoordBoxSet = fun _ ↦ Icc (-1 : ℝ) 1 := by rfl
/-- Coordinate evaluation of `twoCoordBoxSet`. -/
@[simp, grind =] theorem twoCoordBoxSet_apply (i : Fin 2) :
    twoCoordBoxSet i = Icc (-1 : ℝ) 1 := by rfl
/-- Compactness of each factor `twoCoordBoxSet i`. -/
theorem isCompact_twoCoordBoxSet (i : Fin 2) : IsCompact (twoCoordBoxSet i) := by
  rw [twoCoordBoxSet_apply]; exact isCompact_Icc
/-- Boundedness of each factor `twoCoordBoxSet i`. -/
theorem isBounded_twoCoordBoxSet (i : Fin 2) : Bornology.IsBounded (twoCoordBoxSet i) :=
  (isCompact_twoCoordBoxSet i).isBounded
/-- Convexity of each factor `twoCoordBoxSet i`. -/
theorem convex_twoCoordBoxSet (i : Fin 2) : Convex ℝ (twoCoordBoxSet i) := by
  rw [twoCoordBoxSet_apply]; exact convex_Icc (-1) 1
/-- Nonemptiness of each factor `twoCoordBoxSet i`. -/
theorem nonempty_twoCoordBoxSet (i : Fin 2) : (twoCoordBoxSet i).Nonempty := by
  rw [twoCoordBoxSet_apply]; exact nonempty_Icc.2 (by norm_num)

/-- Coupled quadratic objective `x ↦ (x 0 + x 1)²` on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`. -/
def sumSqObj (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) : ℝ := (x 0 + x 1) ^ 2
/-- Defining formula for `sumSqObj`. -/
theorem sumSqObj_def : sumSqObj = fun x ↦ (x 0 + x 1) ^ 2 := by rfl
/-- Evaluation of `sumSqObj` at `x`. -/
@[simp, grind =] theorem sumSqObj_apply (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    sumSqObj x = (x 0 + x 1) ^ 2 := by rfl
/-- Nonnegativity of `sumSqObj`. -/
theorem sumSqObj_nonneg (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) : 0 ≤ sumSqObj x := by
  rw [sumSqObj_apply]; exact sq_nonneg _

/-- Euclidean gradient `x ↦ (2 (x 0 + x 1), 2 (x 0 + x 1))` of `sumSqObj`. -/
def sumSqGrad (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) : PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp 2 fun _ ↦ 2 * (x 0 + x 1)
/-- Defining formula for `sumSqGrad`. -/
theorem sumSqGrad_def (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    sumSqGrad x = WithLp.toLp 2 fun _ ↦ 2 * (x 0 + x 1) := by rfl
/-- Coordinate evaluation of `sumSqGrad x` at `i : Fin 2`. -/
@[simp, grind =] theorem sumSqGrad_apply (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) :
    sumSqGrad x i = 2 * (x 0 + x 1) := by rfl

/-- Coordinatewise linear minimization oracle on `[-1, 1]` sending `c ≥ 0` to `-1` and `c < 0`
to `1`. -/
def twoCoordBoxLMO : ∀ _ : Fin 2, ℝ → ℝ := fun _ c ↦ if 0 ≤ c then -1 else 1
/-- Defining formula for `twoCoordBoxLMO`. -/
theorem twoCoordBoxLMO_def : twoCoordBoxLMO = fun _ c ↦ if 0 ≤ c then -1 else 1 := by rfl
/-- Coordinate evaluation of `twoCoordBoxLMO`. -/
theorem twoCoordBoxLMO_apply (i : Fin 2) (c : ℝ) :
    twoCoordBoxLMO i c = if 0 ≤ c then -1 else 1 := by rfl
/-- Evaluation of `twoCoordBoxLMO` on nonnegative slopes `0 ≤ c`. -/
@[simp, grind =] theorem twoCoordBoxLMO_of_nonneg {c : ℝ} (hc : 0 ≤ c) (i : Fin 2) :
    twoCoordBoxLMO i c = -1 := by
  rw [twoCoordBoxLMO_apply, ite_eq_left_iff.mpr fun h ↦ (h hc).elim]
/-- Evaluation of `twoCoordBoxLMO` on negative slopes `c < 0`. -/
@[simp, grind =] theorem twoCoordBoxLMO_of_neg {c : ℝ} (hc : c < 0) (i : Fin 2) :
    twoCoordBoxLMO i c = 1 := by
  rw [twoCoordBoxLMO_apply, ite_eq_right_iff.mpr fun h ↦ (not_le.2 hc h).elim]
/-- `twoCoordBoxLMO i` is a valid linear minimization oracle on `twoCoordBoxSet i = [-1, 1]`. -/
theorem isCoordLMO_twoCoordBoxLMO (i : Fin 2) :
    IsCoordLMO (twoCoordBoxSet i) (twoCoordBoxLMO i) := by
  rw [isCoordLMO_iff, twoCoordBoxSet_apply]; intro c; rw [twoCoordBoxLMO_apply]; split_ifs with hc
  · refine ⟨by norm_num, fun v hv ↦ ?_⟩
    simp only [RCLike.inner_apply, conj_trivial]; nlinarith [hv.1, hv.2]
  · refine ⟨by norm_num, fun v hv ↦ ?_⟩
    simp only [RCLike.inner_apply, conj_trivial]; nlinarith [hv.1, hv.2]

/-- Oscillating iterate sequence `t ↦ ((-1)^t, (-1)^t)` in `[-1, 1]²`. -/
def oscillatingIter (t : ℕ) : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ) ^ t
/-- Defining formula for `oscillatingIter`. -/
theorem oscillatingIter_def (t : ℕ) :
    oscillatingIter t = WithLp.toLp 2 fun _ ↦ (-1 : ℝ) ^ t := by rfl
/-- Coordinate evaluation of `oscillatingIter t` at `i : Fin 2`. -/
@[simp, grind =] theorem oscillatingIter_apply (t : ℕ) (i : Fin 2) :
    oscillatingIter t i = (-1 : ℝ) ^ t := by rfl

private lemma norm_sq_twoCoord (z : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  have h := norm_blockProj_sq Finset.univ z
  rw [blockProj_univ, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
  exact h

private lemma inner_sumSqGrad (x v : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    ⟪sumSqGrad x, v⟫ = 2 * (x 0 + x 1) * (v 0 + v 1) := by
  have h := inner_blockProj_left Finset.univ (sumSqGrad x) v
  rw [blockProj_univ, Fin.sum_univ_two] at h; rw [h]
  simp only [sumSqGrad_apply, RCLike.inner_apply, conj_trivial]; ring

private lemma sumSqObj_sub_eq (x y : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    sumSqObj y - sumSqObj x = ⟪sumSqGrad x, y - x⟫ + ((y 0 - x 0) + (y 1 - x 1)) ^ 2 := by
  rw [sumSqObj_apply, sumSqObj_apply, inner_sumSqGrad, PiLp.sub_apply, PiLp.sub_apply]; ring

/-- Global Fréchet gradient relation `HasGrad sumSqObj sumSqGrad`. -/
theorem hasGrad_sumSqObj : HasGrad sumSqObj sumSqGrad := by
  rw [hasGrad_iff]; intro x
  let φ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 +
      PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hmul : HasFDerivAt (fun y ↦ φ y * φ y) ((φ x) • φ + (φ x) • φ) x :=
    (φ.hasFDerivAt (x := x)).mul (φ.hasFDerivAt (x := x))
  have hfn : (fun y ↦ φ y * φ y) = sumSqObj := by ext y; simp [φ, sumSqObj_apply, sq]
  have hlin : (φ x) • φ + (φ x) • φ = innerSL ℝ (sumSqGrad x) := by
    ext v; simp only [add_apply, smul_apply, innerSL_apply_apply, φ, PiLp.proj_apply,
      smul_eq_mul, inner_sumSqGrad]; ring
  rwa [hfn, hlin] at hmul

/-- Global convexity of `sumSqObj` on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`. -/
theorem convexOn_sumSqObj : ConvexOn ℝ univ sumSqObj := by
  rw [convexOn_iff_inner_grad_le_sub convex_univ (hasGrad_sumSqObj.hasGradOn univ)]
  intro x _ y _; rw [sumSqObj_sub_eq]; linarith [sq_nonneg ((y 0 - x 0) + (y 1 - x 1))]

/-- Global `4`-Lipschitz continuity of `sumSqGrad` in the Euclidean product norm. -/
theorem lipschitz_sumSqGrad (x y : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    ‖sumSqGrad x - sumSqGrad y‖ ≤ 4 * ‖x - y‖ := by
  have hsq : ‖sumSqGrad x - sumSqGrad y‖ ^ 2 ≤ (4 * ‖x - y‖) ^ 2 := by
    rw [norm_sq_twoCoord, mul_pow, norm_sq_twoCoord]; simp only [PiLp.sub_apply, sumSqGrad_apply]
    nlinarith [sq_nonneg ((x 0 - y 0) - (x 1 - y 1))]
  have h4 : 0 ≤ 4 * ‖x - y‖ := by positivity
  nlinarith [norm_nonneg (sumSqGrad x - sumSqGrad y)]

/-- Global `4`-smoothness of `sumSqObj` with gradient `sumSqGrad`. -/
theorem isSmoothOn_four_sumSqObj : IsSmoothOn 4 sumSqObj sumSqGrad univ := by
  rw [isSmoothOn_iff]; intro x _ y _; rw [sumSqObj_sub_eq, norm_sq_twoCoord]
  simp only [PiLp.sub_apply]; nlinarith [sq_nonneg ((y 0 - x 0) - (y 1 - x 1))]

private lemma zero_mem_prodSet_twoCoordBoxSet :
    (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) ∈ prodSet twoCoordBoxSet := by
  rw [mem_prodSet_iff]; intro i; rw [twoCoordBoxSet_apply]; simp

/-- Sharpness of the smoothness constant `L = 4` of `sumSqObj` on `prodSet twoCoordBoxSet`. -/
theorem not_isSmoothOn_sumSqObj_of_lt_four {L : ℝ} (hL : L < 4) :
    ¬ IsSmoothOn L sumSqObj sumSqGrad (prodSet twoCoordBoxSet) := by
  intro hsm
  have hy : oscillatingIter 0 ∈ prodSet twoCoordBoxSet := by
    rw [mem_prodSet_iff]; intro i; simp [twoCoordBoxSet_apply]
  have hle := isSmoothOn_iff.1 hsm 0 zero_mem_prodSet_twoCoordBoxSet (oscillatingIter 0) hy
  rw [inner_sumSqGrad, norm_sq_twoCoord] at hle
  simp only [sumSqObj_apply, oscillatingIter_apply, pow_zero, PiLp.zero_apply,
    PiLp.sub_apply] at hle
  linarith

/-- Sharpness of the Lipschitz constant `4` of `sumSqGrad` on `prodSet twoCoordBoxSet`. -/
theorem not_lipschitzOn_sumSqGrad_of_lt_four {L : ℝ} (hL : L < 4) :
    ¬ ∀ x ∈ prodSet twoCoordBoxSet, ∀ y ∈ prodSet twoCoordBoxSet,
      ‖sumSqGrad x - sumSqGrad y‖ ≤ L * ‖x - y‖ := fun hlip ↦
  not_isSmoothOn_sumSqObj_of_lt_four hL
    (isSmoothOn_of_lipschitzGradOn (convex_prodSet convex_twoCoordBoxSet)
      (hasGrad_sumSqObj.hasGradOn _) hlip)

/-- Minimizers of `sumSqObj` on `prodSet twoCoordBoxSet` are characterized by `x 0 = -x 1`. -/
theorem isMinOn_sumSqObj_iff {x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)} :
    IsMinOn sumSqObj (prodSet twoCoordBoxSet) x ↔ x 0 = -x 1 := by
  rw [isMinOn_iff]; refine ⟨fun hmin ↦ ?_, fun hx y _ ↦ ?_⟩
  · have h0 := hmin 0 zero_mem_prodSet_twoCoordBoxSet
    simp only [sumSqObj_apply, PiLp.zero_apply, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h0
    have heq : x 0 + x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1)]
    linarith
  · rw [show sumSqObj x = 0 by rw [sumSqObj_apply, hx]; ring]; exact sumSqObj_nonneg y

/-- `0` is the least value of `sumSqObj` over `prodSet twoCoordBoxSet`. -/
theorem isLeast_sumSqObj_image : IsLeast (sumSqObj '' prodSet twoCoordBoxSet) 0 :=
  ⟨⟨0, zero_mem_prodSet_twoCoordBoxSet, by simp [sumSqObj_apply]⟩,
    by rintro _ ⟨y, _, rfl⟩; exact sumSqObj_nonneg y⟩

/-- The optimal value `sInf (sumSqObj '' prodSet twoCoordBoxSet)` equals `0`. -/
theorem sInf_sumSqObj : sInf (sumSqObj '' prodSet twoCoordBoxSet) = 0 :=
  isLeast_sumSqObj_image.csInf_eq

/-! ### Componentwise exact line search and oscillating reflection trajectory -/

section CoordLineSearch
variable {I : Type*} {H : I → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, Module ℝ (H i)]

/-- Componentwise exact line-search optimality predicate on `[0, 1]` along coordinate `i`. -/
def IsCoordLineSearchStep (f : PiLp 2 H → ℝ) (lmo : ∀ i, H i → H i)
    (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) (i : I) (γ : ℝ) : Prop :=
  γ ∈ Icc (0 : ℝ) 1 ∧
    IsMinOn (fun α : ℝ ↦ f (x + singleBlock i (α • (lmo i (g x i) - x i)))) (Icc 0 1) γ
/-- Defining formula for `IsCoordLineSearchStep`. -/
theorem isCoordLineSearchStep_def (f : PiLp 2 H → ℝ) (lmo : ∀ i, H i → H i)
    (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) (i : I) (γ : ℝ) :
    IsCoordLineSearchStep f lmo g x i γ =
      (γ ∈ Icc (0 : ℝ) 1 ∧
        IsMinOn (fun α : ℝ ↦ f (x + singleBlock i (α • (lmo i (g x i) - x i)))) (Icc 0 1) γ) := by
  rfl
/-- Unfolding equivalence for `IsCoordLineSearchStep`. -/
@[simp, grind =] theorem isCoordLineSearchStep_iff {f : PiLp 2 H → ℝ} {lmo : ∀ i, H i → H i}
    {g : PiLp 2 H → PiLp 2 H} {x : PiLp 2 H} {i : I} {γ : ℝ} :
    IsCoordLineSearchStep f lmo g x i γ ↔
      γ ∈ Icc (0 : ℝ) 1 ∧
        IsMinOn (fun α : ℝ ↦ f (x + singleBlock i (α • (lmo i (g x i) - x i)))) (Icc 0 1) γ := by
  rfl
end CoordLineSearch

private lemma coord_sum_add_singleBlock (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) (d : ℝ) :
    (x + singleBlock (H := fun _ : Fin 2 ↦ ℝ) i d) 0 +
      (x + singleBlock (H := fun _ : Fin 2 ↦ ℝ) i d) 1 = x 0 + x 1 + d := by
  fin_cases i <;> simp <;> ring

private lemma exists_zero_lineSearch_sumSqObj {x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)}
    (hx : x ∈ prodSet twoCoordBoxSet) (i : Fin 2) :
    ∃ α ∈ Icc (0 : ℝ) 1,
      sumSqObj (x + singleBlock i (α • (twoCoordBoxLMO i (sumSqGrad x i) - x i))) = 0 := by
  have hx0 := mem_prodSet_iff.1 hx 0; rw [twoCoordBoxSet_apply] at hx0
  have hx1 := mem_prodSet_iff.1 hx 1; rw [twoCoordBoxSet_apply] at hx1
  have hxi := mem_prodSet_iff.1 hx i; rw [twoCoordBoxSet_apply] at hxi
  have hsum_le : x 0 + x 1 - x i ≤ 1 := by fin_cases i <;> simp <;> linarith [hx0.2, hx1.2]
  have hsum_ge : -1 ≤ x 0 + x 1 - x i := by fin_cases i <;> simp <;> linarith [hx0.1, hx1.1]
  rcases lt_trichotomy (x 0 + x 1) 0 with hneg | hzero | hpos
  · have hg : sumSqGrad x i < 0 := by rw [sumSqGrad_apply]; linarith
    have hden : 0 < 1 - x i := by linarith
    refine ⟨-(x 0 + x 1) / (1 - x i), ⟨div_nonneg (by linarith) hden.le,
      (div_le_one hden).2 (by linarith)⟩, ?_⟩
    rw [sumSqObj_apply, coord_sum_add_singleBlock, twoCoordBoxLMO_of_neg hg, smul_eq_mul]
    have hne : 1 - x i ≠ 0 := ne_of_gt hden
    field_simp [hne]; ring
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [zero_smul, singleBlock_zero, add_zero, sumSqObj_apply, hzero, zero_pow two_ne_zero]
  · have hg : 0 ≤ sumSqGrad x i := by rw [sumSqGrad_apply]; linarith
    have hden : 0 < x i + 1 := by linarith
    refine ⟨(x 0 + x 1) / (x i + 1), ⟨div_nonneg hpos.le hden.le,
      (div_le_one hden).2 (by linarith)⟩, ?_⟩
    rw [sumSqObj_apply, coord_sum_add_singleBlock, twoCoordBoxLMO_of_nonneg hg, smul_eq_mul]
    have hne : x i + 1 ≠ 0 := ne_of_gt hden
    field_simp [hne]; ring

/-- Under full-block activation and componentwise exact line search on `sumSqObj`, every feasible
point `x ∈ [-1, 1]²` updates by reflection `(x 0, x 1) ↦ (-x 1, -x 0)`. -/
theorem bcfwNext_univ_coordLineSearch_sumSqObj {x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)}
    {γ : Fin 2 → ℝ} (hx : x ∈ prodSet twoCoordBoxSet)
    (hγ : ∀ i, IsCoordLineSearchStep sumSqObj twoCoordBoxLMO sumSqGrad x i (γ i)) :
    bcfwNext twoCoordBoxLMO sumSqGrad Finset.univ γ x 0 = -x 1 ∧
      bcfwNext twoCoordBoxLMO sumSqGrad Finset.univ γ x 1 = -x 0 := by
  have hstep : ∀ i : Fin 2,
      x 0 + x 1 + γ i • (twoCoordBoxLMO i (sumSqGrad x i) - x i) = 0 := by
    intro i
    obtain ⟨α, hα, hα0⟩ := exists_zero_lineSearch_sumSqObj hx i
    have hle := isMinOn_iff.1 (isCoordLineSearchStep_iff.1 (hγ i)).2 α hα
    rw [hα0, sumSqObj_apply, coord_sum_add_singleBlock] at hle
    nlinarith [sq_nonneg (x 0 + x 1 + γ i • (twoCoordBoxLMO i (sumSqGrad x i) - x i))]
  have h0 := hstep 0; have h1 := hstep 1
  simp only [bcfwNext_apply_of_mem _ _ (Finset.mem_univ _), smul_eq_mul] at h0 h1 ⊢
  exact ⟨by linarith, by linarith⟩

/-- Any full-block BCFW trajectory on `prodSet twoCoordBoxSet` using componentwise exact line
search satisfies the reflection recurrence `x (t + 1) 0 = -x t 1` and `x (t + 1) 1 = -x t 0`. -/
theorem isBCFWSeq_coordLineSearch_sumSqObj_reflect {γ : ℕ → Fin 2 → ℝ}
    {x : ℕ → PiLp 2 (fun _ : Fin 2 ↦ ℝ)}
    (hseq : IsBCFWSeq twoCoordBoxLMO sumSqGrad fullBlocks γ x)
    (hx₀ : x 0 ∈ prodSet twoCoordBoxSet)
    (hγ : ∀ t i, IsCoordLineSearchStep sumSqObj twoCoordBoxLMO sumSqGrad (x t) i (γ t i))
    (t : ℕ) : x (t + 1) 0 = -x t 1 ∧ x (t + 1) 1 = -x t 0 := by
  have hxt := mem_prodSet_of_isBCFWSeq convex_twoCoordBoxSet isCoordLMO_twoCoordBoxLMO hseq hx₀
    (fun k i _ ↦ (isCoordLineSearchStep_iff.1 (hγ k i)).1) t
  rw [(isBCFWSeq_iff.1 hseq).2 t, fullBlocks_apply]
  exact bcfwNext_univ_coordLineSearch_sumSqObj hxt (hγ t)

private lemma neg_one_pow_sq (t : ℕ) : ((-1 : ℝ) ^ t) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- Every iterate `oscillatingIter t` lies in `prodSet twoCoordBoxSet`. -/
theorem oscillatingIter_mem_prodSet (t : ℕ) : oscillatingIter t ∈ prodSet twoCoordBoxSet := by
  rw [mem_prodSet_iff]; intro i; rw [twoCoordBoxSet_apply, oscillatingIter_apply]
  have hsq := neg_one_pow_sq t; exact ⟨by nlinarith, by nlinarith⟩

/-- At `oscillatingIter t`, `twoCoordBoxLMO` selects the opposite corner `(-1)^(t + 1)`. -/
theorem twoCoordBoxLMO_sumSqGrad_oscillatingIter (t : ℕ) (i : Fin 2) :
    twoCoordBoxLMO i (sumSqGrad (oscillatingIter t) i) = (-1 : ℝ) ^ (t + 1) := by
  rcases sq_eq_one_iff.1 (neg_one_pow_sq t) with ht | ht
  · have hg : 0 ≤ sumSqGrad (oscillatingIter t) i := by
      rw [sumSqGrad_apply, oscillatingIter_apply, oscillatingIter_apply, ht]; norm_num
    rw [twoCoordBoxLMO_of_nonneg hg, pow_succ, ht]; norm_num
  · have hg : sumSqGrad (oscillatingIter t) i < 0 := by
      rw [sumSqGrad_apply, oscillatingIter_apply, oscillatingIter_apply, ht]; norm_num
    rw [twoCoordBoxLMO_of_neg hg, pow_succ, ht]; norm_num

/-- At `oscillatingIter t`, `γ = 1` is the unique componentwise exact line-search step size along
each coordinate `i : Fin 2`. -/
theorem isCoordLineSearchStep_oscillatingIter_iff (t : ℕ) (i : Fin 2) (γ : ℝ) :
    IsCoordLineSearchStep sumSqObj twoCoordBoxLMO sumSqGrad (oscillatingIter t) i γ ↔ γ = 1 := by
  have hval : ∀ α : ℝ,
      sumSqObj (oscillatingIter t + singleBlock i
        (α • (twoCoordBoxLMO i (sumSqGrad (oscillatingIter t) i) - oscillatingIter t i))) =
        4 * (1 - α) ^ 2 := fun α ↦ by
    rw [sumSqObj_apply, coord_sum_add_singleBlock, twoCoordBoxLMO_sumSqGrad_oscillatingIter,
      oscillatingIter_apply, oscillatingIter_apply, pow_succ, smul_eq_mul]
    calc ((-1 : ℝ) ^ t + (-1 : ℝ) ^ t + α * ((-1 : ℝ) ^ t * -1 - (-1 : ℝ) ^ t)) ^ 2
        = 4 * (1 - α) ^ 2 * ((-1 : ℝ) ^ t) ^ 2 := by ring
      _ = 4 * (1 - α) ^ 2 := by rw [neg_one_pow_sq, mul_one]
  rw [isCoordLineSearchStep_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨_, hmin⟩
    have hle := isMinOn_iff.1 hmin 1 ⟨zero_le_one, le_rfl⟩
    rw [hval γ, hval 1] at hle
    have hsub : 1 - γ = 0 := by nlinarith [sq_nonneg (1 - γ)]
    linarith
  · rintro rfl
    refine ⟨⟨zero_le_one, le_rfl⟩, isMinOn_iff.2 fun α _ ↦ ?_⟩
    rw [hval 1, hval α]; nlinarith [sq_nonneg (1 - α)]

/-- Full-block BCFW with unit step size maps `oscillatingIter t` to `oscillatingIter (t + 1)`. -/
theorem bcfwNext_oscillatingIter (t : ℕ) :
    bcfwNext twoCoordBoxLMO sumSqGrad Finset.univ (fun _ ↦ 1) (oscillatingIter t) =
      oscillatingIter (t + 1) := by
  ext i
  rw [bcfwNext_apply_of_mem _ _ (Finset.mem_univ i), twoCoordBoxLMO_sumSqGrad_oscillatingIter,
    oscillatingIter_apply, oscillatingIter_apply, one_smul]
  ring

/-- `oscillatingIter` is a valid full-block `IsBCFWSeq` trajectory with step sizes `γ ≡ 1`. -/
theorem isBCFWSeq_oscillatingIter :
    IsBCFWSeq twoCoordBoxLMO sumSqGrad fullBlocks (fun _ _ ↦ 1) oscillatingIter := by
  rw [isBCFWSeq_iff]
  exact ⟨fun _ ↦ by rw [fullBlocks_apply]; exact Finset.univ_nonempty,
    fun t ↦ by rw [fullBlocks_apply, bcfwNext_oscillatingIter]⟩

/-- Every iterate `oscillatingIter t` has constant suboptimal objective value `4`. -/
theorem sumSqObj_oscillatingIter (t : ℕ) : sumSqObj (oscillatingIter t) = 4 := by
  rw [sumSqObj_apply, oscillatingIter_apply, oscillatingIter_apply]
  calc ((-1 : ℝ) ^ t + (-1 : ℝ) ^ t) ^ 2 = 4 * ((-1 : ℝ) ^ t) ^ 2 := by ring
    _ = 4 := by rw [neg_one_pow_sq, mul_one]

/-- The objective values `sumSqObj (oscillatingIter t)` fail to converge to the minimum `0`. -/
theorem not_tendsto_sumSqObj_oscillatingIter :
    ¬ Tendsto (fun t ↦ sumSqObj (oscillatingIter t)) atTop (𝓝 0) := by
  simp only [sumSqObj_oscillatingIter]; intro h
  have h40 : (4 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h; norm_num at h40

/-! ### Componentwise `2`-smoothness and non-convergent componentwise short-step -/

/-- Exact coordinatewise gradient sensitivity `‖∇ᵢ f(x + d eᵢ) - ∇ᵢ f(x)‖ = 2 ‖d‖` of
`sumSqObj`. -/
theorem norm_sumSqGrad_add_singleBlock_sub (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) (d : ℝ) :
    ‖sumSqGrad (x + singleBlock i d) i - sumSqGrad x i‖ = 2 * ‖d‖ := by
  rw [sumSqGrad_apply, sumSqGrad_apply, coord_sum_add_singleBlock,
    show 2 * (x 0 + x 1 + d) - 2 * (x 0 + x 1) = (2 : ℝ) * d by ring, norm_mul, Real.norm_ofNat]

/-- Coordinatewise `2`-Lipschitz bound on `sumSqGrad` along each block `i : Fin 2`. -/
theorem lipschitz_coord_sumSqGrad (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) (d : ℝ) :
    ‖sumSqGrad (x + singleBlock i d) i - sumSqGrad x i‖ ≤ 2 * ‖d‖ :=
  (norm_sumSqGrad_add_singleBlock_sub x i d).le

/-- Sharpness of the coordinate Lipschitz constant `βᵢ = 2` on `prodSet twoCoordBoxSet`. -/
theorem not_lipschitz_coord_sumSqGrad_of_lt_two (i : Fin 2) {β : ℝ} (hβ : β < 2) :
    ¬ ∀ x ∈ prodSet twoCoordBoxSet, ∀ d : ℝ,
      x + singleBlock i d ∈ prodSet twoCoordBoxSet →
        ‖sumSqGrad (x + singleBlock i d) i - sumSqGrad x i‖ ≤ β * ‖d‖ := by
  intro hlip
  have hmem : (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) + singleBlock i 1 ∈ prodSet twoCoordBoxSet := by
    rw [zero_add, mem_prodSet_iff]; intro j; rw [twoCoordBoxSet_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hle := hlip 0 zero_mem_prodSet_twoCoordBoxSet 1 hmem
  rw [norm_sumSqGrad_add_singleBlock_sub, norm_one, mul_one, mul_one] at hle; linarith

/-- Exact single-coordinate quadratic Taylor identity for `sumSqObj` with constant `βᵢ = 2`. -/
theorem sumSqObj_add_singleBlock_sub_eq (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) (d : ℝ) :
    sumSqObj (x + singleBlock i d) - sumSqObj x = ⟪sumSqGrad x i, d⟫ + (2 / 2) * ‖d‖ ^ 2 := by
  rw [sumSqObj_apply, sumSqObj_apply, coord_sum_add_singleBlock, sumSqGrad_apply,
    RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]; ring

/-- Single-coordinate `2`-smoothness upper bound for `sumSqObj` along each block `i : Fin 2`. -/
theorem sumSqObj_add_singleBlock_sub_le (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) (d : ℝ) :
    sumSqObj (x + singleBlock i d) - sumSqObj x ≤ ⟪sumSqGrad x i, d⟫ + (2 / 2) * ‖d‖ ^ 2 :=
  (sumSqObj_add_singleBlock_sub_eq x i d).le

/-- Sharpness of the single-coordinate smoothness constant `βᵢ = 2` on
`prodSet twoCoordBoxSet`. -/
theorem not_coord_smooth_sumSqObj_of_lt_two (i : Fin 2) {β : ℝ} (hβ : β < 2) :
    ¬ ∀ x ∈ prodSet twoCoordBoxSet, ∀ d : ℝ,
      x + singleBlock i d ∈ prodSet twoCoordBoxSet →
        sumSqObj (x + singleBlock i d) - sumSqObj x ≤ ⟪sumSqGrad x i, d⟫ + (β / 2) * ‖d‖ ^ 2 := by
  intro hsm
  have hmem : (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) + singleBlock i 1 ∈ prodSet twoCoordBoxSet := by
    rw [zero_add, mem_prodSet_iff]; intro j; rw [twoCoordBoxSet_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hle := hsm 0 zero_mem_prodSet_twoCoordBoxSet 1 hmem
  rw [sumSqObj_add_singleBlock_sub_eq, sumSqGrad_apply] at hle
  simp only [PiLp.zero_apply, add_zero, mul_zero, inner_zero_left, zero_add, norm_one,
    one_pow, mul_one] at hle; linarith

/-- With componentwise smoothness constant `β = 2`, `coordShortStep` evaluates to `1` at every
`oscillatingIter t` and coordinate `i : Fin 2`. -/
@[simp, grind =] theorem coordShortStep_two_oscillatingIter (t : ℕ) (i : Fin 2) :
    coordShortStep twoCoordBoxLMO sumSqGrad 2 (oscillatingIter t) i = 1 := by
  have hsq := neg_one_pow_sq t
  have hne : oscillatingIter t i ≠ twoCoordBoxLMO i (sumSqGrad (oscillatingIter t) i) := by
    rw [oscillatingIter_apply, twoCoordBoxLMO_sumSqGrad_oscillatingIter, pow_succ]
    intro heq; nlinarith
  rw [coordShortStep_of_ne_inner _ _ _ hne, twoCoordBoxLMO_sumSqGrad_oscillatingIter,
    oscillatingIter_apply, sumSqGrad_apply, oscillatingIter_apply, oscillatingIter_apply,
    RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, pow_succ]
  have hnum : ((-1 : ℝ) ^ t - (-1 : ℝ) ^ t * -1) * (2 * ((-1 : ℝ) ^ t + (-1 : ℝ) ^ t)) = 8 := by
    calc ((-1 : ℝ) ^ t - (-1 : ℝ) ^ t * -1) * (2 * ((-1 : ℝ) ^ t + (-1 : ℝ) ^ t))
        = 8 * ((-1 : ℝ) ^ t) ^ 2 := by ring
      _ = 8 := by rw [hsq, mul_one]
  have hden : 2 * ((-1 : ℝ) ^ t - (-1 : ℝ) ^ t * -1) ^ 2 = 8 := by
    calc 2 * ((-1 : ℝ) ^ t - (-1 : ℝ) ^ t * -1) ^ 2
        = 8 * ((-1 : ℝ) ^ t) ^ 2 := by ring
      _ = 8 := by rw [hsq, mul_one]
  rw [hnum, hden]; norm_num

/-- One full-block `shortStepNext` step with `β = 2` maps `oscillatingIter t` to
`oscillatingIter (t + 1)`. -/
theorem shortStepNext_two_oscillatingIter (t : ℕ) :
    shortStepNext twoCoordBoxLMO sumSqGrad Finset.univ 2 (oscillatingIter t) =
      oscillatingIter (t + 1) := by
  rw [shortStepNext_def]
  have hγ : coordShortStep twoCoordBoxLMO sumSqGrad 2 (oscillatingIter t) = fun _ ↦ 1 := by
    ext i; exact coordShortStep_two_oscillatingIter t i
  rw [hγ, bcfwNext_oscillatingIter]

/-- Full-block componentwise short-step BCFW with `β = 2` starting at `oscillatingIter 0`
produces the exact oscillating sequence `oscillatingIter`. -/
theorem shortStepBCFWIter_two_eq_oscillatingIter (t : ℕ) :
    shortStepBCFWIter twoCoordBoxLMO sumSqGrad fullBlocks 2 (oscillatingIter 0) t =
      oscillatingIter t := by
  induction t with
  | zero => exact shortStepBCFWIter_zero _ _ _ _ _
  | succ k ih =>
    rw [shortStepBCFWIter_succ, ih, fullBlocks_apply, shortStepNext_two_oscillatingIter]

/-- Every iterate of the `β = 2` componentwise short-step trajectory has objective value `4`. -/
theorem sumSqObj_shortStepBCFWIter_two (t : ℕ) :
    sumSqObj (shortStepBCFWIter twoCoordBoxLMO sumSqGrad fullBlocks 2 (oscillatingIter 0) t) =
      4 := by
  rw [shortStepBCFWIter_two_eq_oscillatingIter, sumSqObj_oscillatingIter]

/-- Full-block componentwise short-step BCFW with `β = 2` starting at `(1, 1)` fails to converge
to the optimal objective value `0`. -/
theorem not_tendsto_sumSqObj_shortStepBCFWIter_two :
    ¬ Tendsto
      (fun t ↦ sumSqObj
        (shortStepBCFWIter twoCoordBoxLMO sumSqGrad fullBlocks 2 (oscillatingIter 0) t))
      atTop (𝓝 0) := by
  simp only [shortStepBCFWIter_two_eq_oscillatingIter]; exact not_tendsto_sumSqObj_oscillatingIter

/-! ### Periodic full-refresh parallel-lazy block activation schedules -/

/-- Periodic full-refresh block-activation schedule activating `Finset.univ` whenever `t % q = 0`
and delegating to `lazy t` otherwise. -/
def periodicRefreshBlocks {I : Type*} [Fintype I] (q : ℕ) (lazy : ℕ → Finset I) (t : ℕ) :
    Finset I :=
  if t % q = 0 then Finset.univ else lazy t
/-- Defining formula for `periodicRefreshBlocks`. -/
theorem periodicRefreshBlocks_def {I : Type*} [Fintype I] (q : ℕ) (lazy : ℕ → Finset I) (t : ℕ) :
    periodicRefreshBlocks q lazy t = if t % q = 0 then Finset.univ else lazy t := by rfl
/-- On refresh iterations `t % q = 0`, `periodicRefreshBlocks` activates `Finset.univ`. -/
@[simp, grind =] theorem periodicRefreshBlocks_of_mod_eq_zero {I : Type*} [Fintype I] {q t : ℕ}
    (lazy : ℕ → Finset I) (h : t % q = 0) :
    periodicRefreshBlocks q lazy t = Finset.univ := by simp [periodicRefreshBlocks_def, h]
/-- Between full refreshes (`t % q ≠ 0`), `periodicRefreshBlocks` activates `lazy t`. -/
@[simp, grind =] theorem periodicRefreshBlocks_of_mod_ne_zero {I : Type*} [Fintype I] {q t : ℕ}
    (lazy : ℕ → Finset I) (h : t % q ≠ 0) :
    periodicRefreshBlocks q lazy t = lazy t := by simp [periodicRefreshBlocks_def, h]
/-- Specializing `periodicRefreshBlocks` to `Fin 2` with constant lazy block `{0}` recovers
`qLazyBlocks`. -/
theorem periodicRefreshBlocks_const_zero_eq_qLazyBlocks (q : ℕ) :
    periodicRefreshBlocks q (fun _ ↦ ({0} : Finset (Fin 2))) = qLazyBlocks q := by
  ext t i; rw [periodicRefreshBlocks_def, qLazyBlocks_def]

/-- For every positive refresh period `0 < q` and arbitrary lazy subset sequence `lazy`,
`periodicRefreshBlocks q lazy` is `q`-block-iterative. -/
theorem isBlockIterative_periodicRefreshBlocks {I : Type*} [Fintype I] {q : ℕ} (hq : 0 < q)
    (lazy : ℕ → Finset I) : IsBlockIterative q (periodicRefreshBlocks q lazy) := by
  rw [isBlockIterative_iff]
  refine ⟨hq, fun t i ↦ ⟨(q - t % q) % q, Nat.mod_lt _ hq, ?_⟩⟩
  have hmod : (t + (q - t % q) % q) % q = 0 := by
    have hlt : t % q < q := Nat.mod_lt t hq
    by_cases h0 : t % q = 0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (by omega : q - t % q < q), Nat.add_mod,
        Nat.mod_eq_of_lt (by omega : q - t % q < q),
        show t % q + (q - t % q) = q by omega, Nat.mod_self]
  rw [periodicRefreshBlocks_of_mod_eq_zero lazy hmod]; exact Finset.mem_univ i

/-- If every lazy subset `lazy t` is nonempty, then every `periodicRefreshBlocks q lazy t` is
nonempty. -/
theorem periodicRefreshBlocks_nonempty {I : Type*} [Fintype I] (q : ℕ) {lazy : ℕ → Finset I}
    (hlazy : ∀ t, (lazy t).Nonempty) (t : ℕ) : (periodicRefreshBlocks q lazy t).Nonempty := by
  rw [periodicRefreshBlocks_def]; split_ifs
  · obtain ⟨i, _⟩ := hlazy t; exact ⟨i, Finset.mem_univ i⟩
  · exact hlazy t

/-- If every lazy subset `lazy t` has positive cardinality `p > 0`, then every
`periodicRefreshBlocks q lazy t` is nonempty. -/
theorem periodicRefreshBlocks_nonempty_of_card_pos {I : Type*} [Fintype I] (q : ℕ)
    {lazy : ℕ → Finset I} {p : ℕ} (hp : 0 < p) (hcard : ∀ t, (lazy t).card = p) (t : ℕ) :
    (periodicRefreshBlocks q lazy t).Nonempty :=
  periodicRefreshBlocks_nonempty q (fun k ↦ Finset.card_pos.1 (hcard k ▸ hp)) t

end Papers.arxiv_2409_06931
