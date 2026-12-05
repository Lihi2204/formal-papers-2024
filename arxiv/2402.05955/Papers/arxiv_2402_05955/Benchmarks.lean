module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Anh Tuan, Nguyen Viet Dung, Tran Ngoc
   Thang, "A Hyper-Transformer model for Controllable Pareto Front Learning with Split
   Feasibility Constraints", arXiv:2402.05955 (v1), https://arxiv.org/abs/2402.05955. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05955.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 6.2 Synthesis Benchmark Suite and Table 3 Errata

Formalizes the eight remaining Section 6.2 benchmarks of Tuan, Dung, and Thang
(`arXiv:2402.05955v1`) under standard Lean axioms (`CVX1` is in `Basic`): `CVX2`, `CVX3`, `ZDT1`,
`ZDT2`, `DTLZ2`, `ZDT3`, `ZDT3*`, and `DTLZ7`.

## Formalization Notes
1. **`CVX3` Pareto-optimal convexity**: Table 3 claims `CVX3`'s Pareto-optimal set is `convex`,
   yet `e₀, e₁ ∈ paretoSet cvx3Set cvx3Obj` have midpoint outside `cvx3Set`
   (`counterexample_table3_cvx3_not_convex`).
2. **`ZDT1` objective convexity**: Table 3 classifies `ZDT1` as `non-convex`, yet on `zdtBoxSet n`
   both `f₁(x) = x₀` and `f₂(x) = g(x) - √(x₀ g(x))` are convex (`isConvexMOP_zdt1`).
-/

public section

namespace Papers.arxiv_2402_05955

open Filter Topology

/-! ### Shared coordinate and box helpers -/

/-- Safe 0-indexed coordinate projection on `EuclideanSpace ℝ (Fin n)`, `0` when `n ≤ k`. -/
def coord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ := if h : k < n then x ⟨k, h⟩ else 0
/-- Definitional equality for `coord`. -/
theorem coord_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    coord x k = if h : k < n then x ⟨k, h⟩ else 0 := by rfl
/-- Evaluation formula for `coord`. -/
@[simp, grind =] theorem coord_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    coord x k = if h : k < n then x ⟨k, h⟩ else 0 := by rfl
/-- Coordinate projection when `k < n`. -/
theorem coord_of_lt {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k < n) :
    coord x k = x ⟨k, hk⟩ := by simp [coord_apply, hk]
/-- Continuity of `x ↦ coord x k`. -/
theorem continuous_coord {n : ℕ} (k : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ coord x k) := by
  by_cases hk : k < n <;> [simpa [coord_apply, hk] using
    (EuclideanSpace.proj ⟨k, hk⟩ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous;
    simpa [coord_apply, hk] using (continuous_const : Continuous fun _ ↦ (0 : ℝ))]

private lemma convex_box {n} (a b : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc a b} :=
  fun x hx y hy u v hu hv huv i ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
    have h1 : u * a + v * a = a := by rw [← add_mul, huv, one_mul]
    have h2 : u * b + v * b = b := by rw [← add_mul, huv, one_mul]
    exact ⟨by nlinarith [(hx i).1, (hy i).1], by nlinarith [(hx i).2, (hy i).2]⟩
private lemma isCompact_box {n} {a b : ℝ} :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc a b} := by
  rw [show {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc a b} = (EuclideanSpace.equiv
      (Fin n) ℝ).toHomeomorph ⁻¹' Set.univ.pi fun _ ↦ Set.Icc a b by
    ext; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left]; rfl, (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc
private lemma convexOn_shifted_sq {n} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : Convex ℝ X)
    (i : Fin n) (c : ℝ) : ConvexOn ℝ X (fun x ↦ (x i - c) ^ 2) := ⟨hX, fun x _ y _ a b ha hb hab ↦
  by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [mul_nonneg ha hb,
    sq_nonneg (x i - y i), show a * (x i - c) ^ 2 + b * (y i - c) ^ 2 - (a * x i + b * y i - c)
      ^ 2 = a * b * (x i - y i) ^ 2 by rw [show b = 1 - a by linarith]; ring]⟩
private lemma convexOn_linear_coord {n} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : Convex ℝ X)
    (c : ℝ) (i : Fin n) : ConvexOn ℝ X (fun x ↦ c * x i) := ⟨hX, fun _ _ _ _ _ _ _ _ _ ↦ by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
private lemma differentiable_coord_fin {n} (i : Fin n) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).differentiable
private lemma continuous_sum_ite {n} (P : Fin n → Prop) [DecidablePred P]
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : Fin n, if P i then 0 else f i x := continuous_finsetSum _ fun i _ ↦
  by by_cases h : P i <;> [simpa [h] using continuous_const; simpa [h] using hf i]
private lemma sum_ite_eq_zero {n} (P : Fin n → Prop) [DecidablePred P] (f : Fin n → ℝ)
    (h : ∀ i, ¬ P i → f i = 0) : ∑ i : Fin n, (if P i then 0 else f i) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by split_ifs with hi <;> [rfl; exact h i hi]
private lemma sum_ite_nonneg {n} (P : Fin n → Prop) [DecidablePred P] (f : Fin n → ℝ)
    (h : ∀ i, ¬ P i → 0 ≤ f i) : 0 ≤ ∑ i : Fin n, if P i then 0 else f i :=
  Finset.sum_nonneg fun i _ ↦ by split_ifs with hi <;> [exact le_rfl; exact h i hi]
private lemma continuousOn_vec2 {n} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ} {a b : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha : ∀ x, f x 0 = a x) (hb : ∀ x, f x 1 = b x) (hca : ContinuousOn a S)
    (hcb : ContinuousOn b S) : ContinuousOn f S := continuousOn_pi.mpr fun i ↦ by
  fin_cases i <;> dsimp <;> [exact (funext ha).symm ▸ hca; exact (funext hb).symm ▸ hcb]

/-! ### Connected convex benchmark `CVX2` -/

/-- Feasible box `[0, 5]²` in `EuclideanSpace ℝ (Fin 2)` for `CVX2`. -/
def cvx2Set : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 5}
/-- Definitional equality for `cvx2Set`. -/
theorem cvx2Set_def :
    cvx2Set = {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 5} := by rfl
/-- Membership characterization for `cvx2Set`. -/
@[simp, grind =] theorem mem_cvx2Set_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ cvx2Set ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 5 := by rfl
/-- Two-objective quadratic map of the `CVX2` benchmark (Binh–Korn 1997). -/
noncomputable def cvx2Obj (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![((x 0) ^ 2 + (x 1) ^ 2) / 50, ((x 0 - 5) ^ 2 + (x 1 - 5) ^ 2) / 50]
/-- Definitional equality for `cvx2Obj`. -/
theorem cvx2Obj_def : cvx2Obj = fun x : EuclideanSpace ℝ (Fin 2) ↦
    ![((x 0) ^ 2 + (x 1) ^ 2) / 50, ((x 0 - 5) ^ 2 + (x 1 - 5) ^ 2) / 50] := by rfl
/-- Evaluation formula for `cvx2Obj`. -/
@[simp, grind =] theorem cvx2Obj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    cvx2Obj x = ![((x 0) ^ 2 + (x 1) ^ 2) / 50, ((x 0 - 5) ^ 2 + (x 1 - 5) ^ 2) / 50] := by rfl
/-- Compactness of `cvx2Set`. -/
theorem isCompact_cvx2Set : IsCompact cvx2Set := isCompact_box
/-- Differentiability of each coordinate of `cvx2Obj`. -/
theorem differentiable_cvx2Obj (i : Fin 2) : Differentiable ℝ (fun x ↦ cvx2Obj x i) := by
  have h0 := differentiable_coord_fin (0 : Fin 2); have h1 := differentiable_coord_fin (1 : Fin 2)
  fin_cases i <;> dsimp [cvx2Obj] <;> fun_prop
/-- Continuity of `cvx2Obj`. -/
theorem continuous_cvx2Obj : Continuous cvx2Obj :=
  continuous_pi fun i ↦ (differentiable_cvx2Obj i).continuous
/-- Range normalization of `CVX2` in `[0, 1]²`. -/
theorem cvx2Obj_mem_unitCube {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ cvx2Set) (i : Fin 2) :
    cvx2Obj x i ∈ Set.Icc (0 : ℝ) 1 := by
  have hx0 := hx 0; have hx1 := hx 1; fin_cases i <;> dsimp [cvx2Obj] <;>
    exact ⟨by nlinarith [hx0.1, hx1.1], by nlinarith [hx0.1, hx0.2, hx1.1, hx1.2]⟩
/-- The `CVX2` benchmark satisfies `IsConvexMOP`. -/
theorem isConvexMOP_cvx2 : IsConvexMOP cvx2Set cvx2Obj := by
  have hc : Convex ℝ cvx2Set := convex_box 0 5
  refine isConvexMOP_iff.mpr ⟨⟨0, fun _ ↦ by simp⟩, hc, fun i ↦ ?_, fun i ↦ ⟨0, fun _ ⟨x, hx,
    he⟩ ↦ he ▸ (cvx2Obj_mem_unitCube hx i).1⟩⟩; fin_cases i <;> dsimp
  · convert ((convexOn_shifted_sq hc 0 0).add (convexOn_shifted_sq hc 1 0)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 50) using 1; ext x; dsimp [cvx2Obj]; simp [div_eq_inv_mul]
  · convert ((convexOn_shifted_sq hc 0 5).add (convexOn_shifted_sq hc 1 5)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 50) using 1; ext x; dsimp [cvx2Obj]; simp [div_eq_inv_mul]
private lemma cvx2_strictlyDominates_mid {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ cvx2Set)
    (hne : x 0 ≠ x 1) : ∃ y ∈ cvx2Set, StrictlyDominates cvx2Obj y x := by
  let y := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ (x 0 + x 1) / 2
  refine ⟨y, fun _ ↦ by dsimp [y]; exact ⟨by linarith [(hx 0).1, (hx 1).1],
    by linarith [(hx 0).2, (hx 1).2]⟩, strictlyDominates_iff.mpr fun i ↦ ?_⟩
  have hsq : 0 < (x 0 - x 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  fin_cases i <;> simp [cvx2Obj_apply, y] <;> nlinarith
/-- Exact Pareto set of `CVX2`: `{x ∈ cvx2Set | x 0 = x 1}`. -/
theorem paretoSet_cvx2 :
    Multiobjective.paretoSet cvx2Set cvx2Obj = {x ∈ cvx2Set | x 0 = x 1} := by
  ext x; rw [mem_paretoSet_iff_not_exists_dominates]
  refine ⟨fun ⟨hx, hm⟩ ↦ ⟨hx, by_contra fun hn ↦ by
    obtain ⟨y, hy, hd⟩ := cvx2_strictlyDominates_mid hx hn; exact hm ⟨y, hy, hd.dominates⟩⟩,
    fun ⟨hx, hdiag⟩ ↦ ⟨hx, fun ⟨y, hy, hlt⟩ ↦ ?_⟩⟩
  obtain ⟨hle, hne⟩ := dominates_iff_forall_le_and_ne.mp hlt; have h0 := hle 0; have h1 := hle 1
  dsimp [cvx2Obj] at h0 h1; rw [hdiag] at h0 h1
  have hsq : (y 0 - x 1) ^ 2 + (y 1 - x 1) ^ 2 ≤ 0 := by nlinarith [(hx 1).1, (hx 1).2]
  exact hne (congrArg cvx2Obj (by
    ext i; fin_cases i <;> dsimp <;> [rw [hdiag]; skip] <;>
      nlinarith [sq_nonneg (y 0 - x 1), sq_nonneg (y 1 - x 1)]))
/-- Exact weak Pareto set of `CVX2`: coincides with `paretoSet cvx2Set cvx2Obj`. -/
theorem weakParetoSet_cvx2 :
    Multiobjective.weakParetoSet cvx2Set cvx2Obj = {x ∈ cvx2Set | x 0 = x 1} :=
  Set.Subset.antisymm (fun _ hx ↦ ⟨(mem_weakParetoSet_iff_not_exists_strictlyDominates.mp hx).1,
    by_contra fun hne ↦ (mem_weakParetoSet_iff_not_exists_strictlyDominates.mp hx).2
      (cvx2_strictlyDominates_mid hx.1 hne)⟩)
    (paretoSet_cvx2 ▸ Multiobjective.paretoSet_subset_weakParetoSet cvx2Set cvx2Obj)
/-- Convexity of the Pareto set of `CVX2`. -/
theorem convex_paretoSet_cvx2 : Convex ℝ (Multiobjective.paretoSet cvx2Set cvx2Obj) := by
  rw [paretoSet_cvx2]; exact fun x hx y hy a b ha hb hab ↦ ⟨convex_box 0 5 hx.1 hy.1 ha hb hab,
    by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx.2, hy.2]⟩

/-! ### Constrained spherical-octant benchmark `CVX3` and Table 3 erratum -/

/-- Feasible positive unit-sphere octant in `EuclideanSpace ℝ (Fin 3)` for `CVX3`. -/
def cvx3Set : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = 1}
/-- Definitional equality for `cvx3Set`. -/
theorem cvx3Set_def : cvx3Set = {x : EuclideanSpace ℝ (Fin 3) |
    (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = 1} := by rfl
/-- Membership characterization for `cvx3Set`. -/
@[simp, grind =] theorem mem_cvx3Set_iff {x : EuclideanSpace ℝ (Fin 3)} : x ∈ cvx3Set ↔
    (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = 1 := by rfl
/-- Three-objective quadratic map of the `CVX3` benchmark (Thang et al. 2020). -/
noncomputable def cvx3Obj (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  ![((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + x 1 - 12 * x 2 + 12) / 14,
    ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + 8 * x 0 - 44.8 * x 1 + 8 * x 2 + 44) / 57,
    ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 - 44.8 * x 0 + 8 * x 1 + 8 * x 2 + 43.7) / 56]
/-- Definitional equality for `cvx3Obj`. -/
theorem cvx3Obj_def : cvx3Obj = fun x : EuclideanSpace ℝ (Fin 3) ↦
    ![((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + x 1 - 12 * x 2 + 12) / 14,
      ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + 8 * x 0 - 44.8 * x 1 + 8 * x 2 + 44) / 57,
      ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 - 44.8 * x 0 + 8 * x 1 + 8 * x 2 + 43.7) / 56] := by rfl
/-- Evaluation formula for `cvx3Obj`. -/
@[simp, grind =] theorem cvx3Obj_apply (x : EuclideanSpace ℝ (Fin 3)) : cvx3Obj x =
    ![((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + x 1 - 12 * x 2 + 12) / 14,
      ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + 8 * x 0 - 44.8 * x 1 + 8 * x 2 + 44) / 57,
      ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 - 44.8 * x 0 + 8 * x 1 + 8 * x 2 + 43.7) / 56] := by rfl
/-- Nonemptiness of `cvx3Set`. -/
theorem cvx3Set_nonempty : cvx3Set.Nonempty :=
  ⟨EuclideanSpace.single 0 1, fun i ↦ by fin_cases i <;> simp, by simp⟩
/-- Compactness of `cvx3Set`. -/
theorem isCompact_cvx3Set : IsCompact cvx3Set :=
  have h := fun i : Fin 3 ↦ (differentiable_coord_fin i).continuous
  isCompact_box.of_isClosed_subset (isCompact_box.isClosed.inter (isClosed_eq
    (by have h0 := h 0; have h1 := h 1; have h2 := h 2; fun_prop) continuous_const)) fun _ h ↦ h.1
/-- Differentiability of each coordinate of `cvx3Obj`. -/
theorem differentiable_cvx3Obj (i : Fin 3) : Differentiable ℝ (fun x ↦ cvx3Obj x i) := by
  have h0 := differentiable_coord_fin (0 : Fin 3); have h1 := differentiable_coord_fin (1 : Fin 3)
  have h2 := differentiable_coord_fin (2 : Fin 3); fin_cases i <;> dsimp [cvx3Obj] <;> fun_prop
/-- Continuity of `cvx3Obj`. -/
theorem continuous_cvx3Obj : Continuous cvx3Obj :=
  continuous_pi fun i ↦ (differentiable_cvx3Obj i).continuous
/-- Each scalar objective of `CVX3` is convex on `EuclideanSpace ℝ (Fin 3)`. -/
theorem convexOn_cvx3Obj (i : Fin 3) : ConvexOn ℝ Set.univ (fun x ↦ cvx3Obj x i) := by
  have hsq := ((convexOn_shifted_sq convex_univ (n := 3) 0 0).add
    (convexOn_shifted_sq convex_univ 1 0)).add (convexOn_shifted_sq convex_univ 2 0)
  have hl := convexOn_linear_coord (n := 3) convex_univ; fin_cases i <;> dsimp
  · convert (((hsq.add (hl 1 1)).add (hl (-12) 2)).add_const 12).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 14) using 1; ext x; dsimp [cvx3Obj]; simp; ring
  · convert ((((hsq.add (hl 8 0)).add (hl (-44.8) 1)).add (hl 8 2)).add_const 44).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 57) using 1; ext x; dsimp [cvx3Obj]; simp; ring
  · convert ((((hsq.add (hl (-44.8) 0)).add (hl 8 1)).add (hl 8 2)).add_const 43.7).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 56) using 1; ext x; dsimp [cvx3Obj]; simp; ring
/-- Lower boundedness of each `CVX3` objective on `cvx3Set`. -/
theorem bddBelow_cvx3Obj (i : Fin 3) : BddBelow ((fun x ↦ cvx3Obj x i) '' cvx3Set) :=
  (isCompact_cvx3Set.image ((continuous_apply i).comp continuous_cvx3Obj)).bddBelow
/-- **Table 3 `CVX3` convexity erratum counterexample**: `e₀ = (1, 0, 0)` and `e₁ = (0, 1, 0)`
lie in `paretoSet cvx3Set cvx3Obj`, yet their midpoint `![1 / 2, 1 / 2, 0]` fails `cvx3Set`
(`1 / 2 ≠ 1`), refuting Table 3's `"Pareto-optimal: convex"` claim. -/
theorem counterexample_table3_cvx3_not_convex :
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ Multiobjective.paretoSet cvx3Set cvx3Obj ∧
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ Multiobjective.paretoSet cvx3Set cvx3Obj ∧
      ¬ Convex ℝ cvx3Set ∧ ¬ Convex ℝ (Multiobjective.paretoSet cvx3Set cvx3Obj) ∧
      ¬ Convex ℝ (Multiobjective.weakParetoSet cvx3Set cvx3Obj) := by
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have he0_m : e0 ∈ cvx3Set := ⟨fun i ↦ by fin_cases i <;> simp [e0], by simp [e0]⟩
  have he1_m : e1 ∈ cvx3Set := ⟨fun i ↦ by fin_cases i <;> simp [e1], by simp [e1]⟩
  have he0_p : e0 ∈ Multiobjective.paretoSet cvx3Set cvx3Obj :=
    mem_paretoSet_iff_not_exists_dominates.mpr ⟨he0_m, fun ⟨y, hy, hlt⟩ ↦ by
      obtain ⟨hle, hne⟩ := dominates_iff_forall_le_and_ne.mp hlt; have h2 := hle 2
      simp [e0, hy.2] at h2; exact hne (congrArg cvx3Obj (by ext i; fin_cases i <;> simp [e0] <;>
        linarith [(hy.1 0).2, (hy.1 1).1, (hy.1 2).1]))⟩
  have he1_p : e1 ∈ Multiobjective.paretoSet cvx3Set cvx3Obj :=
    mem_paretoSet_iff_not_exists_dominates.mpr ⟨he1_m, fun ⟨y, hy, hlt⟩ ↦ by
      obtain ⟨hle, hne⟩ := dominates_iff_forall_le_and_ne.mp hlt; have h1 := hle 1
      simp [e1, hy.2] at h1; exact hne (congrArg cvx3Obj (by ext i; fin_cases i <;> simp [e1] <;>
        linarith [(hy.1 0).1, (hy.1 1).2, (hy.1 2).1]))⟩
  have hnc : ∀ S ⊆ cvx3Set, e0 ∈ S → e1 ∈ S → ¬ Convex ℝ S := fun S hS h0 h1 hc ↦ by
    have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hs := (hS (hc h0 h1 h12 h12 (by norm_num))).2; simp [e0, e1] at hs; norm_num at hs
  exact ⟨he0_p, he1_p, hnc _ Set.Subset.rfl he0_m he1_m,
    hnc _ (Multiobjective.paretoSet_subset _ _) he0_p he1_p,
    hnc _ (Multiobjective.weakParetoSet_subset _ _) (Multiobjective.paretoSet_subset_weakParetoSet
      _ _ he0_p) (Multiobjective.paretoSet_subset_weakParetoSet _ _ he1_p)⟩

/-! ### Box constraints, `ZDT1`, and `ZDT2` -/

/-- Unit hypercube feasible set `[0, 1]ⁿ` for the `ZDT` and `DTLZ` benchmarks. -/
def zdtBoxSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
/-- Definitional equality for `zdtBoxSet`. -/
theorem zdtBoxSet_def (n : ℕ) :
    zdtBoxSet n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl
/-- Membership characterization for `zdtBoxSet`. -/
@[simp, grind =] theorem mem_zdtBoxSet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ zdtBoxSet n ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl
/-- Nonemptiness of `zdtBoxSet n`. -/
theorem zdtBoxSet_nonempty (n : ℕ) : (zdtBoxSet n).Nonempty := ⟨0, fun _ ↦ by simp⟩
/-- Convexity of `zdtBoxSet n`. -/
theorem convex_zdtBoxSet (n : ℕ) : Convex ℝ (zdtBoxSet n) := convex_box 0 1
/-- Compactness of `zdtBoxSet n`. -/
theorem isCompact_zdtBoxSet (n : ℕ) : IsCompact (zdtBoxSet n) := isCompact_box
/-- Auxiliary function `g(x) = 1 + 9 / (n - 1) * ∑_{i=1}^{n-1} x_{i+1}` for the `ZDT` family. -/
noncomputable def zdtG {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + (9 / ((n : ℝ) - 1)) * ∑ i : Fin n, if i.val = 0 then 0 else x i
/-- Definitional equality for `zdtG`. -/
theorem zdtG_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    zdtG x = 1 + (9 / ((n : ℝ) - 1)) * ∑ i : Fin n, if i.val = 0 then 0 else x i := by rfl
/-- Evaluation formula for `zdtG`. -/
@[simp, grind =] theorem zdtG_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    zdtG x = 1 + (9 / ((n : ℝ) - 1)) * ∑ i : Fin n, if i.val = 0 then 0 else x i := by rfl
/-- On `zdtBoxSet n`, `zdtG x ≥ 1`. -/
theorem one_le_zdtG {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zdtBoxSet n) :
    1 ≤ zdtG x := by
  rw [zdtG_apply]; by_cases hn : 2 ≤ n
  · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 9) (by linarith : (0 : ℝ) ≤ n - 1))
      (sum_ite_nonneg (fun i : Fin n ↦ i.val = 0) (fun i ↦ x i) fun i _ ↦ (hx i).1)]
  · rw [sum_ite_eq_zero _ _ fun i hi ↦ by exfalso; omega, mul_zero, add_zero]
/-- On `zdtBoxSet n`, `zdtG x > 0`. -/
theorem pos_zdtG {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zdtBoxSet n) : 0 < zdtG x :=
  lt_of_lt_of_le zero_lt_one (one_le_zdtG hx)
/-- Continuity of `zdtG`. -/
theorem continuous_zdtG {n : ℕ} : Continuous (zdtG (n := n)) :=
  continuous_const.add (continuous_const.mul (continuous_sum_ite (fun i : Fin n ↦ i.val = 0)
    (fun i x ↦ x i) fun i ↦ (differentiable_coord_fin i).continuous))
/-- For `2 ≤ n` and `x ∈ zdtBoxSet n`, `zdtG x = 1` iff all tail coordinates vanish. -/
theorem zdtG_eq_one_iff {n : ℕ} (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ zdtBoxSet n) : zdtG x = 1 ↔ ∀ i : Fin n, 1 ≤ i.val → x i = 0 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < 9 / ((n : ℝ) - 1) := div_pos (by norm_num) (by linarith)
  rw [zdtG_apply]; refine ⟨fun h i hi ↦ ?_, fun h ↦ by
    rw [sum_ite_eq_zero _ _ fun j hj ↦ h j (by omega), mul_zero, add_zero]⟩
  have hs : ∑ j : Fin n, (if j.val = 0 then 0 else x j) = 0 := by nlinarith
  simpa [show i.val ≠ 0 by omega] using (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
    by_cases hj : j.val = 0 <;> simp [hj, (hx j).1]).mp hs i (Finset.mem_univ i)

private lemma coord_mem_Icc {n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zdtBoxSet n) (k : ℕ) :
    coord x k ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hk : k < n <;> [exact (coord_of_lt x hk).symm ▸ hx ⟨k, hk⟩; simp [coord_apply, hk]]
private noncomputable def zdtPt (n : ℕ) (c : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ if i.val = 0 then c else 0
private lemma zdtPt_mem {n} (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) : zdtPt n c ∈ zdtBoxSet n :=
  fun i ↦ by change (if i.val = 0 then c else 0) ∈ Set.Icc (0 : ℝ) 1; split_ifs <;> simp [hc]
private lemma coord_zdtPt_zero {n} (hn : 1 ≤ n) (c : ℝ) : coord (zdtPt n c) 0 = c :=
  (coord_of_lt _ hn).trans rfl
private lemma zdtPt_tail_zero {n} (c : ℝ) (k : ℕ) (hk : 1 ≤ k) (i : Fin n) (hi : k ≤ i.val) :
    zdtPt n c i = 0 := by change (if i.val = 0 then c else 0) = 0; simp [show i.val ≠ 0 by omega]
private lemma zdtG_zdtPt {n} (c : ℝ) : zdtG (zdtPt n c) = 1 := by
  rw [zdtG_apply, sum_ite_eq_zero _ _ fun i hi ↦ zdtPt_tail_zero c 1 le_rfl i (by omega),
    mul_zero, add_zero]
private lemma not_convexOn_box_mid {n} {f : EuclideanSpace ℝ (Fin n) → ℝ} (a b : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hflt : (1 / 2 : ℝ) * f (zdtPt n a) + (1 / 2 : ℝ) * f (zdtPt n b) <
      f (zdtPt n ((a + b) / 2))) : ¬ ConvexOn ℝ (zdtBoxSet n) f := fun hc ↦ by
  have hm := hc.2 (zdtPt_mem a ha) (zdtPt_mem b hb) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • zdtPt n a + (1 / 2 : ℝ) • zdtPt n b = zdtPt n ((a + b) / 2) from by
    ext i; by_cases hi : i.val = 0 <;> simp [zdtPt, hi]; ring] at hm
  simp only [smul_eq_mul] at hm; linarith
private lemma mem_paretoFront_zdtPt {n m} (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : ℝ)
    (hc : zdtPt n c ∈ Multiobjective.paretoSet (zdtBoxSet n) f) (v : Fin m → ℝ)
    (hv : f (zdtPt n c) = v) : v ∈ Multiobjective.paretoFront (zdtBoxSet n) f :=
  Multiobjective.mem_paretoFront_iff.mpr ⟨zdtPt n c, Multiobjective.mem_paretoSet_iff.mp hc, hv⟩
private lemma zdt_paretoSet_eq {n} (hn : 2 ≤ n) (F : EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ)
    (h0 : ∀ x, F x 0 = coord x 0)
    (himp : ∀ x ∈ zdtBoxSet n, 1 < zdtG x → F (zdtPt n (coord x 0)) 1 < F x 1)
    (hopt : ∀ x ∈ zdtBoxSet n, zdtG x = 1 → ∀ y ∈ zdtBoxSet n, F y 0 ≤ F x 0 →
      F y 1 ≤ F x 1 → coord y 0 = coord x 0 ∧ F y 1 = F x 1) :
    Multiobjective.paretoSet (zdtBoxSet n) F =
      {x ∈ zdtBoxSet n | ∀ i : Fin n, 1 ≤ i.val → x i = 0} := by
  ext x; rw [mem_paretoSet_iff_not_exists_dominates]
  refine ⟨fun ⟨hx, hm⟩ ↦ ⟨hx, by_contra fun hne ↦ hm ⟨zdtPt n (coord x 0),
    zdtPt_mem _ (coord_mem_Icc hx 0), have h1 := himp x hx (lt_of_le_of_ne (one_le_zdtG hx)
      fun h ↦ hne ((zdtG_eq_one_iff hn hx).mp h.symm)); dominates_iff.mpr ⟨fun i ↦ by
      fin_cases i <;> dsimp <;> [rw [h0, h0, coord_zdtPt_zero (by omega)]; exact h1.le],
      1, h1⟩⟩⟩, fun ⟨hx, ht⟩ ↦ ⟨hx, fun ⟨y, hy, hlt⟩ ↦ by
    obtain ⟨hle, i, hi⟩ := dominates_iff.mp hlt
    obtain ⟨_, _⟩ := hopt x hx ((zdtG_eq_one_iff hn hx).mpr ht) y hy (hle 0) (hle 1)
    fin_cases i <;> dsimp at hi <;> [rw [h0, h0] at hi; skip] <;> linarith⟩⟩

/-- Two-objective map of the `ZDT1` benchmark (Zitzler–Deb–Thiele 2000). -/
noncomputable def zdt1Obj {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Fin 2 → ℝ :=
  ![coord x 0, zdtG x * (1 - Real.sqrt (coord x 0 / zdtG x))]
/-- Definitional equality for `zdt1Obj`. -/
theorem zdt1Obj_def {n : ℕ} : (zdt1Obj : EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ) =
    fun x ↦ ![coord x 0, zdtG x * (1 - Real.sqrt (coord x 0 / zdtG x))] := by rfl
/-- Evaluation formula for `zdt1Obj`. -/
@[simp, grind =] theorem zdt1Obj_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    zdt1Obj x = ![coord x 0, zdtG x * (1 - Real.sqrt (coord x 0 / zdtG x))] := by rfl
private lemma zdt1Obj_0 {n} (x : EuclideanSpace ℝ (Fin n)) : zdt1Obj x 0 = coord x 0 := by rfl
private lemma zdt1Obj_1 {n} (x : EuclideanSpace ℝ (Fin n)) :
    zdt1Obj x 1 = zdtG x * (1 - Real.sqrt (coord x 0 / zdtG x)) := by rfl
/-- Continuity of `zdt1Obj` on `zdtBoxSet n`. -/
theorem continuousOn_zdt1Obj {n : ℕ} : ContinuousOn (zdt1Obj (n := n)) (zdtBoxSet n) := by
  have hc0 := continuous_coord (n := n) 0; have hg := continuous_zdtG (n := n)
  exact continuousOn_vec2 zdt1Obj_0 zdt1Obj_1 hc0.continuousOn
    (by fun_prop (disch := exact fun _ hx ↦ (pos_zdtG hx).ne'))
private lemma zdt1Obj_1_eq_mul {n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zdtBoxSet n) :
    zdt1Obj x 1 = zdtG x - Real.sqrt (coord x 0 * zdtG x) := by
  have hg := pos_zdtG hx; rw [zdt1Obj_1, mul_sub, mul_one]; congr 1
  nth_rw 1 [← Real.sqrt_sq hg.le]; rw [← Real.sqrt_mul (sq_nonneg _), show
    (zdtG x) ^ 2 * (coord x 0 / zdtG x) = coord x 0 * zdtG x by field_simp [hg.ne']]
private lemma zdt1Obj_1_sub_base {n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zdtBoxSet n) :
    zdt1Obj x 1 - (1 - Real.sqrt (coord x 0)) =
      (Real.sqrt (zdtG x) - 1) * (Real.sqrt (zdtG x) + 1 - Real.sqrt (coord x 0)) := by
  rw [zdt1Obj_1_eq_mul hx, Real.sqrt_mul (coord_mem_Icc hx 0).1]
  have hsq : Real.sqrt (zdtG x) ^ 2 = zdtG x := Real.sq_sqrt (pos_zdtG hx).le; nlinarith
private lemma one_sub_sqrt_le_zdt1Obj {n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zdtBoxSet n) :
    1 - Real.sqrt (coord x 0) ≤ zdt1Obj x 1 := by
  have hgt : 1 ≤ Real.sqrt (zdtG x) := by simpa using Real.sqrt_le_sqrt (one_le_zdtG hx)
  nlinarith [zdt1Obj_1_sub_base hx, Real.sqrt_le_one.mpr (coord_mem_Icc hx 0).2]
private lemma sqrt_mul_concave {u1 v1 u2 v2 a b : ℝ} (hu1 : 0 ≤ u1) (hv1 : 0 ≤ v1)
    (hu2 : 0 ≤ u2) (hv2 : 0 ≤ v2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.sqrt (u1 * v1) + b * Real.sqrt (u2 * v2) ≤
      Real.sqrt ((a * u1 + b * u2) * (a * v1 + b * v2)) := by
  have h3 : 2 * Real.sqrt (u1 * v1) * Real.sqrt (u2 * v2) ≤ u1 * v2 + u2 * v1 := by
    rw [mul_assoc 2, ← Real.sqrt_mul (mul_nonneg hu1 hv1), show u1 * v1 * (u2 * v2) =
      (u1 * v2) * (u2 * v1) by ring, Real.sqrt_mul (mul_nonneg hu1 hv2)]
    nlinarith [sq_nonneg (Real.sqrt (u1 * v2) - Real.sqrt (u2 * v1)),
      Real.sq_sqrt (mul_nonneg hu1 hv2), Real.sq_sqrt (mul_nonneg hu2 hv1)]
  exact Real.le_sqrt_of_sq_le (by rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt
    (mul_nonneg hu1 hv1), Real.sq_sqrt (mul_nonneg hu2 hv2)]; nlinarith [mul_nonneg ha hb])
/-- Convexity of both objectives of `ZDT1` on `zdtBoxSet n`, contradicting Table 3's
`"non-convex"` objective classification. -/
theorem convexOn_zdt1Obj {n : ℕ} (i : Fin 2) :
    ConvexOn ℝ (zdtBoxSet n) (fun x ↦ zdt1Obj x i) := by
  fin_cases i <;> refine ⟨convex_zdtBoxSet n, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · by_cases hn : 0 < n <;> simp [zdt1Obj_0, coord_apply, hn]
  · let z := a • x + b • y; have hz := convex_zdtBoxSet n hx hy ha hb hab
    have hz0 : coord z 0 = a * coord x 0 + b * coord y 0 := by
      by_cases hn : 0 < n <;> simp [z, coord_apply, hn]
    have hgz : zdtG z = a * zdtG x + b * zdtG y := by
      rw [zdtG_apply, zdtG_apply, zdtG_apply, show (∑ i : Fin n, if i.val = 0 then 0 else z i) =
        ∑ i : Fin n, (a * (if i.val = 0 then 0 else x i) + b * (if i.val = 0 then 0 else y i))
        from Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.val = 0 <;> simp [hj, z],
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; nth_rw 1 [← hab]; ring
    have hsq := sqrt_mul_concave (coord_mem_Icc hx 0).1 (pos_zdtG hx).le
      (coord_mem_Icc hy 0).1 (pos_zdtG hy).le ha hb; rw [← hz0, ← hgz] at hsq
    dsimp; rw [zdt1Obj_1_eq_mul hz, zdt1Obj_1_eq_mul hx, zdt1Obj_1_eq_mul hy]; linarith
/-- The `ZDT1` benchmark satisfies `IsConvexMOP` on `zdtBoxSet n`. -/
theorem isConvexMOP_zdt1 (n : ℕ) : IsConvexMOP (zdtBoxSet n) zdt1Obj :=
  isConvexMOP_iff.mpr ⟨zdtBoxSet_nonempty n, convex_zdtBoxSet n, convexOn_zdt1Obj, fun i ↦
    ((isCompact_zdtBoxSet n).image_of_continuousOn ((continuous_apply i).continuousOn.comp
      continuousOn_zdt1Obj (Set.mapsTo_univ _ _))).bddBelow⟩
/-- Exact Pareto set of `ZDT1` for `2 ≤ n`: `{x ∈ zdtBoxSet n | ∀ i, 1 ≤ i.val → x i = 0}`. -/
theorem paretoSet_zdt1 {n : ℕ} (hn : 2 ≤ n) : Multiobjective.paretoSet (zdtBoxSet n) zdt1Obj =
    {x ∈ zdtBoxSet n | ∀ i : Fin n, 1 ≤ i.val → x i = 0} := by
  refine zdt_paretoSet_eq hn zdt1Obj zdt1Obj_0 (fun x hx hg ↦ ?_) (fun x hx hgx y hy h0 h1 ↦ ?_)
  · rw [zdt1Obj_1, zdtG_zdtPt, coord_zdtPt_zero (by omega), div_one, one_mul]
    nlinarith [zdt1Obj_1_sub_base hx, Real.lt_sqrt_of_sq_lt (by linarith : (1 : ℝ) ^ 2 < zdtG x),
      Real.sqrt_le_one.mpr (coord_mem_Icc hx 0).2]
  · rw [zdt1Obj_0, zdt1Obj_0] at h0; nth_rw 2 [zdt1Obj_1] at h1
    rw [hgx, div_one, one_mul] at h1; have hge := one_sub_sqrt_le_zdt1Obj hy
    have hsq := congrArg (· ^ 2) (le_antisymm (Real.sqrt_le_sqrt h0) (by linarith))
    rw [Real.sq_sqrt (coord_mem_Icc hy 0).1, Real.sq_sqrt (coord_mem_Icc hx 0).1] at hsq
    rw [hsq] at hge; exact ⟨hsq, by nth_rw 2 [zdt1Obj_1]; rw [hgx, div_one, one_mul]; linarith⟩
/-- Convexity of the Pareto set of `ZDT1`. -/
theorem convex_paretoSet_zdt1 {n : ℕ} (hn : 2 ≤ n) :
    Convex ℝ (Multiobjective.paretoSet (zdtBoxSet n) zdt1Obj) := by
  rw [paretoSet_zdt1 hn]; exact fun x hx y hy a b ha hb hab ↦ ⟨convex_zdtBoxSet n hx.1 hy.1 ha hb
    hab, fun i hi ↦ by simp [PiLp.add_apply, PiLp.smul_apply, hx.2 i hi, hy.2 i hi]⟩

/-- Two-objective map of the `ZDT2` benchmark (Zitzler–Deb–Thiele 2000). -/
noncomputable def zdt2Obj {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Fin 2 → ℝ :=
  ![coord x 0, zdtG x * (1 - (coord x 0 / zdtG x) ^ 2)]
/-- Definitional equality for `zdt2Obj`. -/
theorem zdt2Obj_def {n : ℕ} : (zdt2Obj : EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ) =
    fun x ↦ ![coord x 0, zdtG x * (1 - (coord x 0 / zdtG x) ^ 2)] := by rfl
/-- Evaluation formula for `zdt2Obj`. -/
@[simp, grind =] theorem zdt2Obj_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    zdt2Obj x = ![coord x 0, zdtG x * (1 - (coord x 0 / zdtG x) ^ 2)] := by rfl
private lemma zdt2Obj_0 {n} (x : EuclideanSpace ℝ (Fin n)) : zdt2Obj x 0 = coord x 0 := by rfl
private lemma zdt2Obj_1 {n} (x : EuclideanSpace ℝ (Fin n)) :
    zdt2Obj x 1 = zdtG x * (1 - (coord x 0 / zdtG x) ^ 2) := by rfl
/-- Continuity of `zdt2Obj` on `zdtBoxSet n`. -/
theorem continuousOn_zdt2Obj {n : ℕ} : ContinuousOn (zdt2Obj (n := n)) (zdtBoxSet n) := by
  have hc0 := continuous_coord (n := n) 0; have hg := continuous_zdtG (n := n)
  exact continuousOn_vec2 zdt2Obj_0 zdt2Obj_1 hc0.continuousOn
    (by fun_prop (disch := exact fun _ hx ↦ (pos_zdtG hx).ne'))
private lemma zdt2Obj_1_sub_base {n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zdtBoxSet n) :
    zdt2Obj x 1 - (1 - (coord x 0) ^ 2) = (zdtG x - 1) * (1 + (coord x 0) ^ 2 / zdtG x) := by
  have hg := (pos_zdtG hx).ne'; rw [zdt2Obj_1, mul_sub, mul_one, div_pow]; field_simp [hg]; ring
/-- Exact Pareto set of `ZDT2` for `2 ≤ n`: `{x ∈ zdtBoxSet n | ∀ i, 1 ≤ i.val → x i = 0}`. -/
theorem paretoSet_zdt2 {n : ℕ} (hn : 2 ≤ n) : Multiobjective.paretoSet (zdtBoxSet n) zdt2Obj =
    {x ∈ zdtBoxSet n | ∀ i : Fin n, 1 ≤ i.val → x i = 0} := by
  refine zdt_paretoSet_eq hn zdt2Obj zdt2Obj_0 (fun x hx hg ↦ ?_) (fun x hx hgx y hy h0 h1 ↦ ?_)
  · rw [zdt2Obj_1, zdtG_zdtPt, coord_zdtPt_zero (by omega), div_one, one_mul]
    nlinarith [zdt2Obj_1_sub_base hx, div_nonneg (sq_nonneg (coord x 0)) (pos_zdtG hx).le]
  · rw [zdt2Obj_0, zdt2Obj_0] at h0
    have hx1 : zdt2Obj x 1 = 1 - (coord x 0) ^ 2 := by rw [zdt2Obj_1, hgx, div_one, one_mul]
    have hsub := zdt2Obj_1_sub_base hy
    have hnn := div_nonneg (sq_nonneg (coord y 0)) (pos_zdtG hy).le
    have hy0 : coord y 0 = coord x 0 := by
      nlinarith [one_le_zdtG hy, (coord_mem_Icc hx 0).1, (coord_mem_Icc hy 0).1]
    rw [hy0] at hsub hnn; exact ⟨hy0, by nlinarith [one_le_zdtG hy]⟩
/-- Non-convexity of the second objective of `ZDT2` on `zdtBoxSet n`. -/
theorem not_convexOn_zdt2Obj_one {n : ℕ} (hn : 1 ≤ n) :
    ¬ ConvexOn ℝ (zdtBoxSet n) (fun x ↦ zdt2Obj x 1) :=
  not_convexOn_box_mid 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (by
    simp only [zdt2Obj_1, zdtG_zdtPt, coord_zdtPt_zero hn]; norm_num)
/-- Non-convexity of the Pareto front of `ZDT2`. -/
theorem not_convex_paretoFront_zdt2 {n : ℕ} (hn : 2 ≤ n) :
    ¬ Convex ℝ (Multiobjective.paretoFront (zdtBoxSet n) zdt2Obj) := fun hc ↦ by
  have hp (c : ℝ) (hc01 : c ∈ Set.Icc (0 : ℝ) 1) :
      ![c, 1 - c ^ 2] ∈ Multiobjective.paretoFront (zdtBoxSet n) zdt2Obj :=
    mem_paretoFront_zdtPt zdt2Obj c (paretoSet_zdt2 hn ▸ ⟨zdtPt_mem c hc01,
      fun i hi ↦ zdtPt_tail_zero c 1 le_rfl i hi⟩) _ (by
        rw [zdt2Obj_apply, zdtG_zdtPt, coord_zdtPt_zero (by omega), div_one, one_mul])
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨z, hz, hz_eq⟩ := Multiobjective.mem_paretoFront_iff.mp
    (hc (hp 0 ⟨le_rfl, zero_le_one⟩) (hp 1 ⟨zero_le_one, le_rfl⟩) h12 h12 (by norm_num))
  have hzb := Multiobjective.paretoSet_subset _ _ hz
  have hz0 : coord z 0 = 1 / 2 := by simpa [zdt2Obj_0] using congrArg (· 0) hz_eq
  have hz1 : zdt2Obj z 1 = 1 / 2 := by simpa using congrArg (· 1) hz_eq
  have hge := zdt2Obj_1_sub_base hzb; have hnn := mul_nonneg (sub_nonneg.mpr (one_le_zdtG hzb))
    (by positivity [pos_zdtG hzb] : 0 ≤ 1 + (coord z 0) ^ 2 / zdtG z)
  rw [hz0, hz1] at hge; rw [hz0] at hnn; linarith

/-! ### Three-objective spherical benchmark `DTLZ2` -/

/-- Auxiliary penalty function `g(x) = ∑_{i=2}^{n-1} x_i²` for `DTLZ2`. -/
noncomputable def dtlz2G {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, if i.val < 2 then 0 else (x i) ^ 2
/-- Definitional equality for `dtlz2G`. -/
theorem dtlz2G_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    dtlz2G x = ∑ i : Fin n, if i.val < 2 then 0 else (x i) ^ 2 := by rfl
/-- Evaluation formula for `dtlz2G`. -/
@[simp, grind =] theorem dtlz2G_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    dtlz2G x = ∑ i : Fin n, if i.val < 2 then 0 else (x i) ^ 2 := by rfl
/-- Three-objective map of the `DTLZ2` benchmark (Deb et al. 2002). -/
noncomputable def dtlz2Obj {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Fin 3 → ℝ :=
  ![(1 + dtlz2G x) * Real.cos (Real.pi * coord x 0 / 2) * Real.cos (Real.pi * coord x 1 / 2),
    (1 + dtlz2G x) * Real.cos (Real.pi * coord x 0 / 2) * Real.sin (Real.pi * coord x 1 / 2),
    (1 + dtlz2G x) * Real.sin (Real.pi * coord x 0 / 2)]
/-- Definitional equality for `dtlz2Obj`. -/
theorem dtlz2Obj_def {n : ℕ} : (dtlz2Obj : EuclideanSpace ℝ (Fin n) → Fin 3 → ℝ) = fun x ↦
    ![(1 + dtlz2G x) * Real.cos (Real.pi * coord x 0 / 2) * Real.cos (Real.pi * coord x 1 / 2),
      (1 + dtlz2G x) * Real.cos (Real.pi * coord x 0 / 2) * Real.sin (Real.pi * coord x 1 / 2),
      (1 + dtlz2G x) * Real.sin (Real.pi * coord x 0 / 2)] := by rfl
/-- Evaluation formula for `dtlz2Obj`. -/
@[simp, grind =] theorem dtlz2Obj_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : dtlz2Obj x =
    ![(1 + dtlz2G x) * Real.cos (Real.pi * coord x 0 / 2) * Real.cos (Real.pi * coord x 1 / 2),
      (1 + dtlz2G x) * Real.cos (Real.pi * coord x 0 / 2) * Real.sin (Real.pi * coord x 1 / 2),
      (1 + dtlz2G x) * Real.sin (Real.pi * coord x 0 / 2)] := by rfl
/-- Continuity of `dtlz2G`. -/
theorem continuous_dtlz2G {n : ℕ} : Continuous (dtlz2G (n := n)) :=
  continuous_sum_ite (fun i : Fin n ↦ i.val < 2) (fun i x ↦ (x i) ^ 2)
    fun i ↦ (differentiable_coord_fin i).continuous.fun_pow 2
/-- Continuity of `dtlz2Obj`. -/
theorem continuous_dtlz2Obj {n : ℕ} : Continuous (dtlz2Obj (n := n)) := by
  have hc0 := continuous_coord (n := n) 0; have hc1 := continuous_coord (n := n) 1
  have hg := continuous_dtlz2G (n := n)
  exact continuous_pi fun i ↦ by fin_cases i <;> dsimp [dtlz2Obj] <;> fun_prop
/-- Nonnegativity of `dtlz2G`. -/
theorem dtlz2G_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ dtlz2G x :=
  sum_ite_nonneg (fun i : Fin n ↦ i.val < 2) (fun i ↦ (x i) ^ 2) fun _ _ ↦ sq_nonneg _
/-- Nonnegativity of all `DTLZ2` objectives on `zdtBoxSet n`. -/
theorem dtlz2Obj_nonneg {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zdtBoxSet n)
    (j : Fin 3) : 0 ≤ dtlz2Obj x j := by
  have hp := Real.pi_pos
  have hc (k) : 0 ≤ Real.cos (Real.pi * coord x k / 2) := have hk := coord_mem_Icc hx k
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hk.1], by nlinarith [hk.2]⟩
  have hs (k) : 0 ≤ Real.sin (Real.pi * coord x k / 2) := have hk := coord_mem_Icc hx k
    Real.sin_nonneg_of_mem_Icc ⟨by nlinarith [hk.1], by nlinarith [hk.2]⟩
  have hg : 0 ≤ 1 + dtlz2G x := by linarith [dtlz2G_nonneg x]
  fin_cases j <;> dsimp <;> [exact mul_nonneg (mul_nonneg hg (hc 0)) (hc 1);
    exact mul_nonneg (mul_nonneg hg (hc 0)) (hs 1); exact mul_nonneg hg (hs 0)]
/-- Exact Euclidean sphere identity for `DTLZ2`: `‖dtlz2Obj x‖₂² = (1 + dtlz2G x)²`. -/
theorem dtlz2Obj_sum_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (dtlz2Obj x 0) ^ 2 + (dtlz2Obj x 1) ^ 2 + (dtlz2Obj x 2) ^ 2 = (1 + dtlz2G x) ^ 2 := by
  dsimp [dtlz2Obj]
  linear_combination (1 + dtlz2G x) ^ 2 * Real.cos (Real.pi * coord x 0 / 2) ^ 2 *
    Real.cos_sq_add_sin_sq (Real.pi * coord x 1 / 2) +
    (1 + dtlz2G x) ^ 2 * Real.cos_sq_add_sin_sq (Real.pi * coord x 0 / 2)
/-- Exact Pareto set of `DTLZ2` for `3 ≤ n`: `{x ∈ zdtBoxSet n | ∀ i, 2 ≤ i.val → x i = 0}`. -/
theorem paretoSet_dtlz2 {n : ℕ} (hn : 3 ≤ n) : Multiobjective.paretoSet (zdtBoxSet n) dtlz2Obj =
    {x ∈ zdtBoxSet n | ∀ i : Fin n, 2 ≤ i.val → x i = 0} := by
  ext x; rw [mem_paretoSet_iff_not_exists_dominates]
  refine ⟨fun ⟨hx, hm⟩ ↦ ⟨hx, by_contra fun hne ↦ ?_⟩, fun ⟨hx, ht⟩ ↦ ⟨hx, fun ⟨y, hy, hlt⟩ ↦ ?_⟩⟩
  · push Not at hne; obtain ⟨i₀, hi₀, hxi₀⟩ := hne
    have hg_pos : 0 < dtlz2G x := Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> positivity)
      ⟨i₀, Finset.mem_univ i₀, by simp [show ¬ i₀.val < 2 by omega, sq_pos_of_ne_zero hxi₀]⟩
    let y := (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ if i.val < 2 then x i else 0
    have hy : y ∈ zdtBoxSet n := fun i ↦ by dsimp [y]; split_ifs <;> simp [hx i]
    have hy0 : coord y 0 = coord x 0 := by simp only [coord_of_lt _ (by omega : 0 < n)]; rfl
    have hy1 : coord y 1 = coord x 1 := by simp only [coord_of_lt _ (by omega : 1 < n)]; rfl
    have hgy : dtlz2G y = 0 := sum_ite_eq_zero _ _ fun i hi ↦ by
      change (if i.val < 2 then x i else 0) ^ 2 = 0; simp [hi]
    refine hm ⟨y, hy, dominates_iff_forall_le_and_ne.mpr ⟨fun j ↦ ?_, fun heq ↦ by
      have hsq := dtlz2Obj_sum_sq y; rw [heq, dtlz2Obj_sum_sq x, hgy] at hsq; nlinarith⟩⟩
    have hmul : dtlz2Obj x j = (1 + dtlz2G x) * dtlz2Obj y j := by
      fin_cases j <;> dsimp [dtlz2Obj] <;> simp only [hy0, hy1, hgy] <;> ring
    rw [hmul]; exact le_mul_of_one_le_left (dtlz2Obj_nonneg hy j) (by linarith)
  · obtain ⟨hle, j₀, hj₀⟩ := dominates_iff.mp hlt
    have hgx : dtlz2G x = 0 := sum_ite_eq_zero _ _ fun i hi ↦ sq_eq_zero_iff.mpr (ht i (by omega))
    have hs1 := dtlz2Obj_sum_sq y; have hs2 := dtlz2Obj_sum_sq x; rw [hgx] at hs2
    fin_cases j₀ <;> dsimp at hj₀ <;> nlinarith [dtlz2Obj_nonneg hy 0, dtlz2Obj_nonneg hy 1,
      dtlz2Obj_nonneg hy 2, hle 0, hle 1, hle 2, dtlz2G_nonneg y]
private lemma dtlz2G_zdtPt {n} (c : ℝ) : dtlz2G (zdtPt n c) = 0 :=
  sum_ite_eq_zero _ _ fun i hi ↦ by rw [zdtPt_tail_zero c 2 (by norm_num) i (by omega)]; norm_num
/-- Non-convexity of the third objective of `DTLZ2` on `zdtBoxSet n`. -/
theorem not_convexOn_dtlz2Obj_two {n : ℕ} (hn : 1 ≤ n) :
    ¬ ConvexOn ℝ (zdtBoxSet n) (fun x ↦ dtlz2Obj x 2) :=
  not_convexOn_box_mid 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (by
    have eval2 (c : ℝ) : dtlz2Obj (zdtPt n c) 2 = Real.sin (Real.pi * c / 2) := by
      dsimp [dtlz2Obj]; rw [dtlz2G_zdtPt, coord_zdtPt_zero hn]; ring
    simp only [eval2, mul_zero, zero_div, Real.sin_zero, mul_one, Real.sin_pi_div_two]
    rw [show Real.pi * ((0 + 1) / 2 : ℝ) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)])
/-- Non-convexity of the Pareto front of `DTLZ2`. -/
theorem not_convex_paretoFront_dtlz2 {n : ℕ} (hn : 3 ≤ n) :
    ¬ Convex ℝ (Multiobjective.paretoFront (zdtBoxSet n) dtlz2Obj) := fun hc ↦ by
  have hp (c : ℝ) (hc01 : c ∈ Set.Icc (0 : ℝ) 1) :
      ![Real.cos (Real.pi * c / 2), 0, Real.sin (Real.pi * c / 2)] ∈
        Multiobjective.paretoFront (zdtBoxSet n) dtlz2Obj :=
    mem_paretoFront_zdtPt dtlz2Obj c (paretoSet_dtlz2 hn ▸ ⟨zdtPt_mem c hc01,
      fun i hi ↦ zdtPt_tail_zero c 2 (by norm_num) i hi⟩) _ (by
        have hc1 : coord (zdtPt n c) 1 = 0 := by rw [coord_of_lt _ (by omega)]; rfl
        rw [dtlz2Obj_apply, dtlz2G_zdtPt, coord_zdtPt_zero (by omega), hc1]; simp)
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨z, _, hz_eq⟩ := Multiobjective.mem_paretoFront_iff.mp (hc (hp 0 ⟨le_rfl, zero_le_one⟩)
    (hp 1 ⟨zero_le_one, le_rfl⟩) h12 h12 (by norm_num))
  have h0 : dtlz2Obj z 0 = 1 / 2 := by simpa using congrArg (· 0) hz_eq
  have h1 : dtlz2Obj z 1 = 0 := by simpa using congrArg (· 1) hz_eq
  have h2 : dtlz2Obj z 2 = 1 / 2 := by simpa using congrArg (· 2) hz_eq
  have hsq := dtlz2Obj_sum_sq z; rw [h0, h1, h2] at hsq; nlinarith [dtlz2G_nonneg z]

/-! ### Disconnected benchmarks `ZDT3`, `ZDT3*`, and `DTLZ7` -/

/-- Two-objective map of the `ZDT3` benchmark (Zitzler–Deb–Thiele 2000). -/
noncomputable def zdt3Obj {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Fin 2 → ℝ :=
  ![coord x 0, zdtG x * (1 - Real.sqrt (coord x 0 / zdtG x) -
    (coord x 0 / zdtG x) * Real.sin (10 * Real.pi * coord x 0))]
/-- Definitional equality for `zdt3Obj`. -/
theorem zdt3Obj_def {n : ℕ} : (zdt3Obj : EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ) = fun x ↦
    ![coord x 0, zdtG x * (1 - Real.sqrt (coord x 0 / zdtG x) -
      (coord x 0 / zdtG x) * Real.sin (10 * Real.pi * coord x 0))] := by rfl
/-- Evaluation formula for `zdt3Obj`. -/
@[simp, grind =] theorem zdt3Obj_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : zdt3Obj x =
    ![coord x 0, zdtG x * (1 - Real.sqrt (coord x 0 / zdtG x) -
      (coord x 0 / zdtG x) * Real.sin (10 * Real.pi * coord x 0))] := by rfl
private lemma zdt3Obj_0 {n} (x : EuclideanSpace ℝ (Fin n)) : zdt3Obj x 0 = coord x 0 := by rfl
private lemma zdt3Obj_1 {n} (x : EuclideanSpace ℝ (Fin n)) : zdt3Obj x 1 = zdtG x *
    (1 - Real.sqrt (coord x 0 / zdtG x) - (coord x 0 / zdtG x) *
      Real.sin (10 * Real.pi * coord x 0)) := by rfl
/-- Parameterized generalized `ZDT3*` objective map (Chen et al. 2023). -/
noncomputable def zdt3VariantObj {n : ℕ} (A γ β : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Fin 2 → ℝ :=
  ![coord x 0, zdtG x * (1 - Real.sqrt (coord x 0 / zdtG x) -
    (coord x 0 ^ γ / zdtG x) * Real.sin (A * Real.pi * coord x 0 ^ β))]
/-- Definitional equality for `zdt3VariantObj`. -/
theorem zdt3VariantObj_def {n : ℕ} (A γ β : ℝ) :
    (zdt3VariantObj A γ β : EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ) = fun x ↦
      ![coord x 0, zdtG x * (1 - Real.sqrt (coord x 0 / zdtG x) -
        (coord x 0 ^ γ / zdtG x) * Real.sin (A * Real.pi * coord x 0 ^ β))] := by rfl
/-- Evaluation formula for `zdt3VariantObj`. -/
@[simp, grind =] theorem zdt3VariantObj_apply {n : ℕ} (A γ β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : zdt3VariantObj A γ β x = ![coord x 0, zdtG x *
      (1 - Real.sqrt (coord x 0 / zdtG x) -
        (coord x 0 ^ γ / zdtG x) * Real.sin (A * Real.pi * coord x 0 ^ β))] := by rfl
/-- Appendix A hyperparameter `A = 2` for `ZDT3*`. -/
def zdt3StarA : ℝ := 2
/-- Definitional equality for `zdt3StarA`. -/
theorem zdt3StarA_def : zdt3StarA = 2 := by rfl
/-- Value of `zdt3StarA`. -/
@[simp, grind =] theorem zdt3StarA_eq : zdt3StarA = 2 := by rfl
/-- Appendix A hyperparameter `γ = 3` for `ZDT3*`. -/
def zdt3StarGamma : ℝ := 3
/-- Definitional equality for `zdt3StarGamma`. -/
theorem zdt3StarGamma_def : zdt3StarGamma = 3 := by rfl
/-- Value of `zdt3StarGamma`. -/
@[simp, grind =] theorem zdt3StarGamma_eq : zdt3StarGamma = 3 := by rfl
/-- Appendix A hyperparameter `β = 1 / 3` for `ZDT3*`. -/
noncomputable def zdt3StarBeta : ℝ := 1 / 3
/-- Definitional equality for `zdt3StarBeta`. -/
theorem zdt3StarBeta_def : zdt3StarBeta = 1 / 3 := by rfl
/-- Value of `zdt3StarBeta`. -/
@[simp, grind =] theorem zdt3StarBeta_eq : zdt3StarBeta = 1 / 3 := by rfl
/-- Specialized `ZDT3*` objective map with Appendix A parameters `A = 2`, `γ = 3`, `β = 1 / 3`. -/
noncomputable def zdt3StarObj {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Fin 2 → ℝ :=
  zdt3VariantObj zdt3StarA zdt3StarGamma zdt3StarBeta x
/-- Definitional equality for `zdt3StarObj`. -/
theorem zdt3StarObj_def {n : ℕ} : (zdt3StarObj : EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ) =
    zdt3VariantObj zdt3StarA zdt3StarGamma zdt3StarBeta := by rfl
/-- Evaluation formula for `zdt3StarObj`. -/
@[simp, grind =] theorem zdt3StarObj_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    zdt3StarObj x = ![coord x 0, zdtG x * (1 - Real.sqrt (coord x 0 / zdtG x) -
      (coord x 0 ^ (3 : ℝ) / zdtG x) * Real.sin (2 * Real.pi * coord x 0 ^ (1 / 3 : ℝ)))] :=
  by rfl
/-- `ZDT3` is the exact `(A = 10, γ = 1, β = 1)` specialization of `ZDT3*`. -/
theorem zdt3VariantObj_eq_zdt3Obj {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    zdt3VariantObj 10 1 1 x = zdt3Obj x := by
  simp [zdt3VariantObj_apply, zdt3Obj_apply, Real.rpow_one]
/-- Continuity of `zdt3Obj` on `zdtBoxSet n`. -/
theorem continuousOn_zdt3Obj {n : ℕ} : ContinuousOn (zdt3Obj (n := n)) (zdtBoxSet n) := by
  have hc0 := continuous_coord (n := n) 0; have hg := continuous_zdtG (n := n)
  exact continuousOn_vec2 zdt3Obj_0 zdt3Obj_1 hc0.continuousOn
    (by fun_prop (disch := exact fun _ hx ↦ (pos_zdtG hx).ne'))
/-- Continuity of `zdt3VariantObj A γ β` on `zdtBoxSet n` when `0 ≤ γ` and `0 ≤ β`. -/
theorem continuousOn_zdt3VariantObj {n : ℕ} {A γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β) :
    ContinuousOn (zdt3VariantObj (n := n) A γ β) (zdtBoxSet n) :=
  let hc0 := (continuous_coord (n := n) 0).continuousOn (s := zdtBoxSet n)
  let hg := (continuous_zdtG (n := n)).continuousOn (s := zdtBoxSet n)
  continuousOn_vec2 (fun _ ↦ rfl) (fun _ ↦ rfl) hc0 (hg.fun_mul ((continuousOn_const.fun_sub
    (hc0.div hg fun _ hx ↦ (pos_zdtG hx).ne').sqrt).fun_sub (((hc0.rpow_const fun _ _ ↦
    Or.inr hγ).div hg fun _ hx ↦ (pos_zdtG hx).ne').fun_mul (Real.continuous_sin.comp_continuousOn
    (continuousOn_const.fun_mul (hc0.rpow_const fun _ _ ↦ Or.inr hβ))))))
/-- Continuity of `zdt3StarObj` on `zdtBoxSet n`. -/
theorem continuousOn_zdt3StarObj {n : ℕ} : ContinuousOn (zdt3StarObj (n := n)) (zdtBoxSet n) :=
  continuousOn_zdt3VariantObj (by norm_num) (by norm_num)
private lemma zdt3Obj_1_ge_profile {n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zdtBoxSet n) :
    1 - Real.sqrt (coord x 0) - coord x 0 * Real.sin (10 * Real.pi * coord x 0) ≤
      zdt3Obj x 1 := by
  have : zdt3Obj x 1 = zdt1Obj x 1 - coord x 0 * Real.sin (10 * Real.pi * coord x 0) := by
    rw [zdt3Obj_1, zdt1Obj_1, mul_sub, ← mul_assoc, mul_div_cancel₀ _ (pos_zdtG hx).ne']
  linarith [one_sub_sqrt_le_zdt1Obj hx]
private lemma sin_le_neg_sqrt_three_div_two (θ : ℝ)
    (hθ : θ ∈ Set.Icc (4 * Real.pi / 3) (5 * Real.pi / 3)) : Real.sin θ ≤ -(Real.sqrt 3 / 2) := by
  rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.sin_add_pi, neg_le_neg_iff,
    ← Real.sin_pi_div_three]
  have hp := Real.pi_pos; rcases le_total (θ - Real.pi) (Real.pi / 2) with h | h <;>
    [skip; rw [← Real.sin_pi_sub (θ - Real.pi)]] <;>
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.2]⟩ (by linarith [hθ.1, hθ.2])
/-- Disconnected Pareto-front gap witness for `ZDT3` (`2 ≤ n`): both `0` (`f = ![0, 1]`) and
`(1 / 4) • e₀` (`f = ![1 / 4, 1 / 4]`) lie in `paretoSet (zdtBoxSet n) zdt3Obj`, whereas every
feasible point with `x₀ ∈ [2 / 15, 1 / 6]` is strictly dominated by `(1 / 10) • e₀`. -/
theorem zdt3_paretoFront_disconnected_witness {n : ℕ} (hn : 2 ≤ n) :
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    (0 : EuclideanSpace ℝ (Fin n)) ∈ Multiobjective.paretoSet (zdtBoxSet n) zdt3Obj ∧
      ((1 / 4 : ℝ) • e0) ∈ Multiobjective.paretoSet (zdtBoxSet n) zdt3Obj ∧
      (![0, 1] : Fin 2 → ℝ) ∈ Multiobjective.paretoFront (zdtBoxSet n) zdt3Obj ∧
      (![1 / 4, 1 / 4] : Fin 2 → ℝ) ∈ Multiobjective.paretoFront (zdtBoxSet n) zdt3Obj ∧
      (∀ x ∈ Multiobjective.paretoSet (zdtBoxSet n) zdt3Obj,
        coord x 0 ∉ Set.Icc (2 / 15 : ℝ) (1 / 6)) ∧
      (∀ y ∈ Multiobjective.paretoFront (zdtBoxSet n) zdt3Obj,
        y 0 ∉ Set.Icc (2 / 15 : ℝ) (1 / 6)) := by
  dsimp only; let x1 : EuclideanSpace ℝ (Fin n) := 0; let x3 := zdtPt n (1 / 4)
  have hsq4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hx3_eq : x3 = (1 / 4 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
    ext i; by_cases hi : i.val = 0 <;> simp [x3, zdtPt, hi, Fin.ext_iff]
  have hx1_val : zdt3Obj x1 = ![0, 1] := by ext i; fin_cases i <;> simp [x1, zdt3Obj_apply]
  have hx3_val : zdt3Obj x3 = ![1 / 4, 1 / 4] := by
    rw [zdt3Obj_apply, coord_zdtPt_zero (by omega), zdtG_zdtPt, div_one, one_mul,
      show 10 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two, hsq4]; ext i; fin_cases i <;> norm_num
  have hx1_p : x1 ∈ Multiobjective.paretoSet (zdtBoxSet n) zdt3Obj :=
    mem_paretoSet_iff_not_exists_dominates.mpr ⟨fun _ ↦ by simp [x1], fun ⟨y, hy, h⟩ ↦ by
      obtain ⟨hle, i, hi⟩ := dominates_iff.mp h; have h0 := hle 0; rw [hx1_val, zdt3Obj_0] at h0
      have hy0 : coord y 0 = 0 := le_antisymm h0 (coord_mem_Icc hy 0).1
      have := zdt3Obj_1_ge_profile hy; rw [hy0, Real.sqrt_zero, zero_mul] at this
      rw [hx1_val] at hi; fin_cases i <;> dsimp at hi <;> [rw [zdt3Obj_0, hy0] at hi; skip] <;>
        linarith⟩
  have hx3_p : x3 ∈ Multiobjective.paretoSet (zdtBoxSet n) zdt3Obj :=
    mem_paretoSet_iff_not_exists_dominates.mpr ⟨zdtPt_mem _ ⟨by norm_num, by norm_num⟩,
      fun ⟨y, hy, h⟩ ↦ by
        obtain ⟨hle, i, hi⟩ := dominates_iff.mp h; have h0 := hle 0; have h1 := hle 1
        rw [hx3_val, zdt3Obj_0] at h0; rw [hx3_val] at h1 hi; dsimp at h0 h1
        fin_cases i <;> dsimp at hi <;> [rw [zdt3Obj_0] at hi; skip] <;>
          nlinarith [(Real.sqrt_le_sqrt h0).trans_eq hsq4, zdt3Obj_1_ge_profile hy,
            (coord_mem_Icc hy 0).1, Real.sin_le_one (10 * Real.pi * coord y 0)]⟩
  have hgap : ∀ x ∈ Multiobjective.paretoSet (zdtBoxSet n) zdt3Obj,
      coord x 0 ∉ Set.Icc (2 / 15 : ℝ) (1 / 6) := fun x hx hx0 ↦ by
    rw [mem_paretoSet_iff_not_exists_dominates] at hx
    have hd1 : zdt3Obj (zdtPt n (1 / 10)) 1 < 69 / 100 := by
      rw [zdt3Obj_1, coord_zdtPt_zero (by omega), zdtG_zdtPt, div_one, one_mul,
        show 10 * Real.pi * (1 / 10 : ℝ) = Real.pi by ring, Real.sin_pi]
      linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (31 / 100 : ℝ) ^ 2 < 1 / 10)]
    have hx1 : (704 / 1000 : ℝ) < zdt3Obj x 1 := by
      have hsq : Real.sqrt (coord x 0) < 41 / 100 := (Real.sqrt_lt' (by norm_num)).mpr
        (by linarith [hx0.2])
      nlinarith [hx0.1, sin_le_neg_sqrt_three_div_two (10 * Real.pi * coord x 0)
        ⟨by nlinarith [Real.pi_pos, hx0.1], by nlinarith [Real.pi_pos, hx0.2]⟩,
        Real.lt_sqrt_of_sq_lt (by norm_num : (172 / 100 : ℝ) ^ 2 < 3), zdt3Obj_1_ge_profile hx.1]
    have h0 : zdt3Obj (zdtPt n (1 / 10)) 0 < zdt3Obj x 0 := by
      rw [zdt3Obj_0, zdt3Obj_0, coord_zdtPt_zero (by omega)]; linarith [hx0.1]
    exact hx.2 ⟨zdtPt n (1 / 10), zdtPt_mem _ ⟨by norm_num, by norm_num⟩, dominates_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> dsimp <;> [exact h0.le; linarith], 0, h0⟩⟩
  refine ⟨hx1_p, hx3_eq ▸ hx3_p, Multiobjective.mem_paretoFront_iff.mpr ⟨x1,
    Multiobjective.mem_paretoSet_iff.mp hx1_p, hx1_val⟩, mem_paretoFront_zdtPt zdt3Obj (1 / 4)
    hx3_p ![1 / 4, 1 / 4] hx3_val, hgap, fun y hy h ↦ by
      obtain ⟨x, hx, rfl⟩ := Multiobjective.mem_paretoFront_iff.mp hy
      exact hgap x (Multiobjective.mem_paretoSet_iff.mpr hx) (by rwa [zdt3Obj_0] at h)⟩
/-- Topological disconnectedness of the Pareto front of `ZDT3` (`2 ≤ n`). -/
theorem not_isConnected_paretoFront_zdt3 {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsConnected (Multiobjective.paretoFront (zdtBoxSet n) zdt3Obj) := by
  rintro ⟨_, hpre⟩; obtain ⟨_, _, h0, h1, _, hgap⟩ := zdt3_paretoFront_disconnected_witness hn
  obtain ⟨y, _, hyU, hyV⟩ := hpre {y | y 0 < 3 / 20} {y | 3 / 20 < y 0}
    (isOpen_lt (continuous_apply 0) continuous_const)
    (isOpen_lt continuous_const (continuous_apply 0)) (fun y hy ↦ by
      rcases lt_trichotomy (y 0) (3 / 20) with h | _ | h <;>
        [exact Or.inl h; exact absurd ⟨by linarith, by linarith⟩ (hgap y hy); exact Or.inr h])
    ⟨![0, 1], h0, by dsimp; norm_num⟩ ⟨![1 / 4, 1 / 4], h1, by dsimp; norm_num⟩
  exact lt_asymm (show y 0 < 3 / 20 from hyU) (show 3 / 20 < y 0 from hyV)
/-- Non-convexity of the Pareto front of `ZDT3` (`2 ≤ n`). -/
theorem not_convex_paretoFront_zdt3 {n : ℕ} (hn : 2 ≤ n) :
    ¬ Convex ℝ (Multiobjective.paretoFront (zdtBoxSet n) zdt3Obj) := fun hc ↦
  not_isConnected_paretoFront_zdt3 hn
    (hc.isConnected ⟨![0, 1], (zdt3_paretoFront_disconnected_witness hn).2.2.1⟩)

/-! ### Disconnected `m`-objective benchmark `DTLZ7` -/

/-- Auxiliary function `g(xₘ) = 1 + 9 / (n - m + 1) * ∑_{i=m-1}^{n-1} x_i` for `DTLZ7`. -/
noncomputable def dtlz7G {n : ℕ} (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + (9 / ((n - m + 1 : ℕ) : ℝ)) * ∑ i : Fin n, if i.val < m - 1 then 0 else x i
/-- Definitional equality for `dtlz7G`. -/
theorem dtlz7G_def {n : ℕ} (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) : dtlz7G m x =
    1 + (9 / ((n - m + 1 : ℕ) : ℝ)) * ∑ i : Fin n, if i.val < m - 1 then 0 else x i := by rfl
/-- Evaluation formula for `dtlz7G`. -/
@[simp, grind =] theorem dtlz7G_apply {n : ℕ} (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    dtlz7G m x = 1 + (9 / ((n - m + 1 : ℕ) : ℝ)) *
      ∑ i : Fin n, if i.val < m - 1 then 0 else x i := by rfl
/-- Auxiliary function `h` of the `DTLZ7` benchmark. -/
noncomputable def dtlz7H {n : ℕ} (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ) - ∑ j : Fin (m - 1),
    (coord x j.val / (1 + dtlz7G m x)) * (1 + Real.sin (3 * Real.pi * coord x j.val))
/-- Definitional equality for `dtlz7H`. -/
theorem dtlz7H_def {n : ℕ} (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) : dtlz7H m x =
    (m : ℝ) - ∑ j : Fin (m - 1), (coord x j.val / (1 + dtlz7G m x)) *
      (1 + Real.sin (3 * Real.pi * coord x j.val)) := by rfl
/-- Evaluation formula for `dtlz7H`. -/
@[simp, grind =] theorem dtlz7H_apply {n : ℕ} (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    dtlz7H m x = (m : ℝ) - ∑ j : Fin (m - 1), (coord x j.val / (1 + dtlz7G m x)) *
      (1 + Real.sin (3 * Real.pi * coord x j.val)) := by rfl
/-- `m`-objective map of the `DTLZ7` benchmark (Deb et al. 2002). -/
noncomputable def dtlz7Obj {n : ℕ} (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) : ℝ :=
  if j.val < m - 1 then coord x j.val else (1 + dtlz7G m x) * dtlz7H m x / 6
/-- Definitional equality for `dtlz7Obj`. -/
theorem dtlz7Obj_def {n : ℕ} (m : ℕ) : (dtlz7Obj m : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) =
    fun x j ↦ if j.val < m - 1 then coord x j.val else (1 + dtlz7G m x) * dtlz7H m x / 6 := by rfl
/-- Evaluation formula for `dtlz7Obj`. -/
@[simp, grind =] theorem dtlz7Obj_apply {n : ℕ} (m : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin m) : dtlz7Obj m x j =
      if j.val < m - 1 then coord x j.val else (1 + dtlz7G m x) * dtlz7H m x / 6 := by rfl
/-- On `zdtBoxSet n`, `dtlz7G m x ≥ 1`. -/
theorem one_le_dtlz7G {n m : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zdtBoxSet n) :
    1 ≤ dtlz7G m x := by
  rw [dtlz7G_apply]; linarith [mul_nonneg (show 0 ≤ 9 / ((n - m + 1 : ℕ) : ℝ) by positivity)
    (sum_ite_nonneg (fun i : Fin n ↦ i.val < m - 1) (fun i ↦ x i) fun i _ ↦ (hx i).1)]
/-- On `zdtBoxSet n`, `1 + dtlz7G m x > 0`. -/
theorem pos_one_add_dtlz7G {n m : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zdtBoxSet n) :
    0 < 1 + dtlz7G m x := by linarith [one_le_dtlz7G (m := m) hx]
/-- Continuity of `dtlz7G`. -/
theorem continuous_dtlz7G {n m : ℕ} : Continuous (dtlz7G (n := n) m) :=
  continuous_const.add (continuous_const.mul (continuous_sum_ite (fun i : Fin n ↦ i.val < m - 1)
    (fun i x ↦ x i) fun i ↦ (differentiable_coord_fin i).continuous))
/-- Continuity of `dtlz7H` on `zdtBoxSet n`. -/
theorem continuousOn_dtlz7H {n m : ℕ} : ContinuousOn (dtlz7H (n := n) m) (zdtBoxSet n) := by
  have hc := fun k ↦ (continuous_coord (n := n) k).continuousOn (s := zdtBoxSet n)
  have hg := (continuous_dtlz7G (n := n) (m := m)).continuousOn (s := zdtBoxSet n)
  rw [show dtlz7H (n := n) m = _ from funext (dtlz7H_apply m)]
  fun_prop (disch := exact fun _ hx ↦ (pos_one_add_dtlz7G hx).ne')
/-- Continuity of `dtlz7Obj m` on `zdtBoxSet n`. -/
theorem continuousOn_dtlz7Obj {n m : ℕ} : ContinuousOn (dtlz7Obj (n := n) m) (zdtBoxSet n) :=
  continuousOn_pi.mpr fun j ↦ by
    have hg := (continuous_dtlz7G (n := n) (m := m)).continuousOn (s := zdtBoxSet n)
    have hh := continuousOn_dtlz7H (n := n) (m := m)
    by_cases hj : j.val < m - 1 <;> simp only [dtlz7Obj_apply, hj, ↓reduceIte] <;>
      [exact (continuous_coord (n := n) j.val).continuousOn; fun_prop]
/-- Lower bound `1 ≤ dtlz7H m x` on `zdtBoxSet n` when `1 ≤ m`. -/
theorem one_le_dtlz7H {n m : ℕ} (hm : 1 ≤ m) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ zdtBoxSet n) : 1 ≤ dtlz7H m x := by
  have hs : ∑ j : Fin (m - 1), (coord x j.val / (1 + dtlz7G m x)) *
      (1 + Real.sin (3 * Real.pi * coord x j.val)) ≤ ((m - 1 : ℕ) : ℝ) := by
    refine (Finset.sum_le_card_nsmul Finset.univ _ 1 fun j _ ↦ ?_).trans_eq (by simp)
    have hxj := coord_mem_Icc hx j.val; have hg := one_le_dtlz7G (m := m) hx
    have hdiv : coord x j.val / (1 + dtlz7G m x) ≤ 1 / 2 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith [hxj.2])
    nlinarith [Real.sin_le_one (3 * Real.pi * coord x j.val), Real.neg_one_le_sin
      (3 * Real.pi * coord x j.val), div_nonneg hxj.1 (by linarith : 0 ≤ 1 + dtlz7G m x)]
  rw [dtlz7H_apply, Nat.cast_sub hm, Nat.cast_one] at *; linarith
/-- Necessary condition for Pareto optimality in `DTLZ7`: every Pareto-optimal solution satisfies
`x i = 0` for all `i.val ≥ m - 1` (`1 ≤ m ≤ n`). -/
theorem paretoSet_dtlz7_subset {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Multiobjective.paretoSet (zdtBoxSet n) (dtlz7Obj m) ⊆
      {x ∈ zdtBoxSet n | ∀ i : Fin n, m - 1 ≤ i.val → x i = 0} := by
  intro x hx; rw [mem_paretoSet_iff_not_exists_dominates] at hx; have hm_m : m - 1 < m := by omega
  refine ⟨hx.1, by_contra fun hne ↦ ?_⟩; push Not at hne; obtain ⟨i₀, hi₀, hxi₀⟩ := hne
  have hg_gt : 1 < dtlz7G m x := by
    have hs : 0 < ∑ i : Fin n, if i.val < m - 1 then 0 else x i := Finset.sum_pos'
      (fun i _ ↦ by by_cases hi : i.val < m - 1 <;> simp [hi, (hx.1 i).1]) ⟨i₀, Finset.mem_univ
        _, by simp [show ¬ i₀.val < m - 1 by omega, lt_of_le_of_ne (hx.1 i₀).1 hxi₀.symm]⟩
    rw [dtlz7G_apply]; linarith [mul_pos (show 0 < 9 / ((n - m + 1 : ℕ) : ℝ) by positivity) hs]
  let y := (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ if i.val < m - 1 then x i else 0
  have hy : y ∈ zdtBoxSet n := fun i ↦ by dsimp [y]; split_ifs <;> simp [hx.1 i]
  have hy_c (k) (hk : k < m - 1) : coord y k = coord x k := by
    simp only [coord_of_lt _ (by omega : k < n)]; dsimp [y]; simp [hk]
  have hgy : dtlz7G m y = 1 := by
    rw [dtlz7G_apply, sum_ite_eq_zero _ _ fun i hi ↦ by simp [y, hi], mul_zero, add_zero]
  have hlast_eq (w) (hw : w ∈ zdtBoxSet n) : dtlz7Obj m w ⟨m - 1, hm_m⟩ = ((1 + dtlz7G m w) * m
      - ∑ j : Fin (m - 1), coord w j.val * (1 + Real.sin (3 * Real.pi * coord w j.val))) / 6 := by
    simp only [dtlz7Obj_apply, lt_self_iff_false, ↓reduceIte, dtlz7H_apply, mul_sub,
      Finset.mul_sum]; congr 2; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_assoc, mul_div_cancel₀ _ (pos_one_add_dtlz7G hw).ne']
  have hlast_lt : dtlz7Obj m y ⟨m - 1, hm_m⟩ < dtlz7Obj m x ⟨m - 1, hm_m⟩ := by
    rw [hlast_eq y hy, hlast_eq x hx.1, hgy, Finset.sum_congr rfl fun j _ ↦
      by rw [hy_c j.val j.isLt]]; nlinarith [(Nat.cast_pos.mpr hm : (0 : ℝ) < m)]
  refine hx.2 ⟨y, hy, dominates_iff.mpr ⟨fun j ↦ ?_, ⟨m - 1, hm_m⟩, hlast_lt⟩⟩
  by_cases hj : j.val < m - 1
  · simp only [dtlz7Obj_apply, hj, ↓reduceIte]; exact (hy_c j.val hj).le
  · rw [show j = ⟨m - 1, hm_m⟩ from Fin.ext (by dsimp; omega)]; exact hlast_lt.le
/-- Non-convexity of the last objective of `DTLZ7` on `zdtBoxSet n` (`2 ≤ m ≤ n`). -/
theorem not_convexOn_dtlz7Obj_last {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ¬ ConvexOn ℝ (zdtBoxSet n) (fun x ↦ dtlz7Obj m x ⟨m - 1, by omega⟩) :=
  not_convexOn_box_mid (1 / 6) (5 / 6) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by
    have heval (c : ℝ) : dtlz7Obj m (zdtPt n c) ⟨m - 1, by omega⟩ =
        (2 * (m : ℝ) - c * (1 + Real.sin (3 * Real.pi * c))) / 6 := by
      have hgc : dtlz7G m (zdtPt n c) = 1 := by rw [dtlz7G_apply, sum_ite_eq_zero _ _ fun i hi ↦
        zdtPt_tail_zero c 1 le_rfl i (by omega), mul_zero, add_zero]
      simp only [dtlz7Obj_apply, lt_self_iff_false, ↓reduceIte, dtlz7H_apply, hgc]
      rw [Finset.sum_eq_single ⟨0, Nat.sub_pos_of_lt hm⟩ (fun j _ hj ↦ by
        have := j.isLt; have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        rw [coord_of_lt _ (by omega : j.val < n)]; simp [zdtPt, hj0]) (by simp),
        coord_zdtPt_zero (by omega : 1 ≤ n)]; ring
    rw [show (1 / 6 + 5 / 6 : ℝ) / 2 = 1 / 2 by norm_num, heval (1 / 6), heval (5 / 6),
      heval (1 / 2), show 3 * Real.pi * (1 / 6 : ℝ) = Real.pi / 2 by ring,
      show 3 * Real.pi * (5 / 6 : ℝ) = Real.pi / 2 + 2 * Real.pi by ring,
      show 3 * Real.pi * (1 / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_add_pi, Real.sin_pi_div_two]; linarith)

end Papers.arxiv_2402_05955
