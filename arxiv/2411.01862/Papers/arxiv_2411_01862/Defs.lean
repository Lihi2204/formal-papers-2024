

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josefa Caballero, Hanna
   Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani, "Collocation method for a
   functional equation arising in behavioral sciences", arXiv:2411.01862,
   https://arxiv.org/abs/2411.01862, DOI: https://doi.org/10.1016/j.cam.2024.116343. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

/-!
# Core Spaces, Admissible Coefficients, and the Nonlocal Functional Operator

Defines the canonical function spaces and operators for the nonlocal behavioral-science functional
equation on `[0, 1]`:

$$u(x) = T u(x) + f(x), \qquad
T u(x) = \varphi(x) u(\varphi_1(x)) + (1 - \varphi(x)) u(\varphi_2(x)).$$

## Main declarations

* `Papers.arxiv_2411_01862.Icc01`, `Papers.arxiv_2411_01862.pt0`, `Papers.arxiv_2411_01862.pt1`:
  the unit interval `[0, 1]` as `Set.Icc (0 : ℝ) 1` with distinguished endpoints `0` and `1`.
* `Papers.arxiv_2411_01862.extendIcc`: constant extension outside `[0, 1]` via `Set.IccExtend`.
* `Papers.arxiv_2411_01862.lipNorm`: Lipschitz seminorm on `[0, 1]`.
* `Papers.arxiv_2411_01862.H1Icc`, `Papers.arxiv_2411_01862.H1Icc.normAt`: the space $H^1[0, 1]$ of
  Lipschitz continuous functions on `[0, 1]` and its basepoint norm $\|v\|_1 := |v(\xi)| + \|v\|$.
* `Papers.arxiv_2411_01862.H01Icc`: the Banach space $H_0^1[0, 1]$ of Lipschitz functions on
  `[0, 1]` vanishing at both endpoints, equipped with `‖v‖ = lipNorm v`.
* `Papers.arxiv_2411_01862.AdmissibleCoeffs`: admissibility conditions (A) on
  `φ, φ₁, φ₂ ∈ H^1[0, 1]` and `f ∈ H_0^1[0, 1]`.
* `Papers.arxiv_2411_01862.opTRaw`, `Papers.arxiv_2411_01862.opTMap`,
  `Papers.arxiv_2411_01862.opT`, `Papers.arxiv_2411_01862.contractConst`: the nonlocal
  convex-combination operator $T$ on functions and as a bounded linear operator
  `H01Icc →L[ℝ] H01Icc` with norm bound
  `‖opT c‖ ≤ (1 + lipNorm c.phi) * (lipNorm c.phi1 + lipNorm c.phi2)`.

## Source correspondence

Formalizes Section 2 (operator $T$, Assumptions (A)) and the first norm step of Theorem 1 from the
paper.
-/

@[expose] public section

open scoped NNReal Topology

namespace Papers.arxiv_2411_01862

/-! ### Unit interval, constant extension, and Lipschitz seminorm -/

/-- The closed unit interval `[0, 1]` as a subtype of `ℝ`. -/
abbrev Icc01 : Type := Set.Icc (0 : ℝ) 1

/-- Left endpoint `0` of `Icc01`. -/
def pt0 : Icc01 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩

/-- Right endpoint `1` of `Icc01`. -/
def pt1 : Icc01 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩

@[simp] theorem coe_pt0 : (pt0 : ℝ) = 0 := rfl

@[simp] theorem coe_pt1 : (pt1 : ℝ) = 1 := rfl

/-- Any two points of `[0, 1]` are at distance at most `1`. -/
theorem dist_Icc01_le_one (x y : Icc01) : dist x y ≤ 1 := by
  have hx0 : (0 : ℝ) ≤ x := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  have hy0 : (0 : ℝ) ≤ y := y.2.1
  have hy1 : (y : ℝ) ≤ 1 := y.2.2
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- Constant extension of a function on `[0, 1]` to `ℝ` via `Set.IccExtend`. -/
noncomputable def extendIcc (v : Icc01 → ℝ) : ℝ → ℝ := Set.IccExtend zero_le_one v

/-- Definitional formula for `extendIcc`. -/
theorem extendIcc_def (v : Icc01 → ℝ) : extendIcc v = Set.IccExtend zero_le_one v := rfl

@[simp]
theorem extendIcc_of_mem (v : Icc01 → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    extendIcc v x = v ⟨x, hx⟩ :=
  Set.IccExtend_of_mem zero_le_one v hx

/-- Evaluation of `extendIcc` at a subtype element `x : Icc01`. -/
theorem extendIcc_coe (v : Icc01 → ℝ) (x : Icc01) : extendIcc v x = v x :=
  Set.IccExtend_of_mem zero_le_one v x.2

/-- The Lipschitz seminorm `‖v‖ := sup_{x,y ∈ [0,1]} |v(x) - v(y)| / |x - y|`. -/
noncomputable def lipNorm (v : Icc01 → ℝ) : ℝ :=
  sSup (insert (0 : ℝ) {r : ℝ | ∃ x y : Icc01, x ≠ y ∧ r = |v x - v y| / dist x y})

/-- Definitional formula for `lipNorm`. -/
theorem lipNorm_def (v : Icc01 → ℝ) :
    lipNorm v =
      sSup (insert (0 : ℝ) {r : ℝ | ∃ x y : Icc01, x ≠ y ∧ r = |v x - v y| / dist x y}) := rfl

/-- The Lipschitz seminorm is nonnegative. -/
theorem lipNorm_nonneg (v : Icc01 → ℝ) : 0 ≤ lipNorm v := by
  rw [lipNorm_def]
  apply Real.sSup_nonneg
  rintro r (rfl | ⟨x, y, _, rfl⟩)
  · exact le_rfl
  · exact div_nonneg (abs_nonneg _) dist_nonneg

private theorem bddAbove_lipQuotient (v : Icc01 → ℝ) (hv : ∃ K : ℝ≥0, LipschitzWith K v) :
    BddAbove (insert (0 : ℝ) {r : ℝ | ∃ x y : Icc01, x ≠ y ∧ r = |v x - v y| / dist x y}) := by
  obtain ⟨K, hK⟩ := hv
  refine ⟨K, ?_⟩
  rintro r (rfl | ⟨x, y, hxy, rfl⟩)
  · exact K.coe_nonneg
  · rw [div_le_iff₀ (dist_pos.mpr hxy)]
    simpa only [Real.dist_eq] using hK.dist_le_mul x y

/-- Sufficient upper bound `lipNorm v ≤ L` directly from pointwise estimates with `0 ≤ L`. -/
theorem lipNorm_le_of_abs_sub_le {v : Icc01 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x y : Icc01, |v x - v y| ≤ L * dist x y) : lipNorm v ≤ L := by
  rw [lipNorm_def]
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro r (rfl | ⟨x, y, hxy, rfl⟩)
  · exact hL
  · exact (div_le_iff₀ (dist_pos.mpr hxy)).mpr (h x y)

/-- Characterization of `lipNorm v ≤ L` for Lipschitz functions and `0 ≤ L`. -/
theorem lipNorm_le_iff {v : Icc01 → ℝ} (hv : ∃ K : ℝ≥0, LipschitzWith K v) {L : ℝ}
    (hL : 0 ≤ L) :
    lipNorm v ≤ L ↔ ∀ x y : Icc01, |v x - v y| ≤ L * dist x y := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ lipNorm_le_of_abs_sub_le hL h⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · rw [← div_le_iff₀ (dist_pos.mpr hxy)]
    exact (le_csSup (bddAbove_lipQuotient v hv)
      (Set.mem_insert_of_mem 0 ⟨x, y, hxy, rfl⟩)).trans h

/-- Pointwise increment bound `|v x - v y| ≤ lipNorm v * dist x y`. -/
theorem abs_sub_le_lipNorm_mul_dist {v : Icc01 → ℝ} (hv : ∃ K : ℝ≥0, LipschitzWith K v)
    (x y : Icc01) : |v x - v y| ≤ lipNorm v * dist x y :=
  (lipNorm_le_iff hv (lipNorm_nonneg v)).mp le_rfl x y

/-- A Lipschitz function is Lipschitz with NNReal constant `(lipNorm v).toNNReal`. -/
theorem lipschitzWith_lipNorm {v : Icc01 → ℝ} (hv : ∃ K : ℝ≥0, LipschitzWith K v) :
    LipschitzWith (lipNorm v).toNNReal v :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.coe_toNNReal _ (lipNorm_nonneg v)]
    exact abs_sub_le_lipNorm_mul_dist hv x y

@[simp]
theorem lipNorm_const (c : ℝ) : lipNorm (fun _ : Icc01 ↦ c) = 0 :=
  le_antisymm (lipNorm_le_of_abs_sub_le le_rfl fun _ _ ↦ by simp) (lipNorm_nonneg _)

@[simp]
theorem lipNorm_zero : lipNorm (0 : Icc01 → ℝ) = 0 :=
  lipNorm_const 0

@[simp]
theorem lipNorm_neg (v : Icc01 → ℝ) : lipNorm (fun x ↦ -v x) = lipNorm v := by
  rw [lipNorm_def, lipNorm_def]
  congr 1; ext r
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
  refine or_congr_right (exists_congr fun x ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ ?_)
  rw [show |-v x - -v y| = |v x - v y| by rw [← abs_neg]; ring_nf]

/-- Subadditivity of `lipNorm` for Lipschitz functions. -/
theorem lipNorm_add_le {u v : Icc01 → ℝ} (hu : ∃ K : ℝ≥0, LipschitzWith K u)
    (hv : ∃ K : ℝ≥0, LipschitzWith K v) :
    lipNorm (fun x ↦ u x + v x) ≤ lipNorm u + lipNorm v :=
  lipNorm_le_of_abs_sub_le (add_nonneg (lipNorm_nonneg u) (lipNorm_nonneg v)) fun x y ↦ by
    calc |u x + v x - (u y + v y)| = |(u x - u y) + (v x - v y)| := by ring_nf
      _ ≤ |u x - u y| + |v x - v y| := abs_add_le _ _
      _ ≤ lipNorm u * dist x y + lipNorm v * dist x y :=
          add_le_add (abs_sub_le_lipNorm_mul_dist hu x y) (abs_sub_le_lipNorm_mul_dist hv x y)
      _ = (lipNorm u + lipNorm v) * dist x y := by ring

/-- Positive homogeneity of `lipNorm` for Lipschitz functions. -/
theorem lipNorm_smul (a : ℝ) {v : Icc01 → ℝ} (hv : ∃ K : ℝ≥0, LipschitzWith K v) :
    lipNorm (fun x ↦ a * v x) = |a| * lipNorm v := by
  have hav : ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ a * v x) :=
    ⟨‖a‖₊ * (lipNorm v).toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, show a * v x - a * v y = a * (v x - v y) by ring, abs_mul, NNReal.coe_mul,
        coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ (lipNorm_nonneg v), mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_sub_le_lipNorm_mul_dist hv x y) (abs_nonneg a)⟩
  apply le_antisymm
  · refine lipNorm_le_of_abs_sub_le (mul_nonneg (abs_nonneg a) (lipNorm_nonneg v)) fun x y ↦ ?_
    rw [show a * v x - a * v y = a * (v x - v y) by ring, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_lipNorm_mul_dist hv x y) (abs_nonneg a)
  · rcases eq_or_lt_of_le (abs_nonneg a) with ha0 | hapos
    · rw [← ha0, zero_mul]; exact lipNorm_nonneg _
    · rw [← le_div_iff₀' hapos, lipNorm_le_iff hv (div_nonneg (lipNorm_nonneg _) hapos.le)]
      intro x y
      have hscaled := abs_sub_le_lipNorm_mul_dist hav x y
      rw [show a * v x - a * v y = a * (v x - v y) by ring, abs_mul] at hscaled
      rw [div_mul_eq_mul_div, le_div_iff₀' hapos]
      linarith

/-- Product bound `lipNorm (u * v) ≤ M_u * lipNorm v + lipNorm u * M_v`. -/
theorem lipNorm_mul_le {u v : Icc01 → ℝ} (hu : ∃ K : ℝ≥0, LipschitzWith K u)
    (hv : ∃ K : ℝ≥0, LipschitzWith K v) {Mu Mv : ℝ} (hMu : ∀ x, |u x| ≤ Mu)
    (hMv : ∀ x, |v x| ≤ Mv) :
    lipNorm (fun x ↦ u x * v x) ≤ Mu * lipNorm v + lipNorm u * Mv := by
  have hMu_nonneg : 0 ≤ Mu := (abs_nonneg (u pt0)).trans (hMu pt0)
  have hMv_nonneg : 0 ≤ Mv := (abs_nonneg (v pt0)).trans (hMv pt0)
  refine lipNorm_le_of_abs_sub_le
    (add_nonneg (mul_nonneg hMu_nonneg (lipNorm_nonneg v))
      (mul_nonneg (lipNorm_nonneg u) hMv_nonneg))
    fun x y ↦ ?_
  calc |u x * v x - u y * v y|
      = |u x * (v x - v y) + (u x - u y) * v y| := by ring_nf
    _ ≤ |u x * (v x - v y)| + |(u x - u y) * v y| := abs_add_le _ _
    _ = |u x| * |v x - v y| + |u x - u y| * |v y| := by rw [abs_mul, abs_mul]
    _ ≤ Mu * (lipNorm v * dist x y) + (lipNorm u * dist x y) * Mv := add_le_add
        (mul_le_mul (hMu x) (abs_sub_le_lipNorm_mul_dist hv x y) (abs_nonneg _) hMu_nonneg)
        (mul_le_mul (abs_sub_le_lipNorm_mul_dist hu x y) (hMv y) (abs_nonneg _)
          (mul_nonneg (lipNorm_nonneg u) dist_nonneg))
    _ = (Mu * lipNorm v + lipNorm u * Mv) * dist x y := by ring

/-- Composition bound `lipNorm (v ∘ w) ≤ lipNorm v * lipNorm (fun x ↦ (w x : ℝ))`. -/
theorem lipNorm_comp_le {v : Icc01 → ℝ} (hv : ∃ K : ℝ≥0, LipschitzWith K v) {w : Icc01 → Icc01}
    (hw : ∃ K : ℝ≥0, LipschitzWith K fun x ↦ (w x : ℝ)) :
    lipNorm (fun x ↦ v (w x)) ≤ lipNorm v * lipNorm (fun x ↦ (w x : ℝ)) := by
  refine lipNorm_le_of_abs_sub_le (mul_nonneg (lipNorm_nonneg _) (lipNorm_nonneg _)) fun x y ↦ ?_
  calc |v (w x) - v (w y)| ≤ lipNorm v * dist (w x) (w y) :=
      abs_sub_le_lipNorm_mul_dist hv (w x) (w y)
    _ ≤ lipNorm v * (lipNorm (fun z ↦ (w z : ℝ)) * dist x y) := by
      gcongr
      · exact lipNorm_nonneg v
      · simpa only [Subtype.dist_eq, Real.dist_eq] using
          abs_sub_le_lipNorm_mul_dist hw x y
    _ = (lipNorm v * lipNorm (fun z ↦ (w z : ℝ))) * dist x y := by ring

/-- A Lipschitz function on `[0, 1]` has zero `lipNorm` iff it is constant. -/
theorem lipNorm_eq_zero_iff {v : Icc01 → ℝ} (hv : ∃ K : ℝ≥0, LipschitzWith K v) :
    lipNorm v = 0 ↔ ∀ x y : Icc01, v x = v y := by
  constructor
  · intro h x y
    have hle := abs_sub_le_lipNorm_mul_dist hv x y
    rw [h, zero_mul] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  · intro h
    exact le_antisymm (lipNorm_le_of_abs_sub_le le_rfl fun x y ↦ by simp [h x y]) (lipNorm_nonneg _)

/-! ### The space `H^1[0, 1]` of Lipschitz functions -/

/-- The space $H^1[0, 1]$ of Lipschitz continuous real-valued functions on `[0, 1]`. -/
structure H1Icc where
  /-- Underlying continuous function on `[0, 1]`. -/
  toContinuousMap : C(Icc01, ℝ)
  /-- Global Lipschitz witness on `[0, 1]`. -/
  lipschitz : ∃ K : ℝ≥0, LipschitzWith K toContinuousMap

namespace H1Icc

/-- Coercion from `H1Icc` to functions `Icc01 → ℝ`. -/
instance instCoeFun : CoeFun H1Icc fun _ ↦ Icc01 → ℝ := ⟨fun v x ↦ v.toContinuousMap x⟩

/-- Pointwise evaluation equality for `H1Icc.toContinuousMap`. -/
theorem toContinuousMap_apply (v : H1Icc) (x : Icc01) : v.toContinuousMap x = v x := rfl

/-- Coercion to `C(Icc01, ℝ)` is injective. -/
theorem toContinuousMap_injective : Function.Injective toContinuousMap := by
  rintro ⟨f, _⟩ ⟨g, _⟩ rfl; rfl

/-- Two `H1Icc` functions are equal iff they agree pointwise on `[0, 1]`. -/
@[ext]
theorem ext {u v : H1Icc} (h : ∀ x, u x = v x) : u = v :=
  toContinuousMap_injective (ContinuousMap.ext h)

/-- Every element of `H1Icc` is continuous. -/
theorem continuous (v : H1Icc) : Continuous (v : Icc01 → ℝ) := v.toContinuousMap.continuous

/-- Every element of `H1Icc` has a Lipschitz constant. -/
theorem lip (v : H1Icc) : ∃ K : ℝ≥0, LipschitzWith K (v : Icc01 → ℝ) := v.lipschitz

/-- Zero function in `H1Icc`. -/
instance : Zero H1Icc := ⟨⟨0, ⟨0, LipschitzWith.const 0⟩⟩⟩

/-- Pointwise addition on `H1Icc`. -/
instance : Add H1Icc :=
  ⟨fun u v ↦
    ⟨u.toContinuousMap + v.toContinuousMap, by
      obtain ⟨Ku, hu⟩ := u.lipschitz
      obtain ⟨Kv, hv⟩ := v.lipschitz
      exact ⟨Ku + Kv, hu.add hv⟩⟩⟩

/-- Pointwise negation on `H1Icc`. -/
instance : Neg H1Icc :=
  ⟨fun u ↦
    ⟨-u.toContinuousMap, by
      obtain ⟨Ku, hu⟩ := u.lipschitz
      exact ⟨Ku, LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa only [ContinuousMap.neg_apply, dist_neg_neg] using hu.dist_le_mul x y⟩⟩⟩

/-- Pointwise subtraction on `H1Icc`. -/
instance : Sub H1Icc :=
  ⟨fun u v ↦
    ⟨u.toContinuousMap - v.toContinuousMap, by
      obtain ⟨Ku, hu⟩ := u.lipschitz
      obtain ⟨Kv, hv⟩ := v.lipschitz
      exact ⟨Ku + Kv, LipschitzWith.of_dist_le_mul fun x y ↦ by
        have h := hu.dist_le_mul x y
        have h' := hv.dist_le_mul x y
        simp only [ContinuousMap.sub_apply, Real.dist_eq, NNReal.coe_add] at h h' ⊢
        calc |u.toContinuousMap x - v.toContinuousMap x -
                (u.toContinuousMap y - v.toContinuousMap y)|
            = |(u.toContinuousMap x - u.toContinuousMap y) -
                (v.toContinuousMap x - v.toContinuousMap y)| := by ring_nf
          _ ≤ |u.toContinuousMap x - u.toContinuousMap y| +
                |v.toContinuousMap x - v.toContinuousMap y| := abs_sub _ _
          _ ≤ (Ku + Kv) * dist x y := by linarith⟩⟩⟩

/-- Real scalar multiplication on `H1Icc`. -/
instance : SMul ℝ H1Icc :=
  ⟨fun a u ↦
    ⟨a • u.toContinuousMap, by
      obtain ⟨Ku, hu⟩ := u.lipschitz
      exact ⟨‖a‖₊ * Ku, LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa only [ContinuousMap.smul_apply, smul_eq_mul, Real.dist_eq, ← mul_sub, abs_mul,
          NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, mul_assoc] using
          mul_le_mul_of_nonneg_left (hu.dist_le_mul x y) (abs_nonneg a)⟩⟩⟩

/-- Natural-number scalar multiplication on `H1Icc`. -/
noncomputable instance : SMul ℕ H1Icc := ⟨fun n u ↦ (n : ℝ) • u⟩
/-- Integer scalar multiplication on `H1Icc`. -/
noncomputable instance : SMul ℤ H1Icc := ⟨fun n u ↦ (n : ℝ) • u⟩

@[simp] theorem toContinuousMap_zero : (0 : H1Icc).toContinuousMap = 0 := rfl
@[simp] theorem toContinuousMap_add (u v : H1Icc) :
    (u + v).toContinuousMap = u.toContinuousMap + v.toContinuousMap := rfl
@[simp] theorem toContinuousMap_neg (u : H1Icc) : (-u).toContinuousMap = -u.toContinuousMap := rfl
@[simp] theorem toContinuousMap_sub (u v : H1Icc) :
    (u - v).toContinuousMap = u.toContinuousMap - v.toContinuousMap := rfl
@[simp] theorem toContinuousMap_smul (a : ℝ) (u : H1Icc) :
    (a • u).toContinuousMap = a • u.toContinuousMap := rfl

@[simp] theorem zero_apply (x : Icc01) : (0 : H1Icc) x = 0 := rfl
@[simp] theorem add_apply (u v : H1Icc) (x : Icc01) : (u + v) x = u x + v x := rfl
@[simp] theorem neg_apply (u : H1Icc) (x : Icc01) : (-u) x = -u x := rfl
@[simp] theorem sub_apply (u v : H1Icc) (x : Icc01) : (u - v) x = u x - v x := rfl
@[simp] theorem smul_apply (a : ℝ) (u : H1Icc) (x : Icc01) : (a • u) x = a * u x := rfl

/-- Additive commutative group structure on `H1Icc`. -/
noncomputable instance instAddCommGroup : AddCommGroup H1Icc :=
  Function.Injective.addCommGroup toContinuousMap toContinuousMap_injective
    toContinuousMap_zero toContinuousMap_add toContinuousMap_neg toContinuousMap_sub
    (fun u n ↦ by ext x; change ((n : ℝ) * u x) = (n • u.toContinuousMap) x; simp)
    (fun u n ↦ by ext x; change ((n : ℝ) * u x) = (n • u.toContinuousMap) x; simp)

/-- Real vector space structure on `H1Icc`. -/
noncomputable instance instModule : Module ℝ H1Icc :=
  Function.Injective.module ℝ
    ({ toFun := toContinuousMap
       map_zero' := toContinuousMap_zero
       map_add' := toContinuousMap_add } : H1Icc →+ C(Icc01, ℝ))
    toContinuousMap_injective toContinuousMap_smul

/-- Constant function as an element of `H1Icc`. -/
def const (c : ℝ) : H1Icc :=
  ⟨ContinuousMap.const Icc01 c, ⟨0, LipschitzWith.const c⟩⟩

@[simp] theorem const_apply (c : ℝ) (x : Icc01) : const c x = c := rfl

/-- The classical basepoint norm `‖v‖₁ := |v(ξ)| + ‖v‖` on `H1Icc` anchored at `ξ ∈ [0, 1]`. -/
noncomputable def normAt (ξ : Icc01) (v : H1Icc) : ℝ := |v ξ| + lipNorm v

/-- Definitional formula for `H1Icc.normAt`. -/
theorem normAt_def (ξ : Icc01) (v : H1Icc) : normAt ξ v = |v ξ| + lipNorm v := rfl

/-- Nonnegativity of `H1Icc.normAt`. -/
theorem normAt_nonneg (ξ : Icc01) (v : H1Icc) : 0 ≤ normAt ξ v :=
  add_nonneg (abs_nonneg _) (lipNorm_nonneg _)

end H1Icc

/-! ### The Banach space `H_0^1[0, 1]` of Lipschitz functions vanishing at `0` and `1` -/

/-- The Banach space $H_0^1[0, 1]$ of Lipschitz functions on `[0, 1]` satisfying
`v(0) = v(1) = 0`, endowed with the Lipschitz norm `‖v‖ = lipNorm v`. -/
structure H01Icc where
  /-- Underlying `H1Icc` function. -/
  toH1 : H1Icc
  /-- Left Dirichlet boundary condition `v(0) = 0`. -/
  map_pt0 : toH1 pt0 = 0
  /-- Right Dirichlet boundary condition `v(1) = 0`. -/
  map_pt1 : toH1 pt1 = 0

namespace H01Icc

/-- Coercion from `H01Icc` to functions `Icc01 → ℝ`. -/
instance instCoeFun : CoeFun H01Icc fun _ ↦ Icc01 → ℝ := ⟨fun v x ↦ v.toH1 x⟩

/-- Underlying continuous map on `[0, 1]`. -/
def toContinuousMap (v : H01Icc) : C(Icc01, ℝ) := v.toH1.toContinuousMap

/-- Pointwise evaluation equality for `H01Icc.toContinuousMap`. -/
theorem toContinuousMap_apply (v : H01Icc) (x : Icc01) : v.toContinuousMap x = v x := rfl

/-- Pointwise evaluation equality for `H01Icc.toH1`. -/
theorem toH1_apply (v : H01Icc) (x : Icc01) : v.toH1 x = v x := rfl

/-- Coercion to `H1Icc` is injective. -/
theorem toH1_injective : Function.Injective toH1 := by
  rintro ⟨u, _, _⟩ ⟨v, _, _⟩ rfl; rfl

/-- Coercion to `C(Icc01, ℝ)` is injective. -/
theorem toContinuousMap_injective : Function.Injective toContinuousMap :=
  H1Icc.toContinuousMap_injective.comp toH1_injective

/-- Two elements of `H01Icc` are equal iff they agree pointwise on `[0, 1]`. -/
@[ext]
theorem ext {u v : H01Icc} (h : ∀ x, u x = v x) : u = v :=
  toH1_injective (H1Icc.ext h)

@[simp] theorem apply_pt0 (v : H01Icc) : v pt0 = 0 := v.map_pt0
@[simp] theorem apply_pt1 (v : H01Icc) : v pt1 = 0 := v.map_pt1

/-- Every element of `H01Icc` is continuous. -/
theorem continuous (v : H01Icc) : Continuous (v : Icc01 → ℝ) := v.toH1.continuous

/-- Every element of `H01Icc` has a Lipschitz constant. -/
theorem lip (v : H01Icc) : ∃ K : ℝ≥0, LipschitzWith K (v : Icc01 → ℝ) := v.toH1.lip

/-- Zero function in `H01Icc`. -/
instance : Zero H01Icc := ⟨⟨0, rfl, rfl⟩⟩

/-- Pointwise addition on `H01Icc`. -/
instance : Add H01Icc :=
  ⟨fun u v ↦ ⟨u.toH1 + v.toH1, by simp [u.map_pt0, v.map_pt0], by simp [u.map_pt1, v.map_pt1]⟩⟩

/-- Pointwise negation on `H01Icc`. -/
instance : Neg H01Icc :=
  ⟨fun u ↦ ⟨-u.toH1, by simp [u.map_pt0], by simp [u.map_pt1]⟩⟩

/-- Pointwise subtraction on `H01Icc`. -/
instance : Sub H01Icc :=
  ⟨fun u v ↦ ⟨u.toH1 - v.toH1, by simp [u.map_pt0, v.map_pt0], by simp [u.map_pt1, v.map_pt1]⟩⟩

/-- Real scalar multiplication on `H01Icc`. -/
instance : SMul ℝ H01Icc :=
  ⟨fun a u ↦ ⟨a • u.toH1, by simp [u.map_pt0], by simp [u.map_pt1]⟩⟩

/-- Natural-number scalar multiplication on `H01Icc`. -/
noncomputable instance : SMul ℕ H01Icc := ⟨fun n u ↦ (n : ℝ) • u⟩
/-- Integer scalar multiplication on `H01Icc`. -/
noncomputable instance : SMul ℤ H01Icc := ⟨fun n u ↦ (n : ℝ) • u⟩

@[simp] theorem toH1_zero : (0 : H01Icc).toH1 = 0 := rfl
@[simp] theorem toH1_add (u v : H01Icc) : (u + v).toH1 = u.toH1 + v.toH1 := rfl
@[simp] theorem toH1_neg (u : H01Icc) : (-u).toH1 = -u.toH1 := rfl
@[simp] theorem toH1_sub (u v : H01Icc) : (u - v).toH1 = u.toH1 - v.toH1 := rfl
@[simp] theorem toH1_smul (a : ℝ) (u : H01Icc) : (a • u).toH1 = a • u.toH1 := rfl

@[simp] theorem zero_apply (x : Icc01) : (0 : H01Icc) x = 0 := rfl
@[simp] theorem add_apply (u v : H01Icc) (x : Icc01) : (u + v) x = u x + v x := rfl
@[simp] theorem neg_apply (u : H01Icc) (x : Icc01) : (-u) x = -u x := rfl
@[simp] theorem sub_apply (u v : H01Icc) (x : Icc01) : (u - v) x = u x - v x := rfl
@[simp] theorem smul_apply (a : ℝ) (u : H01Icc) (x : Icc01) : (a • u) x = a * u x := rfl

/-- Additive commutative group structure on `H01Icc`. -/
noncomputable instance instAddCommGroup : AddCommGroup H01Icc :=
  Function.Injective.addCommGroup toH1 toH1_injective toH1_zero toH1_add toH1_neg toH1_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `H01Icc`. -/
noncomputable instance instModule : Module ℝ H01Icc :=
  Function.Injective.module ℝ
    ({ toFun := toH1
       map_zero' := toH1_zero
       map_add' := toH1_add } : H01Icc →+ H1Icc)
    toH1_injective toH1_smul

/-- Norm `‖v‖ = lipNorm v` on `H_0^1[0, 1]`. -/
noncomputable instance instNorm : Norm H01Icc := ⟨fun v ↦ lipNorm v⟩

/-- Definitional formula `‖v‖ = lipNorm v` on `H01Icc`. -/
theorem norm_def (v : H01Icc) : ‖v‖ = lipNorm v := rfl

/-- Normed additive commutative group structure on `H01Icc` for `‖v‖ = lipNorm v`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup H01Icc :=
  let core : NormedSpace.Core ℝ H01Icc :=
    { norm_nonneg := fun v ↦ lipNorm_nonneg v
      norm_smul := fun a v ↦ by
        rw [norm_def, norm_def, Real.norm_eq_abs]
        exact lipNorm_smul a v.lip
      norm_triangle := fun u v ↦ by
        rw [norm_def, norm_def, norm_def]
        exact lipNorm_add_le u.lip v.lip
      norm_eq_zero_iff := fun v ↦ by
        refine ⟨fun hv ↦ ext fun x ↦ ?_, ?_⟩
        · have hconst := (lipNorm_eq_zero_iff v.lip).mp hv x pt0
          rwa [apply_pt0] at hconst
        · rintro rfl; exact lipNorm_zero }
  NormedAddCommGroup.ofCore core

/-- Normed `ℝ`-vector space structure on `H01Icc`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ H01Icc :=
  { toModule := inferInstance
    norm_smul_le := fun a v ↦ by
      rw [norm_def, norm_def, Real.norm_eq_abs]
      exact (lipNorm_smul a v.lip).le }

/-- Pointwise bound `|v x| ≤ ‖v‖` for `v : H01Icc`. -/
theorem abs_apply_le_norm (v : H01Icc) (x : Icc01) : |v x| ≤ ‖v‖ := by
  calc |v x| = |v x - v pt0| := by simp
    _ ≤ lipNorm v * dist x pt0 := abs_sub_le_lipNorm_mul_dist v.lip x pt0
    _ ≤ lipNorm v * 1 := mul_le_mul_of_nonneg_left (dist_Icc01_le_one x pt0) (lipNorm_nonneg _)
    _ = ‖v‖ := by rw [norm_def, mul_one]

/-- The supremum norm on `C([0, 1], ℝ)` is controlled by the `H01Icc` Lipschitz norm:
`‖v‖_∞ ≤ ‖v‖`. -/
theorem norm_toContinuousMap_le (v : H01Icc) : ‖v.toContinuousMap‖ ≤ ‖v‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun x ↦ by
    simpa only [Real.norm_eq_abs, toContinuousMap_apply] using abs_apply_le_norm v x

/-- Continuous linear inclusion of `H01Icc` into `C([0, 1], ℝ)` endowed with the supremum norm. -/
noncomputable def toContinuousMapCLM : H01Icc →L[ℝ] C(Icc01, ℝ) :=
  LinearMap.mkContinuous
    { toFun := toContinuousMap
      map_add' := fun u v ↦ by ext x; simp [toContinuousMap_apply]
      map_smul' := fun a u ↦ by ext x; simp [toContinuousMap_apply] }
    1 fun v ↦ by rw [one_mul]; exact norm_toContinuousMap_le v

@[simp]
theorem toContinuousMapCLM_apply (v : H01Icc) : toContinuousMapCLM v = v.toContinuousMap := rfl

/-- Completeness of the Banach space `H_0^1[0, 1]`. -/
noncomputable instance instCompleteSpace : CompleteSpace H01Icc :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hcont_cauchy : CauchySeq fun n ↦ (u n).toContinuousMap :=
      toContinuousMapCLM.uniformContinuous.comp_cauchySeq hu
    obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hcont_cauchy
    have hpt : ∀ x : Icc01, Filter.Tendsto (fun n ↦ u n x) Filter.atTop (𝓝 (F x)) := fun x ↦
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp hF).tendsto_at x
    have hF0 : F pt0 = 0 :=
      tendsto_nhds_unique (hpt pt0) (by simp only [apply_pt0]; exact tendsto_const_nhds)
    have hF1 : F pt1 = 0 :=
      tendsto_nhds_unique (hpt pt1) (by simp only [apply_pt1]; exact tendsto_const_nhds)
    have htail_lip : ∀ N : ℕ, ∀ C : ℝ, 0 ≤ C →
        (∀ n ≥ N, ‖u n - u N‖ ≤ C) →
        ∀ x y : Icc01, |(F x - u N x) - (F y - u N y)| ≤ C * dist x y := by
      intro N C _ hbound x y
      have hlim : Filter.Tendsto (fun n ↦ |(u n x - u N x) - (u n y - u N y)|)
          Filter.atTop (𝓝 |(F x - u N x) - (F y - u N y)|) :=
        (((hpt x).sub tendsto_const_nhds).sub ((hpt y).sub tendsto_const_nhds)).abs
      refine le_of_tendsto hlim ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hdiff : |(u n x - u N x) - (u n y - u N y)| = |(u n - u N) x - (u n - u N) y| := by
        simp only [sub_apply]
      rw [hdiff]
      exact (abs_sub_le_lipNorm_mul_dist (u n - u N).lip x y).trans
        (mul_le_mul_of_nonneg_right (by rw [← norm_def]; exact hbound n hn) dist_nonneg)
    rcases Metric.cauchySeq_iff.mp hu 1 zero_lt_one with ⟨N₀, hN₀⟩
    have h1 : ∀ n ≥ N₀, ‖u n - u N₀‖ ≤ 1 := fun n hn ↦ by
      simpa only [dist_eq_norm] using (hN₀ n hn N₀ le_rfl).le
    have hF_sub_lip : ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ F x - u N₀ x) :=
      ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
          htail_lip N₀ 1 zero_le_one h1 x y⟩
    obtain ⟨K₀, hK₀⟩ := (u N₀).lip
    obtain ⟨K₁, hK₁⟩ := hF_sub_lip
    have hF_lip : ∃ K : ℝ≥0, LipschitzWith K F :=
      ⟨K₁ + K₀, LipschitzWith.of_dist_le_mul fun x y ↦ by
        have had := (hK₁.add hK₀).dist_le_mul x y
        simpa only [Pi.add_apply, sub_add_cancel] using had⟩
    let limit : H01Icc := ⟨⟨F, hF_lip⟩, hF0, hF1⟩
    refine ⟨limit, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    rcases Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
    refine ⟨N₁, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hbound_n : ∀ m ≥ N₁, ‖u m - u N₁‖ ≤ ε / 2 := fun m hm ↦ by
      simpa only [dist_eq_norm] using (hN₁ m hm N₁ le_rfl).le
    have hrem : ‖limit - u N₁‖ ≤ ε / 2 := by
      rw [norm_def]
      exact lipNorm_le_of_abs_sub_le (half_pos hε).le fun x y ↦ htail_lip N₁ (ε / 2)
        (half_pos hε).le hbound_n x y
    have hstep : ‖u n - u N₁‖ < ε / 2 := by
      simpa only [dist_eq_norm] using hN₁ n hn N₁ le_rfl
    calc ‖limit - u n‖
        = ‖(limit - u N₁) - (u n - u N₁)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖limit - u N₁‖ + ‖u n - u N₁‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hrem hstep
      _ = ε := add_halves ε

end H01Icc

/-! ### Admissible coefficients (A) and the nonlocal operator `T` -/

/-- Admissible coefficient quadruple `(φ, φ₁, φ₂, f)` satisfying assumptions `(A)`:
`φ, φ₁, φ₂ ∈ H^1[0, 1]`, `φ(0) = 0`, `φ(1) = 1`, `φ₁(1) = 1`, `φ₂(0) = 0`, all three map
`[0, 1]` into `[0, 1]`, and `f ∈ H_0^1[0, 1]`. -/
@[ext]
structure AdmissibleCoeffs where
  /-- Weight coefficient `φ ∈ H^1[0, 1]`. -/
  phi : H1Icc
  /-- First delay map `φ₁ ∈ H^1[0, 1]`. -/
  phi1 : H1Icc
  /-- Second delay map `φ₂ ∈ H^1[0, 1]`. -/
  phi2 : H1Icc
  /-- Forcing function `f ∈ H_0^1[0, 1]`. -/
  f : H01Icc
  /-- Weight boundary condition `φ(0) = 0`. -/
  phi_zero : phi pt0 = 0
  /-- Weight boundary condition `φ(1) = 1`. -/
  phi_one : phi pt1 = 1
  /-- Lower range bound `0 ≤ φ(x)` on `[0, 1]`. -/
  phi_nonneg : ∀ x, 0 ≤ phi x
  /-- Upper range bound `φ(x) ≤ 1` on `[0, 1]`. -/
  phi_le_one : ∀ x, phi x ≤ 1
  /-- First delay anchor `φ₁(1) = 1`. -/
  phi1_one : phi1 pt1 = 1
  /-- Lower range bound `0 ≤ φ₁(x)` on `[0, 1]`. -/
  phi1_nonneg : ∀ x, 0 ≤ phi1 x
  /-- Upper range bound `φ₁(x) ≤ 1` on `[0, 1]`. -/
  phi1_le_one : ∀ x, phi1 x ≤ 1
  /-- Second delay anchor `φ₂(0) = 0`. -/
  phi2_zero : phi2 pt0 = 0
  /-- Lower range bound `0 ≤ φ₂(x)` on `[0, 1]`. -/
  phi2_nonneg : ∀ x, 0 ≤ phi2 x
  /-- Upper range bound `φ₂(x) ≤ 1` on `[0, 1]`. -/
  phi2_le_one : ∀ x, phi2 x ≤ 1

namespace AdmissibleCoeffs

/-- Subtype-valued first delay map `φ₁ : [0, 1] → [0, 1]`. -/
def phi1Val (c : AdmissibleCoeffs) (x : Icc01) : Icc01 :=
  ⟨c.phi1 x, c.phi1_nonneg x, c.phi1_le_one x⟩

/-- Subtype-valued second delay map `φ₂ : [0, 1] → [0, 1]`. -/
def phi2Val (c : AdmissibleCoeffs) (x : Icc01) : Icc01 :=
  ⟨c.phi2 x, c.phi2_nonneg x, c.phi2_le_one x⟩

@[simp] theorem coe_phi1Val (c : AdmissibleCoeffs) (x : Icc01) : (c.phi1Val x : ℝ) = c.phi1 x := rfl
@[simp] theorem coe_phi2Val (c : AdmissibleCoeffs) (x : Icc01) : (c.phi2Val x : ℝ) = c.phi2 x := rfl

@[simp]
theorem phi1Val_pt1 (c : AdmissibleCoeffs) : c.phi1Val pt1 = pt1 := by
  ext; exact c.phi1_one

@[simp]
theorem phi2Val_pt0 (c : AdmissibleCoeffs) : c.phi2Val pt0 = pt0 := by
  ext; exact c.phi2_zero

end AdmissibleCoeffs

/-- Pointwise action of the nonlocal operator for general weight and delay maps on `[0, 1]`. -/
def opTRaw (phi : Icc01 → ℝ) (phi1 phi2 : Icc01 → Icc01) (u : Icc01 → ℝ) (x : Icc01) : ℝ :=
  phi x * u (phi1 x) + (1 - phi x) * u (phi2 x)

/-- Definitional formula for `opTRaw`. -/
theorem opTRaw_def (phi : Icc01 → ℝ) (phi1 phi2 : Icc01 → Icc01) (u : Icc01 → ℝ) (x : Icc01) :
    opTRaw phi phi1 phi2 u x = phi x * u (phi1 x) + (1 - phi x) * u (phi2 x) := rfl

/-- Pointwise action of `T` associated to admissible coefficients `c` on arbitrary functions
`[0, 1] → ℝ`. -/
def opTMap (c : AdmissibleCoeffs) (u : Icc01 → ℝ) (x : Icc01) : ℝ :=
  opTRaw c.phi c.phi1Val c.phi2Val u x

/-- Definitional formula for `opTMap`. -/
theorem opTMap_def (c : AdmissibleCoeffs) (u : Icc01 → ℝ) (x : Icc01) :
    opTMap c u x = c.phi x * u (c.phi1Val x) + (1 - c.phi x) * u (c.phi2Val x) := rfl

/-- Contraction bound constant `(1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖)` appearing in existence, regularity,
and convergence theorems. -/
noncomputable def contractConst (c : AdmissibleCoeffs) : ℝ :=
  (1 + lipNorm c.phi) * (lipNorm c.phi1 + lipNorm c.phi2)

/-- Definitional formula for `contractConst`. -/
theorem contractConst_def (c : AdmissibleCoeffs) :
    contractConst c = (1 + lipNorm c.phi) * (lipNorm c.phi1 + lipNorm c.phi2) := rfl

/-- Nonnegativity of `contractConst`. -/
theorem contractConst_nonneg (c : AdmissibleCoeffs) : 0 ≤ contractConst c :=
  mul_nonneg (by linarith [lipNorm_nonneg c.phi])
    (add_nonneg (lipNorm_nonneg c.phi1) (lipNorm_nonneg c.phi2))

/-- Pointwise Lipschitz bound for `opTMap c u` with explicit constant `contractConst c * ‖u‖`. -/
theorem opTMap_abs_sub_le (c : AdmissibleCoeffs) (u : H01Icc) (x y : Icc01) :
    |opTMap c u x - opTMap c u y| ≤ contractConst c * ‖u‖ * dist x y := by
  have hu1x : |u (c.phi1Val x)| ≤ ‖u‖ * lipNorm c.phi1 := by
    calc |u (c.phi1Val x)|
        = |u (c.phi1Val x) - u (c.phi1Val pt1)| := by simp
      _ ≤ lipNorm u * dist (c.phi1Val x) (c.phi1Val pt1) :=
          abs_sub_le_lipNorm_mul_dist u.lip _ _
      _ = ‖u‖ * |c.phi1 x - c.phi1 pt1| := by rw [Subtype.dist_eq, Real.dist_eq]; rfl
      _ ≤ ‖u‖ * (lipNorm c.phi1 * dist x pt1) :=
          mul_le_mul_of_nonneg_left (abs_sub_le_lipNorm_mul_dist c.phi1.lip x pt1) (norm_nonneg u)
      _ ≤ ‖u‖ * (lipNorm c.phi1 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (dist_Icc01_le_one x pt1) (lipNorm_nonneg _))
            (norm_nonneg u)
      _ = ‖u‖ * lipNorm c.phi1 := by ring
  have hu2x : |u (c.phi2Val x)| ≤ ‖u‖ * lipNorm c.phi2 := by
    calc |u (c.phi2Val x)|
        = |u (c.phi2Val x) - u (c.phi2Val pt0)| := by simp
      _ ≤ lipNorm u * dist (c.phi2Val x) (c.phi2Val pt0) :=
          abs_sub_le_lipNorm_mul_dist u.lip _ _
      _ = ‖u‖ * |c.phi2 x - c.phi2 pt0| := by rw [Subtype.dist_eq, Real.dist_eq]; rfl
      _ ≤ ‖u‖ * (lipNorm c.phi2 * dist x pt0) :=
          mul_le_mul_of_nonneg_left (abs_sub_le_lipNorm_mul_dist c.phi2.lip x pt0) (norm_nonneg u)
      _ ≤ ‖u‖ * (lipNorm c.phi2 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (dist_Icc01_le_one x pt0) (lipNorm_nonneg _))
            (norm_nonneg u)
      _ = ‖u‖ * lipNorm c.phi2 := by ring
  have h1_lip : |u (c.phi1Val x) - u (c.phi1Val y)| ≤ ‖u‖ * lipNorm c.phi1 * dist x y :=
    (abs_sub_le_lipNorm_mul_dist u.lip _ _).trans <| by
      rw [Subtype.dist_eq, Real.dist_eq, AdmissibleCoeffs.coe_phi1Val, AdmissibleCoeffs.coe_phi1Val]
      calc lipNorm u * |c.phi1 x - c.phi1 y|
          ≤ ‖u‖ * (lipNorm c.phi1 * dist x y) :=
            mul_le_mul_of_nonneg_left (abs_sub_le_lipNorm_mul_dist c.phi1.lip x y) (norm_nonneg u)
        _ = ‖u‖ * lipNorm c.phi1 * dist x y := by ring
  have h2_lip : |u (c.phi2Val x) - u (c.phi2Val y)| ≤ ‖u‖ * lipNorm c.phi2 * dist x y :=
    (abs_sub_le_lipNorm_mul_dist u.lip _ _).trans <| by
      rw [Subtype.dist_eq, Real.dist_eq, AdmissibleCoeffs.coe_phi2Val, AdmissibleCoeffs.coe_phi2Val]
      calc lipNorm u * |c.phi2 x - c.phi2 y|
          ≤ ‖u‖ * (lipNorm c.phi2 * dist x y) :=
            mul_le_mul_of_nonneg_left (abs_sub_le_lipNorm_mul_dist c.phi2.lip x y) (norm_nonneg u)
        _ = ‖u‖ * lipNorm c.phi2 * dist x y := by ring
  have hid : opTMap c u x - opTMap c u y =
      (c.phi x - c.phi y) * (u (c.phi1Val x) - u (c.phi2Val x)) +
        c.phi y * (u (c.phi1Val x) - u (c.phi1Val y)) +
        (1 - c.phi y) * (u (c.phi2Val x) - u (c.phi2Val y)) := by
    simp only [opTMap_def]; ring
  have hphi_b : |c.phi y| ≤ 1 := by
    rw [abs_of_nonneg (c.phi_nonneg y)]; exact c.phi_le_one y
  have h1phi_b : |1 - c.phi y| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (c.phi_le_one y))]; linarith [c.phi_nonneg y]
  have hterm1 : |(c.phi x - c.phi y) * (u (c.phi1Val x) - u (c.phi2Val x))| ≤
      lipNorm c.phi * dist x y * (‖u‖ * lipNorm c.phi1 + ‖u‖ * lipNorm c.phi2) := by
    rw [abs_mul]
    exact mul_le_mul (abs_sub_le_lipNorm_mul_dist c.phi.lip x y)
      ((abs_sub _ _).trans (add_le_add hu1x hu2x)) (abs_nonneg _)
      (mul_nonneg (lipNorm_nonneg _) dist_nonneg)
  have hterm2 : |c.phi y * (u (c.phi1Val x) - u (c.phi1Val y))| ≤
      ‖u‖ * lipNorm c.phi1 * dist x y := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hphi_b h1_lip (abs_nonneg _) zero_le_one
  have hterm3 : |(1 - c.phi y) * (u (c.phi2Val x) - u (c.phi2Val y))| ≤
      ‖u‖ * lipNorm c.phi2 * dist x y := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul h1phi_b h2_lip (abs_nonneg _) zero_le_one
  rw [hid]
  calc |(c.phi x - c.phi y) * (u (c.phi1Val x) - u (c.phi2Val x)) +
          c.phi y * (u (c.phi1Val x) - u (c.phi1Val y)) +
          (1 - c.phi y) * (u (c.phi2Val x) - u (c.phi2Val y))|
      ≤ |(c.phi x - c.phi y) * (u (c.phi1Val x) - u (c.phi2Val x))| +
          |c.phi y * (u (c.phi1Val x) - u (c.phi1Val y))| +
          |(1 - c.phi y) * (u (c.phi2Val x) - u (c.phi2Val y))| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ lipNorm c.phi * dist x y * (‖u‖ * lipNorm c.phi1 + ‖u‖ * lipNorm c.phi2) +
          ‖u‖ * lipNorm c.phi1 * dist x y + ‖u‖ * lipNorm c.phi2 * dist x y :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = contractConst c * ‖u‖ * dist x y := by rw [contractConst_def]; ring

/-- Action of `T` on an `H01Icc` element as an element of `H01Icc`. -/
noncomputable def opTApp (c : AdmissibleCoeffs) (u : H01Icc) : H01Icc :=
  let L : ℝ≥0 := ⟨contractConst c * ‖u‖, mul_nonneg (contractConst_nonneg c) (norm_nonneg u)⟩
  have hLip : LipschitzWith L (opTMap c u) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq]
    change |opTMap c u x - opTMap c u y| ≤ contractConst c * ‖u‖ * dist x y
    exact opTMap_abs_sub_le c u x y
  { toH1 := ⟨⟨opTMap c u, hLip.continuous⟩, ⟨L, hLip⟩⟩
    map_pt0 := by simp [opTMap_def, c.phi_zero]
    map_pt1 := by simp [opTMap_def, c.phi_one] }

/-- Pointwise evaluation of `opTApp`. -/
theorem opTApp_apply (c : AdmissibleCoeffs) (u : H01Icc) (x : Icc01) :
    opTApp c u x = opTMap c u x := rfl

/-- The nonlocal convex-combination operator `T : H_0^1[0, 1] →L[ℝ] H_0^1[0, 1]`. -/
noncomputable def opT (c : AdmissibleCoeffs) : H01Icc →L[ℝ] H01Icc :=
  LinearMap.mkContinuous
    { toFun := opTApp c
      map_add' := fun u v ↦ H01Icc.ext fun x ↦ by
        simp only [opTApp_apply, opTMap_def, H01Icc.add_apply]; ring
      map_smul' := fun a u ↦ H01Icc.ext fun x ↦ by
        simp only [opTApp_apply, opTMap_def, RingHom.id_apply, H01Icc.smul_apply]
        ring }
    (contractConst c)
    fun u ↦ by
      rw [H01Icc.norm_def]
      exact lipNorm_le_of_abs_sub_le (mul_nonneg (contractConst_nonneg c) (norm_nonneg u))
        (opTMap_abs_sub_le c u)

@[simp]
theorem opT_apply (c : AdmissibleCoeffs) (u : H01Icc) (x : Icc01) :
    opT c u x = c.phi x * u (c.phi1Val x) + (1 - c.phi x) * u (c.phi2Val x) := rfl

/-- Operator norm bound `‖T‖ ≤ (1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖)`. -/
theorem opNorm_opT_le (c : AdmissibleCoeffs) : ‖opT c‖ ≤ contractConst c :=
  LinearMap.mkContinuous_norm_le _ (contractConst_nonneg c) _

/-- Image norm bound `‖T u‖ ≤ (1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖) * ‖u‖`. -/
theorem norm_opT_le (c : AdmissibleCoeffs) (u : H01Icc) :
    ‖opT c u‖ ≤ contractConst c * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm (opT c) u).trans
    (mul_le_mul_of_nonneg_right (opNorm_opT_le c) (norm_nonneg u))

end Papers.arxiv_2411_01862
