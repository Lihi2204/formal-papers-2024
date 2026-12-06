module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ergun Akleman, Somyung (David) Oh,
   Youyou Wang, Bekir Tevfik Akgun, Jianer Chen, "Projective Holder-Minkowski Colors:
   A Generalized Set of Commutative & Associative Operations with Inverse Elements for
   Representing and Manipulating Colors", arXiv:2402.10934, https://arxiv.org/abs/2402.10934.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2402_10934.QualitativeAndInverse

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity

/-!
# Algebraic Examples, Low-Pass Filtering, Compositing, and Gooch Approximation

Formalizes Sections 11, 12, and 13 of Akleman et al. (`arXiv:2402.10934`), covering:

- Section 11.1–11.3: the real and complex `H₁` Minkowski vector submodules, barycentric `H₁`
  curves and their convex-hull property.
- Section 11.5 (`subsec_matrices`): 3-channel frequency-coupling material matrices (associative,
  non-commutative) and the `4 × 4` block upper-triangular projective-alpha matrix subalgebra.
- Section 12.1–12.2: `n`-ary `hpRealFinset` low-pass filters (`[min c, max c]` range bounds,
  `p = 1` linear filter, `p → ±∞` morphological limits) and associative non-commutative Porter–Duff
  `over` compositing.
- Section 13: the Gooch & Gooch identity `C(H_p((cos θ + 1, 2), (0, 0))) = (cos θ + 1) / 2`,
  exact `(1, 1)`-inverse cancellation, and the `p → +∞` limit recovering `max (cos θ) 0`.

## Main declarations

- `Papers.arxiv_2402_10934.vectorSubmodule`: `H₁` Minkowski vector submodule `(x, 0)`.
- `Papers.arxiv_2402_10934.barycentricCurve`,
  `Papers.arxiv_2402_10934.barycentricCurve_proj_mem_convexHull`: rational parametric curve in
  `HMColor` and its convex-hull property.
- `Papers.arxiv_2402_10934.matrix_mulVec_minkowski`,
  `Papers.arxiv_2402_10934.exists_noncomm_material_matrices`,
  `Papers.arxiv_2402_10934.IsProjAlphaMatrix`,
  `Papers.arxiv_2402_10934.projAlphaSubalgebra`: 3-channel Minkowski material matrices and `4 × 4`
  block upper-triangular projective-alpha matrix subalgebra with non-commutativity witnesses.
- `Papers.arxiv_2402_10934.hpRealFinset`, `Papers.arxiv_2402_10934.proj_hpRealFinset_between`,
  `Papers.arxiv_2402_10934.tendsto_proj_hpRealFinset_atTop`,
  `Papers.arxiv_2402_10934.tendsto_proj_hpRealFinset_atBot`: `n`-ary Hölder–Minkowski filter and
  asymptotic regimes.
- `Papers.arxiv_2402_10934.overOp`, `Papers.arxiv_2402_10934.overOp_assoc`,
  `Papers.arxiv_2402_10934.overOp_mem_unitInterval`: associative premultiplied Porter–Duff
  `over` compositing.
- `Papers.arxiv_2402_10934.proj_hpReal_gooch`,
  `Papers.arxiv_2402_10934.hpComplex_gooch_inv_cancel`,
  `Papers.arxiv_2402_10934.tendsto_gooch_max_cos_zero`,
  `Papers.arxiv_2402_10934.tendsto_gooch_h1_hp_max_cos_zero`: Gooch shading identities and
  limits.

## Source correspondence

- Section 11 (`sec_Algebras`, `subsec_matrices`): `vectorSubmodule`, `barycentricCurve`,
  `matrix_mulVec_minkowski`, `exists_noncomm_material_matrices`, `IsProjAlphaMatrix`,
  `projAlphaSubalgebra`.
- Section 12 (`sec_Applications`): `hpRealFinset`, `proj_hpRealFinset_between`,
  `tendsto_proj_hpRealFinset_atTop`, `tendsto_proj_hpRealFinset_atBot`, `overOp`,
  `overOp_mem_unitInterval`.
- Section 13 (Discussion): `proj_hpReal_gooch`, `hpComplex_gooch_inv_cancel`,
  `tendsto_gooch_max_cos_zero`, `tendsto_gooch_h1_hp_max_cos_zero`.

## Formalization Notes

- In Section 12.1, the `p → -∞` morphological filter display writes `max(w)` in the denominator
  whereas the `p → -∞` limit `tendsto_proj_hpRealFinset_atBot` has denominator `min(w)` (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2402_10934

open Filter Topology

section Algebras

/-- The Minkowski vector submodule `{(x, 0) | x : α}` of `HMColor α`, closed under `H₁` addition
and scalar multiplication over any semiring `α` (and under negation when `α` is a ring). -/
@[expose] def vectorSubmodule (α : Type*) [Semiring α] : Submodule α (HMColor α) where
  carrier := {v | v.isVector}
  add_mem' {u v} hu hv := by
    change u.a + v.a = 0
    change u.a = 0 at hu
    change v.a = 0 at hv
    rw [hu, hv, add_zero]
  zero_mem' := rfl
  smul_mem' b {v} hv := by
    change b • v.a = 0
    change v.a = 0 at hv
    rw [hv, smul_zero]

/-- Membership characterization for `vectorSubmodule α`. -/
theorem mem_vectorSubmodule_iff {α : Type*} [Semiring α] (v : HMColor α) :
    v ∈ vectorSubmodule α ↔ v.a = 0 := by rfl

/-- `hpReal 1` agrees with `vectorSubmodule ℝ` addition and closes `(x, 0)` elements. -/
theorem hpReal_one_vector (x₀ x₁ : ℝ) :
    hpReal 1 ⟨x₀, 0⟩ ⟨x₁, 0⟩ = ⟨x₀ + x₁, 0⟩ := by
  rw [hpReal_one]
  ext <;> simp

/-- `hpComplex 1` agrees with `vectorSubmodule ℂ` addition and closes `(x, 0)` elements. -/
theorem hpComplex_one_vector (x₀ x₁ : ℂ) :
    hpComplex 1 ⟨x₀, 0⟩ ⟨x₁, 0⟩ = ⟨x₀ + x₁, 0⟩ := by
  rw [hpComplex_one]
  ext <;> simp

/-- Rational parametric curve `H₁(w₀ B₀(t) (x₀, 1), ..., wₙ Bₙ(t) (xₙ, 1))` over a finite index
set `s : Finset ι`. -/
def barycentricCurve {α ι : Type*} [CommRing α] (s : Finset ι) (w : ι → α) (B : ι → α → α)
    (x : ι → α) (t : α) : HMColor α :=
  ∑ i ∈ s, (w i * B i t) • HMColor.mk (x i) 1

@[simp]
theorem barycentricCurve_x {α ι : Type*} [CommRing α] (s : Finset ι) (w : ι → α) (B : ι → α → α)
    (x : ι → α) (t : α) :
    (barycentricCurve s w B x t).x = ∑ i ∈ s, w i * B i t * x i := by
  simp [barycentricCurve]

@[simp]
theorem barycentricCurve_a {α ι : Type*} [CommRing α] (s : Finset ι) (w : ι → α) (B : ι → α → α)
    (x : ι → α) (t : α) :
    (barycentricCurve s w B x t).a = ∑ i ∈ s, w i * B i t := by
  simp [barycentricCurve]

/-- Convex-hull property for `barycentricCurve` over `ℝ`: for positive weights `w i > 0` and
positive basis values `B i t > 0`, the projected curve point lies in the convex hull of the
control points `{x i | i ∈ s}`. -/
theorem barycentricCurve_proj_mem_convexHull {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w : ι → ℝ) (B : ι → ℝ → ℝ) (x : ι → ℝ) (t : ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hB : ∀ i ∈ s, 0 < B i t) :
    (barycentricCurve s w B x t).proj ∈ convexHull ℝ (x '' ↑s) := by
  let u : ι → ℝ := fun i ↦ w i * B i t
  have hu_nonneg : ∀ i ∈ s, 0 ≤ u i := fun i hi ↦ (mul_pos (hw i hi) (hB i hi)).le
  have hu_pos : 0 < ∑ i ∈ s, u i :=
    Finset.sum_pos (fun i hi ↦ mul_pos (hw i hi) (hB i hi)) hs
  have hproj : (barycentricCurve s w B x t).proj = s.centerMass u x := by
    rw [HMColor.proj_eq_div, barycentricCurve_x, barycentricCurve_a, Finset.centerMass]
    simp only [u, smul_eq_mul, div_eq_inv_mul, Finset.mul_sum, mul_assoc]
  rw [hproj]
  exact Finset.centerMass_mem_convexHull s hu_nonneg hu_pos (fun i hi ↦ ⟨i, hi, rfl⟩)

/-- Range bound for `barycentricCurve` over `ℝ` when `0 < w i` and `0 < B i t`. -/
theorem barycentricCurve_proj_between {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w : ι → ℝ) (B : ι → ℝ → ℝ) (x : ι → ℝ) (t : ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hB : ∀ i ∈ s, 0 < B i t) :
    s.inf' hs x ≤ (barycentricCurve s w B x t).proj ∧
      (barycentricCurve s w B x t).proj ≤ s.sup' hs x := by
  have hu_pos : 0 < ∑ i ∈ s, w i * B i t :=
    Finset.sum_pos (fun i hi ↦ mul_pos (hw i hi) (hB i hi)) hs
  rw [HMColor.proj_eq_div, barycentricCurve_x, barycentricCurve_a,
    le_div_iff₀ hu_pos, div_le_iff₀ hu_pos]
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [mul_comm (s.inf' hs x)]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le x hi) (mul_pos (hw i hi) (hB i hi)).le
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [mul_comm (s.sup' hs x)]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' x hi) (mul_pos (hw i hi) (hB i hi)).le

/-- Action of an `n × n` material matrix `M : Matrix (Fin n) (Fin n) α` on `n`-channel
Minkowski vectors `fun j ↦ HMColor.mk (x j) 0` agrees channel-wise with
`∑ j, M i j • HMColor.mk (x j) 0`. -/
theorem matrix_mulVec_minkowski {α : Type*} [CommRing α] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) α) (x : Fin n → α) (i : Fin n) :
    HMColor.mk (Matrix.mulVec M x i) 0 = ∑ j : Fin n, M i j • HMColor.mk (x j) 0 := by
  ext
  · simp [Matrix.mulVec, dotProduct]
  · simp

/-- Predicate for `4 × 4` block upper-triangular projective-alpha matrices whose bottom row has
zeros in the first three columns (`0, 0, 0, b_{α,α}`). -/
def IsProjAlphaMatrix {α : Type*} [Zero α] (M : Matrix (Fin 4) (Fin 4) α) : Prop :=
  ∀ j : Fin 4, j ≠ 3 → M 3 j = 0

/-- The `4 × 4` block upper-triangular projective-alpha matrices form a `Subalgebra` of
`Matrix (Fin 4) (Fin 4) α` over any commutative ring `α`. -/
def projAlphaSubalgebra (α : Type*) [CommRing α] : Subalgebra α (Matrix (Fin 4) (Fin 4) α) where
  carrier := {M | IsProjAlphaMatrix M}
  mul_mem' {A B} hA hB j hj := by
    change (A * B) 3 j = 0
    rw [Matrix.mul_apply, Finset.sum_eq_single 3]
    · exact mul_eq_zero_of_right _ (hB j hj)
    · intro k _ hk
      exact mul_eq_zero_of_left (hA k hk) _
    · intro h3
      exact absurd (Finset.mem_univ 3) h3
  one_mem' j hj := by
    change (1 : Matrix (Fin 4) (Fin 4) α) 3 j = 0
    simp [Ne.symm hj]
  add_mem' {A B} hA hB j hj := by
    change A 3 j + B 3 j = 0
    rw [hA j hj, hB j hj, add_zero]
  zero_mem' j _ := rfl
  algebraMap_mem' r j hj := by
    change algebraMap α (Matrix (Fin 4) (Fin 4) α) r 3 j = 0
    simp [Matrix.algebraMap_eq_diagonal, Ne.symm hj]

/-- Multiplication by a `projAlphaSubalgebra` matrix keeps the alpha coordinate decoupled from the
first three color channels: `(M *ᵥ v) 3 = M 3 3 * v 3`. -/
theorem projAlpha_mulVec_three {α : Type*} [CommRing α] {M : Matrix (Fin 4) (Fin 4) α}
    (hM : IsProjAlphaMatrix M) (v : Fin 4 → α) :
    Matrix.mulVec M v 3 = M 3 3 * v 3 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single 3]
  · intro k _ hk
    rw [hM k hk, zero_mul]
  · intro h3
    exact absurd (Finset.mem_univ 3) h3

/-- 3-channel material matrices in `Matrix (Fin 3) (Fin 3) ℂ` are associative but not
commutative. -/
theorem exists_noncomm_material_matrices :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  refine ⟨A, B, fun h ↦ ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  simp [A, B, Matrix.mul_apply] at h01

/-- `projAlphaSubalgebra ℂ` is associative and non-commutative. -/
theorem exists_noncomm_projAlpha_matrices :
    ∃ A B : projAlphaSubalgebra ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 3) then 1 else 0
  let B : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
    if (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 3) then 1 else 0
  have hA : IsProjAlphaMatrix A := by
    intro j hj
    fin_cases j <;> simp_all [A]
  have hB : IsProjAlphaMatrix B := by
    intro j hj
    fin_cases j <;> simp_all [B]
  refine ⟨⟨A, hA⟩, ⟨B, hB⟩, fun h ↦ ?_⟩
  have hM : A * B = B * A := congrArg Subtype.val h
  have h01 := congrFun (congrFun hM 0) 1
  simp [A, B, Matrix.mul_apply] at h01

end Algebras

section FilteringAndCompositing

/-- `n`-ary Hölder–Minkowski aggregation over a finite index set `s : Finset ι`. -/
@[expose] noncomputable def hpRealFinset {ι : Type*} (p : ℝ) (s : Finset ι) (v : ι → HMColor ℝ) :
    HMColor ℝ :=
  ⟨(∑ i ∈ s, (v i).x ^ p) ^ (1 / p), (∑ i ∈ s, (v i).a ^ p) ^ (1 / p)⟩

@[simp]
theorem hpRealFinset_x {ι : Type*} (p : ℝ) (s : Finset ι) (v : ι → HMColor ℝ) :
    (hpRealFinset p s v).x = (∑ i ∈ s, (v i).x ^ p) ^ (1 / p) := rfl

@[simp]
theorem hpRealFinset_a {ι : Type*} (p : ℝ) (s : Finset ι) (v : ι → HMColor ℝ) :
    (hpRealFinset p s v).a = (∑ i ∈ s, (v i).a ^ p) ^ (1 / p) := rfl

/-- On a singleton `{i}` with strictly positive coordinates and `p ≠ 0`, `hpRealFinset` returns
`v i`. -/
theorem hpRealFinset_singleton {ι : Type*} {p : ℝ} (hp : p ≠ 0) (i : ι) {v : ι → HMColor ℝ}
    (hx : 0 < (v i).x) (ha : 0 < (v i).a) :
    hpRealFinset p {i} v = v i := by
  ext
  · rw [hpRealFinset_x, Finset.sum_singleton, ← Real.rpow_mul hx.le, mul_one_div_cancel hp,
      Real.rpow_one]
  · rw [hpRealFinset_a, Finset.sum_singleton, ← Real.rpow_mul ha.le, mul_one_div_cancel hp,
      Real.rpow_one]

/-- Associative step relation: inserting an element `i ∉ s` into `hpRealFinset` coincides with
the binary operation `hpReal p (v i) (hpRealFinset p s v)` on strictly positive inputs (`p ≠ 0`). -/
theorem hpRealFinset_insert {ι : Type*} [DecidableEq ι] {p : ℝ} (hp : p ≠ 0) {i : ι}
    {s : Finset ι} (his : i ∉ s) (hs : s.Nonempty) {v : ι → HMColor ℝ}
    (hx : ∀ j ∈ insert i s, 0 < (v j).x) (ha : ∀ j ∈ insert i s, 0 < (v j).a) :
    hpRealFinset p (insert i s) v = hpReal p (v i) (hpRealFinset p s v) := by
  have hx_sum : 0 < ∑ j ∈ s, (v j).x ^ p :=
    Finset.sum_pos (fun j hj ↦ Real.rpow_pos_of_pos (hx j (Finset.mem_insert_of_mem hj)) p) hs
  have ha_sum : 0 < ∑ j ∈ s, (v j).a ^ p :=
    Finset.sum_pos (fun j hj ↦ Real.rpow_pos_of_pos (ha j (Finset.mem_insert_of_mem hj)) p) hs
  ext
  · simp only [hpRealFinset_x, hpReal_x, Finset.sum_insert his]
    rw [← Real.rpow_mul hx_sum.le, one_div_mul_cancel hp, Real.rpow_one]
  · simp only [hpRealFinset_a, hpReal_a, Finset.sum_insert his]
    rw [← Real.rpow_mul ha_sum.le, one_div_mul_cancel hp, Real.rpow_one]

/-- Closed-form projection of the `n`-ary weighted Hölder–Minkowski filter:
`C(H_p((wᵢ cᵢ, wᵢ))_{i ∈ s}) = ((∑ wᵢ^p cᵢ^p) / (∑ wᵢ^p))^(1/p)`. -/
theorem proj_hpRealFinset_eq {ι : Type*} {p : ℝ} {s : Finset ι} (hs : s.Nonempty)
    {w c : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) (hc : ∀ i ∈ s, 0 < c i) :
    (hpRealFinset p s (fun i ↦ ⟨w i * c i, w i⟩)).proj =
      ((∑ i ∈ s, (w i) ^ p * (c i) ^ p) / ∑ i ∈ s, (w i) ^ p) ^ (1 / p) := by
  have hnum_pos : 0 < ∑ i ∈ s, (w i * c i) ^ p :=
    Finset.sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (mul_pos (hw i hi) (hc i hi)) p) hs
  have hden_pos : 0 < ∑ i ∈ s, (w i) ^ p :=
    Finset.sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (hw i hi) p) hs
  rw [HMColor.proj_eq_div, hpRealFinset_x, hpRealFinset_a, ← Real.div_rpow hnum_pos.le hden_pos.le]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact Real.mul_rpow (hw i hi).le (hc i hi).le

/-- Range preservation for `n`-ary Hölder–Minkowski filtering: the filtered color always lies
between `min_{i ∈ s} cᵢ` and `max_{i ∈ s} cᵢ`. -/
theorem proj_hpRealFinset_between {ι : Type*} {p : ℝ} (hp : p ≠ 0) {s : Finset ι}
    (hs : s.Nonempty) {w c : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) (hc : ∀ i ∈ s, 0 < c i) :
    s.inf' hs c ≤ (hpRealFinset p s (fun i ↦ ⟨w i * c i, w i⟩)).proj ∧
      (hpRealFinset p s (fun i ↦ ⟨w i * c i, w i⟩)).proj ≤ s.sup' hs c := by
  rw [proj_hpRealFinset_eq hs hw hc]
  set m := s.inf' hs c
  set M := s.sup' hs c
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hs).mpr hc
  have hM_pos : 0 < M :=
    lt_of_lt_of_le hm_pos
      ((Finset.inf'_le c hs.choose_spec).trans (Finset.le_sup' c hs.choose_spec))
  have hnum_pos : 0 < ∑ i ∈ s, (w i) ^ p * (c i) ^ p :=
    Finset.sum_pos (fun i hi ↦
      mul_pos (Real.rpow_pos_of_pos (hw i hi) p) (Real.rpow_pos_of_pos (hc i hi) p)) hs
  have hden_pos : 0 < ∑ i ∈ s, (w i) ^ p :=
    Finset.sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (hw i hi) p) hs
  have hfrac_pos : 0 < (∑ i ∈ s, (w i) ^ p * (c i) ^ p) / ∑ i ∈ s, (w i) ^ p :=
    div_pos hnum_pos hden_pos
  rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
  · have hbound : M ^ p ≤ (∑ i ∈ s, (w i) ^ p * (c i) ^ p) / ∑ i ∈ s, (w i) ^ p ∧
        (∑ i ∈ s, (w i) ^ p * (c i) ^ p) / ∑ i ∈ s, (w i) ^ p ≤ m ^ p := by
      rw [le_div_iff₀ hden_pos, div_le_iff₀ hden_pos]
      constructor
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [mul_comm (M ^ p)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (hc i hi) (Finset.le_sup' c hi) hp_neg.le)
          (Real.rpow_nonneg (hw i hi).le p)
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [mul_comm (m ^ p)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hm_pos (Finset.inf'_le c hi) hp_neg.le)
          (Real.rpow_nonneg (hw i hi).le p)
    have h1p : 1 / p ≤ 0 := (one_div_neg.mpr hp_neg).le
    have h1 := Real.rpow_le_rpow_of_nonpos hfrac_pos hbound.2 h1p
    have h2 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hM_pos p) hbound.1 h1p
    rw [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hp, Real.rpow_one] at h1
    rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp, Real.rpow_one] at h2
    exact ⟨h1, h2⟩
  · have hbound : m ^ p ≤ (∑ i ∈ s, (w i) ^ p * (c i) ^ p) / ∑ i ∈ s, (w i) ^ p ∧
        (∑ i ∈ s, (w i) ^ p * (c i) ^ p) / ∑ i ∈ s, (w i) ^ p ≤ M ^ p := by
      rw [le_div_iff₀ hden_pos, div_le_iff₀ hden_pos]
      constructor
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [mul_comm (m ^ p)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hm_pos.le (Finset.inf'_le c hi) hp_pos.le)
          (Real.rpow_nonneg (hw i hi).le p)
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [mul_comm (M ^ p)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hc i hi).le (Finset.le_sup' c hi) hp_pos.le)
          (Real.rpow_nonneg (hw i hi).le p)
    have h1p : 0 ≤ 1 / p := (one_div_pos.mpr hp_pos).le
    have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hm_pos p).le hbound.1 h1p
    have h2 := Real.rpow_le_rpow hfrac_pos.le hbound.2 h1p
    rw [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hp, Real.rpow_one] at h1
    rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp, Real.rpow_one] at h2
    exact ⟨h1, h2⟩

/-- At `p = 1`, `hpRealFinset` gives the classical linear convolution blur filter (agreeing with
`0` on both sides by real division convention when `∑ i ∈ s, w i = 0`). -/
theorem proj_hpRealFinset_one {ι : Type*} (s : Finset ι) (w c : ι → ℝ) :
    (hpRealFinset 1 s (fun i ↦ ⟨w i * c i, w i⟩)).proj =
      (∑ i ∈ s, w i * c i) / ∑ i ∈ s, w i := by
  simp [HMColor.proj_eq_div, hpRealFinset]

private lemma tendsto_finset_rpow_sum_atTop {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    Tendsto (fun p : ℝ ↦ (∑ i ∈ s, (f i) ^ p) ^ (1 / p)) atTop (𝓝 (s.sup' hs f)) := by
  obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup' hs f
  rw [hmeq]
  have hm_pos : 0 < f m := hf m hm
  have hlow : ∀ᶠ p : ℝ in atTop, f m ≤ (∑ i ∈ s, (f i) ^ p) ^ (1 / p) := by
    refine eventually_atTop.2 ⟨1, fun p hp ↦ ?_⟩
    have hp0 : 0 < p := by linarith
    have hle : (f m) ^ p ≤ ∑ i ∈ s, (f i) ^ p :=
      Finset.single_le_sum (fun i hi ↦ Real.rpow_nonneg (hf i hi).le p) hm
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hm_pos.le p) hle (one_div_nonneg.mpr hp0.le)
    rwa [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
  have hup : ∀ᶠ p : ℝ in atTop, (∑ i ∈ s, (f i) ^ p) ^ (1 / p) ≤ (s.card : ℝ) ^ (1 / p) * f m := by
    refine eventually_atTop.2 ⟨1, fun p hp ↦ ?_⟩
    have hp0 : 0 < p := by linarith
    have hle : ∑ i ∈ s, (f i) ^ p ≤ (s.card : ℝ) * (f m) ^ p := by
      calc ∑ i ∈ s, (f i) ^ p
          ≤ ∑ _i ∈ s, (f m) ^ p := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hfim : f i ≤ f m := hmeq ▸ Finset.le_sup' f hi
            exact Real.rpow_le_rpow (hf i hi).le hfim hp0.le
        _ = (s.card : ℝ) * (f m) ^ p := by simp
    have hsum_pos : 0 < ∑ i ∈ s, (f i) ^ p :=
      Finset.sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (hf i hi) p) hs
    have hr := Real.rpow_le_rpow hsum_pos.le hle (one_div_nonneg.mpr hp0.le)
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hm_pos.le p),
      ← Real.rpow_mul hm_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
    exact hr
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hlim_up : Tendsto (fun p : ℝ ↦ (s.card : ℝ) ^ (1 / p) * f m) atTop (𝓝 (f m)) := by
    have h1 : Tendsto (fun p : ℝ ↦ (1 : ℝ) / p) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun p : ℝ ↦ (s.card : ℝ) ^ (1 / p)) atTop (𝓝 ((s.card : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hcard_pos.ne').tendsto.comp h1
    simpa using h2.mul_const (f m)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_up hlow hup

private lemma tendsto_finset_rpow_sum_atBot {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    Tendsto (fun p : ℝ ↦ (∑ i ∈ s, (f i) ^ p) ^ (1 / p)) atBot (𝓝 (s.inf' hs f)) := by
  have hinv := tendsto_finset_rpow_sum_atTop s hs (fun i ↦ (f i)⁻¹)
    (fun i hi ↦ inv_pos.mpr (hf i hi))
  have hcomp := hinv.comp tendsto_neg_atBot_atTop
  have hsup_pos : 0 < s.sup' hs (fun i ↦ (f i)⁻¹) :=
    (Finset.lt_sup'_iff hs).mpr ⟨hs.choose, hs.choose_spec, inv_pos.mpr (hf _ hs.choose_spec)⟩
  have hfin := hcomp.inv₀ hsup_pos.ne'
  have hsup_inv : (s.sup' hs (fun i ↦ (f i)⁻¹))⁻¹ = s.inf' hs f := by
    apply le_antisymm
    · refine (Finset.le_inf'_iff hs f).mpr fun i hi ↦ ?_
      have h1 : (f i)⁻¹ ≤ s.sup' hs (fun j ↦ (f j)⁻¹) := Finset.le_sup' (fun j ↦ (f j)⁻¹) hi
      exact (inv_le_comm₀ (hf i hi) hsup_pos).mp h1
    · obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ (f i)⁻¹)
      rw [hmeq, inv_inv]
      exact Finset.inf'_le f hm
  rw [hsup_inv] at hfin
  refine hfin.congr' (eventually_atBot.2 ⟨-1, fun p _ ↦ ?_⟩)
  have hsum_pos : 0 < ∑ i ∈ s, (f i) ^ p :=
    Finset.sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (hf i hi) p) hs
  dsimp only [Function.comp_apply]
  have hsum_eq : ∑ i ∈ s, (f i)⁻¹ ^ (-p) = ∑ i ∈ s, (f i) ^ p := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Real.inv_rpow (hf i hi).le, ← Real.rpow_neg (hf i hi).le, neg_neg]
  rw [hsum_eq, one_div, inv_neg, ← Real.rpow_neg hsum_pos.le, neg_neg, ← one_div]

/-- As `p → +∞`, the `n`-ary Hölder–Minkowski filter converges to
`max_{i ∈ s} (wᵢ cᵢ) / max_{i ∈ s} wᵢ`. -/
theorem tendsto_proj_hpRealFinset_atTop {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {w c : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) (hc : ∀ i ∈ s, 0 < c i) :
    Tendsto (fun p : ℝ ↦ (hpRealFinset p s (fun i ↦ ⟨w i * c i, w i⟩)).proj) atTop
      (𝓝 (s.sup' hs (fun i ↦ w i * c i) / s.sup' hs w)) := by
  have hnum := tendsto_finset_rpow_sum_atTop s hs (fun i ↦ w i * c i)
    (fun i hi ↦ mul_pos (hw i hi) (hc i hi))
  have hden := tendsto_finset_rpow_sum_atTop s hs w hw
  have hden_pos : 0 < s.sup' hs w :=
    (Finset.lt_sup'_iff hs).mpr ⟨hs.choose, hs.choose_spec, hw _ hs.choose_spec⟩
  have hdiv := hnum.div hden hden_pos.ne'
  refine hdiv.congr' (Eventually.of_forall fun p ↦ ?_)
  rfl

/-- As `p → -∞`, the `n`-ary Hölder–Minkowski filter converges to
`min_{i ∈ s} (wᵢ cᵢ) / min_{i ∈ s} wᵢ`. -/
theorem tendsto_proj_hpRealFinset_atBot {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {w c : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) (hc : ∀ i ∈ s, 0 < c i) :
    Tendsto (fun p : ℝ ↦ (hpRealFinset p s (fun i ↦ ⟨w i * c i, w i⟩)).proj) atBot
      (𝓝 (s.inf' hs (fun i ↦ w i * c i) / s.inf' hs w)) := by
  have hnum := tendsto_finset_rpow_sum_atBot s hs (fun i ↦ w i * c i)
    (fun i hi ↦ mul_pos (hw i hi) (hc i hi))
  have hden := tendsto_finset_rpow_sum_atBot s hs w hw
  have hden_pos : 0 < s.inf' hs w := (Finset.lt_inf'_iff hs).mpr hw
  have hdiv := hnum.div hden hden_pos.ne'
  refine hdiv.congr' (Eventually.of_forall fun p ↦ ?_)
  rfl

/-- Premultiplied Porter–Duff associative `over` compositing operator on `(α x, α) : HMColor α`. -/
@[expose] def overOp {α : Type*} [CommRing α] (v₁ v₀ : HMColor α) : HMColor α :=
  ⟨v₁.x + (1 - v₁.a) * v₀.x, v₁.a + (1 - v₁.a) * v₀.a⟩

@[simp]
theorem overOp_x {α : Type*} [CommRing α] (v₁ v₀ : HMColor α) :
    (overOp v₁ v₀).x = v₁.x + (1 - v₁.a) * v₀.x := rfl

@[simp]
theorem overOp_a {α : Type*} [CommRing α] (v₁ v₀ : HMColor α) :
    (overOp v₁ v₀).a = v₁.a + (1 - v₁.a) * v₀.a := rfl

/-- Associativity of the Porter–Duff `over` operator `overOp`. -/
theorem overOp_assoc {α : Type*} [CommRing α] (v₂ v₁ v₀ : HMColor α) :
    overOp (overOp v₂ v₁) v₀ = overOp v₂ (overOp v₁ v₀) := by
  ext <;> simp only [overOp_x, overOp_a] <;> ring

/-- `overOp` is not commutative. -/
theorem exists_noncomm_overOp :
    ∃ v₁ v₀ : HMColor ℝ, overOp v₁ v₀ ≠ overOp v₀ v₁ := by
  refine ⟨⟨1, 1⟩, ⟨0, 1⟩, fun h ↦ ?_⟩
  have hx := congrArg HMColor.x h
  simp [overOp_x] at hx

/-- Unit-interval preservation for premultiplied Porter–Duff `overOp`: if `0 ≤ vᵢ.a ≤ 1` and
`0 ≤ vᵢ.x ≤ vᵢ.a` for `i = 0, 1`, then `0 ≤ (overOp v₁ v₀).a ≤ 1` and
`0 ≤ (overOp v₁ v₀).x ≤ (overOp v₁ v₀).a`. -/
theorem overOp_mem_unitInterval {v₁ v₀ : HMColor ℝ}
    (ha₀ : 0 ≤ v₀.a) (ha₀1 : v₀.a ≤ 1) (hx₀ : 0 ≤ v₀.x) (hx₀a : v₀.x ≤ v₀.a)
    (ha₁ : 0 ≤ v₁.a) (ha₁1 : v₁.a ≤ 1) (hx₁ : 0 ≤ v₁.x) (hx₁a : v₁.x ≤ v₁.a) :
    0 ≤ (overOp v₁ v₀).a ∧ (overOp v₁ v₀).a ≤ 1 ∧
      0 ≤ (overOp v₁ v₀).x ∧ (overOp v₁ v₀).x ≤ (overOp v₁ v₀).a := by
  have h1a : 0 ≤ 1 - v₁.a := sub_nonneg.mpr ha₁1
  simp only [overOp_x, overOp_a]
  refine ⟨by positivity, by nlinarith, by positivity, by nlinarith⟩

end FilteringAndCompositing

section GoochApproximation

/-- Gooch & Gooch non-photorealistic shading identity: for every `p > 0` and angle `θ : ℝ`,
`C(H_p((cos θ + 1, 2), (0, 0))) = (cos θ + 1) / 2`. -/
theorem proj_hpReal_gooch {p : ℝ} (hp : 0 < p) (θ : ℝ) :
    (hpReal p ⟨Real.cos θ + 1, 2⟩ 0).proj = (Real.cos θ + 1) / 2 := by
  have hcos : 0 ≤ Real.cos θ + 1 := by linarith [Real.neg_one_le_cos θ]
  rw [hpReal_zero_right hp hcos (by norm_num), HMColor.proj_mk]

/-- Exact complex cancellation of `(1, 1)` via `hmInv p n ⟨1, 1⟩` in the Gooch expression for any
positive integer `p ≥ 1`: `H_p(H_p((cos θ + 1, 2), (1, 1)), hmInv p n (1, 1)) = (cos θ + 1, 2)`. -/
theorem hpComplex_gooch_inv_cancel {p : ℕ} (hp : 0 < p) (n : ℕ) (θ : ℝ) :
    hpComplex (p : ℝ)
      (hpComplex (p : ℝ) ⟨((Real.cos θ + 1 : ℝ) : ℂ), 2⟩ ⟨1, 1⟩)
      (hmInv (p : ℝ) n ⟨1, 1⟩) = ⟨((Real.cos θ + 1 : ℝ) : ℂ), 2⟩ := by
  have hp_le : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hcos : 0 ≤ Real.cos θ + 1 := by linarith [Real.neg_one_le_cos θ]
  rw [hpComplex_assoc_of_one_le hp_le, hpComplex_hmInv_eq_zero_of_nat hp n ⟨1, 1⟩]
  refine hpComplex_zero_right_of_arg hp_pos ?_ ?_ ?_ ?_
  · rw [Complex.arg_ofReal_of_nonneg hcos]
    simp [Real.pi_pos]
  · rw [Complex.arg_ofReal_of_nonneg hcos]
    simp [Real.pi_pos.le]
  · have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2, Complex.arg_ofReal_of_nonneg (by norm_num)]
    simp [Real.pi_pos]
  · have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2, Complex.arg_ofReal_of_nonneg (by norm_num)]
    simp [Real.pi_pos.le]

/-- Gooch limit as `p → +∞` recovering `max (cos θ) 0`:
`lim_{p → +∞} (((cos θ + 1)^p + 1)^(1/p) - 1) / ((2^p + 1)^(1/p) - 1) = max (cos θ) 0`. -/
theorem tendsto_gooch_max_cos_zero (θ : ℝ) :
    Tendsto
      (fun p : ℝ ↦ (((Real.cos θ + 1) ^ p + 1) ^ (1 / p) - 1) / ((2 ^ p + 1) ^ (1 / p) - 1))
      atTop (𝓝 (max (Real.cos θ) 0)) := by
  have hden_base : Tendsto (fun p : ℝ ↦ ((2 : ℝ) ^ p + (1 : ℝ) ^ p) ^ (1 / p)) atTop
      (𝓝 (max (2 : ℝ) 1)) := by
    have hs : ({0, 1} : Finset (Fin 2)).Nonempty := ⟨0, by simp⟩
    have h := tendsto_finset_rpow_sum_atTop ({0, 1} : Finset (Fin 2)) hs
      (fun i ↦ if i = 0 then (2 : ℝ) else 1) (fun i _ ↦ by split_ifs <;> norm_num)
    have hsup : ({0, 1} : Finset (Fin 2)).sup' hs (fun i ↦ if i = 0 then (2 : ℝ) else 1) =
        max (2 : ℝ) 1 := by
      rw [Finset.sup'_insert (H := ⟨1, by simp⟩), Finset.sup'_singleton]
      simp
    rw [hsup] at h
    refine h.congr' (Eventually.of_forall fun p ↦ ?_)
    simp [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  have hden : Tendsto (fun p : ℝ ↦ ((2 : ℝ) ^ p + 1) ^ (1 / p) - 1) atTop (𝓝 1) := by
    have h1 := hden_base.sub_const 1
    have hmax : max (2 : ℝ) 1 - 1 = 1 := by norm_num
    rw [hmax] at h1
    refine h1.congr' (Eventually.of_forall fun p ↦ ?_)
    simp
  have hnum : Tendsto (fun p : ℝ ↦ ((Real.cos θ + 1) ^ p + 1) ^ (1 / p) - 1) atTop
      (𝓝 (max (Real.cos θ) 0)) := by
    rcases eq_or_lt_of_le (show 0 ≤ Real.cos θ + 1 by linarith [Real.neg_one_le_cos θ]) with
      hzero | hpos
    · have hcos_neg : Real.cos θ = -1 := by linarith
      have hmax0 : max (Real.cos θ) 0 = 0 := by rw [hcos_neg]; norm_num
      rw [hmax0]
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun p hp ↦ ?_⟩)
      have hp0 : p ≠ 0 := by linarith
      dsimp only
      rw [← hzero, Real.zero_rpow hp0, zero_add, Real.one_rpow, sub_self]
    · have hnum_base : Tendsto
          (fun p : ℝ ↦ ((Real.cos θ + 1) ^ p + (1 : ℝ) ^ p) ^ (1 / p)) atTop
          (𝓝 (max (Real.cos θ + 1) 1)) := by
        have hs : ({0, 1} : Finset (Fin 2)).Nonempty := ⟨0, by simp⟩
        have h := tendsto_finset_rpow_sum_atTop ({0, 1} : Finset (Fin 2)) hs
          (fun i ↦ if i = 0 then Real.cos θ + 1 else 1)
          (fun i _ ↦ by split_ifs <;> [exact hpos; norm_num])
        have hsup : ({0, 1} : Finset (Fin 2)).sup' hs
            (fun i ↦ if i = 0 then Real.cos θ + 1 else 1) = max (Real.cos θ + 1) 1 := by
          rw [Finset.sup'_insert (H := ⟨1, by simp⟩), Finset.sup'_singleton]
          simp
        rw [hsup] at h
        refine h.congr' (Eventually.of_forall fun p ↦ ?_)
        simp [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
      have h1 := hnum_base.sub_const 1
      have hmax : max (Real.cos θ + 1) 1 - 1 = max (Real.cos θ) 0 := by
        rcases le_total (Real.cos θ) 0 with hc | hc
        · rw [max_eq_right hc, max_eq_right (by linarith : Real.cos θ + 1 ≤ 1), sub_self]
        · rw [max_eq_left hc, max_eq_left (by linarith : 1 ≤ Real.cos θ + 1), add_sub_cancel_right]
      rw [hmax] at h1
      refine h1.congr' (Eventually.of_forall fun p ↦ ?_)
      simp
  have hdiv := hnum.div hden (by norm_num)
  rw [div_one] at hdiv
  exact hdiv.congr' (Eventually.of_forall fun _ ↦ rfl)

/-- Operator form of the `p → +∞` Gooch limit:
`C(H₁(H_p((cos θ + 1, 2), (1, 1)), (-1, -1))) → max (cos θ) 0` as `p → +∞`. -/
theorem tendsto_gooch_h1_hp_max_cos_zero (θ : ℝ) :
    Tendsto
      (fun p : ℝ ↦ (hpReal 1 (hpReal p ⟨Real.cos θ + 1, 2⟩ ⟨1, 1⟩) ⟨-1, -1⟩).proj)
      atTop (𝓝 (max (Real.cos θ) 0)) := by
  refine (tendsto_gooch_max_cos_zero θ).congr' (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [hpReal_one, HMColor.proj_eq_div, HMColor.add_x, HMColor.add_a, hpReal_x, hpReal_a]
  simp [Real.one_rpow, sub_eq_add_neg]

end GoochApproximation

end Papers.arxiv_2402_10934
