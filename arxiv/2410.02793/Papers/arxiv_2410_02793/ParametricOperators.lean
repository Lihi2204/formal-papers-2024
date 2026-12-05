module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Ayoub Bhat, Asif Khan, "Boundary
   Interpolation on Triangles via Neural Network Operators", arXiv:2410.02793,
   https://arxiv.org/abs/2410.02793. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2410_02793.Activation

/-!
# Standard Triangular Domain and Parametric Neural Network Operators

This module formalizes under standard Lean axioms the standard right triangular domain `Δ`, its
topological interior and boundary edges `Γ₁, Γ₂, Γ₃`, axis-parallel chord endpoints, parametric
neural network operators `𝒮_{n₁,ξ}^x` and `𝒮_{n₂,ξ}^y`, constant reproduction, boundary edge
interpolation, quantitative slice modulus-of-continuity error bounds, and statement-discrepancy
counterexample witnesses from Section 3 of Aaqib Ayoub Bhat and Asif Khan, *Boundary Interpolation
on Triangles via Neural Network Operators* (`arXiv:2410.02793v1`, `Triangle_arXiv_1.tex`).

## Main declarations

* `Papers.arxiv_2410_02793.triangle`, `Papers.arxiv_2410_02793.boundingSquare`:
  standard right triangle `Δ = {(x, y) ∈ ℝ² | 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ a}` and enclosing square
  `[0, a] × [0, a]`, together with closedness (`isClosed_triangle`), compactness
  (`isCompact_triangle`), convexity (`convex_triangle`), topological interior (`interior_triangle`),
  and topological boundary (`frontier_triangle`).
* `Papers.arxiv_2410_02793.gamma1`, `Papers.arxiv_2410_02793.gamma2`,
  `Papers.arxiv_2410_02793.gamma3`, `Papers.arxiv_2410_02793.ptAy`,
  `Papers.arxiv_2410_02793.ptBy`, `Papers.arxiv_2410_02793.ptCx`,
  `Papers.arxiv_2410_02793.ptDx`: horizontal edge `Γ₁`, vertical edge `Γ₂`, hypotenuse `Γ₃`,
  and chord endpoints `A_y, B_y, C_x, D_x`.
* `Papers.arxiv_2410_02793.nodeX`, `Papers.arxiv_2410_02793.nodeY`,
  `Papers.arxiv_2410_02793.paramOpX`, `Papers.arxiv_2410_02793.paramOpY`:
  chord grid nodes and parametric neural network operators `𝒮_{n₁,ξ}^x` and `𝒮_{n₂,ξ}^y`, linked
  away from the degenerate vertices `(0, a)` and `(a, 0)` to `univariateOp` via
  `paramOpX_eq_univariateOp` and `paramOpY_eq_univariateOp`.
* `Papers.arxiv_2410_02793.paramOpX_const_one`, `Papers.arxiv_2410_02793.paramOpY_const_one`,
  `Papers.arxiv_2410_02793.paramOpX_eq_on_gamma2_union_gamma3`,
  `Papers.arxiv_2410_02793.paramOpY_eq_on_gamma1_union_gamma3`:
  reproduction of constant unit functions on `Δ` and exact interpolation on `Γ₂ ∪ Γ₃` and `Γ₁ ∪ Γ₃`.
* `Papers.arxiv_2410_02793.abs_paramOpX_sub_le`, `Papers.arxiv_2410_02793.abs_paramOpY_sub_le`,
  `Papers.arxiv_2410_02793.supNormOn_slice_paramOpX_sub_le`,
  `Papers.arxiv_2410_02793.supNormOn_slice_paramOpY_sub_le`:
  pointwise and slice-uniform approximation bounds in terms of `modulusOfContinuity`.
* `Papers.arxiv_2410_02793.exists_mem_gamma1_paramOpX_ne`,
  `Papers.arxiv_2410_02793.exists_supNormOn_triangle_paramOpX_gt_rhs_at_top`,
  `Papers.arxiv_2410_02793.exists_paramOpY_n1_gt_modulus_n2`:
  counterexamples documenting the Section 3 display discrepancies.

## Source correspondence

* Section 3, lines 150–194 and Figure 1: `triangle`,
  `boundingSquare`, `gamma1`, `gamma2`, `gamma3`, `ptAy`, `ptBy`, `ptCx`, `ptDx`,
  `isClosed_triangle`, `isCompact_triangle`, `convex_triangle`, `interior_triangle`,
  `frontier_triangle`.
* Section 3, Equations (3.2)–(3.3) and line 149: `nodeX`, `nodeY`,
  `paramOpX`, `paramOpY`, `paramOpX_eq_univariateOp`, `paramOpY_eq_univariateOp`.
* Section 3, Lemma 2: `paramOpX_const_one`, `paramOpY_const_one`.
* Section 3, Theorem 1 and Theorem 2:
  `paramOpX_eq_on_gamma2_union_gamma3`, `paramOpX_eq_on_gamma2`, `paramOpX_eq_on_gamma3`,
  `paramOpY_eq_on_gamma1_union_gamma3`, `paramOpY_eq_on_gamma1`, `paramOpY_eq_on_gamma3`.
* Section 3, Theorem 3 and Theorem 4: `abs_paramOpX_sub_le`,
  `abs_paramOpY_sub_le`, `bddAbove_slice_paramOpX_sub`, `supNormOn_slice_paramOpX_sub_le`,
  `bddAbove_slice_paramOpY_sub`, `supNormOn_slice_paramOpY_sub_le`.

## Formalization Notes

* In `arXiv:2410.02793v1`, Section 3, lines 190–191 display `Γ₁ = {(x, y) ∈ Δ : x = 0}` and
  `Γ₂ = {(x, y) ∈ Δ : y = 0}`, whereas Figure 1, line 193 (`A_y = (0, y)` on `Γ₂`
  and `C_x = (x, 0)` on `Γ₁`), and the proofs of Theorem 1, Theorem 2, Theorem 5, and Theorem 7
  consistently use `Γ₁` for
  the horizontal edge `y = 0` and `Γ₂` for the vertical edge `x = 0`. Following Figure 1 and the
  proofs, `gamma1` is formalized with `y = 0` and `gamma2` with `x = 0`; the theorem
  `exists_mem_gamma1_paramOpX_ne` shows that `𝒮_{1,ξ}^x F` fails to interpolate `F(x, y) = x(a - x)`
  on `{(x, y) ∈ Δ : y = 0}` at `(a / 2, 0)`.
* In `arXiv:2410.02793v1`, Section 3, Equation (3.3) writes `\sum_{k=0}^{n_2}`
  while indexing the summand `F(x, y_l) Ψ(...)` by `l`; `paramOpY` sums over `l ∈ {0, ..., n₂}`.
* In `arXiv:2410.02793v1`, Section 3, Equations (3.7)–(3.8) write an
  undecorated norm `‖(𝒮 F) - F‖` on the left while leaving the slice coordinate `y` or `x` free on
  the right, and Theorem 4 contains the typographical slips `F(·, y) ∈ C[0, a - x]`
  and `𝒮_{n₁,ξ}^y` in place of `F(x, ·) ∈ C[0, a - x]` and `𝒮_{n₂,ξ}^y`. Interpreting `‖·‖` as the
  slice supremum norm on `[0, a - y]` (respectively `[0, a - x]`) matches the proof of Theorem 3
  and gives `supNormOn_slice_paramOpX_sub_le` and `supNormOn_slice_paramOpY_sub_le`; the witnesses
  `exists_supNormOn_triangle_paramOpX_gt_rhs_at_top` and `exists_paramOpY_n1_gt_modulus_n2` show
  that neither the global triangle norm at `y = a` nor the mismatched index `n₁` in `𝒮_{n₁,ξ}^y`
  holds as printed.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2410_02793

/-! ### Standard right triangle, edges, chord endpoints, and topological boundary -/

/-- Standard right triangular domain `Δ = {(x, y) ∈ ℝ² | 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ a}`. -/
def triangle (a : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ a}

/-- Enclosing square `[0, a] × [0, a]` of `triangle a`. -/
def boundingSquare (a : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 a ×ˢ Icc 0 a

/-- Horizontal boundary edge `Γ₁ = {(x, y) ∈ Δ | y = 0}` along the first coordinate axis. -/
def gamma1 (a : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ triangle a | p.2 = 0}

/-- Vertical boundary edge `Γ₂ = {(x, y) ∈ Δ | x = 0}` along the second coordinate axis. -/
def gamma2 (a : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ triangle a | p.1 = 0}

/-- Hypotenuse boundary edge `Γ₃ = {(x, y) ∈ Δ | x + y = a}` of `triangle a`. -/
def gamma3 (a : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ triangle a | p.1 + p.2 = a}

/-- Left endpoint `A_y = (0, y)` of the horizontal chord at height `y`. -/
def ptAy (y : ℝ) : ℝ × ℝ :=
  (0, y)

/-- Right endpoint `B_y = (a - y, y)` of the horizontal chord at height `y`. -/
def ptBy (a y : ℝ) : ℝ × ℝ :=
  (a - y, y)

/-- Lower endpoint `C_x = (x, 0)` of the vertical chord at abscissa `x`. -/
def ptCx (x : ℝ) : ℝ × ℝ :=
  (x, 0)

/-- Upper endpoint `D_x = (x, a - x)` of the vertical chord at abscissa `x`. -/
def ptDx (a x : ℝ) : ℝ × ℝ :=
  (x, a - x)

/-- Unfolding identity for `triangle`. -/
theorem triangle_def (a : ℝ) :
    triangle a = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ a} := by
  rfl

/-- Membership characterization for `triangle a`. -/
@[simp, grind =]
theorem mem_triangle_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ triangle a ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ a := by
  rfl

/-- Unfolding identity for `boundingSquare`. -/
theorem boundingSquare_def (a : ℝ) :
    boundingSquare a = Icc 0 a ×ˢ Icc 0 a := by
  rfl

/-- Membership characterization for `boundingSquare a`. -/
@[simp, grind =]
theorem mem_boundingSquare_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ boundingSquare a ↔ (0 ≤ p.1 ∧ p.1 ≤ a) ∧ (0 ≤ p.2 ∧ p.2 ≤ a) := by
  rfl

/-- Unfolding identity for `gamma1`. -/
theorem gamma1_def (a : ℝ) :
    gamma1 a = {p ∈ triangle a | p.2 = 0} := by
  rfl

/-- Membership characterization for `gamma1 a`. -/
@[simp, grind =]
theorem mem_gamma1_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ gamma1 a ↔ p ∈ triangle a ∧ p.2 = 0 := by
  rfl

/-- Unfolding identity for `gamma2`. -/
theorem gamma2_def (a : ℝ) :
    gamma2 a = {p ∈ triangle a | p.1 = 0} := by
  rfl

/-- Membership characterization for `gamma2 a`. -/
@[simp, grind =]
theorem mem_gamma2_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ gamma2 a ↔ p ∈ triangle a ∧ p.1 = 0 := by
  rfl

/-- Unfolding identity for `gamma3`. -/
theorem gamma3_def (a : ℝ) :
    gamma3 a = {p ∈ triangle a | p.1 + p.2 = a} := by
  rfl

/-- Membership characterization for `gamma3 a`. -/
@[simp, grind =]
theorem mem_gamma3_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ gamma3 a ↔ p ∈ triangle a ∧ p.1 + p.2 = a := by
  rfl

/-- The horizontal edge `gamma1 a` is a subset of `triangle a`. -/
theorem gamma1_subset_triangle (a : ℝ) : gamma1 a ⊆ triangle a := by
  exact fun _ hp ↦ hp.1

/-- The vertical edge `gamma2 a` is a subset of `triangle a`. -/
theorem gamma2_subset_triangle (a : ℝ) : gamma2 a ⊆ triangle a := by
  exact fun _ hp ↦ hp.1

/-- The hypotenuse `gamma3 a` is a subset of `triangle a`. -/
theorem gamma3_subset_triangle (a : ℝ) : gamma3 a ⊆ triangle a := by
  exact fun _ hp ↦ hp.1

/-- The triangle `triangle a` is contained in `boundingSquare a`. -/
theorem triangle_subset_boundingSquare (a : ℝ) : triangle a ⊆ boundingSquare a := by
  intro p hp
  rw [mem_triangle_iff] at hp
  rw [mem_boundingSquare_iff]
  exact ⟨⟨hp.1, by linarith⟩, ⟨hp.2.1, by linarith⟩⟩

/-- Unfolding identity for `ptAy`. -/
theorem ptAy_def (y : ℝ) : ptAy y = (0, y) := by
  rfl

/-- Unfolding identity for `ptBy`. -/
theorem ptBy_def (a y : ℝ) : ptBy a y = (a - y, y) := by
  rfl

/-- Unfolding identity for `ptCx`. -/
theorem ptCx_def (x : ℝ) : ptCx x = (x, 0) := by
  rfl

/-- Unfolding identity for `ptDx`. -/
theorem ptDx_def (a x : ℝ) : ptDx a x = (x, a - x) := by
  rfl

/-- For `y ∈ [0, a]`, the left horizontal-chord endpoint `ptAy y` lies on `gamma2 a`. -/
theorem ptAy_mem_gamma2 {a y : ℝ} (hy : y ∈ Icc 0 a) : ptAy y ∈ gamma2 a :=
  ⟨⟨le_rfl, hy.1, by simp [ptAy, hy.2]⟩, rfl⟩

/-- For `y ∈ [0, a]`, the right horizontal-chord endpoint `ptBy a y` lies on `gamma3 a`. -/
theorem ptBy_mem_gamma3 {a y : ℝ} (hy : y ∈ Icc 0 a) : ptBy a y ∈ gamma3 a :=
  ⟨⟨sub_nonneg.mpr hy.2, hy.1, by simp [ptBy]⟩, by simp [ptBy]⟩

/-- For `x ∈ [0, a]`, the lower vertical-chord endpoint `ptCx x` lies on `gamma1 a`. -/
theorem ptCx_mem_gamma1 {a x : ℝ} (hx : x ∈ Icc 0 a) : ptCx x ∈ gamma1 a :=
  ⟨⟨hx.1, le_rfl, by simp [ptCx, hx.2]⟩, rfl⟩

/-- For `x ∈ [0, a]`, the upper vertical-chord endpoint `ptDx a x` lies on `gamma3 a`. -/
theorem ptDx_mem_gamma3 {a x : ℝ} (hx : x ∈ Icc 0 a) : ptDx a x ∈ gamma3 a :=
  ⟨⟨hx.1, sub_nonneg.mpr hx.2, by simp [ptDx]⟩, by simp [ptDx]⟩

/-- A point `p ∈ triangle a` has second coordinate `a` if and only if `p = (0, a)`. -/
theorem mem_triangle_snd_eq_iff {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ triangle a) :
    p.2 = a ↔ p = (0, a) := by
  rcases p with ⟨x, y⟩
  rw [mem_triangle_iff] at hp
  constructor
  · intro hy
    ext <;> dsimp
    · linarith
    · exact hy
  · intro hp_eq
    exact congrArg Prod.snd hp_eq

/-- Every point `p ∈ triangle a` distinct from `(0, a)` satisfies `0 < a - p.2`. -/
theorem sub_snd_pos_of_mem_triangle_of_ne {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ triangle a)
    (hne : p ≠ (0, a)) :
    0 < a - p.2 := by
  have hy_ne : p.2 ≠ a := fun h ↦ hne ((mem_triangle_snd_eq_iff hp).mp h)
  have hy_le : p.2 ≤ a := by linarith [hp.1, hp.2.2]
  exact sub_pos.mpr (lt_of_le_of_ne hy_le hy_ne)

/-- A point `p ∈ triangle a` has first coordinate `a` if and only if `p = (a, 0)`. -/
theorem mem_triangle_fst_eq_iff {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ triangle a) :
    p.1 = a ↔ p = (a, 0) := by
  rcases p with ⟨x, y⟩
  rw [mem_triangle_iff] at hp
  constructor
  · intro hx
    ext <;> dsimp
    · exact hx
    · linarith
  · intro hp_eq
    exact congrArg Prod.fst hp_eq

/-- Every point `p ∈ triangle a` distinct from `(a, 0)` satisfies `0 < a - p.1`. -/
theorem sub_fst_pos_of_mem_triangle_of_ne {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ triangle a)
    (hne : p ≠ (a, 0)) :
    0 < a - p.1 := by
  have hx_ne : p.1 ≠ a := fun h ↦ hne ((mem_triangle_fst_eq_iff hp).mp h)
  have hx_le : p.1 ≤ a := by linarith [hp.2.1, hp.2.2]
  exact sub_pos.mpr (lt_of_le_of_ne hx_le hx_ne)

/-- The origin `(0, 0)` belongs to `triangle a` whenever `0 ≤ a`. -/
theorem zero_mem_triangle {a : ℝ} (ha : 0 ≤ a) : (0, 0) ∈ triangle a :=
  ⟨le_rfl, le_rfl, by simpa using ha⟩

/-- The top vertex `(0, a)` belongs to `triangle a` whenever `0 ≤ a`. -/
theorem top_vertex_mem_triangle {a : ℝ} (ha : 0 ≤ a) : (0, a) ∈ triangle a :=
  ⟨le_rfl, ha, by simp⟩

/-- The right vertex `(a, 0)` belongs to `triangle a` whenever `0 ≤ a`. -/
theorem right_vertex_mem_triangle {a : ℝ} (ha : 0 ≤ a) : (a, 0) ∈ triangle a :=
  ⟨ha, le_rfl, by simp⟩

/-- The triangle `triangle a` is nonempty whenever `0 ≤ a`. -/
theorem triangle_nonempty {a : ℝ} (ha : 0 ≤ a) : (triangle a).Nonempty :=
  ⟨(0, 0), zero_mem_triangle ha⟩

/-- The triangle `triangle a` is a closed subset of `ℝ × ℝ`. -/
theorem isClosed_triangle (a : ℝ) : IsClosed (triangle a) := by
  have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h3 : IsClosed {p : ℝ × ℝ | p.1 + p.2 ≤ a} :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const
  exact h1.inter (h2.inter h3)

/-- The triangle `triangle a` is compact in `ℝ × ℝ`. -/
theorem isCompact_triangle (a : ℝ) : IsCompact (triangle a) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_triangle a)
    (triangle_subset_boundingSquare a)

/-- The triangle `triangle a` is convex over `ℝ`. -/
theorem convex_triangle (a : ℝ) : Convex ℝ (triangle a) := by
  intro p hp q hq u v hu hv huv
  rw [mem_triangle_iff] at hp hq ⊢
  refine ⟨add_nonneg (mul_nonneg hu hp.1) (mul_nonneg hv hq.1),
    add_nonneg (mul_nonneg hu hp.2.1) (mul_nonneg hv hq.2.1), ?_⟩
  calc
    (u • p + v • q).1 + (u • p + v • q).2
        = u * (p.1 + p.2) + v * (q.1 + q.2) := by
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
    _ ≤ u * a + v * a :=
        add_le_add (mul_le_mul_of_nonneg_left hp.2.2 hu) (mul_le_mul_of_nonneg_left hq.2.2 hv)
    _ = (u + v) * a := by ring
    _ = a := by rw [huv, one_mul]

/-- The topological interior of `triangle a` is the open simplex
`{(x, y) | 0 < x ∧ 0 < y ∧ x + y < a}`. -/
theorem interior_triangle (a : ℝ) :
    interior (triangle a) = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < a} := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < a}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have hU_sub : U ⊆ triangle a := fun _ hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  apply Subset.antisymm
  · intro p hp
    have hp_tri : p ∈ triangle a := interior_subset hp
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have hhalf_pos : 0 < ε / 2 := half_pos hε
    have hhalf_lt : ε / 2 < ε := half_lt_self hε
    refine ⟨?_, ?_, ?_⟩
    · refine lt_of_le_of_ne hp_tri.1 ?_
      intro hx0
      have hmem : (p.1 - ε / 2, p.2) ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, Prod.dist_eq]
        refine max_lt ?_ ?_
        · rw [Real.dist_eq, show p.1 - ε / 2 - p.1 = -(ε / 2) by ring, abs_neg,
            abs_of_pos hhalf_pos]
          exact hhalf_lt
        · simpa using hε
      have htri := hball hmem
      linarith [htri.1, hx0.symm]
    · refine lt_of_le_of_ne hp_tri.2.1 ?_
      intro hy0
      have hmem : (p.1, p.2 - ε / 2) ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, Prod.dist_eq]
        refine max_lt ?_ ?_
        · simpa using hε
        · rw [Real.dist_eq, show p.2 - ε / 2 - p.2 = -(ε / 2) by ring, abs_neg,
            abs_of_pos hhalf_pos]
          exact hhalf_lt
      have htri := hball hmem
      linarith [htri.2.1, hy0.symm]
    · refine lt_of_le_of_ne hp_tri.2.2 ?_
      intro hsum
      have hmem : (p.1 + ε / 2, p.2) ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, Prod.dist_eq]
        refine max_lt ?_ ?_
        · rw [Real.dist_eq, show p.1 + ε / 2 - p.1 = ε / 2 by ring, abs_of_pos hhalf_pos]
          exact hhalf_lt
        · simpa using hε
      have htri := hball hmem
      have : p.1 + ε / 2 + p.2 ≤ a := htri.2.2
      linarith
  · exact interior_maximal hU_sub hU_open

/-- The topological boundary (`frontier`) of `triangle a` is the union of its three edges
`gamma1 a ∪ gamma2 a ∪ gamma3 a`. -/
theorem frontier_triangle (a : ℝ) :
    frontier (triangle a) = gamma1 a ∪ gamma2 a ∪ gamma3 a := by
  rw [frontier, (isClosed_triangle a).closure_eq, interior_triangle a]
  ext p
  simp only [Set.mem_sdiff, mem_triangle_iff, mem_ofPred_eq, mem_union, mem_gamma1_iff,
    mem_gamma2_iff, mem_gamma3_iff]
  constructor
  · rintro ⟨⟨hx, hy, hsum⟩, hnot⟩
    by_cases hy0 : p.2 = 0
    · exact Or.inl (Or.inl ⟨⟨hx, hy, hsum⟩, hy0⟩)
    · by_cases hx0 : p.1 = 0
      · exact Or.inl (Or.inr ⟨⟨hx, hy, hsum⟩, hx0⟩)
      · refine Or.inr ⟨⟨hx, hy, hsum⟩, ?_⟩
        refine le_antisymm hsum ?_
        by_contra hlt
        exact hnot ⟨lt_of_le_of_ne hx (Ne.symm hx0), lt_of_le_of_ne hy (Ne.symm hy0),
          lt_of_not_ge hlt⟩
  · rintro ((⟨hp, hy0⟩ | ⟨hp, hx0⟩) | ⟨hp, hsum⟩)
    · exact ⟨hp, fun h ↦ hy0.symm.not_lt h.2.1⟩
    · exact ⟨hp, fun h ↦ hx0.symm.not_lt h.1⟩
    · exact ⟨hp, fun h ↦ hsum.not_lt h.2.2⟩

/-! ### Chord grid nodes and parametric neural network operators -/

/-- Horizontal-chord grid node `x_k = (k / n₁) (a - y)` on `[0, a - y]`. -/
noncomputable def nodeX (a y : ℝ) (n₁ k : ℕ) : ℝ :=
  ((k : ℝ) / (n₁ : ℝ)) * (a - y)

/-- Vertical-chord grid node `y_l = (l / n₂) (a - x)` on `[0, a - x]`. -/
noncomputable def nodeY (a x : ℝ) (n₂ l : ℕ) : ℝ :=
  ((l : ℝ) / (n₂ : ℝ)) * (a - x)

/-- Unfolding identity for `nodeX`. -/
theorem nodeX_def (a y : ℝ) (n₁ k : ℕ) :
    nodeX a y n₁ k = ((k : ℝ) / (n₁ : ℝ)) * (a - y) := by
  rfl

/-- Unfolding identity for `nodeY`. -/
theorem nodeY_def (a x : ℝ) (n₂ l : ℕ) :
    nodeY a x n₂ l = ((l : ℝ) / (n₂ : ℝ)) * (a - x) := by
  rfl

/-- At `k = 0`, the horizontal-chord node `nodeX a y n₁ 0` equals `0`. -/
@[simp, grind =]
theorem nodeX_zero (a y : ℝ) (n₁ : ℕ) : nodeX a y n₁ 0 = 0 := by
  simp [nodeX]

/-- At `l = 0`, the vertical-chord node `nodeY a x n₂ 0` equals `0`. -/
@[simp, grind =]
theorem nodeY_zero (a x : ℝ) (n₂ : ℕ) : nodeY a x n₂ 0 = 0 := by
  simp [nodeY]

/-- At `k = n₁ ≥ 1`, the horizontal-chord node `nodeX a y n₁ n₁` equals `a - y`. -/
theorem nodeX_self (a y : ℝ) {n₁ : ℕ} (hn₁ : 1 ≤ n₁) :
    nodeX a y n₁ n₁ = a - y := by
  have hn₁0 : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [nodeX, hn₁0]

/-- At `l = n₂ ≥ 1`, the vertical-chord node `nodeY a x n₂ n₂` equals `a - x`. -/
theorem nodeY_self (a x : ℝ) {n₂ : ℕ} (hn₂ : 1 ≤ n₂) :
    nodeY a x n₂ n₂ = a - x := by
  have hn₂0 : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [nodeY, hn₂0]

/-- For `y ≤ a`, `1 ≤ n₁`, and `k ≤ n₁`, the node `nodeX a y n₁ k` lies in `[0, a - y]`. -/
theorem nodeX_mem_Icc {a y : ℝ} (hy : y ≤ a) {n₁ k : ℕ} (hn₁ : 1 ≤ n₁) (hk : k ≤ n₁) :
    nodeX a y n₁ k ∈ Icc 0 (a - y) := by
  have hn_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hay : 0 ≤ a - y := sub_nonneg.mpr hy
  have hdiv_le : (k : ℝ) / (n₁ : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)
  refine ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg k) hn_pos.le) hay, ?_⟩
  simpa [nodeX] using mul_le_mul_of_nonneg_right hdiv_le hay

/-- For `x ≤ a`, `1 ≤ n₂`, and `l ≤ n₂`, the node `nodeY a x n₂ l` lies in `[0, a - x]`. -/
theorem nodeY_mem_Icc {a x : ℝ} (hx : x ≤ a) {n₂ l : ℕ} (hn₂ : 1 ≤ n₂) (hl : l ≤ n₂) :
    nodeY a x n₂ l ∈ Icc 0 (a - x) :=
  nodeX_mem_Icc hx hn₂ hl

/-- For `p ∈ triangle a`, `1 ≤ n₁`, and `k ≤ n₁`, the horizontal-chord sample point
`(nodeX a p.2 n₁ k, p.2)` belongs to `triangle a`. -/
theorem nodeX_pair_mem_triangle {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ triangle a) {n₁ k : ℕ}
    (hn₁ : 1 ≤ n₁) (hk : k ≤ n₁) :
    (nodeX a p.2 n₁ k, p.2) ∈ triangle a := by
  have hy : p.2 ≤ a := by linarith [hp.1, hp.2.2]
  have hmem := nodeX_mem_Icc hy hn₁ hk
  exact ⟨hmem.1, hp.2.1, by linarith [hmem.2]⟩

/-- For `p ∈ triangle a`, `1 ≤ n₂`, and `l ≤ n₂`, the vertical-chord sample point
`(p.1, nodeY a p.1 n₂ l)` belongs to `triangle a`. -/
theorem nodeY_pair_mem_triangle {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ triangle a) {n₂ l : ℕ}
    (hn₂ : 1 ≤ n₂) (hl : l ≤ n₂) :
    (p.1, nodeY a p.1 n₂ l) ∈ triangle a := by
  have hx : p.1 ≤ a := by linarith [hp.2.1, hp.2.2]
  have hmem := nodeY_mem_Icc hx hn₂ hl
  exact ⟨hp.1, hmem.1, by linarith [hmem.2]⟩

/-- For `p ∈ triangle a`, `1 ≤ n₁`, `1 ≤ n₂`, `k ≤ n₁`, and `l ≤ n₂`, the cross-chord sample pair
`(nodeX a p.2 n₁ k, nodeY a p.1 n₂ l)` belongs to `boundingSquare a`. -/
theorem nodeX_nodeY_mem_boundingSquare {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ triangle a) {n₁ n₂ k l : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hk : k ≤ n₁) (hl : l ≤ n₂) :
    (nodeX a p.2 n₁ k, nodeY a p.1 n₂ l) ∈ boundingSquare a := by
  have hy : p.2 ≤ a := by linarith [hp.1, hp.2.2]
  have hx : p.1 ≤ a := by linarith [hp.2.1, hp.2.2]
  have hx_mem := nodeX_mem_Icc hy hn₁ hk
  have hy_mem := nodeY_mem_Icc hx hn₂ hl
  rw [mem_boundingSquare_iff]
  exact ⟨⟨hx_mem.1, by linarith [hx_mem.2, hp.2.1]⟩, ⟨hy_mem.1, by linarith [hy_mem.2, hp.1]⟩⟩

/-- Parametric neural network operator `𝒮_{n₁,ξ}^x F` acting along horizontal chords of
`triangle a`, with explicit value `F (0, a)` at the top vertex `(0, a)`. -/
noncomputable def paramOpX (a m : ℝ) (ξ : ℝ → ℝ) (n₁ : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p = (0, a) then F (0, a)
  else
    ∑ k ∈ Finset.range (n₁ + 1),
      F (nodeX a p.2 n₁ k, p.2) *
        psiKernel m ξ ((2 * m * (n₁ : ℝ) / (a - p.2)) * (p.1 - nodeX a p.2 n₁ k))

/-- Parametric neural network operator `𝒮_{n₂,ξ}^y F` acting along vertical chords of
`triangle a`, with explicit value `F (a, 0)` at the right vertex `(a, 0)`. -/
noncomputable def paramOpY (a m : ℝ) (ξ : ℝ → ℝ) (n₂ : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p = (a, 0) then F (a, 0)
  else
    ∑ l ∈ Finset.range (n₂ + 1),
      F (p.1, nodeY a p.1 n₂ l) *
        psiKernel m ξ ((2 * m * (n₂ : ℝ) / (a - p.1)) * (p.2 - nodeY a p.1 n₂ l))

/-- Unfolding identity for `paramOpX`. -/
theorem paramOpX_def (a m : ℝ) (ξ : ℝ → ℝ) (n₁ : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    paramOpX a m ξ n₁ F p =
      if p = (0, a) then F (0, a)
      else
        ∑ k ∈ Finset.range (n₁ + 1),
          F (nodeX a p.2 n₁ k, p.2) *
            psiKernel m ξ ((2 * m * (n₁ : ℝ) / (a - p.2)) * (p.1 - nodeX a p.2 n₁ k)) := by
  rfl

/-- Unfolding identity for `paramOpY`. -/
theorem paramOpY_def (a m : ℝ) (ξ : ℝ → ℝ) (n₂ : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    paramOpY a m ξ n₂ F p =
      if p = (a, 0) then F (a, 0)
      else
        ∑ l ∈ Finset.range (n₂ + 1),
          F (p.1, nodeY a p.1 n₂ l) *
            psiKernel m ξ ((2 * m * (n₂ : ℝ) / (a - p.1)) * (p.2 - nodeY a p.1 n₂ l)) := by
  rfl

/-- At the top vertex `(0, a)`, `paramOpX a m ξ n₁ F (0, a) = F (0, a)`. -/
@[simp, grind =]
theorem paramOpX_top_vertex (a m : ℝ) (ξ : ℝ → ℝ) (n₁ : ℕ) (F : ℝ × ℝ → ℝ) :
    paramOpX a m ξ n₁ F (0, a) = F (0, a) := by
  simp [paramOpX]

/-- At the right vertex `(a, 0)`, `paramOpY a m ξ n₂ F (a, 0) = F (a, 0)`. -/
@[simp, grind =]
theorem paramOpY_right_vertex (a m : ℝ) (ξ : ℝ → ℝ) (n₂ : ℕ) (F : ℝ × ℝ → ℝ) :
    paramOpY a m ξ n₂ F (a, 0) = F (a, 0) := by
  simp [paramOpY]

/-- Away from `(0, a)`, `paramOpX` evaluates to its horizontal-chord kernel sum. -/
theorem paramOpX_of_ne {a m : ℝ} {ξ : ℝ → ℝ} {n₁ : ℕ} {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hne : p ≠ (0, a)) :
    paramOpX a m ξ n₁ F p =
      ∑ k ∈ Finset.range (n₁ + 1),
        F (nodeX a p.2 n₁ k, p.2) *
          psiKernel m ξ ((2 * m * (n₁ : ℝ) / (a - p.2)) * (p.1 - nodeX a p.2 n₁ k)) := by
  simp [paramOpX, hne]

/-- Away from `(a, 0)`, `paramOpY` evaluates to its vertical-chord kernel sum. -/
theorem paramOpY_of_ne {a m : ℝ} {ξ : ℝ → ℝ} {n₂ : ℕ} {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hne : p ≠ (a, 0)) :
    paramOpY a m ξ n₂ F p =
      ∑ l ∈ Finset.range (n₂ + 1),
        F (p.1, nodeY a p.1 n₂ l) *
          psiKernel m ξ ((2 * m * (n₂ : ℝ) / (a - p.1)) * (p.2 - nodeY a p.1 n₂ l)) := by
  simp [paramOpY, hne]

/-- Away from `(0, a)` on `triangle a`, `paramOpX` coincides with the univariate operator
`univariateOp` applied to `t ↦ F (t, p.2)` on `[0, a - p.2]`. -/
theorem paramOpX_eq_univariateOp {a m : ℝ} {ξ : ℝ → ℝ} {n₁ : ℕ} (hn₁ : 1 ≤ n₁)
    (F : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ triangle a) (hne : p ≠ (0, a)) :
    paramOpX a m ξ n₁ F p = univariateOp m ξ 0 (a - p.2) n₁ (fun t ↦ F (t, p.2)) p.1 := by
  have hpos : 0 < a - p.2 := sub_snd_pos_of_mem_triangle_of_ne hp hne
  have hn₁0 : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [paramOpX_of_ne hne, univariateOp_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnode : 0 + (k : ℝ) * ((a - p.2 - 0) / (n₁ : ℝ)) = nodeX a p.2 n₁ k := by
    rw [nodeX_def]
    ring
  have hscale : 2 * m * (n₁ : ℝ) / (a - p.2) = 2 * m / ((a - p.2 - 0) / (n₁ : ℝ)) := by
    field_simp [hpos.ne', hn₁0]
    ring
  rw [hnode, hscale]

/-- Away from `(a, 0)` on `triangle a`, `paramOpY` coincides with the univariate operator
`univariateOp` applied to `t ↦ F (p.1, t)` on `[0, a - p.1]`. -/
theorem paramOpY_eq_univariateOp {a m : ℝ} {ξ : ℝ → ℝ} {n₂ : ℕ} (hn₂ : 1 ≤ n₂)
    (F : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ triangle a) (hne : p ≠ (a, 0)) :
    paramOpY a m ξ n₂ F p = univariateOp m ξ 0 (a - p.1) n₂ (fun t ↦ F (p.1, t)) p.2 := by
  have hpos : 0 < a - p.1 := sub_fst_pos_of_mem_triangle_of_ne hp hne
  have hn₂0 : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [paramOpY_of_ne hne, univariateOp_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hnode : 0 + (l : ℝ) * ((a - p.1 - 0) / (n₂ : ℝ)) = nodeY a p.1 n₂ l := by
    rw [nodeY_def]
    ring
  have hscale : 2 * m * (n₂ : ℝ) / (a - p.1) = 2 * m / ((a - p.1 - 0) / (n₂ : ℝ)) := by
    field_simp [hpos.ne', hn₂0]
    ring
  rw [hnode, hscale]

/-! ### Constant reproduction and boundary edge interpolation -/

/-- The horizontal parametric operator `paramOpX` reproduces the constant unit function on
`triangle a`. -/
theorem paramOpX_const_one {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₁ : ℕ}
    (hn₁ : 1 ≤ n₁) {p : ℝ × ℝ} (hp : p ∈ triangle a) :
    paramOpX a m ξ n₁ (fun _ ↦ 1) p = 1 := by
  by_cases hne : p = (0, a)
  · subst hne
    exact paramOpX_top_vertex a m ξ n₁ (fun _ ↦ 1)
  · rw [paramOpX_eq_univariateOp hn₁ (fun _ ↦ 1) hp hne]
    exact univariateOp_const_one hξ (sub_snd_pos_of_mem_triangle_of_ne hp hne) hn₁
      ⟨hp.1, by linarith [hp.2.2]⟩

/-- The vertical parametric operator `paramOpY` reproduces the constant unit function on
`triangle a`. -/
theorem paramOpY_const_one {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₂ : ℕ}
    (hn₂ : 1 ≤ n₂) {p : ℝ × ℝ} (hp : p ∈ triangle a) :
    paramOpY a m ξ n₂ (fun _ ↦ 1) p = 1 := by
  by_cases hne : p = (a, 0)
  · subst hne
    exact paramOpY_right_vertex a m ξ n₂ (fun _ ↦ 1)
  · rw [paramOpY_eq_univariateOp hn₂ (fun _ ↦ 1) hp hne]
    exact univariateOp_const_one hξ (sub_fst_pos_of_mem_triangle_of_ne hp hne) hn₂
      ⟨hp.2.1, by linarith [hp.2.2]⟩

/-- The horizontal parametric operator `paramOpX` interpolates `F` identically on the vertical edge
`gamma2 a`. -/
theorem paramOpX_eq_on_gamma2 {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₁ : ℕ}
    (hn₁ : 1 ≤ n₁) (F : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ gamma2 a) :
    paramOpX a m ξ n₁ F p = F p := by
  by_cases hne : p = (0, a)
  · subst hne
    exact paramOpX_top_vertex a m ξ n₁ F
  · rw [paramOpX_eq_univariateOp hn₁ F hp.1 hne]
    rcases p with ⟨x, y⟩
    have hx0 : x = 0 := hp.2
    subst hx0
    exact univariateOp_left hξ (sub_snd_pos_of_mem_triangle_of_ne hp.1 hne) hn₁ (fun t ↦ F (t, y))

/-- The horizontal parametric operator `paramOpX` interpolates `F` identically on the hypotenuse
`gamma3 a`. -/
theorem paramOpX_eq_on_gamma3 {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₁ : ℕ}
    (hn₁ : 1 ≤ n₁) (F : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ gamma3 a) :
    paramOpX a m ξ n₁ F p = F p := by
  by_cases hne : p = (0, a)
  · subst hne
    exact paramOpX_top_vertex a m ξ n₁ F
  · rw [paramOpX_eq_univariateOp hn₁ F hp.1 hne]
    rcases p with ⟨x, y⟩
    have hx_eq : x = a - y := by linarith [hp.2]
    subst hx_eq
    exact univariateOp_right hξ (sub_snd_pos_of_mem_triangle_of_ne hp.1 hne) hn₁
      (fun t ↦ F (t, y))

/-- The horizontal parametric operator `paramOpX` interpolates `F` on `gamma2 a ∪ gamma3 a`. -/
theorem paramOpX_eq_on_gamma2_union_gamma3 {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {n₁ : ℕ} (hn₁ : 1 ≤ n₁) (F : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ gamma2 a ∪ gamma3 a) :
    paramOpX a m ξ n₁ F p = F p := by
  rcases hp with hp | hp
  · exact paramOpX_eq_on_gamma2 hξ hn₁ F hp
  · exact paramOpX_eq_on_gamma3 hξ hn₁ F hp

/-- The vertical parametric operator `paramOpY` interpolates `F` identically on the horizontal edge
`gamma1 a`. -/
theorem paramOpY_eq_on_gamma1 {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₂ : ℕ}
    (hn₂ : 1 ≤ n₂) (F : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ gamma1 a) :
    paramOpY a m ξ n₂ F p = F p := by
  by_cases hne : p = (a, 0)
  · subst hne
    exact paramOpY_right_vertex a m ξ n₂ F
  · rw [paramOpY_eq_univariateOp hn₂ F hp.1 hne]
    rcases p with ⟨x, y⟩
    have hy0 : y = 0 := hp.2
    subst hy0
    exact univariateOp_left hξ (sub_fst_pos_of_mem_triangle_of_ne hp.1 hne) hn₂ (fun t ↦ F (x, t))

/-- The vertical parametric operator `paramOpY` interpolates `F` identically on the hypotenuse
`gamma3 a`. -/
theorem paramOpY_eq_on_gamma3 {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₂ : ℕ}
    (hn₂ : 1 ≤ n₂) (F : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ gamma3 a) :
    paramOpY a m ξ n₂ F p = F p := by
  by_cases hne : p = (a, 0)
  · subst hne
    exact paramOpY_right_vertex a m ξ n₂ F
  · rw [paramOpY_eq_univariateOp hn₂ F hp.1 hne]
    rcases p with ⟨x, y⟩
    have hy_eq : y = a - x := by linarith [hp.2]
    subst hy_eq
    exact univariateOp_right hξ (sub_fst_pos_of_mem_triangle_of_ne hp.1 hne) hn₂
      (fun t ↦ F (x, t))

/-- The vertical parametric operator `paramOpY` interpolates `F` on `gamma1 a ∪ gamma3 a`. -/
theorem paramOpY_eq_on_gamma1_union_gamma3 {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (F : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ gamma1 a ∪ gamma3 a) :
    paramOpY a m ξ n₂ F p = F p := by
  rcases hp with hp | hp
  · exact paramOpY_eq_on_gamma1 hξ hn₂ F hp
  · exact paramOpY_eq_on_gamma3 hξ hn₂ F hp

/-- For every `0 < a` and activation `ξ`, the quadratic polynomial `F(x, y) = x(a - x)` is
continuous, Borel measurable, and bounded on `triangle a`, yet `paramOpX a m ξ 1 F` vanishes at
`(a / 2, 0)` on `{q ∈ triangle a | q.2 = 0}` where `F(a / 2, 0) = a ^ 2 / 4 > 0`. -/
theorem exists_mem_gamma1_paramOpX_ne {a m : ℝ} (ha : 0 < a) (ξ : ℝ → ℝ) :
    ∃ F : ℝ × ℝ → ℝ, Continuous F ∧ Measurable F ∧ Bornology.IsBounded (F '' triangle a) ∧
      ∃ p ∈ {q ∈ triangle a | q.2 = 0}, paramOpX a m ξ 1 F p ≠ F p := by
  let F : ℝ × ℝ → ℝ := fun q ↦ q.1 * (a - q.1)
  have hcont : Continuous F := continuous_fst.mul (continuous_const.sub continuous_fst)
  refine ⟨F, hcont, hcont.measurable, ((isCompact_triangle a).image hcont).isBounded,
    (a / 2, 0), ?_, ?_⟩
  · refine ⟨⟨by linarith, le_rfl, by linarith⟩, rfl⟩
  · have hne : ((a / 2, (0 : ℝ)) : ℝ × ℝ) ≠ (0, a) := by
      intro h
      have := congrArg Prod.snd h
      linarith
    have hval0 : paramOpX a m ξ 1 F (a / 2, 0) = 0 := by
      rw [paramOpX_of_ne hne, Finset.sum_range_succ, Finset.sum_range_one]
      have hn1 : nodeX a 0 1 1 = a := by simpa using nodeX_self a 0 le_rfl
      simp [F, hn1]
    have hFpos : 0 < F (a / 2, 0) := by
      have hEq : F (a / 2, 0) = a ^ 2 / 4 := by
        dsimp [F]
        ring
      rw [hEq]
      positivity
    rw [hval0]
    exact hFpos.ne

/-! ### Quantitative slice error estimates and discrepancy counterexamples -/

/-- Pointwise approximation bound for `paramOpX` on `triangle a` in terms of the univariate modulus
of continuity along the horizontal slice `x ↦ F (x, p.2)`. -/
theorem abs_paramOpX_sub_le {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₁ : ℕ}
    (hn₁ : 1 ≤ n₁) {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ triangle a)
    (hF : ContinuousOn (fun x ↦ F (x, p.2)) (Icc 0 (a - p.2))) :
    |paramOpX a m ξ n₁ F p - F p| ≤
      modulusOfContinuity 0 (a - p.2) (fun x ↦ F (x, p.2)) ((a - p.2) / (n₁ : ℝ)) := by
  by_cases hne : p = (0, a)
  · subst hne
    simpa [paramOpX_top_vertex] using modulusOfContinuity_nonneg le_rfl (fun x ↦ F (x, a)) le_rfl
  · rw [paramOpX_eq_univariateOp hn₁ F hp hne]
    simpa using abs_univariateOp_sub_le hξ (sub_snd_pos_of_mem_triangle_of_ne hp hne) hn₁ hF
      ⟨hp.1, by linarith [hp.2.2]⟩

/-- Pointwise approximation bound for `paramOpY` on `triangle a` in terms of the univariate modulus
of continuity along the vertical slice `y ↦ F (p.1, y)`. -/
theorem abs_paramOpY_sub_le {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₂ : ℕ}
    (hn₂ : 1 ≤ n₂) {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ triangle a)
    (hF : ContinuousOn (fun y ↦ F (p.1, y)) (Icc 0 (a - p.1))) :
    |paramOpY a m ξ n₂ F p - F p| ≤
      modulusOfContinuity 0 (a - p.1) (fun y ↦ F (p.1, y)) ((a - p.1) / (n₂ : ℝ)) := by
  by_cases hne : p = (a, 0)
  · subst hne
    simpa [paramOpY_right_vertex] using modulusOfContinuity_nonneg le_rfl (fun y ↦ F (a, y)) le_rfl
  · rw [paramOpY_eq_univariateOp hn₂ F hp hne]
    simpa using abs_univariateOp_sub_le hξ (sub_fst_pos_of_mem_triangle_of_ne hp hne) hn₂ hF
      ⟨hp.2.1, by linarith [hp.2.2]⟩

/-- Upper boundedness of the slice error `|paramOpX a m ξ n₁ F (x, y) - F (x, y)|` on `[0, a - y]`
when `F (·, y)` is continuous on `[0, a - y]`. -/
theorem bddAbove_slice_paramOpX_sub {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₁ : ℕ}
    (hn₁ : 1 ≤ n₁) {F : ℝ × ℝ → ℝ} {y : ℝ} (hy : y ∈ Icc 0 a)
    (hF : ContinuousOn (fun x ↦ F (x, y)) (Icc 0 (a - y))) :
    BddAbove ((fun x ↦ |paramOpX a m ξ n₁ F (x, y) - F (x, y)|) '' Icc 0 (a - y)) := by
  refine ⟨modulusOfContinuity 0 (a - y) (fun x ↦ F (x, y)) ((a - y) / (n₁ : ℝ)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hp : (x, y) ∈ triangle a := ⟨hx.1, hy.1, by linarith [hx.2]⟩
  exact abs_paramOpX_sub_le hξ hn₁ hp hF

/-- Uniform slice-norm error bound for `paramOpX` along `[0, a - y]` for `y ∈ [0, a]`. -/
theorem supNormOn_slice_paramOpX_sub_le {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {n₁ : ℕ} (hn₁ : 1 ≤ n₁) {F : ℝ × ℝ → ℝ} {y : ℝ} (hy : y ∈ Icc 0 a)
    (hF : ContinuousOn (fun x ↦ F (x, y)) (Icc 0 (a - y))) :
    supNormOn (Icc 0 (a - y)) (fun x ↦ paramOpX a m ξ n₁ F (x, y) - F (x, y)) ≤
      modulusOfContinuity 0 (a - y) (fun x ↦ F (x, y)) ((a - y) / (n₁ : ℝ)) := by
  refine supNormOn_le (nonempty_Icc.mpr (sub_nonneg.mpr hy.2)) fun x hx ↦ ?_
  have hp : (x, y) ∈ triangle a := ⟨hx.1, hy.1, by linarith [hx.2]⟩
  exact abs_paramOpX_sub_le hξ hn₁ hp hF

/-- Upper boundedness of the slice error `|paramOpY a m ξ n₂ F (x, y) - F (x, y)|` on `[0, a - x]`
when `F (x, ·)` is continuous on `[0, a - x]`. -/
theorem bddAbove_slice_paramOpY_sub {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₂ : ℕ}
    (hn₂ : 1 ≤ n₂) {F : ℝ × ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc 0 a)
    (hF : ContinuousOn (fun y ↦ F (x, y)) (Icc 0 (a - x))) :
    BddAbove ((fun y ↦ |paramOpY a m ξ n₂ F (x, y) - F (x, y)|) '' Icc 0 (a - x)) := by
  refine ⟨modulusOfContinuity 0 (a - x) (fun y ↦ F (x, y)) ((a - x) / (n₂ : ℝ)), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hp : (x, y) ∈ triangle a := ⟨hx.1, hy.1, by linarith [hy.2]⟩
  exact abs_paramOpY_sub_le hξ hn₂ hp hF

/-- Uniform slice-norm error bound for `paramOpY` along `[0, a - x]` for `x ∈ [0, a]`. -/
theorem supNormOn_slice_paramOpY_sub_le {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {n₂ : ℕ} (hn₂ : 1 ≤ n₂) {F : ℝ × ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc 0 a)
    (hF : ContinuousOn (fun y ↦ F (x, y)) (Icc 0 (a - x))) :
    supNormOn (Icc 0 (a - x)) (fun y ↦ paramOpY a m ξ n₂ F (x, y) - F (x, y)) ≤
      modulusOfContinuity 0 (a - x) (fun y ↦ F (x, y)) ((a - x) / (n₂ : ℝ)) := by
  refine supNormOn_le (nonempty_Icc.mpr (sub_nonneg.mpr hx.2)) fun y hy ↦ ?_
  have hp : (x, y) ∈ triangle a := ⟨hx.1, hy.1, by linarith [hy.2]⟩
  exact abs_paramOpY_sub_le hξ hn₂ hp hF

private lemma abs_quad_sub_le {a u v : ℝ} (hu : u ∈ Icc 0 a) (hv : v ∈ Icc 0 a) :
    |u * (a - u) - v * (a - v)| ≤ |u - v| * a := by
  have hfac : u * (a - u) - v * (a - v) = (u - v) * (a - u - v) := by ring
  have habs_mid : |a - u - v| ≤ a :=
    abs_le.mpr ⟨by linarith [hu.2, hv.2], by linarith [hu.1, hv.1]⟩
  rw [hfac, abs_mul]
  exact mul_le_mul_of_nonneg_left habs_mid (abs_nonneg (u - v))

/-- Counterexample showing that at the top slice `y = a`, the slice modulus of continuity
`modulusOfContinuity 0 (a - a) (fun x ↦ F (x, a)) ((a - a) / 1)` vanishes while the global uniform
error `supNormOn (triangle a) (fun p ↦ paramOpX a m ξ 1 F p - F p)` is strictly positive. -/
theorem exists_supNormOn_triangle_paramOpX_gt_rhs_at_top {a m : ℝ} (ha : 0 < a) {ξ : ℝ → ℝ}
    (hξ : InActivationClass m ξ) :
    ∃ F : ℝ × ℝ → ℝ, Continuous F ∧ ContinuousOn (fun x ↦ F (x, a)) (Icc 0 (a - a)) ∧
      modulusOfContinuity 0 (a - a) (fun x ↦ F (x, a)) ((a - a) / (1 : ℝ)) <
        supNormOn (triangle a) (fun p ↦ paramOpX a m ξ 1 F p - F p) := by
  let F : ℝ × ℝ → ℝ := fun q ↦ q.1 * (a - q.1)
  have hcont : Continuous F := continuous_fst.mul (continuous_const.sub continuous_fst)
  refine ⟨F, hcont, (hcont.comp (continuous_id.prodMk continuous_const)).continuousOn, ?_⟩
  have hmod0 : modulusOfContinuity 0 (a - a) (fun x ↦ F (x, a)) ((a - a) / (1 : ℝ)) = 0 := by
    apply le_antisymm
    · rw [modulusOfContinuity_def]
      refine Real.sSup_le ?_ le_rfl
      rintro r ⟨x, hx, y, hy, _, rfl⟩
      have hx0 : x = 0 := le_antisymm (by linarith [hx.2]) hx.1
      have hy0 : y = 0 := le_antisymm (by linarith [hy.2]) hy.1
      subst hx0 hy0
      simp
    · simpa using modulusOfContinuity_nonneg le_rfl (fun x ↦ F (x, a)) le_rfl
  have hbdd : BddAbove ((fun p ↦ |paramOpX a m ξ 1 F p - F p|) '' triangle a) := by
    refine ⟨a ^ 2, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hFp : ContinuousOn (fun x ↦ F (x, p.2)) (Icc 0 (a - p.2)) :=
      (hcont.comp (continuous_id.prodMk continuous_const)).continuousOn
    calc
      |paramOpX a m ξ 1 F p - F p|
          ≤ modulusOfContinuity 0 (a - p.2) (fun x ↦ F (x, p.2)) ((a - p.2) / (1 : ℝ)) := by
        simpa using abs_paramOpX_sub_le hξ le_rfl hp hFp
      _ ≤ a ^ 2 := by
        rw [modulusOfContinuity_def]
        refine Real.sSup_le ?_ (by positivity)
        rintro r ⟨u, hu, v, hv, _, rfl⟩
        have hu' : u ∈ Icc 0 a := ⟨hu.1, by linarith [hu.2, hp.2.1]⟩
        have hv' : v ∈ Icc 0 a := ⟨hv.1, by linarith [hv.2, hp.2.1]⟩
        have huv : |u - v| ≤ a :=
          abs_le.mpr ⟨by linarith [hu'.1, hv'.2], by linarith [hu'.2, hv'.1]⟩
        calc
          |F (u, p.2) - F (v, p.2)| ≤ |u - v| * a := abs_quad_sub_le hu' hv'
          _ ≤ a * a := mul_le_mul_of_nonneg_right huv ha.le
          _ = a ^ 2 := by ring
  have hp_mem : (a / 2, (0 : ℝ)) ∈ triangle a := ⟨by linarith, le_rfl, by linarith⟩
  have hne : ((a / 2, (0 : ℝ)) : ℝ × ℝ) ≠ (0, a) := by
    intro h
    have := congrArg Prod.snd h
    linarith
  have hval0 : paramOpX a m ξ 1 F (a / 2, 0) = 0 := by
    rw [paramOpX_of_ne hne, Finset.sum_range_succ, Finset.sum_range_one]
    have hn1 : nodeX a 0 1 1 = a := by simpa using nodeX_self a 0 le_rfl
    simp [F, hn1]
  have herr : |paramOpX a m ξ 1 F (a / 2, 0) - F (a / 2, 0)| = a ^ 2 / 4 := by
    rw [hval0, zero_sub, abs_neg]
    have hFmid : F (a / 2, 0) = a ^ 2 / 4 := by
      dsimp [F]
      ring
    rw [hFmid, abs_of_pos (by positivity)]
  rw [hmod0]
  calc
    (0 : ℝ) < a ^ 2 / 4 := by positivity
    _ = |paramOpX a m ξ 1 F (a / 2, 0) - F (a / 2, 0)| := herr.symm
    _ ≤ supNormOn (triangle a) (fun p ↦ paramOpX a m ξ 1 F p - F p) := le_supNormOn hp_mem hbdd

/-- Counterexample refuting the mismatched subscript `n₁ = 1` in `paramOpY` against step size
`h₂ = (a - x) / n₂` with `n₂ = 5` along the slice `x = 0`. -/
theorem exists_paramOpY_n1_gt_modulus_n2 {a m : ℝ} (ha : 0 < a) {ξ : ℝ → ℝ}
    (hξ : InActivationClass m ξ) :
    ∃ F : ℝ × ℝ → ℝ, Continuous F ∧
      modulusOfContinuity 0 (a - 0) (fun y ↦ F (0, y)) ((a - 0) / (5 : ℝ)) <
        supNormOn (Icc 0 (a - 0)) (fun y ↦ paramOpY a m ξ 1 F (0, y) - F (0, y)) := by
  let F : ℝ × ℝ → ℝ := fun q ↦ q.2 * (a - q.2)
  have hcont : Continuous F := continuous_snd.mul (continuous_const.sub continuous_snd)
  refine ⟨F, hcont, ?_⟩
  have hmod_le :
      modulusOfContinuity 0 (a - 0) (fun y ↦ F (0, y)) ((a - 0) / (5 : ℝ)) ≤ a ^ 2 / 5 := by
    rw [modulusOfContinuity_def]
    refine Real.sSup_le ?_ (by positivity)
    rintro r ⟨u, hu, v, hv, huv, rfl⟩
    have hu' : u ∈ Icc 0 a := by simpa using hu
    have hv' : v ∈ Icc 0 a := by simpa using hv
    have huv' : |u - v| ≤ a / 5 := by simpa using huv
    calc
      |F (0, u) - F (0, v)| ≤ |u - v| * a := abs_quad_sub_le hu' hv'
      _ ≤ (a / 5) * a := mul_le_mul_of_nonneg_right huv' ha.le
      _ = a ^ 2 / 5 := by ring
  have hF0 : ContinuousOn (fun y ↦ F (0, y)) (Icc 0 (a - 0)) :=
    (hcont.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hbdd := bddAbove_slice_paramOpY_sub hξ le_rfl (left_mem_Icc.mpr ha.le) hF0
  have hy_mem : a / 2 ∈ Icc 0 (a - 0) := ⟨by linarith, by linarith⟩
  have hne : ((0 : ℝ), a / 2) ≠ (a, 0) := by
    intro h
    have := congrArg Prod.fst h
    linarith
  have hval0 : paramOpY a m ξ 1 F (0, a / 2) = 0 := by
    rw [paramOpY_of_ne hne, Finset.sum_range_succ, Finset.sum_range_one]
    have hn1 : nodeY a 0 1 1 = a := by simpa using nodeY_self a 0 le_rfl
    simp [F, hn1]
  have herr : |paramOpY a m ξ 1 F (0, a / 2) - F (0, a / 2)| = a ^ 2 / 4 := by
    rw [hval0, zero_sub, abs_neg]
    have hFmid : F (0, a / 2) = a ^ 2 / 4 := by
      dsimp [F]
      ring
    rw [hFmid, abs_of_pos (by positivity)]
  calc
    modulusOfContinuity 0 (a - 0) (fun y ↦ F (0, y)) ((a - 0) / (5 : ℝ))
        ≤ a ^ 2 / 5 := hmod_le
    _ < a ^ 2 / 4 := by nlinarith [sq_pos_of_pos ha]
    _ = |paramOpY a m ξ 1 F (0, a / 2) - F (0, a / 2)| := herr.symm
    _ ≤ supNormOn (Icc 0 (a - 0)) (fun y ↦ paramOpY a m ξ 1 F (0, y) - F (0, y)) :=
      le_supNormOn hy_mem hbdd

end Papers.arxiv_2410_02793
