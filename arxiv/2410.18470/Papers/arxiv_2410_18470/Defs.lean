module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat-Minh Le-Phan, Phuoc Doan Nguyen,
   Hyo-Sung Ahn, Minh Hoang Trinh, "Bearing-Only Solution for Fermat-Weber Location Problem:
   Generalized Algorithms", arXiv:2410.18470 (v1), https://arxiv.org/abs/2410.18470v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Problem Formulation, Bearing Geometry, and Fermat–Weber Equilibrium

This module formalizes Section 2 of Le-Phan, Nguyen, Ahn, and Trinh
(`arXiv:2410.18470v1`):

1. **Beacon configuration and objective (`BeaconConfig`, `BeaconConfig.cost`)**:
   `n ≥ 3` non-collinear beacons `p_1, ..., p_n ∈ ℝ^d` (modeled on
   `EuclideanSpace ℝ (Fin d)`) with positive weights `ω_i > 0` and objective
   `f(p) = ∑ i, ω_i * ‖p - p_i‖`.
2. **Displacements, distances, bearings, and orthogonal projections**:
   `z_i(p) = p_i - p`, `d_i(p) = ‖p_i - p‖`, `g_i(p) = (p_i - p) / ‖p_i - p‖`
   (with `g_i(p_i) = 0`), projection matrix `P_g = I_d - g gᵀ`, and the weighted
   equilibrium projection matrix `M* = ∑ i, ω_i • P_{g_i*}`, proven symmetric and
   positive definite from non-collinearity of the beacons.
3. **Existence, uniqueness, and characterization of the Fermat–Weber point**:
   `BeaconConfig.existsUnique_fermatWeberPoint`, `BeaconConfig.fermatWeberPoint`,
   `BeaconConfig.fermatWeberPoint_ne_pos`, `BeaconConfig.sum_weight_smul_bearing_eq_zero`,
   `BeaconConfig.fermatWeberPoint_eq_convexComb`, and
   `BeaconConfig.fermatWeberPoint_mem_convexHull`.
4. **Collision-free open ball `B_R`**:
   `BeaconConfig.minEqDist`, `BeaconConfig.maxEqDist`, `BeaconConfig.safeRadius`, and
   `BeaconConfig.safeBall`.

## Main declarations

- `Papers.arxiv_2410_18470.BeaconConfig`
- `Papers.arxiv_2410_18470.BeaconConfig.cost`
- `Papers.arxiv_2410_18470.BeaconConfig.disp`, `BeaconConfig.distTo`, `BeaconConfig.bearing`
- `Papers.arxiv_2410_18470.projMatrix`, `Papers.arxiv_2410_18470.projMatrix_mulVec_eq_zero_iff`
- `Papers.arxiv_2410_18470.card_projMatrix_eigenvalues_one`, `card_projMatrix_eigenvalues_zero`
- `Papers.arxiv_2410_18470.BeaconConfig.eqProjMatrix`, `BeaconConfig.posDef_eqProjMatrix`
- `Papers.arxiv_2410_18470.BeaconConfig.existsUnique_fermatWeberPoint`
- `Papers.arxiv_2410_18470.BeaconConfig.fermatWeberPoint`
- `Papers.arxiv_2410_18470.BeaconConfig.subgradientCondition_of_ne_of_eq`
- `Papers.arxiv_2410_18470.BeaconConfig.fermatWeberPoint_eq_convexComb`
- `Papers.arxiv_2410_18470.BeaconConfig.fermatWeberPoint_mem_convexHull`
- `Papers.arxiv_2410_18470.BeaconConfig.safeRadius`, `BeaconConfig.safeBall`

## Source correspondence

- `autosam.tex`:
  - Section 2.1 (`lines 150-163`): `BeaconConfig.disp`, `BeaconConfig.distTo`,
    `BeaconConfig.bearing`, `projMatrix`, `projMatrix_isHermitian`, `projMatrix_mul_self`,
    `projMatrix_posSemidef`, `projMatrix_mulVec_eq_zero_iff`, `card_projMatrix_eigenvalues_one`,
    `card_projMatrix_eigenvalues_zero`.
  - Section 2.2 (`lines 182-197`, Eq. `(4)` and ):
    `BeaconConfig`, `BeaconConfig.cost`, `BeaconConfig.SubgradientCondition`,
    `BeaconConfig.existsUnique_fermatWeberPoint`, `BeaconConfig.fermatWeberPoint`,
    `BeaconConfig.fermatWeberPoint_ne_pos`, `BeaconConfig.sum_weight_smul_bearing_eq_zero`,
    `BeaconConfig.isMinOn_of_sum_bearing_eq_zero`, `BeaconConfig.subgradientCondition_of_ne_of_eq`,
    `BeaconConfig.eq_fermatWeberPoint_of_ne_of_eq`.
  - Section 2.2 (`lines 200-202`): `BeaconConfig.fermatWeberPoint_eq_convexComb`,
    `BeaconConfig.fermatWeberPoint_mem_convexHull`.
  - Section 3.1.1 (`lines 251`, `305-306`, `338-341`, ):
    `BeaconConfig.eqProjMatrix`, `BeaconConfig.posDef_eqProjMatrix`, `BeaconConfig.safeRadius`,
    `BeaconConfig.safeBall`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Matrix Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2410_18470

section ConfigAndBearings

/-- A stationary beacon configuration of `n ≥ 3` non-collinear beacons in `ℝ^d` with strictly
positive weights `ω_i > 0`. -/
structure BeaconConfig (d n : ℕ) where
  /-- Number of beacons is at least 3. -/
  three_le_n : 3 ≤ n
  /-- Positions of the `n` beacons in `ℝ^d`. -/
  pos : Fin n → EuclideanSpace ℝ (Fin d)
  /-- Beacon positions are pairwise distinct. -/
  pos_injective : Function.Injective pos
  /-- Positive weights associated with the beacons. -/
  weight : Fin n → ℝ
  /-- Positivity of all weights. -/
  weight_pos : ∀ i, 0 < weight i
  /-- Non-collinearity of the beacon positions. -/
  not_collinear : ¬ Collinear ℝ (Set.range pos)

namespace BeaconConfig

/-- Since `3 ≤ n`, `Fin n` is nonempty. -/
lemma nonempty_fin {d n : ℕ} (cfg : BeaconConfig d n) : Nonempty (Fin n) :=
  ⟨⟨0, by have := cfg.three_le_n; omega⟩⟩

/-- Non-collinearity of `Set.range cfg.pos` forces `2 ≤ d`. -/
lemma two_le_dim {d n : ℕ} (cfg : BeaconConfig d n) : 2 ≤ d := by
  by_contra hlt
  have hd : d ≤ 1 := by omega
  apply cfg.not_collinear
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤ 1 := by
    simpa [finrank_euclideanSpace] using hd
  have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range cfg.pos)) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.finrank_le _
  exact (collinear_iff_finrank_le_one (k := ℝ) (s := Set.range cfg.pos)).mpr (hle.trans hfin)

/-- Dimension `d` is nonzero for any valid beacon configuration. -/
lemma neZero_dim {d n : ℕ} (cfg : BeaconConfig d n) : NeZero d :=
  ⟨by have := two_le_dim cfg; omega⟩

variable {d n : ℕ} (cfg : BeaconConfig d n)

/-- The Fermat–Weber objective function `f(p) = ∑ i, ω_i * ‖p - p_i‖`. -/
noncomputable def cost (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, cfg.weight i * ‖p - cfg.pos i‖

theorem cost_def (p : EuclideanSpace ℝ (Fin d)) :
    cfg.cost p = ∑ i : Fin n, cfg.weight i * ‖p - cfg.pos i‖ := rfl

/-- Displacement vector `z_i(p) = p_i - p` from the agent at `p` to beacon `i`. -/
def disp (p : EuclideanSpace ℝ (Fin d)) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  cfg.pos i - p

theorem disp_def (p : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    cfg.disp p i = cfg.pos i - p := rfl

/-- Euclidean distance `d_i(p) = ‖p_i - p‖` from the agent at `p` to beacon `i`. -/
noncomputable def distTo (p : EuclideanSpace ℝ (Fin d)) (i : Fin n) : ℝ :=
  ‖cfg.pos i - p‖

theorem distTo_def (p : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    cfg.distTo p i = ‖cfg.pos i - p‖ := rfl

/-- Unit bearing vector `g_i(p) = (p_i - p) / ‖p_i - p‖`, with `g_i(p_i) = 0` by totalization
`0⁻¹ = 0`. -/
noncomputable def bearing (p : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  (cfg.distTo p i)⁻¹ • cfg.disp p i

theorem bearing_def (p : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    cfg.bearing p i = (cfg.distTo p i)⁻¹ • cfg.disp p i := rfl

@[simp]
theorem bearing_self (i : Fin n) : cfg.bearing (cfg.pos i) i = 0 := by
  simp [bearing, distTo, disp]

theorem distTo_nonneg (p : EuclideanSpace ℝ (Fin d)) (i : Fin n) : 0 ≤ cfg.distTo p i :=
  norm_nonneg _

theorem distTo_pos_iff {p : EuclideanSpace ℝ (Fin d)} {i : Fin n} :
    0 < cfg.distTo p i ↔ p ≠ cfg.pos i := by
  simp [distTo, sub_eq_zero, eq_comm]

theorem norm_bearing_of_ne {p : EuclideanSpace ℝ (Fin d)} {i : Fin n} (h : p ≠ cfg.pos i) :
    ‖cfg.bearing p i‖ = 1 := by
  have hd_pos : 0 < cfg.distTo p i := cfg.distTo_pos_iff.mpr h
  have hd : cfg.distTo p i ≠ 0 := hd_pos.ne'
  rw [bearing_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd_pos,
    disp_def, ← distTo_def, inv_mul_cancel₀ hd]

theorem norm_bearing_le_one (p : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    ‖cfg.bearing p i‖ ≤ 1 := by
  by_cases h : p = cfg.pos i
  · subst h; simp
  · exact (cfg.norm_bearing_of_ne h).le

theorem distTo_smul_bearing (p : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    cfg.distTo p i • cfg.bearing p i = cfg.disp p i := by
  by_cases h : p = cfg.pos i
  · subst h; simp [distTo, disp]
  · have hd : cfg.distTo p i ≠ 0 := (cfg.distTo_pos_iff.mpr h).ne'
    rw [bearing_def, smul_smul, mul_inv_cancel₀ hd, one_smul]

theorem inner_bearing_self_le_one (p q : EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    ⟪cfg.bearing p i, cfg.bearing q j⟫_ℝ ≤ 1 := by
  have h1 := real_inner_le_norm (cfg.bearing p i) (cfg.bearing q j)
  have h2 : ‖cfg.bearing p i‖ * ‖cfg.bearing q j‖ ≤ 1 := by
    nlinarith [norm_nonneg (cfg.bearing p i), norm_nonneg (cfg.bearing q j),
      cfg.norm_bearing_le_one p i, cfg.norm_bearing_le_one q j]
  exact h1.trans h2

theorem neg_one_le_inner_bearing (p q : EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    -1 ≤ ⟪cfg.bearing p i, cfg.bearing q j⟫_ℝ := by
  have h := abs_real_inner_le_norm (cfg.bearing p i) (cfg.bearing q j)
  have h2 : ‖cfg.bearing p i‖ * ‖cfg.bearing q j‖ ≤ 1 := by
    nlinarith [norm_nonneg (cfg.bearing p i), norm_nonneg (cfg.bearing q j),
      cfg.norm_bearing_le_one p i, cfg.norm_bearing_le_one q j]
  exact (abs_le.mp (h.trans h2)).1

end BeaconConfig

/-! ### Orthogonal Projection Matrix `P_g = I_d - g gᵀ` -/

section ProjectionMatrix

variable {d : ℕ}

/-- Orthogonal projection matrix `P_g = I_d - g gᵀ` onto the orthogonal complement of `g`. -/
def projMatrix (g : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  1 - Matrix.vecMulVec g.ofLp g.ofLp

theorem projMatrix_def (g : EuclideanSpace ℝ (Fin d)) :
    projMatrix g = 1 - Matrix.vecMulVec g.ofLp g.ofLp := rfl

theorem projMatrix_isHermitian (g : EuclideanSpace ℝ (Fin d)) :
    (projMatrix g).IsHermitian := by
  ext i j
  simp [projMatrix, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    eq_comm, mul_comm]

theorem projMatrix_mulVec (g v : EuclideanSpace ℝ (Fin d)) :
    (projMatrix g) *ᵥ v.ofLp = v.ofLp - ⟪g, v⟫_ℝ • g.ofLp := by
  ext i
  simp only [projMatrix, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  congr 1
  calc
    ∑ j : Fin d, g.ofLp i * g.ofLp j * v.ofLp j
        = ∑ j : Fin d, (v.ofLp j * g.ofLp j) * g.ofLp i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = (∑ j : Fin d, v.ofLp j * g.ofLp j) * g.ofLp i := (Finset.sum_mul _ _ _).symm

theorem dotProduct_projMatrix_mulVec (g v : EuclideanSpace ℝ (Fin d)) :
    v.ofLp ⬝ᵥ ((projMatrix g) *ᵥ v.ofLp) = ‖v‖ ^ 2 - ⟪g, v⟫_ℝ ^ 2 := by
  rw [projMatrix_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hvv : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hvg : v.ofLp ⬝ᵥ g.ofLp = ⟪g, v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hvv, hvg]
  ring

theorem projMatrix_posSemidef (g : EuclideanSpace ℝ (Fin d)) (hg : ‖g‖ ≤ 1) :
    (projMatrix g).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (projMatrix_isHermitian g) fun x ↦ ?_
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hq : star x ⬝ᵥ ((projMatrix g) *ᵥ x) = ‖v‖ ^ 2 - ⟪g, v⟫_ℝ ^ 2 := by
    simpa [v] using dotProduct_projMatrix_mulVec g v
  rw [hq, sub_nonneg]
  have hcs : |⟪g, v⟫_ℝ| ≤ ‖v‖ :=
    (abs_real_inner_le_norm g v).trans (mul_le_of_le_one_left (norm_nonneg v) hg)
  nlinarith [abs_nonneg ⟪g, v⟫_ℝ, norm_nonneg v, abs_le.mp hcs]

theorem projMatrix_mul_self (g : EuclideanSpace ℝ (Fin d)) (hg : ‖g‖ = 1) :
    projMatrix g * projMatrix g = projMatrix g := by
  ext i j
  simp only [projMatrix, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, sub_mul, mul_sub, ite_mul, mul_ite, one_mul, zero_mul, mul_one,
    mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  have hgg : ∑ k : Fin d, g.ofLp k * g.ofLp k = 1 := by
    have h1 : ⟪g, g⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hg, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h1
    exact h1
  have hsum : ∑ k : Fin d, g.ofLp i * g.ofLp k * (g.ofLp k * g.ofLp j) =
      g.ofLp i * g.ofLp j * ∑ k : Fin d, g.ofLp k * g.ofLp k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum, hgg, mul_one]
  ring

theorem projMatrix_mulVec_self (g : EuclideanSpace ℝ (Fin d)) (hg : ‖g‖ = 1) :
    (projMatrix g) *ᵥ g.ofLp = 0 := by
  rw [projMatrix_mulVec, real_inner_self_eq_norm_sq, hg, one_pow, one_smul, sub_self]

/-- Any vector orthogonal to `g` is fixed by `P_g`. -/
theorem projMatrix_mulVec_of_inner_eq_zero {g v : EuclideanSpace ℝ (Fin d)}
    (h : ⟪g, v⟫_ℝ = 0) : (projMatrix g) *ᵥ v.ofLp = v.ofLp := by
  rw [projMatrix_mulVec, h, zero_smul, sub_zero]

/-- Kernel characterization `ker(P_g) = span(g)` for any unit vector `g`
(`autosam.tex:151, 162`). -/
theorem projMatrix_mulVec_eq_zero_iff {g : EuclideanSpace ℝ (Fin d)} (hg : ‖g‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    (projMatrix g) *ᵥ v.ofLp = 0 ↔ v ∈ Submodule.span ℝ {g} := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun h ↦ ⟨⟪g, v⟫_ℝ, ?_⟩, ?_⟩
  · rw [projMatrix_mulVec, sub_eq_zero] at h
    exact (WithLp.ofLp_injective 2 h).symm
  · rintro ⟨c, rfl⟩
    change (projMatrix g) *ᵥ (c • g.ofLp) = 0
    rw [Matrix.mulVec_smul, projMatrix_mulVec_self g hg, smul_zero]

/-- Every eigenvalue of `P_g` (`‖g‖ = 1`) is either `0` or `1`. -/
theorem projMatrix_eigenvalue_eq_zero_or_one {g : EuclideanSpace ℝ (Fin d)} (hg : ‖g‖ = 1)
    (i : Fin d) :
    (projMatrix_isHermitian g).eigenvalues i = 0 ∨
      (projMatrix_isHermitian g).eigenvalues i = 1 := by
  let hP := projMatrix_isHermitian g
  let lam := hP.eigenvalues i
  let v := (hP.eigenvectorBasis i).ofLp
  have hv_norm : ‖hP.eigenvectorBasis i‖ = 1 := hP.eigenvectorBasis.norm_eq_one i
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 : hP.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h
    rw [h0, norm_zero] at hv_norm
    exact zero_ne_one hv_norm
  have heig : (projMatrix g) *ᵥ v = lam • v := hP.mulVec_eigenvectorBasis i
  have hsq : (projMatrix g) *ᵥ ((projMatrix g) *ᵥ v) = (projMatrix g) *ᵥ v := by
    rw [Matrix.mulVec_mulVec, projMatrix_mul_self g hg]
  rw [heig, Matrix.mulVec_smul, heig, smul_smul] at hsq
  have hlam : lam * lam = lam := smul_left_injective ℝ hv_ne hsq
  have hfac : lam * (lam - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- For any unit vector `g ∈ ℝ^d`, `tr(P_g) = d - 1`. -/
theorem trace_projMatrix {g : EuclideanSpace ℝ (Fin d)} (hg : ‖g‖ = 1) :
    (projMatrix g).trace = (d : ℝ) - 1 := by
  rw [projMatrix_def, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace_vecMulVec]
  have hgg : g.ofLp ⬝ᵥ g.ofLp = 1 := by
    have h1 : ⟪g, g⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hg, one_pow]
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  rw [hgg]

/-- For any unit vector `g ∈ ℝ^d`, `P_g` has `d - 1` unit eigenvalues (`autosam.tex:163`). -/
theorem card_projMatrix_eigenvalues_one {g : EuclideanSpace ℝ (Fin d)} (hg : ‖g‖ = 1) :
    (Finset.univ.filter fun i : Fin d ↦ (projMatrix_isHermitian g).eigenvalues i = 1).card =
      d - 1 := by
  let hP := projMatrix_isHermitian g
  have hd_pos : 0 < d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    subst h0
    have hg0 : ‖g‖ = 0 := by
      have : g = 0 := Subsingleton.elim g 0
      rw [this, norm_zero]
    linarith
  have htr := hP.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [trace_projMatrix hg] at htr
  let S₁ := Finset.univ.filter fun i : Fin d ↦ hP.eigenvalues i = 1
  have hsum : ∑ i : Fin d, hP.eigenvalues i = (S₁.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ hP.eigenvalues i = 1)]
    have h1 : ∑ i ∈ S₁, hP.eigenvalues i = (S₁.card : ℝ) := by
      calc
        ∑ i ∈ S₁, hP.eigenvalues i = ∑ _i ∈ S₁, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ = (S₁.card : ℝ) := by simp
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ hP.eigenvalues i = 1),
        hP.eigenvalues i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : hP.eigenvalues i ≠ 1 := (Finset.mem_filter.mp hi).2
      exact (projMatrix_eigenvalue_eq_zero_or_one hg i).resolve_right hne
    change ∑ i ∈ S₁, hP.eigenvalues i + _ = (S₁.card : ℝ)
    rw [h1, h0, add_zero]
  have hcast : ((S₁.card : ℝ)) = (((d - 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hd_pos, Nat.cast_one]
    linarith
  exact Nat.cast_injective hcast

/-- For any unit vector `g ∈ ℝ^d`, `P_g` has exactly `1` zero eigenvalue (`autosam.tex:163`). -/
theorem card_projMatrix_eigenvalues_zero {g : EuclideanSpace ℝ (Fin d)} (hg : ‖g‖ = 1) :
    (Finset.univ.filter fun i : Fin d ↦ (projMatrix_isHermitian g).eigenvalues i = 0).card = 1 := by
  let hP := projMatrix_isHermitian g
  have hd_pos : 0 < d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    subst h0
    have hg0 : ‖g‖ = 0 := by
      have : g = 0 := Subsingleton.elim g 0
      rw [this, norm_zero]
    linarith
  let S₀ := Finset.univ.filter fun i : Fin d ↦ hP.eigenvalues i = 0
  have hS₀_eq : S₀ = Finset.univ.filter (fun i : Fin d ↦ ¬ hP.eigenvalues i = 1) := by
    ext i
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h0 h1 ↦ by linarith, fun hne1 ↦
      (projMatrix_eigenvalue_eq_zero_or_one hg i).resolve_right hne1⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
    (p := fun i ↦ hP.eigenvalues i = 1)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have h1 : (Finset.univ.filter fun i : Fin d ↦ hP.eigenvalues i = 1).card = d - 1 :=
    card_projMatrix_eigenvalues_one hg
  rw [← hS₀_eq, h1] at hpart
  change S₀.card = 1
  omega

end ProjectionMatrix

/-! ### Equilibrium Projection Matrix `M*` and Positive Definiteness -/

namespace BeaconConfig

variable {d n : ℕ} (cfg : BeaconConfig d n)

/-- Weighted equilibrium projection matrix `M* = ∑ i, ω_i • P_{g_i^*}`. -/
noncomputable def eqProjMatrix (pStar : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin n, cfg.weight i • projMatrix (cfg.bearing pStar i)

theorem eqProjMatrix_def (pStar : EuclideanSpace ℝ (Fin d)) :
    cfg.eqProjMatrix pStar = ∑ i : Fin n, cfg.weight i • projMatrix (cfg.bearing pStar i) := rfl

theorem eqProjMatrix_isHermitian (pStar : EuclideanSpace ℝ (Fin d)) :
    (cfg.eqProjMatrix pStar).IsHermitian := by
  rw [eqProjMatrix_def]
  refine Finset.sum_induction _ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.IsHermitian)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.isHermitian_zero fun i _ ↦ ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, projMatrix_isHermitian]

theorem dotProduct_eqProjMatrix_mulVec (pStar v : EuclideanSpace ℝ (Fin d)) :
    v.ofLp ⬝ᵥ ((cfg.eqProjMatrix pStar) *ᵥ v.ofLp) =
      ∑ i : Fin n, cfg.weight i * (‖v‖ ^ 2 - ⟪cfg.bearing pStar i, v⟫_ℝ ^ 2) := by
  simp only [eqProjMatrix, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_projMatrix_mulVec]

/-- Under non-collinearity of the beacons and `pStar ≠ cfg.pos i` for all `i`, the weighted
equilibrium projection matrix `M*` is symmetric positive definite (`Matrix.PosDef`). -/
theorem posDef_eqProjMatrix {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i) : (cfg.eqProjMatrix pStar).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (cfg.eqProjMatrix_isHermitian pStar) fun x hx ↦ ?_
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hv0 : v ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  have hquad : star x ⬝ᵥ ((cfg.eqProjMatrix pStar) *ᵥ x) =
      ∑ i : Fin n, cfg.weight i * (‖v‖ ^ 2 - ⟪cfg.bearing pStar i, v⟫_ℝ ^ 2) := by
    simpa [v] using cfg.dotProduct_eqProjMatrix_mulVec pStar v
  rw [hquad]
  have hterm_nonneg : ∀ i : Fin n,
      0 ≤ cfg.weight i * (‖v‖ ^ 2 - ⟪cfg.bearing pStar i, v⟫_ℝ ^ 2) := by
    intro i
    refine mul_nonneg (cfg.weight_pos i).le ?_
    have hg : ‖cfg.bearing pStar i‖ = 1 := cfg.norm_bearing_of_ne (hne i)
    have hcs : |⟪cfg.bearing pStar i, v⟫_ℝ| ≤ ‖v‖ := by
      simpa [hg] using abs_real_inner_le_norm (cfg.bearing pStar i) v
    nlinarith [abs_nonneg ⟪cfg.bearing pStar i, v⟫_ℝ, norm_nonneg v, abs_le.mp hcs]
  refine Finset.sum_pos' (fun i _ ↦ hterm_nonneg i) ?_
  by_contra hnot
  push Not at hnot
  have hall_eq : ∀ i : Fin n, ∃ r : ℝ, cfg.pos i = r • v +ᵥ pStar := by
    intro i
    have hle : cfg.weight i * (‖v‖ ^ 2 - ⟪cfg.bearing pStar i, v⟫_ℝ ^ 2) = 0 :=
      le_antisymm (hnot i (Finset.mem_univ i)) (hterm_nonneg i)
    have hdiff0 : ‖v‖ ^ 2 - ⟪cfg.bearing pStar i, v⟫_ℝ ^ 2 = 0 :=
      (mul_eq_zero.mp hle).resolve_left (cfg.weight_pos i).ne'
    have hg : ‖cfg.bearing pStar i‖ = 1 := cfg.norm_bearing_of_ne (hne i)
    let c := ⟪cfg.bearing pStar i, v⟫_ℝ
    have hcomm : ⟪v, cfg.bearing pStar i⟫_ℝ = c := real_inner_comm _ _
    have hnorm_sub_sq : ‖v - c • cfg.bearing pStar i‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hg, hcomm]
      dsimp only [c]
      nlinarith [hdiff0]
    have hv_eq : v = c • cfg.bearing pStar i :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub_sq))
    have hc0 : c ≠ 0 := by
      intro hc0; rw [hc0, zero_smul] at hv_eq; exact hv0 hv_eq
    refine ⟨cfg.distTo pStar i * c⁻¹, ?_⟩
    rw [vadd_eq_add, ← sub_eq_iff_eq_add]
    calc
      cfg.pos i - pStar = cfg.disp pStar i := rfl
      _ = cfg.distTo pStar i • cfg.bearing pStar i := (cfg.distTo_smul_bearing pStar i).symm
      _ = cfg.distTo pStar i • (c⁻¹ • v) := by
          congr 1
          rw [hv_eq, inv_smul_smul₀ hc0]
      _ = (cfg.distTo pStar i * c⁻¹) • v := smul_smul _ _ _
  apply cfg.not_collinear
  let i₀ : Fin n := ⟨0, by have := cfg.three_le_n; omega⟩
  rw [collinear_iff_of_mem (p₀ := cfg.pos i₀) (Set.mem_range_self i₀)]
  refine ⟨v, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨rᵢ, hrᵢ⟩ := hall_eq i
  obtain ⟨r₀, hr₀⟩ := hall_eq i₀
  refine ⟨rᵢ - r₀, ?_⟩
  simp only [hrᵢ, hr₀, vadd_eq_add, sub_smul]
  abel

/-- Smallest eigenvalue of `M*` is strictly positive when `pStar` is distinct from all beacons. -/
theorem minEigenvalue_eqProjMatrix_pos [NeZero d] {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i) :
    0 < (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue :=
  (cfg.posDef_eqProjMatrix hne).minEigenvalue_pos

/-! ### Existence, Uniqueness, and Characterization of the Fermat–Weber Point (Lemma 1) -/

/-- Non-dominance subgradient condition (`\eqref{eq:equib_pt2}` in Lemma 1): at each beacon `k`,
the norm of the weighted sum of unit bearings from `p_k` to all other beacons exceeds `ω_k`. -/
def SubgradientCondition : Prop :=
  ∀ k : Fin n, cfg.weight k < ‖∑ i ∈ Finset.univ.erase k, cfg.weight i • cfg.bearing (cfg.pos k) i‖

theorem subgradientCondition_def :
    cfg.SubgradientCondition ↔
      ∀ k : Fin n,
        cfg.weight k < ‖∑ i ∈ Finset.univ.erase k, cfg.weight i • cfg.bearing (cfg.pos k) i‖ :=
  Iff.rfl

/-- Strict convexity of `cfg.cost` on `ℝ^d` follows from non-collinearity of the beacons and
positivity of the weights. -/
theorem strictConvexOn_cost : StrictConvexOn ℝ Set.univ cfg.cost := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hterm : ∀ i : Fin n,
      cfg.weight i * ‖(a • x + b • y) - cfg.pos i‖ ≤
        a * (cfg.weight i * ‖x - cfg.pos i‖) + b * (cfg.weight i * ‖y - cfg.pos i‖) := by
    intro i
    have hsplit : (a • x + b • y) - cfg.pos i = a • (x - cfg.pos i) + b • (y - cfg.pos i) := by
      calc
        (a • x + b • y) - cfg.pos i = (a • x + b • y) - (a + b) • cfg.pos i := by rw [hab, one_smul]
        _ = a • (x - cfg.pos i) + b • (y - cfg.pos i) := by
            rw [add_smul, smul_sub, smul_sub]; abel
    have htri : ‖(a • x + b • y) - cfg.pos i‖ ≤ a * ‖x - cfg.pos i‖ + b * ‖y - cfg.pos i‖ := by
      rw [hsplit]
      calc
        ‖a • (x - cfg.pos i) + b • (y - cfg.pos i)‖
            ≤ ‖a • (x - cfg.pos i)‖ + ‖b • (y - cfg.pos i)‖ := norm_add_le _ _
        _ = a * ‖x - cfg.pos i‖ + b * ‖y - cfg.pos i‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
    nlinarith [cfg.weight_pos i]
  have hsum_le : cfg.cost (a • x + b • y) ≤ a * cfg.cost x + b * cfg.cost y := by
    simp only [cost, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  refine lt_of_le_of_ne hsum_le ?_
  intro heq
  simp only [cost, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib] at heq
  have hall_eq : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      cfg.weight i * ‖(a • x + b • y) - cfg.pos i‖ =
        a * (cfg.weight i * ‖x - cfg.pos i‖) + b * (cfg.weight i * ‖y - cfg.pos i‖) :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hterm i)).mp heq
  have hcol : ∀ i : Fin n, ∃ r : ℝ, cfg.pos i = r • (y - x) +ᵥ x := by
    intro i
    have hi := hall_eq i (Finset.mem_univ i)
    have hsplit : (a • x + b • y) - cfg.pos i = a • (x - cfg.pos i) + b • (y - cfg.pos i) := by
      calc
        (a • x + b • y) - cfg.pos i = (a • x + b • y) - (a + b) • cfg.pos i := by rw [hab, one_smul]
        _ = a • (x - cfg.pos i) + b • (y - cfg.pos i) := by
            rw [add_smul, smul_sub, smul_sub]; abel
    have hnorm_eq : ‖a • (x - cfg.pos i) + b • (y - cfg.pos i)‖ =
        ‖a • (x - cfg.pos i)‖ + ‖b • (y - cfg.pos i)‖ := by
      have hw : cfg.weight i ≠ 0 := (cfg.weight_pos i).ne'
      have hmul : cfg.weight i * ‖a • (x - cfg.pos i) + b • (y - cfg.pos i)‖ =
          cfg.weight i * (‖a • (x - cfg.pos i)‖ + ‖b • (y - cfg.pos i)‖) := by
        rw [← hsplit, hi, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
          Real.norm_of_nonneg hb.le]
        ring
      exact mul_left_cancel₀ hw hmul
    by_cases hxi : x = cfg.pos i
    · refine ⟨0, ?_⟩; simp [hxi]
    · by_cases hyi : y = cfg.pos i
      · refine ⟨1, ?_⟩; simp [hyi]
      · have hray := norm_add_eq_iff_real.mp hnorm_eq
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
          smul_smul, smul_smul] at hray
        have hb_ne : b ≠ 0 := hb.ne'
        have ha_ne : a ≠ 0 := ha.ne'
        have hny_pos : 0 < ‖y - cfg.pos i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyi)
        have hnx_pos : 0 < ‖x - cfg.pos i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxi)
        let t := (a * ‖x - cfg.pos i‖) / (b * ‖y - cfg.pos i‖)
        have ht_pos : 0 < t := div_pos (mul_pos ha hnx_pos) (mul_pos hb hny_pos)
        have hrel : a • (x - cfg.pos i) = (t * b) • (y - cfg.pos i) := by
          have hc1 : b * ‖y - cfg.pos i‖ ≠ 0 := mul_ne_zero hb_ne hny_pos.ne'
          have hscale := congrArg (fun z ↦ (b * ‖y - cfg.pos i‖)⁻¹ • z) hray
          rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hc1, one_mul, smul_smul] at hscale
          have hcoeff : (b * ‖y - cfg.pos i‖)⁻¹ * (a * ‖x - cfg.pos i‖ * b) = t * b := by
            dsimp only [t]
            field_simp [hb_ne, hny_pos.ne']
          rw [hcoeff] at hscale
          exact hscale
        have hatb : a - t * b ≠ 0 := by
          intro h0
          have heq_ab : a = t * b := sub_eq_zero.mp h0
          rw [heq_ab] at hrel
          have htb : t * b ≠ 0 := mul_ne_zero ht_pos.ne' hb_ne
          have hxy' : x - cfg.pos i = y - cfg.pos i := smul_right_injective _ htb hrel
          exact hxy (sub_left_inj.mp hxy')
        refine ⟨(t * b) / (t * b - a), ?_⟩
        rw [vadd_eq_add, ← sub_eq_iff_eq_add]
        have h1 : (t * b - a) • (cfg.pos i - x) = (t * b) • (y - x) := by
          calc
            (t * b - a) • (cfg.pos i - x) = a • (x - cfg.pos i) - (t * b) • (x - cfg.pos i) := by
              rw [sub_smul, ← neg_sub x (cfg.pos i), smul_neg, smul_neg]; abel
            _ = (t * b) • (y - cfg.pos i) - (t * b) • (x - cfg.pos i) := by rw [hrel]
            _ = (t * b) • (y - x) := by rw [← smul_sub, sub_sub_sub_cancel_right]
        have htba : t * b - a ≠ 0 := neg_ne_zero.mp (by simpa [neg_sub] using hatb)
        calc
          cfg.pos i - x = (t * b - a)⁻¹ • ((t * b - a) • (cfg.pos i - x)) := by
            rw [inv_smul_smul₀ htba]
          _ = (t * b - a)⁻¹ • ((t * b) • (y - x)) := by rw [h1]
          _ = ((t * b) / (t * b - a)) • (y - x) := by
            rw [smul_smul, div_eq_inv_mul]
  apply cfg.not_collinear
  let i₀ : Fin n := ⟨0, by have := cfg.three_le_n; omega⟩
  rw [collinear_iff_of_mem (p₀ := cfg.pos i₀) (Set.mem_range_self i₀)]
  refine ⟨y - x, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨rᵢ, hrᵢ⟩ := hcol i
  obtain ⟨r₀, hr₀⟩ := hcol i₀
  refine ⟨rᵢ - r₀, ?_⟩
  simp only [hrᵢ, hr₀, vadd_eq_add, sub_smul]
  abel

/-- Continuity of `cfg.cost`. -/
theorem continuous_cost : Continuous cfg.cost := by
  unfold cost
  fun_prop

/-- Coercivity lower bound: `cfg.cost p ≥ (∑ i, ω_i) * ‖p‖ - ∑ i, ω_i * ‖p_i‖`. -/
theorem cost_ge_sum_weight_mul_norm_sub (p : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin n, cfg.weight i) * ‖p‖ - ∑ i : Fin n, cfg.weight i * ‖cfg.pos i‖ ≤ cfg.cost p := by
  have hterm : ∀ i : Fin n,
      cfg.weight i * ‖p‖ - cfg.weight i * ‖cfg.pos i‖ ≤ cfg.weight i * ‖p - cfg.pos i‖ := by
    intro i
    have htri : ‖p‖ - ‖cfg.pos i‖ ≤ ‖p - cfg.pos i‖ := norm_sub_norm_le p (cfg.pos i)
    nlinarith [cfg.weight_pos i]
  calc
    (∑ i : Fin n, cfg.weight i) * ‖p‖ - ∑ i : Fin n, cfg.weight i * ‖cfg.pos i‖
        = ∑ i : Fin n, (cfg.weight i * ‖p‖ - cfg.weight i * ‖cfg.pos i‖) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin n, cfg.weight i * ‖p - cfg.pos i‖ := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = cfg.cost p := rfl

/-- Fréchet derivative of the Euclidean norm at a nonzero vector `x`. -/
lemma hasFDerivAt_eucl_norm {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖)
      (innerSL ℝ ((‖x‖)⁻¹ • x)) x := by
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
      (2 • innerSL ℝ x) x := (hasFDerivAt_id x).norm_sq
  have hnx : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hsqrt := hsq.sqrt hnx
  have heq_fn : (fun y : EuclideanSpace ℝ (Fin d) ↦ √(‖y‖ ^ 2)) = fun y ↦ ‖y‖ := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [heq_fn, Real.sqrt_sq (norm_nonneg x)] at hsqrt
  convert hsqrt using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp [norm_ne_zero_iff.mpr hx]

/-- Fréchet derivative of `cfg.cost` at any point `p` distinct from all beacons. -/
theorem hasFDerivAt_cost_of_ne {p : EuclideanSpace ℝ (Fin d)} (hne : ∀ i, p ≠ cfg.pos i) :
    HasFDerivAt cfg.cost
      (∑ i : Fin n, (-cfg.weight i) • (innerSL ℝ (cfg.bearing p i))) p := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ cfg.weight i * ‖x - cfg.pos i‖)
        ((-cfg.weight i) • (innerSL ℝ (cfg.bearing p i))) p := by
    intro i _
    have hsub : HasFDerivAt (fun x ↦ x - cfg.pos i) (ContinuousLinearMap.id ℝ _) p :=
      (hasFDerivAt_id p).sub_const (cfg.pos i)
    have hnorm : HasFDerivAt (fun x ↦ ‖x - cfg.pos i‖)
        (innerSL ℝ ((‖p - cfg.pos i‖)⁻¹ • (p - cfg.pos i))) p := by
      simpa [Function.comp_def] using
        (hasFDerivAt_eucl_norm (sub_ne_zero.mpr (hne i))).comp p hsub
    have hsmul : HasFDerivAt (fun x ↦ cfg.weight i * ‖x - cfg.pos i‖)
        (cfg.weight i • innerSL ℝ ((‖p - cfg.pos i‖)⁻¹ • (p - cfg.pos i))) p :=
      hnorm.const_smul (cfg.weight i)
    convert hsmul using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left,
      smul_eq_mul, bearing_def, distTo_def, disp_def]
    have hnorm_symm : ‖cfg.pos i - p‖ = ‖p - cfg.pos i‖ := norm_sub_rev _ _
    have hneg : cfg.pos i - p = -(p - cfg.pos i) := (neg_sub p (cfg.pos i)).symm
    rw [hnorm_symm, hneg, inner_neg_left]
    ring
  have hsum := HasFDerivAt.sum hterm
  have hfn : (∑ i ∈ (Finset.univ : Finset (Fin n)),
      fun x : EuclideanSpace ℝ (Fin d) ↦ cfg.weight i * ‖x - cfg.pos i‖) = cfg.cost := by
    ext x; simp [cost]
  rwa [hfn] at hsum

/-- **Lemma 1** (, Plastria 2011): Under the non-dominance subgradient
condition `\eqref{eq:equib_pt2}`, there exists a unique global minimizer `p*` of `cfg.cost`,
distinct from all beacons, satisfying the first-order equilibrium condition `\eqref{eq:equib_pt1}`:
`∑ i, ω_i • g_i(p*) = 0`. -/
theorem existsUnique_fermatWeberPoint (hsub : cfg.SubgradientCondition) :
    ∃! pStar : EuclideanSpace ℝ (Fin d),
      IsMinOn cfg.cost Set.univ pStar ∧
      (∀ i, pStar ≠ cfg.pos i) ∧
      ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0 := by
  have : Nonempty (Fin n) := nonempty_fin cfg
  have hW_pos : 0 < ∑ i : Fin n, cfg.weight i :=
    Finset.sum_pos (fun i _ ↦ cfg.weight_pos i) Finset.univ_nonempty
  let C₀ := ∑ i : Fin n, cfg.weight i * ‖cfg.pos i‖
  let R₀ := (cfg.cost 0 + C₀ + 1) / (∑ i : Fin n, cfg.weight i)
  have hR₀_pos : 0 < R₀ := by
    have : 0 ≤ cfg.cost 0 := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (cfg.weight_pos i).le (norm_nonneg _)
    have : 0 ≤ C₀ := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (cfg.weight_pos i).le (norm_nonneg _)
    positivity
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀) :=
    isCompact_closedBall 0 R₀
  have hne_ball : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR₀_pos.le⟩
  obtain ⟨pStar, hpStar_ball, hpStar_min_ball⟩ :=
    hcomp.exists_isMinOn hne_ball cfg.continuous_cost.continuousOn
  have hpStar_min : IsMinOn cfg.cost Set.univ pStar := by
    intro x _
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀
    · exact hpStar_min_ball hx
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 R₀ :=
        Metric.mem_closedBall_self hR₀_pos.le
      have hp_le_0 : cfg.cost pStar ≤ cfg.cost 0 := hpStar_min_ball h0_mem
      have hW_mul : cfg.cost 0 + C₀ + 1 < (∑ i : Fin n, cfg.weight i) * ‖x‖ := by
        have := (div_lt_iff₀ hW_pos).mp hx
        linarith
      have hcx : (∑ i : Fin n, cfg.weight i) * ‖x‖ - C₀ ≤ cfg.cost x :=
        cfg.cost_ge_sum_weight_mul_norm_sub x
      calc
        cfg.cost pStar ≤ cfg.cost 0 := hp_le_0
        _ ≤ cfg.cost 0 + 1 := by linarith
        _ ≤ (∑ i : Fin n, cfg.weight i) * ‖x‖ - C₀ := by linarith [hW_mul]
        _ ≤ cfg.cost x := hcx
  have hpStar_ne : ∀ k : Fin n, pStar ≠ cfg.pos k := by
    intro k hk
    subst hk
    let u := ∑ i ∈ Finset.univ.erase k, cfg.weight i • cfg.bearing (cfg.pos k) i
    have hu_gt : cfg.weight k < ‖u‖ := hsub k
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu_gt
      linarith [cfg.weight_pos k]
    let d_dir : EuclideanSpace ℝ (Fin d) := (‖u‖)⁻¹ • u
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hd_norm : ‖d_dir‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_norm_pos,
        inv_mul_cancel₀ hu_norm_pos.ne']
    have hud : ⟪u, d_dir⟫_ℝ = ‖u‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hu_norm_pos.ne', one_mul]
    let g_other : ℝ → ℝ := fun t ↦ ∑ i ∈ Finset.univ.erase k,
      cfg.weight i * ‖(cfg.pos k + t • d_dir) - cfg.pos i‖
    have hdiff_other : HasDerivAt g_other (-⟪u, d_dir⟫_ℝ) 0 := by
      have hsum_deriv : HasDerivAt
          (∑ i ∈ Finset.univ.erase k,
            fun t : ℝ ↦ cfg.weight i * ‖(cfg.pos k + t • d_dir) - cfg.pos i‖)
          (∑ i ∈ Finset.univ.erase k,
            (-cfg.weight i) * ⟪cfg.bearing (cfg.pos k) i, d_dir⟫_ℝ) 0 := by
        refine HasDerivAt.sum fun i hi ↦ ?_
        have hne_ik : cfg.pos k ≠ cfg.pos i :=
          fun h ↦ (Finset.ne_of_mem_erase hi) (cfg.pos_injective h).symm
        have hline : HasDerivAt (fun t : ℝ ↦ cfg.pos k + t • d_dir - cfg.pos i) d_dir 0 := by
          have h1 : HasDerivAt (fun t : ℝ ↦ t • d_dir) ((1 : ℝ) • d_dir) 0 :=
            (hasDerivAt_id' (0 : ℝ)).smul_const d_dir
          simpa using (h1.const_add (cfg.pos k)).sub_const (cfg.pos i)
        have hnorm_at : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
            (innerSL ℝ ((‖cfg.pos k - cfg.pos i‖)⁻¹ • (cfg.pos k - cfg.pos i)))
            (cfg.pos k + (0 : ℝ) • d_dir - cfg.pos i) := by
          simpa using hasFDerivAt_eucl_norm (sub_ne_zero.mpr hne_ik)
        have hcomp : HasDerivAt (fun t : ℝ ↦ ‖(cfg.pos k + t • d_dir) - cfg.pos i‖)
            (innerSL ℝ ((‖cfg.pos k - cfg.pos i‖)⁻¹ • (cfg.pos k - cfg.pos i)) d_dir) 0 :=
          HasFDerivAt.comp_hasDerivAt 0 hnorm_at hline
        convert hcomp.const_mul (cfg.weight i) using 1
        simp only [innerSL_apply_apply, real_inner_smul_left,
          bearing_def, distTo_def, disp_def]
        have hnorm_symm : ‖cfg.pos i - cfg.pos k‖ = ‖cfg.pos k - cfg.pos i‖ := norm_sub_rev _ _
        have hneg : cfg.pos i - cfg.pos k = -(cfg.pos k - cfg.pos i) :=
          (neg_sub (cfg.pos k) (cfg.pos i)).symm
        rw [hnorm_symm, hneg, inner_neg_left]
        ring
      have hg_eq : (∑ i ∈ Finset.univ.erase k,
          fun t : ℝ ↦ cfg.weight i * ‖(cfg.pos k + t • d_dir) - cfg.pos i‖) = g_other := by
        ext t; simp [g_other]
      rw [hg_eq] at hsum_deriv
      convert hsum_deriv using 1
      dsimp only [u]
      rw [sum_inner, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]
      ring
    have hslope : HasDerivAt (fun t : ℝ ↦ g_other t + cfg.weight k * t)
        (cfg.weight k - ‖u‖) 0 := by
      have hid : HasDerivAt (fun t : ℝ ↦ cfg.weight k * t) (cfg.weight k * 1) 0 :=
        (hasDerivAt_id' (0 : ℝ)).const_mul (cfg.weight k)
      convert hdiff_other.add hid using 1
      rw [hud]; ring
    have hlt_zero : cfg.weight k - ‖u‖ < 0 := sub_neg.mpr hu_gt
    have hev_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        g_other t + cfg.weight k * t < g_other 0 + cfg.weight k * 0 := by
      have hnhds := (hasDerivAt_iff_tendsto_slope).mp hslope
      have hneg_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
          (t - 0)⁻¹ • ((g_other t + cfg.weight k * t) - (g_other 0 + cfg.weight k * 0)) < 0 :=
        (tendsto_order.1 hnhds).2 0 hlt_zero
      filter_upwards [nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ht.ne') hneg_ev,
        self_mem_nhdsWithin] with t ht_quot ht_pos
      rw [sub_zero, smul_eq_mul] at ht_quot
      have hnum : (g_other t + cfg.weight k * t) - (g_other 0 + cfg.weight k * 0) < 0 := by
        by_contra hge
        push Not at hge
        have : 0 ≤ t⁻¹ * ((g_other t + cfg.weight k * t) - (g_other 0 + cfg.weight k * 0)) :=
          mul_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)) hge
        linarith
      linarith
    have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))
    obtain ⟨t, ht_lt, ht_pos⟩ := (hev_lt.and self_mem_nhdsWithin).exists
    have hcost_t : cfg.cost (cfg.pos k + t • d_dir) = g_other t + cfg.weight k * t := by
      unfold cost
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hself_t : cfg.weight k * ‖(cfg.pos k + t • d_dir) - cfg.pos k‖ = cfg.weight k * t := by
        rw [add_sub_cancel_left, norm_smul, hd_norm, mul_one, Real.norm_of_nonneg (le_of_lt ht_pos)]
      rw [hself_t, add_comm]
    have hcost_0 : cfg.cost (cfg.pos k) = g_other 0 + cfg.weight k * 0 := by
      unfold cost
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp [g_other, add_comm]
    have hmin_le : cfg.cost (cfg.pos k) ≤ cfg.cost (cfg.pos k + t • d_dir) :=
      hpStar_min (Set.mem_univ _)
    linarith
  have hpStar_grad : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0 := by
    have hfderiv := cfg.hasFDerivAt_cost_of_ne hpStar_ne
    have h0 : (∑ i : Fin n, (-cfg.weight i) • (innerSL ℝ (cfg.bearing pStar i))) = 0 :=
      IsLocalMin.hasFDerivAt_eq_zero (hpStar_min.isLocalMin Filter.univ_mem) hfderiv
    have hvec : ∀ v : EuclideanSpace ℝ (Fin d),
        ⟪∑ i : Fin n, cfg.weight i • cfg.bearing pStar i, v⟫_ℝ = 0 := by
      intro v
      have hv0 := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v) h0
      simp only [sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, zero_apply] at hv0
      rw [sum_inner]
      have hneg_sum : -∑ i : Fin n, ⟪cfg.weight i • cfg.bearing pStar i, v⟫_ℝ = 0 := by
        rw [← Finset.sum_neg_distrib]
        convert hv0 using 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left]
        ring
      linarith
    exact ext_inner_right ℝ fun v ↦ by rw [hvec v, inner_zero_left]
  refine ⟨pStar, ⟨hpStar_min, hpStar_ne, hpStar_grad⟩, ?_⟩
  rintro q ⟨hq_min, _, _⟩
  by_contra hne_pq
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hstrict := cfg.strictConvexOn_cost.2 (Set.mem_univ pStar) (Set.mem_univ q) (Ne.symm hne_pq)
    hhalf_pos hhalf_pos (by norm_num)
  have hp_le_q : cfg.cost pStar ≤ cfg.cost q := hpStar_min (Set.mem_univ q)
  have hq_le_p : cfg.cost q ≤ cfg.cost pStar := hq_min (Set.mem_univ pStar)
  have hp_le_mid : cfg.cost pStar ≤ cfg.cost ((1 / 2 : ℝ) • pStar + (1 / 2 : ℝ) • q) :=
    hpStar_min (Set.mem_univ _)
  rw [smul_eq_mul, smul_eq_mul] at hstrict
  linarith

/-- The unique Fermat–Weber point `p*` of a configuration satisfying `SubgradientCondition`. -/
noncomputable def fermatWeberPoint (hsub : cfg.SubgradientCondition) :
    EuclideanSpace ℝ (Fin d) :=
  (cfg.existsUnique_fermatWeberPoint hsub).choose

theorem fermatWeberPoint_isMinOn (hsub : cfg.SubgradientCondition) :
    IsMinOn cfg.cost Set.univ (cfg.fermatWeberPoint hsub) :=
  (cfg.existsUnique_fermatWeberPoint hsub).choose_spec.1.1

theorem fermatWeberPoint_ne_pos (hsub : cfg.SubgradientCondition) (i : Fin n) :
    cfg.fermatWeberPoint hsub ≠ cfg.pos i :=
  (cfg.existsUnique_fermatWeberPoint hsub).choose_spec.1.2.1 i

theorem sum_weight_smul_bearing_eq_zero (hsub : cfg.SubgradientCondition) :
    ∑ i : Fin n, cfg.weight i • cfg.bearing (cfg.fermatWeberPoint hsub) i = 0 :=
  (cfg.existsUnique_fermatWeberPoint hsub).choose_spec.1.2.2

theorem eq_fermatWeberPoint_of_isMinOn (hsub : cfg.SubgradientCondition)
    {q : EuclideanSpace ℝ (Fin d)} (hq : IsMinOn cfg.cost Set.univ q) :
    q = cfg.fermatWeberPoint hsub := by
  by_contra hne
  have hstrict := cfg.strictConvexOn_cost.2 (Set.mem_univ q)
    (Set.mem_univ (cfg.fermatWeberPoint hsub)) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 : cfg.cost q ≤ cfg.cost (cfg.fermatWeberPoint hsub) := hq (Set.mem_univ _)
  have h2 : cfg.cost (cfg.fermatWeberPoint hsub) ≤ cfg.cost q :=
    cfg.fermatWeberPoint_isMinOn hsub (Set.mem_univ _)
  have h3 : cfg.cost q ≤ cfg.cost ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • cfg.fermatWeberPoint hsub) :=
    hq (Set.mem_univ _)
  rw [smul_eq_mul, smul_eq_mul] at hstrict
  linarith

/-- Convex-combination characterization of `p*` (`lines 200-202`):
`p* = (∑ i, ω_i / d_i*)⁻¹ • ∑ i, (ω_i / d_i*) • p_i`. -/
theorem fermatWeberPoint_eq_convexComb (hsub : cfg.SubgradientCondition) :
    let pStar := cfg.fermatWeberPoint hsub
    pStar = (∑ i : Fin n, cfg.weight i / cfg.distTo pStar i)⁻¹ •
      ∑ i : Fin n, (cfg.weight i / cfg.distTo pStar i) • cfg.pos i := by
  intro pStar
  have : Nonempty (Fin n) := nonempty_fin cfg
  have hgrad := cfg.sum_weight_smul_bearing_eq_zero hsub
  have hd_pos : ∀ i : Fin n, 0 < cfg.distTo pStar i :=
    fun i ↦ cfg.distTo_pos_iff.mpr (cfg.fermatWeberPoint_ne_pos hsub i)
  have hS_pos : 0 < ∑ i : Fin n, cfg.weight i / cfg.distTo pStar i :=
    Finset.sum_pos (fun i _ ↦ div_pos (cfg.weight_pos i) (hd_pos i)) Finset.univ_nonempty
  have hsum_eq : ∑ i : Fin n, (cfg.weight i / cfg.distTo pStar i) • (cfg.pos i - pStar) = 0 := by
    convert hgrad using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bearing_def, distTo_def, disp_def, smul_smul, div_eq_mul_inv]
  have hsplit : ∑ i : Fin n, (cfg.weight i / cfg.distTo pStar i) • cfg.pos i -
      (∑ i : Fin n, cfg.weight i / cfg.distTo pStar i) • pStar = 0 := by
    calc
      ∑ i : Fin n, (cfg.weight i / cfg.distTo pStar i) • cfg.pos i -
          (∑ i : Fin n, cfg.weight i / cfg.distTo pStar i) • pStar
          = ∑ i : Fin n, ((cfg.weight i / cfg.distTo pStar i) • cfg.pos i -
              (cfg.weight i / cfg.distTo pStar i) • pStar) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      _ = ∑ i : Fin n, (cfg.weight i / cfg.distTo pStar i) • (cfg.pos i - pStar) := by
            refine Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
      _ = 0 := hsum_eq
  have hmul : (∑ i : Fin n, cfg.weight i / cfg.distTo pStar i) • pStar =
      ∑ i : Fin n, (cfg.weight i / cfg.distTo pStar i) • cfg.pos i := (sub_eq_zero.mp hsplit).symm
  rw [← hmul, inv_smul_smul₀ hS_pos.ne']

/-- The Fermat–Weber point `p*` always lies in the convex hull of the beacons (`line 202`). -/
theorem fermatWeberPoint_mem_convexHull (hsub : cfg.SubgradientCondition) :
    cfg.fermatWeberPoint hsub ∈ convexHull ℝ (Set.range cfg.pos) := by
  let pStar := cfg.fermatWeberPoint hsub
  have : Nonempty (Fin n) := nonempty_fin cfg
  have hd_pos : ∀ i : Fin n, 0 < cfg.distTo pStar i :=
    fun i ↦ cfg.distTo_pos_iff.mpr (cfg.fermatWeberPoint_ne_pos hsub i)
  let S := ∑ i : Fin n, cfg.weight i / cfg.distTo pStar i
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i _ ↦ div_pos (cfg.weight_pos i) (hd_pos i)) Finset.univ_nonempty
  let α : Fin n → ℝ := fun i ↦ (cfg.weight i / cfg.distTo pStar i) / S
  refine mem_convexHull_of_exists_fintype α cfg.pos
    (fun i ↦ div_nonneg (div_nonneg (cfg.weight_pos i).le (hd_pos i).le) hS_pos.le)
    ?_ (fun i ↦ Set.mem_range_self i) ?_
  · dsimp only [α, S]
    rw [← Finset.sum_div, div_self hS_pos.ne']
  · dsimp only [α, S]
    have hcomb := cfg.fermatWeberPoint_eq_convexComb hsub
    dsimp only at hcomb
    rw [hcomb, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, div_eq_inv_mul, mul_comm]

/-- Any point `p*` satisfying the first-order equilibrium condition `∑ i, ω_i • g_i(p*) = 0` is a
global minimizer of `cfg.cost`. -/
theorem isMinOn_of_sum_bearing_eq_zero {pStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0) :
    IsMinOn cfg.cost Set.univ pStar := by
  intro x _
  have hcost_star :
      cfg.cost pStar = ∑ i : Fin n, cfg.weight i * ⟪cfg.pos i - pStar, cfg.bearing pStar i⟫_ℝ := by
    rw [cost_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    by_cases hp : pStar = cfg.pos i
    · subst hp; simp
    · have hg : ‖cfg.bearing pStar i‖ = 1 := cfg.norm_bearing_of_ne hp
      have hdz : cfg.distTo pStar i • cfg.bearing pStar i = cfg.pos i - pStar :=
        cfg.distTo_smul_bearing pStar i
      calc
        ‖pStar - cfg.pos i‖ = cfg.distTo pStar i := by rw [distTo_def, norm_sub_rev]
        _ = cfg.distTo pStar i * ⟪cfg.bearing pStar i, cfg.bearing pStar i⟫_ℝ := by
            rw [real_inner_self_eq_norm_sq, hg, one_pow, mul_one]
        _ = ⟪cfg.distTo pStar i • cfg.bearing pStar i, cfg.bearing pStar i⟫_ℝ :=
            (real_inner_smul_left _ _ _).symm
        _ = ⟪cfg.pos i - pStar, cfg.bearing pStar i⟫_ℝ := by rw [hdz]
  have hzero : ∑ i : Fin n, cfg.weight i * ⟪x - pStar, cfg.bearing pStar i⟫_ℝ = 0 := by
    have h1 : ⟪x - pStar, ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i⟫_ℝ = 0 := by
      rw [heq, inner_zero_right]
    rw [inner_sum] at h1
    simpa only [real_inner_smul_right] using h1
  have hcost_shift :
      cfg.cost pStar = ∑ i : Fin n, cfg.weight i * ⟪cfg.pos i - x, cfg.bearing pStar i⟫_ℝ := by
    have hdiff : ∀ i : Fin n,
        cfg.weight i * ⟪cfg.pos i - pStar, cfg.bearing pStar i⟫_ℝ -
          cfg.weight i * ⟪x - pStar, cfg.bearing pStar i⟫_ℝ =
        cfg.weight i * ⟪cfg.pos i - x, cfg.bearing pStar i⟫_ℝ := by
      intro i
      rw [← mul_sub, ← inner_sub_left]
      have hsub : (cfg.pos i - pStar) - (x - pStar) = cfg.pos i - x := by abel
      rw [hsub]
    calc
      cfg.cost pStar = (∑ i : Fin n, cfg.weight i * ⟪cfg.pos i - pStar, cfg.bearing pStar i⟫_ℝ) -
          ∑ i : Fin n, cfg.weight i * ⟪x - pStar, cfg.bearing pStar i⟫_ℝ := by
        rw [hcost_star, hzero, sub_zero]
      _ = ∑ i : Fin n, (cfg.weight i * ⟪cfg.pos i - pStar, cfg.bearing pStar i⟫_ℝ -
            cfg.weight i * ⟪x - pStar, cfg.bearing pStar i⟫_ℝ) :=
          (Finset.sum_sub_distrib _ _).symm
      _ = ∑ i : Fin n, cfg.weight i * ⟪cfg.pos i - x, cfg.bearing pStar i⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ hdiff i
  change cfg.cost pStar ≤ cfg.cost x
  rw [hcost_shift, cost_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (cfg.weight_pos i).le
  have hcs := real_inner_le_norm (cfg.pos i - x) (cfg.bearing pStar i)
  have hnorm_symm : ‖cfg.pos i - x‖ = ‖x - cfg.pos i‖ := norm_sub_rev _ _
  have hb := mul_le_of_le_one_right (norm_nonneg (cfg.pos i - x)) (cfg.norm_bearing_le_one pStar i)
  linarith

/-- Converse of Lemma 1: if `p*` is distinct from all beacons and satisfies
`∑ i, ω_i • g_i(p*) = 0`, then `cfg.SubgradientCondition` holds. -/
theorem subgradientCondition_of_ne_of_eq {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0) :
    cfg.SubgradientCondition := by
  have hmin : IsMinOn cfg.cost Set.univ pStar := cfg.isMinOn_of_sum_bearing_eq_zero heq
  intro k
  let u := ∑ i ∈ Finset.univ.erase k, cfg.weight i • cfg.bearing (cfg.pos k) i
  let v := pStar - cfg.pos k
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (hne k)
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let pMid : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • cfg.pos k + (1 / 2 : ℝ) • pStar
  have hstrict := cfg.strictConvexOn_cost.2 (Set.mem_univ (cfg.pos k)) (Set.mem_univ pStar)
    (hne k).symm (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hpStar_le_mid : cfg.cost pStar ≤ cfg.cost pMid := hmin (Set.mem_univ pMid)
  dsimp only [pMid] at hpStar_le_mid
  rw [smul_eq_mul, smul_eq_mul] at hstrict
  have hgap_neg : cfg.cost pStar - cfg.cost (cfg.pos k) < 0 := by linarith
  let g_other : ℝ → ℝ := fun t ↦ ∑ i ∈ Finset.univ.erase k,
    cfg.weight i * ‖(cfg.pos k + t • v) - cfg.pos i‖
  have hdiff_other : HasDerivAt g_other (-⟪u, v⟫_ℝ) 0 := by
    have hsum_deriv : HasDerivAt
        (∑ i ∈ Finset.univ.erase k,
          fun t : ℝ ↦ cfg.weight i * ‖(cfg.pos k + t • v) - cfg.pos i‖)
        (∑ i ∈ Finset.univ.erase k,
          (-cfg.weight i) * ⟪cfg.bearing (cfg.pos k) i, v⟫_ℝ) 0 := by
      refine HasDerivAt.sum fun i hi ↦ ?_
      have hne_ik : cfg.pos k ≠ cfg.pos i :=
        fun h ↦ (Finset.ne_of_mem_erase hi) (cfg.pos_injective h).symm
      have hline : HasDerivAt (fun t : ℝ ↦ cfg.pos k + t • v - cfg.pos i) v 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ) • v) 0 :=
          (hasDerivAt_id' (0 : ℝ)).smul_const v
        simpa using (h1.const_add (cfg.pos k)).sub_const (cfg.pos i)
      have hnorm_at : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
          (innerSL ℝ ((‖cfg.pos k - cfg.pos i‖)⁻¹ • (cfg.pos k - cfg.pos i)))
          (cfg.pos k + (0 : ℝ) • v - cfg.pos i) := by
        simpa using hasFDerivAt_eucl_norm (sub_ne_zero.mpr hne_ik)
      have hcomp : HasDerivAt (fun t : ℝ ↦ ‖(cfg.pos k + t • v) - cfg.pos i‖)
          (innerSL ℝ ((‖cfg.pos k - cfg.pos i‖)⁻¹ • (cfg.pos k - cfg.pos i)) v) 0 :=
        HasFDerivAt.comp_hasDerivAt 0 hnorm_at hline
      convert hcomp.const_mul (cfg.weight i) using 1
      simp only [innerSL_apply_apply, real_inner_smul_left, bearing_def, distTo_def, disp_def]
      have hnorm_symm : ‖cfg.pos i - cfg.pos k‖ = ‖cfg.pos k - cfg.pos i‖ := norm_sub_rev _ _
      have hneg : cfg.pos i - cfg.pos k = -(cfg.pos k - cfg.pos i) :=
        (neg_sub (cfg.pos k) (cfg.pos i)).symm
      rw [hnorm_symm, hneg, inner_neg_left]
      ring
    have hg_eq : (∑ i ∈ Finset.univ.erase k,
        fun t : ℝ ↦ cfg.weight i * ‖(cfg.pos k + t • v) - cfg.pos i‖) = g_other := by
      ext t; simp [g_other]
    rw [hg_eq] at hsum_deriv
    convert hsum_deriv using 1
    dsimp only [u]
    rw [sum_inner, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]
    ring
  let φ : ℝ → ℝ := fun t ↦ g_other t + cfg.weight k * ‖v‖ * t
  have hφ_deriv : HasDerivAt φ (cfg.weight k * ‖v‖ - ⟪u, v⟫_ℝ) 0 := by
    have hid : HasDerivAt (fun t : ℝ ↦ cfg.weight k * ‖v‖ * t) (cfg.weight k * ‖v‖ * 1) 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_mul (cfg.weight k * ‖v‖)
    convert hdiff_other.add hid using 1
    ring
  have hφ0 : φ 0 = cfg.cost (cfg.pos k) := by
    unfold cost
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp [φ, g_other, add_comm]
  have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (t - 0)⁻¹ • (φ t - φ 0) ≤ cfg.cost pStar - cfg.cost (cfg.pos k) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hpt_eq : cfg.pos k + t • v = (1 - t) • cfg.pos k + t • pStar := by
      dsimp only [v]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hconv := cfg.strictConvexOn_cost.convexOn.2 (Set.mem_univ (cfg.pos k)) (Set.mem_univ pStar)
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hcost_t : φ t = cfg.cost (cfg.pos k + t • v) := by
      unfold cost
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hself_t : cfg.weight k * ‖(cfg.pos k + t • v) - cfg.pos k‖ =
          cfg.weight k * ‖v‖ * t := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
        ring
      dsimp only [φ]
      rw [hself_t, add_comm]
    rw [smul_eq_mul, smul_eq_mul, ← hpt_eq, ← hcost_t] at hconv
    have hnum : φ t - φ 0 ≤ t * (cfg.cost pStar - cfg.cost (cfg.pos k)) := by linarith
    rw [sub_zero, smul_eq_mul]
    calc
      t⁻¹ * (φ t - φ 0) ≤ t⁻¹ * (t * (cfg.cost pStar - cfg.cost (cfg.pos k))) :=
        mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr ht.1.le)
      _ = cfg.cost pStar - cfg.cost (cfg.pos k) := by
        rw [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul]
  have hslope_lim : Tendsto (fun t : ℝ ↦ (t - 0)⁻¹ • (φ t - φ 0)) (𝓝[>] (0 : ℝ))
      (𝓝 (cfg.weight k * ‖v‖ - ⟪u, v⟫_ℝ)) :=
    ((hasDerivAt_iff_tendsto_slope).mp hφ_deriv).mono_left
      (nhdsWithin_mono 0 fun _ (ht : _ ∈ Set.Ioi (0 : ℝ)) ↦ ht.ne')
  have hderiv_le : cfg.weight k * ‖v‖ - ⟪u, v⟫_ℝ ≤ cfg.cost pStar - cfg.cost (cfg.pos k) :=
    le_of_tendsto hslope_lim hslope_le
  have hlt_inner : cfg.weight k * ‖v‖ < ⟪u, v⟫_ℝ := by linarith
  have hcs : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
  exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hlt_inner hcs) hv_norm.le

/-- Any point `p*` distinct from all beacons with `∑ i, ω_i • g_i(p*) = 0` equals the canonical
Fermat–Weber point `cfg.fermatWeberPoint (cfg.subgradientCondition_of_ne_of_eq hne heq)`. -/
theorem eq_fermatWeberPoint_of_ne_of_eq {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0) :
    pStar = cfg.fermatWeberPoint (cfg.subgradientCondition_of_ne_of_eq hne heq) :=
  cfg.eq_fermatWeberPoint_of_isMinOn (cfg.subgradientCondition_of_ne_of_eq hne heq)
    (cfg.isMinOn_of_sum_bearing_eq_zero heq)

/-! ### Equilibrium Distances and Collision-Free Safe Ball `B_R` (Remark 1) -/

/-- Minimum distance `min_i d_i*` from `p*` to the beacons. -/
noncomputable def minEqDist (pStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ (cfg.distTo pStar)

theorem minEqDist_def (pStar : EuclideanSpace ℝ (Fin d)) :
    cfg.minEqDist pStar =
      Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩
        (cfg.distTo pStar) := rfl

/-- Maximum distance `max_i d_i*` from `p*` to the beacons. -/
noncomputable def maxEqDist (pStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩ (cfg.distTo pStar)

theorem maxEqDist_def (pStar : EuclideanSpace ℝ (Fin d)) :
    cfg.maxEqDist pStar =
      Finset.univ.sup' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩
        (cfg.distTo pStar) := rfl

theorem minEqDist_le (pStar : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    cfg.minEqDist pStar ≤ cfg.distTo pStar i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem le_maxEqDist (pStar : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    cfg.distTo pStar i ≤ cfg.maxEqDist pStar :=
  Finset.le_sup' _ (Finset.mem_univ i)

theorem minEqDist_pos {pStar : EuclideanSpace ℝ (Fin d)} (hne : ∀ i, pStar ≠ cfg.pos i) :
    0 < cfg.minEqDist pStar := by
  rw [minEqDist_def]
  exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ cfg.distTo_pos_iff.mpr (hne i)

theorem minEqDist_le_maxEqDist (pStar : EuclideanSpace ℝ (Fin d)) :
    cfg.minEqDist pStar ≤ cfg.maxEqDist pStar :=
  let i₀ : Fin n := ⟨0, by have := cfg.three_le_n; omega⟩
  (cfg.minEqDist_le pStar i₀).trans (cfg.le_maxEqDist pStar i₀)

/-- Safe radius `R = min_i d_i* - ε` from Remark 1. -/
noncomputable def safeRadius (pStar : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℝ :=
  cfg.minEqDist pStar - ε

theorem safeRadius_def (pStar : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    cfg.safeRadius pStar ε = cfg.minEqDist pStar - ε := rfl

/-- Open safe ball `B_R = { p | ‖p - p*‖ < R }` from Remark 1. -/
noncomputable def safeBall (pStar : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.ball pStar (cfg.safeRadius pStar ε)

theorem safeBall_def (pStar : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    cfg.safeBall pStar ε = Metric.ball pStar (cfg.safeRadius pStar ε) := rfl

theorem safeRadius_pos {pStar : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hε : ε < cfg.minEqDist pStar) : 0 < cfg.safeRadius pStar ε :=
  sub_pos.mpr hε

theorem safeRadius_lt_minEqDist {pStar : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 < ε) :
    cfg.safeRadius pStar ε < cfg.minEqDist pStar :=
  sub_lt_self _ hε

/-- Any point in `B_R` is at distance strictly greater than `ε` from every beacon (`Remark 1`). -/
theorem lt_distTo_of_mem_safeBall {pStar p : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hp : p ∈ cfg.safeBall pStar ε) (i : Fin n) : ε < cfg.distTo p i := by
  rw [safeBall_def, Metric.mem_ball, dist_eq_norm, safeRadius_def] at hp
  have htri : cfg.distTo pStar i ≤ cfg.distTo p i + ‖p - pStar‖ := by
    simpa [distTo] using norm_sub_le_norm_sub_add_norm_sub (cfg.pos i) p pStar
  have hmin := cfg.minEqDist_le pStar i
  linarith

/-- Any point in `B_R` is distinct from all beacons whenever `0 ≤ ε`. -/
theorem ne_pos_of_mem_safeBall {pStar p : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 ≤ ε)
    (hp : p ∈ cfg.safeBall pStar ε) (i : Fin n) : p ≠ cfg.pos i :=
  cfg.distTo_pos_iff.mp (hε.trans_lt (cfg.lt_distTo_of_mem_safeBall hp i))

end BeaconConfig

end ConfigAndBearings

end Papers.arxiv_2410_18470
