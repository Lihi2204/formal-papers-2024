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

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import Papers.arxiv_2410_18470.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Geometric Bounds, Hessian Strong Convexity, and Lyapunov Calculus

This module formalizes all geometric inequalities, Hessian strong convexity, safe-region
properties, and Lyapunov derivative identities from Section 3 of Le-Phan, Nguyen, Ahn, and Trinh
(`arXiv:2410.18470v1`):

1. **Bearing Lyapunov potentials (`bearingLyap`, `eqBearingLyap`, Lemma 2)**:
   `V₀(p) = zᵀ W̄ (g - g*) = ∑ i, ω_i * d_i(p) * (1 - ⟪g_i(p), g_i*⟫) ≥ 0` and
   `z*ᵀ W̄ (g - g*) = ∑ i, ω_i * d_i* * (⟪g_i*, g_i(p)⟫ - 1) ≤ 0`, with equality iff `p = p*`.
2. **Distance triangle bounds (Lemma 3)**:
   `d_i(p) ≤ ‖p - p*‖ + max_j d_j*`, `d_i(p) ≥ ‖p - p*‖ - max_j d_j*`, and
   `d_i(p) ≥ min_j d_j* - ‖p - p*‖`.
3. **Quadratic lower and upper bounds on `V₀` (Corollary 1 & Corollary 2)** and quadratic
   sublevel-set radius inversion (`quadBoundRoot`).
4. **Hessian positive definiteness and strong convexity on `B_R` (Lemma 4)**:
   `H(p) = ∑ i, (ω_i / d_i(p)) • P_{g_i(p)}` is positive definite on `B_R` with uniform
   eigenvalue lower bound `m > 0`, and `cfg.cost` is `m`-strongly convex on `B_R`.
5. **Acute-angle region and half-space polytope (Lemma 5 & Remark 3)**:
   `⟪g_i(p), g_i*⟫ > 0` on `B_R`, and `C = {p | ∀ i, 0 ≤ ⟪g_i(p), g_i*⟫} = ⋂ i, H_i` is convex
   and contains `B_R`.
6. **Lyapunov time-derivative identities (`hasDerivAt_bearingLyap`, `hasDerivAt_half_norm_sq`)**
   and bearing continuity away from beacons (`continuousAt_bearing_of_ne`,
   `continuousOn_sum_bearing_of_ne`).

## Main declarations

- `Papers.arxiv_2410_18470.BeaconConfig.bearingLyap`
- `Papers.arxiv_2410_18470.BeaconConfig.eqBearingLyap`
- `Papers.arxiv_2410_18470.BeaconConfig.bearingLyap_nonneg`
- `Papers.arxiv_2410_18470.BeaconConfig.bearingLyap_eq_zero_iff`
- `Papers.arxiv_2410_18470.BeaconConfig.eqBearingLyap_nonpos`
- `Papers.arxiv_2410_18470.BeaconConfig.cor1a_bearingLyap_ge`
- `Papers.arxiv_2410_18470.BeaconConfig.hessianMatrix`
- `Papers.arxiv_2410_18470.BeaconConfig.strongConvexOn_cost_safeBall`
- `Papers.arxiv_2410_18470.BeaconConfig.not_printed_eq18_strongConvexity`
- `Papers.arxiv_2410_18470.BeaconConfig.inner_bearing_eqBearing_pos_of_mem_safeBall`
- `Papers.arxiv_2410_18470.BeaconConfig.bearingCone`
- `Papers.arxiv_2410_18470.BeaconConfig.co2_bearingLyap_le`
- `Papers.arxiv_2410_18470.BeaconConfig.hasDerivAt_bearingLyap`
- `Papers.arxiv_2410_18470.BeaconConfig.continuousAt_bearing_of_ne`
- `Papers.arxiv_2410_18470.BeaconConfig.continuousOn_sum_bearing_of_ne`

## Source correspondence

- `autosam.tex`:
  - Lemma 2 (, `lines 252-261`): `BeaconConfig.bearingLyap_nonneg`,
    `BeaconConfig.bearingLyap_eq_zero_iff`, `BeaconConfig.eqBearingLyap_nonpos`,
    `BeaconConfig.eqBearingLyap_eq_zero_iff`.
  - Lemma 3 (, `lines 273-282`):
    `BeaconConfig.distTo_le_norm_sub_add_maxEqDist`,
    `BeaconConfig.norm_sub_sub_maxEqDist_le_distTo`,
    `BeaconConfig.minEqDist_sub_norm_le_distTo`.
  - Corollary 1 (, `lines 287-294`): `BeaconConfig.cor1a_bearingLyap_ge`,
    `BeaconConfig.norm_sub_le_quadBoundRoot`.
  - Lemma 4 (, `lines 351-361`): `BeaconConfig.hessianMatrix`,
    `BeaconConfig.posDef_hessianMatrix_of_ne`,
    `BeaconConfig.exists_pos_minEigenvalue_hessianMatrix`,
    `BeaconConfig.strongConvexOn_cost_safeBall`, `BeaconConfig.cost_sub_cost_ge_of_mem_safeBall`,
    `BeaconConfig.not_printed_eq18_strongConvexity`.
  - Lemma 5 (, `lines 406-409`):
    `BeaconConfig.inner_bearing_eqBearing_pos_of_mem_safeBall`.
  - Remark 3 (`lines 432-440`, ): `BeaconConfig.bearingCone`,
    `BeaconConfig.bearingHalfSpace`, `BeaconConfig.bearingCone_eq_iInter_halfSpace`,
    `BeaconConfig.convex_bearingCone`, `BeaconConfig.safeBall_subset_bearingCone`.
  - Corollary 2 (, `lines 442-447`): `BeaconConfig.co2_bearingLyap_le`.

## Formalization Notes

- In Lemma 4 (`autosam.tex:357`, Eq. `(18)`), the strong convexity inequality is printed with
  the gradient evaluated at `p` rather than `q`; `BeaconConfig.cost_sub_cost_ge_of_mem_safeBall`
  states the true inequality with the gradient evaluated at `q` (matching Eq. `(20)` on line
  379), and `BeaconConfig.not_printed_eq18_strongConvexity` refutes the printed Eq. `(18)`.
-/

@[expose] public section

open Filter Finset Matrix Metric Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2410_18470

namespace BeaconConfig

variable {d n : ℕ} (cfg : BeaconConfig d n)

/-! ### Bearing Lyapunov Potentials `V₀(p)` and `z*ᵀ W̄ (g - g*)` (Lemma 2) -/

/-- The bearing Lyapunov potential `V₀(p) = zᵀ W̄ (g - g*) = ∑ i, ω_i d_i (1 - ⟪g_i, g_i*⟫)`. -/
noncomputable def bearingLyap (pStar p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, cfg.weight i * cfg.distTo p i * (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ)

theorem bearingLyap_def (pStar p : EuclideanSpace ℝ (Fin d)) :
    cfg.bearingLyap pStar p =
      ∑ i : Fin n, cfg.weight i * cfg.distTo p i * (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ) :=
  rfl

/-- The dual quadratic bearing form `z*ᵀ W̄ (g - g*) = ∑ i, ω_i d_i* (⟪g_i*, g_i⟫ - 1)`. -/
noncomputable def eqBearingLyap (pStar p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, cfg.weight i * cfg.distTo pStar i * (⟪cfg.bearing pStar i, cfg.bearing p i⟫_ℝ - 1)

theorem eqBearingLyap_def (pStar p : EuclideanSpace ℝ (Fin d)) :
    cfg.eqBearingLyap pStar p =
      ∑ i : Fin n,
        cfg.weight i * cfg.distTo pStar i * (⟪cfg.bearing pStar i, cfg.bearing p i⟫_ℝ - 1) :=
  rfl

@[simp]
theorem bearingLyap_self (pStar : EuclideanSpace ℝ (Fin d)) (hne : ∀ i, pStar ≠ cfg.pos i) :
    cfg.bearingLyap pStar pStar = 0 := by
  rw [bearingLyap_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hg : ‖cfg.bearing pStar i‖ = 1 := cfg.norm_bearing_of_ne (hne i)
  have h1 : ⟪cfg.bearing pStar i, cfg.bearing pStar i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hg, one_pow]
  rw [h1, sub_self, mul_zero]

@[simp]
theorem eqBearingLyap_self (pStar : EuclideanSpace ℝ (Fin d)) (hne : ∀ i, pStar ≠ cfg.pos i) :
    cfg.eqBearingLyap pStar pStar = 0 := by
  rw [eqBearingLyap_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hg : ‖cfg.bearing pStar i‖ = 1 := cfg.norm_bearing_of_ne (hne i)
  have h1 : ⟪cfg.bearing pStar i, cfg.bearing pStar i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hg, one_pow]
  rw [h1, sub_self, mul_zero]

/-- Smooth norm-linear expansion `V₀(p) = ∑ i, ω_i (‖p_i - p‖ - ⟪p_i - p, g_i*⟫)`, valid at every
point `p ∈ ℝ^d` including beacon locations. -/
theorem bearingLyap_eq_sum_norm_sub_inner (pStar p : EuclideanSpace ℝ (Fin d)) :
    cfg.bearingLyap pStar p =
      ∑ i : Fin n, cfg.weight i * (‖cfg.pos i - p‖ - ⟪cfg.pos i - p, cfg.bearing pStar i⟫_ℝ) := by
  rw [bearingLyap_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdz : cfg.distTo p i • cfg.bearing p i = cfg.pos i - p := cfg.distTo_smul_bearing p i
  have hinner : cfg.distTo p i * ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ =
      ⟪cfg.pos i - p, cfg.bearing pStar i⟫_ℝ := by
    rw [← real_inner_smul_left, hdz]
  rw [mul_sub, mul_one, mul_assoc, hinner, distTo_def]
  ring

/-- Difference identity `V₀(p) - z*ᵀ W̄ (g - g*) = -⟪p - p*, ∑ i, ω_i g_i(p)⟫` when
`∑ i, ω_i g_i* = 0` (`autosam.tex`, lines 318-319). -/
theorem bearingLyap_sub_eqBearingLyap {pStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    (p : EuclideanSpace ℝ (Fin d)) :
    cfg.bearingLyap pStar p - cfg.eqBearingLyap pStar p =
      -⟪p - pStar, ∑ i : Fin n, cfg.weight i • cfg.bearing p i⟫_ℝ := by
  rw [bearingLyap_def, eqBearingLyap_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin n,
      cfg.weight i * cfg.distTo p i * (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ) -
        cfg.weight i * cfg.distTo pStar i * (⟪cfg.bearing pStar i, cfg.bearing p i⟫_ℝ - 1) =
        cfg.weight i * ⟪cfg.pos i - p, cfg.bearing p i⟫_ℝ -
          cfg.weight i * ⟪cfg.pos i - p, cfg.bearing pStar i⟫_ℝ -
          cfg.weight i * ⟪cfg.pos i - pStar, cfg.bearing p i⟫_ℝ +
          cfg.weight i * ⟪cfg.pos i - pStar, cfg.bearing pStar i⟫_ℝ := by
    intro i
    have h1 : cfg.distTo p i * 1 = ⟪cfg.pos i - p, cfg.bearing p i⟫_ℝ := by
      by_cases hp : p = cfg.pos i
      · subst hp; rw [distTo_def, sub_self, norm_zero, zero_mul, inner_zero_left]
      · have hg : ‖cfg.bearing p i‖ = 1 := cfg.norm_bearing_of_ne hp
        have hdz : cfg.distTo p i • cfg.bearing p i = cfg.pos i - p := cfg.distTo_smul_bearing p i
        calc
          cfg.distTo p i * 1 = cfg.distTo p i * ⟪cfg.bearing p i, cfg.bearing p i⟫_ℝ := by
            rw [real_inner_self_eq_norm_sq, hg, one_pow]
          _ = ⟪cfg.distTo p i • cfg.bearing p i, cfg.bearing p i⟫_ℝ :=
            (real_inner_smul_left _ _ _).symm
          _ = ⟪cfg.pos i - p, cfg.bearing p i⟫_ℝ := by rw [hdz]
    have h2 : cfg.distTo p i * ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ =
        ⟪cfg.pos i - p, cfg.bearing pStar i⟫_ℝ := by
      rw [← real_inner_smul_left, cfg.distTo_smul_bearing p i, disp_def]
    have h3 : cfg.distTo pStar i * ⟪cfg.bearing pStar i, cfg.bearing p i⟫_ℝ =
        ⟪cfg.pos i - pStar, cfg.bearing p i⟫_ℝ := by
      rw [← real_inner_smul_left, cfg.distTo_smul_bearing pStar i, disp_def]
    have h4 : cfg.distTo pStar i * 1 = ⟪cfg.pos i - pStar, cfg.bearing pStar i⟫_ℝ := by
      by_cases hp : pStar = cfg.pos i
      · subst hp; rw [distTo_def, sub_self, norm_zero, zero_mul, inner_zero_left]
      · have hg : ‖cfg.bearing pStar i‖ = 1 := cfg.norm_bearing_of_ne hp
        have hdz : cfg.distTo pStar i • cfg.bearing pStar i = cfg.pos i - pStar :=
          cfg.distTo_smul_bearing pStar i
        calc
          cfg.distTo pStar i * 1 =
              cfg.distTo pStar i * ⟪cfg.bearing pStar i, cfg.bearing pStar i⟫_ℝ := by
            rw [real_inner_self_eq_norm_sq, hg, one_pow]
          _ = ⟪cfg.distTo pStar i • cfg.bearing pStar i, cfg.bearing pStar i⟫_ℝ :=
            (real_inner_smul_left _ _ _).symm
          _ = ⟪cfg.pos i - pStar, cfg.bearing pStar i⟫_ℝ := by rw [hdz]
    calc
      cfg.weight i * cfg.distTo p i * (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ) -
          cfg.weight i * cfg.distTo pStar i * (⟪cfg.bearing pStar i, cfg.bearing p i⟫_ℝ - 1)
          = cfg.weight i * (cfg.distTo p i * 1) -
              cfg.weight i * (cfg.distTo p i * ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ) -
              cfg.weight i * (cfg.distTo pStar i * ⟪cfg.bearing pStar i, cfg.bearing p i⟫_ℝ) +
              cfg.weight i * (cfg.distTo pStar i * 1) := by ring
      _ = cfg.weight i * ⟪cfg.pos i - p, cfg.bearing p i⟫_ℝ -
            cfg.weight i * ⟪cfg.pos i - p, cfg.bearing pStar i⟫_ℝ -
            cfg.weight i * ⟪cfg.pos i - pStar, cfg.bearing p i⟫_ℝ +
            cfg.weight i * ⟪cfg.pos i - pStar, cfg.bearing pStar i⟫_ℝ := by
          rw [h1, h2, h3, h4]
  simp_rw [hterm]
  have hsum_combine : ∀ i : Fin n,
      cfg.weight i * ⟪cfg.pos i - p, cfg.bearing p i⟫_ℝ -
        cfg.weight i * ⟪cfg.pos i - p, cfg.bearing pStar i⟫_ℝ -
        cfg.weight i * ⟪cfg.pos i - pStar, cfg.bearing p i⟫_ℝ +
        cfg.weight i * ⟪cfg.pos i - pStar, cfg.bearing pStar i⟫_ℝ =
      ⟪p - pStar, cfg.weight i • cfg.bearing pStar i⟫_ℝ -
        ⟪p - pStar, cfg.weight i • cfg.bearing p i⟫_ℝ := by
    intro i
    have hsub1 : (cfg.pos i - p) - (cfg.pos i - pStar) = -(p - pStar) := by abel
    have hsub2 : (cfg.pos i - pStar) - (cfg.pos i - p) = p - pStar := by abel
    rw [real_inner_smul_right, real_inner_smul_right]
    have hl1 : ⟪cfg.pos i - p, cfg.bearing p i⟫_ℝ - ⟪cfg.pos i - pStar, cfg.bearing p i⟫_ℝ =
        -⟪p - pStar, cfg.bearing p i⟫_ℝ := by
      rw [← inner_sub_left, hsub1, inner_neg_left]
    have hl2 : ⟪cfg.pos i - pStar, cfg.bearing pStar i⟫_ℝ - ⟪cfg.pos i - p, cfg.bearing pStar i⟫_ℝ =
        ⟪p - pStar, cfg.bearing pStar i⟫_ℝ := by
      rw [← inner_sub_left, hsub2]
    linear_combination cfg.weight i * hl1 + cfg.weight i * hl2
  simp_rw [hsum_combine, Finset.sum_sub_distrib, ← inner_sum, heq, inner_zero_right, zero_sub]

/-- **Lemma 2(a)** (, Eq. `(11a)`): `V₀(p) = zᵀ W̄ (g - g*) ≥ 0`. -/
theorem bearingLyap_nonneg (pStar p : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cfg.bearingLyap pStar p := by
  rw [bearingLyap_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h1 := sub_nonneg.mpr (cfg.inner_bearing_self_le_one p pStar i i)
  exact mul_nonneg (mul_nonneg (cfg.weight_pos i).le (cfg.distTo_nonneg p i)) h1

/-- **Lemma 2(b)** (, Eq. `(11b)`): `z*ᵀ W̄ (g - g*) ≤ 0`. -/
theorem eqBearingLyap_nonpos (pStar p : EuclideanSpace ℝ (Fin d)) :
    cfg.eqBearingLyap pStar p ≤ 0 := by
  rw [eqBearingLyap_def]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have h1 : ⟪cfg.bearing pStar i, cfg.bearing p i⟫_ℝ - 1 ≤ 0 :=
    sub_nonpos.mpr (cfg.inner_bearing_self_le_one pStar p i i)
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (cfg.weight_pos i).le (cfg.distTo_nonneg pStar i)) h1

/-- Helper: two unit vectors with inner product `1` are equal. -/
private lemma eq_of_norm_eq_one_of_inner_eq_one {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 1) : u = v := by
  have hcomm : ⟪v, u⟫_ℝ = 1 := by rw [real_inner_comm, huv]
  have hdiff_sq : ‖u - v‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, huv, hcomm]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

/-- **Lemma 2** equality characterization (`autosam.tex`, line 260): when `p*` is distinct from
all beacons, `V₀(p) = 0 ↔ p = p*`. -/
theorem bearingLyap_eq_zero_iff {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i) (p : EuclideanSpace ℝ (Fin d)) :
    cfg.bearingLyap pStar p = 0 ↔ p = pStar := by
  refine ⟨fun h0 ↦ ?_, fun hp ↦ hp ▸ cfg.bearingLyap_self pStar hne⟩
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ cfg.weight i * cfg.distTo p i * (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ) :=
    fun i _ ↦ mul_nonneg (mul_nonneg (cfg.weight_pos i).le (cfg.distTo_nonneg p i))
      (sub_nonneg.mpr (cfg.inner_bearing_self_le_one p pStar i i))
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp h0
  by_cases hcoll : ∃ k : Fin n, p = cfg.pos k
  · obtain ⟨k, rfl⟩ := hcoll
    exfalso
    apply cfg.not_collinear
    rw [collinear_iff_of_mem (p₀ := cfg.pos k) (Set.mem_range_self k)]
    refine ⟨cfg.pos k - pStar, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hik : i = k
    · subst hik; refine ⟨0, ?_⟩; simp
    · have hpki : cfg.pos k ≠ cfg.pos i := fun h ↦ hik (cfg.pos_injective h).symm
      have hi := hall0 i (Finset.mem_univ i)
      have hdi_pos : 0 < cfg.distTo (cfg.pos k) i := cfg.distTo_pos_iff.mpr hpki
      have hwdi_ne : cfg.weight i * cfg.distTo (cfg.pos k) i ≠ 0 :=
        mul_ne_zero (cfg.weight_pos i).ne' hdi_pos.ne'
      have hinner1 : ⟪cfg.bearing (cfg.pos k) i, cfg.bearing pStar i⟫_ℝ = 1 :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hwdi_ne)).symm
      have hg_eq : cfg.bearing (cfg.pos k) i = cfg.bearing pStar i :=
        eq_of_norm_eq_one_of_inner_eq_one (cfg.norm_bearing_of_ne hpki)
          (cfg.norm_bearing_of_ne (hne i)) hinner1
      have hdisp_eq : cfg.pos i - cfg.pos k =
          (cfg.distTo (cfg.pos k) i / cfg.distTo pStar i) • (cfg.pos i - pStar) := by
        have h1 : cfg.pos i - cfg.pos k =
            cfg.distTo (cfg.pos k) i • cfg.bearing (cfg.pos k) i :=
          (cfg.distTo_smul_bearing (cfg.pos k) i).symm
        have h2 : cfg.pos i - pStar = cfg.distTo pStar i • cfg.bearing pStar i :=
          (cfg.distTo_smul_bearing pStar i).symm
        have hdstar_ne : cfg.distTo pStar i ≠ 0 :=
          (cfg.distTo_pos_iff.mpr (hne i)).ne'
        rw [h1, hg_eq, h2, smul_smul, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hdstar_ne, mul_one]
      let r := cfg.distTo (cfg.pos k) i / cfg.distTo pStar i
      have hr_pos : 0 < r := div_pos hdi_pos (cfg.distTo_pos_iff.mpr (hne i))
      have hr_ne_one : r ≠ 1 := by
        intro hr1
        have hsub0 : cfg.pos i - cfg.pos k = cfg.pos i - pStar := by
          rw [hdisp_eq]; change r • (cfg.pos i - pStar) = _; rw [hr1, one_smul]
        exact hne k (sub_right_inj.mp hsub0).symm
      have hlin : (1 - r) • (cfg.pos i - cfg.pos k) = r • (cfg.pos k - pStar) := by
        have hsplit : cfg.pos i - pStar = (cfg.pos i - cfg.pos k) + (cfg.pos k - pStar) := by abel
        have hrel : cfg.pos i - cfg.pos k = r • (cfg.pos i - pStar) := hdisp_eq
        rw [hsplit, smul_add] at hrel
        calc
          (1 - r) • (cfg.pos i - cfg.pos k)
              = (cfg.pos i - cfg.pos k) - r • (cfg.pos i - cfg.pos k) := by rw [sub_smul, one_smul]
          _ = r • (cfg.pos k - pStar) := sub_eq_iff_eq_add'.mpr hrel
      refine ⟨r / (1 - r), ?_⟩
      rw [vadd_eq_add, ← sub_eq_iff_eq_add]
      have h1r_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr_ne_one.symm
      calc
        cfg.pos i - cfg.pos k = (1 - r)⁻¹ • ((1 - r) • (cfg.pos i - cfg.pos k)) := by
          rw [inv_smul_smul₀ h1r_ne]
        _ = (1 - r)⁻¹ • (r • (cfg.pos k - pStar)) := by rw [hlin]
        _ = (r / (1 - r)) • (cfg.pos k - pStar) := by rw [smul_smul, div_eq_inv_mul]
  · push Not at hcoll
    have hg_eq : ∀ i : Fin n, cfg.bearing p i = cfg.bearing pStar i := by
      intro i
      have hi := hall0 i (Finset.mem_univ i)
      have hdi_pos : 0 < cfg.distTo p i := cfg.distTo_pos_iff.mpr (hcoll i)
      have hwdi_ne : cfg.weight i * cfg.distTo p i ≠ 0 :=
        mul_ne_zero (cfg.weight_pos i).ne' hdi_pos.ne'
      have hinner1 : ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ = 1 :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hwdi_ne)).symm
      exact eq_of_norm_eq_one_of_inner_eq_one (cfg.norm_bearing_of_ne (hcoll i))
        (cfg.norm_bearing_of_ne (hne i)) hinner1
    have hM_mul : (cfg.eqProjMatrix pStar) *ᵥ (p - pStar).ofLp = 0 := by
      rw [eqProjMatrix_def]
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hdiff_vec : (p - pStar).ofLp =
          (cfg.distTo pStar i • cfg.bearing pStar i - cfg.distTo p i • cfg.bearing p i).ofLp := by
        rw [cfg.distTo_smul_bearing pStar i, cfg.distTo_smul_bearing p i, disp_def, disp_def]
        congr 1
        abel
      rw [hdiff_vec]
      have hsub_lp : (cfg.distTo pStar i • cfg.bearing pStar i -
          cfg.distTo p i • cfg.bearing p i).ofLp =
          cfg.distTo pStar i • (cfg.bearing pStar i).ofLp -
            cfg.distTo p i • (cfg.bearing p i).ofLp := rfl
      rw [hsub_lp, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hg_eq i,
        projMatrix_mulVec_self _ (cfg.norm_bearing_of_ne (hne i))]
      simp
    have hpd := cfg.posDef_eqProjMatrix hne
    have hquad0 :
        star (p - pStar).ofLp ⬝ᵥ ((cfg.eqProjMatrix pStar) *ᵥ (p - pStar).ofLp) = 0 := by
      rw [hM_mul, dotProduct_zero]
    by_contra hne_pp
    have hx_ne : (p - pStar).ofLp ≠ 0 :=
      fun h ↦ hne_pp (sub_eq_zero.mp (WithLp.ofLp_injective 2 h))
    have hpos := hpd.dotProduct_mulVec_pos hx_ne
    linarith

/-- **Lemma 2** dual equality characterization: `z*ᵀ W̄ (g - g*) = 0 ↔ p = p*`. -/
theorem eqBearingLyap_eq_zero_iff {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i) (p : EuclideanSpace ℝ (Fin d)) :
    cfg.eqBearingLyap pStar p = 0 ↔ p = pStar := by
  refine ⟨fun h0 ↦ ?_, fun hp ↦ hp ▸ cfg.eqBearingLyap_self pStar hne⟩
  have hterm_nonpos : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      cfg.weight i * cfg.distTo pStar i * (⟪cfg.bearing pStar i, cfg.bearing p i⟫_ℝ - 1) ≤ 0 :=
    fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (cfg.weight_pos i).le (cfg.distTo_nonneg pStar i))
      (sub_nonpos.mpr (cfg.inner_bearing_self_le_one pStar p i i))
  have hall0 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      cfg.weight i * cfg.distTo pStar i * (⟪cfg.bearing pStar i, cfg.bearing p i⟫_ℝ - 1) = 0 := by
    have hneg : ∑ i ∈ (Finset.univ : Finset (Fin n)),
        -(cfg.weight i * cfg.distTo pStar i *
          (⟪cfg.bearing pStar i, cfg.bearing p i⟫_ℝ - 1)) = 0 := by
      rw [Finset.sum_neg_distrib, ← eqBearingLyap_def, h0, neg_zero]
    have hall_neg := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i hi ↦ neg_nonneg.mpr (hterm_nonpos i hi))).mp hneg
    exact fun i hi ↦ neg_eq_zero.mp (hall_neg i hi)
  have h0' : cfg.bearingLyap pStar p = 0 := by
    rw [bearingLyap_def]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi0 := hall0 i hi
    have hwd_ne : cfg.weight i * cfg.distTo pStar i ≠ 0 :=
      mul_ne_zero (cfg.weight_pos i).ne' (cfg.distTo_pos_iff.mpr (hne i)).ne'
    have hinner1 : ⟪cfg.bearing pStar i, cfg.bearing p i⟫_ℝ = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hi0).resolve_left hwd_ne)
    rw [real_inner_comm, hinner1, sub_self, mul_zero]
  exact (cfg.bearingLyap_eq_zero_iff hne p).mp h0'

/-! ### Distance Triangle Bounds (Lemma 3) -/

/-- **Lemma 3(a)** (, Eq. `(13a)`):
`d_i(p) ≤ ‖p - p*‖ + max_j d_j*`. -/
theorem distTo_le_norm_sub_add_maxEqDist (pStar p : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    cfg.distTo p i ≤ ‖p - pStar‖ + cfg.maxEqDist pStar := by
  have htri : cfg.distTo p i ≤ ‖p - pStar‖ + cfg.distTo pStar i := by
    have h := norm_sub_le_norm_sub_add_norm_sub (cfg.pos i) pStar p
    rw [← distTo_def, ← distTo_def, norm_sub_rev pStar p] at h
    linarith
  linarith [cfg.le_maxEqDist pStar i]

/-- **Lemma 3(b)** (, Eq. `(13b)`):
`d_i(p) ≥ ‖p - p*‖ - max_j d_j*`. -/
theorem norm_sub_sub_maxEqDist_le_distTo (pStar p : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    ‖p - pStar‖ - cfg.maxEqDist pStar ≤ cfg.distTo p i := by
  have htri : ‖p - pStar‖ ≤ cfg.distTo p i + cfg.distTo pStar i := by
    have h := norm_sub_le_norm_sub_add_norm_sub p (cfg.pos i) pStar
    rw [norm_sub_rev p (cfg.pos i), ← distTo_def, ← distTo_def] at h
    exact h
  linarith [cfg.le_maxEqDist pStar i]

/-- **Lemma 3(c)** (, Eq. `(13c)`):
`d_i(p) ≥ min_j d_j* - ‖p - p*‖`. -/
theorem minEqDist_sub_norm_le_distTo (pStar p : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    cfg.minEqDist pStar - ‖p - pStar‖ ≤ cfg.distTo p i := by
  have htri : cfg.distTo pStar i ≤ cfg.distTo p i + ‖p - pStar‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (cfg.pos i) p pStar
    rw [← distTo_def, ← distTo_def] at h
    exact h
  linarith [cfg.minEqDist_le pStar i]

/-! ### Quadratic Bounds on `V₀(p)` and Sublevel Radius Inversion (Corollary 1 & Corollary 2) -/

/-- Weighted quadratic projection bound (`autosam.tex`, Eq. `(15)`):
`δᵀ M* δ ≤ 2 * (max_i d_i(p)) * V₀(p)`. -/
theorem quad_eqProjMatrix_le_two_mul_sup_distTo_mul_bearingLyap
    {pStar : EuclideanSpace ℝ (Fin d)} (hne : ∀ i, pStar ≠ cfg.pos i)
    (p : EuclideanSpace ℝ (Fin d)) :
    (p - pStar).ofLp ⬝ᵥ ((cfg.eqProjMatrix pStar) *ᵥ (p - pStar).ofLp) ≤
      2 * (Finset.univ.sup' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩
        (cfg.distTo p)) * cfg.bearingLyap pStar p := by
  rw [cfg.dotProduct_eqProjMatrix_mulVec pStar (p - pStar)]
  let dMaxP := Finset.univ.sup' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩
    (cfg.distTo p)
  have hterm : ∀ i : Fin n,
      cfg.weight i * (‖p - pStar‖ ^ 2 - ⟪cfg.bearing pStar i, p - pStar⟫_ℝ ^ 2) ≤
        2 * dMaxP * (cfg.weight i * cfg.distTo p i *
          (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ)) := by
    intro i
    have hgstar_norm : ‖cfg.bearing pStar i‖ = 1 := cfg.norm_bearing_of_ne (hne i)
    have horth : ‖p - pStar‖ ^ 2 - ⟪cfg.bearing pStar i, p - pStar⟫_ℝ ^ 2 =
        cfg.distTo p i ^ 2 * (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ ^ 2) := by
      have hsplit : p - pStar = cfg.distTo pStar i • cfg.bearing pStar i -
          cfg.distTo p i • cfg.bearing p i := by
        rw [cfg.distTo_smul_bearing pStar i, cfg.distTo_smul_bearing p i, disp_def, disp_def]
        abel
      have hnorm_sq : ‖p - pStar‖ ^ 2 =
          cfg.distTo pStar i ^ 2 -
            2 * cfg.distTo pStar i * cfg.distTo p i * ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ +
            cfg.distTo p i ^ 2 * ‖cfg.bearing p i‖ ^ 2 := by
        rw [hsplit, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
        simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_smul, Real.norm_of_nonneg (cfg.distTo_nonneg pStar i),
          Real.norm_of_nonneg (cfg.distTo_nonneg p i), hgstar_norm,
          real_inner_comm (cfg.bearing pStar i) (cfg.bearing p i)]
        ring
      have hinner_eq : ⟪cfg.bearing pStar i, p - pStar⟫_ℝ =
          cfg.distTo pStar i - cfg.distTo p i * ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ := by
        rw [hsplit, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hgstar_norm,
          real_inner_comm (cfg.bearing pStar i) (cfg.bearing p i)]
        ring
      rw [hnorm_sq, hinner_eq]
      by_cases hpi : p = cfg.pos i
      · subst hpi
        have hd0 : cfg.distTo (cfg.pos i) i = 0 := by rw [distTo_def, sub_self, norm_zero]
        rw [hd0]
        ring
      · have hgi_norm : ‖cfg.bearing p i‖ = 1 := cfg.norm_bearing_of_ne hpi
        rw [hgi_norm]
        ring
    rw [horth]
    have hfac : cfg.distTo p i ^ 2 * (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ ^ 2) =
        cfg.distTo p i * (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ) *
          (cfg.distTo p i * (1 + ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ)) := by ring
    rw [hfac]
    have h1_sub_nonneg : 0 ≤ 1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ :=
      sub_nonneg.mpr (cfg.inner_bearing_self_le_one p pStar i i)
    have h1_add_le : 1 + ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ ≤ 2 := by
      linarith [cfg.inner_bearing_self_le_one p pStar i i]
    have h1_add_nonneg : 0 ≤ 1 + ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ := by
      linarith [cfg.neg_one_le_inner_bearing p pStar i i]
    have hdi_le : cfg.distTo p i ≤ dMaxP := Finset.le_sup' _ (Finset.mem_univ i)
    have hprod_le :
        cfg.distTo p i * (1 + ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ) ≤ 2 * dMaxP := by
      nlinarith [cfg.distTo_nonneg p i]
    have hbase_nonneg : 0 ≤ cfg.weight i * (cfg.distTo p i *
        (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ)) :=
      mul_nonneg (cfg.weight_pos i).le (mul_nonneg (cfg.distTo_nonneg p i) h1_sub_nonneg)
    calc
      cfg.weight i * (cfg.distTo p i * (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ) *
          (cfg.distTo p i * (1 + ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ)))
          = (cfg.weight i * (cfg.distTo p i * (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ))) *
              (cfg.distTo p i * (1 + ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ)) := by ring
      _ ≤ (cfg.weight i * (cfg.distTo p i * (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ))) *
            (2 * dMaxP) := mul_le_mul_of_nonneg_left hprod_le hbase_nonneg
      _ = 2 * dMaxP * (cfg.weight i * cfg.distTo p i *
            (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ)) := by ring
  calc
    ∑ i : Fin n, cfg.weight i * (‖p - pStar‖ ^ 2 - ⟪cfg.bearing pStar i, p - pStar⟫_ℝ ^ 2)
        ≤ ∑ i : Fin n, 2 * dMaxP * (cfg.weight i * cfg.distTo p i *
            (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 2 * dMaxP * cfg.bearingLyap pStar p := by
          rw [bearingLyap_def, Finset.mul_sum]

/-- **Corollary 1** (, Eq. `(14)`):
`V₀(p) ≥ λ_min(M*) ‖p - p*‖² / (2 (‖p - p*‖ + max_i d_i*))`. -/
theorem cor1a_bearingLyap_ge [NeZero d] {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i) (p : EuclideanSpace ℝ (Fin d)) :
    ((cfg.eqProjMatrix_isHermitian pStar).minEigenvalue * ‖p - pStar‖ ^ 2) /
        (2 * (‖p - pStar‖ + cfg.maxEqDist pStar)) ≤ cfg.bearingLyap pStar p := by
  have hl_pos : 0 < (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue :=
    (cfg.posDef_eqProjMatrix hne).minEigenvalue_pos
  have hmin_le : (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue * ‖p - pStar‖ ^ 2 ≤
      (p - pStar).ofLp ⬝ᵥ ((cfg.eqProjMatrix pStar) *ᵥ (p - pStar).ofLp) := by
    have h1 := (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue_mul_dotProduct_le (p - pStar).ofLp
    have hdot : (p - pStar).ofLp ⬝ᵥ (p - pStar).ofLp = ‖p - pStar‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rwa [hdot] at h1
  have hquad := cfg.quad_eqProjMatrix_le_two_mul_sup_distTo_mul_bearingLyap hne p
  have hsup_le : Finset.univ.sup' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩
      (cfg.distTo p) ≤ ‖p - pStar‖ + cfg.maxEqDist pStar :=
    Finset.sup'_le _ _ fun i _ ↦ cfg.distTo_le_norm_sub_add_maxEqDist pStar p i
  have hdenom_pos : 0 < 2 * (‖p - pStar‖ + cfg.maxEqDist pStar) := by
    have hmax_pos : 0 < cfg.maxEqDist pStar :=
      lt_of_lt_of_le (cfg.minEqDist_pos hne) (cfg.minEqDist_le_maxEqDist pStar)
    linarith [norm_nonneg (p - pStar)]
  rw [div_le_iff₀ hdenom_pos]
  nlinarith [cfg.bearingLyap_nonneg pStar p]

/-- Positive quadratic root `ξ = (ζ + √(ζ² + 4 ζ d_max*)) / 2` where `ζ = 2 α / λ_min`
(`autosam.tex`, line 598). -/
noncomputable def quadBoundRoot (lMin dMax α : ℝ) : ℝ :=
  let ζ := 2 * α / lMin
  (ζ + Real.sqrt (ζ ^ 2 + 4 * ζ * dMax)) / 2

theorem quadBoundRoot_def (lMin dMax α : ℝ) :
    quadBoundRoot lMin dMax α =
      let ζ := 2 * α / lMin
      (ζ + Real.sqrt (ζ ^ 2 + 4 * ζ * dMax)) / 2 := rfl

theorem quadBoundRoot_nonneg {lMin dMax α : ℝ} (hl : 0 < lMin) (_hd : 0 ≤ dMax) (hα : 0 ≤ α) :
    0 ≤ quadBoundRoot lMin dMax α := by
  rw [quadBoundRoot_def]
  dsimp only
  have hζ : 0 ≤ 2 * α / lMin := div_nonneg (mul_nonneg (by norm_num) hα) hl.le
  have hsq : 0 ≤ Real.sqrt ((2 * α / lMin) ^ 2 + 4 * (2 * α / lMin) * dMax) := Real.sqrt_nonneg _
  linarith

/-- Quadratic sublevel bound (`autosam.tex`, lines 595-598): if `V₀(p) ≤ α`, then
`‖p - p*‖ ≤ quadBoundRoot λ_min(M*) (max_i d_i*) α`. -/
theorem norm_sub_le_quadBoundRoot [NeZero d] {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i) {α : ℝ} (hα : 0 ≤ α)
    {p : EuclideanSpace ℝ (Fin d)} (hV : cfg.bearingLyap pStar p ≤ α) :
    ‖p - pStar‖ ≤
      quadBoundRoot (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue (cfg.maxEqDist pStar) α := by
  let lMin := (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue
  let dMax := cfg.maxEqDist pStar
  have hl_pos : 0 < lMin := (cfg.posDef_eqProjMatrix hne).minEigenvalue_pos
  have hd_pos : 0 < dMax :=
    lt_of_lt_of_le (cfg.minEqDist_pos hne) (cfg.minEqDist_le_maxEqDist pStar)
  have hcor := (cfg.cor1a_bearingLyap_ge hne p).trans hV
  have hdenom_pos : 0 < 2 * (‖p - pStar‖ + dMax) := by linarith [norm_nonneg (p - pStar)]
  have hmul : lMin * ‖p - pStar‖ ^ 2 ≤ α * (2 * (‖p - pStar‖ + dMax)) :=
    (div_le_iff₀ hdenom_pos).mp hcor
  let ζ := 2 * α / lMin
  have hζ_nonneg : 0 ≤ ζ := div_nonneg (mul_nonneg (by norm_num) hα) hl_pos.le
  have hquad_ineq : ‖p - pStar‖ ^ 2 ≤ ζ * (‖p - pStar‖ + dMax) := by
    have hdiv : ‖p - pStar‖ ^ 2 ≤ (α * (2 * (‖p - pStar‖ + dMax))) / lMin :=
      (le_div_iff₀' hl_pos).mpr hmul
    convert hdiv using 1
    dsimp only [ζ]
    ring
  let D := ζ ^ 2 + 4 * ζ * dMax
  have hD_nonneg : 0 ≤ D := by dsimp only [D]; positivity
  have hsq_bound : (2 * ‖p - pStar‖ - ζ) ^ 2 ≤ (Real.sqrt D) ^ 2 := by
    rw [Real.sq_sqrt hD_nonneg]
    dsimp only [D]
    nlinarith
  have hlin_bound : 2 * ‖p - pStar‖ - ζ ≤ Real.sqrt D := by
    nlinarith [Real.sqrt_nonneg D]
  rw [quadBoundRoot_def]
  dsimp only
  change ‖p - pStar‖ ≤ (ζ + Real.sqrt D) / 2
  linarith

/-- Strict radius bound for `quadBoundRoot`: if `α < lMin R² / (2 (R + dMax))`, then
`quadBoundRoot lMin dMax α < R`. -/
theorem quadBoundRoot_lt_of_lt {lMin dMax R α : ℝ} (hl : 0 < lMin) (hd : 0 < dMax)
    (hR : 0 < R) (hα0 : 0 ≤ α) (hα : α < lMin * R ^ 2 / (2 * (R + dMax))) :
    quadBoundRoot lMin dMax α < R := by
  let ζ := 2 * α / lMin
  have hζ_nonneg : 0 ≤ ζ := div_nonneg (mul_nonneg (by norm_num) hα0) hl.le
  have hζ_lt : ζ < R ^ 2 / (R + dMax) := by
    dsimp only [ζ]
    rw [div_lt_div_iff₀ hl (by positivity)]
    have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * (R + dMax))).mp hα
    nlinarith
  have hζ_mul : ζ * (R + dMax) < R ^ 2 := (lt_div_iff₀ (by positivity)).mp hζ_lt
  have h2R_sub_pos : 0 < 2 * R - ζ := by nlinarith
  have hD_lt : ζ ^ 2 + 4 * ζ * dMax < (2 * R - ζ) ^ 2 := by nlinarith
  have hD_nonneg : 0 ≤ ζ ^ 2 + 4 * ζ * dMax := by positivity
  have hsqrt_lt : Real.sqrt (ζ ^ 2 + 4 * ζ * dMax) < 2 * R - ζ := by
    rw [← Real.sqrt_sq h2R_sub_pos.le]
    exact Real.sqrt_lt_sqrt hD_nonneg hD_lt
  rw [quadBoundRoot_def]
  dsimp only
  change (ζ + Real.sqrt (ζ ^ 2 + 4 * ζ * dMax)) / 2 < R
  linarith

/-- Existence of a small positive Lyapunov threshold `α > 0` forcing `quadBoundRoot < R`
(used in Lemma 6). -/
theorem exists_alpha_quadBoundRoot_lt {lMin dMax R : ℝ} (hl : 0 < lMin) (hd : 0 < dMax)
    (hR : 0 < R) : ∃ α > 0, quadBoundRoot lMin dMax α < R := by
  let α₀ := lMin * R ^ 2 / (4 * (R + dMax))
  refine ⟨α₀, by positivity, quadBoundRoot_lt_of_lt hl hd hR (by positivity) ?_⟩
  dsimp only [α₀]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hl (sq_pos_of_pos hR)]

/-! ### Hessian Positive Definiteness and Strong Convexity on `B_R` (Lemma 4) -/

/-- Hessian matrix `H(p) = ∑ i, (ω_i / d_i(p)) • P_{g_i(p)}` of `cfg.cost` (`Eq. (18)`). -/
noncomputable def hessianMatrix (p : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin n, (cfg.weight i / cfg.distTo p i) • projMatrix (cfg.bearing p i)

theorem hessianMatrix_def (p : EuclideanSpace ℝ (Fin d)) :
    cfg.hessianMatrix p =
      ∑ i : Fin n, (cfg.weight i / cfg.distTo p i) • projMatrix (cfg.bearing p i) := rfl

theorem hessianMatrix_isHermitian (p : EuclideanSpace ℝ (Fin d)) :
    (cfg.hessianMatrix p).IsHermitian := by
  rw [hessianMatrix_def]
  refine Finset.sum_induction _ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.IsHermitian)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.isHermitian_zero fun i _ ↦ ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, projMatrix_isHermitian]

theorem dotProduct_hessianMatrix_mulVec (p v : EuclideanSpace ℝ (Fin d)) :
    v.ofLp ⬝ᵥ ((cfg.hessianMatrix p) *ᵥ v.ofLp) =
      ∑ i : Fin n, (cfg.weight i / cfg.distTo p i) * (‖v‖ ^ 2 - ⟪cfg.bearing p i, v⟫_ℝ ^ 2) := by
  simp only [hessianMatrix, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_projMatrix_mulVec]

/-- **Lemma 4(a)**: `H(p)` is symmetric positive definite whenever `p` is
distinct from all beacons. -/
theorem posDef_hessianMatrix_of_ne {p : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, p ≠ cfg.pos i) : (cfg.hessianMatrix p).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (cfg.hessianMatrix_isHermitian p) fun x hx ↦ ?_
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hv0 : v ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  have hquad : star x ⬝ᵥ ((cfg.hessianMatrix p) *ᵥ x) =
      ∑ i : Fin n, (cfg.weight i / cfg.distTo p i) * (‖v‖ ^ 2 - ⟪cfg.bearing p i, v⟫_ℝ ^ 2) := by
    simpa [v] using cfg.dotProduct_hessianMatrix_mulVec p v
  rw [hquad]
  have hw_pos : ∀ i : Fin n, 0 < cfg.weight i / cfg.distTo p i :=
    fun i ↦ div_pos (cfg.weight_pos i) (cfg.distTo_pos_iff.mpr (hne i))
  have hterm_nonneg : ∀ i : Fin n,
      0 ≤ (cfg.weight i / cfg.distTo p i) * (‖v‖ ^ 2 - ⟪cfg.bearing p i, v⟫_ℝ ^ 2) := by
    intro i
    refine mul_nonneg (hw_pos i).le ?_
    have hg : ‖cfg.bearing p i‖ = 1 := cfg.norm_bearing_of_ne (hne i)
    have hcs : |⟪cfg.bearing p i, v⟫_ℝ| ≤ ‖v‖ := by
      simpa [hg] using abs_real_inner_le_norm (cfg.bearing p i) v
    nlinarith [abs_nonneg ⟪cfg.bearing p i, v⟫_ℝ, norm_nonneg v, abs_le.mp hcs]
  refine Finset.sum_pos' (fun i _ ↦ hterm_nonneg i) ?_
  by_contra hnot
  push Not at hnot
  have hall_eq : ∀ i : Fin n, ∃ r : ℝ, cfg.pos i = r • v +ᵥ p := by
    intro i
    have hle : (cfg.weight i / cfg.distTo p i) * (‖v‖ ^ 2 - ⟪cfg.bearing p i, v⟫_ℝ ^ 2) = 0 :=
      le_antisymm (hnot i (Finset.mem_univ i)) (hterm_nonneg i)
    have hdiff0 : ‖v‖ ^ 2 - ⟪cfg.bearing p i, v⟫_ℝ ^ 2 = 0 :=
      (mul_eq_zero.mp hle).resolve_left (hw_pos i).ne'
    have hg : ‖cfg.bearing p i‖ = 1 := cfg.norm_bearing_of_ne (hne i)
    let c := ⟪cfg.bearing p i, v⟫_ℝ
    have hcomm : ⟪v, cfg.bearing p i⟫_ℝ = c := real_inner_comm _ _
    have hnorm_sub_sq : ‖v - c • cfg.bearing p i‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hg, hcomm]
      dsimp only [c]
      nlinarith [hdiff0]
    have hv_eq : v = c • cfg.bearing p i :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub_sq))
    have hc0 : c ≠ 0 := by
      intro hc0; rw [hc0, zero_smul] at hv_eq; exact hv0 hv_eq
    refine ⟨cfg.distTo p i * c⁻¹, ?_⟩
    rw [vadd_eq_add, ← sub_eq_iff_eq_add]
    calc
      cfg.pos i - p = cfg.disp p i := rfl
      _ = cfg.distTo p i • cfg.bearing p i := (cfg.distTo_smul_bearing p i).symm
      _ = cfg.distTo p i • (c⁻¹ • v) := by
          congr 1
          rw [hv_eq, inv_smul_smul₀ hc0]
      _ = (cfg.distTo p i * c⁻¹) • v := smul_smul _ _ _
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

/-- Uniform positive lower bound `m > 0` on `λ_min(H(p))` across `closedBall p* R`
(`autosam.tex`, line 359). -/
theorem exists_pos_minEigenvalue_hessianMatrix [NeZero d] {pStar : EuclideanSpace ℝ (Fin d)}
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar) :
    ∃ m > 0, ∀ p ∈ Metric.closedBall pStar (cfg.safeRadius pStar ε),
      m ≤ (cfg.hessianMatrix_isHermitian p).minEigenvalue := by
  let R := cfg.safeRadius pStar ε
  have hR_pos : 0 < R := cfg.safeRadius_pos hεR
  have hdist_ge : ∀ p ∈ Metric.closedBall pStar R, ∀ i : Fin n, ε ≤ cfg.distTo p i := by
    intro p hp i
    rw [Metric.mem_closedBall, dist_eq_norm] at hp
    have htri : cfg.distTo pStar i ≤ cfg.distTo p i + ‖p - pStar‖ := by
      have h := norm_sub_le_norm_sub_add_norm_sub (cfg.pos i) p pStar
      rw [← distTo_def, ← distTo_def] at h
      exact h
    have hmin := cfg.minEqDist_le pStar i
    dsimp only [R] at hp
    rw [safeRadius_def] at hp
    linarith
  have hne_closed : ∀ p ∈ Metric.closedBall pStar R, ∀ i : Fin n, p ≠ cfg.pos i :=
    fun p hp i ↦ cfg.distTo_pos_iff.mp (lt_of_lt_of_le hε0 (hdist_ge p hp i))
  have hcont_entry : ∀ i j : Fin d, ContinuousOn (fun p ↦ cfg.hessianMatrix p i j)
      (Metric.closedBall pStar R) := by
    intro i j
    have hsum_fn : (fun p ↦ cfg.hessianMatrix p i j) =
        ∑ k : Fin n, fun p ↦ (cfg.weight k / cfg.distTo p k) *
          ((1 : Matrix (Fin d) (Fin d) ℝ) i j -
            (cfg.bearing p k).ofLp i * (cfg.bearing p k).ofLp j) := by
      ext p
      simp only [hessianMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        projMatrix_def, Matrix.sub_apply, Matrix.vecMulVec_apply, Finset.sum_apply]
    rw [hsum_fn]
    refine Finset.sum_induction _ (fun f ↦ ContinuousOn f (Metric.closedBall pStar R))
      (fun _ _ ha hb ↦ ha.add hb) (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _)
      fun k _ ↦ ?_
    have hdist_cont : ContinuousOn (fun p ↦ cfg.distTo p k) (Metric.closedBall pStar R) := by
      have hfn : (fun p ↦ cfg.distTo p k) = (fun p ↦ ‖cfg.pos k - p‖) :=
        funext fun p ↦ distTo_def cfg p k
      rw [hfn]
      fun_prop
    have hdist_ne : ∀ p ∈ Metric.closedBall pStar R, cfg.distTo p k ≠ 0 :=
      fun p hp ↦ (lt_of_lt_of_le hε0 (hdist_ge p hp k)).ne'
    have hbear_cont : ContinuousOn (fun p ↦ cfg.bearing p k) (Metric.closedBall pStar R) := by
      have hfn : (fun p ↦ cfg.bearing p k) =
          (fun p ↦ (cfg.distTo p k)⁻¹ • (cfg.pos k - p)) :=
        funext fun p ↦ by rw [bearing_def, disp_def]
      rw [hfn]
      exact (hdist_cont.inv₀ hdist_ne).smul (continuous_const.sub continuous_id).continuousOn
    have hcomp_i : ContinuousOn (fun p ↦ (cfg.bearing p k).ofLp i) (Metric.closedBall pStar R) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_continuousOn hbear_cont)
    have hcomp_j : ContinuousOn (fun p ↦ (cfg.bearing p k).ofLp j) (Metric.closedBall pStar R) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_continuousOn hbear_cont)
    exact (continuousOn_const.div hdist_cont hdist_ne).mul
      (continuousOn_const.sub (hcomp_i.mul hcomp_j))
  have hcont_min : ContinuousOn (fun p ↦ (cfg.hessianMatrix_isHermitian p).minEigenvalue)
      (Metric.closedBall pStar R) := by
    rw [Metric.continuousOn_iff]
    intro p hp δ hδ
    have hδ' : 0 < δ / ((Fintype.card (Fin d) : ℝ) + 1) := by positivity
    have h_entry_ball : ∀ i j : Fin d, ∃ r > 0, ∀ q ∈ Metric.closedBall pStar R,
        dist q p < r → dist (cfg.hessianMatrix q i j) (cfg.hessianMatrix p i j) <
          δ / ((Fintype.card (Fin d) : ℝ) + 1) := by
      intro i j
      exact Metric.continuousOn_iff.mp (hcont_entry i j) p hp _ hδ'
    choose r hr_pos hr_bound using h_entry_ball
    let r₀ := Finset.univ.inf' Finset.univ_nonempty (fun ij : Fin d × Fin d ↦ r ij.1 ij.2)
    have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff _).mpr fun ij _ ↦ hr_pos ij.1 ij.2
    refine ⟨r₀, hr₀_pos, fun q hq hqp ↦ ?_⟩
    have hentry_le : ∀ i j : Fin d,
        ‖cfg.hessianMatrix q i j - cfg.hessianMatrix p i j‖ ≤
          δ / ((Fintype.card (Fin d) : ℝ) + 1) := by
      intro i j
      have hlt : dist q p < r i j := lt_of_lt_of_le hqp (Finset.inf'_le _ (Finset.mem_univ (i, j)))
      simpa [Real.dist_eq] using (hr_bound i j q hq hlt).le
    have habs_le := (cfg.hessianMatrix_isHermitian q).abs_minEigenvalue_sub_le_of_entry_le
      (cfg.hessianMatrix_isHermitian p) hentry_le
    rw [Real.dist_eq]
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin d) := Nat.cast_pos.mpr Fintype.card_pos
    have hmul_lt : (Fintype.card (Fin d) : ℝ) * (δ / ((Fintype.card (Fin d) : ℝ) + 1)) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    exact lt_of_le_of_lt habs_le hmul_lt
  have hcomp : IsCompact (Metric.closedBall pStar R) := isCompact_closedBall pStar R
  have hne_b : (Metric.closedBall pStar R).Nonempty := ⟨pStar, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hcomp.exists_isMinOn hne_b hcont_min
  let m := (cfg.hessianMatrix_isHermitian p₀).minEigenvalue
  have hm_pos : 0 < m :=
    (cfg.posDef_hessianMatrix_of_ne (hne_closed p₀ hp₀_mem)).minEigenvalue_pos
  exact ⟨m, hm_pos, fun p hp ↦ hp₀_min hp⟩

/-- **Lemma 4(b)** (, Eq. `(18)`): if `m ≤ λ_min(H(p))` on `B_R`, then
`cfg.cost` is `m`-strongly convex on `B_R` and satisfies
`f(p) - f(q) ≥ ⟪-∑ i, ω_i g_i(q), p - q⟫ + (m / 2) ‖p - q‖²` for all `p, q ∈ B_R`. -/
theorem cost_sub_cost_ge_of_mem_safeBall [NeZero d] {pStar : EuclideanSpace ℝ (Fin d)}
    {ε m : ℝ} (hε0 : 0 < ε)
    (hm_bound : ∀ p ∈ cfg.safeBall pStar ε, m ≤ (cfg.hessianMatrix_isHermitian p).minEigenvalue)
    {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ cfg.safeBall pStar ε) (hq : q ∈ cfg.safeBall pStar ε) :
    cfg.cost q + ⟪-∑ i : Fin n, cfg.weight i • cfg.bearing q i, p - q⟫_ℝ +
        (m / 2) * ‖p - q‖ ^ 2 ≤ cfg.cost p := by
  let v := p - q
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ q + t • v
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ cfg.safeBall pStar ε := by
    intro t ht
    rw [safeBall_def] at hp hq ⊢
    have hconv := (convex_ball pStar (cfg.safeRadius pStar ε)).segment_subset hq hp
    have hseg : γ t = (1 - t) • q + t • p := by
      dsimp only [γ, v]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hseg]
    exact hconv ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  let φ : ℝ → ℝ := fun t ↦ cfg.cost (γ t)
  let g₁ : ℝ → ℝ := fun t ↦ ∑ i : Fin n, (-cfg.weight i) * ⟪cfg.bearing (γ t) i, v⟫_ℝ
  let g₂ : ℝ → ℝ := fun t ↦ v.ofLp ⬝ᵥ ((cfg.hessianMatrix (γ t)) *ᵥ v.ofLp)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) t :=
      (hasDerivAt_id' t).smul_const v
    simpa [γ] using h1.const_add q
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (g₁ t) t := by
    intro t ht
    have hne_t : ∀ i, γ t ≠ cfg.pos i := cfg.ne_pos_of_mem_safeBall hε0.le (hγ_mem t ht)
    have hcomp := HasFDerivAt.comp_hasDerivAt t (cfg.hasFDerivAt_cost_of_ne hne_t) (hγ_deriv t)
    convert hcomp using 1
    · rfl
    · change ∑ i : Fin n, (-cfg.weight i) * ⟪cfg.bearing (γ t) i, v⟫_ℝ =
        (∑ i : Fin n, -cfg.weight i • (innerSL ℝ) (cfg.bearing (γ t) i)) v
      rw [sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hg₁_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g₁ (g₂ t) t := by
    intro t ht
    have hne_t : ∀ i, γ t ≠ cfg.pos i := cfg.ne_pos_of_mem_safeBall hε0.le (hγ_mem t ht)
    have hterm_deriv : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun s : ℝ ↦ (-cfg.weight i) * ⟪cfg.bearing (γ s) i, v⟫_ℝ)
          ((cfg.weight i / cfg.distTo (γ t) i) *
            (‖v‖ ^ 2 - ⟪cfg.bearing (γ t) i, v⟫_ℝ ^ 2)) t := by
      intro i _
      let z : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ cfg.pos i - γ s
      have hz_deriv : HasDerivAt z (-v) t := (hγ_deriv t).const_sub (cfg.pos i)
      have hz_ne : z t ≠ 0 := sub_ne_zero.mpr (hne_t i).symm
      have hd_pos : 0 < cfg.distTo (γ t) i := cfg.distTo_pos_iff.mpr (hne_t i)
      have hd_ne : cfg.distTo (γ t) i ≠ 0 := hd_pos.ne'
      have hnorm_deriv : HasDerivAt (fun s ↦ ‖z s‖) (-⟪cfg.bearing (γ t) i, v⟫_ℝ) t := by
        have hc := HasFDerivAt.comp_hasDerivAt t (hasFDerivAt_eucl_norm hz_ne) hz_deriv
        convert hc using 1
        · rfl
        · rw [innerSL_apply_apply, inner_neg_right, real_inner_smul_left]
          dsimp only [z]
          rw [← distTo_def, ← disp_def, bearing_def, real_inner_smul_left]
      have hinv_deriv : HasDerivAt (fun s ↦ (‖z s‖)⁻¹)
          (⟪cfg.bearing (γ t) i, v⟫_ℝ / (cfg.distTo (γ t) i) ^ 2) t := by
        have hi := hnorm_deriv.inv hd_ne
        convert hi using 1
        dsimp only [z]
        rw [← distTo_def]
        ring
      have hinner_deriv : HasDerivAt (fun s ↦ ⟪z s, v⟫_ℝ) (-‖v‖ ^ 2) t := by
        have hc : HasDerivAt (⇑(innerSL ℝ v) ∘ z) ((innerSL ℝ v) (-v)) t :=
          HasFDerivAt.comp_hasDerivAt t (innerSL ℝ v).hasFDerivAt hz_deriv
        convert hc using 1
        · ext s; simp only [Function.comp_def, innerSL_apply_apply]; exact real_inner_comm v (z s)
        · simp only [innerSL_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]
      have hprod := (hinv_deriv.mul hinner_deriv).const_mul (-cfg.weight i)
      convert hprod using 1
      · ext s
        simp only [Pi.mul_apply, bearing_def, distTo_def, disp_def, z, real_inner_smul_left]
      · have hzv : ⟪z t, v⟫_ℝ = cfg.distTo (γ t) i * ⟪cfg.bearing (γ t) i, v⟫_ℝ := by
          dsimp only [z]
          rw [← disp_def, ← cfg.distTo_smul_bearing (γ t) i, real_inner_smul_left]
        have hzt_eq : ‖z t‖ = cfg.distTo (γ t) i := rfl
        rw [hzv, hzt_eq]
        field_simp [hd_ne]
        ring
    have hsum := HasDerivAt.sum hterm_deriv
    convert hsum using 1
    · ext s; simp [g₁]
    · dsimp only [g₂]
      rw [cfg.dotProduct_hessianMatrix_mulVec (γ t) v]
  have hg₂_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, m * ‖v‖ ^ 2 ≤ g₂ t := by
    intro t ht
    dsimp only [g₂]
    have hmin := (cfg.hessianMatrix_isHermitian (γ t)).minEigenvalue_mul_dotProduct_le v.ofLp
    have hdot : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hdot] at hmin
    have hm_t := hm_bound (γ t) (hγ_mem t ht)
    nlinarith [sq_nonneg ‖v‖]
  have hsc_1d : StrongConvexOn (Set.Icc (0 : ℝ) 1) (m * ‖v‖ ^ 2) φ :=
    strongConvexOn_of_deriv2_ge (convex_Icc 0 1) hφ_deriv hg₁_deriv hg₂_ge
  have htan' := (strongConvexOn_iff_tangent_le_of_hasGradientAt (convex_Icc 0 1)
    (fun t ht ↦ (hφ_deriv t ht).hasGradientAt')).mp
    hsc_1d 0 ⟨le_refl 0, zero_le_one⟩ 1 ⟨zero_le_one, le_refl 1⟩
  have hφ0 : φ 0 = cfg.cost q := by simp [φ, γ]
  have hφ1 : φ 1 = cfg.cost p := by simp [φ, γ, v]
  have hg₁0 : g₁ 0 = ⟪-∑ i : Fin n, cfg.weight i • cfg.bearing q i, p - q⟫_ℝ := by
    dsimp only [g₁, v]
    simp only [γ, zero_smul, add_zero, inner_neg_left, sum_inner, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]
    ring
  rw [hφ0, hφ1, hg₁0, sub_zero, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
    abs_one, one_pow] at htan'
  nlinarith

/-- Strong convexity `StrongConvexOn (cfg.safeBall pStar ε) m cfg.cost` (Lemma 4). -/
theorem strongConvexOn_cost_safeBall [NeZero d] {pStar : EuclideanSpace ℝ (Fin d)}
    {ε m : ℝ} (hε0 : 0 < ε)
    (hm_bound : ∀ p ∈ cfg.safeBall pStar ε, m ≤ (cfg.hessianMatrix_isHermitian p).minEigenvalue) :
    StrongConvexOn (cfg.safeBall pStar ε) m cfg.cost := by
  rw [safeBall_def]
  refine (strongConvexOn_iff_tangent_le_of_hasGradientAt
    (g := fun x ↦ -∑ i : Fin n, cfg.weight i • cfg.bearing x i)
    (convex_ball pStar (cfg.safeRadius pStar ε)) fun x hx ↦ ?_).mpr ?_
  · have hne_x := cfg.ne_pos_of_mem_safeBall hε0.le hx
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    convert cfg.hasFDerivAt_cost_of_ne hne_x using 1
    ext w
    simp only [innerSL_apply_apply, sum_apply, smul_apply, smul_eq_mul,
      inner_neg_left, sum_inner, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]
    ring
  · intro x hx y hy
    have h := cfg.cost_sub_cost_ge_of_mem_safeBall hε0 hm_bound hy hx
    linarith

/-! ### Acute-Angle Safe Region and Half-Space Polytope (Lemma 5, Remark 3, Corollary 2) -/

/-- **Lemma 5** (, `autosam.tex`, lines 406-409):
every `p ∈ B_R` satisfies `⟪g_i(p), g_i*⟫ > 0` for all `i`. -/
theorem inner_bearing_eqBearing_pos_of_mem_safeBall {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i) {ε : ℝ} (hε0 : 0 ≤ ε)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ cfg.safeBall pStar ε) (i : Fin n) :
    0 < ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ := by
  have hpi_ne : p ≠ cfg.pos i := cfg.ne_pos_of_mem_safeBall hε0 hp i
  have hdi_pos : 0 < cfg.distTo p i := cfg.distTo_pos_iff.mpr hpi_ne
  have hdstar_pos : 0 < cfg.distTo pStar i := cfg.distTo_pos_iff.mpr (hne i)
  rw [safeBall_def, Metric.mem_ball, dist_eq_norm, safeRadius_def] at hp
  have hnorm_lt : ‖p - pStar‖ < cfg.distTo pStar i :=
    lt_of_lt_of_le (by linarith) (cfg.minEqDist_le pStar i)
  have hsq_lt : ‖p - pStar‖ ^ 2 < ‖cfg.pos i - pStar‖ ^ 2 := by
    rw [← distTo_def]
    nlinarith [norm_nonneg (p - pStar)]
  have hinner_pos : 0 < ⟪cfg.pos i - p, cfg.pos i - pStar⟫_ℝ := by
    have hsum_vec : (p - pStar) + (cfg.pos i - p) = cfg.pos i - pStar := by abel
    have hpyth : ‖cfg.pos i - pStar‖ ^ 2 =
        ‖p - pStar‖ ^ 2 + 2 * ⟪p - pStar, cfg.pos i - p⟫_ℝ + ‖cfg.pos i - p‖ ^ 2 := by
      rw [← hsum_vec, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm (cfg.pos i - p) (p - pStar)]
      ring
    have hsplit_inner : ⟪cfg.pos i - p, cfg.pos i - pStar⟫_ℝ =
        ‖cfg.pos i - p‖ ^ 2 + ⟪p - pStar, cfg.pos i - p⟫_ℝ := by
      rw [← hsum_vec, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_comm (cfg.pos i - p) (p - pStar), add_comm]
    have hdi_sq_pos : 0 < ‖cfg.pos i - p‖ ^ 2 := by
      rw [← distTo_def]; exact sq_pos_of_pos hdi_pos
    linarith
  have hprod : ⟪cfg.pos i - p, cfg.pos i - pStar⟫_ℝ =
      (cfg.distTo p i * cfg.distTo pStar i) * ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ := by
    rw [← disp_def, ← disp_def, ← cfg.distTo_smul_bearing p i, ← cfg.distTo_smul_bearing pStar i,
      real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hprod] at hinner_pos
  exact (mul_pos_iff_of_pos_left (mul_pos hdi_pos hdstar_pos)).mp hinner_pos

/-- Half-space `H_i = {p ∈ ℝ^d | 0 ≤ ⟪p_i - p, g_i*⟫}` from Remark 3 (`autosam.tex`, line 433). -/
noncomputable def bearingHalfSpace (pStar : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {p | 0 ≤ ⟪cfg.pos i - p, cfg.bearing pStar i⟫_ℝ}

/-- Acute-angle polytope `C = {p ∈ ℝ^d | ∀ i, 0 ≤ ⟪g_i(p), g_i*⟫}` from Remark 3
(`fig:triangle`). -/
noncomputable def bearingCone (pStar : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {p | ∀ i : Fin n, 0 ≤ ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ}

/-- **Remark 3** (`autosam.tex`, line 433): `C = ⋂ i, H_i`. -/
theorem bearingCone_eq_iInter_halfSpace (pStar : EuclideanSpace ℝ (Fin d)) :
    cfg.bearingCone pStar = ⋂ i : Fin n, cfg.bearingHalfSpace pStar i := by
  ext p
  simp only [bearingCone, bearingHalfSpace, Set.mem_ofPred_eq, Set.mem_iInter]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have h1 := h i
    rw [← disp_def, ← cfg.distTo_smul_bearing p i, real_inner_smul_left]
    exact mul_nonneg (cfg.distTo_nonneg p i) h1
  · by_cases hpi : p = cfg.pos i
    · subst hpi; simp
    · have h1 := h i
      rw [← disp_def, ← cfg.distTo_smul_bearing p i, real_inner_smul_left] at h1
      exact (mul_nonneg_iff_of_pos_left (cfg.distTo_pos_iff.mpr hpi)).mp h1

/-- **Remark 3** (`autosam.tex`, line 433): `C` is a convex polyhedral set in `ℝ^d`. -/
theorem convex_bearingCone (pStar : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (cfg.bearingCone pStar) := by
  rw [cfg.bearingCone_eq_iInter_halfSpace]
  refine convex_iInter fun i ↦ ?_
  intro x hx y hy a b ha hb hab
  simp only [bearingHalfSpace, Set.mem_ofPred_eq] at hx hy ⊢
  have hsplit : cfg.pos i - (a • x + b • y) =
      a • (cfg.pos i - x) + b • (cfg.pos i - y) := by
    calc
      cfg.pos i - (a • x + b • y) = (a + b) • cfg.pos i - (a • x + b • y) := by
        rw [hab, one_smul]
      _ = a • (cfg.pos i - x) + b • (cfg.pos i - y) := by
        rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsplit, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- **Remark 3** (`fig:triangle`): `B_R ⊆ C` whenever `0 ≤ ε`. -/
theorem safeBall_subset_bearingCone {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i) {ε : ℝ} (hε0 : 0 ≤ ε) :
    cfg.safeBall pStar ε ⊆ cfg.bearingCone pStar :=
  fun _ hp i ↦ (cfg.inner_bearing_eqBearing_pos_of_mem_safeBall hne hε0 hp i).le

/-- **Corollary 2** (, Eq. `(24)`): for every `p ∈ B_R`,
`V₀(p) ≤ λ_max(M*) ‖p - p*‖² / min_i d_i(p)`. -/
theorem co2_bearingLyap_le [NeZero d] {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i) {ε : ℝ} (hε0 : 0 < ε)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ cfg.safeBall pStar ε) :
    cfg.bearingLyap pStar p ≤
      ((cfg.eqProjMatrix_isHermitian pStar).maxEigenvalue * ‖p - pStar‖ ^ 2) /
        (Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩
          (cfg.distTo p)) := by
  let dMinP := Finset.univ.inf' ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩
    (cfg.distTo p)
  have hdMinP_pos : 0 < dMinP :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ lt_trans hε0 (cfg.lt_distTo_of_mem_safeBall hp i)
  have hquad_ge : dMinP * cfg.bearingLyap pStar p ≤
      (p - pStar).ofLp ⬝ᵥ ((cfg.eqProjMatrix pStar) *ᵥ (p - pStar).ofLp) := by
    rw [cfg.dotProduct_eqProjMatrix_mulVec pStar (p - pStar), bearingLyap_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hgstar_norm : ‖cfg.bearing pStar i‖ = 1 := cfg.norm_bearing_of_ne (hne i)
    have hpi_ne : p ≠ cfg.pos i := cfg.ne_pos_of_mem_safeBall hε0.le hp i
    have hgi_norm : ‖cfg.bearing p i‖ = 1 := cfg.norm_bearing_of_ne hpi_ne
    have horth : ‖p - pStar‖ ^ 2 - ⟪cfg.bearing pStar i, p - pStar⟫_ℝ ^ 2 =
        cfg.distTo p i ^ 2 * (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ ^ 2) := by
      have hsplit : p - pStar = cfg.distTo pStar i • cfg.bearing pStar i -
          cfg.distTo p i • cfg.bearing p i := by
        rw [cfg.distTo_smul_bearing pStar i, cfg.distTo_smul_bearing p i, disp_def, disp_def]
        abel
      have hnorm_sq : ‖p - pStar‖ ^ 2 =
          cfg.distTo pStar i ^ 2 -
            2 * cfg.distTo pStar i * cfg.distTo p i * ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ +
            cfg.distTo p i ^ 2 * ‖cfg.bearing p i‖ ^ 2 := by
        rw [hsplit, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
        simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_smul, Real.norm_of_nonneg (cfg.distTo_nonneg pStar i),
          Real.norm_of_nonneg (cfg.distTo_nonneg p i), hgstar_norm,
          real_inner_comm (cfg.bearing pStar i) (cfg.bearing p i)]
        ring
      have hinner_eq : ⟪cfg.bearing pStar i, p - pStar⟫_ℝ =
          cfg.distTo pStar i - cfg.distTo p i * ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ := by
        rw [hsplit, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hgstar_norm,
          real_inner_comm (cfg.bearing pStar i) (cfg.bearing p i)]
        ring
      rw [hnorm_sq, hinner_eq, hgi_norm]
      ring
    rw [horth]
    have h1_sub_nonneg : 0 ≤ 1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ :=
      sub_nonneg.mpr (cfg.inner_bearing_self_le_one p pStar i i)
    have h1_add_ge : 1 ≤ 1 + ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ := by
      linarith [cfg.inner_bearing_eqBearing_pos_of_mem_safeBall hne hε0.le hp i]
    have hdMin_le : dMinP ≤ cfg.distTo p i := Finset.inf'_le _ (Finset.mem_univ i)
    have hfac : cfg.distTo p i ^ 2 * (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ ^ 2) =
        cfg.distTo p i * (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ) *
          (cfg.distTo p i * (1 + ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ)) := by ring
    rw [hfac]
    have hbase_nonneg : 0 ≤ cfg.weight i * (cfg.distTo p i *
        (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ)) :=
      mul_nonneg (cfg.weight_pos i).le (mul_nonneg (cfg.distTo_nonneg p i) h1_sub_nonneg)
    have hprod_ge : dMinP ≤ cfg.distTo p i * (1 + ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ) := by
      nlinarith [cfg.distTo_nonneg p i]
    calc
      dMinP * (cfg.weight i * cfg.distTo p i *
          (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ))
          = (cfg.weight i * (cfg.distTo p i *
              (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ))) * dMinP := by ring
      _ ≤ (cfg.weight i * (cfg.distTo p i *
              (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ))) *
            (cfg.distTo p i * (1 + ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_ge hbase_nonneg
      _ = cfg.weight i * (cfg.distTo p i * (1 - ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ) *
            (cfg.distTo p i * (1 + ⟪cfg.bearing p i, cfg.bearing pStar i⟫_ℝ))) := by ring
  have hmax_ge : (p - pStar).ofLp ⬝ᵥ ((cfg.eqProjMatrix pStar) *ᵥ (p - pStar).ofLp) ≤
      (cfg.eqProjMatrix_isHermitian pStar).maxEigenvalue * ‖p - pStar‖ ^ 2 := by
    have h1 := (cfg.eqProjMatrix_isHermitian pStar).dotProduct_le_maxEigenvalue_mul (p - pStar).ofLp
    have hdot : (p - pStar).ofLp ⬝ᵥ (p - pStar).ofLp = ‖p - pStar‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rwa [hdot] at h1
  rw [le_div_iff₀ hdMinP_pos]
  linarith

/-! ### Lyapunov Derivative Identities Along Trajectories -/

/-- Time derivative of `t ↦ V₀(p(t) - c(t))` along differentiable trajectories `p(t)` and
`c(t)` (`autosam.tex`, lines 467, 564, 585, 727, 751, 776):
`d/dt V₀(p(t) - c(t)) = ⟪∑ i, ω_i g_i(p(t) - c(t)), v*(t) - v(t)⟫`. -/
theorem hasDerivAt_bearingLyap {pStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {p c : ℝ → EuclideanSpace ℝ (Fin d)} {v vStar : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hp : HasDerivAt p v t) (hc : HasDerivAt c vStar t)
    (hne : ∀ i, p t - c t ≠ cfg.pos i) :
    HasDerivAt (fun s ↦ cfg.bearingLyap pStar (p s - c s))
      ⟪∑ i : Fin n, cfg.weight i • cfg.bearing (p t - c t) i, vStar - v⟫_ℝ t := by
  have hfn : (fun s ↦ cfg.bearingLyap pStar (p s - c s)) =
      (fun s ↦ ∑ i : Fin n, cfg.weight i *
        (‖cfg.pos i - (p s - c s)‖ - ⟪cfg.pos i - (p s - c s), cfg.bearing pStar i⟫_ℝ)) := by
    ext s; exact cfg.bearingLyap_eq_sum_norm_sub_inner pStar (p s - c s)
  rw [hfn]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun s : ℝ ↦ cfg.weight i *
        (‖cfg.pos i - (p s - c s)‖ - ⟪cfg.pos i - (p s - c s), cfg.bearing pStar i⟫_ℝ))
        (⟪cfg.weight i • cfg.bearing (p t - c t) i, vStar - v⟫_ℝ -
          ⟪cfg.weight i • cfg.bearing pStar i, vStar - v⟫_ℝ) t := by
    intro i _
    have hz_deriv : HasDerivAt (fun s : ℝ ↦ cfg.pos i - (p s - c s)) (vStar - v) t := by
      have hsub := (hp.sub hc).const_sub (cfg.pos i)
      have hfn_eq : (fun s : ℝ ↦ cfg.pos i - (p - c) s) =
          (fun s : ℝ ↦ cfg.pos i - (p s - c s)) := rfl
      rw [hfn_eq] at hsub
      convert hsub using 1
      abel
    have hz_ne : cfg.pos i - (p t - c t) ≠ 0 := sub_ne_zero.mpr (hne i).symm
    have hnorm := HasFDerivAt.comp_hasDerivAt t (hasFDerivAt_eucl_norm hz_ne) hz_deriv
    have hlin := HasFDerivAt.comp_hasDerivAt t
      (innerSL ℝ (cfg.bearing pStar i)).hasFDerivAt hz_deriv
    convert (hnorm.sub hlin).const_mul (cfg.weight i) using 1
    · ext s
      simp only [Pi.sub_apply, Function.comp_def, innerSL_apply_apply]
      rw [real_inner_comm (cfg.bearing pStar i)]
    · simp only [innerSL_apply_apply, bearing_def, distTo_def, disp_def, real_inner_smul_left]
      ring
  have hsum := HasDerivAt.sum hterm
  convert hsum using 1
  · ext s; simp only [Finset.sum_apply]
  · rw [Finset.sum_sub_distrib, ← sum_inner, ← sum_inner, heq, inner_zero_left, sub_zero]

/-- Time derivative of `t ↦ (1 / 2) * ‖p(t) - p*‖²` (`autosam.tex`, lines 317, 368). -/
theorem hasDerivAt_half_norm_sq (pStar : EuclideanSpace ℝ (Fin d))
    {p : ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hp : HasDerivAt p v t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖p s - pStar‖ ^ 2)
      ⟪p t - pStar, v⟫_ℝ t := by
  have hsub : HasDerivAt (fun s ↦ p s - pStar) v t := hp.sub_const pStar
  have hsq := HasFDerivAt.comp_hasDerivAt t ((hasFDerivAt_id (p t - pStar)).norm_sq) hsub
  convert hsq.const_mul (1 / 2 : ℝ) using 1
  · rfl
  · simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
      Function.comp_def, ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply]
    ring

/-! ### Lemma 4 Erratum Counterexample and Automatic Beacon Separation -/

/-- **Erratum counterexample for Lemma 4** (`autosam.tex:357`, Eq. `(18)`): for any `m > 0`
and `ε < min_i d_i*`, evaluating the gradient at `p` rather than `q` in the strong convexity
inequality fails at `p = p*` and `q = p* + ((R / 2) / d_{i₀}*) • (p_{i₀} - p*) ∈ B_R`. -/
theorem not_printed_eq18_strongConvexity (hsub : cfg.SubgradientCondition)
    {ε m : ℝ} (hεR : ε < cfg.minEqDist (cfg.fermatWeberPoint hsub)) (hm : 0 < m) :
    ¬ ∀ p ∈ cfg.safeBall (cfg.fermatWeberPoint hsub) ε,
      ∀ q ∈ cfg.safeBall (cfg.fermatWeberPoint hsub) ε,
        ⟪-∑ i : Fin n, cfg.weight i • cfg.bearing p i, p - q⟫_ℝ +
            (m / 2) * ‖p - q‖ ^ 2 ≤
          cfg.cost p - cfg.cost q := by
  intro hall
  let pStar := cfg.fermatWeberPoint hsub
  let R := cfg.safeRadius pStar ε
  have hR_pos : 0 < R := cfg.safeRadius_pos hεR
  let i₀ : Fin n := ⟨0, by have := cfg.three_le_n; omega⟩
  have hd_pos : 0 < cfg.distTo pStar i₀ :=
    cfg.distTo_pos_iff.mpr (cfg.fermatWeberPoint_ne_pos hsub i₀)
  let q := pStar + ((R / 2) / cfg.distTo pStar i₀) • (cfg.pos i₀ - pStar)
  have hnorm_q : ‖pStar - q‖ = R / 2 := by
    rw [norm_sub_rev]
    dsimp only [q]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      ← distTo_def, div_mul_cancel₀ _ hd_pos.ne']
  have hp_mem : pStar ∈ cfg.safeBall pStar ε := by
    rw [safeBall_def, Metric.mem_ball, dist_self]; exact hR_pos
  have hq_mem : q ∈ cfg.safeBall pStar ε := by
    rw [safeBall_def, Metric.mem_ball, dist_comm, dist_eq_norm, hnorm_q]; linarith
  have hineq := hall pStar hp_mem q hq_mem
  have heq0 := cfg.sum_weight_smul_bearing_eq_zero hsub
  rw [heq0, neg_zero, inner_zero_left, zero_add, hnorm_q] at hineq
  have hmin : cfg.cost pStar ≤ cfg.cost q := cfg.fermatWeberPoint_isMinOn hsub (Set.mem_univ q)
  have hquad_pos : 0 < (m / 2) * (R / 2) ^ 2 := by positivity
  linarith

/-- Continuity of `cfg.bearing · i` away from `cfg.pos i`. -/
theorem continuousAt_bearing_of_ne {p : EuclideanSpace ℝ (Fin d)} {i : Fin n}
    (h : p ≠ cfg.pos i) : ContinuousAt (fun q ↦ cfg.bearing q i) p := by
  have hfn : (fun q ↦ cfg.bearing q i) = (fun q ↦ (‖cfg.pos i - q‖)⁻¹ • (cfg.pos i - q)) := by
    ext q; rw [bearing_def, distTo_def, disp_def]
  rw [hfn]
  have hsub : ContinuousAt (fun q ↦ cfg.pos i - q) p :=
    (continuous_const.sub continuous_id).continuousAt
  exact (hsub.norm.inv₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm))).smul hsub

/-- Continuity of `t ↦ ∑ i, ω_i • g_i(δ(t))` on `[0, ∞)` along any collision-free continuous
error path `δ`. -/
theorem continuousOn_sum_bearing_of_ne {δ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hδ : ContinuousOn δ (Set.Ici 0)) (hne : ∀ t ≥ 0, ∀ i, δ t ≠ cfg.pos i) :
    ContinuousOn (fun t ↦ ∑ i : Fin n, cfg.weight i • cfg.bearing (δ t) i) (Set.Ici 0) := by
  have hfn : (fun t ↦ ∑ i : Fin n, cfg.weight i • cfg.bearing (δ t) i) =
      ∑ i : Fin n, fun t ↦ cfg.weight i • cfg.bearing (δ t) i := by
    ext t; simp
  rw [hfn]
  refine Finset.sum_induction _ (fun f ↦ ContinuousOn f (Set.Ici 0))
    (fun _ _ ha hb ↦ ha.add hb)
    (continuousOn_const : ContinuousOn (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) _) fun i _ ↦ ?_
  intro t ht
  exact (((cfg.continuousAt_bearing_of_ne (hne t ht i)).comp_continuousWithinAt
    (hδ t ht)).const_smul (cfg.weight i))

end BeaconConfig

end Papers.arxiv_2410_18470
