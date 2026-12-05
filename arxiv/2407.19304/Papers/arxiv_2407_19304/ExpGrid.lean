module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Maike Buchin, Joachim
   Gudmundsson, Aleksandr Popov, Sampson Wong, "Map-Matching Queries under Fréchet Distance on
   Low-Density Spanners", arXiv:2407.19304, https://arxiv.org/abs/2407.19304. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19304.StraightPath
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Grids, Fixed-Endpoint `(1 + ε)` Queries, and Path-Reporting Audit (Section 4.1)

This module formalizes the first part of Section 4 (`sec:segm`, `main.tex:559-744`) of
`arXiv:2407.19304`:

* `ExpGridDS` and `lemma_exp_grid` (**Lemma 10 (`lem:grid`)**, `main.tex:591-598`): for fixed
  `u, v ∈ V` and `0 < ε ≤ 1 / 2`, a data structure of `O(χ²)` space and `O(χ²)` single-segment
  Fréchet preprocessing calls (`O(χ² n log n)` time) answering `(1 + ε)`-approximate arbitrary
  segment queries in `O(1)` time, where `χ = ε⁻² log(1 / ε)`.
* `GridAllDS` and `lemma_grid_all` (**Lemma 11 (`lem:grid_all`)**, `main.tex:627-635`): combining
  `StraightPathDS` (`thm:sp`) with per-transit-pair exponential grids and `O(1 / ε)` subsampling,
  achieving `O(τ χ² n √n)` space, `O(τ χ² n^{3/2})` single-segment Fréchet calls
  (`O(τ χ² n^{5/2} log n)` preprocessing), and `O((τ / ε) √n)` query steps.
* **Refutation & audit of the path-reporting mechanism (`main.tex:637-743`)**:
  - `not_subpath_argmin_frechet`: concrete 5-vertex connected geometric graph refuting the literal
    unnumbered Lemma at `main.tex:720-725` (even under exact Fréchet distance).
  - `frechetDist_splice_optimal`: exact-Fréchet splicing repair.
  - `reporting_snapped_grid_drift`: unbounded multiplicative drift of step-by-step next-vertex
    reporting under snapped grid segments (`main.tex:726-743`) for arbitrarily small snapping error.
-/

public section

open scoped unitInterval

namespace Papers.arxiv_2407_19304

/-! ### Exponential grid scale parameter `χ` and elementary log bounds -/

/-- Grid scale parameter `χ(ε) = (1 / ε²) log(1 / ε)` (`main.tex:229, 593, 628`). -/
noncomputable def chi (eps : ℝ) : ℝ :=
  (1 / eps ^ 2) * Real.log (1 / eps)

theorem chi_eq (eps : ℝ) : chi eps = (1 / eps ^ 2) * Real.log (1 / eps) := by rfl

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
  rw [Real.exp_neg] at h1
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

private theorem log_five_le_four : Real.log 5 ≤ 4 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h16 : (5 : ℝ) ≤ Real.exp 4 := by
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
    linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
  have hlog := Real.log_le_log (by norm_num) h16
  rwa [Real.log_exp] at hlog

private theorem log_inv_ge_half {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1 / 2) :
    1 / 2 ≤ Real.log (1 / eps) := by
  have hge : (2 : ℝ) ≤ 1 / eps := by rw [le_div_iff₀ h0]; linarith
  exact le_trans half_le_log_two (Real.log_le_log (by norm_num) hge)

theorem chi_pos {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1 / 2) : 0 < chi eps := by
  unfold chi
  have hlog := log_inv_ge_half h0 h1
  positivity

theorem one_le_chi {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1 / 2) : 1 ≤ chi eps := by
  unfold chi
  have hlog := log_inv_ge_half h0 h1
  have hinv : (4 : ℝ) ≤ 1 / eps ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  nlinarith

theorem chi_div_four_le {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1 / 2) :
    chi (eps / 4) ≤ 80 * chi eps := by
  unfold chi
  have hlog4 : Real.log 4 ≤ 4 * Real.log (1 / eps) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hlog2 : Real.log 2 ≤ Real.log (1 / eps) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ h0]; linarith)
    have hlog2_nn : 0 ≤ Real.log 2 := by linarith [half_le_log_two]
    linarith
  have hlog_eq : Real.log (1 / (eps / 4)) = Real.log 4 + Real.log (1 / eps) := by
    have hrew : (1 : ℝ) / (eps / 4) = 4 * (1 / eps) := by field_simp [h0.ne']
    rw [hrew, Real.log_mul (by norm_num) (by positivity)]
  have hinv_eq : (1 : ℝ) / (eps / 4) ^ 2 = 16 * (1 / eps ^ 2) := by
    field_simp [h0.ne']; ring
  rw [hinv_eq, hlog_eq]
  have hnn : 0 ≤ 1 / eps ^ 2 := by positivity
  nlinarith [log_inv_ge_half h0 h1]

/-! ### Concrete exponential grid around a point (`lem:grid`, `main.tex:591-611`) -/

/-- Number of dyadic rings in the exponential grid for accuracy `ε`. -/
noncomputable def expGridRings (eps : ℝ) : ℕ :=
  Nat.log 2 (Nat.ceil (4 / eps ^ 2)) + 2

/-- Half-width in cells per axis of each uniform ring grid (`M = ⌈8 / ε⌉`). -/
noncomputable def expGridHalfCells (eps : ℝ) : ℕ :=
  Nat.ceil (8 / eps)

/-- Radius `r_j = (ε / 4) * r₀ * 2 ^ j` of ring `j`. -/
noncomputable def expGridRingRadius (r₀ eps : ℝ) (j : ℕ) : ℝ :=
  (eps / 4) * r₀ * (2 ^ j : ℝ)

/-- Cell spacing `δ_j = (ε / 8) * r_j` of ring `j`. -/
noncomputable def expGridSpacing (r₀ eps : ℝ) (j : ℕ) : ℝ :=
  (eps / 8) * expGridRingRadius r₀ eps j

/-- Index type of all grid points in the exponential grid around a vertex. -/
abbrev ExpGridIdx (eps : ℝ) :=
  Fin (expGridRings eps) × Fin (2 * expGridHalfCells eps + 1) × Fin (2 * expGridHalfCells eps + 1)

/-- Planar coordinates of an exponential grid point around center `c`. -/
noncomputable def expGridPoint (c : Point2) (r₀ eps : ℝ) (idx : ExpGridIdx eps) : Point2 :=
  let δ := expGridSpacing r₀ eps idx.1.1
  let M := expGridHalfCells eps
  mkPt2 (c 0 + ((idx.2.1.1 : ℝ) - (M : ℝ)) * δ)
        (c 1 + ((idx.2.2.1 : ℝ) - (M : ℝ)) * δ)

/-- Constant-time snapping of a point `x` onto ring `j` of the exponential grid around `c`. -/
noncomputable def expGridSnap (c : Point2) (r₀ eps : ℝ) (j : Fin (expGridRings eps))
    (x : Point2) : ExpGridIdx eps :=
  let δ := expGridSpacing r₀ eps j.1
  let M := expGridHalfCells eps
  let snap1 : ℝ → Fin (2 * M + 1) := fun z ↦
    let k := min (Nat.floor (z / δ + (M : ℝ))) (2 * M)
    ⟨k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  (j, snap1 (x 0 - c 0), snap1 (x 1 - c 1))

private theorem dist_expGridSnap_le (c : Point2) {r₀ eps : ℝ} (hr₀ : 0 < r₀) (heps : 0 < eps)
    (j : Fin (expGridRings eps)) (x : Point2)
    (hx : dist x c ≤ expGridRingRadius r₀ eps j.1) :
    dist x (expGridPoint c r₀ eps (expGridSnap c r₀ eps j x)) ≤
      (eps / 4) * expGridRingRadius r₀ eps j.1 := by
  set rj := expGridRingRadius r₀ eps j.1
  set δ := expGridSpacing r₀ eps j.1
  set M := expGridHalfCells eps
  have hrj : 0 < rj := by simp only [rj, expGridRingRadius]; positivity
  have hδ : 0 < δ := by simp only [δ, expGridSpacing]; positivity
  have hMδ : rj ≤ (M : ℝ) * δ := by
    have hceil : 8 / eps ≤ (M : ℝ) := Nat.le_ceil _
    have h1 : (8 / eps) * ((eps / 8) * rj) ≤ (M : ℝ) * ((eps / 8) * rj) :=
      mul_le_mul_of_nonneg_right hceil (by positivity)
    have h2 : (8 / eps) * ((eps / 8) * rj) = rj := by field_simp [heps.ne']
    have hδeq : δ = (eps / 8) * rj := rfl
    rw [hδeq]; linarith
  have hcoord : ∀ z : ℝ, |z| ≤ rj →
      let k := min (Nat.floor (z / δ + (M : ℝ))) (2 * M)
      |z - ((k : ℝ) - (M : ℝ)) * δ| ≤ δ := by
    intro z hz k
    have hlo : 0 ≤ z / δ + (M : ℝ) := by
      have hzlo : -rj ≤ z := (abs_le.mp hz).1
      have : -((M : ℝ) * δ) ≤ z := by linarith
      have : -(M : ℝ) ≤ z / δ := (le_div_iff₀ hδ).mpr (by linarith)
      linarith
    have hhi : z / δ + (M : ℝ) ≤ (2 * M : ℕ) := by
      have hzhi : z ≤ rj := (abs_le.mp hz).2
      have : z ≤ (M : ℝ) * δ := by linarith
      have : z / δ ≤ (M : ℝ) := (div_le_iff₀ hδ).mpr (by linarith)
      push_cast; linarith
    have hk_le : (k : ℝ) ≤ z / δ + (M : ℝ) :=
      le_trans (Nat.cast_le.mpr (Nat.min_le_left _ _)) (Nat.floor_le hlo)
    have hk_ge : z / δ + (M : ℝ) ≤ (k : ℝ) + 1 := by
      by_cases hfl : Nat.floor (z / δ + (M : ℝ)) ≤ 2 * M
      · have : k = Nat.floor (z / δ + (M : ℝ)) := Nat.min_eq_left hfl
        rw [this]; exact (Nat.lt_floor_add_one _).le
      · have : k = 2 * M := Nat.min_eq_right (by omega)
        rw [this]; linarith
    have h1 : ((k : ℝ) - (M : ℝ)) * δ ≤ z := by
      have : (k : ℝ) - (M : ℝ) ≤ z / δ := by linarith
      exact (le_div_iff₀ hδ).mp this
    have h2 : z ≤ ((k : ℝ) - (M : ℝ)) * δ + δ := by
      have : z / δ ≤ (k : ℝ) - (M : ℝ) + 1 := by linarith
      have := (div_le_iff₀ hδ).mp this
      linarith
    rw [abs_le]; constructor <;> linarith
  have hx0 : |x 0 - c 0| ≤ rj := le_trans (abs_sub_le_dist_point2 x c 0) hx
  have hx1 : |x 1 - c 1| ≤ rj := le_trans (abs_sub_le_dist_point2 x c 1) hx
  have hc0 := hcoord (x 0 - c 0) hx0
  have hc1 := hcoord (x 1 - c 1) hx1
  have hd0 : |x 0 - expGridPoint c r₀ eps (expGridSnap c r₀ eps j x) 0| ≤ δ := by
    simp only [expGridPoint, expGridSnap, mkPt2_apply_zero, δ]
    dsimp only [δ, M] at hc0
    rw [sub_add_eq_sub_sub]
    exact hc0
  have hd1 : |x 1 - expGridPoint c r₀ eps (expGridSnap c r₀ eps j x) 1| ≤ δ := by
    simp only [expGridPoint, expGridSnap, mkPt2_apply_one, δ]
    dsimp only [δ, M] at hc1
    rw [sub_add_eq_sub_sub]
    exact hc1
  have hsum := dist_point2_le_abs_add x (expGridPoint c r₀ eps (expGridSnap c r₀ eps j x))
  have h2δ : 2 * δ = (eps / 4) * rj := by simp only [δ, expGridSpacing, rj]; ring
  linarith

private theorem expGridCard_le {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1 / 2) :
    (Fintype.card (ExpGridIdx eps) : ℝ) ≤ 9000 * chi eps := by
  have hlog_ge : 1 / 2 ≤ Real.log (1 / eps) := log_inv_ge_half h0 h1
  have hJ : (expGridRings eps : ℝ) ≤ 24 * Real.log (1 / eps) := by
    unfold expGridRings
    set N := Nat.ceil (4 / eps ^ 2)
    have h4ge : (16 : ℝ) ≤ 4 / eps ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hNge : 1 ≤ N := by
      have : (1 : ℝ) ≤ (N : ℝ) := le_trans (by norm_num) (le_trans h4ge (Nat.le_ceil _))
      exact_mod_cast this
    have hNle : (N : ℝ) ≤ 5 / eps ^ 2 := by
      have hceil : (N : ℝ) < 4 / eps ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1le : (1 : ℝ) ≤ 1 / eps ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      have hsum : 4 / eps ^ 2 + 1 / eps ^ 2 = 5 / eps ^ 2 := by ring
      linarith
    have hpow_le : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_pow : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (5 / eps ^ 2) := by
      have h := Real.log_le_log (by positivity) (le_trans hpow_le hNle)
      rwa [Real.log_pow] at h
    have hlog_5 : Real.log (5 / eps ^ 2) = Real.log 5 + 2 * Real.log (1 / eps) := by
      have heq : (5 : ℝ) / eps ^ 2 = 5 * (1 / eps) ^ 2 := by field_simp [h0.ne']
      rw [heq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
    have hlog2 := half_le_log_two
    have hlog5 := log_five_le_four
    have hnat_log : (Nat.log 2 N : ℝ) ≤ 8 + 4 * Real.log (1 / eps) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
    push_cast
    linarith
  have hM : ((2 * expGridHalfCells eps + 1 : ℕ) : ℝ) ≤ 19 / eps := by
    unfold expGridHalfCells
    have hceil : (Nat.ceil (8 / eps) : ℝ) < 8 / eps + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3le : (3 : ℝ) ≤ 3 / eps := by rw [le_div_iff₀ h0]; linarith
    have hsum : 2 * (8 / eps) + 3 / eps = 19 / eps := by ring
    push_cast
    linarith
  have hcard : (Fintype.card (ExpGridIdx eps) : ℝ) =
      (expGridRings eps : ℝ) * ((2 * expGridHalfCells eps + 1 : ℕ) : ℝ) ^ 2 := by
    simp only [ExpGridIdx, Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  rw [hcard, chi]
  have hM2 : ((2 * expGridHalfCells eps + 1 : ℕ) : ℝ) ^ 2 ≤ 361 * (1 / eps ^ 2) := by
    have hsq : ((2 * expGridHalfCells eps + 1 : ℕ) : ℝ) ^ 2 ≤ (19 / eps) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (2 * expGridHalfCells eps + 1)]
    have heq : (19 / eps) ^ 2 = 361 * (1 / eps ^ 2) := by field_simp [h0.ne']; ring
    linarith
  have hnn : 0 ≤ ((2 * expGridHalfCells eps + 1 : ℕ) : ℝ) ^ 2 := by positivity
  calc (expGridRings eps : ℝ) * ((2 * expGridHalfCells eps + 1 : ℕ) : ℝ) ^ 2
      ≤ (24 * Real.log (1 / eps)) * (361 * (1 / eps ^ 2)) :=
        mul_le_mul hJ hM2 hnn (by linarith)
    _ = 8664 * ((1 / eps ^ 2) * Real.log (1 / eps)) := by ring
    _ ≤ 9000 * ((1 / eps ^ 2) * Real.log (1 / eps)) := by
        nlinarith [show 0 ≤ (1 / eps ^ 2) * Real.log (1 / eps) by positivity]

/-- Concrete exponential-grid data structure for a fixed vertex pair `(u, v)` (`lem:grid`,
`main.tex:591-611`). Stores `baseDist = d_F^*(u, v)` and, when `0 < baseDist < ⊤`, the table
of exact distances `minWalkFrechet P u v (p' q')` over all pairs `(p', q')` of exponential-grid
points around `u` and `v`. -/
structure ExpGridDS {V : Type*} (P : GeometricGraph V) (u v : V) (eps : ℝ) where
  /-- Exact straight-path distance `minWalkFrechet P u v (segmentCurve (P.pos u) (P.pos v))`. -/
  baseDist : WithTop ℝ
  /-- Faithfulness of `baseDist`. -/
  baseDist_eq : baseDist = minWalkFrechet P u v (segmentCurve (P.pos u) (P.pos v))
  /-- Precomputed grid-pair table (used when `baseDist = some r₀` with `0 < r₀`). -/
  gridTable : (r₀ : ℝ) → ExpGridIdx eps → ExpGridIdx eps → WithTop ℝ
  /-- Faithfulness of `gridTable`. -/
  gridTable_eq : ∀ r₀ idx₁ idx₂,
    gridTable r₀ idx₁ idx₂ = minWalkFrechet P u v
      (segmentCurve (expGridPoint (P.pos u) r₀ eps idx₁) (expGridPoint (P.pos v) r₀ eps idx₂))

namespace ExpGridDS

variable {V : Type*} {P : GeometricGraph V} {u v : V} {eps : ℝ}

/-- Exact structural space: `1` slot for `baseDist` plus `|ExpGridIdx eps|²` table entries
(or `1` when disconnected / `r₀ = 0`). -/
noncomputable def space (ds : ExpGridDS P u v eps) : ℕ :=
  match ds.baseDist with
  | ⊤ => 1
  | (r₀ : ℝ) =>
    if r₀ = 0 then 1 else 1 + Fintype.card (ExpGridIdx eps) * Fintype.card (ExpGridIdx eps)

/-- Exact number of single-segment Fréchet preprocessing calls (`1 + |G_u| * |G_v|`). -/
noncomputable def segFrechetCalls (ds : ExpGridDS P u v eps) : ℕ :=
  ds.space

/-- Constant-time `(1 + ε)`-approximate distance query for an arbitrary query segment `p q`
(`main.tex:595-610`). -/
noncomputable def query (ds : ExpGridDS P u v eps) (p q : Point2) : WithTop ℝ := by
  classical
  exact match ds.baseDist with
  | ⊤ => ⊤
  | (r₀ : ℝ) =>
    let R := max (dist (P.pos u) p) (dist (P.pos v) q)
    if r₀ ≤ 0 then (R : WithTop ℝ)
    else if R ≤ (eps / 4) * r₀ ∨ (1 / eps) * r₀ ≤ R then ((r₀ + R : ℝ) : WithTop ℝ)
    else
      let J := expGridRings eps
      let validJ : Finset (Fin J) := Finset.univ.filter fun j ↦ R ≤ expGridRingRadius r₀ eps j.1
      if hne : validJ.Nonempty then
        let j : Fin J := Classical.choose (Finset.exists_min_image validJ (fun j : Fin J ↦ j.1) hne)
        let idx₁ := expGridSnap (P.pos u) r₀ eps j p
        let idx₂ := expGridSnap (P.pos v) r₀ eps j q
        let p' := expGridPoint (P.pos u) r₀ eps idx₁
        let q' := expGridPoint (P.pos v) r₀ eps idx₂
        ds.gridTable r₀ idx₁ idx₂ + ((max (dist p p') (dist q q') : ℝ) : WithTop ℝ)
      else ((r₀ + R : ℝ) : WithTop ℝ)

/-- Constant query step count (`O(1)` Real-RAM operations). -/
def querySteps (_ds : ExpGridDS P u v eps) (_p _q : Point2) : ℕ := 1

end ExpGridDS

/-- **Lemma 10 (`lem:grid`, `main.tex:591-598`)**:
For fixed `u, v ∈ V` and `0 < ε ≤ 1 / 2`, constructs `ExpGridDS P u v eps` using `O(χ²)` space
and `O(χ²)` single-segment Fréchet preprocessing calls (`O(χ² n log n)` time), answering
`(1 + ε)`-approximate fixed-endpoint queries for any segment `p q` in `O(1)` steps. -/
theorem lemma_exp_grid {V : Type*} (P : GeometricGraph V) (u v : V) {eps : ℝ}
    (h0 : 0 < eps) (h1 : eps ≤ 1 / 2) :
    ∃ ds : ExpGridDS P u v eps,
      (∀ p q : Point2,
        minWalkFrechet P u v (segmentCurve p q) ≤ ds.query p q ∧
        (∀ d : ℝ, minWalkFrechet P u v (segmentCurve p q) = (d : WithTop ℝ) →
          ds.query p q ≤ (((1 + eps) * d : ℝ) : WithTop ℝ)) ∧
        (¬ P.graph.Reachable u v → ds.query p q = ⊤)) ∧
      (ds.space : ℝ) ≤ 81000001 * (chi eps) ^ 2 ∧
      (ds.segFrechetCalls : ℝ) ≤ 81000001 * (chi eps) ^ 2 ∧
      (∀ p q : Point2, ds.querySteps p q = 1) := by
  classical
  let ds : ExpGridDS P u v eps :=
    { baseDist := minWalkFrechet P u v (segmentCurve (P.pos u) (P.pos v))
      baseDist_eq := rfl
      gridTable := fun r₀ idx₁ idx₂ ↦ minWalkFrechet P u v
        (segmentCurve (expGridPoint (P.pos u) r₀ eps idx₁) (expGridPoint (P.pos v) r₀ eps idx₂))
      gridTable_eq := fun _ _ _ ↦ rfl }
  have hchi_ge : 2 ≤ chi eps := by
    unfold chi
    have hlog := log_inv_ge_half h0 h1
    have hinv : (4 : ℝ) ≤ 1 / eps ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hspace : (ds.space : ℝ) ≤ 81000001 * (chi eps) ^ 2 := by
    have hcard := expGridCard_le h0 h1
    have hsq : (Fintype.card (ExpGridIdx eps) : ℝ) ^ 2 ≤ 81000000 * (chi eps) ^ 2 := by
      have h1' : (Fintype.card (ExpGridIdx eps) : ℝ) ^ 2 ≤ (9000 * chi eps) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (ExpGridIdx eps)), chi_pos h0 h1]
      nlinarith
    simp only [ExpGridDS.space]
    cases ds.baseDist with
    | top =>
      dsimp only
      have h1' : (1 : ℝ) ≤ (chi eps) ^ 2 := by nlinarith
      push_cast; nlinarith
    | coe r₀ =>
      dsimp only
      split_ifs
      · have h1' : (1 : ℝ) ≤ (chi eps) ^ 2 := by nlinarith
        push_cast; nlinarith
      · push_cast
        have hmul : (Fintype.card (ExpGridIdx eps) : ℝ) * (Fintype.card (ExpGridIdx eps) : ℝ) =
            (Fintype.card (ExpGridIdx eps) : ℝ) ^ 2 := by ring
        nlinarith
  refine ⟨ds, ?_, hspace, hspace, fun _ _ ↦ rfl⟩
  intro p q
  by_cases hr : P.graph.Reachable u v
  · have hbase_ne : minWalkFrechet P u v (segmentCurve (P.pos u) (P.pos v)) ≠ ⊤ := by
      rw [minWalkFrechet_of_reachable P hr]; exact WithTop.coe_ne_top
    cases hbase : minWalkFrechet P u v (segmentCurve (P.pos u) (P.pos v)) with
    | top => exact absurd hbase hbase_ne
    | coe r₀ =>
      have hr₀_nn : 0 ≤ r₀ := by
        have := minWalkFrechet_nonneg P u v (segmentCurve (P.pos u) (P.pos v))
        rw [hbase] at this; exact WithTop.coe_le_coe.mp this
      have hopt_ne : minWalkFrechet P u v (segmentCurve p q) ≠ ⊤ := by
        rw [minWalkFrechet_of_reachable P hr]; exact WithTop.coe_ne_top
      cases hopt : minWalkFrechet P u v (segmentCurve p q) with
      | top => exact absurd hopt hopt_ne
      | coe opt =>
        have hopt_nn : 0 ≤ opt := by
          have := minWalkFrechet_nonneg P u v (segmentCurve p q)
          rw [hopt] at this; exact WithTop.coe_le_coe.mp this
        set R := max (dist (P.pos u) p) (dist (P.pos v) q)
        have hR_le_opt : R ≤ opt := by
          have hle : ((R : ℝ) : WithTop ℝ) ≤ minWalkFrechet P u v (segmentCurve p q) := by
            refine le_minWalkFrechet P (segmentCurve p q) fun π ↦ max_le ?_ ?_
            · have h0' := frechetDist_endpoints_le_left
                (PolygonalCurve.continuous_eval (PolygonalCurve.ofWalk P π))
                (continuous_segmentCurve p q)
              rwa [ofWalk_eval_zero, segmentCurve_zero] at h0'
            · have h1' := frechetDist_endpoints_le_right
                (PolygonalCurve.continuous_eval (PolygonalCurve.ofWalk P π))
                (continuous_segmentCurve p q)
              rwa [ofWalk_eval_one, segmentCurve_one] at h1'
          rw [hopt] at hle; exact WithTop.coe_le_coe.mp hle
        have hopt_le_r0R : opt ≤ r₀ + R := by
          have hs := minWalkFrechet_segment_shift P hr (P.pos u) (P.pos v) p q
          rw [hopt, hbase, ← WithTop.coe_add, WithTop.coe_le_coe] at hs
          exact hs
        have hr0_le_optR : r₀ ≤ opt + R := by
          have hs := minWalkFrechet_segment_shift P hr p q (P.pos u) (P.pos v)
          rw [hopt, hbase, ← WithTop.coe_add, WithTop.coe_le_coe, dist_comm p, dist_comm q] at hs
          exact hs
        have hq_unfold : ds.query p q =
            if r₀ ≤ 0 then (R : WithTop ℝ)
            else if R ≤ (eps / 4) * r₀ ∨ (1 / eps) * r₀ ≤ R then ((r₀ + R : ℝ) : WithTop ℝ)
            else
              let J := expGridRings eps
              let validJ : Finset (Fin J) :=
                Finset.univ.filter fun j ↦ R ≤ expGridRingRadius r₀ eps j.1
              if hne : validJ.Nonempty then
                let j : Fin J :=
                  Classical.choose (Finset.exists_min_image validJ (fun j : Fin J ↦ j.1) hne)
                let idx₁ := expGridSnap (P.pos u) r₀ eps j p
                let idx₂ := expGridSnap (P.pos v) r₀ eps j q
                let p' := expGridPoint (P.pos u) r₀ eps idx₁
                let q' := expGridPoint (P.pos v) r₀ eps idx₂
                ds.gridTable r₀ idx₁ idx₂ + ((max (dist p p') (dist q q') : ℝ) : WithTop ℝ)
              else ((r₀ + R : ℝ) : WithTop ℝ) := by
          simp only [ExpGridDS.query, ds, hbase]; rfl
        have hbounds : (opt : WithTop ℝ) ≤ ds.query p q ∧
            ds.query p q ≤ (((1 + eps) * opt : ℝ) : WithTop ℝ) := by
          rw [hq_unfold]
          by_cases hr0 : r₀ ≤ 0
          · simp only [hr0, ↓reduceIte]
            have hr0eq : r₀ = 0 := le_antisymm hr0 hr₀_nn
            have hopteq : opt = R := le_antisymm (by linarith) hR_le_opt
            rw [hopteq]
            refine ⟨le_rfl, WithTop.coe_le_coe.mpr ?_⟩
            nlinarith [show 0 ≤ R by positivity]
          · push Not at hr0
            simp only [show ¬ r₀ ≤ 0 by linarith, ↓reduceIte]
            by_cases hcase12 : R ≤ (eps / 4) * r₀ ∨ (1 / eps) * r₀ ≤ R
            · simp only [hcase12, ↓reduceIte, WithTop.coe_le_coe]
              refine ⟨hopt_le_r0R, ?_⟩
              rcases hcase12 with hc1 | hc2
              · nlinarith
              · have : r₀ ≤ eps * R := by
                  have := mul_le_mul_of_nonneg_left hc2 h0.le
                  rwa [← mul_assoc, mul_one_div_cancel h0.ne', one_mul] at this
                nlinarith
            · push Not at hcase12
              rcases hcase12 with ⟨hR_gt, hR_lt⟩
              simp only [show ¬ (R ≤ (eps / 4) * r₀ ∨ (1 / eps) * r₀ ≤ R) by
                push Not; exact ⟨hR_gt, hR_lt⟩, ↓reduceIte]
              set J := expGridRings eps
              set validJ : Finset (Fin J) :=
                Finset.univ.filter fun j ↦ R ≤ expGridRingRadius r₀ eps j.1
              have hlast_valid : (⟨J - 1, by simp [J, expGridRings]⟩ : Fin J) ∈ validJ := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                dsimp only [expGridRingRadius]
                have hJ1 : J - 1 = Nat.log 2 (Nat.ceil (4 / eps ^ 2)) + 1 := by
                  simp [J, expGridRings]
                rw [hJ1]
                have hgt_nat :
                    Nat.ceil (4 / eps ^ 2) < 2 ^ (Nat.log 2 (Nat.ceil (4 / eps ^ 2)) + 1) :=
                  Nat.lt_pow_succ_log_self (by norm_num) _
                have hgt_R : 4 / eps ^ 2 < (2 ^ (Nat.log 2 (Nat.ceil (4 / eps ^ 2)) + 1) : ℝ) :=
                  lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hgt_nat)
                have hprod : (1 / eps) * r₀ <
                    (eps / 4) * r₀ * (2 ^ (Nat.log 2 (Nat.ceil (4 / eps ^ 2)) + 1) : ℝ) := by
                  have hmul := mul_lt_mul_of_pos_left hgt_R (show 0 < (eps / 4) * r₀ by positivity)
                  have heq : (eps / 4) * r₀ * (4 / eps ^ 2) = (1 / eps) * r₀ := by
                    field_simp [h0.ne']
                  linarith
                linarith
              have hne : validJ.Nonempty := ⟨_, hlast_valid⟩
              simp only [hne, ↓reduceDIte]
              set j := Classical.choose (Finset.exists_min_image validJ (fun j : Fin J ↦ j.1) hne)
              have hj_spec := Classical.choose_spec
                (Finset.exists_min_image validJ (fun j : Fin J ↦ j.1) hne)
              have hj_ge : R ≤ expGridRingRadius r₀ eps j.1 := (Finset.mem_filter.mp hj_spec.1).2
              have hj_pos : 0 < j.1 := by
                by_contra hj0
                have heq0 : j.1 = 0 := by omega
                rw [heq0, expGridRingRadius, pow_zero, mul_one] at hj_ge
                linarith
              have hrj_le : expGridRingRadius r₀ eps j.1 < 2 * R := by
                let jprev : Fin J := ⟨j.1 - 1, by omega⟩
                have hnot : jprev ∉ validJ := fun hmem ↦ by
                  have hle := hj_spec.2 jprev hmem
                  dsimp only [jprev] at hle; omega
                have hlt : expGridRingRadius r₀ eps (j.1 - 1) < R := by
                  simp only [validJ, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
                  exact hnot
                have hdouble : expGridRingRadius r₀ eps j.1 =
                    2 * expGridRingRadius r₀ eps (j.1 - 1) := by
                  simp only [expGridRingRadius]
                  have hpow : (2 : ℝ) ^ j.1 = 2 * (2 : ℝ) ^ (j.1 - 1) := by
                    conv_lhs => rw [show j.1 = (j.1 - 1) + 1 by omega, pow_succ']
                  rw [hpow]; ring
                linarith
              set idx₁ := expGridSnap (P.pos u) r₀ eps j p
              set idx₂ := expGridSnap (P.pos v) r₀ eps j q
              set p' := expGridPoint (P.pos u) r₀ eps idx₁
              set q' := expGridPoint (P.pos v) r₀ eps idx₂
              have hdp : dist p p' ≤ (eps / 4) * expGridRingRadius r₀ eps j.1 :=
                dist_expGridSnap_le (P.pos u) hr0 h0 j p
                  (by rw [dist_comm]; exact le_trans (le_max_left _ _) hj_ge)
              have hdq : dist q q' ≤ (eps / 4) * expGridRingRadius r₀ eps j.1 :=
                dist_expGridSnap_le (P.pos v) hr0 h0 j q
                  (by rw [dist_comm]; exact le_trans (le_max_right _ _) hj_ge)
              have hmax_err : max (dist p p') (dist q q') ≤ (eps / 2) * opt := by
                refine max_le ?_ ?_ <;> nlinarith
              have hshift1 := minWalkFrechet_segment_shift P hr p' q' p q
              rw [dist_comm p' p, dist_comm q' q] at hshift1
              have hshift2 := minWalkFrechet_segment_shift P hr p q p' q'
              change (opt : WithTop ℝ) ≤
                  minWalkFrechet P u v (segmentCurve p' q') +
                    ((max (dist p p') (dist q q') : ℝ) : WithTop ℝ) ∧
                minWalkFrechet P u v (segmentCurve p' q') +
                    ((max (dist p p') (dist q q') : ℝ) : WithTop ℝ) ≤
                  (((1 + eps) * opt : ℝ) : WithTop ℝ)
              refine ⟨by rwa [← hopt], ?_⟩
              calc minWalkFrechet P u v (segmentCurve p' q') +
                      ((max (dist p p') (dist q q') : ℝ) : WithTop ℝ)
                  ≤ (minWalkFrechet P u v (segmentCurve p q) +
                      ((max (dist p p') (dist q q') : ℝ) : WithTop ℝ)) +
                      ((max (dist p p') (dist q q') : ℝ) : WithTop ℝ) :=
                    add_le_add hshift2 le_rfl
                _ = ((opt + 2 * max (dist p p') (dist q q') : ℝ) : WithTop ℝ) := by
                    rw [hopt, ← WithTop.coe_add, ← WithTop.coe_add]; congr 1; ring
                _ ≤ (((1 + eps) * opt : ℝ) : WithTop ℝ) :=
                    WithTop.coe_le_coe.mpr (by linarith)
        refine ⟨hbounds.1, fun d hd ↦ ?_, fun hnr ↦ absurd hr hnr⟩
        have hdeq : opt = d := WithTop.coe_injective hd
        have h2 := hbounds.2
        rwa [hdeq] at h2
  · have htop : minWalkFrechet P u v (segmentCurve (P.pos u) (P.pos v)) = ⊤ :=
      minWalkFrechet_of_not_reachable P hr _
    have hqtop : ds.query p q = ⊤ := by simp only [ExpGridDS.query, ds, htop]
    refine ⟨by rw [hqtop]; exact le_top, fun d hd ↦ ?_, fun _ ↦ hqtop⟩
    rw [minWalkFrechet_of_not_reachable P hr] at hd
    exact absurd hd WithTop.top_ne_coe

/-! ### All-pairs `(1 + ε)` fixed-endpoint segment data structure (`lem:grid_all`) -/

/-- Number of evenly spaced sample points along `segmentCurve p q ∩ B(s, 2 r₃)`. -/
noncomputable def subsampleCount (eps : ℝ) : ℕ :=
  Nat.ceil (48 / eps) + 2

/-- Sample parameter `k / (N - 1)` interpolating between `lo` and `hi` in `[0, 1]`. -/
noncomputable def subsampleParam (lo hi : unitInterval) (N : ℕ) (k : Fin N) : unitInterval :=
  if h : N ≤ 1 then lo
  else
    let frac : ℝ := (k.1 : ℝ) / ((N - 1 : ℕ) : ℝ)
    ⟨(1 - frac) * (lo : ℝ) + frac * (hi : ℝ), by
      have hpos : (0 : ℝ) < (N - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hf0 : 0 ≤ frac := div_nonneg (Nat.cast_nonneg _) hpos.le
      have hf1 : frac ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast Nat.le_sub_one_of_lt k.2)
      constructor <;> nlinarith [lo.2.1, lo.2.2, hi.2.1, hi.2.2]⟩

private theorem exists_subsample_close (p q : Point2) {lo hi r : unitInterval}
    (hlo : lo ≤ r) (hhi : r ≤ hi) {N : ℕ} (hN : 2 ≤ N) :
    ∃ k : Fin N,
      dist (segmentCurve p q r) (segmentCurve p q (subsampleParam lo hi N k)) ≤
        dist (segmentCurve p q lo) (segmentCurve p q hi) / ((N - 1 : ℕ) : ℝ) := by
  have hNm1_pos : (0 : ℝ) < (N - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  by_cases heq : (lo : ℝ) = (hi : ℝ)
  · have hreq : r = lo :=
      Subtype.ext (le_antisymm (by linarith [show (r : ℝ) ≤ (hi : ℝ) from hhi]) hlo)
    refine ⟨⟨0, by omega⟩, ?_⟩
    have hsp : subsampleParam lo hi N ⟨0, by omega⟩ = lo := by
      apply Subtype.ext
      simp only [subsampleParam, show ¬ N ≤ 1 by omega, ↓reduceDIte, Nat.cast_zero, zero_div,
        sub_zero, one_mul, zero_mul, add_zero]
    rw [hreq, hsp, dist_self]
    exact div_nonneg dist_nonneg hNm1_pos.le
  · have hlt : (lo : ℝ) < (hi : ℝ) := lt_of_le_of_ne (le_trans hlo hhi) heq
    have hdiff : 0 < (hi : ℝ) - (lo : ℝ) := sub_pos.mpr hlt
    set u : ℝ := ((r : ℝ) - (lo : ℝ)) / ((hi : ℝ) - (lo : ℝ))
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hlo) hdiff.le
    have hu1 : u ≤ 1 :=
      (div_le_one hdiff).mpr (sub_le_sub_right (show (r : ℝ) ≤ (hi : ℝ) from hhi) _)
    set k0 := min (Nat.floor (u * ((N - 1 : ℕ) : ℝ))) (N - 1)
    have hk0_lt : k0 < N := by omega
    refine ⟨⟨k0, hk0_lt⟩, ?_⟩
    set frac : ℝ := (k0 : ℝ) / ((N - 1 : ℕ) : ℝ)
    have hfrac_close : |u - frac| ≤ 1 / ((N - 1 : ℕ) : ℝ) := by
      have hprod0 : 0 ≤ u * ((N - 1 : ℕ) : ℝ) := mul_nonneg hu0 hNm1_pos.le
      have hprod1 : u * ((N - 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by nlinarith
      have hlo_k : (k0 : ℝ) ≤ u * ((N - 1 : ℕ) : ℝ) :=
        le_trans (Nat.cast_le.mpr (Nat.min_le_left _ _)) (Nat.floor_le hprod0)
      have hhi_k : u * ((N - 1 : ℕ) : ℝ) ≤ (k0 : ℝ) + 1 := by
        by_cases hfl : Nat.floor (u * ((N - 1 : ℕ) : ℝ)) ≤ N - 1
        · have : k0 = Nat.floor (u * ((N - 1 : ℕ) : ℝ)) := Nat.min_eq_left hfl
          rw [this]; exact (Nat.lt_floor_add_one _).le
        · have : k0 = N - 1 := Nat.min_eq_right (by omega)
          rw [this]; linarith
      rw [abs_le]
      constructor
      · have : (k0 : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ u := (div_le_iff₀ hNm1_pos).mpr hlo_k
        have : (0 : ℝ) ≤ 1 / ((N - 1 : ℕ) : ℝ) := by positivity
        linarith
      · have : u - frac = (u * ((N - 1 : ℕ) : ℝ) - (k0 : ℝ)) / ((N - 1 : ℕ) : ℝ) := by
          simp only [frac]; field_simp [hNm1_pos.ne']
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith) hNm1_pos.le
    have hsp_val : (subsampleParam lo hi N ⟨k0, hk0_lt⟩ : ℝ) =
        (1 - frac) * (lo : ℝ) + frac * (hi : ℝ) := by
      simp only [subsampleParam, show ¬ N ≤ 1 by omega, ↓reduceDIte, frac]
    have hsub_param : (r : ℝ) - (subsampleParam lo hi N ⟨k0, hk0_lt⟩ : ℝ) =
        (u - frac) * ((hi : ℝ) - (lo : ℝ)) := by
      rw [hsp_val]
      have hu_eq : u * ((hi : ℝ) - (lo : ℝ)) = (r : ℝ) - (lo : ℝ) :=
        div_mul_cancel₀ _ hdiff.ne'
      linarith
    have hseg_diff : ∀ s₁ s₂ : unitInterval,
        dist (segmentCurve p q s₁) (segmentCurve p q s₂) = |(s₁ : ℝ) - (s₂ : ℝ)| * dist p q := by
      intro s₁ s₂
      rw [segmentCurve_apply, segmentCurve_apply, AffineMap.lineMap_apply_module,
        AffineMap.lineMap_apply_module, dist_eq_norm, dist_eq_norm]
      have hvec :
          ((1 - (s₁ : ℝ)) • p + (s₁ : ℝ) • q) - ((1 - (s₂ : ℝ)) • p + (s₂ : ℝ) • q) =
          ((s₁ : ℝ) - (s₂ : ℝ)) • (q - p) := by
        rw [smul_sub, sub_smul, sub_smul, sub_smul, sub_smul, one_smul]
        abel
      rw [hvec, norm_smul, Real.norm_eq_abs, norm_sub_rev]
    rw [hseg_diff r _, hseg_diff lo hi, hsub_param, abs_mul,
      show |(lo : ℝ) - (hi : ℝ)| = (hi : ℝ) - (lo : ℝ) by rw [abs_sub_comm, abs_of_pos hdiff],
      abs_of_pos hdiff]
    calc |u - frac| * ((hi : ℝ) - (lo : ℝ)) * dist p q
        ≤ (1 / ((N - 1 : ℕ) : ℝ)) * ((hi : ℝ) - (lo : ℝ)) * dist p q := by
          gcongr
      _ = ((hi : ℝ) - (lo : ℝ)) * dist p q / ((N - 1 : ℕ) : ℝ) := by ring

/-- Concrete all-pairs `(1 + ε)` fixed-endpoint data structure (`lem:grid_all`,
`main.tex:613-635`). Combines `StraightPathDS` (`thm:sp`) with an `ExpGridDS P u s (eps / 4)`
per transit pair `(u, s)` in the separator tree. -/
structure GridAllDS {V : Type*} [Fintype V] [DecidableEq V] (P : GeometricGraph V) (eps : ℝ) where
  /-- Underlying 3-approximation straight-path data structure (`thm:sp`). -/
  spDS : StraightPathDS P
  /-- Exponential grid data structure for each transit pair `(u, s)` with accuracy `ε / 4`. -/
  pairGrid : (u s : V) → ExpGridDS P u s (eps / 4)

namespace GridAllDS

variable {V : Type*} [Fintype V] [DecidableEq V] {P : GeometricGraph V} {eps : ℝ}

/-- Structural space bound: `spDS.space` plus `O(χ(ε/4)²)` per transit pair. -/
noncomputable def space (ds : GridAllDS P eps) : ℕ :=
  ds.spDS.space +
    ds.spDS.tree.transitPairs * (1 + Fintype.card (ExpGridIdx (eps / 4)) ^ 2)

/-- Single-segment Fréchet preprocessing calls across all transit-pair exponential grids. -/
noncomputable def segFrechetCalls (ds : GridAllDS P eps) : ℕ :=
  ds.spDS.segFrechetCalls +
    ds.spDS.tree.transitPairs * (1 + Fintype.card (ExpGridIdx (eps / 4)) ^ 2)

/-- Query procedure (`main.tex:619-625`): obtain 3-approx `r₃` via `spDS`, then for each relevant
transit vertex `s` subsample `pq ∩ B(s, 2 r₃)` with `O(1/ε)` points and evaluate the two
`ExpGridDS` structures. -/
noncomputable def query (ds : GridAllDS P eps) (u v : V) (p q : Point2) : WithTop ℝ :=
  match ds.spDS.querySegment u v p q with
  | ⊤ => ⊤
  | (r₃ : ℝ) =>
    if r₃ ≤ 0 then (0 : WithTop ℝ)
    else
      let N := subsampleCount eps
      minOverFinset (ds.spDS.tree.relevantSeps u v) fun s ↦
        match freeSpaceInterval (P.pos s) p q (2 * r₃) with
        | none => ⊤
        | some (lo, hi) =>
          minOverFinset (Finset.univ : Finset (Fin N)) fun k ↦
            let x := segmentCurve p q (subsampleParam lo hi N k)
            max ((ds.pairGrid u s).query p x) ((ds.pairGrid v s).query q x)

/-- Exact query step count: `spDS.querySteps u v` plus `subsampleCount eps` evaluations per
relevant transit vertex (`O((τ / ε) √n)`). -/
noncomputable def querySteps (ds : GridAllDS P eps) (u v : V) : ℕ :=
  ds.spDS.querySteps u v + ds.spDS.querySteps u v * subsampleCount eps

end GridAllDS

private theorem gridAll_query_pos_upper {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (spDS : StraightPathDS P)
    {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1 / 2)
    (pairGrid : (u s : V) → ExpGridDS P u s (eps / 4))
    (hpairGrid : ∀ u s : V, ∀ p q : Point2,
      minWalkFrechet P u s (segmentCurve p q) ≤ (pairGrid u s).query p q ∧
      (∀ d : ℝ, minWalkFrechet P u s (segmentCurve p q) = (d : WithTop ℝ) →
        (pairGrid u s).query p q ≤ (((1 + eps / 4) * d : ℝ) : WithTop ℝ)) ∧
      (¬ P.graph.Reachable u s → (pairGrid u s).query p q = ⊤))
    {u v : V} (p q : Point2) (π : P.graph.Walk u v)
    {r₃ : ℝ} (hr30 : 0 < r₃)
    (hr3_lo : frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) ≤ r₃)
    (hr3_hi : r₃ ≤ 3 * frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q)) :
    let opt := frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q)
    minOverFinset (spDS.tree.relevantSeps u v) (fun s' ↦
      match freeSpaceInterval (P.pos s') p q (2 * r₃) with
      | none => ⊤
      | some (lo', hi') =>
        minOverFinset (Finset.univ : Finset (Fin (subsampleCount eps))) fun k' ↦
          let x' := segmentCurve p q (subsampleParam lo' hi' (subsampleCount eps) k')
          max ((pairGrid u s').query p x') ((pairGrid v s').query q x')) ≤
      (((1 + eps) * opt : ℝ) : WithTop ℝ) := by
  intro opt
  have hopt_pos : 0 < opt := by linarith
  obtain ⟨s, hsC, hsπ⟩ := spDS.exists_transit π
  let π₁ : P.graph.Walk u s := π.takeUntil s hsπ
  let π₂ : P.graph.Walk s v := π.dropUntil s hsπ
  have happ : π₁.append π₂ = π := SimpleGraph.Walk.take_spec π hsπ
  set η : ℝ := min (r₃ / 2) ((eps / 16) * opt)
  have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
  have hη_r3 : η ≤ r₃ / 2 := min_le_left _ _
  have hη_eps : η ≤ (eps / 16) * opt := min_le_right _ _
  have hlt : frechetDist (PolygonalCurve.ofWalk P (π₁.append π₂)).eval (segmentCurve p q) <
      opt + η := by rw [happ]; linarith
  obtain ⟨r, hrs, hfr1, hfr2⟩ := exists_split_of_frechetDist_append_segment_lt P π₁ π₂ p q hlt
  have hr_fs : r ∈ freeSpaceSet (P.pos s) p q (2 * r₃) := by
    rw [mem_freeSpaceSet_iff]; linarith
  have hI_ne : freeSpaceInterval (P.pos s) p q (2 * r₃) ≠ none := by
    intro hnone
    have hemp := (freeSpaceInterval_eq_none_iff (P.pos s) p q (2 * r₃)).mp hnone
    rw [hemp] at hr_fs
    exact hr_fs
  obtain ⟨⟨lo, hi⟩, hI⟩ := Option.ne_none_iff_exists'.mp hI_ne
  have hlo_hi := (mem_freeSpaceSet_iff_interval hI r).mp hr_fs
  have hlo_fs : lo ∈ freeSpaceSet (P.pos s) p q (2 * r₃) :=
    (mem_freeSpaceSet_iff_interval hI lo).mpr ⟨le_rfl, le_trans hlo_hi.1 hlo_hi.2⟩
  have hhi_fs : hi ∈ freeSpaceSet (P.pos s) p q (2 * r₃) :=
    (mem_freeSpaceSet_iff_interval hI hi).mpr ⟨le_trans hlo_hi.1 hlo_hi.2, le_rfl⟩
  have hdiam : dist (segmentCurve p q lo) (segmentCurve p q hi) ≤ 12 * opt := by
    have htri := dist_triangle (segmentCurve p q lo) (P.pos s) (segmentCurve p q hi)
    rw [dist_comm (segmentCurve p q lo) (P.pos s)] at htri
    have h1' : dist (P.pos s) (segmentCurve p q lo) ≤ 2 * r₃ := (mem_freeSpaceSet_iff ..).mp hlo_fs
    have h2' : dist (P.pos s) (segmentCurve p q hi) ≤ 2 * r₃ := (mem_freeSpaceSet_iff ..).mp hhi_fs
    linarith
  have hN2 : 2 ≤ subsampleCount eps := by unfold subsampleCount; omega
  obtain ⟨k, hk⟩ := exists_subsample_close p q hlo_hi.1 hlo_hi.2 hN2
  set y := segmentCurve p q r
  set x := segmentCurve p q (subsampleParam lo hi (subsampleCount eps) k)
  have hNm1_ge : 48 / eps ≤ ((subsampleCount eps - 1 : ℕ) : ℝ) := by
    unfold subsampleCount
    have h1' : (48 / eps : ℝ) ≤ (Nat.ceil (48 / eps) : ℝ) := Nat.le_ceil _
    have h2' : Nat.ceil (48 / eps) ≤ Nat.ceil (48 / eps) + 2 - 1 := by omega
    exact le_trans h1' (by exact_mod_cast h2')
  have hNm1_pos : (0 : ℝ) < ((subsampleCount eps - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < 48 / eps := by positivity
    linarith
  have hdyx : dist y x ≤ (eps / 4) * opt := by
    have h1' : dist (segmentCurve p q lo) (segmentCurve p q hi) /
        ((subsampleCount eps - 1 : ℕ) : ℝ) ≤ (12 * opt) / (48 / eps) := by
      calc dist (segmentCurve p q lo) (segmentCurve p q hi) /
            ((subsampleCount eps - 1 : ℕ) : ℝ)
          ≤ (12 * opt) / ((subsampleCount eps - 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hdiam hNm1_pos.le
        _ ≤ (12 * opt) / (48 / eps) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hNm1_ge
    have h2' : (12 * opt) / (48 / eps) = (eps / 4) * opt := by
      field_simp [h0.ne']; ring
    exact le_trans hk (h2' ▸ h1')
  have hbound_real : (1 + eps / 4) * ((opt + η) + (eps / 4) * opt) ≤ (1 + eps) * opt := by
    have h1' : (opt + η) + (eps / 4) * opt ≤ (1 + 5 * eps / 16) * opt := by linarith
    have h2' : (1 + eps / 4) * ((opt + η) + (eps / 4) * opt) ≤
        (1 + eps / 4) * ((1 + 5 * eps / 16) * opt) :=
      mul_le_mul_of_nonneg_left h1' (by positivity)
    have h3' : (1 + eps / 4) * (1 + 5 * eps / 16) ≤ 1 + eps := by nlinarith
    have h4' : (1 + eps / 4) * ((1 + 5 * eps / 16) * opt) ≤ (1 + eps) * opt := by
      calc (1 + eps / 4) * ((1 + 5 * eps / 16) * opt)
          = ((1 + eps / 4) * (1 + 5 * eps / 16)) * opt := by ring
        _ ≤ (1 + eps) * opt := mul_le_mul_of_nonneg_right h3' hopt_pos.le
    exact le_trans h2' h4'
  have hus_le : (pairGrid u s).query p x ≤ (((1 + eps) * opt : ℝ) : WithTop ℝ) := by
    have hshift := minWalkFrechet_segment_shift P ⟨π₁⟩ p y p x
    rw [dist_self, max_eq_right dist_nonneg] at hshift
    have hm1 : minWalkFrechet P u s (segmentCurve p x) ≤
        (((opt + η) + (eps / 4) * opt : ℝ) : WithTop ℝ) := by
      calc minWalkFrechet P u s (segmentCurve p x)
          ≤ minWalkFrechet P u s (segmentCurve p y) + ((dist y x : ℝ) : WithTop ℝ) := hshift
        _ ≤ ((frechetDist (PolygonalCurve.ofWalk P π₁).eval (segmentCurve p y) : ℝ) :
              WithTop ℝ) + ((dist y x : ℝ) : WithTop ℝ) :=
            add_le_add (minWalkFrechet_le P π₁ _) le_rfl
        _ = ((frechetDist (PolygonalCurve.ofWalk P π₁).eval (segmentCurve p y) +
              dist y x : ℝ) : WithTop ℝ) := (WithTop.coe_add _ _).symm
        _ ≤ (((opt + η) + (eps / 4) * opt : ℝ) : WithTop ℝ) :=
            WithTop.coe_le_coe.mpr (by linarith)
    obtain ⟨π₁', -, hπ₁'⟩ := exists_optimal_isPath_segment P ⟨π₁⟩ p x
    set d₁ := frechetDist (PolygonalCurve.ofWalk P π₁').eval (segmentCurve p x)
    have hd₁_le : d₁ ≤ (opt + η) + (eps / 4) * opt := WithTop.coe_le_coe.mp (hπ₁' ▸ hm1)
    calc (pairGrid u s).query p x
        ≤ (((1 + eps / 4) * d₁ : ℝ) : WithTop ℝ) := (hpairGrid u s p x).2.1 d₁ hπ₁'
      _ ≤ (((1 + eps) * opt : ℝ) : WithTop ℝ) :=
          WithTop.coe_le_coe.mpr
            (le_trans (mul_le_mul_of_nonneg_left hd₁_le (by positivity)) hbound_real)
  have hvs_le : (pairGrid v s).query q x ≤ (((1 + eps) * opt : ℝ) : WithTop ℝ) := by
    have hshift := minWalkFrechet_segment_shift P ⟨π₂⟩ y q x q
    rw [dist_self, max_eq_left dist_nonneg] at hshift
    have hm2 : minWalkFrechet P v s (segmentCurve q x) ≤
        (((opt + η) + (eps / 4) * opt : ℝ) : WithTop ℝ) := by
      rw [minWalkFrechet_segment_reverse P s v x q]
      calc minWalkFrechet P s v (segmentCurve x q)
          ≤ minWalkFrechet P s v (segmentCurve y q) + ((dist y x : ℝ) : WithTop ℝ) := hshift
        _ ≤ ((frechetDist (PolygonalCurve.ofWalk P π₂).eval (segmentCurve y q) : ℝ) :
              WithTop ℝ) + ((dist y x : ℝ) : WithTop ℝ) :=
            add_le_add (minWalkFrechet_le P π₂ _) le_rfl
        _ = ((frechetDist (PolygonalCurve.ofWalk P π₂).eval (segmentCurve y q) +
              dist y x : ℝ) : WithTop ℝ) := (WithTop.coe_add _ _).symm
        _ ≤ (((opt + η) + (eps / 4) * opt : ℝ) : WithTop ℝ) :=
            WithTop.coe_le_coe.mpr (by linarith)
    obtain ⟨π₂', -, hπ₂'⟩ := exists_optimal_isPath_segment P ⟨π₂.reverse⟩ q x
    set d₂ := frechetDist (PolygonalCurve.ofWalk P π₂').eval (segmentCurve q x)
    have hd₂_le : d₂ ≤ (opt + η) + (eps / 4) * opt := WithTop.coe_le_coe.mp (hπ₂' ▸ hm2)
    calc (pairGrid v s).query q x
        ≤ (((1 + eps / 4) * d₂ : ℝ) : WithTop ℝ) := (hpairGrid v s q x).2.1 d₂ hπ₂'
      _ ≤ (((1 + eps) * opt : ℝ) : WithTop ℝ) :=
          WithTop.coe_le_coe.mpr
            (le_trans (mul_le_mul_of_nonneg_left hd₂_le (by positivity)) hbound_real)
  calc minOverFinset (spDS.tree.relevantSeps u v) (fun s' ↦
          match freeSpaceInterval (P.pos s') p q (2 * r₃) with
          | none => ⊤
          | some (lo', hi') =>
            minOverFinset (Finset.univ : Finset (Fin (subsampleCount eps))) fun k' ↦
              let x' := segmentCurve p q (subsampleParam lo' hi' (subsampleCount eps) k')
              max ((pairGrid u s').query p x') ((pairGrid v s').query q x'))
      ≤ match freeSpaceInterval (P.pos s) p q (2 * r₃) with
        | none => ⊤
        | some (lo', hi') =>
          minOverFinset (Finset.univ : Finset (Fin (subsampleCount eps))) fun k' ↦
            let x' := segmentCurve p q (subsampleParam lo' hi' (subsampleCount eps) k')
            max ((pairGrid u s).query p x') ((pairGrid v s).query q x') :=
        minOverFinset_le hsC
    _ = minOverFinset (Finset.univ : Finset (Fin (subsampleCount eps))) fun k' ↦
          let x' := segmentCurve p q (subsampleParam lo hi (subsampleCount eps) k')
          max ((pairGrid u s).query p x') ((pairGrid v s).query q x') := by rw [hI]
    _ ≤ max ((pairGrid u s).query p x) ((pairGrid v s).query q x) :=
        minOverFinset_le (Finset.mem_univ k)
    _ ≤ (((1 + eps) * opt : ℝ) : WithTop ℝ) := max_le hus_le hvs_le

/-- **Lemma 11 (`lem:grid_all`, `main.tex:627-635`)**:
Given a `τ`-lanky geometric graph `P` (`1 ≤ τ`, `2 ≤ |V|`) and `0 < ε ≤ 1 / 2`, constructs
`GridAllDS P eps` with `O(τ χ² n √n)` space, `O(τ χ² n^{3/2})` single-segment Fréchet
preprocessing calls (`O(τ χ² n^{5/2} log n)` time), answering `(1 + ε)`-approximate segment
queries for any `(u, v, p, q)` in `O((τ / ε) √n)` steps. -/
theorem lemma_grid_all {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) {tau : ℕ} (hlanky : P.IsLanky tau)
    (htau : 1 ≤ tau) (hn : 2 ≤ Fintype.card V)
    {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1 / 2) :
    ∃ ds : GridAllDS P eps,
      (∀ u v : V, ∀ p q : Point2,
        minWalkFrechet P u v (segmentCurve p q) ≤ ds.query u v p q ∧
        (∀ d : ℝ, minWalkFrechet P u v (segmentCurve p q) = (d : WithTop ℝ) →
          ds.query u v p q ≤ (((1 + eps) * d : ℝ) : WithTop ℝ)) ∧
        (¬ P.graph.Reachable u v → ds.query u v p q = ⊤)) ∧
      (ds.space : ℝ) ≤
        10 ^ 18 * (tau : ℝ) * (chi eps) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity ∧
      (ds.segFrechetCalls : ℝ) ≤
        10 ^ 18 * (tau : ℝ) * (chi eps) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity ∧
      (∀ u v : V, (ds.querySteps u v : ℝ) ≤
        9 * 10 ^ 7 * ((tau : ℝ) / eps) * Real.sqrt P.complexity) := by
  classical
  have h04 : 0 < eps / 4 := by linarith
  have h14 : eps / 4 ≤ 1 / 2 := by linarith
  obtain ⟨spDS, hsp_seg, _, hsp_space, hsp_calls, hsp_steps⟩ :=
    theorem_straight_path_queries P hlanky htau hn
  have hex_grid : ∀ u s : V, ∃ g : ExpGridDS P u s (eps / 4),
      ∀ p q : Point2,
        minWalkFrechet P u s (segmentCurve p q) ≤ g.query p q ∧
        (∀ d : ℝ, minWalkFrechet P u s (segmentCurve p q) = (d : WithTop ℝ) →
          g.query p q ≤ (((1 + eps / 4) * d : ℝ) : WithTop ℝ)) ∧
        (¬ P.graph.Reachable u s → g.query p q = ⊤) := fun u s ↦ by
    obtain ⟨g, hg, -, -, -⟩ := lemma_exp_grid P u s h04 h14
    exact ⟨g, hg⟩
  choose pairGrid hpairGrid using hex_grid
  let ds : GridAllDS P eps := { spDS := spDS, pairGrid := pairGrid }
  have hchi_ge : 2 ≤ chi eps := by
    unfold chi
    have hlog := log_inv_ge_half h0 h1
    have hinv : (4 : ℝ) ≤ 1 / eps ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hcard4 : (Fintype.card (ExpGridIdx (eps / 4)) : ℝ) ≤ 720000 * chi eps :=
    le_trans (expGridCard_le h04 h14) (by linarith [chi_div_four_le h0 h1])
  have hcard4_sq : 1 + (Fintype.card (ExpGridIdx (eps / 4)) : ℝ) ^ 2 ≤
      5.2 * 10 ^ 11 * (chi eps) ^ 2 := by
    have hsq : (Fintype.card (ExpGridIdx (eps / 4)) : ℝ) ^ 2 ≤ (720000 * chi eps) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (ExpGridIdx (eps / 4))), chi_pos h0 h1]
    nlinarith
  have htp_le : (spDS.tree.transitPairs : ℝ) ≤
      1680000 * (tau : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity := by
    rwa [StraightPathDS.segFrechetCalls_eq] at hsp_calls
  have hspace_bound : (ds.space : ℝ) ≤
      10 ^ 18 * (tau : ℝ) * (chi eps) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity := by
    simp only [GridAllDS.space, ds]
    push_cast
    have hprod :
        (spDS.tree.transitPairs : ℝ) * (1 + (Fintype.card (ExpGridIdx (eps / 4)) : ℝ) ^ 2) ≤
        (1680000 * (tau : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity) *
          (5.2 * 10 ^ 11 * (chi eps) ^ 2) :=
      mul_le_mul htp_le hcard4_sq (by positivity) (by positivity)
    have hchi2 : 1 ≤ (chi eps) ^ 2 := by nlinarith
    have hsp_mul : (spDS.space : ℝ) ≤
        1680001 * (tau : ℝ) * (chi eps) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity := by
      have hnn : 0 ≤ (tau : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity := by positivity
      nlinarith
    nlinarith
  have hcalls_bound : (ds.segFrechetCalls : ℝ) ≤
      10 ^ 18 * (tau : ℝ) * (chi eps) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity := by
    have hle : ds.segFrechetCalls ≤ ds.space := by
      simp only [GridAllDS.segFrechetCalls, GridAllDS.space,
        StraightPathDS.segFrechetCalls_eq, StraightPathDS.space_eq]
      omega
    exact le_trans (by exact_mod_cast hle) hspace_bound
  have hsteps_bound : ∀ u v : V, (ds.querySteps u v : ℝ) ≤
      9 * 10 ^ 7 * ((tau : ℝ) / eps) * Real.sqrt P.complexity := by
    intro u v
    simp only [GridAllDS.querySteps, ds]
    push_cast
    have hNle : (subsampleCount eps : ℝ) ≤ 51 / eps := by
      unfold subsampleCount
      have hceil : (Nat.ceil (48 / eps) : ℝ) < 48 / eps + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3le : (3 : ℝ) ≤ 3 / eps := by rw [le_div_iff₀ h0]; linarith
      have hsum : 48 / eps + 3 / eps = 51 / eps := by ring
      push_cast; linarith
    have h1 : (spDS.querySteps u v : ℝ) * (1 + (subsampleCount eps : ℝ)) ≤
        (1680010 * (tau : ℝ) * Real.sqrt P.complexity) * (52 / eps) := by
      have h1le : (1 : ℝ) ≤ 1 / eps := by rw [le_div_iff₀ h0]; linarith
      have hsum : 51 / eps + 1 / eps = 52 / eps := by ring
      exact mul_le_mul (hsp_steps u v) (by linarith) (by positivity) (by positivity)
    have heq : (1680010 * (tau : ℝ) * Real.sqrt P.complexity) * (52 / eps) =
        87360520 * ((tau : ℝ) / eps) * Real.sqrt P.complexity := by ring
    have hnn : 0 ≤ ((tau : ℝ) / eps) * Real.sqrt P.complexity := by positivity
    linarith
  refine ⟨ds, ?_, hspace_bound, hcalls_bound, hsteps_bound⟩
  intro u v p q
  rcases hsp_seg u v p q with ⟨hsp_lo, hsp_hi, hsp_top⟩
  by_cases hr : P.graph.Reachable u v
  · obtain ⟨π, -, hπ⟩ := exists_optimal_isPath_segment P hr p q
    set opt := frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q)
    have hopt_nn : 0 ≤ opt := frechetDist_nonneg _ _
    have h3up := hsp_hi opt hπ
    cases hq3 : spDS.querySegment u v p q with
    | top =>
      rw [hq3] at h3up
      exact absurd h3up (not_le_of_gt (WithTop.coe_lt_top _))
    | coe r₃ =>
      rw [hq3] at hsp_lo h3up
      have hr3_lo : opt ≤ r₃ := by rw [hπ] at hsp_lo; exact WithTop.coe_le_coe.mp hsp_lo
      have hr3_hi : r₃ ≤ 3 * opt := WithTop.coe_le_coe.mp h3up
      have hds_eq : ds.query u v p q =
          if r₃ ≤ 0 then (0 : WithTop ℝ)
          else
            let N := subsampleCount eps
            minOverFinset (spDS.tree.relevantSeps u v) fun s ↦
              match freeSpaceInterval (P.pos s) p q (2 * r₃) with
              | none => ⊤
              | some (lo, hi) =>
                minOverFinset (Finset.univ : Finset (Fin N)) fun k ↦
                  let x := segmentCurve p q (subsampleParam lo hi N k)
                  max ((pairGrid u s).query p x) ((pairGrid v s).query q x) := by
        simp only [GridAllDS.query, ds, hq3]
      by_cases hr30 : r₃ ≤ 0
      · have hopteq : opt = 0 := le_antisymm (by linarith) hopt_nn
        have hqval : ds.query u v p q = (0 : WithTop ℝ) := by
          rw [hds_eq]; simp only [hr30, ↓reduceIte]
        refine ⟨by rw [hπ, hopteq, hqval, WithTop.coe_zero], fun d hd ↦ ?_,
          fun hnr ↦ absurd hr hnr⟩
        have hdeq : 0 = d := WithTop.coe_injective (by rw [← hopteq, ← hπ, hd])
        rw [hqval, ← hdeq]; simp
      · push Not at hr30
        have hnot_le0 : ¬ r₃ ≤ 0 := by linarith
        have hq_lo : (opt : WithTop ℝ) ≤ ds.query u v p q := by
          rw [hds_eq]; simp only [hnot_le0, ↓reduceIte]
          refine le_minOverFinset fun s _ ↦ ?_
          cases hI : freeSpaceInterval (P.pos s) p q (2 * r₃) with
          | none => exact le_top
          | some lh =>
            rcases lh with ⟨lo, hi⟩
            refine le_minOverFinset fun k _ ↦ ?_
            set x := segmentCurve p q (subsampleParam lo hi (subsampleCount eps) k)
            have h1' := (hpairGrid u s p x).1
            have h2' := (hpairGrid v s q x).1
            rw [minWalkFrechet_segment_reverse P s v x q] at h2'
            by_cases hus : P.graph.Reachable u s
            · by_cases hsv : P.graph.Reachable s v
              · obtain ⟨π₁, -, hπ₁⟩ := exists_optimal_isPath_segment P hus p x
                obtain ⟨π₂, -, hπ₂⟩ := exists_optimal_isPath_segment P hsv x q
                have hcat := frechetDist_ofWalk_append_segment_le P π₁ π₂ p q
                  (segmentCurve_mem_segment p q (subsampleParam lo hi (subsampleCount eps) k))
                have hle_cat : (opt : WithTop ℝ) ≤
                    max (minWalkFrechet P u s (segmentCurve p x))
                        (minWalkFrechet P s v (segmentCurve x q)) := by
                  rw [hπ₁, hπ₂, ← WithTop.coe_max, ← hπ]
                  exact le_trans (minWalkFrechet_le P (π₁.append π₂) _)
                    (WithTop.coe_le_coe.mpr hcat)
                exact le_trans hle_cat (max_le_max h1' h2')
              · have htop2 : minWalkFrechet P s v (segmentCurve x q) = ⊤ :=
                  minWalkFrechet_of_not_reachable P hsv _
                rw [htop2] at h2'
                rw [top_unique h2']; simp
            · have htop1 : minWalkFrechet P u s (segmentCurve p x) = ⊤ :=
                minWalkFrechet_of_not_reachable P hus _
              rw [htop1] at h1'
              rw [top_unique h1']; simp
        have hq_hi : ds.query u v p q ≤ (((1 + eps) * opt : ℝ) : WithTop ℝ) := by
          rw [hds_eq]; simp only [hnot_le0, ↓reduceIte]
          exact gridAll_query_pos_upper P spDS h0 h1 pairGrid hpairGrid p q π hr30 hr3_lo hr3_hi
        refine ⟨by rwa [hπ], fun d hd ↦ ?_, fun hnr ↦ absurd hr hnr⟩
        have hdeq : opt = d := WithTop.coe_injective (hπ.symm.trans hd)
        rwa [← hdeq]
  · have hq3 := hsp_top hr
    have hqtop : ds.query u v p q = ⊤ := by simp only [GridAllDS.query, ds, hq3]
    refine ⟨by rw [hqtop]; exact le_top, fun d hd ↦ ?_, fun _ ↦ hqtop⟩
    rw [minWalkFrechet_of_not_reachable P hr] at hd
    exact absurd hd WithTop.top_ne_coe

end Papers.arxiv_2407_19304
