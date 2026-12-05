module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Jaćimović and David Kalaj, "Conformal and holomorphic barycenters in hyperbolic balls",
arXiv:2410.02257, https://arxiv.org/abs/2410.02257. Original paper copyright (c) 2024
Vladimir Jaćimović and David Kalaj, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.GromovHyperbolicDomains.HyperbolicModels
public import PaperLib.Geometry.Hyperbolic.KleinBall
public import PaperLib.Geometry.Metric.CATNegOne
public import PaperLib.Geometry.Metric.CATSpace
public import PaperLib.Geometry.Metric.Hadamard
public import Papers.arxiv_2410_02257.BergmanPreliminaries
public import Papers.arxiv_2410_02257.PoincarePreliminaries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Geodesic Convexity and Curvature Geometry of Poincaré and Bergman Balls

This module formalizes Section 3.1 (Definitions 3.2 and 3.4, Propositions 3.3 and 3.5, Corollary
3.6, and
Lemma 3.7) of Vladimir Jaćimović and David Kalaj, *"Conformal and holomorphic barycenters in
hyperbolic balls"* (`arXiv:2410.02257`):

* Exact equivalence between `poincareDist` and the canonical `Metric.PoincareBall E` metric,
  inducing `TauCeti.IsGeodesicSpace` and `TauCeti.IsCATZeroSpace` instances on
  `Metric.PoincareBall E` via the rescaled hyperboloid isometry `TauCeti.hyperboloidToPoincare`.
* The Bergman unit ball carrier `BergmanUnitBall E` equipped with `bergmanDist`, explicit
  constant-speed geodesic segments `bergmanGeodesic`, `Metric.IsCATNegOneSpace`, and
  `TauCeti.IsCATZeroSpace`.
* Geodesic convexity and strict geodesic convexity (`IsGeodesicallyConvexOn`,
  `IsStrictlyGeodesicallyConvexOn`, Definition `\ref{propo32}`), uniqueness of local minima
  (Proposition 3.3, `\ref{prop}`), positive-definite Riemannian Hessian criterion (Definition 3.4
  and Proposition 3.5), stationary-point optimality (Corollary 3.6, `\ref{corr}`), and geodesic
  convexity of distance functions in `CAT(0)` spaces and hyperbolic balls (Lemma 3.7, `\ref{l1}`).
* Analytic properties of `logCoshSq t = Real.log (Real.cosh t ^ 2)`: derivatives, strict
  monotonicity on `[0, ∞)`, strict convexity, coercivity, and strict geodesic convexity of
  `x ↦ logCoshSq (dist x p)`.

## Main declarations

* `Papers.arxiv_2410_02257.poincareDist_eq_dist_poincareBall`,
  `Papers.arxiv_2410_02257.hyperboloidRescaledIsoPoincareBall`: stereographic isometry linking
  `poincareDist` to `Metric.PoincareBall E` and `TauCeti.HyperboloidSpace E`.
* `Papers.arxiv_2410_02257.BergmanUnitBall`, `Papers.arxiv_2410_02257.bergmanGeodesic`:
  Bergman unit ball metric space, explicit geodesics, `CAT(-1)` and `CAT(0)` instances.
* `Papers.arxiv_2410_02257.IsGeodesicallyConvexOn`,
  `Papers.arxiv_2410_02257.IsStrictlyGeodesicallyConvexOn`,
  `Papers.arxiv_2410_02257.IsStrictlyGeodesicallyConvexOn.subsingleton_isLocalMinOn`,
  `Papers.arxiv_2410_02257.isStrictlyGeodesicallyConvexOn_of_hessian_posDef`,
  `Papers.arxiv_2410_02257.isMinOn_of_fderiv_eq_zero_of_isStrictlyGeodesicallyConvexOn`,
  `Papers.arxiv_2410_02257.isGeodesicallyConvexOn_dist_right`: Section 3.1 geodesic convexity
  theory.
* `Papers.arxiv_2410_02257.logCoshSq`, `Papers.arxiv_2410_02257.strictConvexOn_logCoshSq`,
  `Papers.arxiv_2410_02257.isStrictlyGeodesicallyConvexOn_logCoshSq_dist_right`: properties of
  `log cosh²`.

## Source correspondence

* `\ref{propo32}` (Section 3.1): `IsGeodesicallyConvexOn`, `IsStrictlyGeodesicallyConvexOn`.
* `\ref{prop}` (Section 3.1, Proposition 3.3):
  `IsStrictlyGeodesicallyConvexOn.subsingleton_isLocalMinOn`,
  `IsStrictlyGeodesicallyConvexOn.eq_of_isLocalMinOn`.
* Definition 3.4 & Proposition 3.5 (Section 3.1): `riemannianHessianForm`,
  `IsRiemannianHessianPosDef`, `isStrictlyGeodesicallyConvexOn_of_hessian_posDef`.
* `\ref{corr}` (Section 3.1, Corollary 3.6):
  `isMinOn_of_fderiv_eq_zero_of_isStrictlyGeodesicallyConvexOn`.
* `\ref{l1}`, `\ref{w1}`, `\ref{w2}`, `\ref{w3}` (Section 3.1, Lemma 3.7):
  `isGeodesicallyConvexOn_dist_right`, `isGeodesicallyConvexOn_poincareDist_right`,
  `isGeodesicallyConvexOn_bergmanDist_right`.
-/

@[expose] public section

namespace Papers.arxiv_2410_02257

open Filter Metric Set
open scoped ComplexConjugate InnerProductSpace Topology

/-! ### Poincaré Ball Curvature and Geodesic Structure -/

section PoincareGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `poincareDist x y` agrees identically with the canonical `Metric.PoincareBall E` metric. -/
theorem poincareDist_eq_dist_poincareBall {x y : E} (hx : x ∈ ball (0 : E) 1)
    (hy : y ∈ ball (0 : E) 1) :
    poincareDist x y =
      dist (Metric.PoincareBall.ofBall ⟨x, hx⟩) (Metric.PoincareBall.ofBall ⟨y, hy⟩) := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  set u := Metric.PoincareBall.ofBall ⟨x, hx⟩
  set v := Metric.PoincareBall.ofBall ⟨y, hy⟩
  have hcosh_lhs :
      Real.cosh (2 * poincareDist x y) =
        1 + 2 * (‖x - y‖ ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))) := by
    have h2 := Real.cosh_two_mul (poincareDist x y)
    have hid := Real.cosh_sq_sub_sinh_sq (poincareDist x y)
    rw [cosh_sq_poincareDist hx' hy', poincareDenom_def] at h2 hid
    field_simp [hx1.ne', hy1.ne'] at h2 hid ⊢
    linarith
  have hcosh_rhs :
      Real.cosh (2 * dist u v) =
        1 + 2 * (‖x - y‖ ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))) := by
    have hsinh : Real.sinh (dist u v) ^ 2 =
        ‖x - y‖ ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by
      rw [Metric.PoincareBall.dist_eq, Real.sinh_arsinh, div_pow, dist_eq_norm]
      exact congrArg (fun d ↦ ‖x - y‖ ^ 2 / d) (Real.sq_sqrt (mul_nonneg hx1.le hy1.le))
    linarith [Real.cosh_two_mul (dist u v), Real.cosh_sq_sub_sinh_sq (dist u v)]
  have h2nonneg : 0 ≤ 2 * poincareDist x y :=
    mul_nonneg zero_le_two (poincareDist_nonneg hx' hy')
  have h2dist : 0 ≤ 2 * dist u v := mul_nonneg zero_le_two dist_nonneg
  have h2eq : 2 * poincareDist x y = 2 * dist u v := by
    rw [← Real.arcosh_cosh h2nonneg, ← Real.arcosh_cosh h2dist, hcosh_lhs, hcosh_rhs]
  linarith

/-- Rescaling `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` by `1 / 2` yields an exact
isometry onto `Metric.PoincareBall E`. -/
noncomputable def hyperboloidRescaledIsoPoincareBall :
    Metric.Rescaled (1 / 2) (by norm_num) (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) ≃ᵢ
      Metric.PoincareBall E where
  toEquiv := (Metric.Rescaled.homeomorph (1 / 2) (by norm_num)
    (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)).toEquiv.trans
      (PaperLib.Geometry.Hyperbolic.hyperboloidToPoincare (E := E))
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro p q
    change dist (PaperLib.Geometry.Hyperbolic.hyperboloidToPoincare p.ofRescaled)
        (PaperLib.Geometry.Hyperbolic.hyperboloidToPoincare q.ofRescaled) =
      (1 / 2) * dist p.ofRescaled q.ofRescaled
    rw [PaperLib.Geometry.Hyperbolic.dist_hyperboloidToPoincare]
    ring

/-- `Metric.PoincareBall E` is a geodesic metric space. -/
scoped instance instIsGeodesicSpacePoincareBall :
    TauCeti.IsGeodesicSpace (Metric.PoincareBall E) :=
  TauCeti.IsGeodesicSpace.of_isometryEquiv hyperboloidRescaledIsoPoincareBall

/-- `Metric.PoincareBall E` is a `CAT(0)` metric space. -/
scoped instance instIsCATZeroSpacePoincareBall :
    TauCeti.IsCATZeroSpace (Metric.PoincareBall E) := by
  have _ : TauCeti.IsCATZeroSpace (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) :=
    (inferInstance :
      Metric.IsCATNegOneSpace (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)).toIsCATZeroSpace
  exact TauCeti.IsCATZeroSpace.of_isometry hyperboloidRescaledIsoPoincareBall.symm.isometry

end PoincareGeometry

/-! ### Bergman Unit Ball Metric, Geodesics, and CAT(-1) / CAT(0) Geometry -/

section BergmanGeometry

/-- The open unit ball `B_E(0, 1)` of a complex normed space equipped with the Bergman metric. -/
@[ext]
structure BergmanUnitBall (E : Type*) [SeminormedAddCommGroup E] where
  /-- The underlying vector in `E`. -/
  val : E
  /-- Strict unit-ball membership `‖val‖ < 1`. -/
  norm_lt_one : ‖val‖ < 1

namespace BergmanUnitBall

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Reinterpret a point of `Metric.ball (0 : E) 1` as a point of `BergmanUnitBall E`. -/
def ofBall : Metric.ball (0 : E) 1 ≃ BergmanUnitBall E where
  toFun u := ⟨u.1, mem_ball_zero_iff.mp u.2⟩
  invFun u := ⟨u.val, mem_ball_zero_iff.mpr u.norm_lt_one⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- Reinterpret a point of `BergmanUnitBall E` as a point of `Metric.ball (0 : E) 1`. -/
def toBall : BergmanUnitBall E ≃ Metric.ball (0 : E) 1 := ofBall.symm

@[simp] lemma val_ofBall (u : Metric.ball (0 : E) 1) : (ofBall u).val = u.1 := rfl
@[simp] lemma val_toBall (u : BergmanUnitBall E) : (toBall u).1 = u.val := rfl
@[simp] lemma ofBall_toBall (u : BergmanUnitBall E) : ofBall (toBall u) = u := rfl
@[simp] lemma toBall_ofBall (u : Metric.ball (0 : E) 1) : toBall (ofBall u) = u := rfl

/-- The Euclidean origin `0` of `BergmanUnitBall E`. -/
def origin : BergmanUnitBall E := ⟨0, by simp⟩

@[simp] lemma val_origin : (origin : BergmanUnitBall E).val = 0 := rfl

lemma one_sub_norm_sq_pos (u : BergmanUnitBall E) : 0 < 1 - ‖u.val‖ ^ 2 := by
  nlinarith [norm_nonneg u.val, u.norm_lt_one]

end BergmanUnitBall

section BergmanMetricSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma artanh_nonneg_of_mem_Ico {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ Real.artanh x := by
  unfold Real.artanh
  have h1 : 0 < 1 - x := sub_pos.mpr hx1
  have hle : 1 ≤ (1 + x) / (1 - x) := (one_le_div h1).mpr (by linarith)
  exact Real.log_nonneg (Real.one_le_sqrt.mpr hle)

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le

/-- Triangle inequality for the Bergman distance on `ball (0 : E) 1`. -/
theorem bergmanDist_triangle {x y z : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    bergmanDist x z ≤ bergmanDist x y + bergmanDist y z := by
  have hy_ball : y ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr hy
  have hx' : ‖Complex.ballAutomorphism y x‖ < 1 :=
    mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism hy_ball (mem_ball_zero_iff.mpr hx))
  have hz' : ‖Complex.ballAutomorphism y z‖ < 1 :=
    mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism hy_ball (mem_ball_zero_iff.mpr hz))
  have h1 : bergmanDist x z =
      bergmanDist (Complex.ballAutomorphism y x) (Complex.ballAutomorphism y z) :=
    (bergmanDist_bergmanAut (LinearIsometryEquiv.refl ℂ E) hy hx hz).symm
  have h2 : bergmanDist x y = Real.artanh ‖Complex.ballAutomorphism y x‖ :=
    bergmanDist_eq_artanh hx hy
  have h3 : bergmanDist y z = Real.artanh ‖Complex.ballAutomorphism y z‖ := by
    rw [bergmanDist_comm hy hz]
    exact bergmanDist_eq_artanh hz hy
  rw [h1, h2, h3]
  set u := Complex.ballAutomorphism y x
  set v := Complex.ballAutomorphism y z
  set a := ‖u‖
  set b := ‖v‖
  have ha0 : 0 ≤ a := norm_nonneg u
  have hb0 : 0 ≤ b := norm_nonneg v
  have ha1 : 0 < 1 - a ^ 2 := by nlinarith
  have hb1 : 0 < 1 - b ^ 2 := by nlinarith
  have ha_ioo : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hx'⟩
  have hb_ioo : b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hz'⟩
  have hcosh_uv :
      Real.cosh (bergmanDist u v) = ‖1 - ⟪v, u⟫_ℂ‖ / Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) := by
    have hsq := cosh_sq_bergmanDist hx' hz'
    have hpos : 0 ≤ Real.cosh (bergmanDist u v) := (Real.cosh_pos _).le
    have hrhs :
        ‖1 - ⟪v, u⟫_ℂ‖ ^ 2 / ((1 - a ^ 2) * (1 - b ^ 2)) =
          (‖1 - ⟪v, u⟫_ℂ‖ / Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2))) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (mul_nonneg ha1.le hb1.le)]
    rw [hrhs] at hsq
    nlinarith [div_nonneg (norm_nonneg (1 - ⟪v, u⟫_ℂ))
      (Real.sqrt_nonneg ((1 - a ^ 2) * (1 - b ^ 2)))]
  have hcosh_sum :
      Real.cosh (Real.artanh a + Real.artanh b) =
        (1 + a * b) / Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) := by
    rw [Real.cosh_add, Real.cosh_artanh ha_ioo, Real.cosh_artanh hb_ioo,
      Real.sinh_artanh ha_ioo, Real.sinh_artanh hb_ioo]
    have hs1 : Real.sqrt (1 - a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr ha1).ne'
    have hs2 : Real.sqrt (1 - b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hb1).ne'
    rw [Real.sqrt_mul ha1.le]
    field_simp [hs1, hs2]
  have hnum : ‖1 - ⟪v, u⟫_ℂ‖ ≤ 1 + a * b := by
    calc ‖1 - ⟪v, u⟫_ℂ‖ ≤ ‖(1 : ℂ)‖ + ‖⟪v, u⟫_ℂ‖ := norm_sub_le 1 ⟪v, u⟫_ℂ
      _ ≤ 1 + b * a := by
        rw [norm_one]
        gcongr
        exact norm_inner_le_norm v u
      _ = 1 + a * b := by ring
  have hcosh_le : Real.cosh (bergmanDist u v) ≤ Real.cosh (Real.artanh a + Real.artanh b) := by
    rw [hcosh_uv, hcosh_sum]
    exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
  have hsum_nonneg : 0 ≤ Real.artanh a + Real.artanh b :=
    add_nonneg (artanh_nonneg_of_mem_Ico ha0 hx') (artanh_nonneg_of_mem_Ico hb0 hz')
  rw [← Real.arcosh_cosh (bergmanDist_nonneg hx' hz'), ← Real.arcosh_cosh hsum_nonneg]
  exact (Real.arcosh_le_arcosh (Real.cosh_pos _) (Real.cosh_pos _)).mpr hcosh_le

/-- `BergmanUnitBall E` is a metric space under `bergmanDist`. -/
noncomputable instance BergmanUnitBall.instMetricSpace : MetricSpace (BergmanUnitBall E) where
  dist z w := bergmanDist z.val w.val
  dist_self z := bergmanDist_self z.val
  dist_comm z w := bergmanDist_comm z.norm_lt_one w.norm_lt_one
  dist_triangle x y z := bergmanDist_triangle x.norm_lt_one y.norm_lt_one z.norm_lt_one
  edist_dist z w :=
    (ENNReal.ofReal_eq_coe_nnreal (bergmanDist_nonneg z.norm_lt_one w.norm_lt_one)).symm
  eq_of_dist_eq_zero {z w} h := BergmanUnitBall.ext
    ((bergmanDist_eq_zero_iff z.norm_lt_one w.norm_lt_one).mp h)

/-- Bergman automorphisms act as isometries on `BergmanUnitBall E`. -/
noncomputable def bergmanAutIso (U : E ≃ₗᵢ[ℂ] E) {a : E} (ha : a ∈ ball (0 : E) 1) :
    BergmanUnitBall E ≃ᵢ BergmanUnitBall E where
  toFun z := ⟨bergmanAut U a z.val, mem_ball_zero_iff.mp
    (mapsTo_bergmanAut_ball U ha (mem_ball_zero_iff.mpr z.norm_lt_one))⟩
  invFun z := ⟨Complex.ballAutomorphism a (U.symm z.val), mem_ball_zero_iff.mp
    (Complex.mapsTo_ballAutomorphism ha (by
      rw [mem_ball_zero_iff, ← dist_zero_right, ← map_zero U.symm,
        U.symm.isometry.dist_eq, dist_zero_right]
      exact z.norm_lt_one))⟩
  left_inv z := BergmanUnitBall.ext (by
    dsimp only [bergmanAut_def]
    rw [LinearIsometryEquiv.symm_apply_apply,
      ballAutomorphism_involutive (mem_ball_zero_iff.mp ha) z.norm_lt_one])
  right_inv z := BergmanUnitBall.ext (by
    have hU : ‖U.symm z.val‖ < 1 := by
      rw [← dist_zero_right, ← map_zero U.symm, U.symm.isometry.dist_eq, dist_zero_right]
      exact z.norm_lt_one
    dsimp only [bergmanAut_def]
    rw [ballAutomorphism_involutive (mem_ball_zero_iff.mp ha) hU,
      LinearIsometryEquiv.apply_symm_apply])
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro z w
    exact bergmanDist_bergmanAut U (mem_ball_zero_iff.mp ha) z.norm_lt_one w.norm_lt_one

private lemma bergmanDist_smul_ray {u : E} (hu : ‖u‖ = 1) {r s : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hs : 0 ≤ s) (hs1 : s < 1) :
    bergmanDist ((r : ℂ) • u) ((s : ℂ) • u) = |Real.artanh s - Real.artanh r| := by
  have hru : ‖(r : ℂ) • u‖ < 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr, hu, mul_one]; exact hr1
  have hsu : ‖(s : ℂ) • u‖ < 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs, hu, mul_one]; exact hs1
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have h1s : 0 < 1 - s ^ 2 := by nlinarith
  have hr_ioo : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hr1⟩
  have hs_ioo : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hs1⟩
  have hinner : ⟪(s : ℂ) • u, (r : ℂ) • u⟫_ℂ = ((s * r : ℝ) : ℂ) := by
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    simp [mul_comm]
  have hcosh_lhs :
      Real.cosh (bergmanDist ((r : ℂ) • u) ((s : ℂ) • u)) =
        (1 - r * s) / Real.sqrt ((1 - r ^ 2) * (1 - s ^ 2)) := by
    have hsq := cosh_sq_bergmanDist hru hsu
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hr, Real.norm_of_nonneg hs, hu, mul_one, mul_one, hinner] at hsq
    have h1sr : (1 : ℂ) - ((s * r : ℝ) : ℂ) = (((1 - r * s : ℝ)) : ℂ) := by
      push_cast; ring
    rw [h1sr, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)] at hsq
    have hpos : 0 ≤ Real.cosh (bergmanDist ((r : ℂ) • u) ((s : ℂ) • u)) := (Real.cosh_pos _).le
    have hrhs :
        (1 - r * s) ^ 2 / ((1 - r ^ 2) * (1 - s ^ 2)) =
          ((1 - r * s) / Real.sqrt ((1 - r ^ 2) * (1 - s ^ 2))) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (mul_nonneg h1r.le h1s.le)]
    rw [hrhs] at hsq
    nlinarith [div_nonneg (by nlinarith : 0 ≤ 1 - r * s)
      (Real.sqrt_nonneg ((1 - r ^ 2) * (1 - s ^ 2)))]
  have hcosh_rhs :
      Real.cosh |Real.artanh s - Real.artanh r| =
        (1 - r * s) / Real.sqrt ((1 - r ^ 2) * (1 - s ^ 2)) := by
    rw [Real.cosh_abs, Real.cosh_sub, Real.cosh_artanh hs_ioo, Real.cosh_artanh hr_ioo,
      Real.sinh_artanh hs_ioo, Real.sinh_artanh hr_ioo]
    have hs1' : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1r).ne'
    have hs2' : Real.sqrt (1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1s).ne'
    rw [Real.sqrt_mul h1r.le]
    field_simp [hs1', hs2']
  rw [← Real.arcosh_cosh (bergmanDist_nonneg hru hsu), ← Real.arcosh_cosh (abs_nonneg _),
    hcosh_lhs, hcosh_rhs]

/-- Constant-speed Bergman geodesic segment connecting `a` and `b` in `BergmanUnitBall E`. -/
noncomputable def bergmanGeodesic (a b : BergmanUnitBall E) (t : ℝ) : BergmanUnitBall E :=
  let v := Complex.ballAutomorphism a.val b.val
  let dir : E := @ite _ (v = 0) (Classical.dec (v = 0)) 0 (((‖v‖⁻¹ : ℝ) : ℂ) • v)
  let w : E := ((Real.tanh (t * Real.artanh ‖v‖) : ℝ) : ℂ) • dir
  ⟨Complex.ballAutomorphism a.val w, mem_ball_zero_iff.mp (by
    refine Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr a.norm_lt_one)
      (mem_ball_zero_iff.mpr ?_)
    dsimp only [w, dir]
    split_ifs with hv
    · simp
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), mul_one]
      exact Real.abs_tanh_lt_one _)⟩

@[simp] lemma val_bergmanGeodesic (a b : BergmanUnitBall E) (t : ℝ) :
    (bergmanGeodesic a b t).val =
      let v := Complex.ballAutomorphism a.val b.val
      let dir : E := @ite _ (v = 0) (Classical.dec (v = 0)) 0 (((‖v‖⁻¹ : ℝ) : ℂ) • v)
      Complex.ballAutomorphism a.val
        (((Real.tanh (t * Real.artanh ‖v‖) : ℝ) : ℂ) • dir) := rfl

/-- `bergmanGeodesic a b` is a constant-speed minimizing geodesic segment from `a` to `b`. -/
theorem isGeodesicSegment_bergmanGeodesic (a b : BergmanUnitBall E) :
    TauCeti.IsGeodesicSegment (bergmanGeodesic a b) a b := by
  classical
  set v := Complex.ballAutomorphism a.val b.val
  have hv_lt : ‖v‖ < 1 := mem_ball_zero_iff.mp
    (Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr a.norm_lt_one)
      (mem_ball_zero_iff.mpr b.norm_lt_one))
  have hv_ioo : ‖v‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg v], hv_lt⟩
  have hdist_ab : dist a b = Real.artanh ‖v‖ := by
    change bergmanDist a.val b.val = Real.artanh ‖v‖
    rw [bergmanDist_comm a.norm_lt_one b.norm_lt_one]
    exact bergmanDist_eq_artanh b.norm_lt_one a.norm_lt_one
  have h0 : bergmanGeodesic a b 0 = a := by
    apply BergmanUnitBall.ext
    simp [bergmanGeodesic]
  have h1 : bergmanGeodesic a b 1 = b := by
    apply BergmanUnitBall.ext
    dsimp only [bergmanGeodesic]
    rw [one_mul, Real.tanh_artanh hv_ioo]
    have hw : ((‖v‖ : ℂ) • (if v = 0 then (0 : E) else ((‖v‖⁻¹ : ℝ) : ℂ) • v)) = v := by
      split_ifs with hv
      · simp [hv]
      · rw [smul_smul]
        have hmul : (‖v‖ : ℂ) * ((‖v‖⁻¹ : ℝ) : ℂ) = 1 := by
          push_cast
          exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))
        rw [hmul, one_smul]
    change Complex.ballAutomorphism a.val
      ((‖v‖ : ℂ) • (if v = 0 then (0 : E) else ((‖v‖⁻¹ : ℝ) : ℂ) • v)) = b.val
    rw [hw]
    exact ballAutomorphism_involutive a.norm_lt_one b.norm_lt_one
  refine ⟨h0, h1, fun s hs t ht ↦ ?_⟩
  by_cases hv : v = 0
  · have hab : a = b := by
      apply BergmanUnitBall.ext
      have happ := congrArg (Complex.ballAutomorphism a.val) hv
      rw [ballAutomorphism_involutive a.norm_lt_one b.norm_lt_one] at happ
      simpa using happ.symm
    have hpts : ∀ u : ℝ, bergmanGeodesic a b u = a := fun u ↦ by
      apply BergmanUnitBall.ext
      dsimp only [bergmanGeodesic]
      change Complex.ballAutomorphism a.val
          (((Real.tanh (u * Real.artanh ‖v‖) : ℝ) : ℂ) •
            if v = 0 then (0 : E) else ((‖v‖⁻¹ : ℝ) : ℂ) • v) = a.val
      simp [hv]
    rw [hpts s, hpts t, hab, dist_self, mul_zero]
  · set dir : E := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hdir_norm : ‖dir‖ = 1 := by
      dsimp only [dir]
      rw [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hart : 0 ≤ Real.artanh ‖v‖ := artanh_nonneg_of_mem_Ico (norm_nonneg v) hv_lt
    have hr_nonneg : 0 ≤ Real.tanh (s * Real.artanh ‖v‖) :=
      tanh_nonneg_of_nonneg (mul_nonneg hs.1 hart)
    have hs_nonneg : 0 ≤ Real.tanh (t * Real.artanh ‖v‖) :=
      tanh_nonneg_of_nonneg (mul_nonneg ht.1 hart)
    have hr_lt : Real.tanh (s * Real.artanh ‖v‖) < 1 :=
      (abs_lt.mp (Real.abs_tanh_lt_one _)).2
    have hs_lt : Real.tanh (t * Real.artanh ‖v‖) < 1 :=
      (abs_lt.mp (Real.abs_tanh_lt_one _)).2
    have hws_lt : ‖((Real.tanh (s * Real.artanh ‖v‖) : ℝ) : ℂ) • dir‖ < 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_nonneg, hdir_norm, mul_one]
      exact hr_lt
    have hwt_lt : ‖((Real.tanh (t * Real.artanh ‖v‖) : ℝ) : ℂ) • dir‖ < 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_nonneg, hdir_norm, mul_one]
      exact hs_lt
    have hstep_s : (bergmanGeodesic a b s).val =
        bergmanAut (LinearIsometryEquiv.refl ℂ E) a.val
          (((Real.tanh (s * Real.artanh ‖v‖) : ℝ) : ℂ) • dir) := by
      dsimp only [bergmanGeodesic, bergmanAut_def]
      change Complex.ballAutomorphism a.val
          (((Real.tanh (s * Real.artanh ‖v‖) : ℝ) : ℂ) •
            if v = 0 then (0 : E) else dir) =
        Complex.ballAutomorphism a.val (((Real.tanh (s * Real.artanh ‖v‖) : ℝ) : ℂ) • dir)
      simp [hv]
    have hstep_t : (bergmanGeodesic a b t).val =
        bergmanAut (LinearIsometryEquiv.refl ℂ E) a.val
          (((Real.tanh (t * Real.artanh ‖v‖) : ℝ) : ℂ) • dir) := by
      dsimp only [bergmanGeodesic, bergmanAut_def]
      change Complex.ballAutomorphism a.val
          (((Real.tanh (t * Real.artanh ‖v‖) : ℝ) : ℂ) •
            if v = 0 then (0 : E) else dir) =
        Complex.ballAutomorphism a.val (((Real.tanh (t * Real.artanh ‖v‖) : ℝ) : ℂ) • dir)
      simp [hv]
    change bergmanDist (bergmanGeodesic a b s).val (bergmanGeodesic a b t).val = _
    rw [hstep_s, hstep_t,
      bergmanDist_bergmanAut (LinearIsometryEquiv.refl ℂ E) a.norm_lt_one hws_lt hwt_lt,
      bergmanDist_smul_ray hdir_norm hr_nonneg hr_lt hs_nonneg hs_lt,
      Real.artanh_tanh, Real.artanh_tanh, abs_sub_comm, hdist_ab, ← sub_mul, abs_mul,
      abs_of_nonneg hart]

/-- `BergmanUnitBall E` is a geodesic metric space. -/
noncomputable instance BergmanUnitBall.instIsGeodesicSpace :
    TauCeti.IsGeodesicSpace (BergmanUnitBall E) where
  exists_isGeodesicSegment a b := ⟨bergmanGeodesic a b, isGeodesicSegment_bergmanGeodesic a b⟩

/-- `BergmanUnitBall E` is a `CAT(-1)` metric space. -/
noncomputable instance BergmanUnitBall.instIsCATNegOneSpace :
    Metric.IsCATNegOneSpace (BergmanUnitBall E) where
  toIsGeodesicSpace := inferInstance
  cosh_dist_le_of_dist_eq_half {x y m} hx hy z := by
    let φ := bergmanAutIso (LinearIsometryEquiv.refl ℂ E) (mem_ball_zero_iff.mpr m.norm_lt_one)
    have hm0 : φ m = BergmanUnitBall.origin := BergmanUnitBall.ext (by
      change Complex.ballAutomorphism m.val m.val = 0
      simp)
    set x' := φ x
    set y' := φ y
    set z' := φ z
    have hx' : dist x' BergmanUnitBall.origin = dist x' y' / 2 := by
      rw [← hm0, φ.dist_eq, φ.dist_eq, hx]
    have hy' : dist BergmanUnitBall.origin y' = dist x' y' / 2 := by
      rw [← hm0, φ.dist_eq, φ.dist_eq, hy]
    have hdist_origin (w : BergmanUnitBall E) :
        dist BergmanUnitBall.origin w = Real.artanh ‖w.val‖ := by
      change bergmanDist 0 w.val = Real.artanh ‖w.val‖
      rw [bergmanDist_comm (by simp) w.norm_lt_one]
      have h0w := bergmanDist_eq_artanh w.norm_lt_one (by simp : ‖(0 : E)‖ < 1)
      have hb0 : ‖Complex.ballAutomorphism 0 w.val‖ = ‖w.val‖ := by
        rw [Complex.ballAutomorphism_def, Complex.ballProjCLM_zero]
        simp
      rw [hb0] at h0w
      exact h0w
    have hnorm_eq : ‖x'.val‖ = ‖y'.val‖ := by
      have hart : Real.artanh ‖x'.val‖ = Real.artanh ‖y'.val‖ := by
        rw [← hdist_origin x', ← hdist_origin y', dist_comm BergmanUnitBall.origin x']
        linarith
      have ht := congrArg Real.tanh hart
      rwa [Real.tanh_artanh ⟨by linarith [norm_nonneg x'.val], x'.norm_lt_one⟩,
        Real.tanh_artanh ⟨by linarith [norm_nonneg y'.val], y'.norm_lt_one⟩] at ht
    set r := ‖x'.val‖
    have hr0 : 0 ≤ r := norm_nonneg x'.val
    have hr1 : r < 1 := x'.norm_lt_one
    have hr_ioo : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hr1⟩
    have h1r : 0 < 1 - r ^ 2 := by nlinarith
    have hd_xy : dist x' y' = 2 * Real.artanh r := by
      have h2 : dist BergmanUnitBall.origin y' = Real.artanh r := by
        rw [hdist_origin y', ← hnorm_eq]
      linarith
    have hy_neg : y'.val = -x'.val := by
      have hcosh2 : Real.cosh (dist x' y') ^ 2 = ((1 + r ^ 2) / (1 - r ^ 2)) ^ 2 := by
        rw [hd_xy, Real.cosh_two_mul, Real.cosh_artanh hr_ioo, Real.sinh_artanh hr_ioo]
        have hs : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1r).ne'
        field_simp [hs]
        rw [show Real.sqrt (1 - r ^ 2) ^ 4 = (Real.sqrt (1 - r ^ 2) ^ 2) ^ 2 by ring,
          Real.sq_sqrt h1r.le]
      have hsq := cosh_sq_bergmanDist x'.norm_lt_one y'.norm_lt_one
      change Real.cosh (dist x' y') ^ 2 = _ at hsq
      rw [hcosh2, ← hnorm_eq] at hsq
      change ((1 + r ^ 2) / (1 - r ^ 2)) ^ 2 =
        ‖1 - ⟪y'.val, x'.val⟫_ℂ‖ ^ 2 / ((1 - r ^ 2) * (1 - r ^ 2)) at hsq
      have hnorm_1 : ‖1 - ⟪y'.val, x'.val⟫_ℂ‖ ^ 2 = (1 + r ^ 2) ^ 2 := by
        have hmul := congrArg (fun t : ℝ ↦ t * ((1 - r ^ 2) * (1 - r ^ 2))) hsq
        field_simp [h1r.ne'] at hmul
        exact hmul.symm
      have hcs : ‖⟪y'.val, x'.val⟫_ℂ‖ ≤ r ^ 2 := by
        calc ‖⟪y'.val, x'.val⟫_ℂ‖ ≤ ‖y'.val‖ * ‖x'.val‖ := norm_inner_le_norm _ _
          _ = r ^ 2 := by rw [← hnorm_eq]; ring
      have hre_ge : -r ^ 2 ≤ (⟪y'.val, x'.val⟫_ℂ).re := by
        have habs := Complex.abs_re_le_norm ⟪y'.val, x'.val⟫_ℂ
        linarith [(abs_le.mp (habs.trans hcs)).1]
      have hw_sq : (⟪y'.val, x'.val⟫_ℂ).re ^ 2 + (⟪y'.val, x'.val⟫_ℂ).im ^ 2 ≤ r ^ 4 := by
        have h1 := Complex.sq_norm ⟪y'.val, x'.val⟫_ℂ
        rw [Complex.normSq_apply, ← sq, ← sq] at h1
        have hcs2 : ‖⟪y'.val, x'.val⟫_ℂ‖ ^ 2 ≤ r ^ 4 := by
          calc ‖⟪y'.val, x'.val⟫_ℂ‖ ^ 2 ≤ (r ^ 2) ^ 2 :=
                sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (sq_nonneg r)])
            _ = r ^ 4 := by ring
        linarith
      have hnsq : (1 - (⟪y'.val, x'.val⟫_ℂ).re) ^ 2 + (⟪y'.val, x'.val⟫_ℂ).im ^ 2 =
          (1 + r ^ 2) ^ 2 := by
        have h1 := Complex.sq_norm (1 - ⟪y'.val, x'.val⟫_ℂ)
        rw [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
          Complex.one_im, zero_sub, neg_mul_neg, ← sq, ← sq] at h1
        linarith [hnorm_1]
      have hre_eq : (⟪y'.val, x'.val⟫_ℂ).re = -r ^ 2 := by linarith
      have hsum_norm : ‖x'.val + y'.val‖ ^ 2 = 0 := by
        rw [@norm_add_sq ℂ E _ _ _ x'.val y'.val, ← inner_conj_symm,
          RCLike.re_to_complex, Complex.conj_re, hre_eq, ← hnorm_eq]
        ring
      exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum_norm))
    have h1z : 0 < 1 - ‖z'.val‖ ^ 2 := z'.one_sub_norm_sq_pos
    have hz_ioo : ‖z'.val‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg z'.val], z'.norm_lt_one⟩
    have hdenom_pos : 0 < Real.sqrt ((1 - ‖z'.val‖ ^ 2) * (1 - r ^ 2)) :=
      Real.sqrt_pos.mpr (mul_pos h1z h1r)
    have hlhs :
        2 * Real.cosh (dist x' y' / 2) * Real.cosh (dist z' BergmanUnitBall.origin) =
          2 / Real.sqrt ((1 - ‖z'.val‖ ^ 2) * (1 - r ^ 2)) := by
      have hdz0 : dist z' BergmanUnitBall.origin = Real.artanh ‖z'.val‖ := by
        rw [dist_comm]
        exact hdist_origin z'
      rw [hd_xy, mul_div_cancel_left₀ _ two_ne_zero, Real.cosh_artanh hr_ioo, hdz0,
        Real.cosh_artanh hz_ioo, Real.sqrt_mul h1z.le]
      field_simp [(Real.sqrt_pos.mpr h1z).ne', (Real.sqrt_pos.mpr h1r).ne']
    have hzx :
        Real.cosh (dist z' x') =
          ‖1 - ⟪x'.val, z'.val⟫_ℂ‖ / Real.sqrt ((1 - ‖z'.val‖ ^ 2) * (1 - r ^ 2)) := by
      have hsq := cosh_sq_bergmanDist z'.norm_lt_one x'.norm_lt_one
      change Real.cosh (dist z' x') ^ 2 = _ at hsq
      have hrhs :
          ‖1 - ⟪x'.val, z'.val⟫_ℂ‖ ^ 2 / ((1 - ‖z'.val‖ ^ 2) * (1 - r ^ 2)) =
            (‖1 - ⟪x'.val, z'.val⟫_ℂ‖ / Real.sqrt ((1 - ‖z'.val‖ ^ 2) * (1 - r ^ 2))) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (mul_nonneg h1z.le h1r.le)]
      rw [hrhs] at hsq
      nlinarith [(Real.cosh_pos (dist z' x')).le,
        div_nonneg (norm_nonneg (1 - ⟪x'.val, z'.val⟫_ℂ)) hdenom_pos.le]
    have hzy :
        Real.cosh (dist z' y') =
          ‖1 + ⟪x'.val, z'.val⟫_ℂ‖ / Real.sqrt ((1 - ‖z'.val‖ ^ 2) * (1 - r ^ 2)) := by
      have hsq := cosh_sq_bergmanDist z'.norm_lt_one y'.norm_lt_one
      change Real.cosh (dist z' y') ^ 2 = _ at hsq
      rw [hy_neg, norm_neg, inner_neg_left, sub_neg_eq_add] at hsq
      have hrhs :
          ‖1 + ⟪x'.val, z'.val⟫_ℂ‖ ^ 2 / ((1 - ‖z'.val‖ ^ 2) * (1 - r ^ 2)) =
            (‖1 + ⟪x'.val, z'.val⟫_ℂ‖ / Real.sqrt ((1 - ‖z'.val‖ ^ 2) * (1 - r ^ 2))) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (mul_nonneg h1z.le h1r.le)]
      rw [hrhs] at hsq
      nlinarith [(Real.cosh_pos (dist z' y')).le,
        div_nonneg (norm_nonneg (1 + ⟪x'.val, z'.val⟫_ℂ)) hdenom_pos.le]
    have h0 :
        2 * Real.cosh (dist x' y' / 2) * Real.cosh (dist z' BergmanUnitBall.origin) ≤
          Real.cosh (dist z' x') + Real.cosh (dist z' y') := by
      rw [hlhs, hzx, hzy, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hdenom_pos.le
      calc (2 : ℝ) = ‖(1 - ⟪x'.val, z'.val⟫_ℂ) + (1 + ⟪x'.val, z'.val⟫_ℂ)‖ := by
            rw [sub_add_add_cancel, ← two_mul]
            norm_num
        _ ≤ ‖1 - ⟪x'.val, z'.val⟫_ℂ‖ + ‖1 + ⟪x'.val, z'.val⟫_ℂ‖ := norm_add_le _ _
    rwa [← φ.dist_eq x y, ← φ.dist_eq z m, hm0, ← φ.dist_eq z x, ← φ.dist_eq z y]

/-- `BergmanUnitBall E` is a `CAT(0)` metric space. -/
noncomputable instance BergmanUnitBall.instIsCATZeroSpace :
    TauCeti.IsCATZeroSpace (BergmanUnitBall E) :=
  (inferInstance : Metric.IsCATNegOneSpace (BergmanUnitBall E)).toIsCATZeroSpace

end BergmanMetricSpace

/-- Non-vacuity witness: `BergmanUnitBall ℂ` contains distinct points at strictly positive
Bergman distance. -/
theorem bergmanUnitBall_nontrivial_witness :
    ∃ z w : BergmanUnitBall ℂ, z ≠ w ∧ 0 < dist z w := by
  let z : BergmanUnitBall ℂ := BergmanUnitBall.origin
  let w : BergmanUnitBall ℂ := ⟨(1 / 2 : ℂ), by norm_num⟩
  have hne : z ≠ w := by
    intro h
    have hval := congrArg BergmanUnitBall.val h
    norm_num [z, w] at hval
  exact ⟨z, w, hne, dist_pos.mpr hne⟩

end BergmanGeometry

/-! ### Section 3.1: Geodesic Convexity, Hessian Criterion, and CAT(0) Distance Convexity -/

section GeodesicConvexityDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- A real-valued function `f : X → ℝ` is geodesically convex on `S : Set X` (`\ref{propo32}`) if
for every pair of distinct points `a ≠ b` in `S` and every constant-speed minimizing geodesic
segment `γ : [0, 1] → X` with `γ(0) = a` and `γ(1) = b`, we have `γ(t) ∈ S` and
`f (γ t) ≤ (1 - t) * f a + t * f b` for all `t ∈ (0, 1)`. -/
def IsGeodesicallyConvexOn (S : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃a b : X⦄ ⦃γ : ℝ → X⦄, a ∈ S → b ∈ S → a ≠ b → TauCeti.IsGeodesicSegment γ a b →
    ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 → γ t ∈ S ∧ f (γ t) ≤ (1 - t) * f a + t * f b

/-- A real-valued function `f : X → ℝ` is strictly geodesically convex on `S : Set X`
(`\ref{propo32}`) if for every pair of distinct points `a ≠ b` in `S` and every constant-speed
minimizing geodesic segment `γ : [0, 1] → X` with `γ(0) = a` and `γ(1) = b`, we have `γ(t) ∈ S` and
`f (γ t) < (1 - t) * f a + t * f b` for all `t ∈ (0, 1)`. -/
def IsStrictlyGeodesicallyConvexOn (S : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃a b : X⦄ ⦃γ : ℝ → X⦄, a ∈ S → b ∈ S → a ≠ b → TauCeti.IsGeodesicSegment γ a b →
    ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 → γ t ∈ S ∧ f (γ t) < (1 - t) * f a + t * f b

theorem IsStrictlyGeodesicallyConvexOn.isGeodesicallyConvexOn {S : Set X} {f : X → ℝ}
    (hf : IsStrictlyGeodesicallyConvexOn S f) : IsGeodesicallyConvexOn S f :=
  fun _ _ _ ha hb hab hγ _ ht ↦ ⟨(hf ha hb hab hγ ht).1, (hf ha hb hab hγ ht).2.le⟩

/-- **Proposition 3.3** (`\ref{prop}`): a strictly geodesically convex function on a subset `S`
of a geodesic metric space has no more than one local minimum on `S`, and any local minimum on `S`
is the unique global minimum on `S`. -/
theorem IsStrictlyGeodesicallyConvexOn.eq_of_isLocalMinOn [TauCeti.IsGeodesicSpace X]
    {S : Set X} {f : X → ℝ} (hf : IsStrictlyGeodesicallyConvexOn S f)
    {x z : X} (hxS : x ∈ S) (hzS : z ∈ S) (hx : IsLocalMinOn f S x) (hz : f z ≤ f x) :
    z = x := by
  by_contra hzx
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment z x
  have hcont : Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝 x) := by
    have h2 : Tendsto γ (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 x) := by
      have h1' := (hγ.continuousOn 1 ⟨zero_le_one, le_rfl⟩).mono_left
        (nhdsWithin_mono 1 Ioo_subset_Icc_self)
      rwa [hγ.target] at h1'
    exact h2.mono_left (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT zero_lt_one))
  have hx_nhds : ∀ᶠ y in 𝓝 x, y ∈ S → f x ≤ f y := eventually_nhdsWithin_iff.mp hx
  have ht_ev : ∀ᶠ t in 𝓝[<] (1 : ℝ), (γ t ∈ S → f x ≤ f (γ t)) ∧ t ∈ Ioo (0 : ℝ) 1 :=
    (hcont.eventually hx_nhds).and (Ioo_mem_nhdsLT zero_lt_one)
  obtain ⟨t, ht_imp, ht01⟩ := ht_ev.exists
  obtain ⟨htS, hlt⟩ := hf hzS hxS hzx hγ ht01
  have hle : f x ≤ f (γ t) := ht_imp htS
  have hcomb : (1 - t) * f z + t * f x ≤ f x := by
    nlinarith [ht01.1, sub_pos.mpr ht01.2]
  linarith

/-- Uniqueness of local minima on `S` (`\ref{prop}`, Proposition 3.3). -/
theorem IsStrictlyGeodesicallyConvexOn.subsingleton_isLocalMinOn [TauCeti.IsGeodesicSpace X]
    {S : Set X} {f : X → ℝ} (hf : IsStrictlyGeodesicallyConvexOn S f) :
    {x ∈ S | IsLocalMinOn f S x}.Subsingleton := by
  rintro x ⟨hxS, hx⟩ y ⟨hyS, hy⟩
  rcases le_total (f x) (f y) with hle | hle
  · exact hf.eq_of_isLocalMinOn hyS hxS hy hle
  · exact (hf.eq_of_isLocalMinOn hxS hyS hx hle).symm

/-- **Corollary 3.6** (`\ref{corr}`): if `a` is a stationary point (`fderiv ℝ f (φ a) = 0`) of a
differentiable function `f` in a chart `φ : X → E` such that `f ∘ φ` is strictly geodesically
convex on `S` and every `y ∈ S \ {a}` is joined to `a` by a geodesic segment `γ` whose chart
representation `φ ∘ γ` is right-differentiable at `0`, then `a` is the unique global minimum of
`f ∘ φ` on `S`. -/
theorem isMinOn_of_fderiv_eq_zero_of_isStrictlyGeodesicallyConvexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : X → E} {S : Set X} {f : E → ℝ}
    (hf_conv : IsStrictlyGeodesicallyConvexOn S (f ∘ φ))
    {a : X} (haS : a ∈ S)
    (hf_diff : DifferentiableAt ℝ f (φ a)) (hf_stat : fderiv ℝ f (φ a) = 0)
    (hγ_smooth : ∀ y ∈ S, y ≠ a → ∃ (γ : ℝ → X) (v : E),
      TauCeti.IsGeodesicSegment γ a y ∧ HasDerivWithinAt (φ ∘ γ) v (Ici 0) 0) :
    IsMinOn (f ∘ φ) S a := by
  intro y hyS
  change f (φ a) ≤ f (φ y)
  by_cases hya : y = a
  · subst hya; exact le_rfl
  obtain ⟨γ, v, hγ, hv⟩ := hγ_smooth y hyS hya
  have hf_diff0 : HasFDerivAt f (fderiv ℝ f (φ a)) ((φ ∘ γ) 0) := by
    simp only [Function.comp_apply, hγ.source]
    exact hf_diff.hasFDerivAt
  have hcomp : HasDerivWithinAt (f ∘ (φ ∘ γ)) (fderiv ℝ f (φ a) v) (Ici 0) 0 :=
    hf_diff0.comp_hasDerivWithinAt 0 hv
  rw [hf_stat, zero_apply] at hcomp
  have hsl0 := hasDerivWithinAt_iff_tendsto_slope.mp hcomp
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (φ (γ t)) - f (φ a))) (𝓝[>] 0) (𝓝 0) := by
    have hmono := hsl0.mono_left
      (nhdsWithin_mono (0 : ℝ)
        (show Ioi (0 : ℝ) ⊆ Ici 0 \ {0} from fun t ht ↦ ⟨le_of_lt ht, ne_of_gt ht⟩))
    refine hmono.congr fun t ↦ ?_
    simp [slope_def_field, hγ.source, div_eq_inv_mul]
  by_contra! hlt_ya
  have hneg : f (φ y) - f (φ a) < 0 := sub_neg.mpr hlt_ya
  have hev_le : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (f (φ (γ t)) - f (φ a)) ≤ f (φ y) - f (φ a) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hlt := (hf_conv haS hyS (Ne.symm hya) hγ ht).2
    dsimp only [Function.comp_apply] at hlt
    have ht_pos : 0 < t := ht.1
    rw [inv_mul_le_iff₀ ht_pos]
    linarith
  have hlim_le : (0 : ℝ) ≤ f (φ y) - f (φ a) := le_of_tendsto hsl hev_le
  linarith

/-- Unique global minimum characterization at a stationary point (`\ref{corr}`). -/
theorem eq_of_fderiv_eq_zero_of_isStrictlyGeodesicallyConvexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : X → E} {S : Set X} {f : E → ℝ}
    (hf_conv : IsStrictlyGeodesicallyConvexOn S (f ∘ φ))
    {a b : X} (haS : a ∈ S) (hbS : b ∈ S)
    (hf_diff : DifferentiableAt ℝ f (φ a)) (hf_stat : fderiv ℝ f (φ a) = 0)
    (hγ_smooth : ∀ y ∈ S, y ≠ a → ∃ (γ : ℝ → X) (v : E),
      TauCeti.IsGeodesicSegment γ a y ∧ HasDerivWithinAt (φ ∘ γ) v (Ici 0) 0)
    (hb_le : f (φ b) ≤ f (φ a)) : b = a := by
  by_contra hba
  obtain ⟨γ, _, hγ, _⟩ := hγ_smooth b hbS hba
  have hmin := isMinOn_of_fderiv_eq_zero_of_isStrictlyGeodesicallyConvexOn
    hf_conv haS hf_diff hf_stat hγ_smooth
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨htS, hlt⟩ := hf_conv haS hbS (Ne.symm hba) hγ hmid
  dsimp only [Function.comp_apply] at hlt
  have hfa_le : f (φ a) ≤ f (φ (γ (1 / 2))) := hmin htS
  linarith

end GeodesicConvexityDefs

/-! ### Definition 3.4 & Proposition 3.5: Riemannian Hessian Criterion -/

section RiemannianHessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition 3.4** (`\cite[Definition~3.3.5]{jost}`): in a coordinate chart on `E` with
Christoffel bilinear map `Γ : E →ₗ[ℝ] E →ₗ[ℝ] E`, the Riemannian Hessian bilinear form
`∇ df = D²f - df ∘ Γ` acts on `(u, v)` by `d2f u v - df (Γ u v)`. -/
def riemannianHessianForm (d2f : E →L[ℝ] E →L[ℝ] ℝ) (df : E →L[ℝ] ℝ)
    (Γ : E →ₗ[ℝ] E →ₗ[ℝ] E) (u v : E) : ℝ :=
  d2f u v - df (Γ u v)

/-- Positive definiteness of the Riemannian Hessian form `∇ df` at a point. -/
def IsRiemannianHessianPosDef (d2f : E →L[ℝ] E →L[ℝ] ℝ) (df : E →L[ℝ] ℝ)
    (Γ : E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop :=
  ∀ v : E, v ≠ 0 → 0 < riemannianHessianForm d2f df Γ v v

/-- Second derivative along a geodesic curve satisfying `γ''(t) = -Γ(γ(t))(γ'(t), γ'(t))` equals
the Riemannian Hessian evaluated on `(γ'(t), γ'(t))`. -/
theorem hasDerivAt_riemannian_along_geodesic
    {df : E → E →L[ℝ] ℝ} {d2f : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Γ : E → E →ₗ[ℝ] E →ₗ[ℝ] E} {γ γ' : ℝ → E} {t : ℝ}
    (hf2 : HasFDerivAt df (d2f (γ t)) (γ t))
    (hγ1 : HasDerivAt γ (γ' t) t)
    (hγ2 : HasDerivAt γ' (-Γ (γ t) (γ' t) (γ' t)) t) :
    HasDerivAt (fun s ↦ df (γ s) (γ' s))
      (riemannianHessianForm (d2f (γ t)) (df (γ t)) (Γ (γ t)) (γ' t) (γ' t)) t := by
  have hdf_comp : HasDerivAt (fun s ↦ df (γ s)) (d2f (γ t) (γ' t)) t :=
    hf2.comp_hasDerivAt t hγ1
  have happ := hdf_comp.clm_apply hγ2
  refine happ.congr_deriv ?_
  simp [riemannianHessianForm, sub_eq_add_neg]

end RiemannianHessian

section RiemannianHessianCriterion

/-- **Proposition 3.5**: if `f` has positive-definite Riemannian Hessian `∇ df` in a chart
`φ : X → E` along every non-degenerate geodesic segment `γ : [0, 1] → X` connecting distinct
points `a ≠ b` in `S`, then `f ∘ φ` is strictly geodesically convex on `S`. -/
theorem isStrictlyGeodesicallyConvexOn_of_hessian_posDef
    {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : X → E} {S : Set X} {f : E → ℝ}
    {df : E → E →L[ℝ] ℝ} {d2f : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Γ : E → E →ₗ[ℝ] E →ₗ[ℝ] E}
    (hpos : ∀ x ∈ S, IsRiemannianHessianPosDef (d2f (φ x)) (df (φ x)) (Γ (φ x)))
    (hgeo : ∀ ⦃a b : X⦄ ⦃γ : ℝ → X⦄, a ∈ S → b ∈ S → a ≠ b →
      TauCeti.IsGeodesicSegment γ a b →
        (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ S) ∧
        ContinuousOn (f ∘ φ ∘ γ) (Icc (0 : ℝ) 1) ∧
        ∃ γ' : ℝ → E, ∀ t ∈ Ioo (0 : ℝ) 1,
          γ' t ≠ 0 ∧ HasFDerivAt f (df (φ (γ t))) (φ (γ t)) ∧
          HasFDerivAt df (d2f (φ (γ t))) (φ (γ t)) ∧
          HasDerivAt (φ ∘ γ) (γ' t) t ∧
          HasDerivAt γ' (-Γ (φ (γ t)) (γ' t) (γ' t)) t) :
    IsStrictlyGeodesicallyConvexOn S (f ∘ φ) := by
  intro a b γ ha hb hab hγ t ht
  obtain ⟨hγS, hcont, γ', hdata⟩ := hgeo ha hb hab hγ
  refine ⟨hγS t ht, ?_⟩
  have hd1 : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun u ↦ f (φ (γ u))) (df (φ (γ s)) (γ' s)) s := fun s hs ↦
    let ⟨_, hf1, _, hγ1, _⟩ := hdata s hs
    hf1.comp_hasDerivAt s hγ1
  have hd2 : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun u ↦ df (φ (γ u)) (γ' u))
        (riemannianHessianForm (d2f (φ (γ s))) (df (φ (γ s))) (Γ (φ (γ s))) (γ' s) (γ' s)) s :=
    fun s hs ↦
    let ⟨_, _, hf2, hγ1, hγ2⟩ := hdata s hs
    hasDerivAt_riemannian_along_geodesic hf2 hγ1 hγ2
  have hsc : StrictConvexOn ℝ (Icc (0 : ℝ) 1) (fun u ↦ f (φ (γ u))) := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1) hcont (fun s hs ↦ ?_)
    have hs' := interior_Icc (a := (0 : ℝ)) (b := 1) ▸ hs
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    have hev_eq : deriv (fun u ↦ f (φ (γ u))) =ᶠ[𝓝 s] fun u ↦ df (φ (γ u)) (γ' u) := by
      filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with u hu
      exact (hd1 u hu).deriv
    rw [hev_eq.deriv_eq, (hd2 s hs').deriv]
    let ⟨hv_ne, _, _, _, _⟩ := hdata s hs'
    exact hpos (γ s) (hγS s hs') (γ' s) hv_ne
  have h01 : (0 : ℝ) ≠ 1 := zero_ne_one
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hcomb : (1 - t) + t = 1 := sub_add_cancel 1 t
  have hlt := hsc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    h01 h1t_pos ht.1 hcomb
  simpa [Function.comp_apply, hγ.source, hγ.target] using hlt

/-- Christoffel symbol bilinear map `Γ(x)(u, v) = (2x / (1 - x²)) u v` of the 1D Poincaré ball
metric `ds² = dx² / (1 - x²)²` on `(-1, 1)`. -/
noncomputable def poincareBallRealChristoffel (x : ℝ) : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ :=
  (2 * x / (1 - x ^ 2)) • LinearMap.mul ℝ ℝ

/-- Explicit witness that `poincareBallRealChristoffel` is genuinely non-flat (`Γ ≠ 0`). -/
theorem poincareBallRealChristoffel_nonflat :
    poincareBallRealChristoffel (1 / 2) 1 1 ≠ 0 := by
  simp only [poincareBallRealChristoffel, LinearMap.smul_apply, LinearMap.mul_apply',
    smul_eq_mul]
  norm_num

private lemma sinh_abs_eq (x : ℝ) : Real.sinh |x| = |Real.sinh x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx)]
  · rw [abs_of_nonpos hx, Real.sinh_neg,
      abs_of_nonpos (Real.sinh_nonpos_iff.mpr hx)]

private lemma dist_poincareBall_real (p q : Metric.PoincareBall ℝ) :
    dist p q = |Real.artanh q.toBall.1 - Real.artanh p.toBall.1| := by
  set x : ℝ := p.toBall.1
  set y : ℝ := q.toBall.1
  have hx_lt : |x| < 1 := by
    simpa [x, Real.norm_eq_abs] using Metric.PoincareBall.norm_lt_one p
  have hy_lt : |y| < 1 := by
    simpa [y, Real.norm_eq_abs] using Metric.PoincareBall.norm_lt_one q
  have hx_ioo : x ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hx_lt
  have hy_ioo : y ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hy_lt
  have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx_ioo.1, hx_ioo.2]
  have hy1 : 0 < 1 - y ^ 2 := by nlinarith [hy_ioo.1, hy_ioo.2]
  have hsinh :
      Real.sinh |Real.artanh y - Real.artanh x| =
        dist p.1 q.1 / Real.sqrt ((1 - ‖p.1‖ ^ 2) * (1 - ‖q.1‖ ^ 2)) := by
    rw [sinh_abs_eq, Real.sinh_sub, Real.sinh_artanh hy_ioo, Real.cosh_artanh hx_ioo,
      Real.cosh_artanh hy_ioo, Real.sinh_artanh hx_ioo]
    have hsqrt_x : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hx1
    have hsqrt_y : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hy1
    have hcombine :
        y / Real.sqrt (1 - y ^ 2) * (1 / Real.sqrt (1 - x ^ 2)) -
            1 / Real.sqrt (1 - y ^ 2) * (x / Real.sqrt (1 - x ^ 2)) =
          (y - x) / Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)) := by
      rw [Real.sqrt_mul hx1.le]
      field_simp [hsqrt_x.ne', hsqrt_y.ne']
    rw [hcombine, abs_div, abs_of_pos (Real.sqrt_pos.mpr (mul_pos hx1 hy1))]
    have hxy : |y - x| = dist p.1 q.1 := by
      rw [Real.dist_eq, abs_sub_comm]
      rfl
    have hnx : ‖p.1‖ ^ 2 = x ^ 2 := by
      change ‖x‖ ^ 2 = x ^ 2
      rw [Real.norm_eq_abs, sq_abs]
    have hny : ‖q.1‖ ^ 2 = y ^ 2 := by
      change ‖y‖ ^ 2 = y ^ 2
      rw [Real.norm_eq_abs, sq_abs]
    rw [hxy, hnx, hny]
  rw [Metric.PoincareBall.dist_eq, ← hsinh, Real.arsinh_sinh]

private noncomputable def poincareBallRealGeodesic (a b : Metric.PoincareBall ℝ) (t : ℝ) :
    Metric.PoincareBall ℝ :=
  Metric.PoincareBall.ofBall
    ⟨Real.tanh ((1 - t) * Real.artanh a.toBall.1 + t * Real.artanh b.toBall.1),
      mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs]; exact Real.abs_tanh_lt_one _)⟩

private lemma isGeodesicSegment_poincareBallRealGeodesic (a b : Metric.PoincareBall ℝ) :
    TauCeti.IsGeodesicSegment (poincareBallRealGeodesic a b) a b := by
  have ha_ioo : a.toBall.1 ∈ Ioo (-1 : ℝ) 1 :=
    abs_lt.mp (by simpa [Real.norm_eq_abs] using Metric.PoincareBall.norm_lt_one a)
  have hb_ioo : b.toBall.1 ∈ Ioo (-1 : ℝ) 1 :=
    abs_lt.mp (by simpa [Real.norm_eq_abs] using Metric.PoincareBall.norm_lt_one b)
  refine ⟨?_, ?_, fun s _ t _ ↦ ?_⟩
  · apply Metric.PoincareBall.toBall.injective
    apply Subtype.ext
    simp only [poincareBallRealGeodesic, Metric.PoincareBall.toBall_ofBall, sub_zero, one_mul,
      zero_mul, add_zero]
    exact Real.tanh_artanh ha_ioo
  · apply Metric.PoincareBall.toBall.injective
    apply Subtype.ext
    simp only [poincareBallRealGeodesic, Metric.PoincareBall.toBall_ofBall, sub_self, zero_mul,
      one_mul, zero_add]
    exact Real.tanh_artanh hb_ioo
  · rw [dist_poincareBall_real, dist_poincareBall_real]
    simp only [poincareBallRealGeodesic, Metric.PoincareBall.toBall_ofBall, Real.artanh_tanh]
    have hsub :
        ((1 - t) * Real.artanh a.toBall.1 + t * Real.artanh b.toBall.1) -
            ((1 - s) * Real.artanh a.toBall.1 + s * Real.artanh b.toBall.1) =
          (t - s) * (Real.artanh b.toBall.1 - Real.artanh a.toBall.1) := by ring
    rw [hsub, abs_mul, abs_sub_comm t s]

/-- Unconditional non-vacuity witness for Proposition 3.5 on the genuinely curved (`Γ ≠ 0`) 1D
Poincaré ball `Metric.PoincareBall ℝ`: the hyperbolic potential `p ↦ -log (1 - p²)` is strictly
geodesically convex on `Set.univ`, proved directly via
`isStrictlyGeodesicallyConvexOn_of_hessian_posDef` with Christoffel symbol
`poincareBallRealChristoffel`. -/
theorem isStrictlyGeodesicallyConvexOn_neg_log_one_sub_sq_poincareBall_real :
    IsStrictlyGeodesicallyConvexOn (Set.univ : Set (Metric.PoincareBall ℝ))
      (fun p ↦ -Real.log (1 - p.toBall.1 ^ 2)) := by
  let φ : Metric.PoincareBall ℝ → ℝ := fun p ↦ p.toBall.1
  let f : ℝ → ℝ := fun x ↦ -Real.log (1 - x ^ 2)
  let df : ℝ → ℝ →L[ℝ] ℝ :=
    fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * x / (1 - x ^ 2))
  let d2f : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun x ↦
    ContinuousLinearMap.toSpanSingleton ℝ
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2))
  let Γ := poincareBallRealChristoffel
  have h1sub_pos : ∀ x : ℝ, |x| < 1 → 0 < 1 - x ^ 2 := fun x hx ↦ by
    have h := abs_lt.mp hx; nlinarith
  have hdf_at : ∀ x : ℝ, |x| < 1 → HasFDerivAt f (df x) x := fun x hx ↦ by
    have h1 : 0 < 1 - x ^ 2 := h1sub_pos x hx
    have hd_sub : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-(2 * x)) x := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      have h := (hasDerivAt_const x (1 : ℝ)).sub hsq
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hd_f : HasDerivAt f (2 * x / (1 - x ^ 2)) x := by
      have hlog := (hd_sub.log h1.ne').neg
      exact (hlog.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact hasDerivAt_iff_hasFDerivAt.mp hd_f
  have hd2f_at : ∀ x : ℝ, |x| < 1 → HasFDerivAt df (d2f x) x := fun x hx ↦ by
    have h1 : 0 < 1 - x ^ 2 := h1sub_pos x hx
    have hd_num : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hd_den : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-(2 * x)) x := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      have h := (hasDerivAt_const x (1 : ℝ)).sub hsq
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hd_q : HasDerivAt (fun y : ℝ ↦ 2 * y / (1 - y ^ 2))
        (2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2) x := by
      have hdiv := (hd_num.div hd_den h1.ne').congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      refine hdiv.congr_deriv ?_
      field_simp [h1.ne']
      ring
    have hdf_eq : df = fun y : ℝ ↦ (2 * y / (1 - y ^ 2)) •
        ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) := by
      funext y
      ext
      simp [df]
    have hd_clm : HasDerivAt df (ContinuousLinearMap.toSpanSingleton ℝ
        (2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2)) x := by
      rw [hdf_eq]
      have hsmul := hd_q.smul_const (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))
      convert hsmul using 1
      ext
      simp
    exact hasDerivAt_iff_hasFDerivAt.mp hd_clm
  refine isStrictlyGeodesicallyConvexOn_of_hessian_posDef (φ := φ) (f := f)
    (df := df) (d2f := d2f) (Γ := Γ) ?_ ?_
  · intro p _ v hv
    have hp : |p.1| < 1 := by
      simpa [Real.norm_eq_abs] using Metric.PoincareBall.norm_lt_one p
    have h1 : 0 < 1 - p.1 ^ 2 := h1sub_pos p.1 hp
    have hhess :
        riemannianHessianForm (d2f (φ p)) (df (φ p)) (Γ (φ p)) v v =
          (2 / (1 - p.1 ^ 2)) * v ^ 2 := by
      dsimp only [riemannianHessianForm, d2f, df, Γ, φ, poincareBallRealChristoffel]
      simp
      field_simp [h1.ne']
      ring
    rw [hhess]
    exact mul_pos (div_pos zero_lt_two h1) (sq_pos_of_ne_zero hv)
  · intro a b γ _ _ hab hγ
    let α : ℝ := Real.artanh a.toBall.1
    let β : ℝ := Real.artanh b.toBall.1
    let c : ℝ := β - α
    let σ := poincareBallRealGeodesic a b
    have hσ : TauCeti.IsGeodesicSegment σ a b := isGeodesicSegment_poincareBallRealGeodesic a b
    have heq_Icc : ∀ t ∈ Icc (0 : ℝ) 1, γ t = σ t := fun t ht ↦ by
      rw [hγ.eq_catZeroGeodesic ht, hσ.eq_catZeroGeodesic ht]
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hαβ : α = β := (sub_eq_zero.mp hc0).symm
      have ha_ioo : a.toBall.1 ∈ Ioo (-1 : ℝ) 1 :=
        abs_lt.mp (by simpa [Real.norm_eq_abs] using Metric.PoincareBall.norm_lt_one a)
      have hb_ioo : b.toBall.1 ∈ Ioo (-1 : ℝ) 1 :=
        abs_lt.mp (by simpa [Real.norm_eq_abs] using Metric.PoincareBall.norm_lt_one b)
      have htanh := congrArg Real.tanh hαβ
      rw [Real.tanh_artanh ha_ioo, Real.tanh_artanh hb_ioo] at htanh
      exact hab (Metric.PoincareBall.toBall.injective (Subtype.ext htanh))
    have hcont_σ : Continuous (f ∘ φ ∘ σ) := by
      have hθ : Continuous (fun t : ℝ ↦ (1 - t) * α + t * β) := by fun_prop
      have htanh_cont : Continuous Real.tanh :=
        continuous_iff_continuousAt.mpr fun x ↦ (Real.hasDerivAt_tanh x).continuousAt
      have hu : Continuous (fun t : ℝ ↦ Real.tanh ((1 - t) * α + t * β)) :=
        htanh_cont.comp hθ
      have harg : Continuous (fun t : ℝ ↦ 1 - Real.tanh ((1 - t) * α + t * β) ^ 2) :=
        continuous_const.sub (hu.pow 2)
      have hne : ∀ t : ℝ, 1 - Real.tanh ((1 - t) * α + t * β) ^ 2 ≠ 0 := fun t ↦
        (h1sub_pos _ (Real.abs_tanh_lt_one _)).ne'
      exact (harg.log hne).neg
    have hcont : ContinuousOn (f ∘ φ ∘ γ) (Icc (0 : ℝ) 1) :=
      hcont_σ.continuousOn.congr fun t ht ↦ by
        simp only [Function.comp_apply, heq_Icc t ht]
    refine ⟨fun _ _ ↦ mem_univ _, hcont,
      fun t ↦ c * (1 - Real.tanh ((1 - t) * α + t * β) ^ 2), fun t ht ↦ ?_⟩
    set θ : ℝ := (1 - t) * α + t * β
    set u : ℝ := Real.tanh θ
    have hu_abs : |u| < 1 := Real.abs_tanh_lt_one θ
    have hu1 : 0 < 1 - u ^ 2 := h1sub_pos u hu_abs
    have hγt : φ (γ t) = u := by
      rw [heq_Icc t (Ioo_subset_Icc_self ht)]
      rfl
    have hθ_deriv : HasDerivAt (fun s : ℝ ↦ (1 - s) * α + s * β) c t := by
      have h1 := (hasDerivAt_const t α).add ((hasDerivAt_id t).mul_const c)
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * α + s * β) (0 + 1 * c) t :=
        h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
          change (1 - s) * α + s * β = α + s * c
          dsimp only [c]
          ring)
      exact h2.congr_deriv (by ring)
    have htanh_deriv : HasDerivAt Real.tanh (1 - u ^ 2) θ := by
      have hcosh : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
      refine (Real.hasDerivAt_tanh θ).congr_deriv ?_
      dsimp only [u]
      rw [Real.tanh_eq_sinh_div_cosh, div_pow]
      have hid := Real.cosh_sq_sub_sinh_sq θ
      field_simp [hcosh]
      linarith
    have hu_deriv : HasDerivAt (fun s : ℝ ↦ Real.tanh ((1 - s) * α + s * β))
        (c * (1 - u ^ 2)) t := by
      have hcomp := htanh_deriv.comp t hθ_deriv
      refine hcomp.congr_deriv ?_
      ring
    have hγ_deriv : HasDerivAt (φ ∘ γ) (c * (1 - u ^ 2)) t := by
      refine hu_deriv.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      simp only [Function.comp_apply, heq_Icc s (Ioo_subset_Icc_self hs)]
      rfl
    have hγ'_deriv : HasDerivAt (fun s : ℝ ↦ c * (1 - Real.tanh ((1 - s) * α + s * β) ^ 2))
        (-Γ (φ (γ t)) (c * (1 - u ^ 2)) (c * (1 - u ^ 2))) t := by
      have hu_sq : HasDerivAt (fun s : ℝ ↦ Real.tanh ((1 - s) * α + s * β) ^ 2)
          (2 * u * (c * (1 - u ^ 2))) t := by
        have hpow := (hasDerivAt_pow 2 u).comp t hu_deriv
        refine hpow.congr_deriv ?_
        ring
      have hsub := (((hasDerivAt_const t (1 : ℝ)).sub hu_sq).const_mul c).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      refine hsub.congr_deriv ?_
      rw [hγt]
      simp only [Γ, poincareBallRealChristoffel, LinearMap.smul_apply, LinearMap.mul_apply',
        smul_eq_mul]
      field_simp [hu1.ne']
      ring
    refine ⟨mul_ne_zero hc_ne hu1.ne', ?_, ?_, hγ_deriv, hγ'_deriv⟩
    · rw [hγt]; exact hdf_at u hu_abs
    · rw [hγt]; exact hd2f_at u hu_abs

/-- Non-vacuity witness for Corollary 3.6 on the genuinely curved 1D Poincaré ball
`Metric.PoincareBall ℝ`: the origin is the unique global minimum of `p ↦ -log (1 - p²)`. -/
theorem isMinOn_neg_log_one_sub_sq_poincareBall_real :
    IsMinOn (fun p : Metric.PoincareBall ℝ ↦ -Real.log (1 - p.toBall.1 ^ 2)) Set.univ
      (Metric.PoincareBall.ofBall ⟨0, by simp⟩) := by
  let φ : Metric.PoincareBall ℝ → ℝ := fun p ↦ p.toBall.1
  let f : ℝ → ℝ := fun x ↦ -Real.log (1 - x ^ 2)
  let a : Metric.PoincareBall ℝ := Metric.PoincareBall.ofBall ⟨0, by simp⟩
  have hdf0 : HasDerivAt f 0 (φ a) := by
    have ha0 : φ a = 0 := rfl
    rw [ha0]
    have hd_sub : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (0 : ℝ) 0 := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (0 : ℝ) 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ))
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hsq
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hlog := (hd_sub.log (by norm_num)).neg
    exact (hlog.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
  have hf_diff : DifferentiableAt ℝ f (φ a) := hdf0.differentiableAt
  have hf_stat : fderiv ℝ f (φ a) = 0 := by
    have hfderiv : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)) (φ a) :=
      hasDerivAt_iff_hasFDerivAt.mp hdf0
    rw [hfderiv.fderiv]
    ext
    simp
  refine isMinOn_of_fderiv_eq_zero_of_isStrictlyGeodesicallyConvexOn (φ := φ) (f := f)
    isStrictlyGeodesicallyConvexOn_neg_log_one_sub_sq_poincareBall_real (mem_univ a)
    hf_diff hf_stat ?_
  intro y _ _
  refine ⟨poincareBallRealGeodesic a y, Real.artanh y.toBall.1,
    isGeodesicSegment_poincareBallRealGeodesic a y, ?_⟩
  have ha0 : Real.artanh a.toBall.1 = 0 := by
    change Real.artanh (0 : ℝ) = 0
    simp [Real.artanh]
  have hθ : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.artanh a.toBall.1 + s * Real.artanh y.toBall.1)
      (Real.artanh y.toBall.1) 0 := by
    rw [ha0]
    have hlin : HasDerivAt (fun s : ℝ ↦ s * Real.artanh y.toBall.1) (Real.artanh y.toBall.1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.artanh y.toBall.1)
    refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    ring
  have htanh0 : HasDerivAt Real.tanh 1 ((1 - (0 : ℝ)) * Real.artanh a.toBall.1 +
      (0 : ℝ) * Real.artanh y.toBall.1) := by
    rw [ha0]
    simpa using Real.hasDerivAt_tanh 0
  have hcomp : HasDerivAt (φ ∘ poincareBallRealGeodesic a y) (Real.artanh y.toBall.1) 0 := by
    have h1 := (htanh0.comp 0 hθ).congr_deriv (one_mul _)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    simp [φ, poincareBallRealGeodesic]
  exact hcomp.hasDerivWithinAt

end RiemannianHessianCriterion

/-! ### Lemma 3.7 (`\ref{l1}`): Geodesic Convexity of Distance in CAT(0) and Hyperbolic Balls -/

section DistanceGeodesicConvexity

/-- **Lemma 3.7** (`\ref{l1}`, via `\ref{w1}`–`\ref{w3}`): in any `CAT(0)` pseudometric space
(and in particular in negatively curved spaces), the distance function `x ↦ dist x p` is
geodesically convex on `Set.univ`. -/
theorem isGeodesicallyConvexOn_dist_right {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsCATZeroSpace X] (p : X) :
    IsGeodesicallyConvexOn Set.univ (fun x ↦ dist x p) := by
  intro a b γ _ _ _ hγ t ht
  refine ⟨mem_univ _, ?_⟩
  have ht0 : 0 ≤ t := ht.1.le
  have ht1 : 0 ≤ 1 - t := (sub_pos.mpr ht.2).le
  have hcat := (TauCeti.isCATZeroSpace_iff_dist_sq_le.mp ‹TauCeti.IsCATZeroSpace X›)
    hγ p t ⟨ht0, ht.2.le⟩
  have htri : (dist p a - dist p b) ^ 2 ≤ dist a b ^ 2 := by
    have habs : |dist a p - dist b p| ≤ dist a b := abs_dist_sub_le a b p
    rw [dist_comm a p, dist_comm b p] at habs
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg dist_nonneg])
  have hw3 :
      (1 - t) * dist p a ^ 2 + t * dist p b ^ 2 - t * (1 - t) * dist a b ^ 2 ≤
        ((1 - t) * dist p a + t * dist p b) ^ 2 := by
    have hprod : 0 ≤ t * (1 - t) * (dist a b ^ 2 - (dist p a - dist p b) ^ 2) :=
      mul_nonneg (mul_nonneg ht0 ht1) (sub_nonneg.mpr htri)
    linarith [show ((1 - t) * dist p a + t * dist p b) ^ 2 -
        ((1 - t) * dist p a ^ 2 + t * dist p b ^ 2 -
          t * (1 - t) * (dist p a - dist p b) ^ 2) = 0 by ring]
  have hsq_le : dist p (γ t) ^ 2 ≤ ((1 - t) * dist p a + t * dist p b) ^ 2 :=
    hcat.trans hw3
  have hrhs_nonneg : 0 ≤ (1 - t) * dist p a + t * dist p b := by positivity
  change dist (γ t) p ≤ (1 - t) * dist a p + t * dist b p
  rw [dist_comm (γ t) p, dist_comm a p, dist_comm b p]
  nlinarith [dist_nonneg (x := p) (y := γ t)]

/-- Lemma 3.7 (`\ref{l1}`) for the Poincaré distance on `Metric.PoincareBall E`. -/
theorem isGeodesicallyConvexOn_poincareDist_right
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Metric.PoincareBall E) :
    IsGeodesicallyConvexOn Set.univ (fun x : Metric.PoincareBall E ↦ dist x p) :=
  isGeodesicallyConvexOn_dist_right p

/-- Lemma 3.7 (`\ref{l1}`) for the Bergman distance on `BergmanUnitBall E`. -/
theorem isGeodesicallyConvexOn_bergmanDist_right
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (q : BergmanUnitBall E) :
    IsGeodesicallyConvexOn Set.univ (fun z : BergmanUnitBall E ↦ dist z q) :=
  isGeodesicallyConvexOn_dist_right q

end DistanceGeodesicConvexity

/-! ### Analytic Properties of `log cosh²` and Strict Convexity of Hyperbolic Potentials -/

section LogCoshSq

/-- The radial hyperbolic potential kernel `log cosh² t = log (cosh² t)`. -/
noncomputable def logCoshSq (t : ℝ) : ℝ :=
  Real.log (Real.cosh t ^ 2)

lemma logCoshSq_def (t : ℝ) : logCoshSq t = Real.log (Real.cosh t ^ 2) := rfl

lemma logCoshSq_eq_two_mul_log_cosh (t : ℝ) : logCoshSq t = 2 * Real.log (Real.cosh t) := by
  rw [logCoshSq_def, Real.log_pow]
  norm_num

@[simp] lemma logCoshSq_zero : logCoshSq 0 = 0 := by
  simp [logCoshSq_def]

lemma logCoshSq_nonneg (t : ℝ) : 0 ≤ logCoshSq t := by
  rw [logCoshSq_eq_two_mul_log_cosh]
  exact mul_nonneg zero_le_two (Real.log_nonneg (Real.one_le_cosh t))

lemma hasDerivAt_logCoshSq (t : ℝ) : HasDerivAt logCoshSq (2 * Real.tanh t) t := by
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hd : HasDerivAt (fun s ↦ 2 * Real.log (Real.cosh s)) (2 * (Real.sinh t / Real.cosh t)) t :=
    ((Real.hasDerivAt_cosh t).log hc).const_mul 2
  have heq : (fun s ↦ 2 * Real.log (Real.cosh s)) = logCoshSq :=
    funext fun s ↦ (logCoshSq_eq_two_mul_log_cosh s).symm
  rw [heq, ← Real.tanh_eq_sinh_div_cosh] at hd
  exact hd

lemma hasDerivAt_deriv_logCoshSq (t : ℝ) :
    HasDerivAt (fun s ↦ 2 * Real.tanh s) (2 * (Real.cosh t)⁻¹ ^ 2) t := by
  have ht : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := Real.hasDerivAt_tanh t
  have hinv : 1 / Real.cosh t ^ 2 = (Real.cosh t)⁻¹ ^ 2 := by rw [one_div, inv_pow]
  rw [hinv] at ht
  exact ht.const_mul 2

/-- `logCoshSq` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_logCoshSq : StrictMonoOn logCoshSq (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t _ ↦ (hasDerivAt_logCoshSq t).continuousAt.continuousWithinAt)
    (fun t ht ↦ ?_)
  rw [interior_Ici] at ht
  rw [(hasDerivAt_logCoshSq t).deriv, Real.tanh_eq_sinh_div_cosh]
  exact mul_pos zero_lt_two (div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos t))

/-- `logCoshSq` is strictly convex on `ℝ` (`(log cosh² t)'' = 2 sech² t > 0`). -/
theorem strictConvexOn_logCoshSq : StrictConvexOn ℝ univ logCoshSq := by
  refine strictConvexOn_of_deriv2_pos convex_univ
    (fun t _ ↦ (hasDerivAt_logCoshSq t).continuousAt.continuousWithinAt)
    (fun t _ ↦ ?_)
  have hd1 : deriv logCoshSq = fun s ↦ 2 * Real.tanh s :=
    funext fun s ↦ (hasDerivAt_logCoshSq s).deriv
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [hd1, (hasDerivAt_deriv_logCoshSq t).deriv]
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  positivity

/-- Coercivity `log cosh² t → +∞` as `t → +∞`. -/
theorem tendsto_logCoshSq_atTop : Tendsto logCoshSq atTop atTop := by
  have hge : ∀ t : ℝ, 2 * (t - Real.log 2) ≤ logCoshSq t := fun t ↦ by
    rw [logCoshSq_eq_two_mul_log_cosh]
    have hexp : Real.exp t / 2 ≤ Real.cosh t := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-t)]
    have hlog := Real.log_le_log (by positivity) hexp
    rw [Real.log_div (Real.exp_ne_zero t) two_ne_zero, Real.log_exp] at hlog
    linarith
  refine tendsto_atTop_mono hge ?_
  exact Tendsto.const_mul_atTop zero_lt_two
    (tendsto_id.atTop_add tendsto_const_nhds)

/-- Identity connecting `-log ((1 - ‖x‖²)(1 - ‖y‖²) / ρ(x, y))` to `log cosh² d_h(x, y)`. -/
theorem logCoshSq_poincareDist_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    logCoshSq (poincareDist x y) =
      -Real.log ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / poincareDenom x y) := by
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hd : 0 < poincareDenom x y := poincareDenom_pos hx hy
  rw [logCoshSq_def, cosh_sq_poincareDist hx hy, ← Real.log_inv, inv_div]

/-- Identity connecting `-log ((1 - ‖z‖²)(1 - ‖w‖²) / |1 - ⟪z, w⟫|²)` to `log cosh² d_B(z, w)`. -/
theorem logCoshSq_bergmanDist_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {z w : E} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    logCoshSq (bergmanDist z w) =
      -Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - ⟪z, w⟫_ℂ‖ ^ 2) := by
  have hz1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hw1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h1zw : 1 - ⟪w, z⟫_ℂ ≠ 0 := by
    intro h0
    have h1 : ⟪w, z⟫_ℂ = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖⟪w, z⟫_ℂ‖ < 1 :=
      (norm_inner_le_norm w z).trans_lt (by nlinarith [norm_nonneg w, norm_nonneg z])
    rw [h1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hnorm_symm : ‖1 - ⟪w, z⟫_ℂ‖ = ‖1 - ⟪z, w⟫_ℂ‖ := by
    have hconj : starRingEnd ℂ (1 - ⟪w, z⟫_ℂ) = 1 - ⟪z, w⟫_ℂ := by
      simp [inner_conj_symm]
    rw [← hconj, Complex.norm_conj]
  rw [logCoshSq_def, cosh_sq_bergmanDist hz hw, hnorm_symm, ← Real.log_inv, inv_div]

/-- In any `CAT(0)` metric space `X`, `x ↦ logCoshSq (dist x p)` is strictly geodesically
convex on `Set.univ`. -/
theorem isStrictlyGeodesicallyConvexOn_logCoshSq_dist_right
    {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] (p : X) :
    IsStrictlyGeodesicallyConvexOn Set.univ (fun x ↦ logCoshSq (dist x p)) := by
  intro a b γ _ _ hab hγ t ht
  refine ⟨mem_univ _, ?_⟩
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hdist_le := (isGeodesicallyConvexOn_dist_right p (mem_univ a) (mem_univ b) hab hγ ht).2
  by_cases heq : dist a p = dist b p
  · have hcat := (TauCeti.isCATZeroSpace_iff_dist_sq_le.mp ‹TauCeti.IsCATZeroSpace X›)
      hγ p t ⟨ht0.le, ht.2.le⟩
    have hab_pos : 0 < dist a b := dist_pos.mpr hab
    have hsq_lt : dist (γ t) p ^ 2 < dist a p ^ 2 := by
      rw [dist_comm (γ t) p, dist_comm a p]
      have hcomm : dist p b = dist p a := by rw [dist_comm p b, dist_comm p a, heq]
      rw [hcomm] at hcat
      have hprod : 0 < t * (1 - t) * dist a b ^ 2 :=
        mul_pos (mul_pos ht0 ht1) (sq_pos_of_pos hab_pos)
      linarith [show (1 - t) * dist p a ^ 2 + t * dist p a ^ 2 = dist p a ^ 2 by ring]
    have hlt_dist : dist (γ t) p < dist a p := by
      nlinarith [dist_nonneg (x := γ t) (y := p), dist_nonneg (x := a) (y := p)]
    have hlt_log := strictMonoOn_logCoshSq dist_nonneg dist_nonneg hlt_dist
    linarith [show (1 - t) * logCoshSq (dist a p) + t * logCoshSq (dist b p) =
      logCoshSq (dist a p) by rw [heq]; ring]
  · have hmono := strictMonoOn_logCoshSq.monotoneOn dist_nonneg
      (add_nonneg (mul_nonneg ht1.le dist_nonneg) (mul_nonneg ht0.le dist_nonneg)) hdist_le
    have hcomb : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hsc := strictConvexOn_logCoshSq.2 (mem_univ (dist a p)) (mem_univ (dist b p))
      heq ht1 ht0 hcomb
    exact hmono.trans_lt hsc

end LogCoshSq

end Papers.arxiv_2410_02257

