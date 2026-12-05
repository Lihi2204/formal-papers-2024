module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondrej Maxian, Aleksandar Donev, "A
   simulation platform for slender, semiflexible, and inextensible fibers with Brownian
   hydrodynamics and steric repulsion", arXiv:2408.15913 (v2; initial submission v1),
   https://arxiv.org/abs/2408.15913v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15913.StericInteractions.RepulsivePotential
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Taylor

/-!
# Quadratic Taylor Slack Approximation, Ellipse Bounding Box, and Clipped Quadrature Intervals

This file formalizes under standard Lean axioms Section 4.2 (`\eqref{eq:NGL}`, Step 5) and
Appendix B.3 (`\label{sec:quadApprox}`, `\eqref{eq:quadDist}`, `\eqref{eq:s1roots}`) of Maxian
and Donev (`arXiv:2408.15913v2`): the second-order Taylor slack-distance polynomial around a
closest-point pair `(s_i*, s_j*)`, Peano remainder bounds (`o(Δs_i² + Δs_j²)`), exact discriminants
and bounding-box root formulas for the interaction ellipse `{quadSlack Q ≤ 0}`, clipped
arclength quadrature intervals `[max(0, s_* - Δs), min(L, s_* + Δs)] ⊆ [0, L]`, and the
pretabulated Gauss-Legendre node-count bound directly on `clippedQuadratureInterval`.

## Main declarations

* `Papers.arxiv_2408_15913.QuadDistCoeffs`,
  `Papers.arxiv_2408_15913.fiberQuadDistCoeffs`,
  `Papers.arxiv_2408_15913.quadSlack`,
  `Papers.arxiv_2408_15913.quadSlack_taylor_isLittleO`:
  quadratic slack-distance coefficients, polynomial evaluation, and `o(Δs_i² + Δs_j²)` Taylor
  expansion.
* `Papers.arxiv_2408_15913.ellipseDiscrimI`, `Papers.arxiv_2408_15913.ellipseDiscrimJ`,
  `Papers.arxiv_2408_15913.ellipseRootIPlus`, `Papers.arxiv_2408_15913.ellipseRootIMinus`,
  `Papers.arxiv_2408_15913.ellipseRootJPlus`, `Papers.arxiv_2408_15913.ellipseRootJMinus`,
  `Papers.arxiv_2408_15913.ellipseHalfWidthI`, `Papers.arxiv_2408_15913.ellipseHalfWidthJ`,
  `Papers.arxiv_2408_15913.ellipse_bounding_box`:
  exact ellipse bounding-box roots, boundary attainment, and sub-cutoff coverage.
* `Papers.arxiv_2408_15913.clippedQuadratureInterval`,
  `Papers.arxiv_2408_15913.clippedQuadratureInterval_subset_Icc`,
  `Papers.arxiv_2408_15913.gaussLegendreCount_clippedInterval_le_max`:
  clipped quadrature intervals on `[0, L]` and pretabulated Gauss-Legendre node-count bound.

## Source correspondence

* Section 4.2 (`\label{sec:SterSeg}`, `\eqref{eq:NGL}`, Step 5) and Appendix B.3
  (`\label{sec:quadApprox}`, `\eqref{eq:quadDist}`, `\eqref{eq:s1roots}`).
-/

public section

noncomputable section

open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2408_15913

/-! ### 1. Quadratic Taylor Slack Distance -/

/-- Six scalar coefficients `(a, b, c, d, e, f)` of the quadratic slack-distance polynomial. -/
structure QuadDistCoeffs where
  /-- Quadratic coefficient in `Δs_i`. -/ a : ℝ
  /-- Quadratic coefficient in `Δs_j`. -/ b : ℝ
  /-- Half linear coefficient in `Δs_i`. -/ c : ℝ
  /-- Half linear coefficient in `Δs_j`. -/ d : ℝ
  /-- Half bilinear cross-coefficient in `Δs_i Δs_j`. -/ e : ℝ
  /-- Constant slack distance `d_*² - r_max²`. -/ f : ℝ

/-- Quadratic Taylor coefficients extracted from `X_i, X_j` at `(s_i*, s_j*)`, cutoff `r_max`. -/
def fiberQuadDistCoeffs (X_i X_j : ℝ → Vec3) (s_i_star s_j_star r_max : ℝ) : QuadDistCoeffs where
  a := ⟪deriv X_i s_i_star, deriv X_i s_i_star⟫ +
        ⟪X_i s_i_star - X_j s_j_star, deriv (deriv X_i) s_i_star⟫
  b := ⟪deriv X_j s_j_star, deriv X_j s_j_star⟫ -
        ⟪X_i s_i_star - X_j s_j_star, deriv (deriv X_j) s_j_star⟫
  c := ⟪X_i s_i_star - X_j s_j_star, deriv X_i s_i_star⟫
  d := -⟪X_i s_i_star - X_j s_j_star, deriv X_j s_j_star⟫
  e := -⟪deriv X_i s_i_star, deriv X_j s_j_star⟫
  f := ‖X_i s_i_star - X_j s_j_star‖ ^ 2 - r_max ^ 2

/-- Unfolding identity for `fiberQuadDistCoeffs`. -/
theorem fiberQuadDistCoeffs_def (X_i X_j : ℝ → Vec3) (s_i_star s_j_star r_max : ℝ) :
    fiberQuadDistCoeffs X_i X_j s_i_star s_j_star r_max =
      { a := ⟪deriv X_i s_i_star, deriv X_i s_i_star⟫ +
              ⟪X_i s_i_star - X_j s_j_star, deriv (deriv X_i) s_i_star⟫
        b := ⟪deriv X_j s_j_star, deriv X_j s_j_star⟫ -
              ⟪X_i s_i_star - X_j s_j_star, deriv (deriv X_j) s_j_star⟫
        c := ⟪X_i s_i_star - X_j s_j_star, deriv X_i s_i_star⟫
        d := -⟪X_i s_i_star - X_j s_j_star, deriv X_j s_j_star⟫
        e := -⟪deriv X_i s_i_star, deriv X_j s_j_star⟫
        f := ‖X_i s_i_star - X_j s_j_star‖ ^ 2 - r_max ^ 2 } := by
  unfold fiberQuadDistCoeffs; rfl

/-- Quadratic slack-distance polynomial `a u² + b v² + 2 c u + 2 d v + 2 e u v + f`. -/
def quadSlack (Q : QuadDistCoeffs) (u v : ℝ) : ℝ :=
  Q.a * u ^ 2 + Q.b * v ^ 2 + 2 * Q.c * u + 2 * Q.d * v + 2 * Q.e * u * v + Q.f

/-- Unfolding identity for `quadSlack`. -/
@[simp, grind =]
theorem quadSlack_apply (Q : QuadDistCoeffs) (u v : ℝ) :
    quadSlack Q u v =
      Q.a * u ^ 2 + Q.b * v ^ 2 + 2 * Q.c * u + 2 * Q.d * v + 2 * Q.e * u * v + Q.f := by
  unfold quadSlack; rfl

/-- Second-order 1D Peano Taylor expansion for a `ContDiff ℝ 2` curve `X : ℝ → Vec3`. -/
private theorem curve_taylor2_isLittleO {X : ℝ → Vec3} (hX : ContDiff ℝ (2 : ℕ) X) (s0 : ℝ) :
    (fun u : ℝ => X (s0 + u) - (X s0 + u • deriv X s0 + (u ^ 2 / 2) • deriv (deriv X) s0))
      =o[𝓝 0] fun u : ℝ => u ^ 2 := by
  have hcomp : Filter.Tendsto (fun u : ℝ => s0 + u) (𝓝 0) (𝓝 s0) := by
    simpa only [add_zero] using ((continuous_const_add s0).continuousAt (x := (0 : ℝ))).tendsto
  have ht := (taylor_isLittleO_univ (x₀ := s0) (n := 2) hX).comp_tendsto hcomp
  refine ht.congr' (Filter.Eventually.of_forall fun u => ?_)
    (Filter.Eventually.of_forall fun u => by simp)
  dsimp only [Function.comp_def]; rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, one_smul,
    Nat.factorial_one, pow_one, iteratedDerivWithin_univ, iteratedDeriv_zero,
    iteratedDeriv_one, Nat.factorial_two, Nat.cast_ofNat]
  rw [iteratedDeriv_succ, iteratedDeriv_one, show s0 + u - s0 = u by ring,
    show (2 : ℝ)⁻¹ * u ^ 2 = u ^ 2 / 2 by ring]

/-- Second-order Taylor slack expansion: for `C²` fiber centerlines `X_i, X_j`,
`‖X_i(s_i* + u) - X_j(s_j* + v)‖² - r_max² - quadSlack ... u v = o(u² + v²)` as `(u, v) → 0`. -/
theorem quadSlack_taylor_isLittleO {X_i X_j : ℝ → Vec3}
    (hXi : ContDiff ℝ (2 : ℕ) X_i) (hXj : ContDiff ℝ (2 : ℕ) X_j)
    (s_i_star s_j_star r_max : ℝ) :
    (fun p : ℝ × ℝ =>
      (‖X_i (s_i_star + p.1) - X_j (s_j_star + p.2)‖ ^ 2 - r_max ^ 2) -
        quadSlack (fiberQuadDistCoeffs X_i X_j s_i_star s_j_star r_max) p.1 p.2)
      =o[𝓝 (0, 0)] fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := by
  set z0 : ℝ × ℝ := (0, 0); set d0 : Vec3 := X_i s_i_star - X_j s_j_star
  set ti : Vec3 := deriv X_i s_i_star; set ki : Vec3 := deriv (deriv X_i) s_i_star
  set tj : Vec3 := deriv X_j s_j_star; set kj : Vec3 := deriv (deriv X_j) s_j_star
  let R_i : ℝ → Vec3 := fun u => X_i (s_i_star + u) - (X_i s_i_star + u • ti + (u ^ 2 / 2) • ki)
  let R_j : ℝ → Vec3 := fun v => X_j (s_j_star + v) - (X_j s_j_star + v • tj + (v ^ 2 / 2) • kj)
  let L_lin : ℝ × ℝ → Vec3 := fun p => p.1 • ti - p.2 • tj
  let Q_vec : ℝ × ℝ → Vec3 := fun p => (p.1 ^ 2 / 2) • ki - (p.2 ^ 2 / 2) • kj
  let R_tot : ℝ × ℝ → Vec3 := fun p => R_i p.1 - R_j p.2
  have hsq_nn : ∀ p : ℝ × ℝ, ‖p.1 ^ 2 + p.2 ^ 2‖ = p.1 ^ 2 + p.2 ^ 2 := fun p =>
    Real.norm_of_nonneg (add_nonneg (sq_nonneg p.1) (sq_nonneg p.2))
  have hRi : (fun p : ℝ × ℝ => R_i p.1) =o[𝓝 z0] fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 :=
    ((curve_taylor2_isLittleO hXi s_i_star).comp_tendsto
      (continuous_fst.tendsto z0)).trans_isBigO (Asymptotics.isBigO_of_le (𝓝 z0) fun p => by
        change ‖p.1 ^ 2‖ ≤ ‖p.1 ^ 2 + p.2 ^ 2‖
        rw [Real.norm_of_nonneg (sq_nonneg p.1), hsq_nn]; linarith [sq_nonneg p.2])
  have hRj : (fun p : ℝ × ℝ => R_j p.2) =o[𝓝 z0] fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 :=
    ((curve_taylor2_isLittleO hXj s_j_star).comp_tendsto
      (continuous_snd.tendsto z0)).trans_isBigO (Asymptotics.isBigO_of_le (𝓝 z0) fun p => by
        change ‖p.2 ^ 2‖ ≤ ‖p.1 ^ 2 + p.2 ^ 2‖
        rw [Real.norm_of_nonneg (sq_nonneg p.2), hsq_nn]; linarith [sq_nonneg p.1])
  have hRtot : R_tot =o[𝓝 z0] fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := hRi.sub hRj
  have hQ_bigO : (fun p : ℝ × ℝ => ‖Q_vec p‖) =O[𝓝 z0] fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 :=
    Asymptotics.IsBigO.of_bound (‖ki‖ + ‖kj‖) (Filter.Eventually.of_forall fun p => by
      have h1 : ‖Q_vec p‖ ≤ (p.1 ^ 2 / 2) * ‖ki‖ + (p.2 ^ 2 / 2) * ‖kj‖ :=
        (norm_sub_le _ _).trans (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity)])
      rw [Real.norm_of_nonneg (norm_nonneg _), hsq_nn]
      nlinarith [norm_nonneg ki, norm_nonneg kj, sq_nonneg p.1, sq_nonneg p.2])
  have hL_z : Filter.Tendsto (fun p : ℝ × ℝ => ‖L_lin p‖) (𝓝 z0) (𝓝 0) := by
    simpa [z0, L_lin] using (by fun_prop : Continuous fun p : ℝ × ℝ => ‖L_lin p‖).tendsto z0
  have hQ_z : Filter.Tendsto (fun p : ℝ × ℝ => ‖Q_vec p‖) (𝓝 z0) (𝓝 0) := by
    simpa [z0, Q_vec] using (by fun_prop : Continuous fun p : ℝ × ℝ => ‖Q_vec p‖).tendsto z0
  have hR_z : Filter.Tendsto (fun p : ℝ × ℝ => ‖R_tot p‖) (𝓝 z0) (𝓝 0) :=
    hRtot.norm_left.trans_tendsto
      (by simpa [z0] using (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2).tendsto z0)
  have halg : ∀ p : ℝ × ℝ,
      (‖X_i (s_i_star + p.1) - X_j (s_j_star + p.2)‖ ^ 2 - r_max ^ 2) -
        quadSlack (fiberQuadDistCoeffs X_i X_j s_i_star s_j_star r_max) p.1 p.2 =
      2 * ⟪L_lin p, Q_vec p⟫ + ‖Q_vec p‖ ^ 2 +
        2 * ⟪d0 + L_lin p + Q_vec p, R_tot p⟫ + ‖R_tot p‖ ^ 2 := by
    intro p
    have hsplit : X_i (s_i_star + p.1) - X_j (s_j_star + p.2) =
        (d0 + L_lin p + Q_vec p) + R_tot p := by simp only [d0, L_lin, Q_vec, R_tot, R_i, R_j]; abel
    rw [hsplit, norm_add_sq_real, norm_add_sq_real (d0 + L_lin p) (Q_vec p),
      norm_add_sq_real d0 (L_lin p)]
    have hdL : ⟪d0, L_lin p⟫ = p.1 * ⟪d0, ti⟫ - p.2 * ⟪d0, tj⟫ := by
      simp only [L_lin, inner_sub_right, inner_smul_right]
    have hLL : ‖L_lin p‖ ^ 2 =
        p.1 ^ 2 * ⟪ti, ti⟫ - 2 * p.1 * p.2 * ⟪ti, tj⟫ + p.2 ^ 2 * ⟪tj, tj⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [L_lin, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_comm tj ti]; ring
    have hdQ : 2 * ⟪d0 + L_lin p, Q_vec p⟫ =
        p.1 ^ 2 * ⟪d0, ki⟫ - p.2 ^ 2 * ⟪d0, kj⟫ + 2 * ⟪L_lin p, Q_vec p⟫ := by
      rw [inner_add_left]; simp only [Q_vec, inner_sub_right, inner_smul_right]; ring
    rw [hdL, hLL, hdQ]; simp only [quadSlack, fiberQuadDistCoeffs, d0, ti, ki, tj, kj]; ring
  simp_rw [halg]
  have hinner_o : ∀ (f g : ℝ × ℝ → Vec3),
      (fun p => ‖f p‖) =O[𝓝 z0] (fun _ : ℝ × ℝ => (1 : ℝ)) →
      g =o[𝓝 z0] (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) →
      (fun p => 2 * ⟪f p, g p⟫) =o[𝓝 z0] fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := by
    intro f g hf hg
    refine (Asymptotics.isBigO_of_le (𝓝 z0) fun p => ?_).trans_isLittleO
      (by simpa using (hf.const_mul_left 2).mul_isLittleO hg.norm_left)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two,
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (norm_nonneg _)),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
  have hsq_o : ∀ f : ℝ × ℝ → ℝ,
      f =o[𝓝 z0] (fun _ : ℝ × ℝ => (1 : ℝ)) → f =O[𝓝 z0] (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) →
      (fun p => f p ^ 2) =o[𝓝 z0] fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := by
    intro f hf1 hf2
    have hprod := hf1.mul_isBigO hf2
    simp only [one_mul] at hprod
    refine (Asymptotics.isBigO_of_le (𝓝 z0) fun p => ?_).trans_isLittleO hprod
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Real.norm_eq_abs, ← sq, sq_abs]
  have ht1 : (fun p : ℝ × ℝ => 2 * ⟪L_lin p, Q_vec p⟫) =o[𝓝 z0]
      fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := by
    have hlo : (fun p : ℝ × ℝ => 2 * ‖L_lin p‖) =o[𝓝 z0] (fun _ : ℝ × ℝ => (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]; simpa using hL_z.const_mul 2
    refine (Asymptotics.isBigO_of_le (𝓝 z0) fun p => ?_).trans_isLittleO
      (by simpa using hlo.mul_isBigO hQ_bigO)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two,
      Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
  have ht2 := hsq_o (fun p => ‖Q_vec p‖) ((Asymptotics.isLittleO_one_iff ℝ).mpr hQ_z) hQ_bigO
  have ht3 := hinner_o (fun p => d0 + L_lin p + Q_vec p) R_tot
    ((Asymptotics.isBigO_one_iff ℝ).mpr (((by fun_prop : Continuous fun p : ℝ × ℝ =>
      ‖d0 + L_lin p + Q_vec p‖).tendsto z0).norm.isBoundedUnder_le)) hRtot
  have ht4 := hsq_o (fun p => ‖R_tot p‖)
    ((Asymptotics.isLittleO_one_iff ℝ).mpr hR_z) hRtot.norm_left.isBigO
  exact ((ht1.add ht2).add ht3).add ht4

/-! ### 2. Exact Ellipse Bounding-Box Roots and Clipped Quadrature Intervals -/

/-- Discriminant `(8 d e - 8 c b)² - 4 (4 e² - 4 a b) (4 d² - 4 b f)` for `Δs^(i)_±`. -/
def ellipseDiscrimI (Q : QuadDistCoeffs) : ℝ :=
  (8 * Q.d * Q.e - 8 * Q.c * Q.b) ^ 2 -
    4 * (4 * Q.e ^ 2 - 4 * Q.a * Q.b) * (4 * Q.d ^ 2 - 4 * Q.b * Q.f)

/-- Unfolding identity for `ellipseDiscrimI`. -/
theorem ellipseDiscrimI_def (Q : QuadDistCoeffs) :
    ellipseDiscrimI Q =
      (8 * Q.d * Q.e - 8 * Q.c * Q.b) ^ 2 -
        4 * (4 * Q.e ^ 2 - 4 * Q.a * Q.b) * (4 * Q.d ^ 2 - 4 * Q.b * Q.f) := by
  unfold ellipseDiscrimI; rfl

/-- Discriminant `(8 c e - 8 a d)² - 4 (4 e² - 4 a b) (4 c² - 4 a f)` for `Δs^(j)_±`. -/
def ellipseDiscrimJ (Q : QuadDistCoeffs) : ℝ :=
  (8 * Q.c * Q.e - 8 * Q.a * Q.d) ^ 2 -
    4 * (4 * Q.e ^ 2 - 4 * Q.a * Q.b) * (4 * Q.c ^ 2 - 4 * Q.a * Q.f)

/-- Unfolding identity for `ellipseDiscrimJ`. -/
theorem ellipseDiscrimJ_def (Q : QuadDistCoeffs) :
    ellipseDiscrimJ Q =
      (8 * Q.c * Q.e - 8 * Q.a * Q.d) ^ 2 -
        4 * (4 * Q.e ^ 2 - 4 * Q.a * Q.b) * (4 * Q.c ^ 2 - 4 * Q.a * Q.f) := by
  unfold ellipseDiscrimJ; rfl

/-- Plus-branch root `Δs^(i)_+` (`\eqref{eq:s1roots}`, first root). -/
def ellipseRootIPlus (Q : QuadDistCoeffs) : ℝ :=
  (8 * Q.c * Q.b - 8 * Q.d * Q.e + Real.sqrt (ellipseDiscrimI Q)) / (8 * Q.e ^ 2 - 8 * Q.a * Q.b)

/-- Unfolding identity for `ellipseRootIPlus`. -/
theorem ellipseRootIPlus_def (Q : QuadDistCoeffs) :
    ellipseRootIPlus Q =
      (8 * Q.c * Q.b - 8 * Q.d * Q.e + Real.sqrt (ellipseDiscrimI Q)) /
        (8 * Q.e ^ 2 - 8 * Q.a * Q.b) := by
  unfold ellipseRootIPlus; rfl

/-- Minus-branch root `Δs^(i)_-` (`\eqref{eq:s1roots}`, first root). -/
def ellipseRootIMinus (Q : QuadDistCoeffs) : ℝ :=
  (8 * Q.c * Q.b - 8 * Q.d * Q.e - Real.sqrt (ellipseDiscrimI Q)) / (8 * Q.e ^ 2 - 8 * Q.a * Q.b)

/-- Unfolding identity for `ellipseRootIMinus`. -/
theorem ellipseRootIMinus_def (Q : QuadDistCoeffs) :
    ellipseRootIMinus Q =
      (8 * Q.c * Q.b - 8 * Q.d * Q.e - Real.sqrt (ellipseDiscrimI Q)) /
        (8 * Q.e ^ 2 - 8 * Q.a * Q.b) := by
  unfold ellipseRootIMinus; rfl

/-- Plus-branch root `Δs^(j)_+` (`\eqref{eq:s1roots}`, second root). -/
def ellipseRootJPlus (Q : QuadDistCoeffs) : ℝ :=
  (8 * Q.a * Q.d - 8 * Q.c * Q.e + Real.sqrt (ellipseDiscrimJ Q)) / (8 * Q.e ^ 2 - 8 * Q.a * Q.b)

/-- Unfolding identity for `ellipseRootJPlus`. -/
theorem ellipseRootJPlus_def (Q : QuadDistCoeffs) :
    ellipseRootJPlus Q =
      (8 * Q.a * Q.d - 8 * Q.c * Q.e + Real.sqrt (ellipseDiscrimJ Q)) /
        (8 * Q.e ^ 2 - 8 * Q.a * Q.b) := by
  unfold ellipseRootJPlus; rfl

/-- Minus-branch root `Δs^(j)_-` (`\eqref{eq:s1roots}`, second root). -/
def ellipseRootJMinus (Q : QuadDistCoeffs) : ℝ :=
  (8 * Q.a * Q.d - 8 * Q.c * Q.e - Real.sqrt (ellipseDiscrimJ Q)) / (8 * Q.e ^ 2 - 8 * Q.a * Q.b)

/-- Unfolding identity for `ellipseRootJMinus`. -/
theorem ellipseRootJMinus_def (Q : QuadDistCoeffs) :
    ellipseRootJMinus Q =
      (8 * Q.a * Q.d - 8 * Q.c * Q.e - Real.sqrt (ellipseDiscrimJ Q)) /
        (8 * Q.e ^ 2 - 8 * Q.a * Q.b) := by
  unfold ellipseRootJMinus; rfl

/-- Symmetric half-width `Δs^(i) = max(|Δs^(i)_+|, |Δs^(i)_-|)`. -/
def ellipseHalfWidthI (Q : QuadDistCoeffs) : ℝ := max |ellipseRootIPlus Q| |ellipseRootIMinus Q|

/-- Unfolding identity for `ellipseHalfWidthI`. -/
theorem ellipseHalfWidthI_def (Q : QuadDistCoeffs) :
    ellipseHalfWidthI Q = max |ellipseRootIPlus Q| |ellipseRootIMinus Q| := by
  unfold ellipseHalfWidthI; rfl

/-- Symmetric half-width `Δs^(j) = max(|Δs^(j)_+|, |Δs^(j)_-|)`. -/
def ellipseHalfWidthJ (Q : QuadDistCoeffs) : ℝ := max |ellipseRootJPlus Q| |ellipseRootJMinus Q|

/-- Unfolding identity for `ellipseHalfWidthJ`. -/
theorem ellipseHalfWidthJ_def (Q : QuadDistCoeffs) :
    ellipseHalfWidthJ Q = max |ellipseRootJPlus Q| |ellipseRootJMinus Q| := by
  unfold ellipseHalfWidthJ; rfl

/-- Clipped arclength quadrature interval `[max(0, s_* - Δs), min(L, s_* + Δs)]` on `[0, L]`. -/
def clippedQuadratureInterval (L s_star Δs : ℝ) : Set ℝ :=
  Set.Icc (max 0 (s_star - Δs)) (min L (s_star + Δs))

/-- Unfolding identity for `clippedQuadratureInterval`. -/
theorem clippedQuadratureInterval_def (L s_star Δs : ℝ) :
    clippedQuadratureInterval L s_star Δs =
      Set.Icc (max 0 (s_star - Δs)) (min L (s_star + Δs)) := by
  unfold clippedQuadratureInterval; rfl

/-- Every clipped quadrature interval is contained in `[0, L]`. -/
theorem clippedQuadratureInterval_subset_Icc (L s_star Δs : ℝ) :
    clippedQuadratureInterval L s_star Δs ⊆ Set.Icc 0 L := fun _ hs =>
  ⟨le_trans (le_max_left 0 _) hs.1, le_trans hs.2 (min_le_left L _)⟩

/-- The Lebesgue length `(volume (clippedQuadratureInterval L s_star Δs)).toReal` is bounded above
by `L` for any `0 ≤ L`. -/
theorem volume_toReal_clippedQuadratureInterval_le {L : ℝ} (hL : 0 ≤ L) (s_star Δs : ℝ) :
    (MeasureTheory.volume (clippedQuadratureInterval L s_star Δs)).toReal ≤ L := by
  have hmono : MeasureTheory.volume (clippedQuadratureInterval L s_star Δs) ≤
      MeasureTheory.volume (Set.Icc (0 : ℝ) L) :=
    MeasureTheory.measure_mono (clippedQuadratureInterval_subset_Icc L s_star Δs)
  have hfin : MeasureTheory.volume (Set.Icc (0 : ℝ) L) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hle := ENNReal.toReal_mono hfin hmono
  rwa [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hL] at hle

/-- Exact Lebesgue length `(volume (clippedQuadratureInterval L s_star Δs)).toReal` when
`s_star ∈ [0, L]` (`0 ≤ L`) and `0 ≤ Δs`. -/
theorem volume_toReal_clippedQuadratureInterval {L s_star Δs : ℝ} (hL : 0 ≤ L)
    (hs : s_star ∈ Set.Icc 0 L) (hΔs : 0 ≤ Δs) :
    (MeasureTheory.volume (clippedQuadratureInterval L s_star Δs)).toReal =
      min L (s_star + Δs) - max 0 (s_star - Δs) := by
  have hle : max 0 (s_star - Δs) ≤ min L (s_star + Δs) := by
    simp only [max_le_iff, le_min_iff]
    exact ⟨⟨hL, by linarith [hs.1, hs.2]⟩, ⟨by linarith [hs.1, hs.2], by linarith⟩⟩
  rw [clippedQuadratureInterval_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

/-- Pretabulated Gauss-Legendre node-count bound (`\eqref{eq:NGL}`, Section 4.2 Step 7): deriving
`L_int = (volume (clippedQuadratureInterval L s_star Δs)).toReal` directly from
`clippedQuadratureInterval L s_star Δs`, the required node count `N_GL` never exceeds the
pretabulated maximum at `L_int = L`. -/
theorem gaussLegendreCount_clippedInterval_le_max {Nδ L s_star Δs δ : ℝ}
    (hNδ : 0 ≤ Nδ) (hL : 0 ≤ L) (hδ : 0 < δ) :
    gaussLegendreCount Nδ
      (MeasureTheory.volume (clippedQuadratureInterval L s_star Δs)).toReal δ ≤
      gaussLegendreCount Nδ L δ :=
  gaussLegendreCount_le_max
    (MeasureTheory.volume (clippedQuadratureInterval L s_star Δs)).toReal L
    hNδ hδ (volume_toReal_clippedQuadratureInterval_le hL s_star Δs)

/-- Characterization of `0 ≤ A x² + B x + C` for concave quadratics `A < 0` with `0 ≤ B² - 4AC`. -/
private theorem concave_quad_nonneg_iff {A B C x : ℝ} (hA : A < 0)
    (hΔ : 0 ≤ B ^ 2 - 4 * A * C) :
    0 ≤ A * x ^ 2 + B * x + C ↔
      (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) ≤ x ∧
        x ≤ (-B - Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) := by
  set S := Real.sqrt (B ^ 2 - 4 * A * C)
  set r1 := (-B + S) / (2 * A); set r2 := (-B - S) / (2 * A)
  have h2A : 2 * A < 0 := by linarith
  have hsq : S ^ 2 = B ^ 2 - 4 * A * C := Real.sq_sqrt hΔ
  have hfac : A * x ^ 2 + B * x + C = A * (x - r1) * (x - r2) := by
    have hmul : (2 * A) * (2 * A) * (A * (x - r1) * (x - r2)) =
        (2 * A) * (2 * A) * (A * x ^ 2 + B * x + C) := by
      have h1 : (2 * A) * (x - r1) = 2 * A * x + B - S := by
        dsimp only [r1]; field_simp [hA.ne, h2A.ne]; ring
      have h2 : (2 * A) * (x - r2) = 2 * A * x + B + S := by
        dsimp only [r2]; field_simp [hA.ne, h2A.ne]; ring
      calc (2 * A) * (2 * A) * (A * (x - r1) * (x - r2))
          = A * ((2 * A * (x - r1)) * (2 * A * (x - r2))) := by ring
        _ = A * ((2 * A * x + B - S) * (2 * A * x + B + S)) := by rw [h1, h2]
        _ = A * ((2 * A * x + B) ^ 2 - S ^ 2) := by ring
        _ = (2 * A) * (2 * A) * (A * x ^ 2 + B * x + C) := by rw [hsq]; ring
    exact mul_left_cancel₀ (mul_ne_zero h2A.ne h2A.ne) hmul.symm
  have hr1_le_r2 : r1 ≤ r2 :=
    div_le_div_of_nonpos_of_le h2A.le (by linarith [Real.sqrt_nonneg (B ^ 2 - 4 * A * C)])
  rw [hfac]; constructor
  · intro hnn
    have hprod : (x - r1) * (x - r2) ≤ 0 := by
      by_contra hpos; push Not at hpos
      have : A * (x - r1) * (x - r2) < 0 := by
        calc A * (x - r1) * (x - r2) = A * ((x - r1) * (x - r2)) := by ring
          _ < 0 := mul_neg_of_neg_of_pos hA hpos
      linarith
    exact ⟨by by_contra hlt; push Not at hlt; nlinarith,
      by by_contra hgt; push Not at hgt; nlinarith⟩
  · rintro ⟨hge, hle⟩
    calc A * (x - r1) * (x - r2) = A * ((x - r1) * (x - r2)) := by ring
      _ ≥ 0 := mul_nonneg_of_nonpos_of_nonpos hA.le
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge) (sub_nonpos.mpr hle))

/-- Single-axis slice characterization and boundary attainment for `quadSlack`. -/
private theorem ellipse_slice_I (Q : QuadDistCoeffs)
    (ha : 0 < Q.a) (hdet : 0 < Q.a * Q.b - Q.e ^ 2) (hf : Q.f < 0) :
    0 < ellipseDiscrimI Q ∧
      (∀ u : ℝ, (∃ v : ℝ, quadSlack Q u v ≤ 0) ↔
        min (ellipseRootIPlus Q) (ellipseRootIMinus Q) ≤ u ∧
          u ≤ max (ellipseRootIPlus Q) (ellipseRootIMinus Q)) ∧
      (∃ v : ℝ, quadSlack Q (ellipseRootIPlus Q) v = 0) ∧
      (∃ v : ℝ, quadSlack Q (ellipseRootIMinus Q) v = 0) := by
  have hb : 0 < Q.b := (mul_pos_iff_of_pos_left ha).mp (by nlinarith [sq_nonneg Q.e])
  have hdisc_id : ellipseDiscrimI Q = 64 * Q.b *
      (Q.b * Q.c ^ 2 - 2 * Q.c * Q.d * Q.e + Q.a * Q.d ^ 2 - (Q.a * Q.b - Q.e ^ 2) * Q.f) := by
    unfold ellipseDiscrimI; ring
  have hquad_pos : 0 < Q.b * Q.c ^ 2 - 2 * Q.c * Q.d * Q.e + Q.a * Q.d ^ 2 -
      (Q.a * Q.b - Q.e ^ 2) * Q.f := by
    have hid : Q.a * (Q.b * Q.c ^ 2 - 2 * Q.c * Q.d * Q.e + Q.a * Q.d ^ 2) =
        (Q.a * Q.d - Q.c * Q.e) ^ 2 + (Q.a * Q.b - Q.e ^ 2) * Q.c ^ 2 := by ring
    have hpd : 0 ≤ Q.a * (Q.b * Q.c ^ 2 - 2 * Q.c * Q.d * Q.e + Q.a * Q.d ^ 2) :=
      hid ▸ add_nonneg (sq_nonneg _) (mul_nonneg hdet.le (sq_nonneg _))
    linarith [nonneg_of_mul_nonneg_right hpd ha, mul_neg_of_pos_of_neg hdet hf]
  have hdisc_pos : 0 < ellipseDiscrimI Q := by
    rw [hdisc_id]; exact mul_pos (by positivity) hquad_pos
  have hcomp : ∀ u v : ℝ, 4 * Q.b * quadSlack Q u v =
      (2 * Q.b * v + 2 * Q.e * u + 2 * Q.d) ^ 2 -
        ((4 * Q.e ^ 2 - 4 * Q.a * Q.b) * u ^ 2 +
          (8 * Q.d * Q.e - 8 * Q.c * Q.b) * u + (4 * Q.d ^ 2 - 4 * Q.b * Q.f)) :=
    fun u v => by unfold quadSlack; ring
  have hroot_zero : ∀ s : ℝ, s ^ 2 = 1 →
      let u := (8 * Q.c * Q.b - 8 * Q.d * Q.e + s * Real.sqrt (ellipseDiscrimI Q)) /
        (8 * Q.e ^ 2 - 8 * Q.a * Q.b)
      quadSlack Q u (-(Q.e * u + Q.d) / Q.b) = 0 := by
    intro s hs u
    have hden : 8 * Q.e ^ 2 - 8 * Q.a * Q.b ≠ 0 := by linarith
    have hsq : Real.sqrt (ellipseDiscrimI Q) ^ 2 = ellipseDiscrimI Q := Real.sq_sqrt hdisc_pos.le
    have hdisc_u : (4 * Q.e ^ 2 - 4 * Q.a * Q.b) * u ^ 2 +
        (8 * Q.d * Q.e - 8 * Q.c * Q.b) * u + (4 * Q.d ^ 2 - 4 * Q.b * Q.f) = 0 := by
      have hquad_u : ((4 * Q.e ^ 2 - 4 * Q.a * Q.b) * u ^ 2 +
          (8 * Q.d * Q.e - 8 * Q.c * Q.b) * u + (4 * Q.d ^ 2 - 4 * Q.b * Q.f)) *
          (8 * Q.e ^ 2 - 8 * Q.a * Q.b) ^ 2 = 0 := by
        have hu_mul : u * (8 * Q.e ^ 2 - 8 * Q.a * Q.b) =
            8 * Q.c * Q.b - 8 * Q.d * Q.e + s * Real.sqrt (ellipseDiscrimI Q) :=
          div_mul_cancel₀ _ hden
        have hstep1 : ((4 * Q.e ^ 2 - 4 * Q.a * Q.b) * u ^ 2 +
            (8 * Q.d * Q.e - 8 * Q.c * Q.b) * u + (4 * Q.d ^ 2 - 4 * Q.b * Q.f)) *
            (8 * Q.e ^ 2 - 8 * Q.a * Q.b) ^ 2 =
            (4 * Q.e ^ 2 - 4 * Q.a * Q.b) * (u * (8 * Q.e ^ 2 - 8 * Q.a * Q.b)) ^ 2 +
            (8 * Q.d * Q.e - 8 * Q.c * Q.b) * (u * (8 * Q.e ^ 2 - 8 * Q.a * Q.b)) *
              (8 * Q.e ^ 2 - 8 * Q.a * Q.b) +
            (4 * Q.d ^ 2 - 4 * Q.b * Q.f) * (8 * Q.e ^ 2 - 8 * Q.a * Q.b) ^ 2 := by ring
        rw [hstep1, hu_mul]
        have heid : ellipseDiscrimI Q = (8 * Q.d * Q.e - 8 * Q.c * Q.b) ^ 2 -
            4 * (4 * Q.e ^ 2 - 4 * Q.a * Q.b) * (4 * Q.d ^ 2 - 4 * Q.b * Q.f) := rfl
        have hS : s ^ 2 * Real.sqrt (ellipseDiscrimI Q) ^ 2 = ellipseDiscrimI Q := by
          rw [hs, one_mul, hsq]
        linear_combination (4 * Q.e ^ 2 - 4 * Q.a * Q.b) * (hS.trans heid)
      exact (mul_eq_zero.mp hquad_u).resolve_right (pow_ne_zero 2 hden)
    have h4b : 4 * Q.b * quadSlack Q u (-(Q.e * u + Q.d) / Q.b) = 0 := by
      rw [hcomp, hdisc_u, show 2 * Q.b * (-(Q.e * u + Q.d) / Q.b) + 2 * Q.e * u + 2 * Q.d = 0 by
        field_simp [hb.ne']; ring]; ring
    exact (mul_eq_zero.mp h4b).resolve_left (by positivity)
  refine ⟨hdisc_pos, fun u => ?_,
    ⟨_, by simpa [ellipseRootIPlus] using hroot_zero 1 (by norm_num)⟩,
    ⟨_, by simpa [ellipseRootIMinus, sub_eq_add_neg] using hroot_zero (-1) (by norm_num)⟩⟩
  have hexists_v : (∃ v : ℝ, quadSlack Q u v ≤ 0) ↔
      0 ≤ (4 * Q.e ^ 2 - 4 * Q.a * Q.b) * u ^ 2 +
        (8 * Q.d * Q.e - 8 * Q.c * Q.b) * u + (4 * Q.d ^ 2 - 4 * Q.b * Q.f) := by
    constructor
    · rintro ⟨v, hv⟩
      have h4bv : 4 * Q.b * quadSlack Q u v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hv
      rw [hcomp] at h4bv; linarith [sq_nonneg (2 * Q.b * v + 2 * Q.e * u + 2 * Q.d)]
    · intro hdu
      refine ⟨-(Q.e * u + Q.d) / Q.b, nonpos_of_mul_nonpos_right ?_ (by positivity : 0 < 4 * Q.b)⟩
      rw [hcomp, show 2 * Q.b * (-(Q.e * u + Q.d) / Q.b) + 2 * Q.e * u + 2 * Q.d = 0 by
        field_simp [hb.ne']; ring]; linarith
  rw [hexists_v]
  have hiff := concave_quad_nonneg_iff (x := u) (by linarith : 4 * Q.e ^ 2 - 4 * Q.a * Q.b < 0)
    hdisc_pos.le
  have hr1 : (-(8 * Q.d * Q.e - 8 * Q.c * Q.b) + Real.sqrt (ellipseDiscrimI Q)) /
      (2 * (4 * Q.e ^ 2 - 4 * Q.a * Q.b)) = ellipseRootIPlus Q := by unfold ellipseRootIPlus; ring
  have hr2 : (-(8 * Q.d * Q.e - 8 * Q.c * Q.b) - Real.sqrt (ellipseDiscrimI Q)) /
      (2 * (4 * Q.e ^ 2 - 4 * Q.a * Q.b)) = ellipseRootIMinus Q := by unfold ellipseRootIMinus; ring
  have hord : ellipseRootIPlus Q ≤ ellipseRootIMinus Q :=
    div_le_div_of_nonpos_of_le (by linarith) (by linarith [Real.sqrt_nonneg (ellipseDiscrimI Q)])
  change 0 ≤ (4 * Q.e ^ 2 - 4 * Q.a * Q.b) * u ^ 2 +
      (8 * Q.d * Q.e - 8 * Q.c * Q.b) * u + (4 * Q.d ^ 2 - 4 * Q.b * Q.f) ↔ _
  rw [hiff]
  change (-(8 * Q.d * Q.e - 8 * Q.c * Q.b) + Real.sqrt (ellipseDiscrimI Q)) /
      (2 * (4 * Q.e ^ 2 - 4 * Q.a * Q.b)) ≤ u ∧
    u ≤ (-(8 * Q.d * Q.e - 8 * Q.c * Q.b) - Real.sqrt (ellipseDiscrimI Q)) /
      (2 * (4 * Q.e ^ 2 - 4 * Q.a * Q.b)) ↔ _
  rw [hr1, hr2, min_eq_left hord, max_eq_right hord]

/-- Exact Ellipse Bounding-Box Theorem (`\eqref{eq:s1roots}`): for `0 < Q.a`,
`0 < Q.a * Q.b - Q.e ^ 2`, and `Q.f < 0`, both discriminants are strictly positive, the root
intervals characterize the projections of `{quadSlack Q ≤ 0}` (and both root pairs are attained
on `{quadSlack Q = 0}`), and the clipped product covers every feasible `(s_i, s_j) ∈ [0, L]²` with
`quadSlack Q (s_i - s_i*) (s_j - s_j*) ≤ 0`. -/
theorem ellipse_bounding_box (Q : QuadDistCoeffs)
    (ha : 0 < Q.a) (hdet : 0 < Q.a * Q.b - Q.e ^ 2) (hf : Q.f < 0) :
    (0 < ellipseDiscrimI Q ∧ 0 < ellipseDiscrimJ Q) ∧
    (∀ u : ℝ, (∃ v : ℝ, quadSlack Q u v ≤ 0) ↔
      min (ellipseRootIPlus Q) (ellipseRootIMinus Q) ≤ u ∧
        u ≤ max (ellipseRootIPlus Q) (ellipseRootIMinus Q)) ∧
    (∀ v : ℝ, (∃ u : ℝ, quadSlack Q u v ≤ 0) ↔
      min (ellipseRootJPlus Q) (ellipseRootJMinus Q) ≤ v ∧
        v ≤ max (ellipseRootJPlus Q) (ellipseRootJMinus Q)) ∧
    ((∃ v : ℝ, quadSlack Q (ellipseRootIPlus Q) v = 0) ∧
     (∃ v : ℝ, quadSlack Q (ellipseRootIMinus Q) v = 0) ∧
     (∃ u : ℝ, quadSlack Q u (ellipseRootJPlus Q) = 0) ∧
     (∃ u : ℝ, quadSlack Q u (ellipseRootJMinus Q) = 0)) ∧
    (∀ L s_i_star s_j_star s_i s_j : ℝ,
      s_i ∈ Set.Icc 0 L → s_j ∈ Set.Icc 0 L →
      quadSlack Q (s_i - s_i_star) (s_j - s_j_star) ≤ 0 →
      (s_i, s_j) ∈
        clippedQuadratureInterval L s_i_star (ellipseHalfWidthI Q) ×ˢ
          clippedQuadratureInterval L s_j_star (ellipseHalfWidthJ Q)) := by
  have hb : 0 < Q.b := (mul_pos_iff_of_pos_left ha).mp (by nlinarith [sq_nonneg Q.e])
  let Q' : QuadDistCoeffs := ⟨Q.b, Q.a, Q.d, Q.c, Q.e, Q.f⟩
  have hdet' : 0 < Q'.a * Q'.b - Q'.e ^ 2 := by dsimp only [Q']; linarith
  obtain ⟨hdiscI_pos, hslice_u, hrootI_p, hrootI_m⟩ := ellipse_slice_I Q ha hdet hf
  obtain ⟨hdiscJ_pos', hslice_v', hrootJ_p', hrootJ_m'⟩ := ellipse_slice_I Q' hb hdet' hf
  have hdiscJ_eq : ellipseDiscrimI Q' = ellipseDiscrimJ Q := by
    unfold ellipseDiscrimI ellipseDiscrimJ; dsimp only [Q']; ring
  have hrootJp_eq : ellipseRootIPlus Q' = ellipseRootJPlus Q := by
    unfold ellipseRootIPlus ellipseRootJPlus; rw [hdiscJ_eq]; dsimp only [Q']; ring
  have hrootJm_eq : ellipseRootIMinus Q' = ellipseRootJMinus Q := by
    unfold ellipseRootIMinus ellipseRootJMinus; rw [hdiscJ_eq]; dsimp only [Q']; ring
  have hquad_symm : ∀ u v : ℝ, quadSlack Q' v u = quadSlack Q u v := fun u v => by
    unfold quadSlack; dsimp only [Q']; ring
  have hslice_v : ∀ v : ℝ, (∃ u : ℝ, quadSlack Q u v ≤ 0) ↔
      min (ellipseRootJPlus Q) (ellipseRootJMinus Q) ≤ v ∧
        v ≤ max (ellipseRootJPlus Q) (ellipseRootJMinus Q) := fun v => by
    simpa only [hquad_symm, hrootJp_eq, hrootJm_eq] using hslice_v' v
  refine ⟨⟨hdiscI_pos, hdiscJ_eq ▸ hdiscJ_pos'⟩, hslice_u, hslice_v,
    ⟨hrootI_p, hrootI_m, ?_, ?_⟩, ?_⟩
  · rcases hrootJ_p' with ⟨u, hu⟩; exact ⟨u, by simpa only [hquad_symm, hrootJp_eq] using hu⟩
  · rcases hrootJ_m' with ⟨u, hu⟩; exact ⟨u, by simpa only [hquad_symm, hrootJm_eq] using hu⟩
  · intro L s_i_star s_j_star s_i s_j hsi hsj hq
    obtain ⟨hu_lo, hu_hi⟩ := (hslice_u (s_i - s_i_star)).mp ⟨s_j - s_j_star, hq⟩
    obtain ⟨hv_lo, hv_hi⟩ := (hslice_v (s_j - s_j_star)).mp ⟨s_i - s_i_star, hq⟩
    have hmax_abs : ∀ r1 r2 x : ℝ, min r1 r2 ≤ x → x ≤ max r1 r2 → |x| ≤ max |r1| |r2| := by
      intro r1 r2 x hlo hhi; rw [abs_le]
      refine ⟨?_, hhi.trans (max_le_max (le_abs_self _) (le_abs_self _))⟩
      rcases min_cases r1 r2 with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at hlo
      · linarith [neg_abs_le r1, le_max_left |r1| |r2|]
      · linarith [neg_abs_le r2, le_max_right |r1| |r2|]
    have habs_u := abs_le.mp (hmax_abs _ _ _ hu_lo hu_hi)
    have habs_v := abs_le.mp (hmax_abs _ _ _ hv_lo hv_hi)
    change s_i ∈ Set.Icc (max 0 (s_i_star - ellipseHalfWidthI Q))
        (min L (s_i_star + ellipseHalfWidthI Q)) ∧
      s_j ∈ Set.Icc (max 0 (s_j_star - ellipseHalfWidthJ Q))
        (min L (s_j_star + ellipseHalfWidthJ Q))
    unfold ellipseHalfWidthI ellipseHalfWidthJ
    exact ⟨⟨max_le hsi.1 (by linarith), le_min hsi.2 (by linarith)⟩,
      ⟨max_le hsj.1 (by linarith), le_min hsj.2 (by linarith)⟩⟩

end Papers.arxiv_2408_15913
