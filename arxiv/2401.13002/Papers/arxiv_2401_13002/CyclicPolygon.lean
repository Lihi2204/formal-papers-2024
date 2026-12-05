module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Todd, "Theorem Discovery Amongst
   Cyclic Polygons", arXiv:2401.13002, https://arxiv.org/abs/2401.13002, DOI:
   https://doi.org/10.4204/EPTCS.398.18. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import PaperLib.Geometry.Euclidean.AnnulusTrilateration

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic Polygons, Cumulative Angles, Winding Number, and Side-Intersection Angles

This module formalizes Section 2 (`main.tex:42-65`) and Section 3.3 (`main.tex:291-300`) of
Philip Todd, *Theorem Discovery Amongst Cyclic Polygons* (`arXiv:2401.13002`).

## Main definitions

* `Papers.arxiv_2401_13002.directedAngle`: directed angle $\alpha(u, v) \in (-\pi, \pi]$
  between two planar vectors in `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2401_13002.CyclicPolygon`: an $m$-gon whose vertices lie on the unit circle
  centered at the origin in `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2401_13002.CyclicPolygon.theta`: cumulative turning angles $\theta_0 = 0$,
  $\theta_i = \theta_{i-1} + \alpha(u_{i-1}, u_i)$.
* `Papers.arxiv_2401_13002.CyclicPolygon.windingNumber`: the unique integer winding number $W$
  about the origin satisfying $\theta_m = \theta_0 + 2\pi W$.
* `Papers.arxiv_2401_13002.CyclicPolygon.phi`, `CyclicPolygon.delta`: chord-bisector angles
  $\phi_i = \frac{1}{2}(\theta_i + \theta_{i-1})$ and differences $\delta_{ij} = \phi_j - \phi_i$.
* `Papers.arxiv_2401_13002.CyclicPolygon.sideLine`, `CyclicPolygon.sideInter`,
  `CyclicPolygon.psi`: side lines $L_i$, their unique intersection point $q_{ij}$, and the
  undirected geometric angle $\psi_{ij} = \angle p_{i-1} q_{ij} p_j$.
* `Papers.arxiv_2401_13002.CyclicPolygon.IsConvexWindingOne`: positively oriented convex cyclic
  polygon with winding number $1$ about the circumcenter.

## Main results

* `Papers.arxiv_2401_13002.CyclicPolygon.theta_last_eq_two_pi_mul_windingNumber`:
  $\theta_m = 2\pi W$ for a unique integer $W$.
* `Papers.arxiv_2401_13002.CyclicPolygon.sideInter_mem_left`, `sideInter_mem_right`,
  `sideInter_unique`: incidence and uniqueness of $q_{ij} = L_i \cap L_j$ for non-parallel sides.
* `Papers.arxiv_2401_13002.CyclicPolygon.delta_eq_pi_sub_sign_mul_psi`: Section 3.3 equation
  $\delta_{ij} = \pi - \mathrm{sgn}(w_i \wedge w_j) \cdot \psi_{ij}$ for convex winding-number-1
  cyclic polygons (`main.tex:296-300`).
* `Papers.arxiv_2401_13002.CyclicPolygon.delta_first_last_eq_pi_add_interior_angle`: the
  wraparound pair $(1, m)$ using the non-degenerate interior angle $\angle p_1 p_0 p_{m-1}$.
-/

public section

open scoped Real InnerProductSpace EuclideanGeometry
open EuclideanGeometry

namespace Papers.arxiv_2401_13002

/-! ### Helper conversion between `EuclideanSpace ℝ (Fin 2)` and `ℂ` -/

private noncomputable def toComplex (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨v 0, v 1⟩

private noncomputable def ofComplex (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z.re, z.im]

private lemma toComplex_re (v : EuclideanSpace ℝ (Fin 2)) : (toComplex v).re = v 0 := rfl

private lemma toComplex_im (v : EuclideanSpace ℝ (Fin 2)) : (toComplex v).im = v 1 := rfl

private lemma ofComplex_apply_zero (z : ℂ) : ofComplex z 0 = z.re := by
  simp [ofComplex]

private lemma ofComplex_apply_one (z : ℂ) : ofComplex z 1 = z.im := by
  simp [ofComplex]

private lemma toComplex_ofComplex (z : ℂ) : toComplex (ofComplex z) = z := by
  apply Complex.ext <;> simp [toComplex, ofComplex]

private lemma ofComplex_toComplex (v : EuclideanSpace ℝ (Fin 2)) :
    ofComplex (toComplex v) = v := by
  ext i
  fin_cases i <;> simp [toComplex, ofComplex]

private lemma toComplex_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    toComplex (u - v) = toComplex u - toComplex v := by
  apply Complex.ext <;> simp [toComplex]

private lemma toComplex_smul (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    toComplex (a • v) = (a : ℂ) * toComplex v := by
  apply Complex.ext <;> simp [toComplex]

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]
  ring

private lemma norm_toComplex (v : EuclideanSpace ℝ (Fin 2)) :
    ‖toComplex v‖ = ‖v‖ := by
  have hsq : ‖toComplex v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, toComplex_re, toComplex_im, norm_sq_fin2]
    ring
  nlinarith [norm_nonneg (toComplex v), norm_nonneg v]

private lemma toComplex_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    toComplex v ≠ 0 := by
  intro h
  have : ‖toComplex v‖ = 0 := by rw [h, norm_zero]
  rw [norm_toComplex, hv] at this
  exact one_ne_zero this

private lemma planarCross_eq_im_conj_mul (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross u v = (star (toComplex u) * toComplex v).im := by
  rw [planarCross_def]
  simp [toComplex]
  ring

private lemma inner_eq_re_conj_mul (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = (star (toComplex u) * toComplex v).re := by
  rw [inner_fin2]
  simp [toComplex]

private lemma complex_inner_cross_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    (⟨inner ℝ u v, planarCross u v⟩ : ℂ) = star (toComplex u) * toComplex v := by
  apply Complex.ext
  · exact inner_eq_re_conj_mul u v
  · exact planarCross_eq_im_conj_mul u v

/-! ### Unit-circle vector constructor -/

/-- The unit vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

@[simp]
theorem unitVec_apply_zero (θ : ℝ) : unitVec θ 0 = Real.cos θ := by
  simp [unitVec]

@[simp]
theorem unitVec_apply_one (θ : ℝ) : unitVec θ 1 = Real.sin θ := by
  simp [unitVec]

@[simp]
theorem norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  have hsq : ‖unitVec θ‖ ^ 2 = 1 := by
    rw [norm_sq_fin2, unitVec_apply_zero, unitVec_apply_one]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (unitVec θ)]

private lemma toComplex_unitVec (θ : ℝ) :
    toComplex (unitVec θ) = Complex.exp (θ * Complex.I) := by
  apply Complex.ext <;>
    simp [toComplex, unitVec, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem inner_unitVec (α β : ℝ) :
    inner ℝ (unitVec α) (unitVec β) = Real.cos (β - α) := by
  rw [inner_fin2, unitVec_apply_zero, unitVec_apply_zero, unitVec_apply_one, unitVec_apply_one,
    Real.cos_sub]
  ring

theorem planarCross_unitVec (α β : ℝ) :
    planarCross (unitVec α) (unitVec β) = Real.sin (β - α) := by
  rw [planarCross_def, unitVec_apply_zero, unitVec_apply_zero, unitVec_apply_one, unitVec_apply_one,
    Real.sin_sub]
  ring

/-! ### Directed angle between planar vectors -/

/-- The directed angle $\alpha(u, v) \in (-\pi, \pi]$ from `u` to `v` in `ℝ²`. -/
noncomputable def directedAngle (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg ⟨inner ℝ u v, planarCross u v⟩

/-- `directedAngle u v` always lies in `(-π, π]`. -/
theorem directedAngle_mem_Ioc (u v : EuclideanSpace ℝ (Fin 2)) :
    directedAngle u v ∈ Set.Ioc (-Real.pi) Real.pi :=
  Complex.arg_mem_Ioc _

/-- For unit vectors `u` and `v`, `cos (directedAngle u v) = ⟨u, v⟩`. -/
theorem cos_directedAngle {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Real.cos (directedAngle u v) = inner ℝ u v := by
  unfold directedAngle
  have hnorm : ‖(⟨inner ℝ u v, planarCross u v⟩ : ℂ)‖ = 1 := by
    rw [complex_inner_cross_eq, norm_mul, norm_star, norm_toComplex, norm_toComplex,
      hu, hv, mul_one]
  have hne : (⟨inner ℝ u v, planarCross u v⟩ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  rw [Complex.cos_arg hne, hnorm, div_one]

/-- For unit vectors `u` and `v`, `sin (directedAngle u v) = planarCross u v`. -/
theorem sin_directedAngle {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Real.sin (directedAngle u v) = planarCross u v := by
  unfold directedAngle
  rw [Complex.sin_arg]
  have hnorm : ‖(⟨inner ℝ u v, planarCross u v⟩ : ℂ)‖ = 1 := by
    rw [complex_inner_cross_eq, norm_mul, norm_star, norm_toComplex, norm_toComplex,
      hu, hv, mul_one]
  rw [hnorm, div_one]

/-- The directed angle from a unit vector to itself is `0`. -/
theorem directedAngle_self {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    directedAngle u u = 0 := by
  unfold directedAngle
  have h : (⟨inner ℝ u u, planarCross u u⟩ : ℂ) = 1 := by
    apply Complex.ext
    · simp [hu]
    · simp
  rw [h, Complex.arg_one]

/-- Characterization of `directedAngle` on `(-π, π]` from its cosine and sine. -/
theorem directedAngle_eq_of_mem_Ioc {u v : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hα : α ∈ Set.Ioc (-Real.pi) Real.pi)
    (hcos : inner ℝ u v = Real.cos α) (hsin : planarCross u v = Real.sin α) :
    directedAngle u v = α := by
  unfold directedAngle
  have h : (⟨inner ℝ u v, planarCross u v⟩ : ℂ) = Complex.cos α + Complex.sin α * Complex.I := by
    apply Complex.ext <;> simp [hcos, hsin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [h, Complex.arg_cos_add_sin_mul_I hα]

/-- Directed angle between two unit vectors `unitVec α` and `unitVec β` when `β - α ∈ (-π, π]`. -/
theorem directedAngle_unitVec {α β : ℝ} (h : β - α ∈ Set.Ioc (-Real.pi) Real.pi) :
    directedAngle (unitVec α) (unitVec β) = β - α :=
  directedAngle_eq_of_mem_Ioc h (inner_unitVec α β) (planarCross_unitVec α β)

/-- For unit vectors, the absolute value of `directedAngle` equals the unoriented angle. -/
theorem abs_directedAngle_eq_angle {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |directedAngle u v| = InnerProductGeometry.angle u v := by
  rw [InnerProductGeometry.angle, hu, hv, mul_one, div_one, ← cos_directedAngle hu hv]
  have hmem := directedAngle_mem_Ioc u v
  by_cases h0 : 0 ≤ directedAngle u v
  · rw [abs_of_nonneg h0, Real.arccos_cos h0 hmem.2]
  · push Not at h0
    rw [abs_of_neg h0, ← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith [hmem.1])]

private lemma toComplex_eq_exp_directedAngle_mul {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    toComplex v = Complex.exp (directedAngle u v * Complex.I) * toComplex u := by
  have hexp : Complex.exp (directedAngle u v * Complex.I) = star (toComplex u) * toComplex v := by
    rw [← complex_inner_cross_eq]
    apply Complex.ext <;>
      simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        cos_directedAngle hu hv, sin_directedAngle hu hv]
  have hmul : star (toComplex u) * toComplex u = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.sq_norm, norm_toComplex, hu]
    simp
  calc toComplex v = 1 * toComplex v := (one_mul _).symm
    _ = (star (toComplex u) * toComplex u) * toComplex v := by rw [hmul]
    _ = (star (toComplex u) * toComplex v) * toComplex u := by ring
    _ = Complex.exp (directedAngle u v * Complex.I) * toComplex u := by rw [hexp]

/-! ### Cyclic polygons on the unit circle -/

/-- A cyclic $m$-gon whose vertices $p_0, \dots, p_{m-1}$ lie on the unit circle centered at the
origin in `EuclideanSpace ℝ (Fin 2)` (with wraparound $p_m = p_0$, matching Section 2 of
`arXiv:2401.13002`). -/
@[ext]
structure CyclicPolygon (m : ℕ) where
  /-- The $m$ vertices $p_0, \dots, p_{m-1}$ of the polygon. -/
  vertex : Fin m → EuclideanSpace ℝ (Fin 2)
  /-- Every vertex lies on the unit circle centered at the origin. -/
  norm_vertex : ∀ i : Fin m, ‖vertex i‖ = 1

namespace CyclicPolygon

/-- Construct a cyclic $m$-gon from angle coordinates `α : Fin m → ℝ` on the unit circle. -/
noncomputable def ofAngles {m : ℕ} (α : Fin m → ℝ) : CyclicPolygon m where
  vertex i := unitVec (α i)
  norm_vertex i := norm_unitVec (α i)

@[simp]
theorem ofAngles_vertex {m : ℕ} (α : Fin m → ℝ) (i : Fin m) :
    (ofAngles α).vertex i = unitVec (α i) := by rfl

section GeneralM

variable {m : ℕ} [NeZero m] (P : CyclicPolygon m)

/-- Periodic vertex sequence $u_k = p_{k \bmod m}$, satisfying $u_0 = u_m$. -/
def vert (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  P.vertex ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩

@[simp]
theorem vert_zero : P.vert 0 = P.vertex ⟨0, NeZero.pos m⟩ := by
  simp [vert]

@[simp]
theorem vert_self : P.vert m = P.vert 0 := by
  simp [vert]

theorem vert_of_lt {k : ℕ} (hk : k < m) : P.vert k = P.vertex ⟨k, hk⟩ := by
  simp [vert, Nat.mod_eq_of_lt hk]

@[simp]
theorem norm_vert (k : ℕ) : ‖P.vert k‖ = 1 :=
  P.norm_vertex _

/-- Cumulative vertex angle $\theta_k$: $\theta_0 = 0$ and
$\theta_{k+1} = \theta_k + \alpha(u_k, u_{k+1})$ (`main.tex:56-57`). -/
noncomputable def theta (P : CyclicPolygon m) : ℕ → ℝ
  | 0 => 0
  | k + 1 => theta P k + directedAngle (P.vert k) (P.vert (k + 1))

@[simp]
theorem theta_zero : P.theta 0 = 0 := by rfl

theorem theta_succ (k : ℕ) :
    P.theta (k + 1) = P.theta k + directedAngle (P.vert k) (P.vert (k + 1)) := by rfl

private lemma toComplex_vert_eq_exp_theta (k : ℕ) :
    toComplex (P.vert k) = Complex.exp (P.theta k * Complex.I) * toComplex (P.vert 0) := by
  induction k with
  | zero => simp [theta_zero]
  | succ k ih =>
    rw [theta_succ, toComplex_eq_exp_directedAngle_mul (P.norm_vert k) (P.norm_vert (k + 1)), ih]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- Since $u_m = u_0$, there is a unique integer $W$ (the winding number about the origin) such
that $\theta_m = \theta_0 + 2\pi W$ (`main.tex:58`). -/
theorem existsUnique_windingNumber :
    ∃! W : ℤ, P.theta m = P.theta 0 + 2 * Real.pi * W := by
  have hwrap : toComplex (P.vert m) = toComplex (P.vert 0) := by rw [P.vert_self]
  rw [P.toComplex_vert_eq_exp_theta m] at hwrap
  have hne : toComplex (P.vert 0) ≠ 0 := toComplex_ne_zero (P.norm_vert 0)
  have hexp : Complex.exp (P.theta m * Complex.I) = 1 := by
    exact mul_right_cancel₀ hne (by simpa using hwrap)
  rw [Complex.exp_eq_one_iff] at hexp
  rcases hexp with ⟨W, hW⟩
  refine ⟨W, ?_, ?_⟩
  · have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hre : (P.theta m : ℂ) = (2 * Real.pi * W : ℝ) := by
      apply mul_right_cancel₀ hI
      push_cast
      calc (P.theta m : ℂ) * Complex.I = W * (2 * Real.pi * Complex.I) := hW
        _ = 2 * Real.pi * W * Complex.I := by ring
    have hreal : P.theta m = 2 * Real.pi * W := by exact_mod_cast hre
    dsimp only
    rw [P.theta_zero, zero_add]
    exact hreal
  · intro W' hW'
    have hre : (P.theta m : ℂ) = (2 * Real.pi * W : ℝ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      push_cast
      calc (P.theta m : ℂ) * Complex.I = W * (2 * Real.pi * Complex.I) := hW
        _ = 2 * Real.pi * W * Complex.I := by ring
    have hreal : P.theta m = 2 * Real.pi * W := by exact_mod_cast hre
    rw [P.theta_zero, zero_add] at hW'
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hcast : (W' : ℝ) = (W : ℝ) := mul_left_cancel₀ hpi (hW'.symm.trans hreal)
    exact_mod_cast hcast

/-- The winding number $W \in \mathbb{Z}$ of `P` about the origin (`main.tex:58`). -/
noncomputable def windingNumber : ℤ :=
  P.existsUnique_windingNumber.choose

/-- Defining identity $\theta_m = \theta_0 + 2\pi W$ for the winding number (`main.tex:58`). -/
theorem theta_last_eq_theta_zero_add :
    P.theta m = P.theta 0 + 2 * Real.pi * P.windingNumber :=
  P.existsUnique_windingNumber.choose_spec.1

/-- Since $\theta_0 = 0$, $\theta_m = 2\pi W$. -/
theorem theta_last_eq_two_pi_mul_windingNumber :
    P.theta m = 2 * Real.pi * P.windingNumber := by
  simpa [P.theta_zero] using P.theta_last_eq_theta_zero_add

/-- Uniqueness characterization of `windingNumber`. -/
theorem windingNumber_eq_of_theta {W : ℤ} (h : P.theta m = 2 * Real.pi * W) :
    P.windingNumber = W :=
  (P.existsUnique_windingNumber.choose_spec.2 W (by simpa [P.theta_zero] using h)).symm

/-- Chord-bisector angle $\phi_i = \frac{1}{2}(\theta_i + \theta_{i-1})$ for side `i`
(0-based index `i : Fin m` corresponds to 1-based side $i + 1$; `main.tex:60`). -/
noncomputable def phi (i : Fin m) : ℝ :=
  (P.theta (i.val + 1) + P.theta i.val) / 2

/-- Twice the bisector angle equals the sum of consecutive cumulative angles. -/
theorem two_mul_phi (i : Fin m) : 2 * P.phi i = P.theta (i.val + 1) + P.theta i.val := by
  simp [phi]; ring

/-- Pairwise bisector-angle difference $\delta_{ij} = \phi_j - \phi_i$ (`main.tex:62`). -/
noncomputable def delta (i j : Fin m) : ℝ :=
  P.phi j - P.phi i

/-- Explicit formula for `P.delta i j` in terms of `P.phi`. -/
theorem delta_eq_sub_phi (i j : Fin m) : P.delta i j = P.phi j - P.phi i := by rfl

/-- Explicit formula for `P.delta i j` in terms of `P.theta`. -/
theorem delta_eq_half_theta (i j : Fin m) :
    P.delta i j = ((P.theta (j.val + 1) + P.theta j.val) -
      (P.theta (i.val + 1) + P.theta i.val)) / 2 := by
  simp only [delta, phi]
  ring

theorem delta_self (i : Fin m) : P.delta i i = 0 := sub_self _

theorem delta_antisymm (i j : Fin m) : P.delta i j = -P.delta j i := by
  simp [delta]

theorem delta_add (i j k : Fin m) : P.delta i j + P.delta j k = P.delta i k := by
  simp [delta]

/-- Directed edge vector $w_i = p_i - p_{i-1}$ for side `i` (`main.tex:292`). -/
noncomputable def sideVec (i : Fin m) : EuclideanSpace ℝ (Fin 2) :=
  P.vert (i.val + 1) - P.vert i.val

/-- Supporting affine line $L_i$ passing through $p_{i-1}$ and $p_i$ (`main.tex:63-64`). -/
noncomputable def sideLine (i : Fin m) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  affineSpan ℝ ({P.vert i.val, P.vert (i.val + 1)} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Cramer-rule intersection point $q_{ij}$ of supporting lines $L_i$ and $L_j$
(`main.tex:64`). When `planarCross (P.sideVec i) (P.sideVec j) ≠ 0`, `sideInter P i j` is the
unique point lying on both `sideLine P i` and `sideLine P j`. -/
noncomputable def sideInter (i j : Fin m) : EuclideanSpace ℝ (Fin 2) :=
  P.vert i.val +
    (planarCross (P.vert j.val - P.vert i.val) (P.sideVec j) /
      planarCross (P.sideVec i) (P.sideVec j)) • P.sideVec i

/-- The undirected geometric angle $\psi_{ij} = \angle p_{i-1} q_{ij} p_j$ (`main.tex:65`). -/
noncomputable def psi (i j : Fin m) : ℝ :=
  ∠ (P.vert i.val) (P.sideInter i j) (P.vert (j.val + 1))

private lemma mem_sideLine_iff (i : Fin m) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ P.sideLine i ↔ ∃ t : ℝ, q = P.vert i.val + t • P.sideVec i := by
  have hmem0 : P.vert i.val ∈ P.sideLine i := subset_affineSpan ℝ _ (by simp)
  rw [← AffineSubspace.vsub_left_mem_direction_iff_mem hmem0, sideLine, direction_affineSpan,
    vectorSpan_pair, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [vsub_eq_sub, vsub_eq_sub] at hr
    have hq : q - P.vert i.val = r • P.sideVec i := by
      rw [← neg_sub (P.vert i.val) q, ← hr, ← smul_neg, neg_sub, sideVec]
    exact eq_add_of_sub_eq' hq
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    simp only [sideVec, vsub_eq_sub, sub_add_cancel_left, ← smul_neg, neg_sub]

/-- The intersection point `sideInter P i j` always lies on `sideLine P i`. -/
theorem sideInter_mem_left (i j : Fin m) : P.sideInter i j ∈ P.sideLine i := by
  rw [P.mem_sideLine_iff]
  exact ⟨_, rfl⟩

private lemma sideInter_eq_right_param {i j : Fin m}
    (hcross : planarCross (P.sideVec i) (P.sideVec j) ≠ 0) :
    P.sideInter i j = P.vert j.val +
      (planarCross (P.vert j.val - P.vert i.val) (P.sideVec i) /
        planarCross (P.sideVec i) (P.sideVec j)) • P.sideVec j := by
  set d := planarCross (P.sideVec i) (P.sideVec j)
  set a := planarCross (P.vert j.val - P.vert i.val) (P.sideVec j)
  set b := planarCross (P.vert j.val - P.vert i.val) (P.sideVec i)
  unfold sideInter
  ext k
  fin_cases k
  · have hcoord :
        d * ((P.vert i.val 0 + a / d * P.sideVec i 0) -
          (P.vert j.val 0 + b / d * P.sideVec j 0)) = 0 := by
      have hd1 : d * (a / d) = a := mul_div_cancel₀ a hcross
      have hd2 : d * (b / d) = b := mul_div_cancel₀ b hcross
      have hlin :
          d * ((P.vert i.val 0 + a / d * P.sideVec i 0) -
            (P.vert j.val 0 + b / d * P.sideVec j 0)) =
          d * (P.vert i.val 0 - P.vert j.val 0) +
            (d * (a / d)) * P.sideVec i 0 - (d * (b / d)) * P.sideVec j 0 := by ring
      rw [hlin, hd1, hd2]
      simp only [d, a, b, planarCross_def, PiLp.sub_apply]
      ring
    have hdiff : (P.vert i.val 0 + a / d * P.sideVec i 0) -
        (P.vert j.val 0 + b / d * P.sideVec j 0) = 0 :=
      (mul_eq_zero.mp hcoord).resolve_left hcross
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub_eq_zero] using hdiff
  · have hcoord :
        d * ((P.vert i.val 1 + a / d * P.sideVec i 1) -
          (P.vert j.val 1 + b / d * P.sideVec j 1)) = 0 := by
      have hd1 : d * (a / d) = a := mul_div_cancel₀ a hcross
      have hd2 : d * (b / d) = b := mul_div_cancel₀ b hcross
      have hlin :
          d * ((P.vert i.val 1 + a / d * P.sideVec i 1) -
            (P.vert j.val 1 + b / d * P.sideVec j 1)) =
          d * (P.vert i.val 1 - P.vert j.val 1) +
            (d * (a / d)) * P.sideVec i 1 - (d * (b / d)) * P.sideVec j 1 := by ring
      rw [hlin, hd1, hd2]
      simp only [d, a, b, planarCross_def, PiLp.sub_apply]
      ring
    have hdiff : (P.vert i.val 1 + a / d * P.sideVec i 1) -
        (P.vert j.val 1 + b / d * P.sideVec j 1) = 0 :=
      (mul_eq_zero.mp hcoord).resolve_left hcross
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub_eq_zero] using hdiff

/-- For non-parallel sides, `sideInter P i j` lies on `sideLine P j`. -/
theorem sideInter_mem_right {i j : Fin m}
    (hcross : planarCross (P.sideVec i) (P.sideVec j) ≠ 0) :
    P.sideInter i j ∈ P.sideLine j := by
  rw [P.mem_sideLine_iff]
  exact ⟨_, P.sideInter_eq_right_param hcross⟩

/-- For non-parallel sides, `sideInter P i j` is the unique point in
`sideLine P i ∩ sideLine P j`. -/
theorem sideInter_unique {i j : Fin m} {q : EuclideanSpace ℝ (Fin 2)}
    (hcross : planarCross (P.sideVec i) (P.sideVec j) ≠ 0)
    (hi : q ∈ P.sideLine i) (hj : q ∈ P.sideLine j) :
    q = P.sideInter i j := by
  rw [P.mem_sideLine_iff] at hi hj
  rcases hi with ⟨t, rfl⟩
  rcases hj with ⟨u, hu⟩
  have hsub : t • P.sideVec i - u • P.sideVec j = P.vert j.val - P.vert i.val := by
    have h1 : P.vert i.val + (t • P.sideVec i - u • P.sideVec j) = P.vert j.val := by
      calc P.vert i.val + (t • P.sideVec i - u • P.sideVec j)
          = (P.vert i.val + t • P.sideVec i) - u • P.sideVec j := by abel
        _ = (P.vert j.val + u • P.sideVec j) - u • P.sideVec j := by rw [hu]
        _ = P.vert j.val := by abel
    exact eq_sub_of_add_eq' h1
  have hcr : t * planarCross (P.sideVec i) (P.sideVec j) =
      planarCross (P.vert j.val - P.vert i.val) (P.sideVec j) := by
    rw [← hsub, planarCross_sub_left, planarCross_smul_left, planarCross_smul_left,
      planarCross_self, mul_zero, sub_zero]
  have ht : t = planarCross (P.vert j.val - P.vert i.val) (P.sideVec j) /
      planarCross (P.sideVec i) (P.sideVec j) :=
    eq_div_of_mul_eq hcross hcr
  rw [sideInter, ht]

/-- For adjacent sides `i` and `i + 1` (with `i.val + 1 < m`), `sideInter` is the shared vertex
`P.vert (i.val + 1)`. -/
theorem sideInter_adj {i j : Fin m} (hij : j.val = i.val + 1)
    (hcross : planarCross (P.sideVec i) (P.sideVec j) ≠ 0) :
    P.sideInter i j = P.vert (i.val + 1) := by
  symm
  apply P.sideInter_unique hcross
  · exact subset_affineSpan ℝ _ (by simp)
  · rw [← hij]
    exact subset_affineSpan ℝ _ (by simp)

/-! ### Complex-exponential representation of side vectors and cross products -/

private lemma toComplex_sideVec (i : Fin m) :
    toComplex (P.sideVec i) =
      (2 * Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) : ℝ) *
        (Complex.I * Complex.exp (P.phi i * Complex.I) * toComplex (P.vert 0)) := by
  rw [sideVec, toComplex_sub, P.toComplex_vert_eq_exp_theta (i.val + 1),
    P.toComplex_vert_eq_exp_theta i.val]
  have h1 : P.theta (i.val + 1) = P.phi i + (P.theta (i.val + 1) - P.theta i.val) / 2 := by
    simp [phi]; ring
  have h0 : P.theta i.val = P.phi i - (P.theta (i.val + 1) - P.theta i.val) / 2 := by
    simp [phi]; ring
  set α := (P.theta (i.val + 1) - P.theta i.val) / 2
  have hexp_diff :
      Complex.exp (P.theta (i.val + 1) * Complex.I) - Complex.exp (P.theta i.val * Complex.I) =
      (2 * Real.sin α : ℝ) * (Complex.I * Complex.exp (P.phi i * Complex.I)) := by
    rw [h1, h0]
    push_cast
    have ha : ((P.phi i : ℂ) + α) * Complex.I = P.phi i * Complex.I + α * Complex.I := by ring
    have hb : ((P.phi i : ℂ) - α) * Complex.I = P.phi i * Complex.I + (-(α : ℂ)) * Complex.I := by
      ring
    rw [ha, hb, Complex.exp_add, Complex.exp_add]
    have hdiff : Complex.exp (α * Complex.I) - Complex.exp (-(α : ℂ) * Complex.I) =
        2 * (Real.sin α : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I,
        show -(α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      have hcs : Complex.cos ((-α : ℝ) : ℂ) = Complex.cos (α : ℂ) := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_cos, Real.cos_neg]
      have hsn : Complex.sin ((-α : ℝ) : ℂ) = -Complex.sin (α : ℂ) := by
        rw [← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.sin_neg]
        simp
      rw [hcs, hsn, ← Complex.ofReal_sin]
      ring
    calc Complex.exp (P.phi i * Complex.I) * Complex.exp (α * Complex.I) -
          Complex.exp (P.phi i * Complex.I) * Complex.exp (-(α : ℂ) * Complex.I)
        = Complex.exp (P.phi i * Complex.I) *
            (Complex.exp (α * Complex.I) - Complex.exp (-(α : ℂ) * Complex.I)) := by ring
      _ = Complex.exp (P.phi i * Complex.I) * (2 * (Real.sin α : ℂ) * Complex.I) := by rw [hdiff]
      _ = 2 * Complex.sin (α : ℂ) * (Complex.I * Complex.exp (P.phi i * Complex.I)) := by
          rw [← Complex.ofReal_sin]; ring
  calc Complex.exp (P.theta (i.val + 1) * Complex.I) * toComplex (P.vert 0) -
        Complex.exp (P.theta i.val * Complex.I) * toComplex (P.vert 0)
      = (Complex.exp (P.theta (i.val + 1) * Complex.I) -
          Complex.exp (P.theta i.val * Complex.I)) * toComplex (P.vert 0) := by ring
    _ = (2 * Real.sin α : ℝ) *
          (Complex.I * Complex.exp (P.phi i * Complex.I) * toComplex (P.vert 0)) := by
        rw [hexp_diff]; ring

private lemma star_mul_unit_self (z : ℂ) (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.sq_norm, hz]
  simp

private lemma star_exp_mul_I (x : ℝ) :
    star (Complex.exp (x * Complex.I)) = Complex.exp (-(x : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

/-- Closed-form expression for `planarCross (P.sideVec i) (P.sideVec j)` in terms of
`P.delta i j`. -/
theorem planarCross_sideVec (i j : Fin m) :
    planarCross (P.sideVec i) (P.sideVec j) =
      4 * Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) *
        Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2) *
        Real.sin (P.delta i j) := by
  rw [planarCross_eq_im_conj_mul, P.toComplex_sideVec i, P.toComplex_sideVec j]
  set si := Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2)
  set sj := Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2)
  set z0 := toComplex (P.vert 0)
  have hz0 : star z0 * z0 = 1 := star_mul_unit_self z0 (by rw [norm_toComplex, P.norm_vert])
  have hprod :
      star ((2 * si : ℝ) * (Complex.I * Complex.exp (P.phi i * Complex.I) * z0)) *
        ((2 * sj : ℝ) * (Complex.I * Complex.exp (P.phi j * Complex.I) * z0)) =
      ((4 * si * sj : ℝ) : ℂ) * Complex.exp (P.delta i j * Complex.I) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    have hexp_conj : (starRingEnd ℂ) (Complex.exp (P.phi i * Complex.I)) =
        Complex.exp (-(P.phi i : ℂ) * Complex.I) := star_exp_mul_I (P.phi i)
    rw [hexp_conj]
    calc (starRingEnd ℂ) z0 * (Complex.exp (-(P.phi i : ℂ) * Complex.I) * -Complex.I) *
          (2 * si : ℝ) * ((2 * sj : ℝ) * (Complex.I * Complex.exp (P.phi j * Complex.I) * z0))
        = ((4 * si * sj : ℝ) : ℂ) * (-(Complex.I * Complex.I)) * ((starRingEnd ℂ) z0 * z0) *
          (Complex.exp (-(P.phi i : ℂ) * Complex.I) * Complex.exp (P.phi j * Complex.I)) := by
          push_cast; ring
      _ = ((4 * si * sj : ℝ) : ℂ) * Complex.exp (P.delta i j * Complex.I) := by
          rw [Complex.I_mul_I, neg_neg, mul_one, ← Complex.star_def, hz0, mul_one,
            ← Complex.exp_add]
          congr 2
          simp only [delta]
          push_cast
          ring
  rw [hprod]
  simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Closed-form expression for `inner ℝ (P.sideVec i) (P.sideVec j)` in terms of `P.delta i j`. -/
theorem inner_sideVec (i j : Fin m) :
    inner ℝ (P.sideVec i) (P.sideVec j) =
      4 * Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) *
        Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2) *
        Real.cos (P.delta i j) := by
  rw [inner_eq_re_conj_mul, P.toComplex_sideVec i, P.toComplex_sideVec j]
  set si := Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2)
  set sj := Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2)
  set z0 := toComplex (P.vert 0)
  have hz0 : star z0 * z0 = 1 := star_mul_unit_self z0 (by rw [norm_toComplex, P.norm_vert])
  have hprod :
      star ((2 * si : ℝ) * (Complex.I * Complex.exp (P.phi i * Complex.I) * z0)) *
        ((2 * sj : ℝ) * (Complex.I * Complex.exp (P.phi j * Complex.I) * z0)) =
      ((4 * si * sj : ℝ) : ℂ) * Complex.exp (P.delta i j * Complex.I) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    have hexp_conj : (starRingEnd ℂ) (Complex.exp (P.phi i * Complex.I)) =
        Complex.exp (-(P.phi i : ℂ) * Complex.I) := star_exp_mul_I (P.phi i)
    rw [hexp_conj]
    calc (starRingEnd ℂ) z0 * (Complex.exp (-(P.phi i : ℂ) * Complex.I) * -Complex.I) *
          (2 * si : ℝ) * ((2 * sj : ℝ) * (Complex.I * Complex.exp (P.phi j * Complex.I) * z0))
        = ((4 * si * sj : ℝ) : ℂ) * (-(Complex.I * Complex.I)) * ((starRingEnd ℂ) z0 * z0) *
          (Complex.exp (-(P.phi i : ℂ) * Complex.I) * Complex.exp (P.phi j * Complex.I)) := by
          push_cast; ring
      _ = ((4 * si * sj : ℝ) : ℂ) * Complex.exp (P.delta i j * Complex.I) := by
          rw [Complex.I_mul_I, neg_neg, mul_one, ← Complex.star_def, hz0, mul_one,
            ← Complex.exp_add]
          congr 2
          simp only [delta]
          push_cast
          ring
  rw [hprod]
  simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Norm of the side vector `P.sideVec i`. -/
theorem norm_sideVec (i : Fin m) :
    ‖P.sideVec i‖ = |2 * Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2)| := by
  rw [← norm_toComplex, P.toComplex_sideVec i, norm_mul, norm_mul, norm_mul]
  have h1 : ‖Complex.I‖ = 1 := Complex.norm_I
  have h2 : ‖Complex.exp (P.phi i * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I (P.phi i)
  have h3 : ‖toComplex (P.vert 0)‖ = 1 := by rw [norm_toComplex, P.norm_vert]
  rw [h1, h2, h3, one_mul, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Signed area formula for three vertices `p_a, p_b, p_c` on the unit circle. -/
private lemma planarCross_chord_triple (a b c : ℕ) :
    planarCross (P.vert b - P.vert a) (P.vert c - P.vert a) =
      4 * Real.sin ((P.theta b - P.theta a) / 2) *
        Real.sin ((P.theta c - P.theta b) / 2) *
        Real.sin ((P.theta c - P.theta a) / 2) := by
  rw [planarCross_eq_im_conj_mul, toComplex_sub, toComplex_sub,
    P.toComplex_vert_eq_exp_theta a, P.toComplex_vert_eq_exp_theta b,
    P.toComplex_vert_eq_exp_theta c]
  set z0 := toComplex (P.vert 0)
  have hz0 : star z0 * z0 = 1 := star_mul_unit_self z0 (by rw [norm_toComplex, P.norm_vert])
  set ea := Complex.exp (P.theta a * Complex.I)
  set eb := Complex.exp (P.theta b * Complex.I)
  set ec := Complex.exp (P.theta c * Complex.I)
  have hprod :
      star (eb * z0 - ea * z0) * (ec * z0 - ea * z0) =
      (star eb - star ea) * (ec - ea) := by
    have h1 : eb * z0 - ea * z0 = (eb - ea) * z0 := by ring
    have h2 : ec * z0 - ea * z0 = (ec - ea) * z0 := by ring
    rw [h1, h2, star_mul, star_sub]
    calc star z0 * (star eb - star ea) * ((ec - ea) * z0)
        = (star eb - star ea) * (ec - ea) * (star z0 * z0) := by ring
      _ = (star eb - star ea) * (ec - ea) := by rw [hz0, mul_one]
  rw [hprod]
  have hstar_a : star ea = Complex.exp (-(P.theta a : ℂ) * Complex.I) := star_exp_mul_I _
  have hstar_b : star eb = Complex.exp (-(P.theta b : ℂ) * Complex.I) := star_exp_mul_I _
  have him :
      ((star eb - star ea) * (ec - ea)).im =
      Real.sin (P.theta b - P.theta a) + Real.sin (P.theta c - P.theta b) -
        Real.sin (P.theta c - P.theta a) := by
    have hexpand : (star eb - star ea) * (ec - ea) =
        star eb * ec - star eb * ea - star ea * ec + star ea * ea := by ring
    rw [hexpand, hstar_a, hstar_b]
    have hbc : Complex.exp (-(P.theta b : ℂ) * Complex.I) * ec =
        Complex.exp ((P.theta c - P.theta b : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hba : Complex.exp (-(P.theta b : ℂ) * Complex.I) * ea =
        Complex.exp ((P.theta a - P.theta b : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hac : Complex.exp (-(P.theta a : ℂ) * Complex.I) * ec =
        Complex.exp ((P.theta c - P.theta a : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have haa : Complex.exp (-(P.theta a : ℂ) * Complex.I) * ea = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hbc, hba, hac, haa]
    simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.exp_mul_I,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    have hneg : Real.sin (P.theta a - P.theta b) = -Real.sin (P.theta b - P.theta a) := by
      rw [← Real.sin_neg]; congr 1; ring
    linarith
  rw [him]
  set x := (P.theta b - P.theta a) / 2
  set y := (P.theta c - P.theta b) / 2
  have h1 : P.theta b - P.theta a = 2 * x := by ring
  have h2 : P.theta c - P.theta b = 2 * y := by ring
  have h3 : P.theta c - P.theta a = 2 * (x + y) := by ring
  rw [show (P.theta c - P.theta a) / 2 = x + y by ring, h1, h2, h3,
    Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_add, Real.cos_add]
  have hx : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  have hy : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
  calc 2 * Real.sin x * Real.cos x + 2 * Real.sin y * Real.cos y -
        2 * (Real.sin x * Real.cos y + Real.cos x * Real.sin y) *
          (Real.cos x * Real.cos y - Real.sin x * Real.sin y)
      = 2 * Real.sin x * Real.cos x * (1 - Real.cos y ^ 2 + Real.sin y ^ 2) +
          2 * Real.sin y * Real.cos y * (1 - Real.cos x ^ 2 + Real.sin x ^ 2) := by ring
    _ = 4 * Real.sin x * Real.sin y * (Real.sin x * Real.cos y + Real.cos x * Real.sin y) := by
          rw [hx, hy]; ring

/-! ### Convex winding-number-1 cyclic polygons and Section 3.3 angle relation -/

/-- A cyclic $m$-gon is convex with winding number `1` about the origin if its winding number is
`1` and every consecutive turning angle $\alpha(u_i, u_{i+1})$ lies strictly in $(0, \pi)$
(`main.tex:294`). -/
def IsConvexWindingOne : Prop :=
  P.windingNumber = 1 ∧
    ∀ i : Fin m,
      0 < directedAngle (P.vert i.val) (P.vert (i.val + 1)) ∧
        directedAngle (P.vert i.val) (P.vert (i.val + 1)) < Real.pi

/-- A convex winding-number-1 cyclic polygon has winding number `1`. -/
theorem IsConvexWindingOne.windingNumber_eq_one {P : CyclicPolygon m}
    (hP : P.IsConvexWindingOne) : P.windingNumber = 1 :=
  hP.1

theorem IsConvexWindingOne.theta_last {P : CyclicPolygon m} (hP : P.IsConvexWindingOne) :
    P.theta m = 2 * Real.pi := by
  rw [P.theta_last_eq_two_pi_mul_windingNumber, hP.1]
  simp

theorem IsConvexWindingOne.step_pos {P : CyclicPolygon m} (hP : P.IsConvexWindingOne)
    {k : ℕ} (hk : k < m) :
    0 < P.theta (k + 1) - P.theta k := by
  rw [P.theta_succ, add_sub_cancel_left]
  exact (hP.2 ⟨k, hk⟩).1

theorem IsConvexWindingOne.step_lt_pi {P : CyclicPolygon m} (hP : P.IsConvexWindingOne)
    {k : ℕ} (hk : k < m) :
    P.theta (k + 1) - P.theta k < Real.pi := by
  rw [P.theta_succ, add_sub_cancel_left]
  exact (hP.2 ⟨k, hk⟩).2

theorem IsConvexWindingOne.theta_strictMono {P : CyclicPolygon m} (hP : P.IsConvexWindingOne)
    {a b : ℕ} (hab : a < b) (hb : b ≤ m) :
    P.theta a < P.theta b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep := hP.step_pos (by omega : b < m)
    by_cases h : a = b
    · subst h; linarith
    · have := ih (by omega) (by omega)
      linarith

theorem IsConvexWindingOne.theta_mono {P : CyclicPolygon m} (hP : P.IsConvexWindingOne)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    P.theta a ≤ P.theta b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (hP.theta_strictMono hlt hb).le

theorem IsConvexWindingOne.delta_pos {P : CyclicPolygon m} (hP : P.IsConvexWindingOne)
    {i j : Fin m} (hij : i < j) :
    0 < P.delta i j := by
  simp only [delta, phi]
  have h1 := hP.theta_strictMono hij j.isLt.le
  have h2 := hP.theta_strictMono (Nat.add_lt_add_right hij 1) j.isLt
  linarith

theorem IsConvexWindingOne.delta_lt_two_pi {P : CyclicPolygon m} (hP : P.IsConvexWindingOne)
    {i j : Fin m} (_hij : i < j) :
    P.delta i j < 2 * Real.pi := by
  simp only [delta, phi]
  have h0 : 0 ≤ P.theta i.val := by
    rw [← P.theta_zero]
    exact hP.theta_mono (Nat.zero_le _) i.isLt.le
  have h1 : 0 < P.theta (i.val + 1) := by
    rw [← P.theta_zero]
    exact hP.theta_strictMono (Nat.succ_pos _) i.isLt
  have h2 : P.theta j.val < 2 * Real.pi := by
    rw [← hP.theta_last]
    exact hP.theta_strictMono j.isLt le_rfl
  have h3 : P.theta (j.val + 1) ≤ 2 * Real.pi := by
    rw [← hP.theta_last]
    exact hP.theta_mono j.isLt le_rfl
  linarith

theorem IsConvexWindingOne.sin_half_step_pos {P : CyclicPolygon m} (hP : P.IsConvexWindingOne)
    (i : Fin m) :
    0 < Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · linarith [hP.step_pos i.isLt]
  · linarith [hP.step_lt_pi i.isLt, Real.pi_pos]

/-- Under `IsConvexWindingOne`, `planarCross (P.sideVec i) (P.sideVec j)` has the same sign as
`Real.sin (P.delta i j)`. -/
theorem IsConvexWindingOne.sign_planarCross_sideVec {P : CyclicPolygon m}
    (hP : P.IsConvexWindingOne) (i j : Fin m) :
    Real.sign (planarCross (P.sideVec i) (P.sideVec j)) = Real.sign (Real.sin (P.delta i j)) := by
  rw [P.planarCross_sideVec i j]
  have hpos : 0 < 4 * Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) *
      Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2) := by
    have h1 := hP.sin_half_step_pos i
    have h2 := hP.sin_half_step_pos j
    positivity
  rcases lt_trichotomy (Real.sin (P.delta i j)) 0 with hneg | hzero | hpos'
  · rw [Real.sign_of_neg hneg, Real.sign_of_neg (mul_neg_of_pos_of_neg hpos hneg)]
  · rw [hzero, mul_zero, Real.sign_zero]
  · rw [Real.sign_of_pos hpos', Real.sign_of_pos (mul_pos hpos hpos')]

/-- The unoriented angle between `(-P.sideVec i)` and `P.sideVec j` equals `π - P.delta i j` when
`0 < P.delta i j < π`, and `P.delta i j - π` when `π < P.delta i j < 2π`. -/
private lemma angle_neg_sideVec_sideVec_of_lt_pi {P : CyclicPolygon m}
    (hP : P.IsConvexWindingOne) {i j : Fin m}
    (hpos : 0 < P.delta i j) (hlt : P.delta i j < Real.pi) :
    InnerProductGeometry.angle (-P.sideVec i) (P.sideVec j) = Real.pi - P.delta i j := by
  have hsi := hP.sin_half_step_pos i
  have hsj := hP.sin_half_step_pos j
  rw [InnerProductGeometry.angle, inner_neg_left, norm_neg, P.inner_sideVec i j,
    P.norm_sideVec i, P.norm_sideVec j,
    abs_of_pos (by positivity : 0 < 2 * Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2)),
    abs_of_pos (by positivity : 0 < 2 * Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2))]
  have hden : 2 * Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) *
      (2 * Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2)) ≠ 0 := by positivity
  have hfrac : -(4 * Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) *
      Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2) * Real.cos (P.delta i j)) /
      (2 * Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) *
        (2 * Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2))) =
      Real.cos (Real.pi - P.delta i j) := by
    rw [Real.cos_pi_sub]
    have hs1' : Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) ≠ 0 := hsi.ne'
    have hs2' : Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2) ≠ 0 := hsj.ne'
    field_simp [hs1', hs2']
    ring
  rw [hfrac, Real.arccos_cos (by linarith) (by linarith)]

private lemma angle_sideVec_neg_sideVec_of_pi_lt {P : CyclicPolygon m}
    (hP : P.IsConvexWindingOne) {i j : Fin m}
    (hgt : Real.pi < P.delta i j) (hlt : P.delta i j < 2 * Real.pi) :
    InnerProductGeometry.angle (P.sideVec i) (-P.sideVec j) = P.delta i j - Real.pi := by
  have hsi := hP.sin_half_step_pos i
  have hsj := hP.sin_half_step_pos j
  rw [InnerProductGeometry.angle, inner_neg_right, norm_neg, P.inner_sideVec i j,
    P.norm_sideVec i, P.norm_sideVec j,
    abs_of_pos (by positivity : 0 < 2 * Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2)),
    abs_of_pos (by positivity : 0 < 2 * Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2))]
  have hden : 2 * Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) *
      (2 * Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2)) ≠ 0 := by positivity
  have hfrac : -(4 * Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) *
      Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2) * Real.cos (P.delta i j)) /
      (2 * Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) *
        (2 * Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2))) =
      Real.cos (P.delta i j - Real.pi) := by
    rw [Real.cos_sub_pi]
    have hs1' : Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) ≠ 0 := hsi.ne'
    have hs2' : Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2) ≠ 0 := hsj.ne'
    field_simp [hs1', hs2']
    ring
  rw [hfrac, Real.arccos_cos (by linarith) (by linarith)]

/-- Section 3.3 formula (`main.tex:296-300`): for a convex cyclic polygon with winding number `1`
about the circumcenter and any non-parallel side pair `i < j` with `(i.val, j.val) ≠ (0, m - 1)`
(so $p_{i-1} \neq p_j$),
$$\delta_{ij} = \pi - \mathrm{sgn}(w_i \wedge w_j) \cdot \psi_{ij}.$$ -/
theorem IsConvexWindingOne.delta_eq_pi_sub_sign_mul_psi {P : CyclicPolygon m}
    (hP : P.IsConvexWindingOne) {i j : Fin m} (hij : i < j)
    (hnotwrap : ¬(i.val = 0 ∧ j.val + 1 = m))
    (hcross : planarCross (P.sideVec i) (P.sideVec j) ≠ 0) :
    P.delta i j = Real.pi - Real.sign (planarCross (P.sideVec i) (P.sideVec j)) * P.psi i j := by
  have hd_pos : 0 < P.delta i j := hP.delta_pos hij
  have hd_lt : P.delta i j < 2 * Real.pi := hP.delta_lt_two_pi hij
  have hspan : P.theta (j.val + 1) - P.theta i.val < 2 * Real.pi := by
    by_cases hi0 : i.val = 0
    · have hjlt : j.val + 1 < m := by omega
      rw [hi0, P.theta_zero, sub_zero, ← hP.theta_last]
      exact hP.theta_strictMono hjlt le_rfl
    · have hi_pos : 0 < P.theta i.val := by
        rw [← P.theta_zero]
        exact hP.theta_strictMono (Nat.pos_of_ne_zero hi0) i.isLt.le
      have hj_le : P.theta (j.val + 1) ≤ 2 * Real.pi := by
        rw [← hP.theta_last]
        exact hP.theta_mono j.isLt le_rfl
      linarith
  have hnum1_pos : 0 < planarCross (P.vert j.val - P.vert i.val) (P.sideVec j) := by
    have heq : planarCross (P.vert j.val - P.vert i.val) (P.sideVec j) =
        planarCross (P.vert j.val - P.vert i.val) (P.vert (j.val + 1) - P.vert i.val) := by
      have hsub : P.sideVec j =
          (P.vert (j.val + 1) - P.vert i.val) - (P.vert j.val - P.vert i.val) := by
        simp [sideVec]
      rw [hsub, planarCross_sub_right, planarCross_self, sub_zero]
    rw [heq, P.planarCross_chord_triple i.val j.val (j.val + 1)]
    have hs1 : 0 < Real.sin ((P.theta j.val - P.theta i.val) / 2) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · linarith [hP.theta_strictMono hij j.isLt.le]
      · have := hP.theta_strictMono (Nat.lt_succ_self j.val) j.isLt
        linarith
    have hs2 : 0 < Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2) := hP.sin_half_step_pos j
    have hs3 : 0 < Real.sin ((P.theta (j.val + 1) - P.theta i.val) / 2) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · linarith [hP.theta_strictMono (Nat.lt_succ_of_lt hij) j.isLt]
      · linarith
    positivity
  have hnum2_pos : 0 < planarCross (P.sideVec i) (P.vert (j.val + 1) - P.vert i.val) := by
    rw [sideVec, P.planarCross_chord_triple i.val (i.val + 1) (j.val + 1)]
    have hs1 : 0 < Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) := hP.sin_half_step_pos i
    have hs2 : 0 < Real.sin ((P.theta (j.val + 1) - P.theta (i.val + 1)) / 2) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · linarith [hP.theta_strictMono (Nat.add_lt_add_right hij 1) j.isLt]
      · have := hP.theta_strictMono (Nat.lt_succ_self i.val) i.isLt
        linarith
    have hs3 : 0 < Real.sin ((P.theta (j.val + 1) - P.theta i.val) / 2) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · linarith [hP.theta_strictMono (Nat.lt_succ_of_lt hij) j.isLt]
      · linarith
    positivity
  set d := planarCross (P.sideVec i) (P.sideVec j)
  set t := planarCross (P.vert j.val - P.vert i.val) (P.sideVec j) / d
  set s2 := planarCross (P.sideVec i) (P.vert (j.val + 1) - P.vert i.val) / d
  have hv1 : P.vert i.val -ᵥ P.sideInter i j = t • (-P.sideVec i) := by
    rw [vsub_eq_sub, sideInter]
    simp [t, d]
  have hv2 : P.vert (j.val + 1) -ᵥ P.sideInter i j = s2 • P.sideVec j := by
    rw [vsub_eq_sub, P.sideInter_eq_right_param hcross]
    have hcoeff : 1 - planarCross (P.vert j.val - P.vert i.val) (P.sideVec i) / d = s2 := by
      have hnum : d - planarCross (P.vert j.val - P.vert i.val) (P.sideVec i) =
          planarCross (P.sideVec i) (P.vert (j.val + 1) - P.vert i.val) := by
        have hdecomp : P.vert (j.val + 1) - P.vert i.val =
            P.sideVec j + (P.vert j.val - P.vert i.val) := by
          simp [sideVec]
        rw [hdecomp, planarCross_add_right,
          planarCross_antisymm (P.sideVec i) (P.vert j.val - P.vert i.val)]
        dsimp only [d]
        ring
      simp only [s2]
      rw [← hnum]
      have hdne : d ≠ 0 := hcross
      field_simp [hdne]
    calc P.vert (j.val + 1) -
          (P.vert j.val +
            (planarCross (P.vert j.val - P.vert i.val) (P.sideVec i) / d) • P.sideVec j)
        = (1 : ℝ) • P.sideVec j -
            (planarCross (P.vert j.val - P.vert i.val) (P.sideVec i) / d) • P.sideVec j := by
          simp [sideVec, sub_sub]
      _ = (1 - planarCross (P.vert j.val - P.vert i.val) (P.sideVec i) / d) • P.sideVec j := by
          rw [sub_smul]
      _ = s2 • P.sideVec j := by rw [hcoeff]
  have hsin_ne : Real.sin (P.delta i j) ≠ 0 := by
    intro h0
    exact hcross (by
      change planarCross (P.sideVec i) (P.sideVec j) = 0
      rw [P.planarCross_sideVec i j, h0, mul_zero])
  have hne_pi : P.delta i j ≠ Real.pi := by
    intro hpi
    exact hsin_ne (by rw [hpi, Real.sin_pi])
  rcases lt_or_gt_of_ne hne_pi with hlt_pi | hgt_pi
  · have hsin_pos : 0 < Real.sin (P.delta i j) := Real.sin_pos_of_pos_of_lt_pi hd_pos hlt_pi
    have hd_pos' : 0 < d := by
      have hsi := hP.sin_half_step_pos i
      have hsj := hP.sin_half_step_pos j
      change 0 < planarCross (P.sideVec i) (P.sideVec j)
      rw [P.planarCross_sideVec i j]
      positivity
    have ht_pos : 0 < t := div_pos hnum1_pos hd_pos'
    have hs2_pos : 0 < s2 := div_pos hnum2_pos hd_pos'
    have hpsi : P.psi i j = Real.pi - P.delta i j := by
      rw [psi, EuclideanGeometry.angle, hv1, hv2,
        InnerProductGeometry.angle_smul_left_of_pos _ _ ht_pos,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hs2_pos]
      exact angle_neg_sideVec_sideVec_of_lt_pi hP hd_pos hlt_pi
    rw [Real.sign_of_pos hd_pos', one_mul, hpsi]
    ring
  · have hsin_neg : Real.sin (P.delta i j) < 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (x := P.delta i j - Real.pi)
        (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h
      linarith
    have hd_neg : d < 0 := by
      have hsi := hP.sin_half_step_pos i
      have hsj := hP.sin_half_step_pos j
      have h4 : 0 < 4 * Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) *
          Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2) := by positivity
      change planarCross (P.sideVec i) (P.sideVec j) < 0
      rw [P.planarCross_sideVec i j]
      nlinarith
    have ht_neg : t < 0 := div_neg_of_pos_of_neg hnum1_pos hd_neg
    have hs2_neg : s2 < 0 := div_neg_of_pos_of_neg hnum2_pos hd_neg
    have hpsi : P.psi i j = P.delta i j - Real.pi := by
      rw [psi, EuclideanGeometry.angle, hv1, hv2,
        show t • (-P.sideVec i) = (-t) • P.sideVec i by simp [smul_neg],
        show s2 • P.sideVec j = (-s2) • (-P.sideVec j) by simp [smul_neg],
        InnerProductGeometry.angle_smul_left_of_pos _ _ (neg_pos.mpr ht_neg),
        InnerProductGeometry.angle_smul_right_of_pos _ _ (neg_pos.mpr hs2_neg)]
      exact angle_sideVec_neg_sideVec_of_pi_lt hP hgt_pi hd_lt
    rw [Real.sign_of_neg hd_neg, hpsi]
    ring

/-- For the adjacent wraparound pair `(0, m - 1)` (1-based `(1, m)`) of a convex winding-number-1
polygon with `3 ≤ m`, the interior vertex angle `∠ p_1 p_0 p_{m-1}` satisfies
`δ_{0, m-1} = π + ∠ p_1 p_0 p_{m-1} = π - sgn(w_0 ∧ w_{m-1}) · ∠ p_1 p_0 p_{m-1}`. -/
theorem IsConvexWindingOne.delta_first_last_eq_pi_add_interior_angle {P : CyclicPolygon m}
    (hP : P.IsConvexWindingOne) (hm : 3 ≤ m) :
    let i0 : Fin m := ⟨0, by omega⟩
    let ilast : Fin m := ⟨m - 1, by omega⟩
    P.delta i0 ilast = Real.pi + ∠ (P.vert 1) (P.vert 0) (P.vert (m - 1)) ∧
      Real.sign (planarCross (P.sideVec i0) (P.sideVec ilast)) = -1 := by
  intro i0 ilast
  have h1 : P.theta 1 < P.theta (m - 1) := hP.theta_strictMono (by omega) (by omega)
  have hgt : Real.pi < P.delta i0 ilast := by
    simp only [delta, phi, i0, ilast]
    have hlast : m - 1 + 1 = m := by omega
    rw [hlast, P.theta_zero, hP.theta_last]
    linarith
  have hlt : P.delta i0 ilast < 2 * Real.pi := hP.delta_lt_two_pi (Fin.mk_lt_mk.mpr (by omega))
  have hsin_neg : Real.sin (P.delta i0 ilast) < 0 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (x := P.delta i0 ilast - Real.pi)
      (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h
    linarith
  have hcross_neg : planarCross (P.sideVec i0) (P.sideVec ilast) < 0 := by
    have hsi := hP.sin_half_step_pos i0
    have hsj := hP.sin_half_step_pos ilast
    have h4 : 0 < 4 * Real.sin ((P.theta (i0.val + 1) - P.theta i0.val) / 2) *
        Real.sin ((P.theta (ilast.val + 1) - P.theta ilast.val) / 2) := by positivity
    rw [P.planarCross_sideVec i0 ilast]
    nlinarith
  have hang : ∠ (P.vert 1) (P.vert 0) (P.vert (m - 1)) = P.delta i0 ilast - Real.pi := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
    have hv1 : P.vert 1 - P.vert 0 = P.sideVec i0 := rfl
    have hv2 : P.vert (m - 1) - P.vert 0 = -P.sideVec ilast := by
      simp only [sideVec, ilast]
      have hlast : m - 1 + 1 = m := by omega
      rw [hlast, P.vert_self]
      abel
    rw [hv1, hv2]
    exact angle_sideVec_neg_sideVec_of_pi_lt hP hgt hlt
  exact ⟨by linarith, Real.sign_of_neg hcross_neg⟩

/-- Convenience constructor showing that strictly increasing angles in `[0, 2π)` with consecutive
gaps in `(0, π)` yield a `CyclicPolygon` with `IsConvexWindingOne`. -/
theorem isConvexWindingOne_ofAngles {α : Fin m → ℝ}
    (h0 : α ⟨0, NeZero.pos m⟩ = 0)
    (hmono : ∀ i : Fin m, (hi : i.val + 1 < m) →
      0 < α ⟨i.val + 1, hi⟩ - α i ∧ α ⟨i.val + 1, hi⟩ - α i < Real.pi)
    (hlast : 0 < 2 * Real.pi - α ⟨m - 1, by have := NeZero.pos m; omega⟩ ∧
      2 * Real.pi - α ⟨m - 1, by have := NeZero.pos m; omega⟩ < Real.pi) :
    (ofAngles α).IsConvexWindingOne := by
  have hm : 0 < m := NeZero.pos m
  have hstep : ∀ i : Fin m,
      directedAngle ((ofAngles α).vert i.val) ((ofAngles α).vert (i.val + 1)) =
        if hi : i.val + 1 < m then α ⟨i.val + 1, hi⟩ - α i
        else 2 * Real.pi - α ⟨m - 1, by omega⟩ := by
    intro i
    by_cases hi : i.val + 1 < m
    · simp only [hi, ↓reduceDIte]
      rw [(ofAngles α).vert_of_lt i.isLt, (ofAngles α).vert_of_lt hi,
        ofAngles_vertex, ofAngles_vertex]
      apply directedAngle_unitVec
      have := hmono i hi
      exact ⟨by linarith [Real.pi_pos], this.2.le⟩
    · simp only [hi, ↓reduceDIte]
      have hlast_idx : i.val = m - 1 := by omega
      have hmod : (i.val + 1) % m = 0 := by
        have : i.val + 1 = m := by omega
        rw [this, Nat.mod_self]
      have hv1 : (ofAngles α).vert i.val = unitVec (α ⟨m - 1, by omega⟩) := by
        rw [(ofAngles α).vert_of_lt i.isLt, ofAngles_vertex]
        congr 2
        exact Fin.ext hlast_idx
      have hv2 : (ofAngles α).vert (i.val + 1) = unitVec (2 * Real.pi) := by
        simp only [vert, hmod, ofAngles_vertex, h0]
        ext k
        fin_cases k <;> simp [unitVec, Real.cos_two_pi, Real.sin_two_pi]
      rw [hv1, hv2]
      apply directedAngle_unitVec
      exact ⟨by linarith [Real.pi_pos], hlast.2.le⟩
  have htheta : ∀ k : ℕ, (hk : k < m) → (ofAngles α).theta k = α ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [theta_zero, h0]
    | succ k ih =>
      intro hk
      rw [theta_succ, ih (by omega), hstep ⟨k, by omega⟩]
      simp only [hk, ↓reduceDIte]
      ring
  have htheta_m : (ofAngles α).theta m = 2 * Real.pi := by
    have hm1 : m - 1 + 1 = m := by omega
    have hstep_last := hstep ⟨m - 1, by omega⟩
    have hnotlt : ¬(m - 1 + 1 < m) := by omega
    simp only [hnotlt, ↓reduceDIte] at hstep_last
    calc (ofAngles α).theta m = (ofAngles α).theta (m - 1 + 1) := congrArg _ hm1.symm
      _ = (ofAngles α).theta (m - 1) +
            directedAngle ((ofAngles α).vert (m - 1)) ((ofAngles α).vert (m - 1 + 1)) :=
          (ofAngles α).theta_succ (m - 1)
      _ = α ⟨m - 1, by omega⟩ + (2 * Real.pi - α ⟨m - 1, by omega⟩) := by
          rw [htheta (m - 1) (by omega), hstep_last]
      _ = 2 * Real.pi := by ring
  refine ⟨(ofAngles α).windingNumber_eq_of_theta (W := 1) (by simpa using htheta_m), ?_⟩
  intro i
  rw [hstep i]
  split_ifs with hi
  · exact hmono i hi
  · exact hlast

/-- For a polygon constructed by `ofAngles` satisfying the convex winding-number-1 angle
conditions, `theta k = α k` for all `k < m`. -/
theorem theta_ofAngles_eq {α : Fin m → ℝ}
    (h0 : α ⟨0, NeZero.pos m⟩ = 0)
    (hmono : ∀ i : Fin m, (hi : i.val + 1 < m) →
      0 < α ⟨i.val + 1, hi⟩ - α i ∧ α ⟨i.val + 1, hi⟩ - α i < Real.pi)
    (k : Fin m) :
    (ofAngles α).theta k.val = α k := by
  induction hk : k.val generalizing k with
  | zero =>
    have hk0 : k = ⟨0, NeZero.pos m⟩ := Fin.ext hk
    rw [hk0, theta_zero, h0]
  | succ j ih =>
    have hj : j < m := by omega
    have hj1 : j + 1 < m := by omega
    rw [theta_succ, ih ⟨j, hj⟩ rfl, (ofAngles α).vert_of_lt hj, (ofAngles α).vert_of_lt hj1,
      ofAngles_vertex, ofAngles_vertex]
    have hstep := hmono ⟨j, hj⟩ hj1
    rw [directedAngle_unitVec ⟨by linarith [Real.pi_pos], hstep.2.le⟩]
    have hkeq : k = ⟨j + 1, hj1⟩ := Fin.ext hk
    rw [hkeq]
    ring

end GeneralM

end CyclicPolygon

end Papers.arxiv_2401_13002
