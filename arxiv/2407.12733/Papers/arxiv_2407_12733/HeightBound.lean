module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunima Bhattacharya, Micah Warren, Daniel
   Weser, "A Liouville type theorem for ancient Lagrangian mean curvature flows",
   arXiv:2407.12733, https://arxiv.org/abs/2407.12733, DOI:
   https://doi.org/10.1080/03605302.2024.2439351. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.CurvatureFlow.LagrangianQuadraticPotential

import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Comparison
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Forward-in-Time Interior Height Bound for Potential Lagrangian Mean Curvature Flow

This module formalizes the first half of Section 3 (*Oscillation and gradient bounds forward in
time*) of Arunima Bhattacharya, Micah Warren, and Daniel Weser, *A Liouville type theorem for
ancient Lagrangian mean curvature flows* (`arxiv.tex`, lines
333–374), proved under standard Lean axioms:

1. **Quadratic-arctangent supersolution barrier** (`lagrangianHeightBarrier`): the explicit
   barrier
   $$w(t, x) = \frac{t n \pi}{2}\left(\frac{\lVert x \rVert}{R}\right)^2
     + n t \arctan\!\left(\frac{t n \pi}{R^2}\right)$$
   satisfying $w(0, x) = 0$, $w(t, x) \ge \frac{t n \pi}{2}$ on $\partial B_R(0)$,
   $w(\frac{1}{n}, 0) = \arctan(\frac{\pi}{R^2})$, $D^2_x w(t, x) = \frac{t n \pi}{R^2} I_n$, and
   the supersolution differential inequality $\Theta(D^2_x w) \le \partial_t w$ for $R > 0$ and
   $t \ge 0$.
2. **Lateral time-integration bound and forward-in-time interior height bound**
   (`lagrangian_lateral_upper_bound`, `lagrangian_interior_height_bound`,
   `lagrangian_interior_height_bound_of_contDiff`): integrating
   $\partial_t u \le \Theta(D^2_x u) \le \frac{n \pi}{2}$ along boundary fibers and comparing
   against $w(t, x) + \sup_{\overline{B}_R(0)} u(0, \cdot)$ via
   `TauCeti.PDE.le_of_deriv_sub_nonlinear_le_parabolicBoundary`.
3. **Sharpness witness on `Fin 2`**
   (`lagrangian_interior_height_bound_arctan_term_sharp_fin2`): a smooth strictly convex solution
   on $\mathbb{R} \times \mathbb{R}^2$ refuting the naive bound
   $u(\frac{1}{n}, 0) \le \sup_{\overline{B}_R(0)} u(0, \cdot)$ when the forward-time growth term
   $\arctan(\frac{\pi}{R^2})$ is omitted.

## Main declarations

- **Supersolution barrier**: `lagrangianHeightBarrier`, `lagrangianHeightBarrier_def`,
  `lagrangianHeightBarrier_apply`, `lagrangianHeightBarrier_zero_time`,
  `lagrangianHeightBarrier_zero_space`, `lagrangianHeightBarrier_inv_nat_zero`,
  `lagrangianHeightBarrier_zero_space_le`, `le_lagrangianHeightBarrier_of_norm_eq`,
  `contDiff_lagrangianHeightBarrier`, `spatialHessianMatrix_lagrangianHeightBarrier`,
  `deriv_time_lagrangianHeightBarrier`, `lagrangianHessianAngle_le_deriv_lagrangianHeightBarrier`.
- **Lateral & interior height bounds**: `lagrangian_lateral_upper_bound`,
  `lagrangian_interior_height_bound`, `lagrangian_interior_height_bound_of_contDiff`,
  `lagrangian_interior_height_bound_arctan_term_sharp_fin2`.

## Source correspondence

Corresponds to Section 3 (`lines 333–374`) of `arxiv.tex`:
- Lateral boundary bound `\eqref{b1}` (`lines 353–357`): `lagrangian_lateral_upper_bound`.
- Supersolution barrier $w$ (`lines 359–367`): `lagrangianHeightBarrier`,
  `le_lagrangianHeightBarrier_of_norm_eq`, `spatialHessianMatrix_lagrangianHeightBarrier`,
  `lagrangianHessianAngle_le_deriv_lagrangianHeightBarrier`.
- Proposition 3.1 (`\label{int height bound}`, `lines 342–374`):
  `lagrangian_interior_height_bound`, `lagrangian_interior_height_bound_of_contDiff`,
  `lagrangian_interior_height_bound_arctan_term_sharp_fin2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12733

open CurvatureFlow Filter Function Matrix Metric Set Topology TauCeti
open scoped ContDiff RealInnerProductSpace

/-! ### Quadratic-arctangent supersolution barrier -/

section HeightBarrier

/-- Quadratic-arctangent parabolic barrier
$$w(t, x) = \frac{t n \pi}{2}\left(\frac{\lVert x \rVert}{R}\right)^2
  + n t \arctan\!\left(\frac{t n \pi}{R^2}\right)$$
on $\mathbb{R} \times \mathbb{R}^n$, serving as an explicit supersolution for the potential
Lagrangian mean curvature flow $\partial_t u = \Theta(D^2_x u)$ on $\overline{B}_R(0)$. -/
def lagrangianHeightBarrier (n : ℕ) (R t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (t * (n : ℝ) * Real.pi / 2) * (‖x‖ / R) ^ 2 +
    (n : ℝ) * t * Real.arctan (t * (n : ℝ) * Real.pi / R ^ 2)

/-- Function-level unfolding of `lagrangianHeightBarrier`. -/
theorem lagrangianHeightBarrier_def (n : ℕ) (R : ℝ) :
    lagrangianHeightBarrier n R = fun t x ↦
      (t * (n : ℝ) * Real.pi / 2) * (‖x‖ / R) ^ 2 +
        (n : ℝ) * t * Real.arctan (t * (n : ℝ) * Real.pi / R ^ 2) := by
  ext t x
  rw [lagrangianHeightBarrier]

/-- Pointwise evaluation of `lagrangianHeightBarrier`. -/
@[simp, grind =]
theorem lagrangianHeightBarrier_apply (n : ℕ) (R t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangianHeightBarrier n R t x =
      (t * (n : ℝ) * Real.pi / 2) * (‖x‖ / R) ^ 2 +
        (n : ℝ) * t * Real.arctan (t * (n : ℝ) * Real.pi / R ^ 2) := by
  rw [lagrangianHeightBarrier]

/-- At initial time $t = 0$, `lagrangianHeightBarrier` vanishes identically. -/
theorem lagrangianHeightBarrier_zero_time (n : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangianHeightBarrier n R 0 x = 0 := by
  simp

/-- At the spatial origin $x = 0$, `lagrangianHeightBarrier` evaluates to
$n t \arctan(\frac{t n \pi}{R^2})$. -/
theorem lagrangianHeightBarrier_zero_space (n : ℕ) (R t : ℝ) :
    lagrangianHeightBarrier n R t 0 =
      (n : ℝ) * t * Real.arctan (t * (n : ℝ) * Real.pi / R ^ 2) := by
  simp

/-- At $t = \frac{1}{n}$ and $x = 0$ ($n > 0$), `lagrangianHeightBarrier` evaluates to
$\arctan(\frac{\pi}{R^2})$. -/
theorem lagrangianHeightBarrier_inv_nat_zero {n : ℕ} (hn : 0 < n) (R : ℝ) :
    lagrangianHeightBarrier n R (1 / (n : ℝ)) 0 = Real.arctan (Real.pi / R ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [lagrangianHeightBarrier_zero_space]
  have h1 : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel hn'
  have h2 : 1 / (n : ℝ) * (n : ℝ) = 1 := one_div_mul_cancel hn'
  rw [h1, h2, one_mul, one_mul]

/-- For $n > 0$, $R > 0$, and $t \in [0, \frac{1}{n}]$, the barrier at the spatial origin
satisfies $w(t, 0) \le \arctan(\frac{\pi}{R^2})$. -/
theorem lagrangianHeightBarrier_zero_space_le {n : ℕ} (hn : 0 < n) {R t : ℝ} (hR : 0 < R)
    (ht : t ∈ Set.Icc 0 (1 / (n : ℝ))) :
    lagrangianHeightBarrier n R t 0 ≤ Real.arctan (Real.pi / R ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnt_le : (n : ℝ) * t ≤ 1 := by
    calc (n : ℝ) * t ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left ht.2 hn_pos.le
      _ = 1 := mul_one_div_cancel hn_pos.ne'
  have harg_le : t * (n : ℝ) * Real.pi / R ^ 2 ≤ Real.pi / R ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg R)
    calc t * (n : ℝ) * Real.pi = ((n : ℝ) * t) * Real.pi := by ring
      _ ≤ 1 * Real.pi := mul_le_mul_of_nonneg_right hnt_le Real.pi_pos.le
      _ = Real.pi := one_mul _
  have harctan_nn : 0 ≤ Real.arctan (t * (n : ℝ) * Real.pi / R ^ 2) := by
    have ht0 : 0 ≤ t := ht.1
    exact Real.arctan_nonneg.mpr (by positivity)
  have harctan_le : Real.arctan (t * (n : ℝ) * Real.pi / R ^ 2) ≤ Real.arctan (Real.pi / R ^ 2) :=
    Real.arctan_mono harg_le
  have hR_pos : 0 < Real.pi / R ^ 2 := div_pos Real.pi_pos (sq_pos_of_pos hR)
  have harctan_pos : 0 ≤ Real.arctan (Real.pi / R ^ 2) := Real.arctan_nonneg.mpr hR_pos.le
  rw [lagrangianHeightBarrier_zero_space]
  calc (n : ℝ) * t * Real.arctan (t * (n : ℝ) * Real.pi / R ^ 2)
      ≤ 1 * Real.arctan (t * (n : ℝ) * Real.pi / R ^ 2) :=
        mul_le_mul_of_nonneg_right hnt_le harctan_nn
    _ ≤ Real.arctan (Real.pi / R ^ 2) := by linarith [harctan_pos]

/-- On the lateral sphere $\lVert x \rVert = R$ ($R > 0$, $t \ge 0$), the barrier dominates
$\frac{t n \pi}{2}$. -/
theorem le_lagrangianHeightBarrier_of_norm_eq (n : ℕ) {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = R) :
    t * (n : ℝ) * Real.pi / 2 ≤ lagrangianHeightBarrier n R t x := by
  rw [lagrangianHeightBarrier_apply, hx, div_self hR.ne', one_pow, mul_one]
  have harctan_nn : 0 ≤ Real.arctan (t * (n : ℝ) * Real.pi / R ^ 2) :=
    Real.arctan_nonneg.mpr (by positivity)
  have hterm_nn : 0 ≤ (n : ℝ) * t * Real.arctan (t * (n : ℝ) * Real.pi / R ^ 2) := by positivity
  linarith

private lemma norm_sq_eq_sum_coord_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- For $R \neq 0$, `Function.uncurry (lagrangianHeightBarrier n R)` is globally $C^\infty$ on
$\mathbb{R} \times \mathbb{R}^n$. -/
theorem contDiff_lagrangianHeightBarrier (n : ℕ) {R : ℝ} (hR : R ≠ 0) :
    ContDiff ℝ ∞ (Function.uncurry (lagrangianHeightBarrier n R)) := by
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  rw [show Function.uncurry (lagrangianHeightBarrier n R) =
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (p.1 * (n : ℝ) * Real.pi / 2) * ((∑ i : Fin n, (p.2 i) ^ 2) / R ^ 2) +
          (n : ℝ) * p.1 * Real.arctan ((p.1 * (n : ℝ) * Real.pi) / R ^ 2) by
    ext ⟨t, x⟩
    simp only [Function.uncurry, lagrangianHeightBarrier_apply, div_pow, norm_sq_eq_sum_coord_sq]]
  have hsum : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (p.2 i) ^ 2) :=
    ContDiff.sum fun i _ ↦
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
        contDiff_snd)).pow 2
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (p.1 * (n : ℝ) * Real.pi / 2) * ((∑ i : Fin n, (p.2 i) ^ 2) / R ^ 2)) :=
    (((contDiff_fst.mul contDiff_const).mul contDiff_const).div_const 2).mul
      (hsum.div contDiff_const fun _ ↦ hR2)
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (n : ℝ) * p.1 * Real.arctan ((p.1 * (n : ℝ) * Real.pi) / R ^ 2)) :=
    (contDiff_const.mul contDiff_fst).mul
      (Real.contDiff_arctan.comp
        (((contDiff_fst.mul contDiff_const).mul contDiff_const).div contDiff_const fun _ ↦ hR2))
  exact h1.add h2

/-- Exact spatial Hessian of `lagrangianHeightBarrier`: for $R \neq 0$,
$D^2_x w(t, x) = \frac{t n \pi}{R^2} I_n$. -/
theorem spatialHessianMatrix_lagrangianHeightBarrier (n : ℕ) {R : ℝ} (hR : R ≠ 0) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.spatialHessianMatrix (lagrangianHeightBarrier n R) t x =
      (t * (n : ℝ) * Real.pi / R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let α : ℝ := t * (n : ℝ) * Real.pi / R ^ 2
  let c₀ : ℝ := (n : ℝ) * t * Real.arctan α
  let A : Matrix (Fin n) (Fin n) ℝ := α • 1
  have hslice : lagrangianHeightBarrier n R t = lagrangianQuadraticPotential A 0 c₀ 0 0 := by
    ext y
    have hquad : ∑ i : Fin n, ∑ j : Fin n, A i j * y i * y j = α * ‖y‖ ^ 2 := by
      rw [norm_sq_eq_sum_coord_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [A, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sq]; ring
      · intro j _ hji; simp [A, Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [lagrangianHeightBarrier_apply, lagrangianQuadraticPotential_apply, inner_zero_left,
      add_zero, mul_zero, add_zero, hquad]
    dsimp only [α, c₀]; field_simp [hR]; ring
  ext i j
  rw [TauCeti.PDE.spatialHessianMatrix_apply, hslice,
    ← TauCeti.PDE.spatialHessianMatrix_apply (lagrangianQuadraticPotential A 0 c₀ 0) 0 x i j,
    spatialHessianMatrix_lagrangianQuadraticPotential (Matrix.isSymm_one.smul α)]

private lemma hasDerivAt_lagrangianHeightBarrier_time (n : ℕ) (R t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ lagrangianHeightBarrier n R s x)
      (((n : ℝ) * Real.pi / 2) * (‖x‖ / R) ^ 2 +
        (n : ℝ) * Real.arctan (t * (n : ℝ) * Real.pi / R ^ 2) +
        (n : ℝ) * t * (((n : ℝ) * Real.pi / R ^ 2) /
          (1 + (t * (n : ℝ) * Real.pi / R ^ 2) ^ 2))) t := by
  let k₁ : ℝ := ((n : ℝ) * Real.pi / 2) * (‖x‖ / R) ^ 2
  let α : ℝ := (n : ℝ) * Real.pi / R ^ 2
  have hd1 : HasDerivAt (fun s : ℝ ↦ s * k₁) k₁ t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const k₁
  have harg : HasDerivAt (fun s : ℝ ↦ s * α) α t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const α
  have hd_arc : HasDerivAt (fun s : ℝ ↦ Real.arctan (s * α)) (α / (1 + (t * α) ^ 2)) t := by
    have hc := (Real.hasDerivAt_arctan (t * α)).comp t harg
    exact hc.congr_deriv (by rw [one_div, inv_mul_eq_div])
  have hd_nt : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s) (n : ℝ) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (n : ℝ)
  have hd2 := hd_nt.mul hd_arc
  refine ((hd1.add hd2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, Pi.mul_apply, lagrangianHeightBarrier_apply, k₁, α]
    have hmul : s * ((n : ℝ) * Real.pi / R ^ 2) = s * (n : ℝ) * Real.pi / R ^ 2 := by ring
    rw [hmul]; ring
  · dsimp only [k₁, α]
    have hmul : t * ((n : ℝ) * Real.pi / R ^ 2) = t * (n : ℝ) * Real.pi / R ^ 2 := by ring
    rw [hmul]; ring

/-- Exact time derivative of `lagrangianHeightBarrier` at any $(t, x)$. -/
theorem deriv_time_lagrangianHeightBarrier (n : ℕ) (R t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s ↦ lagrangianHeightBarrier n R s x) t =
      ((n : ℝ) * Real.pi / 2) * (‖x‖ / R) ^ 2 +
        (n : ℝ) * Real.arctan (t * (n : ℝ) * Real.pi / R ^ 2) +
        (n : ℝ) * t * (((n : ℝ) * Real.pi / R ^ 2) /
          (1 + (t * (n : ℝ) * Real.pi / R ^ 2) ^ 2)) :=
  (hasDerivAt_lagrangianHeightBarrier_time n R t x).deriv

/-- **Supersolution inequality for `lagrangianHeightBarrier`**: for $R > 0$ and $t \ge 0$,
$\Theta\bigl(D^2_x w(t, x)\bigr) \le \partial_t w(t, x)$. -/
theorem lagrangianHessianAngle_le_deriv_lagrangianHeightBarrier (n : ℕ) {R t : ℝ}
    (hR : 0 < R) (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix (lagrangianHeightBarrier n R) t x) ≤
      deriv (fun s ↦ lagrangianHeightBarrier n R s x) t := by
  rw [spatialHessianMatrix_lagrangianHeightBarrier n hR.ne' t x, lagrangianHessianAngle_smul_one,
    Fintype.card_fin, deriv_time_lagrangianHeightBarrier]
  have h1 : 0 ≤ ((n : ℝ) * Real.pi / 2) * (‖x‖ / R) ^ 2 := by positivity
  have h2 : 0 ≤ (n : ℝ) * t * (((n : ℝ) * Real.pi / R ^ 2) /
      (1 + (t * (n : ℝ) * Real.pi / R ^ 2) ^ 2)) := by positivity
  linarith

end HeightBarrier

/-! ### Lateral boundary integration and forward-in-time interior height bound -/

section InteriorHeightBound

/-- **Lateral time-integration upper bound**: if $s \mapsto u(s, x)$ is continuous on $[0, T]$,
differentiable on $(0, T)$, and satisfies $\partial_t u(t, x) \le \Theta\bigl(D^2_x u(t, x)\bigr)$
on $(0, T)$, then $u(t, x) \le u(0, x) + \frac{t n \pi}{2}$ for every $t \in [0, T]$. -/
theorem lagrangian_lateral_upper_bound {n : ℕ} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu_cont : ContinuousOn (fun s ↦ u s x) (Set.Icc 0 T))
    (hu_diff : ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hu_sub : ∀ t ∈ Set.Ioo 0 T,
      deriv (fun s ↦ u s x) t ≤
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u t x ≤ u 0 x + t * (n : ℝ) * Real.pi / 2 := by
  let g : ℝ → ℝ := fun s ↦ u s x - s * (n : ℝ) * Real.pi / 2
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    hu_cont.sub (((continuous_id.mul continuous_const).mul continuous_const).div_const
      2).continuousOn
  have hg_deriv : ∀ s ∈ Set.Ioo 0 T,
      HasDerivAt g (deriv (fun τ ↦ u τ x) s - (n : ℝ) * Real.pi / 2) s := fun s hs ↦ by
    have hd_lin : HasDerivAt (fun τ : ℝ ↦ τ * ((n : ℝ) * Real.pi / 2))
        ((n : ℝ) * Real.pi / 2) s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const ((n : ℝ) * Real.pi / 2)
    refine ((hu_diff s hs).hasDerivAt.sub hd_lin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ ?_)
    simp only [g, Pi.sub_apply]; ring
  have hg_anti : AntitoneOn g (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hg_cont (fun s hs ↦ by
      rw [interior_Icc] at hs; exact (hg_deriv s hs).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hg_deriv s hs).deriv]
    have hle := hu_sub s hs
    have habs := abs_lagrangianHessianAngle_le (TauCeti.PDE.spatialHessianMatrix u s x)
    rw [Fintype.card_fin] at habs
    have htheta : lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u s x) ≤
        (n : ℝ) * Real.pi / 2 := (le_abs_self _).trans (habs.trans_eq (by ring))
    linarith
  have hle := hg_anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  dsimp only [g] at hle; linarith

private lemma spatialHessianMatrix_add_const_right {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (c t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.spatialHessianMatrix (fun s y ↦ f s y + c) t x =
      TauCeti.PDE.spatialHessianMatrix f t x := by
  ext i j
  rw [TauCeti.PDE.spatialHessianMatrix_apply, TauCeti.PDE.spatialHessianMatrix_apply]
  have hf1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ f t y + c) = fderiv ℝ (f t) := by
    ext y v
    by_cases hd : DifferentiableAt ℝ (f t) y
    · rw [(hd.hasFDerivAt.add_const c).fderiv]
    · have hd' : ¬ DifferentiableAt ℝ (fun z ↦ f t z + c) y := fun h ↦
        hd (by simpa only [add_sub_cancel_right] using h.sub_const c)
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd']
  rw [hf1]

/-- **Forward-in-time interior height bound**: let $n > 0$ and $R > 0$. If $u$ is continuous on
$[0, \frac{1}{n}] \times \overline{B}_R(0)$, $C^2$ in space on $(0, \frac{1}{n}) \times B_R(0)$,
differentiable in time on $(0, \frac{1}{n}) \times \overline{B}_R(0)$, and satisfies
$\partial_t u \le \Theta(D^2_x u)$ on $(0, \frac{1}{n}) \times \overline{B}_R(0)$, then
$u(0, \cdot)$ is bounded above and attains its maximum on the nonempty ball $\overline{B}_R(0)$,
$u(t, x) \le w(t, x) + \sup_{\overline{B}_R(0)} u(0, \cdot)$ on
$[0, \frac{1}{n}] \times \overline{B}_R(0)$, and in particular
$u(\frac{1}{n}, 0) \le \arctan(\frac{\pi}{R^2}) + \sup_{\overline{B}_R(0)} u(0, \cdot)$. -/
theorem lagrangian_interior_height_bound {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Set.Icc 0 (1 / (n : ℝ)) ×ˢ Metric.closedBall 0 R))
    (hu_cd : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 R, ContDiffAt ℝ 2 (u t) x)
    (hu_diff : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 R,
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hu_sub : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 R,
      deriv (fun s ↦ u s x) t ≤
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x)) :
    BddAbove (u 0 '' Metric.closedBall 0 R) ∧
      (u 0 '' Metric.closedBall 0 R).Nonempty ∧
      (∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 R,
        u t x ≤ lagrangianHeightBarrier n R t x + sSup (u 0 '' Metric.closedBall 0 R)) ∧
      u (1 / (n : ℝ)) 0 ≤
        Real.arctan (Real.pi / R ^ 2) + sSup (u 0 '' Metric.closedBall 0 R) ∧
      ∃ x_max ∈ Metric.closedBall 0 R,
        IsMaxOn (u 0) (Metric.closedBall 0 R) x_max ∧
          u (1 / (n : ℝ)) 0 ≤ Real.arctan (Real.pi / R ^ 2) + u 0 x_max := by
  let T : ℝ := 1 / (n : ℝ)
  have hT_pos : 0 < T := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
  have hK_cpt : IsCompact K := isCompact_closedBall 0 R
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  have hu0_cont : ContinuousOn (u 0) K :=
    hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦
      ⟨⟨le_rfl, hT_pos.le⟩, hx⟩
  have h_img_cpt : IsCompact (u 0 '' K) := hK_cpt.image_of_continuousOn hu0_cont
  have h_bdd : BddAbove (u 0 '' K) := h_img_cpt.bddAbove
  have h_img_ne : (u 0 '' K).Nonempty := hK_ne.image (u 0)
  let M₀ : ℝ := sSup (u 0 '' K)
  let v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ lagrangianHeightBarrier n R t x + M₀
  have hv_sm : ContDiff ℝ ∞ (Function.uncurry v) :=
    (contDiff_lagrangianHeightBarrier n hR.ne').add contDiff_const
  have hint_K : interior K = Metric.ball 0 R := interior_closedBall 0 hR.ne'
  have hfr_K : frontier K = Metric.sphere 0 R := frontier_closedBall 0 hR.ne'
  have hbar : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ K, u t x ≤ v t x := by
    refine fun t ht x hx ↦ TauCeti.PDE.le_of_deriv_sub_nonlinear_le_parabolicBoundary
      hK_cpt (isDegenerateEllipticOn_lagrangianHessianAngle _) (γ := 0) le_rfl
      (fun _ _ _ _ _ _ _ _ _ ↦ by simp) hu_cont hv_sm.continuous.continuousOn
      (fun s hs y hy ↦ hu_cd s hs y (hint_K ▸ hy))
      (fun s _ y _ ↦
        ((hv_sm.contDiffAt.comp y (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)))
      (fun s hs y hy ↦ hu_diff s hs y (interior_subset hy))
      (fun s _ y _ ↦
        ((hv_sm.contDiffAt.comp s (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
          (by simp)))
      (fun s hs y hy ↦ ?_) (fun y hy ↦ ?_) (fun s hs y hy ↦ ?_) ht hx
    · rw [show deriv (fun τ ↦ v τ y) s = deriv (fun τ ↦ lagrangianHeightBarrier n R τ y) s from
          deriv_add_const M₀,
        spatialHessianMatrix_add_const_right (lagrangianHeightBarrier n R) M₀ s y]
      linarith [hu_sub s hs y (interior_subset hy),
        lagrangianHessianAngle_le_deriv_lagrangianHeightBarrier n hR hs.1.le y]
    · dsimp only [v]; rw [lagrangianHeightBarrier_zero_time, zero_add]
      exact le_csSup h_bdd ⟨y, hy, rfl⟩
    · rw [hfr_K] at hy
      have hy_K : y ∈ K := Metric.sphere_subset_closedBall hy
      have huy_cont : ContinuousOn (fun τ ↦ u τ y) (Set.Icc 0 T) :=
        hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun τ hτ ↦ ⟨hτ, hy_K⟩
      have hlat_u := lagrangian_lateral_upper_bound huy_cont
        (fun τ hτ ↦ hu_diff τ hτ y hy_K) (fun τ hτ ↦ hu_sub τ hτ y hy_K) hs
      have hlat_w :=
        le_lagrangianHeightBarrier_of_norm_eq n hR hs.1 (mem_sphere_zero_iff_norm.mp hy)
      dsimp only [v]; linarith [le_csSup h_bdd ⟨y, hy_K, rfl⟩]
  have h_center : u T 0 ≤ Real.arctan (Real.pi / R ^ 2) + M₀ := by
    have h := hbar T ⟨hT_pos.le, le_rfl⟩ 0 (Metric.mem_closedBall_self hR.le)
    dsimp only [v, T] at h; rwa [lagrangianHeightBarrier_inv_nat_zero hn R] at h
  obtain ⟨x_max, hx_max_mem, hx_max⟩ := hK_cpt.exists_isMaxOn hK_ne hu0_cont
  have hsup_eq : M₀ = u 0 x_max :=
    le_antisymm (csSup_le h_img_ne (by rintro _ ⟨y, hy, rfl⟩; exact hx_max hy))
      (le_csSup h_bdd ⟨x_max, hx_max_mem, rfl⟩)
  exact ⟨h_bdd, h_img_ne, hbar, h_center, x_max, hx_max_mem, hx_max, hsup_eq ▸ h_center⟩

/-- Smooth specialization of `lagrangian_interior_height_bound` for classical $C^\infty$ solutions
of $\partial_t u = \Theta(D^2_x u)$ on $[0, \frac{1}{n}] \times \overline{B}_R(0)$. -/
theorem lagrangian_interior_height_bound_of_contDiff {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_sm : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 R,
      ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_pde : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 R,
      deriv (fun s ↦ u s x) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x)) :
    BddAbove (u 0 '' Metric.closedBall 0 R) ∧
      (u 0 '' Metric.closedBall 0 R).Nonempty ∧
      (∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 R,
        u t x ≤ lagrangianHeightBarrier n R t x + sSup (u 0 '' Metric.closedBall 0 R)) ∧
      u (1 / (n : ℝ)) 0 ≤
        Real.arctan (Real.pi / R ^ 2) + sSup (u 0 '' Metric.closedBall 0 R) ∧
      ∃ x_max ∈ Metric.closedBall 0 R,
        IsMaxOn (u 0) (Metric.closedBall 0 R) x_max ∧
          u (1 / (n : ℝ)) 0 ≤ Real.arctan (Real.pi / R ^ 2) + u 0 x_max :=
  lagrangian_interior_height_bound hn hR
    (fun p hp ↦ (hu_sm p.1 hp.1 p.2 hp.2).continuousAt.continuousWithinAt)
    (fun t ht x hx ↦
      ((hu_sm t ⟨ht.1.le, ht.2.le⟩ x (Metric.ball_subset_closedBall hx)).comp x
        (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp))
    (fun t ht x hx ↦
      ((hu_sm t ⟨ht.1.le, ht.2.le⟩ x hx).comp t
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp))
    (fun t ht x hx ↦ (hu_pde t ht x hx).le)

end InteriorHeightBound

/-! ### Sharpness witness on `Fin 2` -/

section Fin2Sharpness

/-- **Sharpness witness on `Fin 2` for the $\arctan(\pi / R^2)$ growth term**: at $R = \frac{1}{2}$,
the smooth strictly convex solution
$$u(t, x) = \frac{1}{2}\left(\lVert x \rVert^2 - \frac{1}{4}\right) + \frac{\pi}{2} t$$
of $\partial_t u = \Theta(D^2_x u)$ on $\mathbb{R} \times \mathbb{R}^2$ has exact initial maximum
$\sup_{\overline{B}_{1/2}(0)} u(0, \cdot) = 0$, whereas
$u(\frac{1}{2}, 0) = \frac{\pi}{4} - \frac{1}{8} > 0$, showing that dropping the
$\arctan(\frac{\pi}{R^2})$ term makes the forward-in-time height bound false. -/
theorem lagrangian_interior_height_bound_arctan_term_sharp_fin2 :
    let R : ℝ := 1 / 2
    let u := lagrangianQuadraticPotential (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (-1 / 8) 0
    0 < R ∧
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
        (TauCeti.PDE.spatialHessianMatrix u t x).PosDef) ∧
      (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
        deriv (fun s ↦ u s x) t =
          lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x)) ∧
      sSup (u 0 '' Metric.closedBall 0 R) = 0 ∧
      sSup (u 0 '' Metric.closedBall 0 R) < u (1 / (2 : ℝ)) 0 := by
  intro R u
  have hR : 0 < R := by dsimp only [R]; norm_num
  have hsm : ContDiff ℝ ∞ (Function.uncurry u) :=
    contDiff_lagrangianQuadraticPotential 1 0 (-1 / 8) 0
  have hpd : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      (TauCeti.PDE.spatialHessianMatrix u t x).PosDef := fun t x ↦ by
    dsimp only [u]; rw [spatialHessianMatrix_lagrangianQuadraticPotential Matrix.isSymm_one]
    exact Matrix.PosDef.one
  have hpde : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      deriv (fun s ↦ u s x) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x) := fun t x ↦ by
    dsimp only [u]; rw [deriv_time_lagrangianQuadraticPotential, sub_zero,
      spatialHessianMatrix_lagrangianQuadraticPotential Matrix.isSymm_one]
  have hu0_eq : ∀ x : EuclideanSpace ℝ (Fin 2), u 0 x = (2⁻¹ : ℝ) * ‖x‖ ^ 2 - 1 / 8 := fun x ↦ by
    dsimp only [u]
    have hquad : ∑ i : Fin 2, ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * x i * x j =
        ‖x‖ ^ 2 := by
      rw [norm_sq_eq_sum_coord_sq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [lagrangianQuadraticPotential_apply, inner_zero_left, hquad, mul_zero, add_zero, add_zero]
    ring
  let x_bdry : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hx_bdry_norm : ‖x_bdry‖ = R := by
    dsimp only [x_bdry, R]; rw [norm_smul, PiLp.norm_single, norm_one, mul_one]; norm_num
  have hx_bdry_mem : x_bdry ∈ Metric.closedBall 0 R := by
    rw [mem_closedBall_zero_iff, hx_bdry_norm]
  have hu0_bdry : u 0 x_bdry = 0 := by rw [hu0_eq, hx_bdry_norm]; dsimp only [R]; norm_num
  have hu0_le : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, u 0 x ≤ 0 :=
    fun x hx ↦ by
      rw [mem_closedBall_zero_iff] at hx
      have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
      rw [hu0_eq]; dsimp only [R] at hsq; linarith
  have h_bdd : BddAbove (u 0 '' Metric.closedBall 0 R) := ⟨0, by
    rintro _ ⟨x, hx, rfl⟩; exact hu0_le x hx⟩
  have hsup_zero : sSup (u 0 '' Metric.closedBall 0 R) = 0 :=
    le_antisymm
      (csSup_le ⟨u 0 x_bdry, x_bdry, hx_bdry_mem, rfl⟩
        (by rintro _ ⟨x, hx, rfl⟩; exact hu0_le x hx))
      (calc (0 : ℝ) = u 0 x_bdry := hu0_bdry.symm
        _ ≤ sSup (u 0 '' Metric.closedBall 0 R) := le_csSup h_bdd ⟨x_bdry, hx_bdry_mem, rfl⟩)
  have hu_half : u (1 / (2 : ℝ)) 0 = Real.pi / 4 - 1 / 8 := by
    dsimp only [u]
    rw [lagrangianQuadraticPotential_apply, inner_zero_left, lagrangianHessianAngle_one,
      Fintype.card_fin]
    simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, sub_zero]
    push_cast; ring
  refine ⟨hR, hsm, hpd, hpde, hsup_zero, ?_⟩
  rw [hsup_zero, hu_half]; linarith [Real.two_le_pi]

end Fin2Sharpness

end Papers.arxiv_2407_12733
end
