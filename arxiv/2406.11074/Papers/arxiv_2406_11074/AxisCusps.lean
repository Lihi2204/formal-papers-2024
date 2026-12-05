module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Bor, Mark Spivakovsky, Serge
   Tabachnikov, "Cusps of caustics by reflection in ellipses", arXiv:2406.11074,
   https://arxiv.org/abs/2406.11074, DOI: https://doi.org/10.1112/jlms.70033. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Billiard.ConfocalBilliardMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Axis Cusps of Caustics by Reflection in Ellipses

Formalization of Section 5.2 of Bor–Spivakovsky–Tabachnikov, *Cusps of
caustics by reflection in ellipses* (`main.tex`): the mirror
equation, major- and minor-axis Möbius maps and $\mathrm{PGL}_2(\mathbb{R})$ matrices, exact
bridges to iterated Fréchet derivatives of `Dynamics.ellipseBilliardMap`, hyperbolic convergence
to the foci (with the parabolic circle exception), and global Cayley conjugacy to rotation by
$4\theta$ on the minor axis.

## Main declarations

* **Mirror equation & major-axis Möbius map**: `Papers.arxiv_2406_11074.mirror_equation_iff`,
  `Papers.arxiv_2406_11074.majorAxisMobius`, `Papers.arxiv_2406_11074.majorAxisMobius_eq_focus`,
  `Papers.arxiv_2406_11074.mirrorEquation_majorAxis`, `Papers.arxiv_2406_11074.majorAxisMatrix`,
  `Papers.arxiv_2406_11074.det_majorAxisMatrix`,
  `Papers.arxiv_2406_11074.majorAxisMatrix_mulVec_ratio`.
* **Major-axis billiard bridge & cusp coordinates**:
  `Papers.arxiv_2406_11074.iterate_ellipseBilliardMap_zero`,
  `Papers.arxiv_2406_11074.iterate_ellipseBilliardMap_pi`,
  `Papers.arxiv_2406_11074.fderiv_iterate_ellipseBilliardMap_zero`,
  `Papers.arxiv_2406_11074.fderiv_iterate_ellipseBilliardMap_pi`,
  `Papers.arxiv_2406_11074.majorAxisCuspProj`,
  `Papers.arxiv_2406_11074.majorAxisCuspNegProj`, `Papers.arxiv_2406_11074.majorAxisCuspCoord`,
  `Papers.arxiv_2406_11074.majorAxisCuspNegCoord`,
  `Papers.arxiv_2406_11074.majorAxisCuspCoord_eq_pencil_deriv_zero`,
  `Papers.arxiv_2406_11074.majorAxisCuspNegCoord_eq_pencil_deriv_pi`,
  `Papers.arxiv_2406_11074.majorAxisCuspCoord_eq_iterate_majorAxisMobius`,
  `Papers.arxiv_2406_11074.majorAxisCuspNegCoord_eq_iterate_majorAxisMobius`.
* **Major-axis dynamics & circle exception**: `Papers.arxiv_2406_11074.majorAxisMobius_focus_pos`,
  `Papers.arxiv_2406_11074.majorAxisMobius_focus_neg`,
  `Papers.arxiv_2406_11074.majorAxisMobius_eq_self_iff`,
  `Papers.arxiv_2406_11074.deriv_majorAxisMobius_focus_pos`,
  `Papers.arxiv_2406_11074.one_lt_deriv_majorAxisMobius_focus_pos`,
  `Papers.arxiv_2406_11074.deriv_majorAxisMobius_focus_neg`,
  `Papers.arxiv_2406_11074.deriv_majorAxisMobius_focus_neg_mem_Ioo`,
  `Papers.arxiv_2406_11074.majorAxisMatrix_pow_mulVec_closed`,
  `Papers.arxiv_2406_11074.eventually_majorAxisCuspProj_one_ne_zero`,
  `Papers.arxiv_2406_11074.eventually_majorAxisCuspNegProj_one_ne_zero`,
  `Papers.arxiv_2406_11074.tendsto_majorAxisCuspCoord_even`,
  `Papers.arxiv_2406_11074.tendsto_majorAxisCuspCoord_odd`,
  `Papers.arxiv_2406_11074.tendsto_majorAxisCuspNegCoord_even`,
  `Papers.arxiv_2406_11074.tendsto_majorAxisCuspNegCoord_odd`,
  `Papers.arxiv_2406_11074.majorAxisMobius_circle`,
  `Papers.arxiv_2406_11074.majorAxisCuspCoord_circle`,
  `Papers.arxiv_2406_11074.tendsto_majorAxisCuspCoord_circle`,
  `Papers.arxiv_2406_11074.tendsto_majorAxisCuspNegCoord_circle`.
* **Minor-axis Möbius map, billiard bridge & elliptic conjugacy**:
  `Papers.arxiv_2406_11074.minorAxisMobius`, `Papers.arxiv_2406_11074.minorAxisMobius_eq_focus`,
  `Papers.arxiv_2406_11074.mirrorEquation_minorAxis`, `Papers.arxiv_2406_11074.minorAxisMatrix`,
  `Papers.arxiv_2406_11074.det_minorAxisMatrix`,
  `Papers.arxiv_2406_11074.minorAxisMatrix_mulVec_ratio`,
  `Papers.arxiv_2406_11074.iterate_ellipseBilliardMap_pi_div_two`,
  `Papers.arxiv_2406_11074.iterate_ellipseBilliardMap_neg_pi_div_two`,
  `Papers.arxiv_2406_11074.fderiv_iterate_ellipseBilliardMap_pi_div_two`,
  `Papers.arxiv_2406_11074.fderiv_iterate_ellipseBilliardMap_neg_pi_div_two`,
  `Papers.arxiv_2406_11074.minorAxisCuspProj`, `Papers.arxiv_2406_11074.minorAxisCuspNegProj`,
  `Papers.arxiv_2406_11074.minorAxisCuspCoord`, `Papers.arxiv_2406_11074.minorAxisCuspNegCoord`,
  `Papers.arxiv_2406_11074.minorAxisCuspCoord_eq_pencil_deriv_pi_div_two`,
  `Papers.arxiv_2406_11074.minorAxisCuspNegCoord_eq_pencil_deriv_neg_pi_div_two`,
  `Papers.arxiv_2406_11074.minorAxisCuspCoord_eq_iterate_minorAxisMobius`,
  `Papers.arxiv_2406_11074.minorAxisCuspNegCoord_eq_iterate_minorAxisMobius`,
  `Papers.arxiv_2406_11074.minorAxisMobius_ne_self`,
  `Papers.arxiv_2406_11074.minorAxisMatrix_no_real_eigenvalue`,
  `Papers.arxiv_2406_11074.minorAxisMobiusC`,
  `Papers.arxiv_2406_11074.deriv_minorAxisMobiusC_focus_pos_exp`,
  `Papers.arxiv_2406_11074.deriv_minorAxisMobiusC_focus_neg_exp`,
  `Papers.arxiv_2406_11074.cayleyUnitCircle`,
  `Papers.arxiv_2406_11074.norm_cayleyUnitCircle`,
  `Papers.arxiv_2406_11074.cayleyUnitCircle_eq_iff`,
  `Papers.arxiv_2406_11074.cayleyUnitCircle_minorAxisMatrix_mulVec`,
  `Papers.arxiv_2406_11074.cayleyUnitCircle_minorAxisMatrix_pow_mulVec`.
* **Source-errata counterexamples**:
  `Papers.arxiv_2406_11074.erratum_majorAxis_focus_not_tendsto`,
  `Papers.arxiv_2406_11074.erratum_majorAxis_pole_in_interior`,
  `Papers.arxiv_2406_11074.erratum_minorAxis_circle_not_elliptic`.

## Source correspondence

`main.tex`, Section 5.2:
`\label{eq:mirror}`, `\label{eq:RL}` (`mirror_equation_iff`, `mirrorEquation_majorAxis`,
`mirrorEquation_minorAxis`); `\label{eq:mob}` and major-axis Proposition (`majorAxisMobius`,
`majorAxisMobius_eq_focus`, `fderiv_iterate_ellipseBilliardMap_zero`,
`fderiv_iterate_ellipseBilliardMap_pi`, `majorAxisCuspCoord_eq_pencil_deriv_zero`,
`majorAxisCuspNegCoord_eq_pencil_deriv_pi`, `majorAxisMobius_eq_self_iff`,
`deriv_majorAxisMobius_focus_pos`, `deriv_majorAxisMobius_focus_neg`,
`tendsto_majorAxisCuspCoord_even`, `tendsto_majorAxisCuspCoord_odd`,
`tendsto_majorAxisCuspNegCoord_even`, `tendsto_majorAxisCuspNegCoord_odd`,
`tendsto_majorAxisCuspCoord_circle`, `tendsto_majorAxisCuspNegCoord_circle`);
`\label{eq:mmob}` and minor-axis Proposition (`minorAxisMobius`, `minorAxisMobius_eq_focus`,
`fderiv_iterate_ellipseBilliardMap_pi_div_two`, `fderiv_iterate_ellipseBilliardMap_neg_pi_div_two`,
`minorAxisMobius_ne_self`, `minorAxisMatrix_no_real_eigenvalue`,
`deriv_minorAxisMobiusC_focus_pos_exp`, `deriv_minorAxisMobiusC_focus_neg_exp`,
`cayleyUnitCircle_minorAxisMatrix_mulVec`, `cayleyUnitCircle_minorAxisMatrix_pow_mulVec`).

## Formalization Notes

1. **Major-axis Proposition (lines 883–896)**: claims $O_{2n} \to -F$, $O_{2n+1} \to F$,
   $O'_{2n} \to F$, $O'_{2n+1} \to -F$ for every $|x_0| < a$ via affine iterates $f^n(O)$. In
   fact, $O = F$ is stationary for $O_n$ (`erratum_majorAxis_focus_not_tendsto`), $O = -F$ is
   stationary for $O'_n$, and for $0 < b < a$ the map $f$ has an interior pole
   $x_0 = (a^2 + c^2)/(2a) < a$ giving a cusp at infinity in $\mathbb{R}\mathrm{P}^2$
   (`erratum_majorAxis_pole_in_interior`).
2. **Minor-axis Proposition (lines 925–939)**: omits the non-circularity hypothesis $b < a$. For
   $a = b > 0$, $g(y) = a y / (a - 2 y)$ fixes $0$ with $g'(0) = 1$, hence is parabolic rather
   than elliptic and is not conjugate to rotation by $4\theta = 2\pi$
   (`erratum_minorAxis_circle_not_elliptic`).
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology

namespace Papers.arxiv_2406_11074

/-! ### 1. Mirror equation and major-axis Möbius map -/

section MajorAxisAlgebra

/-- **Optical mirror equation**: for nonzero $d$, $d'$, and $2 k d - 1$,
$1 / d + 1 / d' = 2 k \iff d' = d / (2 k d - 1)$. -/
theorem mirror_equation_iff {d d' k : ℝ} (hd : d ≠ 0) (hd' : d' ≠ 0)
    (hden : 2 * k * d - 1 ≠ 0) : 1 / d + 1 / d' = 2 * k ↔ d' = d / (2 * k * d - 1) :=
  ⟨fun h ↦ by
    have hm := congrArg (· * (d * d')) h
    rw [show (1 / d + 1 / d') * (d * d') = d' + d by field_simp [hd, hd']] at hm
    rw [eq_div_iff hden]; linarith,
   fun h ↦ by rw [h]; field_simp [hd, hden]; ring⟩

/-- Major-axis Möbius map $f(x) = ((2a^2 - b^2) x - 2a(a^2 - b^2)) / (-2ax + 2a^2 - b^2)$. -/
noncomputable def majorAxisMobius (a b x : ℝ) : ℝ :=
  ((2 * a ^ 2 - b ^ 2) * x - 2 * a * (a ^ 2 - b ^ 2)) / (-2 * a * x + (2 * a ^ 2 - b ^ 2))
theorem majorAxisMobius_def (a b x : ℝ) : majorAxisMobius a b x =
    ((2 * a ^ 2 - b ^ 2) * x - 2 * a * (a ^ 2 - b ^ 2)) / (-2 * a * x + (2 * a ^ 2 - b ^ 2)) := rfl

/-- Focal form of `majorAxisMobius` for $0 < b \le a$ and $c = \sqrt{a^2 - b^2}$. -/
theorem majorAxisMobius_eq_focus {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (x : ℝ) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    majorAxisMobius a b x =
      ((a ^ 2 + c ^ 2) * x - 2 * a * c ^ 2) / (-2 * a * x + a ^ 2 + c ^ 2) := by
  intro c; rw [majorAxisMobius_def, Real.sq_sqrt (by nlinarith [hb, hba])]; congr 1 <;> ring

/-- **Major-axis mirror equation**: $1 / (a - x) + 1 / (a + f(x)) = 2 a / b^2$ for $b > 0$,
$x \neq a$, and nonzero Möbius denominator. -/
theorem mirrorEquation_majorAxis {a b x : ℝ} (hb : 0 < b) (hx : x ≠ a)
    (hden : -2 * a * x + (2 * a ^ 2 - b ^ 2) ≠ 0) :
    1 / (a - x) + 1 / (a + majorAxisMobius a b x) = 2 * a / b ^ 2 := by
  have hsum : a + majorAxisMobius a b x =
      b ^ 2 * (a - x) / (-2 * a * x + (2 * a ^ 2 - b ^ 2)) := by
    rw [majorAxisMobius_def, eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]; ring
  rw [hsum]; field_simp [hb.ne', sub_ne_zero.mpr hx.symm, hden]; ring

/-- Projective $2 \times 2$ matrix representing `majorAxisMobius a b` on $\mathbb{R}\mathrm{P}^1$.
-/
def majorAxisMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 * a ^ 2 - b ^ 2, -2 * a * (a ^ 2 - b ^ 2)], ![-2 * a, 2 * a ^ 2 - b ^ 2]]
theorem majorAxisMatrix_def (a b : ℝ) : majorAxisMatrix a b =
    Matrix.of ![![2 * a ^ 2 - b ^ 2, -2 * a * (a ^ 2 - b ^ 2)], ![-2 * a, 2 * a ^ 2 - b ^ 2]] := rfl
@[simp, grind =] theorem majorAxisMatrix_00 (a b : ℝ) :
    majorAxisMatrix a b 0 0 = 2 * a ^ 2 - b ^ 2 := rfl
@[simp, grind =] theorem majorAxisMatrix_01 (a b : ℝ) :
    majorAxisMatrix a b 0 1 = -2 * a * (a ^ 2 - b ^ 2) := rfl
@[simp, grind =] theorem majorAxisMatrix_10 (a b : ℝ) : majorAxisMatrix a b 1 0 = -2 * a := rfl
@[simp, grind =] theorem majorAxisMatrix_11 (a b : ℝ) :
    majorAxisMatrix a b 1 1 = 2 * a ^ 2 - b ^ 2 := rfl

/-- The determinant of `majorAxisMatrix a b` equals $b^4$. -/
theorem det_majorAxisMatrix (a b : ℝ) : (majorAxisMatrix a b).det = b ^ 4 := by
  rw [Matrix.det_fin_two]; simp only [majorAxisMatrix_00, majorAxisMatrix_01,
    majorAxisMatrix_10, majorAxisMatrix_11]; ring

/-- Projective action of `majorAxisMatrix a b` induces `majorAxisMobius a b` on $v_0 / v_1$. -/
theorem majorAxisMatrix_mulVec_ratio (a b : ℝ) {v : Fin 2 → ℝ} (hv : v 1 ≠ 0) :
    ((majorAxisMatrix a b).mulVec v 0) / ((majorAxisMatrix a b).mulVec v 1) =
      majorAxisMobius a b (v 0 / v 1) := by
  rw [majorAxisMobius_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, majorAxisMatrix_00,
    majorAxisMatrix_01, majorAxisMatrix_10, majorAxisMatrix_11]
  rw [show (2 * a ^ 2 - b ^ 2) * v 0 + -2 * a * (a ^ 2 - b ^ 2) * v 1 =
        ((2 * a ^ 2 - b ^ 2) * (v 0 / v 1) - 2 * a * (a ^ 2 - b ^ 2)) * v 1 by
      field_simp [hv]; ring,
    show -2 * a * v 0 + (2 * a ^ 2 - b ^ 2) * v 1 =
        (-2 * a * (v 0 / v 1) + (2 * a ^ 2 - b ^ 2)) * v 1 by field_simp [hv],
    mul_div_mul_right _ _ hv]

end MajorAxisAlgebra

/-! ### 2. Shared axis billiard bridge and major-axis cusp coordinates -/

section AxisBilliardBridge

private lemma ellipseBilliardMap_add_nat_mul_pi (a b α p : ℝ) (k : ℕ) :
    Dynamics.ellipseBilliardMap a b (α + (k : ℝ) * Real.pi, p) =
      ((Dynamics.ellipseBilliardMap a b (α, p)).1 + (k : ℝ) * Real.pi,
        (Dynamics.ellipseBilliardMap a b (α, p)).2) := by
  induction k with
  | zero => simp only [Nat.cast_zero, zero_mul, add_zero]
  | succ k ih =>
    push_cast
    rw [show α + ((k : ℝ) + 1) * Real.pi = (α + (k : ℝ) * Real.pi) + Real.pi by ring,
      Dynamics.ellipseBilliardMap_add_pi, ih]; exact Prod.ext (by ring) rfl

private lemma iterate_axis_aux {a b α : ℝ}
    (hstep : Dynamics.ellipseBilliardMap a b (α, 0) = (α + Real.pi, 0)) (n : ℕ) :
    (Dynamics.ellipseBilliardMap a b)^[n] (α, 0) = (α + (n : ℝ) * Real.pi, 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ellipseBilliardMap_add_nat_mul_pi, hstep]
    push_cast; exact Prod.ext (by ring) rfl

private lemma fderiv_add_nat_mul_pi (a b α p : ℝ) (k : ℕ) :
    fderiv ℝ (Dynamics.ellipseBilliardMap a b) (α + (k : ℝ) * Real.pi, p) =
      fderiv ℝ (Dynamics.ellipseBilliardMap a b) (α, p) := by
  have hfun : (fun z : ℝ × ℝ ↦ Dynamics.ellipseBilliardMap a b (z + ((k : ℝ) * Real.pi, 0))) =
      fun z ↦ Dynamics.ellipseBilliardMap a b z + ((k : ℝ) * Real.pi, 0) := by
    funext z
    rw [show z + ((k : ℝ) * Real.pi, 0) = (z.1 + (k : ℝ) * Real.pi, z.2) from
      Prod.ext rfl (add_zero z.2), ellipseBilliardMap_add_nat_mul_pi]
    exact Prod.ext rfl (add_zero _).symm
  rw [← show ((α, p) : ℝ × ℝ) + ((k : ℝ) * Real.pi, 0) = (α + (k : ℝ) * Real.pi, p) from
      Prod.ext rfl (add_zero p),
    ← fderiv_comp_add_right ((k : ℝ) * Real.pi, 0), hfun,
    fderiv_add_const ((k : ℝ) * Real.pi, 0)]

private lemma differentiableAt_iterate_billiard {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) {r : ℝ × ℝ} (hr : r ∈ Dynamics.ellipsePhaseSpace a b) :
    DifferentiableAt ℝ ((Dynamics.ellipseBilliardMap a b)^[n]) r := by
  induction n with
  | zero => exact differentiableAt_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (Dynamics.analyticAt_ellipseBilliardMap ha hb
      ((Dynamics.mapsTo_ellipseBilliardMap ha hb).iterate n hr)).differentiableAt.comp r ih

private lemma fderiv_iterate_matrix_aux {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (r₀ : ℝ × ℝ) (hr₀ : r₀ ∈ Dynamics.ellipsePhaseSpace a b)
    (horbit : ∀ k : ℕ, (Dynamics.ellipseBilliardMap a b)^[k] r₀ = (r₀.1 + (k : ℝ) * Real.pi, r₀.2))
    (hf0 : ∀ u v : ℝ, fderiv ℝ (Dynamics.ellipseBilliardMap a b) r₀ (u, v) =
      (s * (M.mulVec ![v, u] 1), s * (M.mulVec ![v, u] 0))) (n : ℕ) (u v : ℝ) :
    fderiv ℝ ((Dynamics.ellipseBilliardMap a b)^[n]) r₀ (u, v) =
      (s ^ n * ((M ^ n).mulVec ![v, u] 1), s ^ n * ((M ^ n).mulVec ![v, u] 0)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ']
    have hrn := (Dynamics.mapsTo_ellipseBilliardMap ha hb).iterate n hr₀
    rw [fderiv_comp r₀ (Dynamics.analyticAt_ellipseBilliardMap ha hb hrn).differentiableAt
        (differentiableAt_iterate_billiard ha hb n hr₀),
      ContinuousLinearMap.comp_apply, horbit n, fderiv_add_nat_mul_pi, ih, hf0]
    have hv : ![s ^ n * ((M ^ n).mulVec ![v, u] 0), s ^ n * ((M ^ n).mulVec ![v, u] 1)] =
        (s ^ n) • ((M ^ n).mulVec ![v, u]) := by ext i; fin_cases i <;> rfl
    rw [hv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ']
    refine Prod.ext ?_ ?_ <;> simp only [Pi.smul_apply, smul_eq_mul] <;> ring

private lemma pencil_deriv_ratio_aux {a b α₀ p' s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : (α₀, (0 : ℝ)) ∈ Dynamics.ellipsePhaseSpace a b) {γ : ℝ → ℝ × ℝ}
    (hγ0 : γ α₀ = (α₀, 0)) (hγ : HasDerivAt γ (1, p') α₀)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hs : s ≠ 0) (n : ℕ) (σ : ℝ)
    (hf : fderiv ℝ ((Dynamics.ellipseBilliardMap a b)^[n]) (α₀, 0) (1, p') =
      (s ^ n * ((M ^ n).mulVec ![p', 1] 1), s ^ n * ((M ^ n).mulVec ![p', 1] 0))) :
    let w := deriv (fun α : ℝ ↦ (Dynamics.ellipseBilliardMap a b)^[n] (γ α)) α₀
    w = fderiv ℝ ((Dynamics.ellipseBilliardMap a b)^[n]) (α₀, 0) (1, p') ∧
      σ * w.2 / w.1 = (σ * ((M ^ n).mulVec ![p', 1] 0)) / ((M ^ n).mulVec ![p', 1] 1) := by
  have hT := (differentiableAt_iterate_billiard ha hb n hp).hasFDerivAt
  rw [← hγ0] at hT; have hcomp := hT.comp_hasDerivAt α₀ hγ; rw [hγ0] at hcomp
  have hd : deriv (fun α : ℝ ↦ (Dynamics.ellipseBilliardMap a b)^[n] (γ α)) α₀ =
      fderiv ℝ ((Dynamics.ellipseBilliardMap a b)^[n]) (α₀, 0) (1, p') := hcomp.deriv
  refine ⟨hd, ?_⟩
  rw [hd, hf, show σ * (s ^ n * ((M ^ n).mulVec ![p', 1] 0)) =
      s ^ n * (σ * ((M ^ n).mulVec ![p', 1] 0)) by ring, mul_div_mul_left _ _ (pow_ne_zero n hs)]

private lemma matrix_pow_ratio_eq_iterate (M : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ → ℝ)
    (hr : ∀ v : Fin 2 → ℝ, v 1 ≠ 0 → (M.mulVec v 0) / (M.mulVec v 1) = f (v 0 / v 1))
    (x₀ : ℝ) (n : ℕ) (hden : ∀ k < n, ((M ^ k).mulVec ![x₀, 1] 1) ≠ 0) :
    (((M ^ n).mulVec ![x₀, 1] 0) / ((M ^ n).mulVec ![x₀, 1] 1)) = f^[n] x₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, hr _ (hden n (Nat.lt_succ_self n)),
      ih (fun k hk ↦ hden k (Nat.lt_succ_of_lt hk)), Function.iterate_succ_apply']

private lemma axis_phase {a b α : ℝ} (h : 0 < a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) :
    (α, (0 : ℝ)) ∈ Dynamics.ellipsePhaseSpace a b := by
  rw [Dynamics.mem_ellipsePhaseSpace_iff, Dynamics.confocalParam_apply]; linarith

/-- Major-axis orbit starting at $(0, 0)$: $T_{a, b}^n(0, 0) = (n \pi, 0)$. -/
theorem iterate_ellipseBilliardMap_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (Dynamics.ellipseBilliardMap a b)^[n] (0, 0) = ((n : ℝ) * Real.pi, 0) := by
  simpa using iterate_axis_aux (α := 0) (by simpa using Dynamics.ellipseBilliardMap_zero ha hb) n

/-- Major-axis orbit starting at $(\pi, 0)$: $T_{a, b}^n(\pi, 0) = ((n + 1) \pi, 0)$. -/
theorem iterate_ellipseBilliardMap_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (Dynamics.ellipseBilliardMap a b)^[n] (Real.pi, 0) = (((n : ℝ) + 1) * Real.pi, 0) := by
  rw [← Dynamics.ellipseBilliardMap_zero ha hb, ← Function.iterate_succ_apply,
    iterate_ellipseBilliardMap_zero ha hb]; push_cast; rfl

private lemma fderiv_majorMatrix_eq {a b u v : ℝ} (hb : 0 < b) :
    ((2 * a ^ 2 / b ^ 2 - 1) * u - (2 * a / b ^ 2) * v,
      (2 * a - 2 * a ^ 3 / b ^ 2) * u + (2 * a ^ 2 / b ^ 2 - 1) * v) =
    ((b ^ 2)⁻¹ * ((majorAxisMatrix a b).mulVec ![v, u] 1),
      (b ^ 2)⁻¹ * ((majorAxisMatrix a b).mulVec ![v, u] 0)) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, majorAxisMatrix_00,
    majorAxisMatrix_01, majorAxisMatrix_10, majorAxisMatrix_11, Matrix.cons_val]
  refine Prod.ext ?_ ?_ <;> (field_simp [hb.ne']; ring)

/-- Exact Fréchet derivative of $T_{a, b}^n$ at $(0, 0)$ along $(1, x_0)$. -/
theorem fderiv_iterate_ellipseBilliardMap_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    (x₀ : ℝ) :
    fderiv ℝ ((Dynamics.ellipseBilliardMap a b)^[n]) (0, 0) (1, x₀) =
      ((b ^ 2)⁻¹ ^ n * (((majorAxisMatrix a b) ^ n).mulVec ![x₀, 1] 1),
        (b ^ 2)⁻¹ ^ n * (((majorAxisMatrix a b) ^ n).mulVec ![x₀, 1] 0)) :=
  fderiv_iterate_matrix_aux ha hb (majorAxisMatrix a b) (0, 0)
    (axis_phase (by simp [sq_pos_of_pos hb]))
    (fun k ↦ by rw [iterate_ellipseBilliardMap_zero ha hb, zero_add])
    (fun _ _ ↦ (Dynamics.fderiv_ellipseBilliardMap_zero ha hb _ _).trans (fderiv_majorMatrix_eq hb))
    n 1 x₀

/-- Exact Fréchet derivative of $T_{a, b}^n$ at $(\pi, 0)$ along $(1, -x_0)$. -/
theorem fderiv_iterate_ellipseBilliardMap_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    (x₀ : ℝ) :
    fderiv ℝ ((Dynamics.ellipseBilliardMap a b)^[n]) (Real.pi, 0) (1, -x₀) =
      ((b ^ 2)⁻¹ ^ n * (((majorAxisMatrix a b) ^ n).mulVec ![-x₀, 1] 1),
        (b ^ 2)⁻¹ ^ n * (((majorAxisMatrix a b) ^ n).mulVec ![-x₀, 1] 0)) :=
  fderiv_iterate_matrix_aux ha hb (majorAxisMatrix a b) (Real.pi, 0)
    (axis_phase (by simp [sq_pos_of_pos hb]))
    (fun k ↦ by rw [iterate_ellipseBilliardMap_pi ha hb]; exact Prod.ext (by ring) rfl)
    (fun _ _ ↦ (Dynamics.fderiv_ellipseBilliardMap_pi ha hb _ _).trans (fderiv_majorMatrix_eq hb))
    n 1 (-x₀)

/-- Projective coordinates of the $n$-th positive-direction major-axis cusp. -/
def majorAxisCuspProj (a b x₀ : ℝ) (n : ℕ) : Fin 2 → ℝ :=
  ![(-1 : ℝ) ^ n * (((majorAxisMatrix a b) ^ n).mulVec ![x₀, 1] 0),
    ((majorAxisMatrix a b) ^ n).mulVec ![x₀, 1] 1]
theorem majorAxisCuspProj_def (a b x₀ : ℝ) (n : ℕ) : majorAxisCuspProj a b x₀ n =
    ![(-1 : ℝ) ^ n * (((majorAxisMatrix a b) ^ n).mulVec ![x₀, 1] 0),
      ((majorAxisMatrix a b) ^ n).mulVec ![x₀, 1] 1] := rfl
@[simp, grind =] theorem majorAxisCuspProj_apply_zero (a b x₀ : ℝ) (n : ℕ) :
    majorAxisCuspProj a b x₀ n 0 =
      (-1 : ℝ) ^ n * (((majorAxisMatrix a b) ^ n).mulVec ![x₀, 1] 0) := rfl
@[simp, grind =] theorem majorAxisCuspProj_apply_one (a b x₀ : ℝ) (n : ℕ) :
    majorAxisCuspProj a b x₀ n 1 = ((majorAxisMatrix a b) ^ n).mulVec ![x₀, 1] 1 := rfl
@[simp, grind =] theorem majorAxisCuspProj_zero_step (a b x₀ : ℝ) :
    majorAxisCuspProj a b x₀ 0 = ![x₀, 1] := by ext i; fin_cases i <;> simp [majorAxisCuspProj]

/-- Projective coordinates of the $n$-th negative-direction major-axis cusp. -/
def majorAxisCuspNegProj (a b x₀ : ℝ) (n : ℕ) : Fin 2 → ℝ :=
  ![(-1 : ℝ) ^ (n + 1) * (((majorAxisMatrix a b) ^ n).mulVec ![-x₀, 1] 0),
    ((majorAxisMatrix a b) ^ n).mulVec ![-x₀, 1] 1]
theorem majorAxisCuspNegProj_def (a b x₀ : ℝ) (n : ℕ) : majorAxisCuspNegProj a b x₀ n =
    ![(-1 : ℝ) ^ (n + 1) * (((majorAxisMatrix a b) ^ n).mulVec ![-x₀, 1] 0),
      ((majorAxisMatrix a b) ^ n).mulVec ![-x₀, 1] 1] := rfl
@[simp, grind =] theorem majorAxisCuspNegProj_apply_zero (a b x₀ : ℝ) (n : ℕ) :
    majorAxisCuspNegProj a b x₀ n 0 =
      (-1 : ℝ) ^ (n + 1) * (((majorAxisMatrix a b) ^ n).mulVec ![-x₀, 1] 0) := rfl
@[simp, grind =] theorem majorAxisCuspNegProj_apply_one (a b x₀ : ℝ) (n : ℕ) :
    majorAxisCuspNegProj a b x₀ n 1 = ((majorAxisMatrix a b) ^ n).mulVec ![-x₀, 1] 1 := rfl
@[simp, grind =] theorem majorAxisCuspNegProj_zero_step (a b x₀ : ℝ) :
    majorAxisCuspNegProj a b x₀ 0 = ![x₀, 1] := by
  ext i; fin_cases i <;> simp [majorAxisCuspNegProj]

/-- Affine $x$-coordinate of the $n$-th positive-direction major-axis cusp. -/
noncomputable def majorAxisCuspCoord (a b x₀ : ℝ) (n : ℕ) : ℝ :=
  majorAxisCuspProj a b x₀ n 0 / majorAxisCuspProj a b x₀ n 1
theorem majorAxisCuspCoord_def (a b x₀ : ℝ) (n : ℕ) : majorAxisCuspCoord a b x₀ n =
    majorAxisCuspProj a b x₀ n 0 / majorAxisCuspProj a b x₀ n 1 := rfl
@[simp, grind =] theorem majorAxisCuspCoord_zero (a b x₀ : ℝ) :
    majorAxisCuspCoord a b x₀ 0 = x₀ := by simp [majorAxisCuspCoord]

/-- Affine $x$-coordinate of the $n$-th negative-direction major-axis cusp. -/
noncomputable def majorAxisCuspNegCoord (a b x₀ : ℝ) (n : ℕ) : ℝ :=
  majorAxisCuspNegProj a b x₀ n 0 / majorAxisCuspNegProj a b x₀ n 1
theorem majorAxisCuspNegCoord_def (a b x₀ : ℝ) (n : ℕ) : majorAxisCuspNegCoord a b x₀ n =
    majorAxisCuspNegProj a b x₀ n 0 / majorAxisCuspNegProj a b x₀ n 1 := rfl
@[simp, grind =] theorem majorAxisCuspNegCoord_zero (a b x₀ : ℝ) :
    majorAxisCuspNegCoord a b x₀ 0 = x₀ := by simp [majorAxisCuspNegCoord]

/-- Symmetry $O'_n(x_0) = -O_n(-x_0)$ on the major axis. -/
theorem majorAxisCuspNegCoord_eq_neg (a b x₀ : ℝ) (n : ℕ) :
    majorAxisCuspNegCoord a b x₀ n = -majorAxisCuspCoord a b (-x₀) n := by
  rw [majorAxisCuspNegCoord_def, majorAxisCuspCoord_def, majorAxisCuspNegProj_apply_zero,
    majorAxisCuspNegProj_apply_one, majorAxisCuspProj_apply_zero, majorAxisCuspProj_apply_one,
    pow_succ]; ring

/-- Pencil derivative bridge at $\alpha = 0$ along $\gamma_O(\alpha) = (\alpha, x_0 \sin\alpha)$.
-/
theorem majorAxisCuspCoord_eq_pencil_deriv_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    (x₀ : ℝ) :
    let w := deriv (fun α : ℝ ↦ (Dynamics.ellipseBilliardMap a b)^[n] (α, x₀ * Real.sin α)) 0
    w = fderiv ℝ ((Dynamics.ellipseBilliardMap a b)^[n]) (0, 0) (1, x₀) ∧
      (-1 : ℝ) ^ n * w.2 / w.1 = majorAxisCuspCoord a b x₀ n :=
  pencil_deriv_ratio_aux ha hb (axis_phase (by simp [sq_pos_of_pos hb])) (by simp)
    (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ))
      (by simpa using (Real.hasDerivAt_sin 0).const_mul x₀))
    (majorAxisMatrix a b) (inv_ne_zero (pow_ne_zero 2 hb.ne')) n ((-1 : ℝ) ^ n)
    (fderiv_iterate_ellipseBilliardMap_zero ha hb n x₀)

/-- Pencil derivative bridge at $\alpha = \pi$ along
$\gamma_O(\alpha) = (\alpha, x_0 \sin\alpha)$. -/
theorem majorAxisCuspNegCoord_eq_pencil_deriv_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    (x₀ : ℝ) :
    let w := deriv (fun α : ℝ ↦ (Dynamics.ellipseBilliardMap a b)^[n] (α, x₀ * Real.sin α)) Real.pi
    w = fderiv ℝ ((Dynamics.ellipseBilliardMap a b)^[n]) (Real.pi, 0) (1, -x₀) ∧
      (-1 : ℝ) ^ (n + 1) * w.2 / w.1 = majorAxisCuspNegCoord a b x₀ n :=
  pencil_deriv_ratio_aux ha hb (axis_phase (by simp [sq_pos_of_pos hb])) (by simp)
    (HasDerivAt.prodMk (hasDerivAt_id Real.pi)
      (by simpa using (Real.hasDerivAt_sin Real.pi).const_mul x₀))
    (majorAxisMatrix a b) (inv_ne_zero (pow_ne_zero 2 hb.ne')) n ((-1 : ℝ) ^ (n + 1))
    (fderiv_iterate_ellipseBilliardMap_pi ha hb n x₀)

/-- Whenever intermediate denominators are nonzero, $O_n = (-1)^n f^n(x_0)$. -/
theorem majorAxisCuspCoord_eq_iterate_majorAxisMobius (a b x₀ : ℝ) (n : ℕ)
    (hden : ∀ k < n, majorAxisCuspProj a b x₀ k 1 ≠ 0) :
    majorAxisCuspCoord a b x₀ n = (-1 : ℝ) ^ n * (majorAxisMobius a b)^[n] x₀ := by
  rw [majorAxisCuspCoord_def, majorAxisCuspProj_apply_zero, majorAxisCuspProj_apply_one,
    mul_div_assoc, matrix_pow_ratio_eq_iterate (majorAxisMatrix a b) (majorAxisMobius a b)
      (fun _ hv ↦ majorAxisMatrix_mulVec_ratio a b hv) x₀ n hden]

/-- Whenever intermediate denominators are nonzero, $O'_n = (-1)^{n+1} f^n(-x_0)$. -/
theorem majorAxisCuspNegCoord_eq_iterate_majorAxisMobius (a b x₀ : ℝ) (n : ℕ)
    (hden : ∀ k < n, majorAxisCuspNegProj a b x₀ k 1 ≠ 0) :
    majorAxisCuspNegCoord a b x₀ n = (-1 : ℝ) ^ (n + 1) * (majorAxisMobius a b)^[n] (-x₀) := by
  rw [majorAxisCuspNegCoord_def, majorAxisCuspNegProj_apply_zero, majorAxisCuspNegProj_apply_one,
    mul_div_assoc, matrix_pow_ratio_eq_iterate (majorAxisMatrix a b) (majorAxisMobius a b)
      (fun _ hv ↦ majorAxisMatrix_mulVec_ratio a b hv) (-x₀) n hden]

end AxisBilliardBridge

/-! ### 3. Major-axis fixed points, derivatives, asymptotics, and circle exception -/

section MajorAxisDynamics

private lemma focus_bounds {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    0 < c ∧ c < a ∧ c ^ 2 = a ^ 2 - b ^ 2 := by
  intro c; have hc2 : c ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith [hb, hba])
  exact ⟨Real.sqrt_pos.mpr (by nlinarith [hb, hba]), by nlinarith [sq_pos_of_pos hb, hc2, hba], hc2⟩

private lemma majorAxis_focus_sign {a b s : ℝ} (hb : 0 < b) (hba : b ≤ a) (hs : s ^ 2 = 1) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    (majorAxisMatrix a b).mulVec ![s * c, 1] = ((a - s * c) ^ 2) • ![s * c, 1] ∧
      majorAxisMobius a b (s * c) = s * c := by
  intro c
  have hc2 : c ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith [hb, hba])
  have hb2 : b ^ 2 = a ^ 2 - c ^ 2 := by linarith
  have heig : (majorAxisMatrix a b).mulVec ![s * c, 1] = ((a - s * c) ^ 2) • ![s * c, 1] := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, majorAxisMatrix_00,
        majorAxisMatrix_01, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hb2]; linear_combination (2 * a * c ^ 2 - s * c ^ 3) * hs
    · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, majorAxisMatrix_10,
        majorAxisMatrix_11, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hb2]; linear_combination -(c ^ 2) * hs
  refine ⟨heig, ?_⟩
  have hne : a - s * c ≠ 0 := fun h ↦ by
    have : a ^ 2 = c ^ 2 := by linear_combination (a + s * c) * h + c ^ 2 * hs
    nlinarith [sq_pos_of_pos hb, hc2]
  have hr := majorAxisMatrix_mulVec_ratio a b (v := ![s * c, 1]) one_ne_zero
  rw [heig] at hr; simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, div_one] at hr
  rw [← hr, mul_div_cancel_left₀ _ (pow_ne_zero 2 hne)]

/-- Positive-focus fixed point of `majorAxisMobius a b` ($0 < b \le a$). -/
theorem majorAxisMobius_focus_pos {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    majorAxisMobius a b c = c := by
  simpa using (majorAxis_focus_sign hb hba (s := 1) (by norm_num)).2

/-- Negative-focus fixed point of `majorAxisMobius a b` ($0 < b \le a$). -/
theorem majorAxisMobius_focus_neg {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    majorAxisMobius a b (-c) = -c := by
  simpa using (majorAxis_focus_sign hb hba (s := -1) (by norm_num)).2

/-- Complete fixed-point classification of `majorAxisMobius a b` for $0 < b \le a$. -/
theorem majorAxisMobius_eq_self_iff {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (x : ℝ) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    majorAxisMobius a b x = x ↔ x = c ∨ x = -c := by
  intro c; have ha : 0 < a := lt_of_lt_of_le hb hba
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl); exacts [majorAxisMobius_focus_pos hb hba,
    majorAxisMobius_focus_neg hb hba]⟩
  rw [majorAxisMobius_eq_focus hb hba] at h
  by_cases hd : -2 * a * x + a ^ 2 + c ^ 2 = 0
  · rw [hd, div_zero] at h; exfalso; rw [← h] at hd; nlinarith [sq_pos_of_pos ha, sq_nonneg c]
  · rw [div_eq_iff hd] at h; exact sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith)

/-- General derivative of `majorAxisMobius a b`: $f'(x) = b^4 / (-2 a x + 2 a^2 - b^2)^2$. -/
theorem hasDerivAt_majorAxisMobius {a b x : ℝ} (hden : -2 * a * x + (2 * a ^ 2 - b ^ 2) ≠ 0) :
    HasDerivAt (majorAxisMobius a b) (b ^ 4 / (-2 * a * x + (2 * a ^ 2 - b ^ 2)) ^ 2) x := by
  rw [show majorAxisMobius a b = fun t ↦
      ((2 * a ^ 2 - b ^ 2) * t - 2 * a * (a ^ 2 - b ^ 2)) / (-2 * a * t + (2 * a ^ 2 - b ^ 2)) from
    funext (majorAxisMobius_def a b)]
  have hnum : HasDerivAt (fun t ↦ (2 * a ^ 2 - b ^ 2) * t - 2 * a * (a ^ 2 - b ^ 2))
      (2 * a ^ 2 - b ^ 2) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 * a ^ 2 - b ^ 2)).sub_const
      (2 * a * (a ^ 2 - b ^ 2))
  have hd : HasDerivAt (fun t ↦ -2 * a * t + (2 * a ^ 2 - b ^ 2)) (-2 * a) x := by
    simpa using ((hasDerivAt_id x).const_mul (-2 * a)).add_const (2 * a ^ 2 - b ^ 2)
  refine (hnum.fun_div hd hden).congr_deriv ?_; field_simp [hden]; ring

private lemma deriv_majorAxisMobius_focus_sign {a b s : ℝ} (hb : 0 < b) (hba : b < a)
    (hs : s ^ 2 = 1) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    deriv (majorAxisMobius a b) (s * c) = (a + s * c) ^ 2 / (a - s * c) ^ 2 := by
  intro c; have hc2 : c ^ 2 = a ^ 2 - b ^ 2 := (focus_bounds hb hba).2.2
  have hne : a - s * c ≠ 0 := fun h ↦ by
    have : a ^ 2 = c ^ 2 := by linear_combination (a + s * c) * h + c ^ 2 * hs
    nlinarith [sq_pos_of_pos hb, hc2]
  have hd : -2 * a * (s * c) + (2 * a ^ 2 - b ^ 2) = (a - s * c) ^ 2 := by
    linear_combination -hc2 - c ^ 2 * hs
  have hb4 : b ^ 4 = ((a - s * c) * (a + s * c)) ^ 2 := by
    rw [show b ^ 4 = (b ^ 2) ^ 2 by ring,
      show b ^ 2 = (a - s * c) * (a + s * c) by linear_combination hc2 + c ^ 2 * hs]
  rw [(hasDerivAt_majorAxisMobius (by rw [hd]; exact pow_ne_zero 2 hne)).deriv, hd, hb4]
  field_simp [hne]

/-- Derivative at the positive focus: $f'(c) = (a + c)^2 / (a - c)^2$ ($0 < b < a$). -/
theorem deriv_majorAxisMobius_focus_pos {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    deriv (majorAxisMobius a b) c = (a + c) ^ 2 / (a - c) ^ 2 := by
  simpa using deriv_majorAxisMobius_focus_sign hb hba (s := 1) (by norm_num)

/-- The positive focus $c$ is unstable: $f'(c) > 1$ for $0 < b < a$. -/
theorem one_lt_deriv_majorAxisMobius_focus_pos {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    1 < deriv (majorAxisMobius a b) c := by
  intro c; obtain ⟨hcpos, hca, _⟩ := focus_bounds hb hba
  rw [deriv_majorAxisMobius_focus_pos hb hba, one_lt_div (sq_pos_of_pos (sub_pos.mpr hca))]
  nlinarith

/-- Derivative at the negative focus: $f'(-c) = (a - c)^2 / (a + c)^2$ ($0 < b < a$). -/
theorem deriv_majorAxisMobius_focus_neg {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    deriv (majorAxisMobius a b) (-c) = (a - c) ^ 2 / (a + c) ^ 2 := by
  simpa [sub_neg_eq_add, ← sub_eq_add_neg] using
    deriv_majorAxisMobius_focus_sign hb hba (s := -1) (by norm_num)

/-- The negative focus $-c$ is attracting: $0 < f'(-c) < 1$ for $0 < b < a$. -/
theorem deriv_majorAxisMobius_focus_neg_mem_Ioo {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    0 < deriv (majorAxisMobius a b) (-c) ∧ deriv (majorAxisMobius a b) (-c) < 1 := by
  intro c; obtain ⟨hcpos, hca, _⟩ := focus_bounds hb hba
  have hac : 0 < a + c := by linarith
  rw [deriv_majorAxisMobius_focus_neg hb hba]
  exact ⟨div_pos (sq_pos_of_pos (sub_pos.mpr hca)) (sq_pos_of_pos hac),
    (div_lt_one (sq_pos_of_pos hac)).mpr (by nlinarith)⟩

/-- Positive-focus eigenvector of `majorAxisMatrix a b` with eigenvalue $(a - c)^2$. -/
theorem majorAxisMatrix_mulVec_focus_pos {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    (majorAxisMatrix a b).mulVec ![c, 1] = ((a - c) ^ 2) • ![c, 1] := by
  simpa using (majorAxis_focus_sign hb hba (s := 1) (by norm_num)).1

/-- Negative-focus eigenvector of `majorAxisMatrix a b` with eigenvalue $(a + c)^2$. -/
theorem majorAxisMatrix_mulVec_focus_neg {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    (majorAxisMatrix a b).mulVec ![-c, 1] = ((a + c) ^ 2) • ![-c, 1] := by
  simpa [sub_neg_eq_add] using (majorAxis_focus_sign hb hba (s := -1) (by norm_num)).1

private lemma matrix_pow_mulVec_eigenvector {M : Matrix (Fin 2) (Fin 2) ℝ} {v : Fin 2 → ℝ}
    {μ : ℝ} (hv : M.mulVec v = μ • v) (n : ℕ) : (M ^ n).mulVec v = (μ ^ n) • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul,
      ← pow_succ]

/-- Exact eigenbasis formula for `((majorAxisMatrix a b) ^ n).mulVec ![x₀, 1]` ($0 < b < a$). -/
theorem majorAxisMatrix_pow_mulVec_closed {a b : ℝ} (hb : 0 < b) (hba : b < a) (x₀ : ℝ)
    (n : ℕ) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    ((majorAxisMatrix a b) ^ n).mulVec ![x₀, 1] =
      ((c + x₀) / (2 * c) * ((a - c) ^ 2) ^ n) • ![c, 1] +
        ((c - x₀) / (2 * c) * ((a + c) ^ 2) ^ n) • ![-c, 1] := by
  intro c; have hc : c ≠ 0 := (focus_bounds hb hba).1.ne'
  have hd : (![x₀, 1] : Fin 2 → ℝ) =
      ((c + x₀) / (2 * c)) • ![c, 1] + ((c - x₀) / (2 * c)) • ![-c, 1] := by
    ext i; fin_cases i
    · change x₀ = (c + x₀) / (2 * c) * c + (c - x₀) / (2 * c) * (-c); field_simp [hc]; ring
    · change (1 : ℝ) = (c + x₀) / (2 * c) * 1 + (c - x₀) / (2 * c) * 1; field_simp [hc]; ring
  rw [hd, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    matrix_pow_mulVec_eigenvector (majorAxisMatrix_mulVec_focus_pos hb hba.le) n,
    matrix_pow_mulVec_eigenvector (majorAxisMatrix_mulVec_focus_neg hb hba.le) n,
    smul_smul, smul_smul]

private lemma majorAxis_limit_aux {a b : ℝ} (hb : 0 < b) (hba : b < a) {x₀ : ℝ}
    (hx : x₀ ≠ Real.sqrt (a ^ 2 - b ^ 2)) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    (∀ᶠ n : ℕ in atTop, (((majorAxisMatrix a b) ^ n).mulVec ![x₀, 1] 1) ≠ 0) ∧
    Tendsto (fun n : ℕ ↦
        (((majorAxisMatrix a b) ^ n).mulVec ![x₀, 1] 0) /
          (((majorAxisMatrix a b) ^ n).mulVec ![x₀, 1] 1))
      atTop (nhds (-c)) := by
  intro c; obtain ⟨hcpos, hca, _⟩ := focus_bounds hb hba
  have hc : c ≠ 0 := hcpos.ne'; have hac : 0 < a + c := by linarith
  have hcx : c - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  set r : ℝ := (a - c) ^ 2 / (a + c) ^ 2
  have hpow : Tendsto (fun n : ℕ ↦ r ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (sq_nonneg _) (sq_nonneg _))
      ((div_lt_one (sq_pos_of_pos hac)).mpr (by nlinarith [sub_pos.mpr hca]))
  have ht0 : Tendsto (fun n : ℕ ↦ (((majorAxisMatrix a b) ^ n).mulVec ![x₀, 1] 0) /
      (((a + c) ^ 2) ^ n)) atTop (nhds (-((c - x₀) / 2))) :=
    (by simpa using (hpow.const_mul ((c + x₀) / 2)).sub_const ((c - x₀) / 2) :
      Tendsto (fun n : ℕ ↦ (c + x₀) / 2 * r ^ n - (c - x₀) / 2) atTop
        (nhds (-((c - x₀) / 2)))).congr fun n ↦ by
      have hcl := congrFun (majorAxisMatrix_pow_mulVec_closed hb hba x₀ n) 0
      change (((majorAxisMatrix a b) ^ n).mulVec ![x₀, 1] 0) =
        (c + x₀) / (2 * c) * ((a - c) ^ 2) ^ n * c +
          (c - x₀) / (2 * c) * ((a + c) ^ 2) ^ n * (-c) at hcl
      rw [hcl]; simp only [r, div_pow]
      field_simp [hc, pow_ne_zero n (pow_ne_zero 2 hac.ne')]; ring
  have ht1 : Tendsto (fun n : ℕ ↦ (((majorAxisMatrix a b) ^ n).mulVec ![x₀, 1] 1) /
      (((a + c) ^ 2) ^ n)) atTop (nhds ((c - x₀) / (2 * c))) :=
    (by simpa using (hpow.const_mul ((c + x₀) / (2 * c))).add_const ((c - x₀) / (2 * c)) :
      Tendsto (fun n : ℕ ↦ (c + x₀) / (2 * c) * r ^ n + (c - x₀) / (2 * c)) atTop
        (nhds ((c - x₀) / (2 * c)))).congr fun n ↦ by
      have hcl := congrFun (majorAxisMatrix_pow_mulVec_closed hb hba x₀ n) 1
      change (((majorAxisMatrix a b) ^ n).mulVec ![x₀, 1] 1) =
        (c + x₀) / (2 * c) * ((a - c) ^ 2) ^ n * 1 +
          (c - x₀) / (2 * c) * ((a + c) ^ 2) ^ n * 1 at hcl
      rw [hcl]; simp only [r, div_pow]
      field_simp [hc, pow_ne_zero n (pow_ne_zero 2 hac.ne')]
  have hlim : (c - x₀) / (2 * c) ≠ 0 := div_ne_zero hcx (mul_ne_zero two_ne_zero hc)
  refine ⟨(ht1.eventually_ne hlim).mono fun n hn h0 ↦ hn (by rw [h0, zero_div]), ?_⟩
  have hq := ht0.div ht1 hlim
  rw [show -((c - x₀) / 2) / ((c - x₀) / (2 * c)) = -c by field_simp [hc, hcx]] at hq
  exact hq.congr fun n ↦ div_div_div_cancel_right₀ (pow_ne_zero n (pow_ne_zero 2 hac.ne')) _ _

/-- Eventual finiteness of positive-direction major-axis cusps ($0 < b < a$, $x_0 \neq c$). -/
theorem eventually_majorAxisCuspProj_one_ne_zero {a b : ℝ} (hb : 0 < b) (hba : b < a) {x₀ : ℝ}
    (hx : x₀ ≠ Real.sqrt (a ^ 2 - b ^ 2)) :
    ∀ᶠ n : ℕ in atTop, majorAxisCuspProj a b x₀ n 1 ≠ 0 :=
  (majorAxis_limit_aux hb hba hx).1

/-- Eventual finiteness of negative-direction major-axis cusps ($0 < b < a$, $x_0 \neq -c$). -/
theorem eventually_majorAxisCuspNegProj_one_ne_zero {a b : ℝ} (hb : 0 < b) (hba : b < a) {x₀ : ℝ}
    (hx : x₀ ≠ -Real.sqrt (a ^ 2 - b ^ 2)) :
    ∀ᶠ n : ℕ in atTop, majorAxisCuspNegProj a b x₀ n 1 ≠ 0 :=
  (majorAxis_limit_aux hb hba (x₀ := -x₀) (fun h ↦ hx (by linarith))).1

private lemma tendsto_two_mul_add (k : ℕ) : Tendsto (fun n : ℕ ↦ 2 * n + k) atTop atTop :=
  tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun _ hn ↦ by omega⟩

/-- Even-bounce major-axis convergence ($0 < b < a$, $x_0 \neq c$): $O_{2n} \to -c$. -/
theorem tendsto_majorAxisCuspCoord_even {a b : ℝ} (hb : 0 < b) (hba : b < a) {x₀ : ℝ}
    (hx : x₀ ≠ Real.sqrt (a ^ 2 - b ^ 2)) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    Tendsto (fun n : ℕ ↦ majorAxisCuspCoord a b x₀ (2 * n)) atTop (nhds (-c)) :=
  ((majorAxis_limit_aux hb hba hx).2.comp (tendsto_two_mul_add 0)).congr fun n ↦ by
    simp [majorAxisCuspCoord_def, pow_mul]

/-- Odd-bounce major-axis convergence ($0 < b < a$, $x_0 \neq c$): $O_{2n+1} \to c$. -/
theorem tendsto_majorAxisCuspCoord_odd {a b : ℝ} (hb : 0 < b) (hba : b < a) {x₀ : ℝ}
    (hx : x₀ ≠ Real.sqrt (a ^ 2 - b ^ 2)) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    Tendsto (fun n : ℕ ↦ majorAxisCuspCoord a b x₀ (2 * n + 1)) atTop (nhds c) := by
  have hneg := ((majorAxis_limit_aux hb hba hx).2.comp (tendsto_two_mul_add 1)).neg
  rw [neg_neg] at hneg
  exact hneg.congr fun n ↦ by
    simp only [Function.comp_apply, majorAxisCuspCoord_def, majorAxisCuspProj_apply_zero,
      majorAxisCuspProj_apply_one, pow_succ, pow_mul]; ring

/-- Even-bounce negative-direction convergence ($0 < b < a$, $x_0 \neq -c$): $O'_{2n} \to c$. -/
theorem tendsto_majorAxisCuspNegCoord_even {a b : ℝ} (hb : 0 < b) (hba : b < a) {x₀ : ℝ}
    (hx : x₀ ≠ -Real.sqrt (a ^ 2 - b ^ 2)) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    Tendsto (fun n : ℕ ↦ majorAxisCuspNegCoord a b x₀ (2 * n)) atTop (nhds c) := by
  have h := (tendsto_majorAxisCuspCoord_even hb hba (x₀ := -x₀) (fun h ↦ hx (by linarith))).neg
  rw [neg_neg] at h; exact h.congr fun n ↦ (majorAxisCuspNegCoord_eq_neg a b x₀ (2 * n)).symm

/-- Odd-bounce negative-direction convergence ($0 < b < a$, $x_0 \neq -c$): $O'_{2n+1} \to -c$. -/
theorem tendsto_majorAxisCuspNegCoord_odd {a b : ℝ} (hb : 0 < b) (hba : b < a) {x₀ : ℝ}
    (hx : x₀ ≠ -Real.sqrt (a ^ 2 - b ^ 2)) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    Tendsto (fun n : ℕ ↦ majorAxisCuspNegCoord a b x₀ (2 * n + 1)) atTop (nhds (-c)) :=
  (tendsto_majorAxisCuspCoord_odd hb hba (x₀ := -x₀) (fun h ↦ hx (by linarith))).neg.congr
    fun n ↦ (majorAxisCuspNegCoord_eq_neg a b x₀ (2 * n + 1)).symm

/-- Circle specialization of `majorAxisMobius`: $f(x) = a x / (a - 2 x)$ for $a > 0$. -/
theorem majorAxisMobius_circle {a : ℝ} (ha : 0 < a) (x : ℝ) :
    majorAxisMobius a a x = a * x / (a - 2 * x) := by
  rw [majorAxisMobius_def,
    show (2 * a ^ 2 - a ^ 2) * x - 2 * a * (a ^ 2 - a ^ 2) = a * (a * x) by ring,
    show -2 * a * x + (2 * a ^ 2 - a ^ 2) = a * (a - 2 * x) by ring,
    mul_div_mul_left _ _ ha.ne']

/-- In a circle ($a > 0$), $0$ is the unique fixed point of `majorAxisMobius a a`. -/
theorem majorAxisMobius_circle_eq_self_iff {a : ℝ} (ha : 0 < a) (x : ℝ) :
    majorAxisMobius a a x = x ↔ x = 0 := by simpa using majorAxisMobius_eq_self_iff ha le_rfl x

/-- In a circle ($a > 0$), `majorAxisMobius a a` is parabolic at $0$: $f'(0) = 1$. -/
theorem deriv_majorAxisMobius_circle_zero {a : ℝ} (ha : 0 < a) :
    deriv (majorAxisMobius a a) 0 = 1 := by
  have hd : -2 * a * 0 + (2 * a ^ 2 - a ^ 2) ≠ 0 := by
    rw [show -2 * a * 0 + (2 * a ^ 2 - a ^ 2) = a ^ 2 by ring]; exact pow_ne_zero 2 ha.ne'
  rw [(hasDerivAt_majorAxisMobius hd).deriv]; field_simp [ha.ne']; ring

/-- Closed-form power action of `majorAxisMatrix a a` on `![x₀, 1]`. -/
theorem majorAxisMatrix_circle_pow_mulVec (a x₀ : ℝ) (n : ℕ) :
    ((majorAxisMatrix a a) ^ n).mulVec ![x₀, 1] 0 = a ^ (2 * n) * x₀ ∧
      a * (((majorAxisMatrix a a) ^ n).mulVec ![x₀, 1] 1) =
        a ^ (2 * n) * (a - 2 * (n : ℝ) * x₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]; set v := ((majorAxisMatrix a a) ^ n).mulVec ![x₀, 1]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, majorAxisMatrix_00,
      majorAxisMatrix_01, majorAxisMatrix_10, majorAxisMatrix_11]
    refine ⟨by rw [ih.1]; ring, ?_⟩; push_cast
    rw [show a * (-2 * a * v 0 + (2 * a ^ 2 - a ^ 2) * v 1) =
      -2 * a ^ 2 * v 0 + a ^ 2 * (a * v 1) by ring, ih.1, ih.2]; ring

/-- Closed-form $n$-th cusp coordinate in a circle ($a > 0$):
$O_n = (-1)^n a x_0 / (a - 2 n x_0)$. -/
theorem majorAxisCuspCoord_circle {a : ℝ} (ha : 0 < a) (x₀ : ℝ) (n : ℕ) :
    majorAxisCuspCoord a a x₀ n = (-1 : ℝ) ^ n * (a * x₀) / (a - 2 * (n : ℝ) * x₀) := by
  obtain ⟨h0, h1⟩ := majorAxisMatrix_circle_pow_mulVec a x₀ n
  have hv1 : ((majorAxisMatrix a a) ^ n).mulVec ![x₀, 1] 1 =
      a ^ (2 * n) * (a - 2 * (n : ℝ) * x₀) / a := by rw [eq_div_iff ha.ne']; linarith
  rw [majorAxisCuspCoord_def, majorAxisCuspProj_apply_zero, majorAxisCuspProj_apply_one, h0, hv1]
  by_cases hd : a - 2 * (n : ℝ) * x₀ = 0
  · simp [hd]
  · field_simp [ha.ne', pow_ne_zero (2 * n) ha.ne', hd]

/-- Circle exception convergence (positive direction): $O_n \to 0$ for all $x_0 \in \mathbb{R}$. -/
theorem tendsto_majorAxisCuspCoord_circle {a : ℝ} (ha : 0 < a) (x₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ majorAxisCuspCoord a a x₀ n) atTop (nhds 0) := by
  by_cases hx : x₀ = 0
  · subst hx; exact tendsto_const_nhds.congr fun n ↦ by rw [majorAxisCuspCoord_circle ha]; simp
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hq : Tendsto (fun n : ℕ ↦
        (a * x₀ * (1 / (n : ℝ))) / (a * (1 / (n : ℝ)) - 2 * x₀)) atTop (nhds 0) := by
      have hdiv := (by simpa using hinv.const_mul (a * x₀) :
          Tendsto (fun n : ℕ ↦ a * x₀ * (1 / (n : ℝ))) atTop (nhds 0)).div
        (by simpa using (hinv.const_mul a).sub_const (2 * x₀) :
          Tendsto (fun n : ℕ ↦ a * (1 / (n : ℝ)) - 2 * x₀) atTop (nhds (-2 * x₀)))
        (mul_ne_zero (by norm_num) hx)
      rw [zero_div] at hdiv; exact hdiv
    refine (by simpa using hq.norm :
      Tendsto (fun n : ℕ ↦ ‖(a * x₀ * (1 / (n : ℝ))) / (a * (1 / (n : ℝ)) - 2 * x₀)‖)
        atTop (nhds 0)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [majorAxisCuspCoord_circle ha, Real.norm_eq_abs, Real.norm_eq_abs]; symm
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← abs_div]
    congr 1; field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- Circle exception convergence (negative direction): $O'_n \to 0$ for all $x_0 \in \mathbb{R}$. -/
theorem tendsto_majorAxisCuspNegCoord_circle {a : ℝ} (ha : 0 < a) (x₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ majorAxisCuspNegCoord a a x₀ n) atTop (nhds 0) := by
  have h := (tendsto_majorAxisCuspCoord_circle ha (-x₀)).neg
  rw [neg_zero] at h; exact h.congr fun n ↦ (majorAxisCuspNegCoord_eq_neg a a x₀ n).symm

end MajorAxisDynamics

/-! ### 4. Minor-axis Möbius map, billiard bridge, and elliptic rotation conjugacy -/

section MinorAxis

/-- Minor-axis Möbius map $g(y) = (y(a^2 - 2b^2) - 2b(a^2 - b^2)) / (2by + a^2 - 2b^2)$. -/
noncomputable def minorAxisMobius (a b y : ℝ) : ℝ :=
  (y * (a ^ 2 - 2 * b ^ 2) - 2 * b * (a ^ 2 - b ^ 2)) / (2 * b * y + (a ^ 2 - 2 * b ^ 2))
theorem minorAxisMobius_def (a b y : ℝ) : minorAxisMobius a b y =
    (y * (a ^ 2 - 2 * b ^ 2) - 2 * b * (a ^ 2 - b ^ 2)) / (2 * b * y + (a ^ 2 - 2 * b ^ 2)) := rfl

/-- Axis-swap symmetry: `minorAxisMobius a b y = majorAxisMobius b a y`. -/
theorem minorAxisMobius_eq_majorAxisMobius_swap (a b y : ℝ) :
    minorAxisMobius a b y = majorAxisMobius b a y := by
  rw [minorAxisMobius_def, majorAxisMobius_def,
    show y * (a ^ 2 - 2 * b ^ 2) - 2 * b * (a ^ 2 - b ^ 2) =
      -((2 * b ^ 2 - a ^ 2) * y - 2 * b * (b ^ 2 - a ^ 2)) by ring,
    show 2 * b * y + (a ^ 2 - 2 * b ^ 2) = -(-2 * b * y + (2 * b ^ 2 - a ^ 2)) by ring,
    neg_div_neg_eq]

/-- Focal form of `minorAxisMobius` for $0 < b \le a$ and $c = \sqrt{a^2 - b^2}$. -/
theorem minorAxisMobius_eq_focus {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (y : ℝ) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    minorAxisMobius a b y =
      (y * (c ^ 2 - b ^ 2) - 2 * b * c ^ 2) / (2 * b * y + c ^ 2 - b ^ 2) := by
  intro c; rw [minorAxisMobius_def, Real.sq_sqrt (by nlinarith [hb, hba])]; congr 1 <;> ring

/-- **Minor-axis mirror equation**: $1 / (b - y) + 1 / (b + g(y)) = 2 b / a^2$. -/
theorem mirrorEquation_minorAxis {a b y : ℝ} (ha : 0 < a) (hy : y ≠ b)
    (hden : 2 * b * y + (a ^ 2 - 2 * b ^ 2) ≠ 0) :
    1 / (b - y) + 1 / (b + minorAxisMobius a b y) = 2 * b / a ^ 2 := by
  rw [minorAxisMobius_eq_majorAxisMobius_swap]
  exact mirrorEquation_majorAxis ha hy (fun h ↦ hden (by linarith))

/-- Projective $2 \times 2$ matrix representing `minorAxisMobius a b` on $\mathbb{R}\mathrm{P}^1$.
-/
def minorAxisMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![a ^ 2 - 2 * b ^ 2, -2 * b * (a ^ 2 - b ^ 2)], ![2 * b, a ^ 2 - 2 * b ^ 2]]
theorem minorAxisMatrix_def (a b : ℝ) : minorAxisMatrix a b =
    Matrix.of ![![a ^ 2 - 2 * b ^ 2, -2 * b * (a ^ 2 - b ^ 2)], ![2 * b, a ^ 2 - 2 * b ^ 2]] := rfl
@[simp, grind =] theorem minorAxisMatrix_00 (a b : ℝ) :
    minorAxisMatrix a b 0 0 = a ^ 2 - 2 * b ^ 2 := rfl
@[simp, grind =] theorem minorAxisMatrix_01 (a b : ℝ) :
    minorAxisMatrix a b 0 1 = -2 * b * (a ^ 2 - b ^ 2) := rfl
@[simp, grind =] theorem minorAxisMatrix_10 (a b : ℝ) : minorAxisMatrix a b 1 0 = 2 * b := rfl
@[simp, grind =] theorem minorAxisMatrix_11 (a b : ℝ) :
    minorAxisMatrix a b 1 1 = a ^ 2 - 2 * b ^ 2 := rfl

/-- Axis-swap relation: `minorAxisMatrix a b = -(majorAxisMatrix b a)`. -/
theorem minorAxisMatrix_eq_neg_majorAxisMatrix_swap (a b : ℝ) :
    minorAxisMatrix a b = -(majorAxisMatrix b a) := by
  ext i j; fin_cases i <;> fin_cases j
  · change a ^ 2 - 2 * b ^ 2 = -(2 * b ^ 2 - a ^ 2); ring
  · change -2 * b * (a ^ 2 - b ^ 2) = -(-2 * b * (b ^ 2 - a ^ 2)); ring
  · change 2 * b = -(-2 * b); ring
  · change a ^ 2 - 2 * b ^ 2 = -(2 * b ^ 2 - a ^ 2); ring

/-- The determinant of `minorAxisMatrix a b` equals $a^4$. -/
theorem det_minorAxisMatrix (a b : ℝ) : (minorAxisMatrix a b).det = a ^ 4 := by
  rw [Matrix.det_fin_two]; simp only [minorAxisMatrix_00, minorAxisMatrix_01,
    minorAxisMatrix_10, minorAxisMatrix_11]; ring

/-- Projective action of `minorAxisMatrix a b` induces `minorAxisMobius a b` on $v_0 / v_1$. -/
theorem minorAxisMatrix_mulVec_ratio (a b : ℝ) {v : Fin 2 → ℝ} (hv : v 1 ≠ 0) :
    ((minorAxisMatrix a b).mulVec v 0) / ((minorAxisMatrix a b).mulVec v 1) =
      minorAxisMobius a b (v 0 / v 1) := by
  rw [minorAxisMatrix_eq_neg_majorAxisMatrix_swap, Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply,
    neg_div_neg_eq, majorAxisMatrix_mulVec_ratio b a hv, minorAxisMobius_eq_majorAxisMobius_swap]

/-- Minor-axis orbit starting at $(\pi / 2, 0)$: $T_{a, b}^n(\pi / 2, 0) = (\pi / 2 + n \pi, 0)$.
-/
theorem iterate_ellipseBilliardMap_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (Dynamics.ellipseBilliardMap a b)^[n] (Real.pi / 2, 0) =
      (Real.pi / 2 + (n : ℝ) * Real.pi, 0) :=
  iterate_axis_aux ((Dynamics.ellipseBilliardMap_pi_div_two ha hb).trans (Prod.ext (by ring) rfl)) n

/-- Minor-axis orbit starting at $(-\pi / 2, 0)$:
$T_{a, b}^n(-\pi / 2, 0) = (-\pi / 2 + n \pi, 0)$. -/
theorem iterate_ellipseBilliardMap_neg_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (Dynamics.ellipseBilliardMap a b)^[n] (-(Real.pi / 2), 0) =
      (-(Real.pi / 2) + (n : ℝ) * Real.pi, 0) :=
  iterate_axis_aux
    ((Dynamics.ellipseBilliardMap_neg_pi_div_two ha hb).trans (Prod.ext (by ring) rfl)) n

private lemma fderiv_minorMatrix_eq {a b u v : ℝ} (ha : 0 < a) :
    ((2 * b ^ 2 / a ^ 2 - 1) * u - (2 * b / a ^ 2) * v,
      (2 * b - 2 * b ^ 3 / a ^ 2) * u + (2 * b ^ 2 / a ^ 2 - 1) * v) =
    (-(a ^ 2)⁻¹ * ((minorAxisMatrix a b).mulVec ![v, u] 1),
      -(a ^ 2)⁻¹ * ((minorAxisMatrix a b).mulVec ![v, u] 0)) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, minorAxisMatrix_00,
    minorAxisMatrix_01, minorAxisMatrix_10, minorAxisMatrix_11, Matrix.cons_val]
  refine Prod.ext ?_ ?_ <;> (field_simp [ha.ne']; ring)

/-- Exact Fréchet derivative of $T_{a, b}^n$ at $(\pi / 2, 0)$ along $(1, y_0)$. -/
theorem fderiv_iterate_ellipseBilliardMap_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    (y₀ : ℝ) :
    fderiv ℝ ((Dynamics.ellipseBilliardMap a b)^[n]) (Real.pi / 2, 0) (1, y₀) =
      ((-(a ^ 2)⁻¹) ^ n * (((minorAxisMatrix a b) ^ n).mulVec ![y₀, 1] 1),
        (-(a ^ 2)⁻¹) ^ n * (((minorAxisMatrix a b) ^ n).mulVec ![y₀, 1] 0)) :=
  fderiv_iterate_matrix_aux ha hb (minorAxisMatrix a b) (Real.pi / 2, 0)
    (axis_phase (by simp [sq_pos_of_pos ha])) (iterate_ellipseBilliardMap_pi_div_two ha hb)
    (fun _ _ ↦ (Dynamics.fderiv_ellipseBilliardMap_pi_div_two ha hb _ _).trans
      (fderiv_minorMatrix_eq ha))
    n 1 y₀

/-- Exact Fréchet derivative of $T_{a, b}^n$ at $(-\pi / 2, 0)$ along $(1, -y_0)$. -/
theorem fderiv_iterate_ellipseBilliardMap_neg_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) (y₀ : ℝ) :
    fderiv ℝ ((Dynamics.ellipseBilliardMap a b)^[n]) (-(Real.pi / 2), 0) (1, -y₀) =
      ((-(a ^ 2)⁻¹) ^ n * (((minorAxisMatrix a b) ^ n).mulVec ![-y₀, 1] 1),
        (-(a ^ 2)⁻¹) ^ n * (((minorAxisMatrix a b) ^ n).mulVec ![-y₀, 1] 0)) :=
  fderiv_iterate_matrix_aux ha hb (minorAxisMatrix a b) (-(Real.pi / 2), 0)
    (axis_phase (by simp [sq_pos_of_pos ha])) (iterate_ellipseBilliardMap_neg_pi_div_two ha hb)
    (fun _ _ ↦ (Dynamics.fderiv_ellipseBilliardMap_neg_pi_div_two ha hb _ _).trans
      (fderiv_minorMatrix_eq ha))
    n 1 (-y₀)

/-- Projective coordinates of the $n$-th positive-direction minor-axis cusp. -/
def minorAxisCuspProj (a b y₀ : ℝ) (n : ℕ) : Fin 2 → ℝ :=
  ![(-1 : ℝ) ^ n * (((minorAxisMatrix a b) ^ n).mulVec ![y₀, 1] 0),
    ((minorAxisMatrix a b) ^ n).mulVec ![y₀, 1] 1]
theorem minorAxisCuspProj_def (a b y₀ : ℝ) (n : ℕ) : minorAxisCuspProj a b y₀ n =
    ![(-1 : ℝ) ^ n * (((minorAxisMatrix a b) ^ n).mulVec ![y₀, 1] 0),
      ((minorAxisMatrix a b) ^ n).mulVec ![y₀, 1] 1] := rfl
@[simp, grind =] theorem minorAxisCuspProj_apply_zero (a b y₀ : ℝ) (n : ℕ) :
    minorAxisCuspProj a b y₀ n 0 =
      (-1 : ℝ) ^ n * (((minorAxisMatrix a b) ^ n).mulVec ![y₀, 1] 0) := rfl
@[simp, grind =] theorem minorAxisCuspProj_apply_one (a b y₀ : ℝ) (n : ℕ) :
    minorAxisCuspProj a b y₀ n 1 = ((minorAxisMatrix a b) ^ n).mulVec ![y₀, 1] 1 := rfl
@[simp, grind =] theorem minorAxisCuspProj_zero_step (a b y₀ : ℝ) :
    minorAxisCuspProj a b y₀ 0 = ![y₀, 1] := by ext i; fin_cases i <;> simp [minorAxisCuspProj]

/-- Projective coordinates of the $n$-th negative-direction minor-axis cusp. -/
def minorAxisCuspNegProj (a b y₀ : ℝ) (n : ℕ) : Fin 2 → ℝ :=
  ![(-1 : ℝ) ^ (n + 1) * (((minorAxisMatrix a b) ^ n).mulVec ![-y₀, 1] 0),
    ((minorAxisMatrix a b) ^ n).mulVec ![-y₀, 1] 1]
theorem minorAxisCuspNegProj_def (a b y₀ : ℝ) (n : ℕ) : minorAxisCuspNegProj a b y₀ n =
    ![(-1 : ℝ) ^ (n + 1) * (((minorAxisMatrix a b) ^ n).mulVec ![-y₀, 1] 0),
      ((minorAxisMatrix a b) ^ n).mulVec ![-y₀, 1] 1] := rfl
@[simp, grind =] theorem minorAxisCuspNegProj_apply_zero (a b y₀ : ℝ) (n : ℕ) :
    minorAxisCuspNegProj a b y₀ n 0 =
      (-1 : ℝ) ^ (n + 1) * (((minorAxisMatrix a b) ^ n).mulVec ![-y₀, 1] 0) := rfl
@[simp, grind =] theorem minorAxisCuspNegProj_apply_one (a b y₀ : ℝ) (n : ℕ) :
    minorAxisCuspNegProj a b y₀ n 1 = ((minorAxisMatrix a b) ^ n).mulVec ![-y₀, 1] 1 := rfl
@[simp, grind =] theorem minorAxisCuspNegProj_zero_step (a b y₀ : ℝ) :
    minorAxisCuspNegProj a b y₀ 0 = ![y₀, 1] := by
  ext i; fin_cases i <;> simp [minorAxisCuspNegProj]

/-- Affine $y$-coordinate of the $n$-th positive-direction minor-axis cusp. -/
noncomputable def minorAxisCuspCoord (a b y₀ : ℝ) (n : ℕ) : ℝ :=
  minorAxisCuspProj a b y₀ n 0 / minorAxisCuspProj a b y₀ n 1
theorem minorAxisCuspCoord_def (a b y₀ : ℝ) (n : ℕ) : minorAxisCuspCoord a b y₀ n =
    minorAxisCuspProj a b y₀ n 0 / minorAxisCuspProj a b y₀ n 1 := rfl
@[simp, grind =] theorem minorAxisCuspCoord_zero (a b y₀ : ℝ) :
    minorAxisCuspCoord a b y₀ 0 = y₀ := by simp [minorAxisCuspCoord]

/-- Affine $y$-coordinate of the $n$-th negative-direction minor-axis cusp. -/
noncomputable def minorAxisCuspNegCoord (a b y₀ : ℝ) (n : ℕ) : ℝ :=
  minorAxisCuspNegProj a b y₀ n 0 / minorAxisCuspNegProj a b y₀ n 1
theorem minorAxisCuspNegCoord_def (a b y₀ : ℝ) (n : ℕ) : minorAxisCuspNegCoord a b y₀ n =
    minorAxisCuspNegProj a b y₀ n 0 / minorAxisCuspNegProj a b y₀ n 1 := rfl
@[simp, grind =] theorem minorAxisCuspNegCoord_zero (a b y₀ : ℝ) :
    minorAxisCuspNegCoord a b y₀ 0 = y₀ := by simp [minorAxisCuspNegCoord]

/-- Symmetry $O'_n(y_0) = -O_n(-y_0)$ on the minor axis. -/
theorem minorAxisCuspNegCoord_eq_neg (a b y₀ : ℝ) (n : ℕ) :
    minorAxisCuspNegCoord a b y₀ n = -minorAxisCuspCoord a b (-y₀) n := by
  rw [minorAxisCuspNegCoord_def, minorAxisCuspCoord_def, minorAxisCuspNegProj_apply_zero,
    minorAxisCuspNegProj_apply_one, minorAxisCuspProj_apply_zero, minorAxisCuspProj_apply_one,
    pow_succ]; ring

/-- Pencil derivative bridge at $\alpha = \pi / 2$ along
$\gamma_O(\alpha) = (\alpha, -y_0 \cos\alpha)$. -/
theorem minorAxisCuspCoord_eq_pencil_deriv_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    (y₀ : ℝ) :
    let w := deriv (fun α : ℝ ↦ (Dynamics.ellipseBilliardMap a b)^[n] (α, -y₀ * Real.cos α))
      (Real.pi / 2)
    w = fderiv ℝ ((Dynamics.ellipseBilliardMap a b)^[n]) (Real.pi / 2, 0) (1, y₀) ∧
      (-1 : ℝ) ^ n * w.2 / w.1 = minorAxisCuspCoord a b y₀ n :=
  pencil_deriv_ratio_aux ha hb (axis_phase (by simp [sq_pos_of_pos ha])) (by simp)
    (HasDerivAt.prodMk (hasDerivAt_id (Real.pi / 2))
      (by simpa using (Real.hasDerivAt_cos (Real.pi / 2)).const_mul (-y₀)))
    (minorAxisMatrix a b) (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 ha.ne'))) n ((-1 : ℝ) ^ n)
    (fderiv_iterate_ellipseBilliardMap_pi_div_two ha hb n y₀)

/-- Pencil derivative bridge at $\alpha = -\pi / 2$ along
$\gamma_O(\alpha) = (\alpha, -y_0 \cos\alpha)$. -/
theorem minorAxisCuspNegCoord_eq_pencil_deriv_neg_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) (y₀ : ℝ) :
    let w := deriv (fun α : ℝ ↦ (Dynamics.ellipseBilliardMap a b)^[n] (α, -y₀ * Real.cos α))
      (-(Real.pi / 2))
    w = fderiv ℝ ((Dynamics.ellipseBilliardMap a b)^[n]) (-(Real.pi / 2), 0) (1, -y₀) ∧
      (-1 : ℝ) ^ (n + 1) * w.2 / w.1 = minorAxisCuspNegCoord a b y₀ n :=
  pencil_deriv_ratio_aux ha hb (axis_phase (by simp [sq_pos_of_pos ha])) (by simp)
    (HasDerivAt.prodMk (hasDerivAt_id (-(Real.pi / 2)))
      (by simpa using (Real.hasDerivAt_cos (-(Real.pi / 2))).const_mul (-y₀)))
    (minorAxisMatrix a b) (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 ha.ne'))) n
    ((-1 : ℝ) ^ (n + 1)) (fderiv_iterate_ellipseBilliardMap_neg_pi_div_two ha hb n y₀)

/-- Whenever intermediate denominators are nonzero, $O_n = (-1)^n g^n(y_0)$. -/
theorem minorAxisCuspCoord_eq_iterate_minorAxisMobius (a b y₀ : ℝ) (n : ℕ)
    (hden : ∀ k < n, minorAxisCuspProj a b y₀ k 1 ≠ 0) :
    minorAxisCuspCoord a b y₀ n = (-1 : ℝ) ^ n * (minorAxisMobius a b)^[n] y₀ := by
  rw [minorAxisCuspCoord_def, minorAxisCuspProj_apply_zero, minorAxisCuspProj_apply_one,
    mul_div_assoc, matrix_pow_ratio_eq_iterate (minorAxisMatrix a b) (minorAxisMobius a b)
      (fun _ hv ↦ minorAxisMatrix_mulVec_ratio a b hv) y₀ n hden]

/-- Whenever intermediate denominators are nonzero, $O'_n = (-1)^{n+1} g^n(-y_0)$. -/
theorem minorAxisCuspNegCoord_eq_iterate_minorAxisMobius (a b y₀ : ℝ) (n : ℕ)
    (hden : ∀ k < n, minorAxisCuspNegProj a b y₀ k 1 ≠ 0) :
    minorAxisCuspNegCoord a b y₀ n = (-1 : ℝ) ^ (n + 1) * (minorAxisMobius a b)^[n] (-y₀) := by
  rw [minorAxisCuspNegCoord_def, minorAxisCuspNegProj_apply_zero, minorAxisCuspNegProj_apply_one,
    mul_div_assoc, matrix_pow_ratio_eq_iterate (minorAxisMatrix a b) (minorAxisMobius a b)
      (fun _ hv ↦ minorAxisMatrix_mulVec_ratio a b hv) (-y₀) n hden]

/-- For $0 < b < a$, `minorAxisMobius a b` has no real fixed points away from its pole. -/
theorem minorAxisMobius_ne_self {a b y : ℝ} (hb : 0 < b) (hba : b < a)
    (hden : 2 * b * y + (a ^ 2 - 2 * b ^ 2) ≠ 0) : minorAxisMobius a b y ≠ y := by
  intro h; rw [minorAxisMobius_def, div_eq_iff hden] at h
  have hpos : 0 < 2 * b * (y ^ 2 + (a ^ 2 - b ^ 2)) :=
    mul_pos (by linarith) (by nlinarith [sq_nonneg y, hb, hba])
  linarith

/-- For $0 < b < a$, `minorAxisMatrix a b` has no real eigenvalues. -/
theorem minorAxisMatrix_no_real_eigenvalue {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) (μ : ℝ) : (minorAxisMatrix a b).mulVec v ≠ μ • v := by
  intro h; have h0 := congrFun h 0; have h1 := congrFun h 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, minorAxisMatrix_00,
    minorAxisMatrix_01, minorAxisMatrix_10, minorAxisMatrix_11, Pi.smul_apply, smul_eq_mul] at h0 h1
  have hsum : 2 * b * v 0 ^ 2 + 2 * b * (a ^ 2 - b ^ 2) * v 1 ^ 2 = 0 := by
    linear_combination v 0 * h1 - v 1 * h0
  have hp : 0 < b * (a ^ 2 - b ^ 2) := mul_pos hb (by nlinarith [hb, hba])
  have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), hp])
  have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), hp])
  exact hv (by ext i; fin_cases i <;> assumption)

/-- Complex extension of `minorAxisMobius a b` to $\mathbb{C}$. -/
noncomputable def minorAxisMobiusC (a b : ℝ) (z : ℂ) : ℂ :=
  (z * ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2) - 2 * (b : ℂ) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2)) /
    (2 * (b : ℂ) * z + ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2))
theorem minorAxisMobiusC_def (a b : ℝ) (z : ℂ) : minorAxisMobiusC a b z =
    (z * ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2) - 2 * (b : ℂ) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2)) /
      (2 * (b : ℂ) * z + ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2)) := rfl
@[simp, grind =] theorem minorAxisMobiusC_ofReal (a b y : ℝ) :
    minorAxisMobiusC a b (y : ℂ) = (minorAxisMobius a b y : ℂ) := by
  simp [minorAxisMobiusC_def, minorAxisMobius_def]

private lemma complex_a_sq_eq {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    (a : ℂ) ^ 2 = ((Real.sqrt (a ^ 2 - b ^ 2) : ℂ)) ^ 2 + (b : ℂ) ^ 2 := by
  have hc2 : ((Real.sqrt (a ^ 2 - b ^ 2) : ℂ)) ^ 2 = (a : ℂ) ^ 2 - (b : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by nlinarith [hb, hba])
  linear_combination -hc2

/-- Complex derivative of `minorAxisMobiusC a b`: $g'(z) = a^4 / (2 b z + a^2 - 2 b^2)^2$. -/
theorem hasDerivAt_minorAxisMobiusC {a b : ℝ} {z : ℂ}
    (hden : 2 * (b : ℂ) * z + ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2) ≠ 0) :
    HasDerivAt (minorAxisMobiusC a b)
      ((a : ℂ) ^ 4 / (2 * (b : ℂ) * z + ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2)) ^ 2) z := by
  rw [show minorAxisMobiusC a b = fun w : ℂ ↦
      (w * ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2) - 2 * (b : ℂ) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2)) /
        (2 * (b : ℂ) * w + ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2)) from funext (minorAxisMobiusC_def a b)]
  have hnum : HasDerivAt
      (fun w : ℂ ↦ w * ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2) -
        2 * (b : ℂ) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2)) ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2) z := by
    simpa using ((hasDerivAt_id z).mul_const ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2)).sub_const
      (2 * (b : ℂ) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2))
  have hd : HasDerivAt (fun w : ℂ ↦ 2 * (b : ℂ) * w + ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2))
      (2 * (b : ℂ)) z := by
    simpa using ((hasDerivAt_id z).const_mul (2 * (b : ℂ))).add_const
      ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2)
  refine (hnum.fun_div hd hden).congr_deriv ?_; field_simp [hden]; ring

private lemma minorAxisMobiusC_focus_sign {a b : ℝ} (hb : 0 < b) (hba : b < a) (s : ℝ)
    (hs : s ^ 2 = 1) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    minorAxisMobiusC a b ((s : ℂ) * (Complex.I * (c : ℂ))) = (s : ℂ) * (Complex.I * (c : ℂ)) ∧
      deriv (minorAxisMobiusC a b) ((s : ℂ) * (Complex.I * (c : ℂ))) =
        (((c : ℂ) - (s : ℂ) * (Complex.I * (b : ℂ))) /
          ((c : ℂ) + (s : ℂ) * (Complex.I * (b : ℂ)))) ^ 2 := by
  intro c
  have ha2 : (a : ℂ) ^ 2 = (c : ℂ) ^ 2 + (b : ℂ) ^ 2 := complex_a_sq_eq hb hba.le
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hne : (c : ℂ) + (s : ℂ) * (Complex.I * (b : ℂ)) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero, Complex.zero_re] at hre
    linarith [(focus_bounds hb hba).1]
  have hd_eq : 2 * (b : ℂ) * ((s : ℂ) * (Complex.I * (c : ℂ))) +
      ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2) = ((c : ℂ) + (s : ℂ) * (Complex.I * (b : ℂ))) ^ 2 := by
    rw [ha2]; ring_nf; simp [Complex.I_sq, hsC]; ring
  have hd : 2 * (b : ℂ) * ((s : ℂ) * (Complex.I * (c : ℂ))) +
      ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2) ≠ 0 := by rw [hd_eq]; exact pow_ne_zero 2 hne
  refine ⟨by rw [minorAxisMobiusC_def, div_eq_iff hd, ha2]; ring_nf; simp [Complex.I_sq, hsC]; ring,
    ?_⟩
  rw [(hasDerivAt_minorAxisMobiusC hd).deriv, hd_eq,
    show (a : ℂ) ^ 4 = ((a : ℂ) ^ 2) ^ 2 by ring, ha2,
    show (c : ℂ) ^ 2 + (b : ℂ) ^ 2 = ((c : ℂ) + (s : ℂ) * (Complex.I * (b : ℂ))) *
      ((c : ℂ) - (s : ℂ) * (Complex.I * (b : ℂ))) by ring_nf; simp [Complex.I_sq, hsC]]
  field_simp [hne]

/-- Positive imaginary fixed point of `minorAxisMobiusC a b`: $g(i c) = i c$. -/
theorem minorAxisMobiusC_focus_pos {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    minorAxisMobiusC a b (Complex.I * (c : ℂ)) = Complex.I * (c : ℂ) := by
  simpa using (minorAxisMobiusC_focus_sign hb hba 1 (by norm_num)).1

/-- Negative imaginary fixed point of `minorAxisMobiusC a b`: $g(-i c) = -i c$. -/
theorem minorAxisMobiusC_focus_neg {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    minorAxisMobiusC a b (-(Complex.I * (c : ℂ))) = -(Complex.I * (c : ℂ)) := by
  simpa using (minorAxisMobiusC_focus_sign hb hba (-1) (by norm_num)).1

/-- Complex derivative at $i c$: $g'(i c) = ((c - i b) / (c + i b))^2$. -/
theorem deriv_minorAxisMobiusC_focus_pos {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    deriv (minorAxisMobiusC a b) (Complex.I * (c : ℂ)) =
      (((c : ℂ) - Complex.I * (b : ℂ)) / ((c : ℂ) + Complex.I * (b : ℂ))) ^ 2 := by
  simpa using (minorAxisMobiusC_focus_sign hb hba 1 (by norm_num)).2

/-- Complex derivative at $-i c$: $g'(-i c) = ((c + i b) / (c - i b))^2$. -/
theorem deriv_minorAxisMobiusC_focus_neg {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    deriv (minorAxisMobiusC a b) (-(Complex.I * (c : ℂ))) =
      (((c : ℂ) + Complex.I * (b : ℂ)) / ((c : ℂ) - Complex.I * (b : ℂ))) ^ 2 := by
  simpa [sub_neg_eq_add, ← sub_eq_add_neg] using
    (minorAxisMobiusC_focus_sign hb hba (-1) (by norm_num)).2

/-- Existence of $\theta \in (0, \pi / 2)$ with $c + i b = a e^{i \theta}$ for $0 < b < a$. -/
theorem exists_minorAxisAngle {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    ∃ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      (c : ℂ) + Complex.I * (b : ℂ) = (a : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  intro c; have ha : 0 < a := lt_trans hb hba
  have hba_d : b / a < 1 := (div_lt_one ha).mpr hba; have hp : 0 < b / a := div_pos hb ha
  refine ⟨Real.arcsin (b / a),
    ⟨by rw [← Real.arcsin_zero]; exact Real.arcsin_lt_arcsin (by linarith) hp hba_d.le,
     by rw [← Real.arcsin_one]; exact Real.arcsin_lt_arcsin (by linarith) hba_d le_rfl⟩, ?_⟩
  have hcos : Real.cos (Real.arcsin (b / a)) = c / a := by
    rw [Real.cos_arcsin, show 1 - (b / a) ^ 2 = (a ^ 2 - b ^ 2) / a ^ 2 by field_simp [ha.ne'],
      Real.sqrt_div (by nlinarith [hb, hba]), Real.sqrt_sq ha.le]
  rw [mul_comm Complex.I (Real.arcsin (b / a) : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, hcos, Real.sin_arcsin (by linarith) hba_d.le]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha.ne']

private lemma focus_ratio_eq_exp {a b θ : ℝ} (hb : 0 < b) (hba : b < a)
    (hθ : (Real.sqrt (a ^ 2 - b ^ 2) : ℂ) + Complex.I * (b : ℂ) =
      (a : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    (((c : ℂ) - Complex.I * (b : ℂ)) / ((c : ℂ) + Complex.I * (b : ℂ))) ^ 2 =
        Complex.exp (-4 * Complex.I * (θ : ℂ)) ∧
      (((c : ℂ) + Complex.I * (b : ℂ)) / ((c : ℂ) - Complex.I * (b : ℂ))) ^ 2 =
        Complex.exp (4 * Complex.I * (θ : ℂ)) := by
  intro c
  have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans hb hba).ne'
  have ha2 : (a : ℂ) ^ 2 = (c : ℂ) ^ 2 + (b : ℂ) ^ 2 := complex_a_sq_eq hb hba.le
  have hcp : (c : ℂ) + Complex.I * (b : ℂ) ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp at him; linarith
  have hsub : (c : ℂ) - Complex.I * (b : ℂ) = (a : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) := by
    apply mul_left_cancel₀ hcp
    rw [show ((c : ℂ) + Complex.I * (b : ℂ)) * ((c : ℂ) - Complex.I * (b : ℂ)) = (a : ℂ) ^ 2 by
      rw [ha2]; ring_nf; simp [Complex.I_sq], hθ,
      show (a : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          ((a : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))) =
        (a : ℂ) ^ 2 * (Complex.exp (Complex.I * (θ : ℂ)) *
          Complex.exp (-(Complex.I * (θ : ℂ)))) by ring,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  rw [hθ, hsub]
  constructor <;>
    (rw [mul_div_mul_left _ _ ha, ← Complex.exp_sub, ← Complex.exp_nat_mul];
      congr 1; push_cast; ring)

/-- Exponential multiplier at $i c$: $g'(i c) = e^{-4 i \theta}$ when $c + i b = a e^{i \theta}$.
-/
theorem deriv_minorAxisMobiusC_focus_pos_exp {a b θ : ℝ} (hb : 0 < b) (hba : b < a)
    (hθ : (Real.sqrt (a ^ 2 - b ^ 2) : ℂ) + Complex.I * (b : ℂ) =
      (a : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    deriv (minorAxisMobiusC a b) (Complex.I * (c : ℂ)) =
      Complex.exp (-4 * Complex.I * (θ : ℂ)) := by
  intro c; rw [deriv_minorAxisMobiusC_focus_pos hb hba]; exact (focus_ratio_eq_exp hb hba hθ).1

/-- Exponential multiplier at $-i c$: $g'(-i c) = e^{4 i \theta}$ when $c + i b = a e^{i \theta}$.
-/
theorem deriv_minorAxisMobiusC_focus_neg_exp {a b θ : ℝ} (hb : 0 < b) (hba : b < a)
    (hθ : (Real.sqrt (a ^ 2 - b ^ 2) : ℂ) + Complex.I * (b : ℂ) =
      (a : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    deriv (minorAxisMobiusC a b) (-(Complex.I * (c : ℂ))) =
      Complex.exp (4 * Complex.I * (θ : ℂ)) := by
  intro c; rw [deriv_minorAxisMobiusC_focus_neg hb hba]; exact (focus_ratio_eq_exp hb hba hθ).2

/-- Global Cayley transform $\Phi_c(v) = (v_0 + i c v_1) / (v_0 - i c v_1)$ to $S^1$. -/
noncomputable def cayleyUnitCircle (c : ℝ) (v : Fin 2 → ℝ) : ℂ :=
  ((v 0 : ℂ) + Complex.I * (c : ℂ) * (v 1 : ℂ)) / ((v 0 : ℂ) - Complex.I * (c : ℂ) * (v 1 : ℂ))
theorem cayleyUnitCircle_def (c : ℝ) (v : Fin 2 → ℝ) : cayleyUnitCircle c v =
    ((v 0 : ℂ) + Complex.I * (c : ℂ) * (v 1 : ℂ)) /
      ((v 0 : ℂ) - Complex.I * (c : ℂ) * (v 1 : ℂ)) := rfl

private lemma cayley_denom_ne_zero {c : ℝ} (hc : c ≠ 0) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    (v 0 : ℂ) - Complex.I * (c : ℂ) * (v 1 : ℂ) ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; have him := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, one_mul, sub_self, Complex.zero_re,
    Complex.sub_im, Complex.mul_im, zero_add, zero_sub, Complex.zero_im, neg_eq_zero] at hre him
  have hv1 : v 1 = 0 := (mul_eq_zero.mp him).resolve_left hc
  exact hv (by ext i; fin_cases i <;> assumption)

/-- Projective invariance of `cayleyUnitCircle` under nonzero real scaling. -/
theorem cayleyUnitCircle_smul (c : ℝ) {t : ℝ} (ht : t ≠ 0) (v : Fin 2 → ℝ) :
    cayleyUnitCircle c (t • v) = cayleyUnitCircle c v := by
  rw [cayleyUnitCircle_def, cayleyUnitCircle_def]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [show (t : ℂ) * (v 0 : ℂ) + Complex.I * (c : ℂ) * ((t : ℂ) * (v 1 : ℂ)) =
        (t : ℂ) * ((v 0 : ℂ) + Complex.I * (c : ℂ) * (v 1 : ℂ)) by ring,
    show (t : ℂ) * (v 0 : ℂ) - Complex.I * (c : ℂ) * ((t : ℂ) * (v 1 : ℂ)) =
        (t : ℂ) * ((v 0 : ℂ) - Complex.I * (c : ℂ) * (v 1 : ℂ)) by ring,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ht)]

/-- `cayleyUnitCircle c` maps $\mathbb{R}^2 \setminus \{0\}$ into $S^1$ for $c \neq 0$. -/
theorem norm_cayleyUnitCircle {c : ℝ} (hc : c ≠ 0) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    ‖cayleyUnitCircle c v‖ = 1 := by
  rw [cayleyUnitCircle_def, norm_div]
  have hconj : (v 0 : ℂ) - Complex.I * (c : ℂ) * (v 1 : ℂ) =
      starRingEnd ℂ ((v 0 : ℂ) + Complex.I * (c : ℂ) * (v 1 : ℂ)) := by
    simp [map_add, map_mul, Complex.conj_I]; ring
  rw [hconj, Complex.norm_conj, div_self]
  exact norm_ne_zero_iff.mpr fun h0 ↦ cayley_denom_ne_zero hc hv (by rw [hconj, h0, map_zero])

/-- Projective injectivity of `cayleyUnitCircle c`: equal images iff nonzero real scalar multiples.
-/
theorem cayleyUnitCircle_eq_iff {c : ℝ} (hc : c ≠ 0) {v w : Fin 2 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) :
    cayleyUnitCircle c v = cayleyUnitCircle c w ↔ ∃ t : ℝ, t ≠ 0 ∧ w = t • v := by
  refine ⟨fun h ↦ ?_, by rintro ⟨t, ht, rfl⟩; exact (cayleyUnitCircle_smul c ht v).symm⟩
  rw [cayleyUnitCircle_def, cayleyUnitCircle_def,
    div_eq_div_iff (cayley_denom_ne_zero hc hv) (cayley_denom_ne_zero hc hw)] at h
  have him := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add, zero_sub] at him
  have hdet : v 0 * w 1 = v 1 * w 0 := by
    have h0 : 2 * c * (v 1 * w 0 - v 0 * w 1) = 0 := by linarith
    linarith [(mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero hc)]
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> assumption)
    have hw0 : w 0 = 0 :=
      (mul_eq_zero.mp (by rw [hv0, zero_mul] at hdet; exact hdet.symm)).resolve_left hv1
    have hw1 : w 1 ≠ 0 := fun h1 ↦ hw (by ext i; fin_cases i <;> assumption)
    refine ⟨w 1 / v 1, div_ne_zero hw1 hv1, ?_⟩
    ext i; fin_cases i
    · change w 0 = w 1 / v 1 * v 0; simp [hv0, hw0]
    · change w 1 = w 1 / v 1 * v 1; rw [div_mul_cancel₀ _ hv1]
  · have hw0 : w 0 ≠ 0 := fun h0 ↦ hw (by
      have hw1 : w 1 = 0 :=
        (mul_eq_zero.mp (by rw [h0, mul_zero] at hdet; exact hdet)).resolve_left hv0
      ext i; fin_cases i <;> assumption)
    refine ⟨w 0 / v 0, div_ne_zero hw0 hv0, ?_⟩
    ext i; fin_cases i
    · change w 0 = w 0 / v 0 * v 0; rw [div_mul_cancel₀ _ hv0]
    · change w 1 = w 0 / v 0 * v 1; field_simp [hv0]; linarith

/-- **Global elliptic conjugacy (one step)**: `cayleyUnitCircle c` conjugates `minorAxisMatrix a b`
to rotation by $4 \theta$ whenever $c + i b = a e^{i \theta}$ ($0 < b < a$). -/
theorem cayleyUnitCircle_minorAxisMatrix_mulVec {a b θ : ℝ} (hb : 0 < b) (hba : b < a)
    (hθ : (Real.sqrt (a ^ 2 - b ^ 2) : ℂ) + Complex.I * (b : ℂ) =
      (a : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) (v : Fin 2 → ℝ) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    cayleyUnitCircle c ((minorAxisMatrix a b).mulVec v) =
      Complex.exp (4 * Complex.I * (θ : ℂ)) * cayleyUnitCircle c v := by
  intro c; have ha2 : (a : ℂ) ^ 2 = (c : ℂ) ^ 2 + (b : ℂ) ^ 2 := complex_a_sq_eq hb hba.le
  rw [cayleyUnitCircle_def, cayleyUnitCircle_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, minorAxisMatrix_00,
    minorAxisMatrix_01, minorAxisMatrix_10, minorAxisMatrix_11,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [show ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2) * (v 0 : ℂ) +
        -2 * (b : ℂ) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) * (v 1 : ℂ) +
        Complex.I * (c : ℂ) * (2 * (b : ℂ) * (v 0 : ℂ) +
          ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2) * (v 1 : ℂ)) =
        ((c : ℂ) + Complex.I * (b : ℂ)) ^ 2 * ((v 0 : ℂ) + Complex.I * (c : ℂ) * (v 1 : ℂ)) by
      rw [ha2]; ring_nf; simp [Complex.I_sq]; ring,
    show ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2) * (v 0 : ℂ) +
        -2 * (b : ℂ) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) * (v 1 : ℂ) -
        Complex.I * (c : ℂ) * (2 * (b : ℂ) * (v 0 : ℂ) +
          ((a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2) * (v 1 : ℂ)) =
        ((c : ℂ) - Complex.I * (b : ℂ)) ^ 2 * ((v 0 : ℂ) - Complex.I * (c : ℂ) * (v 1 : ℂ)) by
      rw [ha2]; ring_nf; simp [Complex.I_sq]; ring,
    mul_div_mul_comm, ← div_pow, (focus_ratio_eq_exp hb hba hθ).2]

/-- **Global elliptic conjugacy ($n$-th iterate)**: `(minorAxisMatrix a b) ^ n` conjugates via
`cayleyUnitCircle c` to rotation by $4 n \theta$ on $S^1$. -/
theorem cayleyUnitCircle_minorAxisMatrix_pow_mulVec {a b θ : ℝ} (hb : 0 < b) (hba : b < a)
    (hθ : (Real.sqrt (a ^ 2 - b ^ 2) : ℂ) + Complex.I * (b : ℂ) =
      (a : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) (v : Fin 2 → ℝ) (n : ℕ) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    cayleyUnitCircle c (((minorAxisMatrix a b) ^ n).mulVec v) =
      Complex.exp (4 * (n : ℂ) * Complex.I * (θ : ℂ)) * cayleyUnitCircle c v := by
  intro c
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, cayleyUnitCircle_minorAxisMatrix_mulVec hb hba hθ, ih,
      ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring

end MinorAxis

/-! ### 5. Compiling source-errata counterexamples -/

section SourceErrata

/-- **Erratum witness (major-axis focus exception)**: for $(a, b) = (5, 3)$, $x_0 = 4$ satisfies
$|x_0| < 5$, yet $O_{2n} = 4$ for all $n$ and hence does not converge to $-4$. -/
theorem erratum_majorAxis_focus_not_tendsto :
    |(4 : ℝ)| < 5 ∧ (∀ n : ℕ, majorAxisCuspCoord 5 3 4 (2 * n) = 4) ∧
      ¬ Tendsto (fun n : ℕ ↦ majorAxisCuspCoord 5 3 4 (2 * n)) atTop (nhds (-4)) := by
  have hc : Real.sqrt ((5 : ℝ) ^ 2 - 3 ^ 2) = 4 := by
    rw [show (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have heig : (majorAxisMatrix 5 3).mulVec ![4, 1] = (1 : ℝ) • ![4, 1] := by
    have h := majorAxisMatrix_mulVec_focus_pos (a := (5 : ℝ)) (b := 3) (by norm_num) (by norm_num)
    dsimp only at h; rw [hc, show ((5 : ℝ) - 4) ^ 2 = 1 by norm_num] at h; exact h
  have hconst : ∀ n : ℕ, majorAxisCuspCoord 5 3 4 (2 * n) = 4 := fun n ↦ by
    rw [majorAxisCuspCoord_def, majorAxisCuspProj_apply_zero, majorAxisCuspProj_apply_one,
      matrix_pow_mulVec_eigenvector heig (2 * n)]; simp [pow_mul]
  refine ⟨by norm_num, hconst, fun ht ↦ ?_⟩
  have heq : (4 : ℝ) = -4 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hconst n).symm) ht
  norm_num at heq

/-- **Erratum witness (interior pole / cusp at infinity)**: for $(a, b) = (5, 3)$,
$x_0 = 41 / 10$ satisfies $|x_0| < 5$, yet $-2 a x_0 + (2 a^2 - b^2) = 0$ and the first projective
cusp lies at infinity in $\mathbb{R}\mathrm{P}^1$. -/
theorem erratum_majorAxis_pole_in_interior :
    |(41 / 10 : ℝ)| < 5 ∧ -2 * 5 * (41 / 10 : ℝ) + (2 * 5 ^ 2 - 3 ^ 2) = 0 ∧
      majorAxisCuspProj 5 3 (41 / 10) 1 1 = 0 ∧ majorAxisCuspProj 5 3 (41 / 10) 1 0 ≠ 0 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · simp [majorAxisCuspProj_apply_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  · simp [majorAxisCuspProj_apply_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num

/-- **Erratum witness (minor-axis circle exception)**: for $(a, b) = (1, 1)$,
`minorAxisMobius 1 1` fixes $0$ with nonzero denominator (parabolic, not elliptic) and maps
$1 / 4 \mapsto 1 / 2 \neq 1 / 4$, whereas rotation by $4 \cdot (\pi / 2) = 2 \pi$ is the identity.
-/
theorem erratum_minorAxis_circle_not_elliptic :
    minorAxisMobius 1 1 0 = 0 ∧ 2 * 1 * (0 : ℝ) + (1 ^ 2 - 2 * 1 ^ 2) ≠ 0 ∧
      minorAxisMobius 1 1 (1 / 4) = 1 / 2 ∧ minorAxisMobius 1 1 (1 / 4) ≠ 1 / 4 ∧
      Complex.exp (4 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = 1 := by
  refine ⟨by simp [minorAxisMobius_def], by norm_num, by rw [minorAxisMobius_def]; norm_num,
    by rw [minorAxisMobius_def]; norm_num, ?_⟩
  rw [show 4 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_two_pi_mul_I

end SourceErrata

end Papers.arxiv_2406_11074
