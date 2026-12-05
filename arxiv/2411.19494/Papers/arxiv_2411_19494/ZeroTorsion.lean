module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Differential geometry of
   curves in dual space", arXiv:2411.19494, https://arxiv.org/abs/2411.19494. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19494.FrenetReductions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Zero-Torsion Dual Space Curves and Normal-Plane ODE Examples

Formalizes Section 5 ("Examples", `curves-dual-space.tex`, lines 523–595) of Rafael López,
*Differential geometry of curves in dual space* (`arXiv:2411.19494v1`), proved under standard Lean
axioms:

1. **Benchmark curve with pure dual torsion**: `example9Curve` constructs the three-parameter
   family of arc-length dual curves in $\mathbb{D}^3$ over the unit circle in the $xy$-plane with
   dual curvature $\kappa(s) = 1$ and pure dual torsion $\tau(s) = \varepsilon s$, together with
   its normal-plane ODE decomposition.
2. **Characterization of dual space curves with zero torsion**:
   `frenetTorsion_eq_zero_on_openInterval_iff_planar`, `zero_dualTorsion_characterization`, and
   `zero_dualTorsion_iff` prove that a $C^3$ arc-length dual curve $\gamma = \alpha + \varepsilon
   \beta$ on an open interval $I$ with $\kappa_\alpha > 0$ satisfies $\tau = 0$ on $I$ if and only
   if $\alpha(I)$ lies in an affine plane of $\mathbb{R}^3$ and the normal-plane coordinates
   $x = \langle \beta', N_\alpha \rangle$, $y = \langle \beta', B_\alpha \rangle$ satisfy
   $\beta' = x N_\alpha + y B_\alpha$, $x' = k_2$, and
   $\kappa_\alpha y'' - \kappa_\alpha' y' + \kappa_\alpha^3 y = 0$.
3. **Zero-torsion curve family with non-planar dual part**: `example10Curve` constructs the
   three-parameter family with $\kappa(s) = 1 - \varepsilon \sin s$ and $\tau(s) = 0$, proving
   that its dual part $\beta$ lies in the $xy$-plane when $c_2 = c_3 = 0$
   (`planar_dualPartCurve_example10Curve_of_zero`,
   `exists_planar_dualPartCurve_example10Curve_of_zero`) while for $(c_1, c_2, c_3) = (0, 0, 1)$
   the dual part $\beta$ is not contained in any affine plane of $\mathbb{R}^3$
   (`not_planar_dualPartCurve_example10Curve`).

## Main declarations

- `Papers.arxiv_2411_19494.example9Curve`,
  `Papers.arxiv_2411_19494.contDiff_example9Curve`,
  `Papers.arxiv_2411_19494.isArcLengthDualCurveOn_example9Curve`,
  `Papers.arxiv_2411_19494.dualCurvature_example9Curve`,
  `Papers.arxiv_2411_19494.dualTorsion_example9Curve`,
  `Papers.arxiv_2411_19494.errata_example9_ode_display_counterexample`.
- `Papers.arxiv_2411_19494.frenetTorsion_eq_zero_on_openInterval_iff_planar`,
  `Papers.arxiv_2411_19494.zero_dualTorsion_characterization`,
  `Papers.arxiv_2411_19494.zero_dualTorsion_iff`.
- `Papers.arxiv_2411_19494.example10Curve`,
  `Papers.arxiv_2411_19494.contDiff_example10Curve`,
  `Papers.arxiv_2411_19494.isArcLengthDualCurveOn_example10Curve`,
  `Papers.arxiv_2411_19494.dualCurvature_example10Curve`,
  `Papers.arxiv_2411_19494.dualTorsion_example10Curve`,
  `Papers.arxiv_2411_19494.planar_dualPartCurve_example10Curve_of_zero`,
  `Papers.arxiv_2411_19494.exists_planar_dualPartCurve_example10Curve_of_zero`,
  `Papers.arxiv_2411_19494.not_planar_dualPartCurve_example10Curve`,
  `Papers.arxiv_2411_19494.errata_example10_principalNormal_counterexample`.

## Source correspondence

- Section 5 (`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 536–556): `example9Curve`,
  `isArcLengthDualCurveOn_example9Curve`, `dualCurvature_example9Curve`,
  `dualTorsion_example9Curve`, `deriv_dualPartCurve_example9Curve_eq_normal_binormal`.
- Section 5 (`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 560–574):
  `frenetTorsion_eq_zero_on_openInterval_iff_planar`, `zero_dualTorsion_characterization`
  (`\label{t41}`, `\eqref{tt}`), and `zero_dualTorsion_iff`.
- Section 5 (`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 577–594): `example10Curve`
  (`\label{ex1}`, `\eqref{b6}`), `dualCurvature_example10Curve`, `dualTorsion_example10Curve`,
  `planar_dualPartCurve_example10Curve_of_zero`, `not_planar_dualPartCurve_example10Curve`.

## Formalization Notes

- In `curves-dual-space.tex` line 542 (`arXiv:2411.19494v1`), the second equation of the
  normal-plane ODE system for $\kappa_\alpha = 1$, $\tau_\alpha = 0$, $\tau_2(s) = s$ is printed
  as $s = y'' + y + y$ rather than $s = y'' + y$; the general solution
  $y(s) = s + c_2 \cos s + c_3 \sin s$ on line 551 and the integrated curve $\beta(s)$ on line 555
  use $s = y'' + y$ (`errata_example9_ode_display_counterexample`, see
  `README.md#formalization-notes`).
- In `curves-dual-space.tex` line 578 (`arXiv:2411.19494v1`), the principal normal of
  $\alpha(s) = (\cos s, \sin s, 0)$ is written in prose as $N_\alpha(s) = -(\cos s, -\sin s, 0)$
  rather than $N_\alpha(s) = -(\cos s, \sin s, 0)$; the integrated formula `\eqref{b6}` on lines
  580–585 uses $N_\alpha(s) = -(\cos s, \sin s, 0)$
  (`errata_example10_principalNormal_counterexample`, see `README.md#formalization-notes`).
-/

public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff DualNumber EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2411_19494

/-! ### 1. Unit Circle Helpers in $\mathbb{R}^3$ -/

private lemma hasDerivAt_vec3 {f₁ f₂ f₃ : ℝ → ℝ} {f₁' f₂' f₃' t : ℝ}
    (h₁ : HasDerivAt f₁ f₁' t) (h₂ : HasDerivAt f₂ f₂' t) (h₃ : HasDerivAt f₃ f₃' t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₁ s, f₂ s, f₃ s] : EuclideanSpace ℝ (Fin 3)))
      (toLp 2 ![f₁', f₂', f₃']) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![f₁', f₂', f₃'] : EuclideanSpace ℝ (Fin 3)) =
      ContinuousLinearMap.toSpanSingleton ℝ (![f₁', f₂', f₃'] i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> assumption

private lemma contDiff_vec3 {k : WithTop ℕ∞} {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : ContDiff ℝ k f₁) (h₂ : ContDiff ℝ k f₂) (h₃ : ContDiff ℝ k f₃) :
    ContDiff ℝ k (fun s ↦ (toLp 2 ![f₁ s, f₂ s, f₃ s] : EuclideanSpace ℝ (Fin 3))) := by
  rw [contDiff_piLp]; intro i; fin_cases i <;> assumption

private lemma euclidean_inner_eq_sum {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    ⟪a, b⟫ = ∑ i : Fin n, a.ofLp i * b.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private noncomputable def unitCircle3 (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![Real.cos s, Real.sin s, 0]

private lemma contDiff_unitCircle3 {k : WithTop ℕ∞} : ContDiff ℝ k unitCircle3 :=
  contDiff_vec3 Real.contDiff_cos Real.contDiff_sin contDiff_const

private lemma deriv_unitCircle3 (s : ℝ) :
    deriv unitCircle3 s = toLp 2 ![-Real.sin s, Real.cos s, 0] :=
  (hasDerivAt_vec3 (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s) (hasDerivAt_const s 0)).deriv

private lemma norm_deriv_unitCircle3 (s : ℝ) : ‖deriv unitCircle3 s‖ = 1 := by
  rw [deriv_unitCircle3]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

private lemma deriv2_unitCircle3 (s : ℝ) :
    deriv (deriv unitCircle3) s = toLp 2 ![-Real.cos s, -Real.sin s, 0] := by
  rw [funext deriv_unitCircle3]
  exact (hasDerivAt_vec3 (Real.hasDerivAt_sin s).neg (Real.hasDerivAt_cos s)
    (hasDerivAt_const s 0)).deriv

private lemma norm_deriv2_unitCircle3 (s : ℝ) : ‖deriv (deriv unitCircle3) s‖ = 1 := by
  rw [deriv2_unitCircle3]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

private lemma frenetCurvature_unitCircle3 (s : ℝ) : frenetCurvature unitCircle3 s = 1 := by
  rw [frenetCurvature_of_unitSpeed contDiff_unitCircle3.contDiffAt
    (Filter.Eventually.of_forall norm_deriv_unitCircle3), norm_deriv2_unitCircle3]

private lemma curveTangent_unitCircle3 (s : ℝ) :
    curveTangent unitCircle3 s = toLp 2 ![-Real.sin s, Real.cos s, 0] := by
  rw [curveTangent_def, norm_deriv_unitCircle3, inv_one, one_smul, deriv_unitCircle3]

private lemma principalNormal_unitCircle3 (s : ℝ) :
    principalNormal unitCircle3 s = toLp 2 ![-Real.cos s, -Real.sin s, 0] := by
  rw [principalNormal_def, curveNormalAccel_of_unitSpeed contDiff_unitCircle3.contDiffAt
    (Filter.Eventually.of_forall norm_deriv_unitCircle3), norm_deriv2_unitCircle3, inv_one,
    one_smul, deriv2_unitCircle3]

private lemma curveBinormal_unitCircle3 (s : ℝ) :
    curveBinormal unitCircle3 s = toLp 2 ![0, 0, 1] := by
  rw [curveBinormal_eq_cross3, curveTangent_unitCircle3, principalNormal_unitCircle3]
  ext i
  fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  nlinarith [Real.sin_sq_add_cos_sq s]

private lemma frenetTorsion_unitCircle3 (s : ℝ) : frenetTorsion unitCircle3 s = 0 := by
  rw [frenetTorsion_def,
    show curveBinormal unitCircle3 = fun _ ↦ (toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) from
      funext curveBinormal_unitCircle3,
    deriv_const, inner_zero_left, mul_zero]

/-! ### 2. Benchmark Dual Space Curve with Pure Dual Torsion -/

/-- Three-parameter family of dual curves in $\mathbb{D}^3$ over the unit circle in the $xy$-plane
with dual part $\beta(s) = (-c_1 \sin s, c_1 \cos s, c_2 \sin s - c_3 \cos s + s^2 / 2)$, having
constant real curvature $1$ and pure dual torsion $\varepsilon s$. -/
noncomputable def example9Curve (c₁ c₂ c₃ s : ℝ) : DualSpace 3 :=
  dualVec (toLp 2 ![Real.cos s, Real.sin s, 0])
    (toLp 2 ![-c₁ * Real.sin s, c₁ * Real.cos s, c₂ * Real.sin s - c₃ * Real.cos s + s ^ 2 / 2])

lemma example9Curve_def (c₁ c₂ c₃ s : ℝ) :
    example9Curve c₁ c₂ c₃ s =
      dualVec (toLp 2 ![Real.cos s, Real.sin s, 0])
        (toLp 2
          ![-c₁ * Real.sin s, c₁ * Real.cos s,
            c₂ * Real.sin s - c₃ * Real.cos s + s ^ 2 / 2]) := by rfl

@[simp, grind =] theorem realPartCurve_example9Curve (c₁ c₂ c₃ s : ℝ) :
    realPartCurve (example9Curve c₁ c₂ c₃) s = toLp 2 ![Real.cos s, Real.sin s, 0] := by
  simp [realPartCurve_def, example9Curve_def]

@[simp, grind =] theorem dualPartCurve_example9Curve (c₁ c₂ c₃ s : ℝ) :
    dualPartCurve (example9Curve c₁ c₂ c₃) s =
      toLp 2 ![-c₁ * Real.sin s, c₁ * Real.cos s,
        c₂ * Real.sin s - c₃ * Real.cos s + s ^ 2 / 2] := by
  simp [dualPartCurve_def, example9Curve_def]

private lemma realPartCurve_example9Curve_eq (c₁ c₂ c₃ : ℝ) :
    realPartCurve (example9Curve c₁ c₂ c₃) = unitCircle3 :=
  funext fun s ↦ realPartCurve_example9Curve c₁ c₂ c₃ s

/-- Smoothness of `example9Curve c₁ c₂ c₃` on $\mathbb{R}$. -/
theorem contDiff_example9Curve (c₁ c₂ c₃ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (example9Curve c₁ c₂ c₃) := by
  rw [funext (example9Curve_def c₁ c₂ c₃), contDiff_dualVec_iff]
  refine ⟨contDiff_unitCircle3, contDiff_vec3 ?_ ?_ ?_⟩
  · exact contDiff_const.mul Real.contDiff_sin
  · exact contDiff_const.mul Real.contDiff_cos
  · exact ((contDiff_const.mul Real.contDiff_sin).sub
      (contDiff_const.mul Real.contDiff_cos)).add ((contDiff_id.pow 2).div_const 2)

private lemma deriv_dualPartCurve_example9Curve (c₁ c₂ c₃ s : ℝ) :
    deriv (dualPartCurve (example9Curve c₁ c₂ c₃)) s =
      toLp 2 ![-c₁ * Real.cos s, -c₁ * Real.sin s,
        c₂ * Real.cos s + c₃ * Real.sin s + s] := by
  rw [funext (dualPartCurve_example9Curve c₁ c₂ c₃)]
  have h0 : HasDerivAt (fun t ↦ -c₁ * Real.sin t) (-c₁ * Real.cos s) s :=
    (Real.hasDerivAt_sin s).const_mul (-c₁)
  have h1 : HasDerivAt (fun t ↦ c₁ * Real.cos t) (-c₁ * Real.sin s) s :=
    ((Real.hasDerivAt_cos s).const_mul c₁).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t ↦ c₂ * Real.sin t - c₃ * Real.cos t + t ^ 2 / 2)
      (c₂ * Real.cos s + c₃ * Real.sin s + s) s := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s :=
      (((hasDerivAt_id' s).pow 2).div_const 2).congr_deriv (by ring)
    exact (((Real.hasDerivAt_sin s).const_mul c₂).sub
      ((Real.hasDerivAt_cos s).const_mul c₃)).add hpow |>.congr_deriv (by ring)
  exact (hasDerivAt_vec3 h0 h1 h2).deriv

/-- Normal-plane expansion $\beta'(s) = c_1 N_\alpha(s) + (s + c_2 \cos s + c_3 \sin s) B_\alpha(s)$
for `example9Curve`. -/
theorem deriv_dualPartCurve_example9Curve_eq_normal_binormal (c₁ c₂ c₃ s : ℝ) :
    deriv (dualPartCurve (example9Curve c₁ c₂ c₃)) s =
      c₁ • principalNormal (realPartCurve (example9Curve c₁ c₂ c₃)) s +
        (s + c₂ * Real.cos s + c₃ * Real.sin s) •
          curveBinormal (realPartCurve (example9Curve c₁ c₂ c₃)) s := by
  rw [deriv_dualPartCurve_example9Curve, realPartCurve_example9Curve_eq,
    principalNormal_unitCircle3, curveBinormal_unitCircle3]
  ext i
  fin_cases i <;> simp
  ring

/-- `example9Curve c₁ c₂ c₃` is parametrized by dual arc length on $\mathbb{R}$. -/
theorem isArcLengthDualCurveOn_example9Curve (c₁ c₂ c₃ : ℝ) :
    IsArcLengthDualCurveOn (example9Curve c₁ c₂ c₃) Set.univ := by
  rw [isArcLengthDualCurveOn_iff isOpen_univ]
  refine ⟨(contDiff_example9Curve c₁ c₂ c₃).contDiffOn, fun s _ ↦ ?_⟩
  rw [realPartCurve_example9Curve_eq, deriv_dualPartCurve_example9Curve]
  refine ⟨norm_deriv_unitCircle3 s, ?_⟩
  rw [deriv_unitCircle3, euclidean_inner_eq_sum, Fin.sum_univ_three]
  simp
  ring

private lemma example9_y_deriv2 (c₂ c₃ s : ℝ) :
    let y : ℝ → ℝ := fun t ↦ t + c₂ * Real.cos t + c₃ * Real.sin t
    deriv (deriv y) s = -c₂ * Real.cos s - c₃ * Real.sin s := by
  intro y
  have hy1 : ∀ t, deriv y t = 1 - c₂ * Real.sin t + c₃ * Real.cos t := fun t ↦ by
    have hd : HasDerivAt y (1 - c₂ * Real.sin t + c₃ * Real.cos t) t :=
      (((hasDerivAt_id t).add ((Real.hasDerivAt_cos t).const_mul c₂)).add
        ((Real.hasDerivAt_sin t).const_mul c₃)).congr_deriv (by ring)
    exact hd.deriv
  rw [funext hy1]
  have hd2 : HasDerivAt (fun t ↦ 1 - c₂ * Real.sin t + c₃ * Real.cos t)
      (-c₂ * Real.cos s - c₃ * Real.sin s) s :=
    (((hasDerivAt_const s (1 : ℝ)).sub ((Real.hasDerivAt_sin s).const_mul c₂)).add
      ((Real.hasDerivAt_cos s).const_mul c₃)).congr_deriv (by ring)
  exact hd2.deriv

private lemma example9_ode_bundle (c₁ c₂ c₃ s : ℝ) :
    dualCurvature (example9Curve c₁ c₂ c₃) s = TrivSqZeroExt.inl 1 ∧
      dualTorsion (example9Curve c₁ c₂ c₃) s = TrivSqZeroExt.inr s := by
  let x : ℝ → ℝ := fun _ ↦ c₁
  let y : ℝ → ℝ := fun t ↦ t + c₂ * Real.cos t + c₃ * Real.sin t
  have hx : ContDiffOn ℝ 1 x Set.univ := contDiffOn_const
  have hy : ContDiffOn ℝ 2 y Set.univ :=
    ((contDiff_id.add (contDiff_const.mul Real.contDiff_cos)).add
      (contDiff_const.mul Real.contDiff_sin)).contDiffOn
  have hτ_cd : ContDiffOn ℝ 1 (frenetTorsion unitCircle3) Set.univ :=
    (contDiffOn_const (c := (0 : ℝ))).congr fun u _ ↦ frenetTorsion_unitCircle3 u
  have hβ_cd : ContDiffOn ℝ 2 (dualPartCurve (example9Curve c₁ c₂ c₃)) Set.univ :=
    contDiffOn_dualPartCurve (contDiff_example9Curve c₁ c₂ c₃).contDiffOn
  have hode : ∀ u ∈ (Set.univ : Set ℝ),
      deriv (dualPartCurve (example9Curve c₁ c₂ c₃)) u =
        x u • principalNormal unitCircle3 u + y u • curveBinormal unitCircle3 u := fun u _ ↦ by
    simpa [realPartCurve_example9Curve_eq, x, y] using
      deriv_dualPartCurve_example9Curve_eq_normal_binormal c₁ c₂ c₃ u
  have hred := dualInvariants_of_normal_binormal_ode isOpen_univ
    contDiff_unitCircle3.contDiffOn (fun u _ ↦ norm_deriv_unitCircle3 u)
    (fun u _ ↦ by rw [frenetCurvature_unitCircle3]; exact zero_lt_one)
    hτ_cd hβ_cd hx hy hode (Set.mem_univ s)
  have hγ_eq : (fun u ↦ dualVec (unitCircle3 u) (dualPartCurve (example9Curve c₁ c₂ c₃) u)) =
      example9Curve c₁ c₂ c₃ := by
    funext u
    rw [← realPartCurve_example9Curve_eq c₁ c₂ c₃, dualVec_realPartCurve_dualPartCurve]
  rw [hγ_eq] at hred
  obtain ⟨hcurv, hτ1, hτ2⟩ := hred
  have hx' : deriv x s = 0 := deriv_const s c₁
  have hy'' : deriv (deriv y) s = -c₂ * Real.cos s - c₃ * Real.sin s := example9_y_deriv2 c₂ c₃ s
  have hκ' : deriv (frenetCurvature unitCircle3) s = 0 := by
    rw [funext frenetCurvature_unitCircle3, deriv_const]
  have hτ' : deriv (frenetTorsion unitCircle3) s = 0 := by
    rw [funext frenetTorsion_unitCircle3, deriv_const]
  refine ⟨?_, ?_⟩
  · rw [hcurv, frenetCurvature_unitCircle3, frenetTorsion_unitCircle3, hx']
    simp
  · rw [frenetTorsion_unitCircle3] at hτ1
    rw [frenetCurvature_unitCircle3, frenetTorsion_unitCircle3, hκ', hτ', hx', hy''] at hτ2
    ext
    · simpa using hτ1
    · simp only [TrivSqZeroExt.snd_inr]
      dsimp [y] at hτ2
      linarith

/-- `example9Curve c₁ c₂ c₃` has constant real dual curvature $1$. -/
theorem dualCurvature_example9Curve (c₁ c₂ c₃ s : ℝ) :
    dualCurvature (example9Curve c₁ c₂ c₃) s = TrivSqZeroExt.inl 1 :=
  (example9_ode_bundle c₁ c₂ c₃ s).1

/-- `example9Curve c₁ c₂ c₃` has pure dual torsion $\varepsilon s$. -/
theorem dualTorsion_example9Curve (c₁ c₂ c₃ s : ℝ) :
    dualTorsion (example9Curve c₁ c₂ c₃) s = TrivSqZeroExt.inr s :=
  (example9_ode_bundle c₁ c₂ c₃ s).2

/-- The function $y(s) = s + c_2 \cos s + c_3 \sin s$ satisfies $y''(s) + y(s) = s$ for all
$s \in \mathbb{R}$, whereas at $c_2 = c_3 = 0$ and $s = 1$ the expression $y''(1) + y(1) + y(1)$
equals $2 \neq 1$. -/
theorem errata_example9_ode_display_counterexample (c₂ c₃ : ℝ) :
    (let y := fun s : ℝ ↦ s + c₂ * Real.cos s + c₃ * Real.sin s
      ∀ s : ℝ, deriv (deriv y) s + y s = s) ∧
      deriv (deriv (fun t : ℝ ↦ t)) 1 + 1 + 1 ≠ (1 : ℝ) := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · have hy'' := example9_y_deriv2 c₂ c₃ s
    dsimp only at hy'' ⊢
    linarith
  · rw [deriv_id'', deriv_const]
    norm_num

/-! ### 3. Characterization of Zero-Torsion Dual Space Curves -/

/-- Planarity equivalence on an arbitrary nonempty open interval $I \subseteq \mathbb{R}$: a $C^3$
space curve $\alpha : \mathbb{R} \to \mathbb{R}^3$ with $\kappa_\alpha > 0$ on $I$ has vanishing
Frenet torsion on $I$ if and only if $\alpha(I)$ lies in an affine plane through $\alpha(s_0)$
orthogonal to a unit vector $u \in \mathbb{R}^3$. -/
theorem frenetTorsion_eq_zero_on_openInterval_iff_planar
    {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} {s₀ : ℝ}
    (hI : Real.IsOpenInterval I) (hs₀ : s₀ ∈ I) (hα : ContDiffOn ℝ 3 α I)
    (hκ : ∀ s ∈ I, 0 < frenetCurvature α s) :
    (∀ s ∈ I, frenetTorsion α s = 0) ↔
      ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ ∀ s ∈ I, ⟪α s - α s₀, u⟫ = 0 := by
  have hIopen : IsOpen I := hI.isOpen
  refine ⟨fun hτ ↦ ?_, fun ⟨u, hu, horth⟩ s hs ↦ ?_⟩
  · have hB_has : ∀ s ∈ I, HasDerivAt (curveBinormal α) 0 s := fun s hs ↦ by
      obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      simpa [hτ s hs] using hasDerivAt_curveBinormal (hα.contDiffAt (hIopen.mem_nhds hs)) hreg hacc
    have hB_const : ∀ s ∈ I, curveBinormal α s = curveBinormal α s₀ := fun s hs ↦
      openInterval_eq_of_hasDerivAt_zero hI hB_has hs hs₀
    obtain ⟨hreg₀, hacc₀⟩ := frenetCurvature_pos_iff.mp (hκ s₀ hs₀)
    refine ⟨curveBinormal α s₀, norm_curveBinormal hreg₀ hacc₀, fun s hs ↦ ?_⟩
    let f : ℝ → ℝ := fun t ↦ ⟪α t - α s₀, curveBinormal α s₀⟫
    have hf_has : ∀ t ∈ I, HasDerivAt f 0 t := fun t ht ↦ by
      have hαt := ((hα.contDiffAt (hIopen.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
      obtain ⟨hregt, _⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
      have hdt : deriv α t = ‖deriv α t‖ • curveTangent α t := by
        rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hregt), one_smul]
      refine ((hαt.sub_const (α s₀)).inner ℝ
        (hasDerivAt_const t (curveBinormal α s₀))).congr_deriv ?_
      rw [inner_zero_right, zero_add, ← hB_const t ht, hdt, real_inner_smul_left,
        inner_curveTangent_curveBinormal, mul_zero]
    exact (openInterval_eq_of_hasDerivAt_zero hI hf_has hs hs₀).trans (by simp [f])
  · obtain ⟨a, b, _, hs₀_ab, hs_ab, hab_sub⟩ := openInterval_exists_Ioo_subset hI hs₀ hs
    exact (frenetTorsion_eq_zero_on_Ioo_iff_planar hs₀_ab (hα.mono hab_sub)
      (fun t ht ↦ hκ t (hab_sub ht))).mpr ⟨u, hu, fun t ht ↦ horth t (hab_sub ht)⟩ s hs_ab

/-- **Zero-torsion characterization**: if a $C^3$ arc-length dual curve $\gamma = \alpha +
\varepsilon \beta$ on an open interval $I$ with $\kappa_\alpha > 0$ has zero dual torsion on $I$,
then its real part $\alpha$ lies in an affine plane of $\mathbb{R}^3$ and its normal-plane
coordinates $x = \langle \beta', N_\alpha \rangle$, $y = \langle \beta', B_\alpha \rangle$ satisfy
$\beta' = x N_\alpha + y B_\alpha$, $x'$ equals the dual part of $\kappa_\gamma$, and
$\kappa_\alpha y'' - \kappa_\alpha' y' + \kappa_\alpha^3 y = 0$ on $I$. -/
theorem zero_dualTorsion_characterization
    {γ : ℝ → DualSpace 3} {I : Set ℝ} {s₀ : ℝ}
    (hI : Real.IsOpenInterval I) (hs₀ : s₀ ∈ I) (hγ : ContDiffOn ℝ 3 γ I)
    (harc : IsArcLengthDualCurveOn γ I)
    (hκ : ∀ s ∈ I, 0 < frenetCurvature (realPartCurve γ) s)
    (hτ : ∀ s ∈ I, dualTorsion γ s = 0) :
    let x : ℝ → ℝ := fun s ↦ ⟪deriv (dualPartCurve γ) s, principalNormal (realPartCurve γ) s⟫
    let y : ℝ → ℝ := fun s ↦ ⟪deriv (dualPartCurve γ) s, curveBinormal (realPartCurve γ) s⟫
    (∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧
        ∀ s ∈ I, ⟪realPartCurve γ s - realPartCurve γ s₀, u⟫ = 0) ∧
      (ContDiffOn ℝ 1 x I ∧ ContDiffOn ℝ 2 y I) ∧
      (∀ s ∈ I,
        deriv (dualPartCurve γ) s =
          x s • principalNormal (realPartCurve γ) s +
            y s • curveBinormal (realPartCurve γ) s) ∧
      (∀ s ∈ I, deriv x s = (dualCurvature γ s).snd) ∧
      (∀ s ∈ I,
        frenetCurvature (realPartCurve γ) s * deriv (deriv y) s -
          deriv (frenetCurvature (realPartCurve γ)) s * deriv y s +
          frenetCurvature (realPartCurve γ) s ^ 3 * y s = 0) := by
  have hIopen : IsOpen I := hI.isOpen
  let α := realPartCurve γ
  let β := dualPartCurve γ
  let x : ℝ → ℝ := fun s ↦ ⟪deriv β s, principalNormal α s⟫
  let y : ℝ → ℝ := fun s ↦ ⟪deriv β s, curveBinormal α s⟫
  have hα3 : ContDiffOn ℝ 3 α I := contDiffOn_realPartCurve hγ
  have hβ2 : ContDiffOn ℝ 2 β I := (contDiffOn_dualPartCurve hγ).of_le (by norm_num)
  have hspd : ∀ s ∈ I, ‖deriv α s‖ = 1 := fun s hs ↦
    (((isArcLengthDualCurveOn_iff hIopen).mp harc).2 s hs).1
  have hτα : ∀ s ∈ I, frenetTorsion α s = 0 := fun s hs ↦ by
    have hfeq := dualTorsion_eq_frenet hIopen hγ harc hs (hκ s hs)
    rw [hτ s hs] at hfeq
    simpa using (congrArg TrivSqZeroExt.fst hfeq).symm
  have hplan : ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ ∀ s ∈ I, ⟪α s - α s₀, u⟫ = 0 :=
    (frenetTorsion_eq_zero_on_openInterval_iff_planar hI hs₀ hα3 hκ).mp hτα
  have hτα_cd : ContDiffOn ℝ 1 (frenetTorsion α) I :=
    (contDiffOn_const (c := (0 : ℝ))).congr fun s hs ↦ hτα s hs
  have hxy_cd : ContDiffOn ℝ 1 x I ∧ ContDiffOn ℝ 2 y I :=
    contDiffOn_normal_binormal_coords hIopen hγ harc hκ hτα_cd
  have hode : ∀ s ∈ I, deriv β s = x s • principalNormal α s + y s • curveBinormal α s :=
    fun s hs ↦ deriv_dualPart_eq_normal_binormal hIopen harc hs (hκ s hs)
  have hγ_eq : (fun u ↦ dualVec (α u) (β u)) = γ :=
    funext (dualVec_realPartCurve_dualPartCurve γ)
  refine ⟨hplan, hxy_cd, hode, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hred := dualInvariants_of_normal_binormal_ode hIopen hα3 hspd hκ hτα_cd hβ2
      hxy_cd.1 hxy_cd.2 hode hs
    rw [hγ_eq] at hred
    have hsnd := congrArg TrivSqZeroExt.snd hred.1
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      hτα s hs, mul_zero, sub_zero] at hsnd
    exact hsnd.symm
  · have hred := dualInvariants_of_normal_binormal_ode hIopen hα3 hspd hκ hτα_cd hβ2
      hxy_cd.1 hxy_cd.2 hode hs
    rw [hγ_eq] at hred
    have hτα' : deriv (frenetTorsion α) s = 0 := by
      have hev : frenetTorsion α =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hIopen.mem_nhds hs) hτα
      rw [hev.deriv_eq, deriv_const]
    have hτ2 := hred.2.2
    rw [hτ s hs, TrivSqZeroExt.snd_zero, mul_zero, hτα s hs, hτα'] at hτ2
    linarith

/-- **Bidirectional zero-torsion equivalence**: for a $C^3$ arc-length dual curve $\gamma = \alpha +
\varepsilon \beta$ on an open interval $I \ni s_0$ with $\kappa_\alpha > 0$, the dual torsion
vanishes identically on $I$ if and only if $\alpha(I)$ lies in an affine plane through
$\alpha(s_0)$ and $y = \langle \beta', B_\alpha \rangle$ satisfies
$\kappa_\alpha y'' - \kappa_\alpha' y' + \kappa_\alpha^3 y = 0$ on $I$. -/
theorem zero_dualTorsion_iff
    {γ : ℝ → DualSpace 3} {I : Set ℝ} {s₀ : ℝ}
    (hI : Real.IsOpenInterval I) (hs₀ : s₀ ∈ I) (hγ : ContDiffOn ℝ 3 γ I)
    (harc : IsArcLengthDualCurveOn γ I)
    (hκ : ∀ s ∈ I, 0 < frenetCurvature (realPartCurve γ) s) :
    (∀ s ∈ I, dualTorsion γ s = 0) ↔
      (∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧
        ∀ s ∈ I, ⟪realPartCurve γ s - realPartCurve γ s₀, u⟫ = 0) ∧
      (let y : ℝ → ℝ := fun s ↦ ⟪deriv (dualPartCurve γ) s, curveBinormal (realPartCurve γ) s⟫
        ∀ s ∈ I,
          frenetCurvature (realPartCurve γ) s * deriv (deriv y) s -
            deriv (frenetCurvature (realPartCurve γ)) s * deriv y s +
            frenetCurvature (realPartCurve γ) s ^ 3 * y s = 0) := by
  refine ⟨fun hτ ↦ ?_, fun ⟨hplan, hy_ode⟩ s hs ↦ ?_⟩
  · have hchar := zero_dualTorsion_characterization hI hs₀ hγ harc hκ hτ
    exact ⟨hchar.1, hchar.2.2.2.2⟩
  · have hIopen : IsOpen I := hI.isOpen
    let α := realPartCurve γ
    let β := dualPartCurve γ
    let x : ℝ → ℝ := fun u ↦ ⟪deriv β u, principalNormal α u⟫
    let y : ℝ → ℝ := fun u ↦ ⟪deriv β u, curveBinormal α u⟫
    have hα3 : ContDiffOn ℝ 3 α I := contDiffOn_realPartCurve hγ
    have hβ2 : ContDiffOn ℝ 2 β I := (contDiffOn_dualPartCurve hγ).of_le (by norm_num)
    have hspd : ∀ u ∈ I, ‖deriv α u‖ = 1 := fun u hu ↦
      (((isArcLengthDualCurveOn_iff hIopen).mp harc).2 u hu).1
    have hτα : ∀ u ∈ I, frenetTorsion α u = 0 :=
      (frenetTorsion_eq_zero_on_openInterval_iff_planar hI hs₀ hα3 hκ).mpr hplan
    have hτα_cd : ContDiffOn ℝ 1 (frenetTorsion α) I :=
      (contDiffOn_const (c := (0 : ℝ))).congr fun u hu ↦ hτα u hu
    have hxy_cd : ContDiffOn ℝ 1 x I ∧ ContDiffOn ℝ 2 y I :=
      contDiffOn_normal_binormal_coords hIopen hγ harc hκ hτα_cd
    have hode : ∀ u ∈ I, deriv β u = x u • principalNormal α u + y u • curveBinormal α u :=
      fun u hu ↦ deriv_dualPart_eq_normal_binormal hIopen harc hu (hκ u hu)
    have hred := dualInvariants_of_normal_binormal_ode hIopen hα3 hspd hκ hτα_cd hβ2
      hxy_cd.1 hxy_cd.2 hode hs
    rw [show (fun u ↦ dualVec (α u) (β u)) = γ from
      funext (dualVec_realPartCurve_dualPartCurve γ)] at hred
    have hτα' : deriv (frenetTorsion α) s = 0 := by
      have hev : frenetTorsion α =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hIopen.mem_nhds hs) hτα
      rw [hev.deriv_eq, deriv_const]
    obtain ⟨_, hτ1, hτ2⟩ := hred
    rw [hτα s hs] at hτ1
    rw [hτα s hs, hτα'] at hτ2
    have hy_at : frenetCurvature α s * deriv (deriv y) s -
        deriv (frenetCurvature α) s * deriv y s + frenetCurvature α s ^ 3 * y s = 0 := hy_ode s hs
    have hsq_pos : 0 < frenetCurvature α s ^ 2 := pow_pos (hκ s hs) 2
    have hmul_zero : frenetCurvature α s ^ 2 * (dualTorsion γ s).snd = 0 := by linarith
    have hsnd_zero : (dualTorsion γ s).snd = 0 :=
      (mul_eq_zero.mp hmul_zero).resolve_left hsq_pos.ne'
    ext
    · simpa using hτ1
    · simpa using hsnd_zero

/-! ### 4. Zero-Torsion Space Curve Family with Non-Planar Dual Part -/

/-- Three-parameter family of zero-torsion dual space curves over the unit circle in the $xy$-plane
having dual curvature $\kappa(s) = 1 - \varepsilon \sin s$ and dual torsion $\tau(s) = 0$. -/
noncomputable def example10Curve (c₁ c₂ c₃ s : ℝ) : DualSpace 3 :=
  dualVec (toLp 2 ![Real.cos s, Real.sin s, 0])
    (toLp 2
      ![-(s + 2 * c₁ * Real.sin s + Real.sin s * Real.cos s) / 2,
        Real.cos s * (2 * c₁ + Real.cos s) / 2,
        c₂ * Real.sin s - c₃ * Real.cos s])

lemma example10Curve_def (c₁ c₂ c₃ s : ℝ) :
    example10Curve c₁ c₂ c₃ s =
      dualVec (toLp 2 ![Real.cos s, Real.sin s, 0])
        (toLp 2
          ![-(s + 2 * c₁ * Real.sin s + Real.sin s * Real.cos s) / 2,
            Real.cos s * (2 * c₁ + Real.cos s) / 2,
            c₂ * Real.sin s - c₃ * Real.cos s]) := by rfl

@[simp, grind =] theorem realPartCurve_example10Curve (c₁ c₂ c₃ s : ℝ) :
    realPartCurve (example10Curve c₁ c₂ c₃) s = toLp 2 ![Real.cos s, Real.sin s, 0] := by
  simp [realPartCurve_def, example10Curve_def]

@[simp, grind =] theorem dualPartCurve_example10Curve (c₁ c₂ c₃ s : ℝ) :
    dualPartCurve (example10Curve c₁ c₂ c₃) s =
      toLp 2
        ![-(s + 2 * c₁ * Real.sin s + Real.sin s * Real.cos s) / 2,
          Real.cos s * (2 * c₁ + Real.cos s) / 2,
          c₂ * Real.sin s - c₃ * Real.cos s] := by
  simp [dualPartCurve_def, example10Curve_def]

private lemma realPartCurve_example10Curve_eq (c₁ c₂ c₃ : ℝ) :
    realPartCurve (example10Curve c₁ c₂ c₃) = unitCircle3 :=
  funext fun s ↦ realPartCurve_example10Curve c₁ c₂ c₃ s

/-- Smoothness of `example10Curve c₁ c₂ c₃` on $\mathbb{R}$. -/
theorem contDiff_example10Curve (c₁ c₂ c₃ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (example10Curve c₁ c₂ c₃) := by
  rw [funext (example10Curve_def c₁ c₂ c₃), contDiff_dualVec_iff]
  refine ⟨contDiff_unitCircle3, contDiff_vec3 ?_ ?_ ?_⟩
  · exact (((contDiff_id.add (contDiff_const.mul Real.contDiff_sin)).add
      (Real.contDiff_sin.mul Real.contDiff_cos)).neg).div_const 2
  · exact (Real.contDiff_cos.mul (contDiff_const.add Real.contDiff_cos)).div_const 2
  · exact (contDiff_const.mul Real.contDiff_sin).sub (contDiff_const.mul Real.contDiff_cos)

private lemma deriv_dualPartCurve_example10Curve (c₁ c₂ c₃ s : ℝ) :
    deriv (dualPartCurve (example10Curve c₁ c₂ c₃)) s =
      toLp 2
        ![-(Real.cos s + c₁) * Real.cos s,
          -(Real.cos s + c₁) * Real.sin s,
          c₂ * Real.cos s + c₃ * Real.sin s] := by
  rw [funext (dualPartCurve_example10Curve c₁ c₂ c₃)]
  have hsc : Real.sin s ^ 2 + Real.cos s ^ 2 = 1 := Real.sin_sq_add_cos_sq s
  have h0 : HasDerivAt
      (fun t ↦ -(t + 2 * c₁ * Real.sin t + Real.sin t * Real.cos t) / 2)
      (-(Real.cos s + c₁) * Real.cos s) s := by
    have hd := ((((hasDerivAt_id s).add ((Real.hasDerivAt_sin s).const_mul (2 * c₁))).add
      ((Real.hasDerivAt_sin s).mul (Real.hasDerivAt_cos s))).neg).div_const 2
    refine hd.congr_deriv ?_
    nlinarith [hsc]
  have h1 : HasDerivAt (fun t ↦ Real.cos t * (2 * c₁ + Real.cos t) / 2)
      (-(Real.cos s + c₁) * Real.sin s) s := by
    have hd := ((Real.hasDerivAt_cos s).mul
      ((Real.hasDerivAt_cos s).const_add (2 * c₁))).div_const 2
    exact hd.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t ↦ c₂ * Real.sin t - c₃ * Real.cos t)
      (c₂ * Real.cos s + c₃ * Real.sin s) s :=
    (((Real.hasDerivAt_sin s).const_mul c₂).sub
      ((Real.hasDerivAt_cos s).const_mul c₃)).congr_deriv (by ring)
  exact (hasDerivAt_vec3 h0 h1 h2).deriv

/-- Normal-plane expansion $\beta'(s) = (\cos s + c_1) N_\alpha(s) + (c_2 \cos s + c_3 \sin s)
B_\alpha(s)$ for `example10Curve`. -/
theorem deriv_dualPartCurve_example10Curve_eq_normal_binormal (c₁ c₂ c₃ s : ℝ) :
    deriv (dualPartCurve (example10Curve c₁ c₂ c₃)) s =
      (Real.cos s + c₁) • principalNormal (realPartCurve (example10Curve c₁ c₂ c₃)) s +
        (c₂ * Real.cos s + c₃ * Real.sin s) •
          curveBinormal (realPartCurve (example10Curve c₁ c₂ c₃)) s := by
  rw [deriv_dualPartCurve_example10Curve, realPartCurve_example10Curve_eq,
    principalNormal_unitCircle3, curveBinormal_unitCircle3]
  ext i
  fin_cases i <;> simp
  all_goals ring

/-- `example10Curve c₁ c₂ c₃` is parametrized by dual arc length on $\mathbb{R}$. -/
theorem isArcLengthDualCurveOn_example10Curve (c₁ c₂ c₃ : ℝ) :
    IsArcLengthDualCurveOn (example10Curve c₁ c₂ c₃) Set.univ := by
  rw [isArcLengthDualCurveOn_iff isOpen_univ]
  refine ⟨(contDiff_example10Curve c₁ c₂ c₃).contDiffOn, fun s _ ↦ ?_⟩
  rw [realPartCurve_example10Curve_eq, deriv_dualPartCurve_example10Curve]
  refine ⟨norm_deriv_unitCircle3 s, ?_⟩
  rw [deriv_unitCircle3, euclidean_inner_eq_sum, Fin.sum_univ_three]
  simp
  ring

private lemma example10_y_deriv2 (c₂ c₃ s : ℝ) :
    let y : ℝ → ℝ := fun t ↦ c₂ * Real.cos t + c₃ * Real.sin t
    deriv (deriv y) s = -c₂ * Real.cos s - c₃ * Real.sin s := by
  intro y
  have hy1 : ∀ t, deriv y t = -c₂ * Real.sin t + c₃ * Real.cos t := fun t ↦
    ((((Real.hasDerivAt_cos t).const_mul c₂).add
      ((Real.hasDerivAt_sin t).const_mul c₃)).congr_deriv (by ring)).deriv
  rw [funext hy1]
  exact ((((Real.hasDerivAt_sin s).const_mul (-c₂)).add
    ((Real.hasDerivAt_cos s).const_mul c₃)).congr_deriv (by ring)).deriv

/-- `example10Curve c₁ c₂ c₃` has dual curvature $1 - \varepsilon \sin s$. -/
theorem dualCurvature_example10Curve (c₁ c₂ c₃ s : ℝ) :
    dualCurvature (example10Curve c₁ c₂ c₃) s =
      TrivSqZeroExt.inl 1 - TrivSqZeroExt.inr (Real.sin s) := by
  let x : ℝ → ℝ := fun t ↦ Real.cos t + c₁
  let y : ℝ → ℝ := fun t ↦ c₂ * Real.cos t + c₃ * Real.sin t
  have hx : ContDiffOn ℝ 1 x Set.univ := (Real.contDiff_cos.add contDiff_const).contDiffOn
  have hy : ContDiffOn ℝ 2 y Set.univ :=
    ((contDiff_const.mul Real.contDiff_cos).add
      (contDiff_const.mul Real.contDiff_sin)).contDiffOn
  have hτ_cd : ContDiffOn ℝ 1 (frenetTorsion unitCircle3) Set.univ :=
    (contDiffOn_const (c := (0 : ℝ))).congr fun u _ ↦ frenetTorsion_unitCircle3 u
  have hβ_cd : ContDiffOn ℝ 2 (dualPartCurve (example10Curve c₁ c₂ c₃)) Set.univ :=
    contDiffOn_dualPartCurve (contDiff_example10Curve c₁ c₂ c₃).contDiffOn
  have hode : ∀ u ∈ (Set.univ : Set ℝ),
      deriv (dualPartCurve (example10Curve c₁ c₂ c₃)) u =
        x u • principalNormal unitCircle3 u + y u • curveBinormal unitCircle3 u := fun u _ ↦ by
    simpa [realPartCurve_example10Curve_eq, x, y] using
      deriv_dualPartCurve_example10Curve_eq_normal_binormal c₁ c₂ c₃ u
  have hred := dualInvariants_of_normal_binormal_ode isOpen_univ
    contDiff_unitCircle3.contDiffOn (fun u _ ↦ norm_deriv_unitCircle3 u)
    (fun u _ ↦ by rw [frenetCurvature_unitCircle3]; exact zero_lt_one)
    hτ_cd hβ_cd hx hy hode (Set.mem_univ s)
  have hγ_eq : (fun u ↦ dualVec (unitCircle3 u) (dualPartCurve (example10Curve c₁ c₂ c₃) u)) =
      example10Curve c₁ c₂ c₃ := by
    funext u
    rw [← realPartCurve_example10Curve_eq c₁ c₂ c₃, dualVec_realPartCurve_dualPartCurve]
  rw [hγ_eq] at hred
  have hx' : deriv x s = -Real.sin s :=
    ((Real.hasDerivAt_cos s).add_const c₁).deriv
  rw [hred.1, frenetCurvature_unitCircle3, frenetTorsion_unitCircle3, hx']
  ext <;> simp

/-- `example10Curve c₁ c₂ c₃` has identically zero dual torsion on $\mathbb{R}$. -/
theorem dualTorsion_example10Curve (c₁ c₂ c₃ s : ℝ) :
    dualTorsion (example10Curve c₁ c₂ c₃) s = 0 := by
  have hκ_pos : ∀ u ∈ (Set.univ : Set ℝ),
      0 < frenetCurvature (realPartCurve (example10Curve c₁ c₂ c₃)) u := fun u _ ↦ by
    rw [realPartCurve_example10Curve_eq, frenetCurvature_unitCircle3]; exact zero_lt_one
  have hiff := (zero_dualTorsion_iff Real.isOpenInterval_univ (Set.mem_univ (0 : ℝ))
    (contDiff_example10Curve c₁ c₂ c₃).contDiffOn
    (isArcLengthDualCurveOn_example10Curve c₁ c₂ c₃) hκ_pos).mpr
  refine hiff ⟨?_, ?_⟩ s (Set.mem_univ s)
  · refine ⟨toLp 2 ![0, 0, 1], ?_, fun u _ ↦ ?_⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
    · rw [realPartCurve_example10Curve, realPartCurve_example10Curve, euclidean_inner_eq_sum,
        Fin.sum_univ_three]
      simp
  · dsimp only
    intro u _
    have hy_val : ∀ t, ⟪deriv (dualPartCurve (example10Curve c₁ c₂ c₃)) t,
          curveBinormal (realPartCurve (example10Curve c₁ c₂ c₃)) t⟫ =
        c₂ * Real.cos t + c₃ * Real.sin t := fun t ↦ by
      rw [deriv_dualPartCurve_example10Curve, realPartCurve_example10Curve_eq,
        curveBinormal_unitCircle3, euclidean_inner_eq_sum, Fin.sum_univ_three]
      simp
    rw [funext hy_val, hy_val u, realPartCurve_example10Curve_eq, frenetCurvature_unitCircle3,
      show frenetCurvature unitCircle3 = fun _ ↦ (1 : ℝ) from funext frenetCurvature_unitCircle3,
      deriv_const]
    have hy'' := example10_y_deriv2 c₂ c₃ u
    dsimp only at hy''
    linarith

/-- When $c_2 = c_3 = 0$, the dual part of `example10Curve c₁ 0 0` has vanishing third coordinate,
so it lies in the $xy$-coordinate plane. -/
theorem planar_dualPartCurve_example10Curve_of_zero (c₁ s : ℝ) :
    (dualPartCurve (example10Curve c₁ 0 0) s).ofLp 2 = 0 := by
  simp

/-- When $c_2 = c_3 = 0$, the dual part of `example10Curve c₁ 0 0` lies in an affine plane through
its basepoint orthogonal to the unit vector $(0, 0, 1)$. -/
theorem exists_planar_dualPartCurve_example10Curve_of_zero (c₁ s₀ : ℝ) :
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧
      ∀ s : ℝ, ⟪dualPartCurve (example10Curve c₁ 0 0) s -
        dualPartCurve (example10Curve c₁ 0 0) s₀, u⟫ = 0 := by
  refine ⟨toLp 2 ![0, 0, 1], ?_, fun s ↦ ?_⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  · rw [euclidean_inner_eq_sum, Fin.sum_univ_three]
    simp

/-- For $(c_1, c_2, c_3) = (0, 0, 1)$, the dual part $\beta$ of `example10Curve 0 0 1` is not
contained in any affine plane of $\mathbb{R}^3$, showing that vanishing dual torsion does not force
the dual part of a dual space curve to be planar. -/
theorem not_planar_dualPartCurve_example10Curve :
    ¬ ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧
      ∀ s : ℝ, ⟪dualPartCurve (example10Curve 0 0 1) s -
        dualPartCurve (example10Curve 0 0 1) 0, u⟫ = 0 := by
  rintro ⟨u, hu_norm, horth⟩
  have hpi := horth Real.pi
  have hmpi := horth (-Real.pi)
  have hpi2 := horth (Real.pi / 2)
  rw [dualPartCurve_example10Curve, dualPartCurve_example10Curve, euclidean_inner_eq_sum,
    Fin.sum_univ_three] at hpi hmpi hpi2
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi,
    Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two] at hpi hmpi hpi2
  have hu2 : u.ofLp 2 = 0 := by linarith
  have hpi_u0 : Real.pi * u.ofLp 0 = 0 := by linarith
  have hu0 : u.ofLp 0 = 0 := (mul_eq_zero.mp hpi_u0).resolve_left Real.pi_pos.ne'
  have hu1 : u.ofLp 1 = 0 := by linarith
  have hu_zero : u = 0 := by
    ext i
    fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
  rw [hu_zero, norm_zero] at hu_norm
  exact zero_ne_one hu_norm

/-- For the unit circle $\alpha(s) = (\cos s, \sin s, 0)$, the principal normal equals
$-(\cos s, \sin s, 0)$ for all $s \in \mathbb{R}$, whereas at $s = \pi / 2$ it differs from
$-(\cos s, -\sin s, 0)$. -/
theorem errata_example10_principalNormal_counterexample :
    let α : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ toLp 2 ![Real.cos s, Real.sin s, 0]
    (∀ s : ℝ, principalNormal α s = -(toLp 2 ![Real.cos s, Real.sin s, 0])) ∧
      principalNormal α (Real.pi / 2) ≠
        -(toLp 2 ![Real.cos (Real.pi / 2), -Real.sin (Real.pi / 2), 0]) := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · change principalNormal unitCircle3 s = _
    rw [principalNormal_unitCircle3]
    ext i; fin_cases i <;> simp
  · intro h
    change principalNormal unitCircle3 (Real.pi / 2) = _ at h
    rw [principalNormal_unitCircle3] at h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) h
    simp [Real.sin_pi_div_two] at h1
    linarith

end Papers.arxiv_2411_19494
