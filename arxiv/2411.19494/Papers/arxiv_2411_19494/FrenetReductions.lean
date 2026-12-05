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

public import Papers.arxiv_2411_19494.FrenetComponents

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Benchmark Dual Curves, Rigid-Motion Invariance, and Normal-Plane ODE Reduction

Formalizes the benchmark space-curve constructions and dilation scaling of Section 2 and the
normal-plane ODE reduction of Section 4 in Rafael López, *Differential geometry of curves in dual
space* (`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 292–334 and 490–517), together with
invariance of dual curvature and torsion under proper dual Euclidean rigid motions, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_19494.example3Curve`, `Papers.arxiv_2411_19494.tangentDualCurve`,
  `Papers.arxiv_2411_19494.helixAlpha`, `Papers.arxiv_2411_19494.helixAlpha_eq_unitSpeedHelix`,
  `Papers.arxiv_2411_19494.dilateDualCurve`.
- `Papers.arxiv_2411_19494.dualRigidMotion`,
  `Papers.arxiv_2411_19494.deriv_dualPart_eq_normal_binormal`,
  `Papers.arxiv_2411_19494.contDiffOn_normal_binormal_coords`,
  `Papers.arxiv_2411_19494.dualInvariants_of_normal_binormal_ode`.

## Source correspondence

- Section 2 (`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 292–333): `example3Curve`,
  `tangentDualCurve`, `helixAlpha`, `dilateDualCurve`, `dualCurvature_dilateDualCurve`,
  `dualTorsion_dilateDualCurve`.
- Section 4 (`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 490–517):
  `deriv_dualPart_eq_normal_binormal` (`\eqref{b3}`), `dualInvariants_of_normal_binormal_ode`
  (`\eqref{k2}`, `\eqref{k3}`).

## Formalization Notes

None.
-/

public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff DualNumber EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2411_19494

private lemma dualNumber_real_smul_inv_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (z : DualNumber ℝ) (w : DualSpace n) :
    (c • z)⁻¹ • (c • w) = z⁻¹ • w := by
  ext i
  · simp only [Pi.smul_apply, smul_eq_mul, Algebra.mul_smul_comm, TrivSqZeroExt.fst_smul,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv, _root_.mul_inv_rev]
    rw [mul_assoc, mul_left_comm, mul_inv_cancel_left₀ hc]
  · simp [smul_eq_mul]; field_simp [hc]

private lemma curveTangent_unitSpeed_eq {n : ℕ} {α : ℝ → EuclideanSpace ℝ (Fin n)} {s : ℝ}
    (hspd : ‖deriv α s‖ = 1) : curveTangent α s = deriv α s := by
  rw [curveTangent_def, hspd, inv_one, one_smul]

private lemma deriv2_eq_frenetCurvature_smul_principalNormal {n : ℕ}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} {s : ℝ} (hα : ContDiffAt ℝ 2 α s)
    (hunit : ∀ᶠ u in 𝓝 s, ‖deriv α u‖ = 1) :
    deriv (deriv α) s = frenetCurvature α s • principalNormal α s := by
  rw [frenetCurvature_of_unitSpeed hα hunit, principalNormal_def,
    curveNormalAccel_of_unitSpeed hα hunit]
  by_cases h0 : deriv (deriv α) s = 0
  · simp [h0]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]

private lemma differentiableAt_frenetCurvature_of_unitSpeed {n : ℕ}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hα : ContDiffOn ℝ 3 α I) (hspd : ∀ u ∈ I, ‖deriv α u‖ = 1) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature α s) :
    DifferentiableAt ℝ (frenetCurvature α) s := by
  have hα2 : ContDiffOn ℝ 2 α I := hα.of_le (by norm_num)
  have hd1 : ContDiffOn ℝ 2 (deriv α) I :=
    hα.deriv_of_isOpen hI (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hd2 : ContDiffOn ℝ 1 (deriv (deriv α)) I :=
    hd1.deriv_of_isOpen hI (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd2_diff : DifferentiableAt ℝ (deriv (deriv α)) s :=
    (hd2.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds hs)
  have hκ_ev : frenetCurvature α =ᶠ[𝓝 s] fun u ↦ ‖deriv (deriv α) u‖ := by
    filter_upwards [hI.mem_nhds hs] with u hu
    exact frenetCurvature_of_unitSpeed (hα2.contDiffAt (hI.mem_nhds hu))
      (Filter.eventually_of_mem (hI.mem_nhds hu) hspd)
  have hne : deriv (deriv α) s ≠ 0 := by
    rw [hκ_ev.self_of_nhds] at hκ; exact norm_pos_iff.mp hκ
  have hnorm_diff : DifferentiableAt ℝ (fun u ↦ ‖deriv (deriv α) u‖) s := by
    have hsq := hd2_diff.hasDerivAt.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
    rw [show (fun u ↦ √(‖deriv (deriv α) u‖ ^ 2)) = fun u ↦ ‖deriv (deriv α) u‖ from
      funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)] at hsq
    exact hsq.differentiableAt
  exact hnorm_diff.congr_of_eventuallyEq hκ_ev

private lemma hasDerivAt_deriv2_unitSpeed {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hα : ContDiffOn ℝ 3 α I) (hspd : ∀ u ∈ I, ‖deriv α u‖ = 1) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature α s) :
    HasDerivAt (deriv (deriv α))
      (frenetCurvature α s • deriv (principalNormal α) s +
        deriv (frenetCurvature α) s • principalNormal α s) s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hκ_diff := differentiableAt_frenetCurvature_of_unitSpeed hI hα hspd hs hκ
  have hN_has : HasDerivAt (principalNormal α)
      (-(frenetCurvature α s) • curveTangent α s + frenetTorsion α s • curveBinormal α s) s := by
    simpa [hspd s hs] using hasDerivAt_principalNormal (hα.contDiffAt (hI.mem_nhds hs)) hreg hacc
  have hd2_ev : deriv (deriv α) =ᶠ[𝓝 s] fun u ↦ frenetCurvature α u • principalNormal α u := by
    filter_upwards [hI.mem_nhds hs] with u hu
    exact deriv2_eq_frenetCurvature_smul_principalNormal
      ((hα.of_le (by norm_num)).contDiffAt (hI.mem_nhds hu))
      (Filter.eventually_of_mem (hI.mem_nhds hu) hspd)
  rw [hN_has.deriv]
  exact (hκ_diff.hasDerivAt.smul hN_has).congr_of_eventuallyEq hd2_ev

/-! ### 5. Benchmark Examples & Dilation Scaling -/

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

/-- Benchmark normalized dual curve $\gamma(s) = (\cos s, \sin s, 0) + \varepsilon (0, 0, s)$. -/
noncomputable def example3Curve (s : ℝ) : DualSpace 3 :=
  dualVec (toLp 2 ![Real.cos s, Real.sin s, 0]) (toLp 2 ![0, 0, s])

lemma example3Curve_def (s : ℝ) :
    example3Curve s = dualVec (toLp 2 ![Real.cos s, Real.sin s, 0]) (toLp 2 ![0, 0, s]) := by rfl

theorem contDiff_example3Curve : ContDiff ℝ ∞ example3Curve := by
  rw [funext example3Curve_def, contDiff_dualVec_iff]
  exact ⟨contDiff_vec3 Real.contDiff_cos Real.contDiff_sin contDiff_const,
    contDiff_vec3 contDiff_const contDiff_const contDiff_id⟩

private lemma deriv_realPartCurve_example3Curve (s : ℝ) :
    deriv (realPartCurve example3Curve) s = toLp 2 ![-Real.sin s, Real.cos s, 0] := by
  rw [show realPartCurve example3Curve = fun t ↦ toLp 2 ![Real.cos t, Real.sin t, 0] from
    funext fun t ↦ by rw [realPartCurve_def, example3Curve_def, realPartVec_dualVec]]
  exact (hasDerivAt_vec3 (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s)
    (hasDerivAt_const s 0)).deriv

private lemma deriv_dualPartCurve_example3Curve (s : ℝ) :
    deriv (dualPartCurve example3Curve) s = toLp 2 ![0, 0, 1] := by
  rw [show dualPartCurve example3Curve = fun t ↦ toLp 2 ![0, 0, t] from
    funext fun t ↦ by rw [dualPartCurve_def, example3Curve_def, dualPartVec_dualVec]]
  exact (hasDerivAt_vec3 (hasDerivAt_const s 0) (hasDerivAt_const s 0) (hasDerivAt_id s)).deriv

private lemma deriv2_realPartCurve_example3Curve (s : ℝ) :
    deriv (deriv (realPartCurve example3Curve)) s = toLp 2 ![-Real.cos s, -Real.sin s, 0] := by
  rw [funext deriv_realPartCurve_example3Curve]
  exact (hasDerivAt_vec3 (Real.hasDerivAt_sin s).neg (Real.hasDerivAt_cos s)
    (hasDerivAt_const s 0)).deriv

theorem isNormalizedDualCurveOn_example3Curve :
    IsNormalizedDualCurveOn example3Curve Set.univ := by
  rw [isNormalizedDualCurveOn_iff, isArcLengthDualCurveOn_iff isOpen_univ]
  refine ⟨⟨contDiff_example3Curve.contDiffOn.of_le (by simp), fun s _ ↦ ⟨?_, ?_⟩⟩, fun s _ ↦ ?_⟩
  · rw [deriv_realPartCurve_example3Curve]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  · rw [deriv_realPartCurve_example3Curve, deriv_dualPartCurve_example3Curve,
      euclidean_inner_eq_sum, Fin.sum_univ_three]
    simp
  · rw [deriv_dualPartCurve_example3Curve]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

theorem dualTangent_example3Curve (s : ℝ) :
    dualTangent example3Curve s =
      dualVec (toLp 2 ![-Real.sin s, Real.cos s, 0]) (toLp 2 ![0, 0, 1]) := by
  rw [dualTangent_eq_dualVec (contDiff_example3Curve.differentiable (by simp)).differentiableAt,
    deriv_realPartCurve_example3Curve, deriv_dualPartCurve_example3Curve]

theorem dualCurvature_example3Curve (s : ℝ) : dualCurvature example3Curve s = 1 := by
  have hd2_dual : deriv (deriv (dualPartCurve example3Curve)) s = 0 := by
    rw [funext deriv_dualPartCurve_example3Curve, deriv_const]
  rw [dualCurvature_def, deriv2_eq_dualVec isOpen_univ
      (contDiff_example3Curve.contDiffOn.of_le (by simp)) (Set.mem_univ s),
    deriv2_realPartCurve_example3Curve, hd2_dual, dualNorm_dualVec]
  have hnorm : ‖(toLp 2 ![-Real.cos s, -Real.sin s, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  ext <;> simp [hnorm]

theorem dualNormal_example3Curve (s : ℝ) :
    dualNormal example3Curve s = dualVec (toLp 2 ![-Real.cos s, -Real.sin s, 0]) 0 := by
  have hd2_dual : deriv (deriv (dualPartCurve example3Curve)) s = 0 := by
    rw [funext deriv_dualPartCurve_example3Curve, deriv_const]
  rw [dualNormal_def, dualCurvature_example3Curve, TrivSqZeroExt.inv_one, one_smul,
    deriv2_eq_dualVec isOpen_univ (contDiff_example3Curve.contDiffOn.of_le (by simp))
      (Set.mem_univ s), deriv2_realPartCurve_example3Curve, hd2_dual]

theorem dualBinormal_example3Curve (s : ℝ) :
    dualBinormal example3Curve s =
      dualVec (toLp 2 ![0, 0, 1]) (toLp 2 ![Real.sin s, -Real.cos s, 0]) := by
  rw [dualBinormal_def, dualTangent_example3Curve, dualNormal_example3Curve, crossProduct_dualVec,
    cross3_zero_right, zero_add]
  congr 1
  · ext i; fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    nlinarith [Real.sin_sq_add_cos_sq s]
  · ext i; fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]

theorem dualTorsion_example3Curve (s : ℝ) : dualTorsion example3Curve s = DualNumber.eps := by
  have hN' : deriv (dualNormal example3Curve) s =
      dualVec (toLp 2 ![Real.sin s, -Real.cos s, 0]) 0 := by
    rw [funext dualNormal_example3Curve]
    have ha : HasDerivAt (fun t ↦ (toLp 2 ![-Real.cos t, -Real.sin t, 0] :
        EuclideanSpace ℝ (Fin 3))) (toLp 2 ![Real.sin s, -Real.cos s, 0]) s := by
      simpa using hasDerivAt_vec3 (Real.hasDerivAt_cos s).neg (Real.hasDerivAt_sin s).neg
        (hasDerivAt_const s 0)
    exact (hasDerivAt_dualVec_iff.mpr ⟨ha, hasDerivAt_const s 0⟩).deriv
  rw [dualTorsion_def, hN', dualBinormal_example3Curve, dualInner_dualVec]
  ext
  · simp [euclidean_inner_eq_sum, Fin.sum_univ_three]
  · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      DualNumber.snd_eps, euclidean_inner_eq_sum, Fin.sum_univ_three]
    change Real.sin s * Real.sin s + -Real.cos s * -Real.cos s + 0 * 0 + (0 * 0 + 0 * 0 + 0 * 1) = 1
    nlinarith [Real.sin_sq_add_cos_sq s]

/-- Dual curve $\gamma(s) = \alpha(s) + \varepsilon \alpha'(s)$ built from a space curve. -/
noncomputable def tangentDualCurve (α : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : DualSpace 3 :=
  dualVec (α s) (deriv α s)

lemma tangentDualCurve_def (α : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    tangentDualCurve α s = dualVec (α s) (deriv α s) := by rfl

@[simp] theorem realPartCurve_tangentDualCurve (α : ℝ → EuclideanSpace ℝ (Fin 3)) :
    realPartCurve (tangentDualCurve α) = α := by
  funext u; rw [realPartCurve_def, tangentDualCurve_def, realPartVec_dualVec]

@[simp] theorem dualPartCurve_tangentDualCurve (α : ℝ → EuclideanSpace ℝ (Fin 3)) :
    dualPartCurve (tangentDualCurve α) = deriv α := by
  funext u; rw [dualPartCurve_def, tangentDualCurve_def, dualPartVec_dualVec]

theorem contDiffOn_tangentDualCurve {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hI : IsOpen I) {m : ℕ} (hα : ContDiffOn ℝ (m + 1 : ℕ) α I) :
    ContDiffOn ℝ m (tangentDualCurve α) I := by
  rw [show tangentDualCurve α = fun s ↦ dualVec (α s) (deriv α s) from
    funext (tangentDualCurve_def α), contDiffOn_dualVec_iff]
  exact ⟨hα.of_le (by exact_mod_cast Nat.le_add_right m 1), hα.deriv_of_isOpen hI le_rfl⟩

theorem isArcLengthDualCurveOn_tangentDualCurve {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hI : IsOpen I) (hα : ContDiffOn ℝ 2 α I) (hspd : ∀ u ∈ I, ‖deriv α u‖ = 1) :
    IsArcLengthDualCurveOn (tangentDualCurve α) I := by
  rw [isArcLengthDualCurveOn_iff hI, realPartCurve_tangentDualCurve, dualPartCurve_tangentDualCurve]
  refine ⟨contDiffOn_tangentDualCurve hI (by simpa using hα), fun s hs ↦ ⟨hspd s hs, ?_⟩⟩
  rw [real_inner_comm]
  exact inner_deriv_deriv_of_unitSpeed (hα.contDiffAt (hI.mem_nhds hs))
    (Filter.eventually_of_mem (hI.mem_nhds hs) hspd)

private lemma differentiableAt_frenetTorsion_of_unitSpeed
    {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hα : ContDiffOn ℝ 4 α I) (hspd : ∀ u ∈ I, ‖deriv α u‖ = 1) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature α s) :
    DifferentiableAt ℝ (frenetTorsion α) s := by
  have hα3 : ContDiffOn ℝ 3 α I := hα.of_le (by norm_num)
  have hα2 : ContDiffOn ℝ 2 α I := hα.of_le (by norm_num)
  have hd1_on : ContDiffOn ℝ 3 (deriv α) I :=
    hα.deriv_of_isOpen hI (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)
  have hd2_on : ContDiffOn ℝ 2 (deriv (deriv α)) I :=
    hd1_on.deriv_of_isOpen hI (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hd3_on : ContDiffOn ℝ 1 (deriv (deriv (deriv α))) I :=
    hd2_on.deriv_of_isOpen hI (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd1_diff : DifferentiableAt ℝ (deriv α) s :=
    (hd1_on.differentiableOn (by norm_num)).differentiableAt (hI.mem_nhds hs)
  have hd2_diff : DifferentiableAt ℝ (deriv (deriv α)) s :=
    (hd2_on.differentiableOn (by norm_num)).differentiableAt (hI.mem_nhds hs)
  have hd3_diff : DifferentiableAt ℝ (deriv (deriv (deriv α))) s :=
    (hd3_on.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds hs)
  let W : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦ cross3 (deriv α u) (deriv (deriv α) u)
  have hW_has := hasDerivAt_cross3 hd1_diff.hasDerivAt hd2_diff.hasDerivAt
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hW_ne : W s ≠ 0 := by
    simpa [W, cross3_def] using (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  have hd2_ne : deriv (deriv α) s ≠ 0 := by
    have hκ_eq := frenetCurvature_of_unitSpeed (hα2.contDiffAt (hI.mem_nhds hs))
      (Filter.eventually_of_mem (hI.mem_nhds hs) hspd)
    rw [hκ_eq] at hκ; exact norm_pos_iff.mp hκ
  have hτ_ev : frenetTorsion α =ᶠ[𝓝 s]
      fun u ↦ ⟪W u, deriv (deriv (deriv α)) u⟫ / ‖W u‖ ^ 2 := by
    filter_upwards [hI.mem_nhds hs, hd2_diff.continuousAt.eventually_ne hd2_ne] with u huI hu2
    have hκu : 0 < frenetCurvature α u := by
      rw [frenetCurvature_of_unitSpeed (hα2.contDiffAt (hI.mem_nhds huI))
        (Filter.eventually_of_mem (hI.mem_nhds huI) hspd)]
      exact norm_pos_iff.mpr hu2
    obtain ⟨hregu, haccu⟩ := frenetCurvature_pos_iff.mp hκu
    simpa [W, cross3_def] using
      frenetTorsion_eq_inner_crossProduct_div (hα3.contDiffAt (hI.mem_nhds huI)) hregu haccu
  exact ((hW_has.differentiableAt.inner ℝ hd3_diff).div
    hW_has.differentiableAt.hasDerivAt.norm_sq.differentiableAt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hW_ne))).congr_of_eventuallyEq hτ_ev

theorem dualTangent_tangentDualCurve {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hα : ContDiffOn ℝ 2 α I) (hspd : ∀ u ∈ I, ‖deriv α u‖ = 1) (hs : s ∈ I) :
    dualTangent (tangentDualCurve α) s =
      dualVec (curveTangent α s) (deriv (curveTangent α) s) := by
  have hγ_diff : DifferentiableAt ℝ (tangentDualCurve α) s :=
    ((contDiffOn_tangentDualCurve hI (m := 1) (by simpa using hα)).differentiableOn
      one_ne_zero).differentiableAt (hI.mem_nhds hs)
  have hT_ev : curveTangent α =ᶠ[𝓝 s] deriv α := by
    filter_upwards [hI.mem_nhds hs] with u hu; exact curveTangent_unitSpeed_eq (hspd u hu)
  rw [dualTangent_eq_dualVec hγ_diff, realPartCurve_tangentDualCurve,
    dualPartCurve_tangentDualCurve, curveTangent_unitSpeed_eq (hspd s hs), hT_ev.deriv_eq]

private lemma inner_deriv3_principalNormal_unitSpeed {α : ℝ → EuclideanSpace ℝ (Fin 3)}
    {I : Set ℝ} {s : ℝ} (hI : IsOpen I) (hα : ContDiffOn ℝ 3 α I)
    (hspd : ∀ u ∈ I, ‖deriv α u‖ = 1) (hs : s ∈ I) (hκ : 0 < frenetCurvature α s) :
    ⟪deriv (deriv (deriv α)) s, principalNormal α s⟫ = deriv (frenetCurvature α) s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hN_deriv : deriv (principalNormal α) s =
      -(frenetCurvature α s) • curveTangent α s + frenetTorsion α s • curveBinormal α s := by
    rw [deriv_principalNormal (hα.contDiffAt (hI.mem_nhds hs)) hreg hacc, hspd s hs,
      one_mul, one_mul, neg_smul]
  rw [(hasDerivAt_deriv2_unitSpeed hI hα hspd hs hκ).deriv, hN_deriv]
  simp only [inner_add_left, real_inner_smul_left, hf.inner_t_n, hf.inner_n_n, hf.inner_b_n]; ring

theorem dualCurvature_tangentDualCurve {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hα : ContDiffOn ℝ 3 α I) (hspd : ∀ u ∈ I, ‖deriv α u‖ = 1) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature α s) :
    dualCurvature (tangentDualCurve α) s =
      TrivSqZeroExt.inl (frenetCurvature α s) +
        TrivSqZeroExt.inr (deriv (frenetCurvature α) s) := by
  have harc := isArcLengthDualCurveOn_tangentDualCurve hI (hα.of_le (by norm_num)) hspd
  have hγ2 := contDiffOn_tangentDualCurve hI (m := 2) (by simpa using hα)
  rw [dualCurvature_eq_frenet hI hγ2 harc hs (by simpa using hκ),
    realPartCurve_tangentDualCurve,
    dualPartCurve_tangentDualCurve, inner_deriv3_principalNormal_unitSpeed hI hα hspd hs hκ]

theorem dualNormal_tangentDualCurve {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hα : ContDiffOn ℝ 3 α I) (hspd : ∀ u ∈ I, ‖deriv α u‖ = 1) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature α s) :
    dualNormal (tangentDualCurve α) s =
      dualVec (principalNormal α s) (deriv (principalNormal α) s) := by
  have harc := isArcLengthDualCurveOn_tangentDualCurve hI (hα.of_le (by norm_num)) hspd
  have hγ2 := contDiffOn_tangentDualCurve hI (m := 2) (by simpa using hα)
  have hd3_has := hasDerivAt_deriv2_unitSpeed hI hα hspd hs hκ
  rw [dualNormal_eq_frenet hI hγ2 harc hs (by simpa using hκ), realPartCurve_tangentDualCurve,
    dualPartCurve_tangentDualCurve, inner_deriv3_principalNormal_unitSpeed hI hα hspd hs hκ,
    hd3_has.deriv, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]

theorem dualBinormal_tangentDualCurve {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hα : ContDiffOn ℝ 3 α I) (hspd : ∀ u ∈ I, ‖deriv α u‖ = 1) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature α s) :
    dualBinormal (tangentDualCurve α) s =
      dualVec (curveBinormal α s) (deriv (curveBinormal α) s) := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hT_diff := (hasDerivAt_curveTangent
    ((hα.of_le (by norm_num)).contDiffAt (hI.mem_nhds hs)) hreg).differentiableAt
  have hN_diff := (hasDerivAt_principalNormal (hα.contDiffAt (hI.mem_nhds hs))
    hreg hacc).differentiableAt
  rw [dualBinormal_def, dualTangent_tangentDualCurve hI (hα.of_le (by norm_num)) hspd hs,
    dualNormal_tangentDualCurve hI hα hspd hs hκ, crossProduct_dualVec, ← curveBinormal_eq_cross3,
    show curveBinormal α = fun u ↦ cross3 (curveTangent α u) (principalNormal α u) from
      funext (curveBinormal_eq_cross3 α), deriv_cross3 hT_diff hN_diff, add_comm]

theorem dualTorsion_tangentDualCurve {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hα : ContDiffOn ℝ 4 α I) (hspd : ∀ u ∈ I, ‖deriv α u‖ = 1) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature α s) :
    dualTorsion (tangentDualCurve α) s =
      TrivSqZeroExt.inl (frenetTorsion α s) + TrivSqZeroExt.inr (deriv (frenetTorsion α) s) := by
  have hα3 : ContDiffOn ℝ 3 α I := hα.of_le (by norm_num)
  have hα2 : ContDiffOn ℝ 2 α I := hα.of_le (by norm_num)
  have hd1 : ContDiffOn ℝ 2 (deriv α) I :=
    hα3.deriv_of_isOpen hI (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hd2_cont : ContinuousAt (deriv (deriv α)) s :=
    (hd1.deriv_of_isOpen hI (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn.continuousAt
      (hI.mem_nhds hs)
  have hd2_ne : deriv (deriv α) s ≠ 0 := by
    have hκ_eq := frenetCurvature_of_unitSpeed (hα2.contDiffAt (hI.mem_nhds hs))
      (Filter.eventually_of_mem (hI.mem_nhds hs) hspd)
    rw [hκ_eq] at hκ; exact norm_pos_iff.mp hκ
  have hnhds_κ : ∀ᶠ u in 𝓝 s, u ∈ I ∧ 0 < frenetCurvature α u := by
    filter_upwards [hI.mem_nhds hs, hd2_cont.eventually_ne hd2_ne] with u huI hu2
    refine ⟨huI, ?_⟩
    rw [frenetCurvature_of_unitSpeed (hα2.contDiffAt (hI.mem_nhds huI))
      (Filter.eventually_of_mem (hI.mem_nhds huI) hspd)]
    exact norm_pos_iff.mpr hu2
  have hN'_ev : deriv (principalNormal α) =ᶠ[𝓝 s]
      -(frenetCurvature α • curveTangent α) + frenetTorsion α • curveBinormal α := by
    filter_upwards [hnhds_κ] with u ⟨huI, huκ⟩
    obtain ⟨hregu, haccu⟩ := frenetCurvature_pos_iff.mp huκ
    change deriv (principalNormal α) u =
      -(frenetCurvature α u • curveTangent α u) + frenetTorsion α u • curveBinormal α u
    rw [deriv_principalNormal (hα3.contDiffAt (hI.mem_nhds huI)) hregu haccu, hspd u huI,
      one_mul, one_mul, neg_smul]
  have hκ_diff := differentiableAt_frenetCurvature_of_unitSpeed hI hα3 hspd hs hκ
  have hτ_diff := differentiableAt_frenetTorsion_of_unitSpeed hI hα hspd hs hκ
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hT_has : HasDerivAt (curveTangent α) (frenetCurvature α s • principalNormal α s) s := by
    simpa [hspd s hs] using hasDerivAt_curveTangent (hα2.contDiffAt (hI.mem_nhds hs)) hreg
  have hB_has : HasDerivAt (curveBinormal α) (-(frenetTorsion α s) • principalNormal α s) s := by
    simpa [hspd s hs] using hasDerivAt_curveBinormal (hα3.contDiffAt (hI.mem_nhds hs)) hreg hacc
  have hN_has : HasDerivAt (principalNormal α)
      (-(frenetCurvature α s) • curveTangent α s + frenetTorsion α s • curveBinormal α s) s := by
    simpa [hspd s hs] using hasDerivAt_principalNormal (hα3.contDiffAt (hI.mem_nhds hs)) hreg hacc
  have hN''_has : HasDerivAt (deriv (principalNormal α))
      (-(frenetCurvature α s • deriv (curveTangent α) s +
          deriv (frenetCurvature α) s • curveTangent α s) +
        (frenetTorsion α s • deriv (curveBinormal α) s +
          deriv (frenetTorsion α) s • curveBinormal α s)) s := by
    rw [hT_has.deriv, hB_has.deriv]
    exact (((hκ_diff.hasDerivAt.smul hT_has).neg).add
      (hτ_diff.hasDerivAt.smul hB_has)).congr_of_eventuallyEq hN'_ev
  have hdN_has : HasDerivAt (dualNormal (tangentDualCurve α))
      (dualVec (deriv (principalNormal α) s) (deriv (deriv (principalNormal α)) s)) s := by
    have hd := hasDerivAt_dualVec_iff.mpr ⟨hN_has.differentiableAt.hasDerivAt, hN''_has⟩
    rw [← hN''_has.deriv] at hd
    exact hd.congr_of_eventuallyEq <| by
      filter_upwards [hnhds_κ] with u ⟨huI, huκ⟩
      exact dualNormal_tangentDualCurve hI hα3 hspd huI huκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  rw [dualTorsion_def, hdN_has.deriv, dualBinormal_tangentDualCurve hI hα3 hspd hs hκ,
    dualInner_dualVec]
  have hfst : ⟪deriv (principalNormal α) s, curveBinormal α s⟫ = frenetTorsion α s := by
    rw [hN_has.deriv]; simp only [inner_add_left, real_inner_smul_left, hf.inner_t_b, hf.inner_b_b]
    ring
  have hsnd1 : ⟪deriv (principalNormal α) s, deriv (curveBinormal α) s⟫ = 0 := by
    rw [hN_has.deriv, hB_has.deriv]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
      hf.inner_t_n, hf.inner_b_n]; ring
  have hsnd2 : ⟪deriv (deriv (principalNormal α)) s, curveBinormal α s⟫ =
      deriv (frenetTorsion α) s := by
    rw [hN''_has.deriv, hT_has.deriv, hB_has.deriv]
    simp only [inner_add_left, inner_neg_left, real_inner_smul_left,
      hf.inner_n_b, hf.inner_t_b, hf.inner_b_b]; ring
  rw [hfst, hsnd1, hsnd2, zero_add]

/-- Benchmark circular helix $\alpha(s) = (r\cos(s/m), r\sin(s/m), hs/m)$. -/
noncomputable def helixAlpha (r h s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2
    ![r * Real.cos (s / √(r ^ 2 + h ^ 2)), r * Real.sin (s / √(r ^ 2 + h ^ 2)),
      h * s / √(r ^ 2 + h ^ 2)]

lemma helixAlpha_def (r h s : ℝ) :
    helixAlpha r h s =
      toLp 2
        ![r * Real.cos (s / √(r ^ 2 + h ^ 2)), r * Real.sin (s / √(r ^ 2 + h ^ 2)),
          h * s / √(r ^ 2 + h ^ 2)] := by rfl

theorem helixAlpha_eq_unitSpeedHelix {r : ℝ} (hr : 0 < r) (h s : ℝ) :
    helixAlpha r h s = unitSpeedHelix (r / (r ^ 2 + h ^ 2)) (h / (r ^ 2 + h ^ 2)) s := by
  let d : ℝ := r ^ 2 + h ^ 2
  have hd : 0 < d := by positivity
  let κ : ℝ := r / d
  let τ : ℝ := h / d
  have hkt : κ ^ 2 + τ ^ 2 = d⁻¹ := by dsimp [κ, τ]; field_simp [hd.ne']; ring
  have hsqrt : √(κ ^ 2 + τ ^ 2) = (√d)⁻¹ := by rw [hkt, Real.sqrt_inv]
  have hκ_ratio : κ / (κ ^ 2 + τ ^ 2) = r := by rw [hkt]; dsimp [κ]; field_simp [hd.ne']
  have hτ_ratio : τ / (κ ^ 2 + τ ^ 2) = h := by rw [hkt]; dsimp [τ]; field_simp [hd.ne']
  ext i
  fin_cases i
  · change (helixAlpha r h s).ofLp 0 = (unitSpeedHelix κ τ s).ofLp 0
    rw [helixAlpha_def, unitSpeedHelix_apply_zero, hκ_ratio, hsqrt, div_eq_mul_inv]; rfl
  · change (helixAlpha r h s).ofLp 1 = (unitSpeedHelix κ τ s).ofLp 1
    rw [helixAlpha_def, unitSpeedHelix_apply_one, hκ_ratio, hsqrt, div_eq_mul_inv]; rfl
  · change (helixAlpha r h s).ofLp 2 = (unitSpeedHelix κ τ s).ofLp 2
    rw [helixAlpha_def, unitSpeedHelix_apply_two, hτ_ratio, hsqrt, div_eq_mul_inv]
    dsimp [d]; ring

private lemma helixAlpha_fun_eq {r : ℝ} (hr : 0 < r) (h : ℝ) :
    helixAlpha r h = unitSpeedHelix (r / (r ^ 2 + h ^ 2)) (h / (r ^ 2 + h ^ 2)) :=
  funext (helixAlpha_eq_unitSpeedHelix hr h)

theorem contDiff_helixAlpha {r : ℝ} (hr : 0 < r) (h : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (helixAlpha r h) := by
  rw [helixAlpha_fun_eq hr h]; exact contDiff_unitSpeedHelix _ _

theorem norm_deriv_helixAlpha {r : ℝ} (hr : 0 < r) (h s : ℝ) : ‖deriv (helixAlpha r h) s‖ = 1 := by
  rw [helixAlpha_fun_eq hr h]; exact norm_deriv_unitSpeedHelix (by positivity) s

theorem frenetCurvature_helixAlpha {r : ℝ} (hr : 0 < r) (h s : ℝ) :
    frenetCurvature (helixAlpha r h) s = r / (r ^ 2 + h ^ 2) := by
  rw [helixAlpha_fun_eq hr h]; exact frenetCurvature_unitSpeedHelix (div_pos hr (by positivity)) _ s

theorem frenetTorsion_helixAlpha {r : ℝ} (hr : 0 < r) (h s : ℝ) :
    frenetTorsion (helixAlpha r h) s = h / (r ^ 2 + h ^ 2) := by
  rw [helixAlpha_fun_eq hr h]; exact frenetTorsion_unitSpeedHelix (div_pos hr (by positivity)) _ s

theorem isArcLengthDualCurveOn_tangentDualCurve_helixAlpha {r : ℝ} (hr : 0 < r) (h : ℝ) :
    IsArcLengthDualCurveOn (tangentDualCurve (helixAlpha r h)) Set.univ :=
  isArcLengthDualCurveOn_tangentDualCurve isOpen_univ (contDiff_helixAlpha hr h).contDiffOn
    fun s _ ↦ norm_deriv_helixAlpha hr h s

theorem dualCurvature_tangentDualCurve_helixAlpha {r : ℝ} (hr : 0 < r) (h s : ℝ) :
    dualCurvature (tangentDualCurve (helixAlpha r h)) s =
      TrivSqZeroExt.inl (r / (r ^ 2 + h ^ 2)) := by
  have hκ_pos : 0 < frenetCurvature (helixAlpha r h) s := by
    rw [frenetCurvature_helixAlpha hr]; positivity
  rw [dualCurvature_tangentDualCurve isOpen_univ (contDiff_helixAlpha hr h).contDiffOn
      (fun u _ ↦ norm_deriv_helixAlpha hr h u) (Set.mem_univ s) hκ_pos,
    frenetCurvature_helixAlpha hr,
    show frenetCurvature (helixAlpha r h) = fun _ ↦ r / (r ^ 2 + h ^ 2) from
      funext (frenetCurvature_helixAlpha hr h), deriv_const, TrivSqZeroExt.inr_zero, add_zero]

theorem dualTorsion_tangentDualCurve_helixAlpha {r : ℝ} (hr : 0 < r) (h s : ℝ) :
    dualTorsion (tangentDualCurve (helixAlpha r h)) s =
      TrivSqZeroExt.inl (h / (r ^ 2 + h ^ 2)) := by
  have hκ_pos : 0 < frenetCurvature (helixAlpha r h) s := by
    rw [frenetCurvature_helixAlpha hr]; positivity
  rw [dualTorsion_tangentDualCurve isOpen_univ (contDiff_helixAlpha hr h).contDiffOn
      (fun u _ ↦ norm_deriv_helixAlpha hr h u) (Set.mem_univ s) hκ_pos,
    frenetTorsion_helixAlpha hr,
    show frenetTorsion (helixAlpha r h) = fun _ ↦ h / (r ^ 2 + h ^ 2) from
      funext (frenetTorsion_helixAlpha hr h), deriv_const, TrivSqZeroExt.inr_zero, add_zero]

/-- Homothety dilation $\tilde{\gamma}(s) = \lambda \gamma(s / \lambda)$ of a dual curve. -/
noncomputable def dilateDualCurve {n : ℕ} (lam : ℝ) (γ : ℝ → DualSpace n) (s : ℝ) : DualSpace n :=
  lam • γ (s / lam)

lemma dilateDualCurve_def {n : ℕ} (lam : ℝ) (γ : ℝ → DualSpace n) (s : ℝ) :
    dilateDualCurve lam γ s = lam • γ (s / lam) := by rfl

private lemma deriv_comp_div_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {lam : ℝ} (hlam : lam ≠ 0) (s : ℝ) :
    deriv (fun u ↦ f (u / lam)) s = lam⁻¹ • deriv f (s / lam) := by
  by_cases hf : DifferentiableAt ℝ f (s / lam)
  · have hcomp : HasDerivAt (f ∘ fun u ↦ u / lam) (lam⁻¹ • deriv f (s / lam)) s := by
      have hd := hf.hasDerivAt.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).div_const lam)
      simpa using hd
    simpa [Function.comp_def] using hcomp.deriv
  · let g : ℝ → E := fun u ↦ f (u / lam)
    have hnot : ¬ DifferentiableAt ℝ g s := by
      intro hg
      have hg' : DifferentiableAt ℝ g (lam * (s / lam)) := by rwa [mul_div_cancel₀ s hlam]
      have hgc := hg'.comp (s / lam) (differentiableAt_id.const_mul lam)
      have heq : (g ∘ fun x ↦ lam * x) = f := funext fun x ↦ by
        simp [g, mul_div_cancel_left₀ x hlam]
      rw [heq] at hgc; exact hf hgc
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnot, smul_zero]

private lemma deriv_const_smul_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) (f : ℝ → E) (s : ℝ) :
    deriv (fun u ↦ c • f u) s = c • deriv f s := by
  by_cases hf : DifferentiableAt ℝ f s
  · exact (hf.hasDerivAt.const_smul c).deriv
  · have hnot : ¬ DifferentiableAt ℝ (fun u ↦ c • f u) s := by
      intro hg
      have heq : f = fun u ↦ c⁻¹ • (c • f u) :=
        funext fun u ↦ by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      apply hf; rw [heq]; exact hg.const_smul c⁻¹
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnot, smul_zero]

private lemma deriv_dilateDualCurve {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) (γ : ℝ → DualSpace n)
    (s : ℝ) : deriv (dilateDualCurve lam γ) s = deriv γ (s / lam) := by
  rw [show dilateDualCurve lam γ = fun u ↦ lam • γ (u / lam) from
      funext (dilateDualCurve_def lam γ), deriv_const_smul_of_ne_zero lam hlam,
    deriv_comp_div_const γ hlam, smul_smul, mul_inv_cancel₀ hlam, one_smul]

private lemma deriv2_dilateDualCurve {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) (γ : ℝ → DualSpace n)
    (s : ℝ) : deriv (deriv (dilateDualCurve lam γ)) s = lam⁻¹ • deriv (deriv γ) (s / lam) := by
  rw [show deriv (dilateDualCurve lam γ) = fun u ↦ deriv γ (u / lam) from
    funext (deriv_dilateDualCurve hlam γ), deriv_comp_div_const (deriv γ) hlam]

private lemma dualNorm_real_smul {n : ℕ} {c : ℝ} (hc : 0 < c) (w : DualSpace n) :
    dualNorm (c • w) = c • dualNorm w := by
  rw [dualNorm_def, dualNorm_def, realPartVec_real_smul, dualPartVec_real_smul, norm_smul,
    Real.norm_of_nonneg hc.le, real_inner_smul_left, real_inner_smul_right]
  ext
  · simp [smul_eq_mul]
  · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      TrivSqZeroExt.snd_smul, smul_eq_mul]
    field_simp [hc.ne']

theorem contDiffOn_dilateDualCurve {n : ℕ} {k : WithTop ℕ∞} {lam : ℝ}
    (γ : ℝ → DualSpace n) {I : Set ℝ} (hγ : ContDiffOn ℝ k γ I) :
    ContDiffOn ℝ k (dilateDualCurve lam γ) ((fun s ↦ s / lam) ⁻¹' I) := by
  rw [show dilateDualCurve lam γ =
      fun s ↦ (lam • ContinuousLinearMap.id ℝ (DualSpace n)) (γ (s / lam)) from
    funext fun s ↦ by simp [dilateDualCurve_def]]
  have hdiv : ContDiffOn ℝ k (fun s : ℝ ↦ s / lam) ((fun s ↦ s / lam) ⁻¹' I) :=
    contDiffOn_id.div_const lam
  exact (lam • ContinuousLinearMap.id ℝ (DualSpace n)).contDiff.comp_contDiffOn
    (hγ.comp hdiv fun _ hs ↦ hs)

theorem isArcLengthDualCurveOn_dilateDualCurve {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {γ : ℝ → DualSpace n} {I : Set ℝ} (harc : IsArcLengthDualCurveOn γ I) :
    IsArcLengthDualCurveOn (dilateDualCurve lam γ) ((fun s ↦ s / lam) ⁻¹' I) := by
  have harc' := isArcLengthDualCurveOn_def_iff.mp harc
  rw [isArcLengthDualCurveOn_def_iff]
  refine ⟨contDiffOn_dilateDualCurve γ harc'.1, fun s hs ↦ ?_⟩
  rw [deriv_dilateDualCurve hlam.ne' γ s]
  exact harc'.2 (s / lam) hs

theorem dualCurvature_dilateDualCurve {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (γ : ℝ → DualSpace n) (s : ℝ) :
    dualCurvature (dilateDualCurve lam γ) s = lam⁻¹ • dualCurvature γ (s / lam) := by
  rw [dualCurvature_def, dualCurvature_def, deriv2_dilateDualCurve hlam.ne' γ s,
    dualNorm_real_smul (inv_pos.mpr hlam)]

theorem dualTorsion_dilateDualCurve {lam : ℝ} (hlam : 0 < lam)
    (γ : ℝ → DualSpace 3) (s : ℝ) :
    dualTorsion (dilateDualCurve lam γ) s = lam⁻¹ • dualTorsion γ (s / lam) := by
  have hN_fun : dualNormal (dilateDualCurve lam γ) = fun u ↦ dualNormal γ (u / lam) :=
    funext fun u ↦ by
      rw [dualNormal_def, dualNormal_def, dualCurvature_dilateDualCurve hlam,
        deriv2_dilateDualCurve hlam.ne', dualNumber_real_smul_inv_smul (inv_ne_zero hlam.ne')]
  have hB : dualBinormal (dilateDualCurve lam γ) s = dualBinormal γ (s / lam) := by
    rw [dualBinormal_def, dualBinormal_def, dualTangent_def, dualTangent_def,
      deriv_dilateDualCurve hlam.ne', hN_fun]
  rw [dualTorsion_def, dualTorsion_def, hN_fun, deriv_comp_div_const (dualNormal γ) hlam.ne',
    hB, dualInner_real_smul_left]

/-! ### 6. Dual Rigid-Motion Invariance & Normal-Plane ODE Reduction -/

/-- Dual Euclidean rigid motion $s \mapsto (Q \alpha(s) + p_0) + \varepsilon(Q \beta(s) + q_0)$. -/
noncomputable def dualRigidMotion {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (p₀ q₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ → DualSpace n) (s : ℝ) : DualSpace n :=
  dualVec (Q (realPartCurve γ s) + p₀) (Q (dualPartCurve γ s) + q₀)

lemma dualRigidMotion_def {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (p₀ q₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ → DualSpace n) (s : ℝ) :
    dualRigidMotion Q p₀ q₀ γ s =
      dualVec (Q (realPartCurve γ s) + p₀) (Q (dualPartCurve γ s) + q₀) := by rfl

@[simp] theorem realPartCurve_dualRigidMotion {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (p₀ q₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ → DualSpace n) :
    realPartCurve (dualRigidMotion Q p₀ q₀ γ) = fun s ↦ Q (realPartCurve γ s) + p₀ := by
  funext s; rw [realPartCurve_def, dualRigidMotion_def, realPartVec_dualVec]

@[simp] theorem dualPartCurve_dualRigidMotion {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (p₀ q₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ → DualSpace n) :
    dualPartCurve (dualRigidMotion Q p₀ q₀ γ) = fun s ↦ Q (dualPartCurve γ s) + q₀ := by
  funext s; rw [dualPartCurve_def, dualRigidMotion_def, dualPartVec_dualVec]

private noncomputable def dualMapQ {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    DualSpace n ≃L[ℝ] DualSpace n :=
  ((dualSpaceEquiv n).symm.trans
    (Q.toContinuousLinearEquiv.prodCongr Q.toContinuousLinearEquiv)).trans (dualSpaceEquiv n)

private lemma dualMapQ_apply {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (w : DualSpace n) :
    dualMapQ Q w = dualVec (Q (realPartVec w)) (Q (dualPartVec w)) := by simp [dualMapQ]

private lemma dualMapQ_smul {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : DualNumber ℝ) (w : DualSpace n) :
    dualMapQ Q (z • w) = z • dualMapQ Q w := by
  conv_lhs => rw [← dualVec_realPartVec_dualPartVec w, dualVec_dual_smul]
  rw [dualMapQ_apply, realPartVec_dualVec, dualPartVec_dualVec, map_add, map_smul, map_smul,
    map_smul]
  conv_rhs => rw [dualMapQ_apply, dualVec_dual_smul]

private lemma dualInner_dualMapQ {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (u v : DualSpace n) :
    dualInner (dualMapQ Q u) (dualMapQ Q v) = dualInner u v := by
  rw [dualMapQ_apply, dualMapQ_apply, dualInner_dualVec, Q.inner_map_map, Q.inner_map_map,
    Q.inner_map_map]
  conv_rhs => rw [← dualVec_realPartVec_dualPartVec u, ← dualVec_realPartVec_dualPartVec v,
    dualInner_dualVec]

private lemma dualNorm_dualMapQ {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (w : DualSpace n) :
    dualNorm (dualMapQ Q w) = dualNorm w := by
  rw [dualMapQ_apply, dualNorm_dualVec, Q.norm_map, Q.inner_map_map]
  conv_rhs => rw [← dualVec_realPartVec_dualPartVec w, dualNorm_dualVec]

private lemma dualCross3_dualMapQ
    {Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hdet : Q.toLinearMap.det = 1) (u v : DualSpace 3) :
    dualMapQ Q u ⨯₃ dualMapQ Q v = dualMapQ Q (u ⨯₃ v) := by
  rw [dualMapQ_apply, dualMapQ_apply, crossProduct_dualVec,
    cross3_linearIsometryEquiv_of_det_one hdet,
    cross3_linearIsometryEquiv_of_det_one hdet,
    cross3_linearIsometryEquiv_of_det_one hdet, ← map_add]
  conv_rhs => rw [← dualVec_realPartVec_dualPartVec u, ← dualVec_realPartVec_dualPartVec v,
    crossProduct_dualVec, dualMapQ_apply, realPartVec_dualVec, dualPartVec_dualVec]

private lemma deriv_comp_cle_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) (c : F) (f : ℝ → E) (s : ℝ) :
    deriv (fun u ↦ L (f u) + c) s = L (deriv f s) := by
  by_cases hf : DifferentiableAt ℝ f s
  · exact ((L.hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt).add_const c).deriv
  · have hnot : ¬ DifferentiableAt ℝ (fun u ↦ L (f u) + c) s := by
      intro hg
      have heq : f = fun u ↦ L.symm ((L (f u) + c) - c) := funext fun u ↦ by simp
      apply hf; rw [heq]; exact L.symm.differentiableAt.comp s (hg.sub_const c)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnot, map_zero]

private lemma dualRigidMotion_eq_dualMapQ {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (p₀ q₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ → DualSpace n) :
    dualRigidMotion Q p₀ q₀ γ = fun s ↦ dualMapQ Q (γ s) + dualVec p₀ q₀ :=
  funext fun s ↦ by
    rw [dualRigidMotion_def, dualMapQ_apply, realPartCurve_def, dualPartCurve_def, dualVec_add]

private lemma deriv_dualRigidMotion {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (p₀ q₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ → DualSpace n) (s : ℝ) :
    deriv (dualRigidMotion Q p₀ q₀ γ) s = dualMapQ Q (deriv γ s) := by
  rw [dualRigidMotion_eq_dualMapQ, deriv_comp_cle_add]

private lemma deriv2_dualRigidMotion {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (p₀ q₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ → DualSpace n) (s : ℝ) :
    deriv (deriv (dualRigidMotion Q p₀ q₀ γ)) s = dualMapQ Q (deriv (deriv γ) s) := by
  rw [show deriv (dualRigidMotion Q p₀ q₀ γ) = fun u ↦ dualMapQ Q (deriv γ u) from
    funext (deriv_dualRigidMotion Q p₀ q₀ γ)]
  simpa using deriv_comp_cle_add (dualMapQ Q) 0 (deriv γ) s

theorem contDiffOn_dualRigidMotion {n : ℕ} {k : WithTop ℕ∞}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (p₀ q₀ : EuclideanSpace ℝ (Fin n)) {γ : ℝ → DualSpace n} {I : Set ℝ}
    (hγ : ContDiffOn ℝ k γ I) :
    ContDiffOn ℝ k (dualRigidMotion Q p₀ q₀ γ) I := by
  rw [dualRigidMotion_eq_dualMapQ]
  exact ((dualMapQ Q).toContinuousLinearMap.contDiff.comp_contDiffOn hγ).add contDiffOn_const

theorem isArcLengthDualCurveOn_dualRigidMotion {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (p₀ q₀ : EuclideanSpace ℝ (Fin n)) {γ : ℝ → DualSpace n} {I : Set ℝ}
    (harc : IsArcLengthDualCurveOn γ I) :
    IsArcLengthDualCurveOn (dualRigidMotion Q p₀ q₀ γ) I := by
  have harc' := isArcLengthDualCurveOn_def_iff.mp harc
  rw [isArcLengthDualCurveOn_def_iff]
  refine ⟨contDiffOn_dualRigidMotion Q p₀ q₀ harc'.1, fun s hs ↦ ?_⟩
  rw [deriv_dualRigidMotion, dualInner_dualMapQ]; exact harc'.2 s hs

theorem dualCurvature_dualRigidMotion {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (p₀ q₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ → DualSpace n) (s : ℝ) :
    dualCurvature (dualRigidMotion Q p₀ q₀ γ) s = dualCurvature γ s := by
  rw [dualCurvature_def, dualCurvature_def, deriv2_dualRigidMotion, dualNorm_dualMapQ]

theorem dualTorsion_dualRigidMotion
    {Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hdet : Q.toLinearMap.det = 1)
    (p₀ q₀ : EuclideanSpace ℝ (Fin 3)) (γ : ℝ → DualSpace 3) (s : ℝ) :
    dualTorsion (dualRigidMotion Q p₀ q₀ γ) s = dualTorsion γ s := by
  have hN_fun : dualNormal (dualRigidMotion Q p₀ q₀ γ) = fun u ↦ dualMapQ Q (dualNormal γ u) :=
    funext fun u ↦ by
      rw [dualNormal_def, dualNormal_def, dualCurvature_dualRigidMotion, deriv2_dualRigidMotion,
        dualMapQ_smul]
  have hB : dualBinormal (dualRigidMotion Q p₀ q₀ γ) s = dualMapQ Q (dualBinormal γ s) := by
    rw [dualBinormal_def, dualBinormal_def, hN_fun, dualTangent_def, dualTangent_def,
      deriv_dualRigidMotion, dualCross3_dualMapQ hdet]
  rw [dualTorsion_def, dualTorsion_def, hN_fun,
    show deriv (fun u ↦ dualMapQ Q (dualNormal γ u)) s =
      dualMapQ Q (deriv (dualNormal γ) s) from by
      simpa using deriv_comp_cle_add (dualMapQ Q) 0 (dualNormal γ) s,
    hB, dualInner_dualMapQ]

/-- Orthogonal expansion of $\beta'(s)$ in $\{N_\alpha(s), B_\alpha(s)\}$. -/
theorem deriv_dualPart_eq_normal_binormal {γ : ℝ → DualSpace 3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    deriv (dualPartCurve γ) s =
      ⟪deriv (dualPartCurve γ) s, principalNormal (realPartCurve γ) s⟫ •
          principalNormal (realPartCurve γ) s +
        ⟪deriv (dualPartCurve γ) s, curveBinormal (realPartCurve γ) s⟫ •
          curveBinormal (realPartCurve γ) s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  obtain ⟨hspd, horth⟩ := ((isArcLengthDualCurveOn_iff hI).mp harc).2 s hs
  have hexp := hf.eq_inner_smul_add (deriv (dualPartCurve γ) s)
  rw [curveTangent_unitSpeed_eq hspd, horth, zero_smul, zero_add] at hexp
  simpa [real_inner_comm] using hexp

/-- Regularity of normal-plane coordinates $x = \langle \beta', N_\alpha\rangle$ and
$y = \langle \beta', B_\alpha\rangle$ for a $C^3$ arc-length dual curve. -/
theorem contDiffOn_normal_binormal_coords {γ : ℝ → DualSpace 3} {I : Set ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 3 γ I) (harc : IsArcLengthDualCurveOn γ I)
    (hκ : ∀ u ∈ I, 0 < frenetCurvature (realPartCurve γ) u)
    (hτ : ContDiffOn ℝ 1 (frenetTorsion (realPartCurve γ)) I) :
    ContDiffOn ℝ 1
        (fun u ↦ ⟪deriv (dualPartCurve γ) u, principalNormal (realPartCurve γ) u⟫) I ∧
      ContDiffOn ℝ 2
        (fun u ↦ ⟪deriv (dualPartCurve γ) u, curveBinormal (realPartCurve γ) u⟫) I := by
  let α := realPartCurve γ
  let β := dualPartCurve γ
  have hα3 : ContDiffOn ℝ 3 α I := contDiffOn_realPartCurve hγ
  have hβ3 : ContDiffOn ℝ 3 β I := contDiffOn_dualPartCurve hγ
  have hα2 : ContDiffOn ℝ 2 α I := hα3.of_le (by norm_num)
  have hspd : ∀ u ∈ I, ‖deriv α u‖ = 1 := fun u hu ↦
    (((isArcLengthDualCurveOn_iff hI).mp harc).2 u hu).1
  have hd1_on : ContDiffOn ℝ 2 (deriv α) I :=
    hα3.deriv_of_isOpen hI (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hd2_on : ContDiffOn ℝ 1 (deriv (deriv α)) I :=
    hd1_on.deriv_of_isOpen hI (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd2_ne : ∀ u ∈ I, deriv (deriv α) u ≠ 0 := fun u hu ↦ by
    have hκu := hκ u hu
    rw [frenetCurvature_of_unitSpeed (hα2.contDiffAt (hI.mem_nhds hu))
      (Filter.eventually_of_mem (hI.mem_nhds hu) hspd)] at hκu
    exact norm_pos_iff.mp hκu
  have hN_on : ContDiffOn ℝ 1 (principalNormal α) I := by
    have hinv := (hd2_on.norm ℝ hd2_ne).inv fun u hu ↦ norm_ne_zero_iff.mpr (hd2_ne u hu)
    refine (hinv.smul hd2_on).congr fun u hu ↦ ?_
    rw [principalNormal_def, curveNormalAccel_of_unitSpeed (hα2.contDiffAt (hI.mem_nhds hu))
      (Filter.eventually_of_mem (hI.mem_nhds hu) hspd)]
    rfl
  have hdβ_on : ContDiffOn ℝ 2 (deriv β) I :=
    hβ3.deriv_of_isOpen hI (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hB_has : ∀ u ∈ I,
      HasDerivAt (curveBinormal α) (-(frenetTorsion α u) • principalNormal α u) u :=
    fun u hu ↦ by
      obtain ⟨hregu, haccu⟩ := frenetCurvature_pos_iff.mp (hκ u hu)
      simpa [hspd u hu] using hasDerivAt_curveBinormal (hα3.contDiffAt (hI.mem_nhds hu)) hregu haccu
  have hB_on : ContDiffOn ℝ 2 (curveBinormal α) I := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨fun u hu ↦ (hB_has u hu).differentiableAt.differentiableWithinAt,
      fun htop ↦ by simp at htop, (hτ.neg.smul hN_on).congr fun u hu ↦ (hB_has u hu).deriv⟩
  exact ⟨(hdβ_on.of_le (by norm_num)).inner ℝ hN_on, hdβ_on.inner ℝ hB_on⟩

/-- **Normal-plane ODE reduction** for $\beta' = x N_\alpha + y B_\alpha$. -/
theorem dualInvariants_of_normal_binormal_ode
    {α β : ℝ → EuclideanSpace ℝ (Fin 3)} {x y : ℝ → ℝ} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hα : ContDiffOn ℝ 3 α I) (hspd : ∀ u ∈ I, ‖deriv α u‖ = 1)
    (hκ : ∀ u ∈ I, 0 < frenetCurvature α u) (hτ : ContDiffOn ℝ 1 (frenetTorsion α) I)
    (hβ : ContDiffOn ℝ 2 β I) (hx : ContDiffOn ℝ 1 x I) (hy : ContDiffOn ℝ 2 y I)
    (hode : ∀ u ∈ I, deriv β u = x u • principalNormal α u + y u • curveBinormal α u)
    (hs : s ∈ I) :
    dualCurvature (fun u ↦ dualVec (α u) (β u)) s =
        TrivSqZeroExt.inl (frenetCurvature α s) +
          TrivSqZeroExt.inr (deriv x s - y s * frenetTorsion α s) ∧
      (dualTorsion (fun u ↦ dualVec (α u) (β u)) s).fst = frenetTorsion α s ∧
      (frenetCurvature α s) ^ 2 * (dualTorsion (fun u ↦ dualVec (α u) (β u)) s).snd =
        frenetCurvature α s * deriv (deriv y) s +
          frenetCurvature α s *
            (frenetTorsion α s * deriv x s + x s * deriv (frenetTorsion α) s) -
          deriv (frenetCurvature α) s * (frenetTorsion α s * x s + deriv y s) +
          (frenetCurvature α s) ^ 3 * y s := by
  let γ : ℝ → DualSpace 3 := fun u ↦ dualVec (α u) (β u)
  have hγ2 : ContDiffOn ℝ 2 γ I := contDiffOn_dualVec_iff.mpr ⟨hα.of_le (by norm_num), hβ⟩
  have hreal : realPartCurve γ = α := realPartCurve_dualVec α β
  have hdual : dualPartCurve γ = β := dualPartCurve_dualVec α β
  have harc : IsArcLengthDualCurveOn γ I := by
    rw [isArcLengthDualCurveOn_iff hI, hreal, hdual]
    refine ⟨hγ2.of_le (by norm_num), fun u hu ↦ ⟨hspd u hu, ?_⟩⟩
    rw [hode u hu, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      ← curveTangent_unitSpeed_eq (hspd u hu), inner_curveTangent_principalNormal,
      inner_curveTangent_curveBinormal, mul_zero, mul_zero, add_zero]
  have hα2 : ContDiffOn ℝ 2 α I := hα.of_le (by norm_num)
  have hT_has : ∀ u ∈ I,
      HasDerivAt (curveTangent α) (frenetCurvature α u • principalNormal α u) u := fun u hu ↦ by
    obtain ⟨hregu, _⟩ := frenetCurvature_pos_iff.mp (hκ u hu)
    simpa [hspd u hu] using hasDerivAt_curveTangent (hα2.contDiffAt (hI.mem_nhds hu)) hregu
  have hN_has : ∀ u ∈ I, HasDerivAt (principalNormal α)
      (-(frenetCurvature α u) • curveTangent α u + frenetTorsion α u • curveBinormal α u) u :=
    fun u hu ↦ by
      obtain ⟨hregu, haccu⟩ := frenetCurvature_pos_iff.mp (hκ u hu)
      simpa [hspd u hu] using
        hasDerivAt_principalNormal (hα.contDiffAt (hI.mem_nhds hu)) hregu haccu
  have hB_has : ∀ u ∈ I,
      HasDerivAt (curveBinormal α) (-(frenetTorsion α u) • principalNormal α u) u :=
    fun u hu ↦ by
      obtain ⟨hregu, haccu⟩ := frenetCurvature_pos_iff.mp (hκ u hu)
      simpa [hspd u hu] using hasDerivAt_curveBinormal (hα.contDiffAt (hI.mem_nhds hu)) hregu haccu
  have hx_diff : ∀ u ∈ I, DifferentiableAt ℝ x u := fun u hu ↦
    (hx.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds hu)
  have hy_diff : ∀ u ∈ I, DifferentiableAt ℝ y u := fun u hu ↦
    ((hy.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds hu)
  have hβ2_eq : ∀ u ∈ I, deriv (deriv β) u =
      (-(frenetCurvature α u * x u)) • curveTangent α u +
        (deriv x u - y u * frenetTorsion α u) • principalNormal α u +
        (frenetTorsion α u * x u + deriv y u) • curveBinormal α u := fun u hu ↦ by
    have hsum := ((hx_diff u hu).hasDerivAt.smul (hN_has u hu)).add
      ((hy_diff u hu).hasDerivAt.smul (hB_has u hu))
    rw [(hsum.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.mem_nhds hu) hode)).deriv]
    simp only [smul_add, smul_smul, smul_neg, neg_smul, sub_eq_add_neg, add_smul,
      mul_comm (x u), mul_comm (y u)]
    abel_nf
  have hκ_at := hκ s hs
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ_at
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hcurv : dualCurvature γ s =
      TrivSqZeroExt.inl (frenetCurvature α s) +
        TrivSqZeroExt.inr (deriv x s - y s * frenetTorsion α s) := by
    rw [dualCurvature_eq_frenet hI hγ2 harc hs (by rwa [hreal]), hreal, hdual, hβ2_eq s hs]
    simp only [inner_add_left, real_inner_smul_left, hf.inner_t_n, hf.inner_n_n, hf.inner_b_n]
    ring_nf
  let cB : ℝ → ℝ := fun u ↦ (frenetTorsion α u * x u + deriv y u) / frenetCurvature α u
  let M : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u ↦ (-x u) • curveTangent α u + cB u • curveBinormal α u
  have hN_eq_on : ∀ u ∈ I, dualNormal γ u = dualVec (principalNormal α u) (M u) := fun u hu ↦ by
    have hκu := hκ u hu
    obtain ⟨hregu, haccu⟩ := frenetCurvature_pos_iff.mp hκu
    have hfu := isRightHandedFrame3_frenetFrame hregu haccu
    have hinner_u : ⟪deriv (deriv β) u, principalNormal α u⟫ =
        deriv x u - y u * frenetTorsion α u := by
      rw [hβ2_eq u hu]
      simp only [inner_add_left, real_inner_smul_left, hfu.inner_t_n, hfu.inner_n_n, hfu.inner_b_n]
      ring
    rw [dualNormal_eq_frenet hI hγ2 harc hu (by rwa [hreal]), hreal, hdual, hinner_u, hβ2_eq u hu]
    congr 1
    rw [show -(frenetCurvature α u * x u) • curveTangent α u +
        (deriv x u - y u * frenetTorsion α u) • principalNormal α u +
        (frenetTorsion α u * x u + deriv y u) • curveBinormal α u -
        (deriv x u - y u * frenetTorsion α u) • principalNormal α u =
        (-(frenetCurvature α u * x u)) • curveTangent α u +
          (frenetTorsion α u * x u + deriv y u) • curveBinormal α u from by abel]
    rw [smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1; field_simp [hκu.ne']
    · dsimp [cB]; rw [div_eq_inv_mul]
  have hB_eq : dualBinormal γ s =
      dualVec (curveBinormal α s)
        ((-(y s)) • curveTangent α s - cB s • principalNormal α s) := by
    rw [dualBinormal_def, dualTangent_eq_frenet hI harc hs, hN_eq_on s hs, hreal, hdual,
      hode s hs, crossProduct_dualVec, ← curveBinormal_eq_cross3]
    congr 1
    dsimp [M]
    rw [cross3_add_right, cross3_smul_right, cross3_self, smul_zero, zero_add,
      cross3_smul_right, hf.cross3_t_b, cross3_add_left, cross3_smul_left, cross3_self,
      smul_zero, zero_add, cross3_smul_left, hf.cross3_b_n, smul_neg, smul_neg, neg_smul,
      sub_eq_add_neg, add_comm]
  have hκ_diff := differentiableAt_frenetCurvature_of_unitSpeed hI hα hspd hs hκ_at
  have hτ_diff : DifferentiableAt ℝ (frenetTorsion α) s :=
    (hτ.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds hs)
  have hy'_diff : DifferentiableAt ℝ (deriv y) s :=
    ((hy.deriv_of_isOpen hI (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
      one_ne_zero).differentiableAt (hI.mem_nhds hs)
  have hcB_has : HasDerivAt cB
      (((deriv (frenetTorsion α) s * x s + frenetTorsion α s * deriv x s + deriv (deriv y) s) *
          frenetCurvature α s -
        (frenetTorsion α s * x s + deriv y s) * deriv (frenetCurvature α) s) /
          (frenetCurvature α s) ^ 2) s := by
    have hnum := ((hτ_diff.hasDerivAt.mul (hx_diff s hs).hasDerivAt).add
      hy'_diff.hasDerivAt).div hκ_diff.hasDerivAt hκ_at.ne'
    change HasDerivAt cB _ s at hnum; exact hnum
  have hM_has : HasDerivAt M
      ((-x s) • (frenetCurvature α s • principalNormal α s) + (-(deriv x s)) • curveTangent α s +
        (cB s • (-(frenetTorsion α s) • principalNormal α s) +
          deriv cB s • curveBinormal α s)) s := by
    have hm := (((hx_diff s hs).hasDerivAt.neg).smul (hT_has s hs)).add
      (hcB_has.differentiableAt.hasDerivAt.smul (hB_has s hs))
    change HasDerivAt M _ s at hm; exact hm
  have hdN_has : HasDerivAt (dualNormal γ) (dualVec (deriv (principalNormal α) s) (deriv M s)) s :=
    (hasDerivAt_dualVec_iff.mpr ⟨(hN_has s hs).differentiableAt.hasDerivAt,
      hM_has.differentiableAt.hasDerivAt⟩).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds hs) hN_eq_on)
  have hτ_val : dualTorsion γ s =
      TrivSqZeroExt.inl (frenetTorsion α s) +
        TrivSqZeroExt.inr (deriv cB s + frenetCurvature α s * y s) := by
    rw [dualTorsion_def, hdN_has.deriv, hB_eq, dualInner_dualVec]
    have hfst : ⟪deriv (principalNormal α) s, curveBinormal α s⟫ = frenetTorsion α s := by
      rw [(hN_has s hs).deriv]
      simp only [inner_add_left, real_inner_smul_left, hf.inner_t_b, hf.inner_b_b]; ring
    have hsnd1 : ⟪deriv (principalNormal α) s,
        (-(y s)) • curveTangent α s - cB s • principalNormal α s⟫ =
        frenetCurvature α s * y s := by
      rw [(hN_has s hs).deriv]
      simp only [inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_smul_right,
        hf.inner_t_t, hf.inner_b_t, hf.inner_t_n, hf.inner_b_n]; ring
    have hsnd2 : ⟪deriv M s, curveBinormal α s⟫ = deriv cB s := by
      rw [hM_has.deriv]
      simp only [inner_add_left, real_inner_smul_left, hf.inner_n_b, hf.inner_t_b, hf.inner_b_b]
      ring
    rw [hfst, hsnd1, hsnd2]
    ext <;> simp [add_comm]
  refine ⟨hcurv, ?_, ?_⟩
  · rw [hτ_val]; simp
  · rw [hτ_val]
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    rw [hcB_has.deriv]; field_simp [hκ_at.ne']; ring

end Papers.arxiv_2411_19494
