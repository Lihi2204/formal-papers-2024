module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Grekas, Charalambos G. Makridakis,
   "Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements",
   arXiv:2409.08362 (v1), https://arxiv.org/abs/2409.08362, DOI:
   https://doi.org/10.1016/j.cma.2025.117798. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.PDE.DirichletProblem

import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Continuous Poisson and General Elliptic Variational Formulations

Formalization of Section 1.1 and the continuous variational formulation of Section 1.6 from
`DeepRitz_FE.tex` (`arXiv:2409.08362v1`):

- Homogeneous Poisson–Dirichlet energy functional `\E(u) = \int_\Omega (\frac12 |\nabla u|^2 - f u)`
  on `W^{1,2}(\Omega)` and `W^{1,2}_0(\Omega)`, coercivity via Poincaré on bounded domains,
  equivalence between `IsMinOn` and weak solvability of `-\Delta u = f`, and existence and
  uniqueness of the minimizer.
- Continuous self-adjoint general elliptic operator `L u = -\nabla \cdot (A \nabla u) + c u`
  (`a_{ij} = a_{ji}`, uniform ellipticity, bounded nonnegative potential `c`) and unique
  minimization of `\frac12 B(u, u) - \int_\Omega f u`.

## Main declarations

- Model Dirichlet energy (`\label{SSe:1.1}`): `dirichletEnergy`, `dirichletEnergy_def`,
  `dirichletEnergy_zero`, `dirichletEnergy_eq_setIntegral`, `dirichletEnergy_eq_energyFormH1`,
  `dirichletEnergy_add`, `dirichletEnergy_coercive_of_subset_ball`,
  `dirichletEnergy_sub_eq_of_isWeakSolutionDirichlet`,
  `isMinOn_dirichletEnergy_iff_isWeakSolutionDirichlet`, `existsUnique_isMinOn_dirichletEnergy`.
- General elliptic energy (`\label{gen_ell}`): `generalEllipticEnergy`,
  `generalEllipticEnergy_def`, `generalEllipticEnergy_one_zero`, `generalEllipticEnergy_add`,
  `isMinOn_generalEllipticEnergy_iff_isWeakSolutionDirichlet`,
  `existsUnique_isMinOn_generalEllipticEnergy_of_mass_lower_bound`,
  `existsUnique_isMinOn_generalEllipticEnergy_of_isBounded`.

## Source correspondence

- `\label{SSe:1.1}`, `\eqref{ivp-AC}`, `\eqref{en-func}`, `\eqref{mm}`:
  `dirichletEnergy`, `isMinOn_dirichletEnergy_iff_isWeakSolutionDirichlet`,
  `existsUnique_isMinOn_dirichletEnergy`.
- `\label{gen_ell}`, `\eqref{ellipticPDE}`, `\eqref{EllipticOperator}`, `\eqref{BilinearForm}`,
  `\eqref{en-func_genEll}`: `generalEllipticEnergy`,
  `isMinOn_generalEllipticEnergy_iff_isWeakSolutionDirichlet`,
  `existsUnique_isMinOn_generalEllipticEnergy_of_mass_lower_bound`,
  `existsUnique_isMinOn_generalEllipticEnergy_of_isBounded`.
-/

public section

namespace Papers.arxiv_2409_08362

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Matrix NNReal

/-! ### Poisson Dirichlet Energy and Variational Equivalence (Section 1.1) -/

section PoissonVariational

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Continuous Dirichlet energy functional `E(u) = \int_\Omega (\frac12 |\nabla u|^2 - f u) dx`
defined on `W^{1,2}(\Omega)`. -/
noncomputable def dirichletEnergy {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.W1p volume Omega 2) : ℝ :=
  (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient u‖ ^ 2 - ⟪f, TauCeti.W1p.value u⟫_ℝ

/-- Definitional expansion of `dirichletEnergy`. -/
lemma dirichletEnergy_def {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.W1p volume Omega 2) :
    dirichletEnergy f u =
      (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient u‖ ^ 2 - ⟪f, TauCeti.W1p.value u⟫_ℝ := by
  rfl

/-- At `0 ∈ W^{1,2}(\Omega)`, the Dirichlet energy vanishes. -/
@[simp]
theorem dirichletEnergy_zero {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    dirichletEnergy f 0 = 0 := by
  have hv : TauCeti.W1p.value (0 : TauCeti.W1p volume Omega 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  have hg : TauCeti.W1p.gradient (0 : TauCeti.W1p volume Omega 2) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  simp [dirichletEnergy_def, hv, hg]

/-- The Dirichlet energy equals the set integral `\int_\Omega (\frac12 |\nabla u|^2 - f u) dx`. -/
theorem dirichletEnergy_eq_setIntegral {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.W1p volume Omega 2) :
    dirichletEnergy f u =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        ((1 / 2 : ℝ) * ‖TauCeti.W1p.gradient u x‖ ^ 2 - f x * TauCeti.W1p.value u x) := by
  rw [dirichletEnergy_def, ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u,
    ← integral_const_mul, L2.inner_def]
  have h1 : Integrable (fun x ↦ (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient u x‖ ^ 2)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    (show Integrable (fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) by
      simpa only [real_inner_self_eq_norm_sq] using
        L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.gradient u)
          (TauCeti.W1p.gradient u)).const_mul _
  have h2 : Integrable (fun x ↦ ⟪f x, TauCeti.W1p.value u x⟫_ℝ)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    L2.integrable_inner (𝕜 := ℝ) f (TauCeti.W1p.value u)
  rw [← integral_sub h1 h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- Relation between `dirichletEnergy` and the Laplacian bilinear form `energyFormH1 1 0 0`. -/
theorem dirichletEnergy_eq_energyFormH1 {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.W1p volume Omega 2) :
    dirichletEnergy f u =
      (1 / 2 : ℝ) * TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 u u -
        ⟪f, TauCeti.W1p.value u⟫_ℝ := by
  classical
  rw [dirichletEnergy_def, TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner,
    real_inner_self_eq_norm_sq]

/-- Exact quadratic expansion of `dirichletEnergy f (u + w)` around `u`. -/
theorem dirichletEnergy_add {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (u w : TauCeti.W1p volume Omega 2) :
    dirichletEnergy f (u + w) =
      dirichletEnergy f u +
        (⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ - ⟪f, TauCeti.W1p.value w⟫_ℝ) +
        (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient w‖ ^ 2 := by
  have hval : TauCeti.W1p.value (u + w) = TauCeti.W1p.value u + TauCeti.W1p.value w := by
    rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  rw [dirichletEnergy_def, dirichletEnergy_def, TauCeti.W1p.gradient_add, hval,
    norm_add_sq_real, inner_add_right]
  ring

/-- Coercivity of `dirichletEnergy f` on `H^1_0(\Omega)` when `\Omega` lies in a ball of radius
`R`. -/
theorem dirichletEnergy_coercive_of_subset_ball {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (w : TauCeti.W1p0 volume Omega 2) :
    (1 / (4 * ((2 * R) ^ 2 + 1))) * ‖w‖ ^ 2 - (2 * R) ^ 2 * ‖f‖ ^ 2 ≤
      dirichletEnergy f (w : TauCeti.W1p volume Omega 2) := by
  let uw : TauCeti.W1p volume Omega 2 := w
  have hpoinc : ‖TauCeti.W1p.value uw‖ ≤ 2 * R * ‖TauCeti.W1p.gradient uw‖ :=
    TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball w.2
  have hvalSq : ‖TauCeti.W1p.value uw‖ ^ 2 ≤ (2 * R) ^ 2 * ‖TauCeti.W1p.gradient uw‖ ^ 2 := by
    have hsq := mul_self_le_mul_self (norm_nonneg (TauCeti.W1p.value uw)) hpoinc
    linarith [hsq]
  have hnorm : ‖w‖ ^ 2 ≤ ((2 * R) ^ 2 + 1) * ‖TauCeti.W1p.gradient uw‖ ^ 2 := by
    have heq : ‖w‖ = ‖uw‖ := Submodule.norm_coe w
    rw [heq, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    linarith [hvalSq]
  have hden : (0 : ℝ) < (2 * R) ^ 2 + 1 := by positivity
  have hgradLow : (1 / (4 * ((2 * R) ^ 2 + 1))) * ‖w‖ ^ 2 ≤
      (1 / 4 : ℝ) * ‖TauCeti.W1p.gradient uw‖ ^ 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith : (0 : ℝ) < 4 * ((2 * R) ^ 2 + 1))]
    nlinarith [hnorm]
  have hinner : ⟪f, TauCeti.W1p.value uw⟫_ℝ ≤
      (1 / 4 : ℝ) * ‖TauCeti.W1p.gradient uw‖ ^ 2 + (2 * R) ^ 2 * ‖f‖ ^ 2 := by
    have h1 : ⟪f, TauCeti.W1p.value uw⟫_ℝ ≤ ‖f‖ * ‖TauCeti.W1p.value uw‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm f _)
    have h2 : ‖f‖ * ‖TauCeti.W1p.value uw‖ ≤ ‖f‖ * (2 * R * ‖TauCeti.W1p.gradient uw‖) :=
      mul_le_mul_of_nonneg_left hpoinc (norm_nonneg f)
    have hsq0 : 0 ≤ ((1 / 2 : ℝ) * ‖TauCeti.W1p.gradient uw‖ - 2 * R * ‖f‖) ^ 2 := sq_nonneg _
    linarith [h1, h2, hsq0]
  rw [dirichletEnergy_def]
  linarith [hgradLow, hinner]

private lemma eq_zero_of_forall_quad_nonneg (a b : ℝ) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ t * a + (1 / 2 : ℝ) * t ^ 2 * b) : a = 0 := by
  by_contra hne
  have hneg := h (-(a / (b + 1)))
  have hden : (0 : ℝ) < b + 1 := by linarith
  have hcalc : -(a / (b + 1)) * a + (1 / 2 : ℝ) * (-(a / (b + 1))) ^ 2 * b =
      -(a ^ 2 * (b + 2)) / (2 * (b + 1) ^ 2) := by
    field_simp
    ring
  rw [hcalc] at hneg
  have hpPos : 0 < a ^ 2 := sq_pos_of_ne_zero hne
  have hposNum : 0 < a ^ 2 * (b + 2) := by nlinarith [hpPos, hb]
  have hposDen : 0 < 2 * (b + 1) ^ 2 := by positivity
  have hdivNeg : -(a ^ 2 * (b + 2)) / (2 * (b + 1) ^ 2) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hposDen
  linarith

private lemma dirichletEnergy_sub_of_weak {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {u v w : TauCeti.W1p volume Omega 2} (hwVal : w = v - u)
    (hweak : ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ = ⟪f, TauCeti.W1p.value w⟫_ℝ) :
    dirichletEnergy f v - dirichletEnergy f u =
      (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (v - u)‖ ^ 2 := by
  have hvEq : v = u + w := by rw [hwVal, add_sub_cancel]
  have hexp := dirichletEnergy_add f u w
  rw [← hvEq, hweak, hwVal] at hexp
  linarith [hexp]

private lemma dirichletEnergy_add_smul {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (u w : TauCeti.W1p volume Omega 2) (t : ℝ) :
    dirichletEnergy f (u + t • w) =
      dirichletEnergy f u +
        t * (⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ - ⟪f, TauCeti.W1p.value w⟫_ℝ) +
        (1 / 2 : ℝ) * t ^ 2 * ‖TauCeti.W1p.gradient w‖ ^ 2 := by
  have hexp := dirichletEnergy_add f u (t • w)
  have hval : TauCeti.W1p.value (t • w) = t • TauCeti.W1p.value w := by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  have hgrad : TauCeti.W1p.gradient (t • w) = t • TauCeti.W1p.gradient w := by
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  rw [hgrad, hval, inner_smul_right, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at hexp
  linarith [hexp]

/-- Exact quadratic energy gap identity around a weak solution `u \in H^1_0(\Omega)` of
`-\Delta u = f`. -/
theorem dirichletEnergy_sub_eq_of_isWeakSolutionDirichlet {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {u : TauCeti.W1p0 volume Omega 2}
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
    {v : TauCeti.W1p volume Omega 2} (hv : v ∈ TauCeti.w1p0Submodule volume Omega 2) :
    dirichletEnergy f v - dirichletEnergy f (u : TauCeti.W1p volume Omega 2) =
      (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (v - (u : TauCeti.W1p volume Omega 2))‖ ^ 2 := by
  obtain ⟨w, hwVal⟩ : ∃ w : TauCeti.W1p0 volume Omega 2,
      (w : TauCeti.W1p volume Omega 2) = v - (u : TauCeti.W1p volume Omega 2) :=
    ⟨⟨v - (u : TauCeti.W1p volume Omega 2),
      (TauCeti.w1p0Submodule volume Omega 2).toSubmodule.sub_mem hv u.2⟩, rfl⟩
  have hweak : ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.gradient (w : TauCeti.W1p volume Omega 2)⟫_ℝ =
      ⟪f, TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2)⟫_ℝ := by
    have h0 := (hu.energyFormH1_eq_dirichletForcing w).trans
      (TauCeti.PDE.dirichletForcing_apply f w)
    rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner] at h0
    exact h0
  exact dirichletEnergy_sub_of_weak f hwVal hweak

/-- Equivalence between minimizing `dirichletEnergy f` over `H^1_0(\Omega)` and being a weak
solution of `-\Delta u = f` in `H^1_0(\Omega)`. -/
theorem isMinOn_dirichletEnergy_iff_isWeakSolutionDirichlet {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (u : TauCeti.W1p0 volume Omega 2) :
    IsMinOn (dirichletEnergy f)
        (TauCeti.w1p0Submodule volume Omega 2 : Set (TauCeti.W1p volume Omega 2))
        (u : TauCeti.W1p volume Omega 2) ↔
      TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u := by
  constructor
  · intro hmin
    refine (TauCeti.PDE.isWeakSolutionDirichlet_iff f u).mpr fun w ↦ ?_
    rw [← TauCeti.PDE.dirichletForcing_apply_eq_setIntegral f w, TauCeti.PDE.dirichletForcing_apply,
      TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner]
    refine sub_eq_zero.mp (eq_zero_of_forall_quad_nonneg _
        (‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Omega 2)‖ ^ 2) (sq_nonneg _) fun t ↦ ?_)
    have hutwMem : (u : TauCeti.W1p volume Omega 2) + t • (w : TauCeti.W1p volume Omega 2) ∈
        TauCeti.w1p0Submodule volume Omega 2 :=
      (TauCeti.w1p0Submodule volume Omega 2).toSubmodule.add_mem u.2
        ((TauCeti.w1p0Submodule volume Omega 2).toSubmodule.smul_mem t w.2)
    have hle : dirichletEnergy f (u : TauCeti.W1p volume Omega 2) ≤
        dirichletEnergy f ((u : TauCeti.W1p volume Omega 2) +
          t • (w : TauCeti.W1p volume Omega 2)) := hmin hutwMem
    have hexp := dirichletEnergy_add_smul f
      (u : TauCeti.W1p volume Omega 2) (w : TauCeti.W1p volume Omega 2) t
    linarith [hle, hexp]
  · intro hu v hv
    have hgap := dirichletEnergy_sub_eq_of_isWeakSolutionDirichlet hu hv
    exact le_of_sub_nonneg (hgap ▸ mul_nonneg (by norm_num) (sq_nonneg _))

/-- On a bounded open set `\Omega \subset \R^{n+1}`, `dirichletEnergy f` has a unique minimizer
in `H^1_0(\Omega)`, which coincides with the weak solution of `-\Delta u = f`. -/
theorem existsUnique_isMinOn_dirichletEnergy {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! u : TauCeti.W1p0 volume Omega 2,
      IsMinOn (dirichletEnergy f)
        (TauCeti.w1p0Submodule volume Omega 2 : Set (TauCeti.W1p volume Omega 2))
        (u : TauCeti.W1p volume Omega 2) := by
  obtain ⟨R, -, hball⟩ := hOmega.subset_ball_lt 0 0
  obtain ⟨u, hu, huniq⟩ :=
    TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball hball f
  refine ⟨u, (isMinOn_dirichletEnergy_iff_isWeakSolutionDirichlet f u).mpr hu, fun v hv ↦ ?_⟩
  exact huniq v ((isMinOn_dirichletEnergy_iff_isWeakSolutionDirichlet f v).mp hv)

end PoissonVariational

/-! ### Continuous General Self-Adjoint Elliptic Energy (Section 1.6) -/

section GeneralEllipticVariational

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Continuous energy functional `\frac12 B(u, u) - \int_\Omega f u dx` for the self-adjoint
divergence-form elliptic operator `L u = -\nabla \cdot (A \nabla u) + c u` on `W^{1,2}(\Omega)`. -/
noncomputable def generalEllipticEnergy {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.W1p volume Omega 2) : ℝ :=
  (1 / 2 : ℝ) * TauCeti.PDE.energyFormH1 a 0 c u u - ⟪f, TauCeti.W1p.value u⟫_ℝ

/-- Definitional expansion of `generalEllipticEnergy`. -/
lemma generalEllipticEnergy_def {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.W1p volume Omega 2) :
    generalEllipticEnergy a c f u =
      (1 / 2 : ℝ) * TauCeti.PDE.energyFormH1 a 0 c u u - ⟪f, TauCeti.W1p.value u⟫_ℝ := by
  rfl

/-- For `a \equiv I` and `c \equiv 0`, `generalEllipticEnergy` reduces to `dirichletEnergy`. -/
@[simp]
theorem generalEllipticEnergy_one_zero {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.W1p volume Omega 2) :
    generalEllipticEnergy (fun _ ↦ 1) 0 f u = dirichletEnergy f u := by
  exact (dirichletEnergy_eq_energyFormH1 f u).symm

/-- Exact quadratic expansion of `generalEllipticEnergy` when the energy integrand is bounded and
`a` is almost everywhere symmetric. -/
theorem generalEllipticEnergy_add {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (haSymm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))), (a x).IsSymm)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (u w : TauCeti.W1p volume Omega 2) :
    generalEllipticEnergy a c f (u + w) =
      generalEllipticEnergy a c f u +
        (TauCeti.PDE.energyFormH1 a 0 c u w - ⟪f, TauCeti.W1p.value w⟫_ℝ) +
        (1 / 2 : ℝ) * TauCeti.PDE.energyFormH1 a 0 c w w := by
  have hcomm : TauCeti.PDE.energyFormH1 a 0 c w u = TauCeti.PDE.energyFormH1 a 0 c u w :=
    TauCeti.PDE.energyFormH1_comm_of_isSymm_ae haSymm w u
  have hval : TauCeti.W1p.value (u + w) = TauCeti.W1p.value u + TauCeti.W1p.value w := by
    rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  rw [generalEllipticEnergy_def, generalEllipticEnergy_def,
    TauCeti.PDE.energyFormH1_add_left hcoeff, TauCeti.PDE.energyFormH1_add_right hcoeff,
    TauCeti.PDE.energyFormH1_add_right hcoeff, hcomm, hval, inner_add_right]
  ring

private lemma generalEllipticEnergy_add_smul {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (haSymm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))), (a x).IsSymm)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (u w : TauCeti.W1p volume Omega 2) (t : ℝ) :
    generalEllipticEnergy a c f (u + t • w) =
      generalEllipticEnergy a c f u +
        t * (TauCeti.PDE.energyFormH1 a 0 c u w - ⟪f, TauCeti.W1p.value w⟫_ℝ) +
        (1 / 2 : ℝ) * t ^ 2 * TauCeti.PDE.energyFormH1 a 0 c w w := by
  have hexp := generalEllipticEnergy_add hcoeff haSymm f u (t • w)
  have h1 := TauCeti.PDE.energyFormH1_smul_right a 0 c t u w
  have h2 := TauCeti.PDE.energyFormH1_smul_left a 0 c t w (t • w)
  have h3 := TauCeti.PDE.energyFormH1_smul_right a 0 c t w w
  have hval : TauCeti.W1p.value (t • w) = t • TauCeti.W1p.value w := by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  rw [h1, h2, h3, hval, inner_smul_right] at hexp
  linarith [hexp]

private lemma generalEllipticEnergy_le_add_of_weak {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (haSymm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))), (a x).IsSymm)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {u v w : TauCeti.W1p volume Omega 2} (hvEq : v = u + w)
    (hweak : TauCeti.PDE.energyFormH1 a 0 c u w = ⟪f, TauCeti.W1p.value w⟫_ℝ)
    (hnn : 0 ≤ TauCeti.PDE.energyFormH1 a 0 c w w) :
    generalEllipticEnergy a c f u ≤ generalEllipticEnergy a c f v := by
  have hexp := generalEllipticEnergy_add hcoeff haSymm f u w
  rw [← hvEq, hweak, sub_self, add_zero] at hexp
  linarith [hexp, hnn]

/-- Equivalence between minimizing `generalEllipticEnergy a c f` on `H^1_0(\Omega)` and being a
weak solution of the symmetric nonnegative-form elliptic Dirichlet problem. -/
theorem isMinOn_generalEllipticEnergy_iff_isWeakSolutionDirichlet {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (haSymm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), (a x).IsSymm)
    (hnonneg : ∀ w : TauCeti.W1p0 volume Omega 2,
      0 ≤ TauCeti.PDE.energyFormH1 a 0 c (w : TauCeti.W1p volume Omega 2)
        (w : TauCeti.W1p volume Omega 2))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (u : TauCeti.W1p0 volume Omega 2) :
    IsMinOn (generalEllipticEnergy a c f)
        (TauCeti.w1p0Submodule volume Omega 2 : Set (TauCeti.W1p volume Omega 2))
        (u : TauCeti.W1p volume Omega 2) ↔
      TauCeti.PDE.IsWeakSolutionDirichlet a 0 c f u := by
  constructor
  · intro hmin
    refine (TauCeti.PDE.isWeakSolutionDirichlet_iff f u).mpr fun w ↦ ?_
    rw [← TauCeti.PDE.dirichletForcing_apply_eq_setIntegral f w, TauCeti.PDE.dirichletForcing_apply]
    refine sub_eq_zero.mp (eq_zero_of_forall_quad_nonneg _
      (TauCeti.PDE.energyFormH1 a 0 c (w : TauCeti.W1p volume Omega 2)
        (w : TauCeti.W1p volume Omega 2)) (hnonneg w) fun t ↦ ?_)
    have hutwMem : (u : TauCeti.W1p volume Omega 2) + t • (w : TauCeti.W1p volume Omega 2) ∈
        TauCeti.w1p0Submodule volume Omega 2 :=
      (TauCeti.w1p0Submodule volume Omega 2).toSubmodule.add_mem u.2
        ((TauCeti.w1p0Submodule volume Omega 2).toSubmodule.smul_mem t w.2)
    have hle : generalEllipticEnergy a c f (u : TauCeti.W1p volume Omega 2) ≤
        generalEllipticEnergy a c f ((u : TauCeti.W1p volume Omega 2) +
          t • (w : TauCeti.W1p volume Omega 2)) := hmin hutwMem
    have hexp := generalEllipticEnergy_add_smul hcoeff haSymm f
      (u : TauCeti.W1p volume Omega 2) (w : TauCeti.W1p volume Omega 2) t
    linarith [hle, hexp]
  · intro hu v hv
    obtain ⟨w, hwVal⟩ : ∃ w : TauCeti.W1p0 volume Omega 2,
        (w : TauCeti.W1p volume Omega 2) = v - (u : TauCeti.W1p volume Omega 2) :=
      ⟨⟨v - (u : TauCeti.W1p volume Omega 2),
        (TauCeti.w1p0Submodule volume Omega 2).toSubmodule.sub_mem hv u.2⟩, rfl⟩
    exact generalEllipticEnergy_le_add_of_weak hcoeff haSymm f
      (by rw [hwVal, add_sub_cancel])
      ((hu.energyFormH1_eq_dirichletForcing w).trans (TauCeti.PDE.dirichletForcing_apply f w))
      (hnonneg w)

/-- Existence and uniqueness of the minimizer of `generalEllipticEnergy` when `a` is symmetric and
uniformly elliptic and `c \ge c_0 > 0` is bounded (matching Section 1.6). -/
theorem existsUnique_isMinOn_generalEllipticEnergy_of_mass_lower_bound {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {lam Lam gamma c₀ : ℝ}
    (haEll : TauCeti.PDE.UniformlyEllipticOn
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (haMeas : AEStronglyMeasurable a
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (haSymm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), (a x).IsSymm)
    (hcMeas : AEStronglyMeasurable c
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hcBound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hcLower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), c₀ ≤ c x)
    (hc₀ : 0 < c₀)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! u : TauCeti.W1p0 volume Omega 2,
      IsMinOn (generalEllipticEnergy a c f)
        (TauCeti.w1p0Submodule volume Omega 2 : Set (TauCeti.W1p volume Omega 2))
        (u : TauCeti.W1p volume Omega 2) := by
  have hbMeas : AEStronglyMeasurable
      (0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    aestronglyMeasurable_const
  have hbBound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ‖(0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x‖ ≤ 0 :=
    fun _ _ ↦ by rw [Pi.zero_apply, norm_zero]
  have hcoeff := TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := Omega)
    (b := 0) (beta := 0) haEll.upper_nonneg haMeas hbMeas hcMeas
    (fun _x hx eta xi ↦ haEll.upper_bound hx eta xi) hbBound hcBound
  have hcoercive := TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_mass_lower_bound
    haEll haMeas hbMeas hcMeas hbBound hcBound hcLower
    (by have hpos := haEll.pos; nlinarith [hc₀, hpos]) hcoeff
  have hnonneg : ∀ w : TauCeti.W1p0 volume Omega 2,
      0 ≤ TauCeti.PDE.energyFormH1 a 0 c (w : TauCeti.W1p volume Omega 2)
        (w : TauCeti.W1p volume Omega 2) := fun w ↦ by
    obtain ⟨C, hC, hCbound⟩ := hcoercive
    have hw := hCbound w
    rw [TauCeti.PDE.energyFormH1L0_apply] at hw
    exact le_trans (mul_nonneg (mul_nonneg hC.le (norm_nonneg w)) (norm_nonneg w)) hw
  obtain ⟨u, hu, huniq⟩ := TauCeti.PDE.existsUnique_isWeakSolutionDirichlet hcoeff hcoercive f
  refine ⟨u, (isMinOn_generalEllipticEnergy_iff_isWeakSolutionDirichlet hcoeff haSymm hnonneg f
    u).mpr hu, fun v hv ↦ ?_⟩
  exact huniq v ((isMinOn_generalEllipticEnergy_iff_isWeakSolutionDirichlet hcoeff haSymm hnonneg f
    v).mp hv)

/-- Existence and uniqueness of the minimizer of `generalEllipticEnergy` on a bounded domain for
symmetric uniformly elliptic `a` and nonnegative bounded `c`. -/
theorem existsUnique_isMinOn_generalEllipticEnergy_of_isBounded {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {lam Lam gamma : ℝ}
    (haEll : TauCeti.PDE.UniformlyEllipticOn
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (haMeas : AEStronglyMeasurable a
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (haSymm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), (a x).IsSymm)
    (hcMeas : AEStronglyMeasurable c
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hcBound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hcNonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! u : TauCeti.W1p0 volume Omega 2,
      IsMinOn (generalEllipticEnergy a c f)
        (TauCeti.w1p0Submodule volume Omega 2 : Set (TauCeti.W1p volume Omega 2))
        (u : TauCeti.W1p volume Omega 2) := by
  obtain ⟨R, _, hball⟩ := hOmega.subset_ball_lt 0 0
  have hbMeas : AEStronglyMeasurable
      (0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    aestronglyMeasurable_const
  have hbBound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ‖(0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x‖ ≤ 0 :=
    fun _ _ ↦ by rw [Pi.zero_apply, norm_zero]
  have hcoeff := TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := Omega)
    (b := 0) (beta := 0) haEll.upper_nonneg haMeas hbMeas hcMeas
    (fun _x hx eta xi ↦ haEll.upper_bound hx eta xi) hbBound hcBound
  have hsmall : (0 : ℝ) * (2 * R) < lam := by rw [zero_mul]; exact haEll.pos
  have hnonneg : ∀ w : TauCeti.W1p0 volume Omega 2,
      0 ≤ TauCeti.PDE.energyFormH1 a 0 c (w : TauCeti.W1p volume Omega 2)
        (w : TauCeti.W1p volume Omega 2) := fun w ↦ by
    have hlow := TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_subset_ball
      haEll haMeas hbMeas hcMeas hbBound hcBound hcNonneg hball w.2
    have hpos := TauCeti.PDE.energyFormH1_poincare_constant_pos le_rfl (by linarith) hsmall
    exact le_trans (mul_nonneg hpos.le (sq_nonneg _)) hlow
  obtain ⟨u, hu, huniq⟩ :=
    TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball
      haEll haMeas hbMeas hcMeas hbBound hcBound hcNonneg hball hsmall f
  refine ⟨u, (isMinOn_generalEllipticEnergy_iff_isWeakSolutionDirichlet hcoeff haSymm hnonneg f
    u).mpr hu, fun v hv ↦ ?_⟩
  exact huniq v ((isMinOn_generalEllipticEnergy_iff_isWeakSolutionDirichlet hcoeff haSymm hnonneg f
    v).mp hv)

end GeneralEllipticVariational

end Papers.arxiv_2409_08362
