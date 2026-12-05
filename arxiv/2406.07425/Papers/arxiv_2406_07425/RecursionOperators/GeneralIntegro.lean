module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marianna Euler, Norbert Euler, "On
   2nd-order fully-nonlinear equations with links to 3rd-order fully-nonlinear equations",
   arXiv:2406.07425 (v1), https://arxiv.org/abs/2406.07425v1, DOI:
   https://doi.org/10.46298/ocnmp.13765. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07425.RecursionOperators.GeneralDiff

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# General Integro-Differential Recursion Operators

This module establishes the commutator expansion and sufficient/necessary local component
characterizations for first-order integro-differential recursion operators
$R[u] = G_1(u, u_x, u_{xx}) D_x + G_0(u, u_x, u_{xx}) + I(u, u_x, u_{xx}) D_x^{-1} \circ
\Lambda(u, u_x, u_{xx})$ in `arXiv:2406.07425v1` under standard Lean axioms:

- the nonlocal local-component residual `integroCommCoeff0`, the symmetry residual
  `integroSymmResidual`, and the cosymmetry residual `integroCosymmResidual`;
- the exact commutator identity `integroRecursion_commutator_eq` obtained by integrating by parts on
  $x_0..x$ for variations $\psi$ satisfying $\psi(x_0) = \psi'(x_0) = 0$;
- sufficiency `isIntegroRecursionOpOn_of_components` and necessity
  `isIntegroRecursionOpOn_imp_local_coeffs` on open jet domains $U \subseteq \mathbb{R}^3$.

## Main declarations

- `Papers.arxiv_2406_07425.integroCommCoeff0`, `Papers.arxiv_2406_07425.integroSymmResidual`,
  `Papers.arxiv_2406_07425.integroCosymmResidual`
- `Papers.arxiv_2406_07425.integroRecursion_commutator_eq`,
  `Papers.arxiv_2406_07425.isIntegroRecursionOpOn_of_components`,
  `Papers.arxiv_2406_07425.isIntegroRecursionOpOn_imp_local_coeffs`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v1`), Section 2, lines 514–525: commutator condition $[L_E, R[u]]
  = \left. D_t R \right|_{E=0}$
  expanded via integration by parts into `integroCommCoeff0`, `integroSymmResidual`,
  `integroCosymmResidual`, `isIntegroRecursionOpOn_of_components`, and
  `isIntegroRecursionOpOn_imp_local_coeffs`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_07425

open Set MeasureTheory intervalIntegral

/-! ### Nonlocal commutator coefficient, symmetry residual, and cosymmetry residual -/

/-- Local coefficient of $\psi(x)$ in
$[F_*[u], R_{x_0}[u]](\psi)(x) - (\left. D_t R_{x_0} \right|_{E=0}[u])(\psi)(x)$
for an integro-differential operator $R = G_1 D_x + G_0 + I D_x^{-1} \circ \Lambda$. -/
noncomputable def integroCommCoeff0 (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp)
    (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  diffCommCoeff0 F ⟨R.g1, R.g0⟩ u x +
    2 * partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) *
      deriv (fun y ↦ evalSecondOrder R.symmFactor u y * evalSecondOrder R.cosymmFactor u y) x +
    evalSecondOrder R.symmFactor u x * evalSecondOrder R.cosymmFactor u x *
      deriv (fun y ↦ partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) x

theorem integroCommCoeff0_def (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp) (u : ℝ → ℝ) :
    integroCommCoeff0 F R u = fun x ↦
      diffCommCoeff0 F ⟨R.g1, R.g0⟩ u x +
        2 * partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) *
          deriv (fun y ↦ evalSecondOrder R.symmFactor u y *
            evalSecondOrder R.cosymmFactor u y) x +
        evalSecondOrder R.symmFactor u x * evalSecondOrder R.cosymmFactor u x *
          deriv (fun y ↦ partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) x := by
  rfl

@[simp, grind =]
theorem integroCommCoeff0_apply (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp) (u : ℝ → ℝ) (x : ℝ) :
    integroCommCoeff0 F R u x =
      diffCommCoeff0 F ⟨R.g1, R.g0⟩ u x +
        2 * partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) *
          deriv (fun y ↦ evalSecondOrder R.symmFactor u y *
            evalSecondOrder R.cosymmFactor u y) x +
        evalSecondOrder R.symmFactor u x * evalSecondOrder R.cosymmFactor u x *
          deriv (fun y ↦ partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) x := by
  rfl

/-- Symmetry condition residual $\left. D_t I \right|_{E=0}[u] - F_*[u](I[u])$ for the outer
nonlocal factor $I$ of an integro-differential recursion operator. -/
noncomputable def integroSymmResidual (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp)
    (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  dtAlongFlow2 F R.symmFactor u x - frechetDeriv2 F u (evalSecondOrder R.symmFactor u) x

theorem integroSymmResidual_def (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp) (u : ℝ → ℝ) :
    integroSymmResidual F R u = fun x ↦
      dtAlongFlow2 F R.symmFactor u x - frechetDeriv2 F u (evalSecondOrder R.symmFactor u) x := by
  rfl

@[simp, grind =]
theorem integroSymmResidual_apply (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp) (u : ℝ → ℝ) (x : ℝ) :
    integroSymmResidual F R u x =
      dtAlongFlow2 F R.symmFactor u x - frechetDeriv2 F u (evalSecondOrder R.symmFactor u) x := by
  rfl

/-- Cosymmetry condition residual $\left. D_t \Lambda \right|_{E=0}[u] + (F_*[u])^*(\Lambda[u])$
for the inner nonlocal factor $\Lambda$ of an integro-differential recursion operator. -/
noncomputable def integroCosymmResidual (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp)
    (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  dtAlongFlow2 F R.cosymmFactor u s +
    iteratedDeriv 2 (fun y ↦ evalSecondOrder R.cosymmFactor u y *
      partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) s -
    deriv (fun y ↦ evalSecondOrder R.cosymmFactor u y *
      partialUx F (u y) (deriv u y) (iteratedDeriv 2 u y)) s +
    evalSecondOrder R.cosymmFactor u s *
      partialU F (u s) (deriv u s) (iteratedDeriv 2 u s)

theorem integroCosymmResidual_def (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp) (u : ℝ → ℝ) :
    integroCosymmResidual F R u = fun s ↦
      dtAlongFlow2 F R.cosymmFactor u s +
        iteratedDeriv 2 (fun y ↦ evalSecondOrder R.cosymmFactor u y *
          partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) s -
        deriv (fun y ↦ evalSecondOrder R.cosymmFactor u y *
          partialUx F (u y) (deriv u y) (iteratedDeriv 2 u y)) s +
        evalSecondOrder R.cosymmFactor u s *
          partialU F (u s) (deriv u s) (iteratedDeriv 2 u s) := by
  rfl

@[simp, grind =]
theorem integroCosymmResidual_apply (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp) (u : ℝ → ℝ) (s : ℝ) :
    integroCosymmResidual F R u s =
      dtAlongFlow2 F R.cosymmFactor u s +
        iteratedDeriv 2 (fun y ↦ evalSecondOrder R.cosymmFactor u y *
          partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) s -
        deriv (fun y ↦ evalSecondOrder R.cosymmFactor u y *
          partialUx F (u y) (deriv u y) (iteratedDeriv 2 u y)) s +
        evalSecondOrder R.cosymmFactor u s *
          partialU F (u s) (deriv u s) (iteratedDeriv 2 u s) := by
  rfl

/-! ### Private calculus, continuity, and test-bump helpers -/

private theorem contDiffAt_deriv_of_succ {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (deriv f) x := by
  rw [show deriv f = fun y ↦ fderiv ℝ f y 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
  exact (hf.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const

private theorem contDiffAt_iteratedDeriv2_of_add2 {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (n + 2) f x) : ContDiffAt ℝ n (iteratedDeriv 2 f) x := by
  rw [show iteratedDeriv 2 f = deriv (deriv f) from
    funext fun y ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  exact contDiffAt_deriv_of_succ (contDiffAt_deriv_of_succ hf)

private theorem deriv_mul_at {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x) :
    deriv (fun y ↦ a y * b y) x = deriv a x * b x + a x * deriv b x :=
  (((ha.differentiableAt (by norm_num)).hasDerivAt).mul
    ((hb.differentiableAt (by norm_num)).hasDerivAt)).deriv

private theorem deriv_add_at {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x) :
    deriv (fun y ↦ a y + b y) x = deriv a x + deriv b x :=
  (((ha.differentiableAt (by norm_num)).hasDerivAt).add
    ((hb.differentiableAt (by norm_num)).hasDerivAt)).deriv

private theorem iteratedDeriv2_add_at {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) :
    iteratedDeriv 2 (fun y ↦ a y + b y) x = iteratedDeriv 2 a x + iteratedDeriv 2 b x := by
  have hev : deriv (fun y ↦ a y + b y) =ᶠ[nhds x] fun y ↦ deriv a y + deriv b y := by
    filter_upwards [ha.eventually (by norm_num), hb.eventually (by norm_num)] with y hya hyb
    exact deriv_add_at (hya.of_le (by norm_num)) (hyb.of_le (by norm_num))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    deriv_add_at (contDiffAt_deriv_of_succ ha) (contDiffAt_deriv_of_succ hb),
    show deriv (deriv a) x = iteratedDeriv 2 a x by rw [iteratedDeriv_succ, iteratedDeriv_one],
    show deriv (deriv b) x = iteratedDeriv 2 b x by rw [iteratedDeriv_succ, iteratedDeriv_one]]

private theorem continuousOn_dtAlongFlow2 {F G : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ} {J : Set ℝ}
    (hu : ContDiff ℝ 4 u)
    (hF : ∀ s ∈ J, ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2)
      (u s, deriv u s, iteratedDeriv 2 u s))
    (hG : ∀ s ∈ J, ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2)
      (u s, deriv u s, iteratedDeriv 2 u s)) :
    ContinuousOn (dtAlongFlow2 F G u) J := fun s hs ↦ by
  have hu2 : ContDiffAt ℝ (↑(0 : ℕ) + 2) u s := hu.contDiffAt.of_le (by norm_num)
  have hF0 := contDiffAt_evalSecondOrder (hF s hs) hu.contDiffAt
  have hc :=
    (((contDiffAt_evalSecondOrder (contDiffAt_partialU (hG s hs)) hu2).continuousAt.mul
        hF0.continuousAt).add
      ((contDiffAt_evalSecondOrder (contDiffAt_partialUx (hG s hs)) hu2).continuousAt.mul
        (contDiffAt_deriv_of_succ hF0).continuousAt)).add
    ((contDiffAt_evalSecondOrder (contDiffAt_partialUxx (hG s hs)) hu2).continuousAt.mul
      (contDiffAt_iteratedDeriv2_of_add2 hF0).continuousAt)
  rw [show dtAlongFlow2 F G u = fun y ↦
      evalSecondOrder (partialU G) u y * evalSecondOrder F u y +
        evalSecondOrder (partialUx G) u y * deriv (evalSecondOrder F u) y +
        evalSecondOrder (partialUxx G) u y * iteratedDeriv 2 (evalSecondOrder F u) y from
    funext fun y ↦ by simp [dtAlongFlow2_apply, evalSecondOrder_apply]]
  exact hc.continuousWithinAt

private theorem integroRecursion_commutator_eq' (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp)
    {u ψ : ℝ → ℝ} (hu : ContDiff ℝ 4 u) (hψ : ContDiff ℝ 3 ψ)
    {x₀ x : ℝ} (hψ0 : ψ x₀ = 0) (hψ1 : deriv ψ x₀ = 0)
    (hF : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)
      (u s, deriv u s, iteratedDeriv 2 u s))
    (hFuxx : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ partialUxx F p.1 p.2.1 p.2.2)
      (u s, deriv u s, iteratedDeriv 2 u s))
    (hg1 : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ R.g1 p.1 p.2.1 p.2.2)
      (u s, deriv u s, iteratedDeriv 2 u s))
    (hg0 : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ R.g0 p.1 p.2.1 p.2.2)
      (u s, deriv u s, iteratedDeriv 2 u s))
    (hI : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ R.symmFactor p.1 p.2.1 p.2.2)
      (u s, deriv u s, iteratedDeriv 2 u s))
    (hLam : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ R.cosymmFactor p.1 p.2.1 p.2.2)
      (u s, deriv u s, iteratedDeriv 2 u s)) :
    frechetDeriv2 F u (R.applyAt u x₀ ψ) x - R.applyAt u x₀ (frechetDeriv2 F u ψ) x -
        R.dtApplyAt F u x₀ ψ x =
      diffCommCoeff2 F ⟨R.g1, R.g0⟩ u x * iteratedDeriv 2 ψ x +
        diffCommCoeff1 F ⟨R.g1, R.g0⟩ u x * deriv ψ x + integroCommCoeff0 F R u x * ψ x -
        integroSymmResidual F R u x * (∫ s in x₀..x, evalSecondOrder R.cosymmFactor u s * ψ s) -
        evalSecondOrder R.symmFactor u x * (∫ s in x₀..x, integroCosymmResidual F R u s * ψ s) := by
  let Rdiff : FirstOrderDiffOp := ⟨R.g1, R.g0⟩
  let Iu := evalSecondOrder R.symmFactor u
  let Lamu := evalSecondOrder R.cosymmFactor u
  let Fu := evalSecondOrder (partialU F) u
  let Fux := evalSecondOrder (partialUx F) u
  let Fuxx := evalSecondOrder (partialUxx F) u
  have hx_mem : x ∈ uIcc x₀ x := right_mem_uIcc
  have hIu : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 2 Iu s :=
    fun s hs ↦ contDiffAt_evalSecondOrder (hI s hs) hu.contDiffAt
  have hLamu : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 2 Lamu s :=
    fun s hs ↦ contDiffAt_evalSecondOrder (hLam s hs) hu.contDiffAt
  have hFu : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 1 Fu s := fun s hs ↦
    contDiffAt_evalSecondOrder (contDiffAt_partialU (hF s hs))
      (hu.contDiffAt (x := s) |>.of_le (by norm_num))
  have hFux : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 1 Fux s := fun s hs ↦
    contDiffAt_evalSecondOrder (contDiffAt_partialUx (hF s hs))
      (hu.contDiffAt (x := s) |>.of_le (by norm_num))
  have hFuxx : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 2 Fuxx s :=
    fun s hs ↦ contDiffAt_evalSecondOrder (hFuxx s hs) hu.contDiffAt
  have hcd_ev : ∀ {f f' : ℝ → ℝ} {y : ℝ} {n : ℕ},
      (∀ᶠ z in nhds y, HasDerivAt f (f' z) z) → ContDiffAt ℝ n f' y →
      ContDiffAt ℝ (n + 1) f y := by
    intro f f' y n hd hf'
    rw [contDiffAt_succ_iff_hasFDerivAt]
    obtain ⟨t, ht1, ht2, ht3⟩ := eventually_nhds_iff.mp hd
    refine ⟨_, ⟨t, ht2.mem_nhds ht3, fun z hz ↦ (ht1 z hz).hasFDerivAt⟩, ?_⟩
    rw [show (fun z ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' z)) =
      fun z ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' z) from funext fun z ↦ by ext; simp]
    exact contDiffAt_const.smulRight hf'
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hψ1_cd : ContDiff ℝ 2 (deriv ψ) :=
    (contDiff_succ_iff_deriv.mp (by exact_mod_cast hψ : ContDiff ℝ ((2 : ℕ∞) + 1) ψ)).2.2
  let S : ℝ → ℝ := fun y ↦ ∫ s in x₀..y, Lamu s * ψ s
  have hLamu_contOn : ContinuousOn Lamu (uIcc x₀ x) :=
    fun s hs ↦ (hLamu s hs).continuousAt.continuousWithinAt
  have hLamuψ_contOn : ContinuousOn (fun s ↦ Lamu s * ψ s) (uIcc x₀ x) :=
    hLamu_contOn.mul hψ.continuous.continuousOn
  obtain ⟨δ, hδ0, hδ_lam⟩ :=
    Metric.eventually_nhds_iff_ball.mp ((hLamu x hx_mem).eventually (by norm_num))
  have hball_cont : ContinuousOn (fun s ↦ Lamu s * ψ s) (Metric.ball x δ) :=
    fun s hs ↦ ((hδ_lam s hs).continuousAt.mul hψ.continuous.continuousAt).continuousWithinAt
  have hS_d1_ball : ∀ y ∈ Metric.ball x δ, HasDerivAt S (Lamu y * ψ y) y := by
    intro y hy
    refine ((integral_hasDerivAt_right
      (hball_cont.mono ((convex_ball x δ).ordConnected.uIcc_subset
        (Metric.mem_ball_self hδ0) hy)).intervalIntegrable
      (hball_cont.stronglyMeasurableAtFilter Metric.isOpen_ball y hy)
      ((hδ_lam y hy).continuousAt.mul hψ.continuous.continuousAt)).const_add
        (S x)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    exact (integral_add_adjacent_intervals hLamuψ_contOn.intervalIntegrable
      (hball_cont.mono ((convex_ball x δ).ordConnected.uIcc_subset
        (Metric.mem_ball_self hδ0) hz)).intervalIntegrable).symm
  have hS_d1 : HasDerivAt S (Lamu x * ψ x) x := hS_d1_ball x (Metric.mem_ball_self hδ0)
  have hIS_d1_ev : deriv (fun y ↦ Iu y * S y) =ᶠ[nhds x]
      fun y ↦ deriv Iu y * S y + Iu y * (Lamu y * ψ y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ0),
      (hIu x hx_mem).eventually (by norm_num)] with y hy hyIu
    exact (((hyIu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      (by norm_num)).hasDerivAt.mul (hS_d1_ball y hy)).deriv
  have hS_cd1 : ContDiffAt ℝ 1 S x := hcd_ev
    (by filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ0)] with y hy
        exact hS_d1_ball y hy)
    (((hLamu x hx_mem).of_le (by norm_num)).mul ((hψ2.contDiffAt (x := x)).of_le (by norm_num)))
  have hIu' := contDiffAt_deriv_of_succ (hIu x hx_mem)
  have hIu0 := (hIu x hx_mem).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hLamu0 := (hLamu x hx_mem).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hψ0_1 := (hψ2.contDiffAt (x := x)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hIS_d2 : iteratedDeriv 2 (fun y ↦ Iu y * S y) x =
      iteratedDeriv 2 Iu x * S x + 2 * deriv Iu x * (Lamu x * ψ x) +
        Iu x * (deriv Lamu x * ψ x + Lamu x * deriv ψ x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hIS_d1_ev.deriv_eq,
      deriv_add_at (hIu'.mul hS_cd1) (hIu0.mul (hLamu0.mul hψ0_1)),
      deriv_mul_at hIu' hS_cd1, deriv_mul_at hIu0 (hLamu0.mul hψ0_1),
      deriv_mul_at hLamu0 hψ0_1, hS_d1.deriv,
      show deriv (deriv Iu) x = iteratedDeriv 2 Iu x by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    ring
  have hFlin_split : frechetDeriv2 F u (R.applyAt u x₀ ψ) x =
      frechetDeriv2 F u (Rdiff.apply u ψ) x + frechetDeriv2 F u (fun y ↦ Iu y * S y) x := by
    have hRdiff_cd : ContDiffAt ℝ 2 (Rdiff.apply u ψ) x := by
      rw [FirstOrderDiffOp.apply_def]
      exact ((contDiffAt_evalSecondOrder (hg1 x hx_mem) hu.contDiffAt).mul hψ1_cd.contDiffAt).add
        ((contDiffAt_evalSecondOrder (hg0 x hx_mem) hu.contDiffAt).mul hψ2.contDiffAt)
    have hIS_cd : ContDiffAt ℝ 2 (fun y ↦ Iu y * S y) x := by
      refine hcd_ev ?_ ((hIu'.mul hS_cd1).add (hIu0.mul (hLamu0.mul hψ0_1)))
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ0),
        (hIu x hx_mem).eventually (by norm_num)] with y hy hyIu
      exact ((hyIu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
        (by norm_num)).hasDerivAt.mul (hS_d1_ball y hy)
    rw [show R.applyAt u x₀ ψ = fun y ↦ Rdiff.apply u ψ y + Iu y * S y from
      funext fun y ↦ by simp [IntegroDiffOp.applyAt_eval, FirstOrderDiffOp.apply_eval,
        Rdiff, Iu, Lamu, S]]
    simp only [frechetDeriv2_apply]
    rw [deriv_add_at (hRdiff_cd.of_le (by norm_num)) (hIS_cd.of_le (by norm_num)),
      iteratedDeriv2_add_at hRdiff_cd hIS_cd]
    ring
  let A₀ := fun s ↦ Lamu s * Fu s
  let A₁ := fun s ↦ Lamu s * Fux s
  let A₂ := fun s ↦ Lamu s * Fuxx s
  have hA₁ : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 1 A₁ s :=
    fun s hs ↦ ((hLamu s hs).of_le (by norm_num)).mul (hFux s hs)
  have hA₂ : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 2 A₂ s := fun s hs ↦ (hLamu s hs).mul (hFuxx s hs)
  have hA₁' : ContinuousOn (deriv A₁) (uIcc x₀ x) :=
    fun s hs ↦ (contDiffAt_deriv_of_succ (hA₁ s hs)).continuousAt.continuousWithinAt
  have hA₂' : ContinuousOn (deriv A₂) (uIcc x₀ x) :=
    fun s hs ↦ (contDiffAt_deriv_of_succ (hA₂ s hs)).continuousAt.continuousWithinAt
  have hA₂'' : ContinuousOn (iteratedDeriv 2 A₂) (uIcc x₀ x) :=
    fun s hs ↦ (contDiffAt_iteratedDeriv2_of_add2 (hA₂ s hs)).continuousAt.continuousWithinAt
  have hibp1 : ∫ s in x₀..x, A₁ s * deriv ψ s = A₁ x * ψ x - ∫ s in x₀..x, deriv A₁ s * ψ s := by
    have h2 := integral_mul_deriv_eq_deriv_mul
      (fun s hs ↦ ((hA₁ s hs).differentiableAt (by norm_num)).hasDerivAt)
      (fun s _ ↦ ((hψ.differentiable (by norm_num) s).hasDerivAt))
      hA₁'.intervalIntegrable (hψ1_cd.continuous.intervalIntegrable x₀ x)
    rwa [hψ0, mul_zero, sub_zero] at h2
  have hibp2 : ∫ s in x₀..x, A₂ s * iteratedDeriv 2 ψ s =
      A₂ x * deriv ψ x - deriv A₂ x * ψ x + ∫ s in x₀..x, iteratedDeriv 2 A₂ s * ψ s := by
    have hψ2_cd : ContDiff ℝ 1 (iteratedDeriv 2 ψ) := by
      rw [show iteratedDeriv 2 ψ = deriv (deriv ψ) from
        funext fun y ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (contDiff_succ_iff_deriv.mp
        (by exact_mod_cast hψ1_cd : ContDiff ℝ ((1 : ℕ∞) + 1) (deriv ψ))).2.2
    have step1 := integral_mul_deriv_eq_deriv_mul
      (fun s hs ↦ ((hA₂ s hs).differentiableAt (by norm_num)).hasDerivAt)
      (fun s _ ↦ by
        have hd := (hψ1_cd.differentiable (by norm_num) s).hasDerivAt
        rwa [← iteratedDeriv_one, ← iteratedDeriv_succ] at hd)
      hA₂'.intervalIntegrable (hψ2_cd.continuous.intervalIntegrable x₀ x)
    have step2 := integral_mul_deriv_eq_deriv_mul
      (fun s hs ↦ by
        have hd := ((contDiffAt_deriv_of_succ (hA₂ s hs)).differentiableAt (by norm_num)).hasDerivAt
        rwa [← iteratedDeriv_one, ← iteratedDeriv_succ] at hd)
      (fun s _ ↦ ((hψ.differentiable (by norm_num) s).hasDerivAt))
      hA₂''.intervalIntegrable (hψ1_cd.continuous.intervalIntegrable x₀ x)
    simp only [iteratedDeriv_one, hψ1, hψ0, mul_zero, sub_zero] at step1 step2
    rw [step1, step2]
    ring
  have hFu_c : ContinuousOn Fu (uIcc x₀ x) := fun s hs ↦ (hFu s hs).continuousAt.continuousWithinAt
  have h_int_ψ : ∀ {g : ℝ → ℝ}, ContinuousOn g (uIcc x₀ x) →
      IntervalIntegrable (fun s ↦ g s * ψ s) volume x₀ x :=
    fun hg ↦ (hg.mul hψ.continuous.continuousOn).intervalIntegrable
  have hA₀_c : ContinuousOn A₀ (uIcc x₀ x) := hLamu_contOn.mul hFu_c
  have hint_expand : ∫ s in x₀..x, Lamu s * frechetDeriv2 F u ψ s =
      A₂ x * deriv ψ x + (A₁ x - deriv A₂ x) * ψ x +
        ∫ s in x₀..x, (A₀ s - deriv A₁ s + iteratedDeriv 2 A₂ s) * ψ s := by
    have hi0 := h_int_ψ hA₀_c
    have hi1 : IntervalIntegrable (fun s ↦ A₁ s * deriv ψ s) volume x₀ x :=
      (ContinuousOn.mul (fun s hs ↦ (hA₁ s hs).continuousAt.continuousWithinAt)
        hψ1_cd.continuous.continuousOn).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦ A₂ s * iteratedDeriv 2 ψ s) volume x₀ x :=
      (ContinuousOn.mul (fun s hs ↦ (hA₂ s hs).continuousAt.continuousWithinAt)
        (fun s _ ↦ (contDiffAt_iteratedDeriv2_of_add2
          (hψ.contDiffAt (x := s))).continuousAt.continuousWithinAt)).intervalIntegrable
    rw [show (fun s ↦ Lamu s * frechetDeriv2 F u ψ s) =
          fun s ↦ (A₀ s * ψ s + A₁ s * deriv ψ s) + A₂ s * iteratedDeriv 2 ψ s from
        funext fun s ↦ by
          simp only [frechetDeriv2_apply, A₀, A₁, A₂, Fu, Fux, Fuxx, evalSecondOrder_apply]; ring,
      integral_add (hi0.add hi1) hi2, integral_add hi0 hi1, hibp1, hibp2,
      show (∫ s in x₀..x, (A₀ s - deriv A₁ s + iteratedDeriv 2 A₂ s) * ψ s) =
          ∫ s in x₀..x, (A₀ s * ψ s - deriv A₁ s * ψ s + iteratedDeriv 2 A₂ s * ψ s) from
        integral_congr fun s _ ↦ by ring,
      integral_add (hi0.sub (h_int_ψ hA₁')) (h_int_ψ hA₂''), integral_sub hi0 (h_int_ψ hA₁')]
    linarith
  have hdiff :=
    diffRecursion_commutator_eq F Rdiff hu hψ (hF x hx_mem) (hg1 x hx_mem) (hg0 x hx_mem)
  have hint_cosymm : (∫ s in x₀..x, dtAlongFlow2 F R.cosymmFactor u s * ψ s) +
      (∫ s in x₀..x, (A₀ s - deriv A₁ s + iteratedDeriv 2 A₂ s) * ψ s) =
      ∫ s in x₀..x, integroCosymmResidual F R u s * ψ s := by
    have hadj_c : ContinuousOn (fun s ↦ A₀ s - deriv A₁ s + iteratedDeriv 2 A₂ s) (uIcc x₀ x) :=
      (hA₀_c.sub hA₁').add hA₂''
    rw [← integral_add (h_int_ψ (continuousOn_dtAlongFlow2 hu hF fun s hs ↦
          (hLam s hs).of_le (by norm_num))) (h_int_ψ hadj_c)]
    exact integral_congr fun s _ ↦ by
      simp only [integroCosymmResidual_apply, A₀, A₁, A₂, Lamu, Fu, Fux, Fuxx,
        evalSecondOrder_apply]
      ring
  rw [hFlin_split, IntegroDiffOp.applyAt_eval, IntegroDiffOp.dtApplyAt_eval, hint_expand]
  simp only [frechetDeriv2_apply, FirstOrderDiffOp.apply_eval, FirstOrderDiffOp.dtApply_eval,
    integroCommCoeff0_apply, integroSymmResidual_apply, Rdiff] at hdiff ⊢
  rw [hIS_d1_ev.eq_of_nhds, hIS_d2,
    show (∫ s in x₀..x, evalSecondOrder R.cosymmFactor u s * ψ s) = S x from rfl,
    show evalSecondOrder R.symmFactor u = Iu from rfl,
    show evalSecondOrder R.cosymmFactor u = Lamu from rfl,
    show (fun y ↦ partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) = Fuxx from
      funext fun y ↦ (evalSecondOrder_apply _ u y).symm,
    show A₁ x = Lamu x * Fux x from rfl, show A₂ x = Lamu x * Fuxx x from rfl,
    deriv_mul_at ((hIu x hx_mem).of_le (by norm_num)) ((hLamu x hx_mem).of_le (by norm_num)),
    deriv_mul_at ((hLamu x hx_mem).of_le (by norm_num)) ((hFuxx x hx_mem).of_le (by norm_num))]
  simp only [Fux, Fuxx, evalSecondOrder_apply] at hdiff ⊢
  linear_combination hdiff - Iu x * hint_cosymm

private theorem isIntegroRecursionOpOn_of_components' (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp)
    (U : Set (ℝ × ℝ × ℝ))
    (hF : ∀ p ∈ U, ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p)
    (hFuxx : ∀ p ∈ U, ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ partialUxx F q.1 q.2.1 q.2.2) p)
    (hg1 : ∀ p ∈ U, ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ R.g1 q.1 q.2.1 q.2.2) p)
    (hg0 : ∀ p ∈ U, ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ R.g0 q.1 q.2.1 q.2.2) p)
    (hI : ∀ p ∈ U, ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ R.symmFactor q.1 q.2.1 q.2.2) p)
    (hLam : ∀ p ∈ U, ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ R.cosymmFactor q.1 q.2.1 q.2.2) p)
    (hcond : ∀ u : ℝ → ℝ, ContDiff ℝ 4 u → ∀ x : ℝ, (u x, deriv u x, iteratedDeriv 2 u x) ∈ U →
      diffCommCoeff2 F ⟨R.g1, R.g0⟩ u x = 0 ∧ diffCommCoeff1 F ⟨R.g1, R.g0⟩ u x = 0 ∧
        integroCommCoeff0 F R u x = 0 ∧ integroSymmResidual F R u x = 0 ∧
        integroCosymmResidual F R u x = 0) :
    IsIntegroRecursionOpOn F R U := by
  rw [isIntegroRecursionOpOn_iff]
  intro J _ hJ u hu huU x₀ hx₀ x hx ψ hψ hψ0 hψ1
  obtain ⟨hc2, hc1, hc0, hsym, _⟩ := hcond u hu x (huU x hx)
  have hsub : ∀ s ∈ uIcc x₀ x, (u s, deriv u s, iteratedDeriv 2 u s) ∈ U :=
    fun s hs ↦ huU s (hJ.uIcc_subset hx₀ hx hs)
  have hcomm := @integroRecursion_commutator_eq' F R u ψ hu hψ x₀ x hψ0 hψ1
    (fun s hs ↦ hF _ (hsub s hs)) (fun s hs ↦ hFuxx _ (hsub s hs))
    (fun s hs ↦ hg1 _ (hsub s hs)) (fun s hs ↦ hg0 _ (hsub s hs))
    (fun s hs ↦ hI _ (hsub s hs)) (fun s hs ↦ hLam _ (hsub s hs))
  have hcosym_int : (∫ s in x₀..x, integroCosymmResidual F R u s * ψ s) = 0 := by
    rw [integral_congr fun s hs ↦ by
        obtain ⟨_, _, _, _, hcos⟩ := hcond u hu s (hsub s hs)
        rw [hcos, zero_mul],
      intervalIntegral.integral_zero]
  rw [hc2, hc1, hc0, hsym, hcosym_int] at hcomm
  linarith

private theorem abs_le_of_forall_pos_le {a K : ℝ} (hK : 0 ≤ K)
    (h : ∀ ε : ℝ, 0 < ε → |a| ≤ K * ε) : a = 0 := by
  by_contra ha
  set ε := |a| / (K + 1)
  have h1 := h ε (div_pos (abs_pos.mpr ha) (by linarith))
  have h2 : K * ε < |a| := by
    dsimp only [ε]
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith [abs_pos.mpr ha]
  linarith

private noncomputable def quadTest (x₀ c s : ℝ) : ℝ := (s - x₀) ^ 2 * c

private theorem contDiff_quadTest (x₀ c : ℝ) : ContDiff ℝ 3 (quadTest x₀ c) := by
  rw [show quadTest x₀ c = fun s ↦ (s - x₀) ^ 2 * c from rfl]
  fun_prop

private theorem deriv_quadTest (x₀ c s : ℝ) : deriv (quadTest x₀ c) s = 2 * (s - x₀) * c :=
  (((hasDerivAt_id' s).sub_const x₀).pow 2 |>.mul_const c |>.congr_deriv (by ring)).deriv

private theorem iteratedDeriv2_quadTest (x₀ c s : ℝ) :
    iteratedDeriv 2 (quadTest x₀ c) s = 2 * c := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (quadTest x₀ c) = fun y ↦ 2 * (y - x₀) * c from funext (deriv_quadTest x₀ c)]
  exact (((((hasDerivAt_id' s).sub_const x₀).const_mul 2).mul_const c).congr_deriv
    (by ring)).deriv

private theorem integral_quadTest (x₀ c x : ℝ) :
    ∫ s in x₀..x, quadTest x₀ c s = (x - x₀) ^ 3 * c / 3 := by
  simpa using integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ (((((hasDerivAt_id' s).sub_const x₀).pow 3).mul_const c).div_const 3).congr_deriv
      (by dsimp only [quadTest]; ring))
    ((contDiff_quadTest x₀ c).continuous.intervalIntegrable x₀ x)

private theorem abs_integral_mul_quadTest_le {f : ℝ → ℝ} {x δ ε c M : ℝ}
    (hε0 : 0 < ε) (hεδ : ε ≤ δ) (hM : 0 ≤ M) (hfM : ∀ s ∈ uIcc (x - δ) x, |f s| ≤ M) :
    |∫ s in (x - ε)..x, f s * quadTest (x - ε) c s| ≤ M * |c| * ε ^ 3 := by
  have hsub : uIoc (x - ε) x ⊆ uIcc (x - δ) x := fun s hs ↦ by
    rw [uIoc_of_le (by linarith)] at hs
    rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith [hs.1], hs.2⟩
  have hbound : ∀ s ∈ uIoc (x - ε) x, ‖f s * quadTest (x - ε) c s‖ ≤ M * (ε ^ 2 * |c|) := by
    intro s hs
    have hsIcc := hsub hs
    rw [uIoc_of_le (by linarith)] at hs
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hfM s hsIcc) ?_ (abs_nonneg _) hM
    dsimp only [quadTest]
    rw [abs_mul, abs_pow, abs_of_nonneg (by linarith [hs.1])]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [hs.1]) (by linarith [hs.2]) 2) (abs_nonneg c)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x - (x - ε))] at hint
  calc |∫ s in (x - ε)..x, f s * quadTest (x - ε) c s|
      ≤ M * (ε ^ 2 * |c|) * (x - (x - ε)) := hint
    _ = M * |c| * ε ^ 3 := by ring

private theorem isIntegroRecursionOpOn_imp_local_coeffs' (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp)
    (U : Set (ℝ × ℝ × ℝ)) (hU : IsOpen U)
    (hF : ∀ p ∈ U, ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p)
    (hFuxx : ∀ p ∈ U, ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ partialUxx F q.1 q.2.1 q.2.2) p)
    (hg1 : ∀ p ∈ U, ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ R.g1 q.1 q.2.1 q.2.2) p)
    (hg0 : ∀ p ∈ U, ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ R.g0 q.1 q.2.1 q.2.2) p)
    (hI : ∀ p ∈ U, ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ R.symmFactor q.1 q.2.1 q.2.2) p)
    (hLam : ∀ p ∈ U, ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ R.cosymmFactor q.1 q.2.1 q.2.2) p)
    (hR : IsIntegroRecursionOpOn F R U) {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u) {x : ℝ}
    (hxU : (u x, deriv u x, iteratedDeriv 2 u x) ∈ U) :
    diffCommCoeff2 F ⟨R.g1, R.g0⟩ u x = 0 ∧ diffCommCoeff1 F ⟨R.g1, R.g0⟩ u x = 0 ∧
      integroCommCoeff0 F R u x = 0 ∧
      integroSymmResidual F R u x * evalSecondOrder R.cosymmFactor u x +
        evalSecondOrder R.symmFactor u x * integroCosymmResidual F R u x = 0 := by
  have hjet_cont : Continuous (fun s ↦ (u s, deriv u s, iteratedDeriv 2 u s)) := by
    have hu1 : ContDiff ℝ 3 (deriv u) :=
      (contDiff_succ_iff_deriv.mp (by exact_mod_cast hu : ContDiff ℝ ((3 : ℕ∞) + 1) u)).2.2
    have hu2 : ContDiff ℝ 2 (iteratedDeriv 2 u) := by
      rw [show iteratedDeriv 2 u = deriv (deriv u) from
        funext fun y ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (contDiff_succ_iff_deriv.mp
        (by exact_mod_cast hu1 : ContDiff ℝ ((2 : ℕ∞) + 1) (deriv u))).2.2
    exact hu.continuous.prodMk (hu1.continuous.prodMk hu2.continuous)
  obtain ⟨δ, hδ0, hδU⟩ := Metric.isOpen_iff.mp (hU.preimage hjet_cont) x hxU
  let J := Metric.ball x δ
  have hJU : ∀ s ∈ J, (u s, deriv u s, iteratedDeriv 2 u s) ∈ U := fun s hs ↦ hδU hs
  let Lamu := evalSecondOrder R.cosymmFactor u
  let cosymm := integroCosymmResidual F R u
  have hLamu_cont : ContinuousOn Lamu J := fun s hs ↦
    (contDiffAt_evalSecondOrder (hLam _ (hJU s hs)) hu.contDiffAt).continuousAt.continuousWithinAt
  have hcosymm_cont : ContinuousOn cosymm J := by
    have hdt := continuousOn_dtAlongFlow2 hu (fun s hs ↦ hF _ (hJU s hs))
      (fun s hs ↦ (hLam _ (hJU s hs)).of_le (by norm_num))
    intro s hs
    have hFs := hF _ (hJU s hs)
    have hL2 := contDiffAt_evalSecondOrder (hLam _ (hJU s hs)) hu.contDiffAt
    have hu3 := hu.contDiffAt (x := s) |>.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
    rw [show cosymm = fun y ↦ dtAlongFlow2 F R.cosymmFactor u y +
        iteratedDeriv 2 (fun z ↦ Lamu z * evalSecondOrder (partialUxx F) u z) y -
        deriv (fun z ↦ Lamu z * evalSecondOrder (partialUx F) u z) y +
        Lamu y * evalSecondOrder (partialU F) u y from
      funext fun y ↦ by simp [cosymm, integroCosymmResidual_apply, Lamu, evalSecondOrder_apply]]
    exact (((hdt s hs).add (contDiffAt_iteratedDeriv2_of_add2 (hL2.mul
        (contDiffAt_evalSecondOrder (hFuxx _ (hJU s hs))
          hu.contDiffAt))).continuousAt.continuousWithinAt).sub
      (contDiffAt_deriv_of_succ ((hL2.of_le (by norm_num)).mul
        (contDiffAt_evalSecondOrder (contDiffAt_partialUx hFs)
          hu3))).continuousAt.continuousWithinAt).add
      (hL2.continuousAt.mul (contDiffAt_evalSecondOrder (contDiffAt_partialU hFs)
        hu3).continuousAt).continuousWithinAt
  have hsub_ball : uIcc (x - δ / 2) x ⊆ J := fun s hs ↦ by
    rw [uIcc_of_le (by linarith)] at hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨M1, hM1⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hLamu_cont.mono hsub_ball)
  obtain ⟨M2, hM2⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hcosymm_cont.mono hsub_ball)
  set M := max (max M1 M2) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hLamu_bound : ∀ s ∈ uIcc (x - δ / 2) x, |Lamu s| ≤ M := fun s hs ↦
    le_trans (by simpa [Real.norm_eq_abs] using hM1 s hs)
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hcos_bound : ∀ s ∈ uIcc (x - δ / 2) x, |cosymm s| ≤ M := fun s hs ↦
    le_trans (by simpa [Real.norm_eq_abs] using hM2 s hs)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  rw [isIntegroRecursionOpOn_iff] at hR
  let c2 := diffCommCoeff2 F ⟨R.g1, R.g0⟩ u x
  let c1 := diffCommCoeff1 F ⟨R.g1, R.g0⟩ u x
  let c0 := integroCommCoeff0 F R u x
  let symm := integroSymmResidual F R u x
  let Iux := evalSecondOrder R.symmFactor u x
  let rem (ε c : ℝ) : ℝ :=
    symm * (∫ s in (x - ε)..x, Lamu s * quadTest (x - ε) c s) +
      Iux * (∫ s in (x - ε)..x, cosymm s * quadTest (x - ε) c s)
  have htest_eq : ∀ {ε c : ℝ}, 0 < ε → ε ≤ δ / 2 →
      c2 * (2 * c) + c1 * (2 * ε * c) + c0 * (ε ^ 2 * c) = rem ε c := by
    intro ε c hε0 hεδ
    have hx0_mem : x - ε ∈ J := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hx_mem : x ∈ J := Metric.mem_ball_self hδ0
    have hsub : ∀ s ∈ uIcc (x - ε) x, (u s, deriv u s, iteratedDeriv 2 u s) ∈ U :=
      fun s hs ↦ hJU s ((convex_ball x δ).ordConnected.uIcc_subset hx0_mem hx_mem hs)
    have hcomm := @integroRecursion_commutator_eq' F R u (quadTest (x - ε) c) hu
      (contDiff_quadTest (x - ε) c) (x - ε) x (by simp [quadTest]) (by simp [deriv_quadTest])
      (fun s hs ↦ hF _ (hsub s hs)) (fun s hs ↦ hFuxx _ (hsub s hs))
      (fun s hs ↦ hg1 _ (hsub s hs)) (fun s hs ↦ hg0 _ (hsub s hs))
      (fun s hs ↦ hI _ (hsub s hs)) (fun s hs ↦ hLam _ (hsub s hs))
    rw [hR J Metric.isOpen_ball (convex_ball x δ).ordConnected u hu hJU (x - ε) hx0_mem x hx_mem
      (quadTest (x - ε) c) (contDiff_quadTest (x - ε) c) (by simp [quadTest])
      (by simp [deriv_quadTest]), sub_self, iteratedDeriv2_quadTest, deriv_quadTest,
      show quadTest (x - ε) c x = ε ^ 2 * c by simp [quadTest],
      show 2 * (x - (x - ε)) * c = 2 * ε * c by ring] at hcomm
    dsimp only [rem, c2, c1, c0, symm, Iux, Lamu, cosymm]
    linarith
  set B := (|symm| + |Iux|) * M
  have hB0 : 0 ≤ B := mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hM0
  have hrem_bound : ∀ {ε c : ℝ}, 0 < ε → ε ≤ δ / 2 → |rem ε c| ≤ B * |c| * ε ^ 3 := by
    intro ε c hε0 hεδ
    have htri := abs_add_le (symm * (∫ s in (x - ε)..x, Lamu s * quadTest (x - ε) c s))
      (Iux * (∫ s in (x - ε)..x, cosymm s * quadTest (x - ε) c s))
    rw [abs_mul, abs_mul] at htri
    have hm1 := mul_le_mul_of_nonneg_left
      (abs_integral_mul_quadTest_le (c := c) hε0 hεδ hM0 hLamu_bound) (abs_nonneg symm)
    have hm2 := mul_le_mul_of_nonneg_left
      (abs_integral_mul_quadTest_le (c := c) hε0 hεδ hM0 hcos_bound) (abs_nonneg Iux)
    dsimp only [rem, B]
    linarith
  have h_asymp : ∀ {a K : ℝ}, 0 ≤ K →
      (∀ {ε' : ℝ}, 0 < ε' → ε' ≤ min (δ / 2) 1 → |a| ≤ K * ε') → a = 0 := fun hK ha ↦
    abs_le_of_forall_pos_le hK fun ε hε0 ↦
      (ha (lt_min hε0 (lt_min (half_pos hδ0) zero_lt_one)) (min_le_right _ _)).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hK)
  have hc2 : c2 = 0 := by
    refine h_asymp (by positivity : 0 ≤ |c1| + |c0| * (1 / 2) + B * (1 / 2)) fun {ε'} hε'0 hε'm ↦ ?_
    have hε'1 : ε' ≤ 1 := le_trans hε'm (min_le_right _ _)
    have heq := htest_eq (c := 1 / 2) hε'0 (le_trans hε'm (min_le_left _ _))
    have hr := hrem_bound (c := 1 / 2) hε'0 (le_trans hε'm (min_le_left _ _))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hr
    have htri := abs_sub_le (rem ε' (1 / 2) - c1 * ε') 0 (c0 * (ε' ^ 2 / 2))
    have htri2 := abs_sub_le (rem ε' (1 / 2)) 0 (c1 * ε')
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < ε' ^ 2 / 2)] at htri
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hε'0] at htri2
    have hpow2 : ε' ^ 2 ≤ ε' := by nlinarith
    have hpow3 : ε' ^ 3 ≤ ε' := by nlinarith
    rw [show c2 = (rem ε' (1 / 2) - c1 * ε') - c0 * (ε' ^ 2 / 2) by linarith]
    nlinarith [hB0, abs_nonneg c0]
  have hc1 : c1 = 0 := by
    refine h_asymp (by positivity : 0 ≤ |c0| * (1 / 2) + B * (1 / 2)) fun {ε'} hε'0 hε'm ↦ ?_
    have hε'1 : ε' ≤ 1 := le_trans hε'm (min_le_right _ _)
    have heq := htest_eq (c := 1 / (2 * ε')) hε'0 (le_trans hε'm (min_le_left _ _))
    have hr := hrem_bound (c := 1 / (2 * ε')) hε'0 (le_trans hε'm (min_le_left _ _))
    rw [abs_of_pos (by positivity : 0 < 1 / (2 * ε')),
      show B * (1 / (2 * ε')) * ε' ^ 3 = B * (1 / 2) * ε' ^ 2 by field_simp] at hr
    rw [hc2, show 2 * ε' * (1 / (2 * ε')) = 1 by field_simp,
      show ε' ^ 2 * (1 / (2 * ε')) = ε' / 2 by field_simp] at heq
    have htri := abs_sub_le (rem ε' (1 / (2 * ε'))) 0 (c0 * (ε' / 2))
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < ε' / 2)] at htri
    have hpow2 : ε' ^ 2 ≤ ε' := by nlinarith
    rw [show c1 = rem ε' (1 / (2 * ε')) - c0 * (ε' / 2) by linarith]
    nlinarith [hB0]
  have hc0 : c0 = 0 := by
    refine h_asymp hB0 fun {ε'} hε'0 hε'm ↦ ?_
    have heq := htest_eq (c := 1 / ε' ^ 2) hε'0 (le_trans hε'm (min_le_left _ _))
    have hr := hrem_bound (c := 1 / ε' ^ 2) hε'0 (le_trans hε'm (min_le_left _ _))
    rw [abs_of_pos (by positivity : 0 < 1 / ε' ^ 2),
      show B * (1 / ε' ^ 2) * ε' ^ 3 = B * ε' by field_simp] at hr
    rw [hc2, hc1, show ε' ^ 2 * (1 / ε' ^ 2) = 1 by field_simp] at heq
    rw [show c0 = rem ε' (1 / ε' ^ 2) by linarith]
    linarith
  have hnonlocal : symm * Lamu x + Iux * cosymm x = 0 := by
    refine abs_le_of_forall_pos_le (by positivity : 0 ≤ 3 * (|symm| + |Iux|)) fun η hη0 ↦ ?_
    have hJx : J ∈ nhds x := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ0)
    obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.continuousAt_iff.mp
      ((hLamu_cont x (Metric.mem_ball_self hδ0)).continuousAt hJx) η hη0
    obtain ⟨δ₂, hδ₂0, hδ₂⟩ := Metric.continuousAt_iff.mp
      ((hcosymm_cont x (Metric.mem_ball_self hδ0)).continuousAt hJx) η hη0
    set ε := min (δ / 2) (min (δ₁ / 2) (δ₂ / 2))
    have hε0 : 0 < ε := lt_min (half_pos hδ0) (lt_min (half_pos hδ₁0) (half_pos hδ₂0))
    have hεδ : ε ≤ δ / 2 := min_le_left _ _
    set c := 3 / ε ^ 3
    have heq := htest_eq (c := c) hε0 hεδ
    rw [hc2, hc1, hc0] at heq
    have hint_one : ∫ s in (x - ε)..x, quadTest (x - ε) c s = 1 := by
      rw [integral_quadTest, show x - (x - ε) = ε by ring]
      dsimp only [c]
      field_simp
    have h_sub_J : uIcc (x - ε) x ⊆ J := fun z hz ↦ by
      rw [uIcc_of_le (by linarith)] at hz
      exact hsub_ball (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [hz.1], hz.2⟩)
    have h_int_c : ∀ {g : ℝ → ℝ}, ContinuousOn g (uIcc (x - ε) x) →
        IntervalIntegrable (fun s ↦ g s * quadTest (x - ε) c s) volume (x - ε) x := fun hg ↦
      (hg.mul (contDiff_quadTest (x - ε) c).continuous.continuousOn).intervalIntegrable
    have hLamu_c := h_int_c (hLamu_cont.mono h_sub_J)
    have hcos_c := h_int_c (hcosymm_cont.mono h_sub_J)
    have hq_c : IntervalIntegrable (quadTest (x - ε) c) volume (x - ε) x :=
      (contDiff_quadTest (x - ε) c).continuous.intervalIntegrable (x - ε) x
    have hdiff_int : symm * Lamu x + Iux * cosymm x =
        ∫ s in (x - ε)..x, (symm * (Lamu x - Lamu s) + Iux * (cosymm x - cosymm s)) *
          quadTest (x - ε) c s := by
      have hlin : (∫ s in (x - ε)..x, (symm * (Lamu x - Lamu s) + Iux * (cosymm x - cosymm s)) *
            quadTest (x - ε) c s) =
          (symm * Lamu x + Iux * cosymm x) * (∫ s in (x - ε)..x, quadTest (x - ε) c s) -
            rem ε c := by
        dsimp only [rem]
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul, ← integral_add (hLamu_c.const_mul _)
            (hcos_c.const_mul _), ← integral_sub (hq_c.const_mul _)
            ((hLamu_c.const_mul _).add (hcos_c.const_mul _))]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [hlin, hint_one]
      linarith
    have hf_bound : ∀ s ∈ uIcc (x - ε) x,
        |symm * (Lamu x - Lamu s) + Iux * (cosymm x - cosymm s)| ≤ (|symm| + |Iux|) * η := by
      intro s hs
      rw [uIcc_of_le (by linarith)] at hs
      have hε1 : ε ≤ δ₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hε2 : ε ≤ δ₂ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hdL : |Lamu x - Lamu s| ≤ η := le_of_lt (by
        rw [abs_sub_comm, ← Real.dist_eq]
        refine hδ₁ ?_
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hdC : |cosymm x - cosymm s| ≤ η := le_of_lt (by
        rw [abs_sub_comm, ← Real.dist_eq]
        refine hδ₂ ?_
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have h := abs_add_le (symm * (Lamu x - Lamu s)) (Iux * (cosymm x - cosymm s))
      rw [abs_mul, abs_mul] at h
      nlinarith [abs_nonneg symm, abs_nonneg Iux]
    have hq_int := abs_integral_mul_quadTest_le
      (f := fun s ↦ symm * (Lamu x - Lamu s) + Iux * (cosymm x - cosymm s))
      (x := x) (δ := ε) (ε := ε) (c := c) hε0 le_rfl (by positivity) hf_bound
    rw [abs_of_pos (by positivity : 0 < c),
      show (|symm| + |Iux|) * η * c * ε ^ 3 = 3 * (|symm| + |Iux|) * η by
        dsimp only [c]; field_simp] at hq_int
    rwa [hdiff_int]
  exact ⟨hc2, hc1, hc0, hnonlocal⟩

/-! ### Public integro-differential commutator expansion, sufficiency, and necessity -/

/-- Exact local expansion of
$[F_*[u], R_{x_0}[u]](\psi)(x) - (\left. D_t R_{x_0} \right|_{E=0}[u])(\psi)(x)$
for a $C^3$ variation $\psi$ vanishing to first order at $x_0$ ($\psi(x_0) = \psi'(x_0) = 0$). -/
theorem integroRecursion_commutator_eq (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp)
    {u ψ : ℝ → ℝ} (hu : ContDiff ℝ 4 u) (hψ : ContDiff ℝ 3 ψ)
    {x₀ x : ℝ} (hψ0 : ψ x₀ = 0) (hψ1 : deriv ψ x₀ = 0)
    (hF : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)
      (u s, deriv u s, iteratedDeriv 2 u s))
    (hg1 : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ R.g1 p.1 p.2.1 p.2.2)
      (u s, deriv u s, iteratedDeriv 2 u s))
    (hg0 : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ R.g0 p.1 p.2.1 p.2.2)
      (u s, deriv u s, iteratedDeriv 2 u s))
    (hI : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ R.symmFactor p.1 p.2.1 p.2.2)
      (u s, deriv u s, iteratedDeriv 2 u s))
    (hLam : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ R.cosymmFactor p.1 p.2.1 p.2.2)
      (u s, deriv u s, iteratedDeriv 2 u s)) :
    frechetDeriv2 F u (R.applyAt u x₀ ψ) x - R.applyAt u x₀ (frechetDeriv2 F u ψ) x -
        R.dtApplyAt F u x₀ ψ x =
      diffCommCoeff2 F ⟨R.g1, R.g0⟩ u x * iteratedDeriv 2 ψ x +
        diffCommCoeff1 F ⟨R.g1, R.g0⟩ u x * deriv ψ x + integroCommCoeff0 F R u x * ψ x -
        integroSymmResidual F R u x * (∫ s in x₀..x, evalSecondOrder R.cosymmFactor u s * ψ s) -
        evalSecondOrder R.symmFactor u x * (∫ s in x₀..x, integroCosymmResidual F R u s * ψ s) :=
  integroRecursion_commutator_eq' F R hu hψ hψ0 hψ1 (fun s hs ↦ (hF s hs).of_le (by norm_num))
    (fun s hs ↦ contDiffAt_partialUxx (hF s hs)) (fun s hs ↦ (hg1 s hs).of_le (by norm_num))
    (fun s hs ↦ (hg0 s hs).of_le (by norm_num)) (fun s hs ↦ (hI s hs).of_le (by norm_num))
    (fun s hs ↦ (hLam s hs).of_le (by norm_num))

/-- Sufficient condition for `IsIntegroRecursionOpOn`: vanishing of the local commutator
coefficients (`diffCommCoeff2`, `diffCommCoeff1`, `integroCommCoeff0`), the symmetry residual
`integroSymmResidual`, and the cosymmetry residual `integroCosymmResidual` along all $C^4$
profiles mapping into $U$. -/
theorem isIntegroRecursionOpOn_of_components (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp)
    (U : Set (ℝ × ℝ × ℝ))
    (hF : ∀ p ∈ U, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p)
    (hg1 : ∀ p ∈ U, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.g1 q.1 q.2.1 q.2.2) p)
    (hg0 : ∀ p ∈ U, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.g0 q.1 q.2.1 q.2.2) p)
    (hI : ∀ p ∈ U, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.symmFactor q.1 q.2.1 q.2.2) p)
    (hLam : ∀ p ∈ U, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.cosymmFactor q.1 q.2.1 q.2.2) p)
    (hcond : ∀ u : ℝ → ℝ, ContDiff ℝ 4 u → ∀ x : ℝ, (u x, deriv u x, iteratedDeriv 2 u x) ∈ U →
      diffCommCoeff2 F ⟨R.g1, R.g0⟩ u x = 0 ∧ diffCommCoeff1 F ⟨R.g1, R.g0⟩ u x = 0 ∧
        integroCommCoeff0 F R u x = 0 ∧ integroSymmResidual F R u x = 0 ∧
        integroCosymmResidual F R u x = 0) :
    IsIntegroRecursionOpOn F R U :=
  isIntegroRecursionOpOn_of_components' F R U (fun p hp ↦ (hF p hp).of_le (by norm_num))
    (fun p hp ↦ contDiffAt_partialUxx (hF p hp)) (fun p hp ↦ (hg1 p hp).of_le (by norm_num))
    (fun p hp ↦ (hg0 p hp).of_le (by norm_num)) (fun p hp ↦ (hI p hp).of_le (by norm_num))
    (fun p hp ↦ (hLam p hp).of_le (by norm_num)) hcond

/-- Necessary local conditions implied by `IsIntegroRecursionOpOn F R U` on an open jet domain
$U$: vanishing of `diffCommCoeff2`, `diffCommCoeff1`, `integroCommCoeff0`, and the gauge-invariant
nonlocal compatibility identity
`integroSymmResidual * Λ[u] + I[u] * integroCosymmResidual = 0`. -/
theorem isIntegroRecursionOpOn_imp_local_coeffs (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp)
    (U : Set (ℝ × ℝ × ℝ)) (hU : IsOpen U)
    (hF : ∀ p ∈ U, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p)
    (hg1 : ∀ p ∈ U, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.g1 q.1 q.2.1 q.2.2) p)
    (hg0 : ∀ p ∈ U, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.g0 q.1 q.2.1 q.2.2) p)
    (hI : ∀ p ∈ U, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.symmFactor q.1 q.2.1 q.2.2) p)
    (hLam : ∀ p ∈ U, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.cosymmFactor q.1 q.2.1 q.2.2) p)
    (hR : IsIntegroRecursionOpOn F R U) {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u) {x : ℝ}
    (hxU : (u x, deriv u x, iteratedDeriv 2 u x) ∈ U) :
    diffCommCoeff2 F ⟨R.g1, R.g0⟩ u x = 0 ∧ diffCommCoeff1 F ⟨R.g1, R.g0⟩ u x = 0 ∧
      integroCommCoeff0 F R u x = 0 ∧
      integroSymmResidual F R u x * evalSecondOrder R.cosymmFactor u x +
        evalSecondOrder R.symmFactor u x * integroCosymmResidual F R u x = 0 :=
  isIntegroRecursionOpOn_imp_local_coeffs' F R U hU (fun p hp ↦ (hF p hp).of_le (by norm_num))
    (fun p hp ↦ contDiffAt_partialUxx (hF p hp)) (fun p hp ↦ (hg1 p hp).of_le (by norm_num))
    (fun p hp ↦ (hg0 p hp).of_le (by norm_num)) (fun p hp ↦ (hI p hp).of_le (by norm_num))
    (fun p hp ↦ (hLam p hp).of_le (by norm_num)) hR hu hxU

end Papers.arxiv_2406_07425
