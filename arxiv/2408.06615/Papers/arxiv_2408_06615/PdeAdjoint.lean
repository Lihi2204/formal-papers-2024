module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingcheng Luo, Joshua Chen, Peng Chen, Omar
   Ghattas, "Gaussian mixture Taylor approximations of risk measures constrained by PDEs with
   Gaussian random field inputs", arXiv:2408.06615 (v1), https://arxiv.org/abs/2408.06615.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2408_06615.Defs
public import TauCeti.Analysis.Calculus.Morse.Linearization
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Adjoint Gradient and Incremental State/Adjoint Hessian Action for PDE-Constrained QoIs

First- and second-order Lagrangian derivative identities for PDE-constrained quantities of interest
$Q(m) = q(u(m), m)$ subject to $\mathcal{R}(u(m), m) = 0$ from Section 2.2 of D. Luo, J. Chen,
P. Chen, and O. Ghattas, *Gaussian mixture Taylor approximations of risk measures constrained by
PDEs with Gaussian random field inputs* (`arXiv:2408.06615v1`).

## Main declarations

* `Papers.«arxiv-2408.06615».fderiv_pdeLagrangian_adjoint_eq_zero_iff`,
  `Papers.«arxiv-2408.06615».fderiv_comp_state_eq_adjoint`,
  `Papers.«arxiv-2408.06615».fderiv_qoi_eq_fderiv_pdeLagrangian`,
  `Papers.«arxiv-2408.06615».fderiv_qoi_eq_adjoint_hilbert`:
  weak state characterization and first-order adjoint Fréchet gradient formulas via
  `pdeLagrangian`.
* `Papers.«arxiv-2408.06615».pdeHessianLagrangian_eq_slices`,
  `Papers.«arxiv-2408.06615».fderiv_pdeHessianLagrangian_adjoint_eq_zero_iff`,
  `Papers.«arxiv-2408.06615».fderiv_pdeHessianLagrangian_state_eq_zero_iff`,
  `Papers.«arxiv-2408.06615».fderiv_pdeHessianLagrangian_param_apply`:
  explicit partial-derivative expansion of `pdeHessianLagrangian` and weak-form characterizations
  of the incremental state equation ($\partial_v \mathcal{L}_H = 0$), repaired incremental adjoint
  equation ($\partial_u \mathcal{L}_H = 0$), and parameter derivative ($\partial_m \mathcal{L}_H$).
* `Papers.«arxiv-2408.06615».fderiv_fderiv_qoi_eq_fderiv_pdeHessianLagrangian`,
  `Papers.«arxiv-2408.06615».fderiv_fderiv_qoi_eq_fderiv_pdeHessianLagrangian_of_injective`,
  `Papers.«arxiv-2408.06615».fderiv_fderiv_qoi_eq_adjoint_hessian`,
  `Papers.«arxiv-2408.06615».inner_hessianOperator_qoi_eq_adjoint_hilbert`:
  second-order Lagrangian and weak Hessian-action identities $D^2 Q(\bar{m})[\hat{m}, \tilde{m}] =
  \partial_m \mathcal{L}_H(\tilde{m})$ avoiding second-order state sensitivities $D^2 u(\bar{m})$.
* `Papers.«arxiv-2408.06615».exists_counterexample_literal_pde_hessian_eqs`:
  smooth Hilbert-space counterexample demonstrating the typographical discrepancies in the literal
  displays of Section 2.2.

## Source correspondence

* `taylorgm_main.tex` Section 2.2 (lines 181–221): first-order Lagrangian and weak state/adjoint/
  gradient system (`\label{eq:pde_state_eq}`, `\label{eq:pde_adjoint_eq}`,
  `\label{eq:pde_gradient_eq}`, lines 183–196), and second-order Hessian Lagrangian
  $\mathcal{L}_H(u, m, v, \hat{u}, \hat{m}, \hat{v})$ and incremental state / incremental adjoint /
  Hessian-action weak system (`\label{eq:pde_incr_state_eq}`, `\label{eq:pde_incr_adjoint_eq}`,
  `\label{eq:pde_hessian_eq}`, lines 199–219) of `arXiv:2408.06615v1`.

## Formalization notes

* In `taylorgm_main.tex` Section 2.2, prose line 204 writes $\partial^2_{mm} q \hat{m} =
  \partial_m \mathcal{L}_H$ instead of $D^2 Q(\bar{m})\hat{m} = \partial_m \mathcal{L}_H$;
  the incremental adjoint display (line 209) writes $v$ instead of the incremental adjoint
  $\hat{v}$ on the left-hand side $\langle \partial_u \mathcal{R}^* \hat{v}, \tilde{u} \rangle$;
  and the Hessian action display (lines 216–217) writes $\partial^2_{um}\mathcal{R}\hat{m}$ and
  $\partial^2_{um} Q \hat{m} + \partial^2_{mm} Q \hat{m}$ instead of
  $\partial^2_{um}\mathcal{R}[\hat{u}, \tilde{m}]$ and
  $\partial^2_{um} q[\hat{u}, \tilde{m}] + \partial^2_{mm} q[\hat{m}, \tilde{m}]$. See
  `exists_counterexample_literal_pde_hessian_eqs` and `Papers/arxiv-2408.06615/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_06615

open ContinuousLinearMap
open scoped RealInnerProductSpace

/-! ### Section 2.2: First-order PDE-constrained Fréchet derivative via the adjoint method -/

section AdjointGradient

private lemma fderiv_pdeLagrangian_adjoint_apply {U M V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (q : U → M → ℝ) (R : U → M → V) (u₀ : U) (m₀ : M) (v v_hat : V) :
    fderiv ℝ (fun v' ↦ pdeLagrangian q R u₀ m₀ v') v v_hat = ⟪R u₀ m₀, v_hat⟫ := by
  have hfd : HasFDerivAt (fun v' ↦ pdeLagrangian q R u₀ m₀ v') (innerSL ℝ (R u₀ m₀)) v := by
    have h1 := (hasFDerivAt_const (q u₀ m₀) v).add ((innerSL ℝ (R u₀ m₀)).hasFDerivAt (x := v))
    rw [zero_add] at h1
    exact h1.congr_of_eventuallyEq (.of_forall fun v' ↦ by simp [pdeLagrangian_apply])
  rw [hfd.fderiv, innerSL_apply_apply]

/-- Weak-form characterization of the PDE state equation via the partial Fréchet derivative of
`pdeLagrangian` with respect to the adjoint variable $v \in V$. -/
theorem fderiv_pdeLagrangian_adjoint_eq_zero_iff {U M V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (q : U → M → ℝ) (R : U → M → V) (u : U) (m : M) (v : V) :
    fderiv ℝ (fun v' ↦ pdeLagrangian q R u m v') v = 0 ↔ R u m = 0 := by
  rw [ContinuousLinearMap.ext_iff]
  simp only [zero_apply, fderiv_pdeLagrangian_adjoint_apply]
  exact ⟨fun h ↦ @inner_self_eq_zero ℝ V _ _ _ |>.mp (h (R u m)), fun h x ↦ by simp [h]⟩

variable {U M V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma fderiv_comp_graph_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : U × M → W} {u : M → U} {mBar : M}
    (hF : DifferentiableAt ℝ F (u mBar, mBar)) (hu : DifferentiableAt ℝ u mBar) (m_tilde : M) :
    fderiv ℝ (fun m ↦ F (u m, m)) mBar m_tilde =
      fderiv ℝ (fun u' ↦ F (u', mBar)) (u mBar) (fderiv ℝ u mBar m_tilde) +
        fderiv ℝ (fun m' ↦ F (u mBar, m')) mBar m_tilde := by
  have hinl := (hasFDerivAt_id (𝕜 := ℝ) (u mBar)).prodMk (hasFDerivAt_const mBar (u mBar))
  have hinr := (hasFDerivAt_const (u mBar) mBar).prodMk (hasFDerivAt_id (𝕜 := ℝ) mBar)
  have hpair := hu.hasFDerivAt.prodMk (hasFDerivAt_id (𝕜 := ℝ) mBar)
  have hc_u := HasFDerivAt.comp (g := F) (f := fun u' : U ↦ (u', mBar)) (u mBar) hF.hasFDerivAt hinl
  have hc_m := HasFDerivAt.comp (g := F) (f := fun m' : M ↦ (u mBar, m')) mBar hF.hasFDerivAt hinr
  have hc_tot := HasFDerivAt.comp (g := F) (f := fun m : M ↦ (u m, m)) mBar hF.hasFDerivAt hpair
  change fderiv ℝ (F ∘ fun m ↦ (u m, m)) mBar m_tilde =
    fderiv ℝ (F ∘ fun u' ↦ (u', mBar)) (u mBar) (fderiv ℝ u mBar m_tilde) +
      fderiv ℝ (F ∘ fun m' ↦ (u mBar, m')) mBar m_tilde
  rw [hc_tot.fderiv, hc_u.fderiv, hc_m.fderiv]
  simp only [comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply,
    ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- Adjoint gradient identity on normed state/parameter spaces and inner-product residual space:
if $R(u(m), m) = 0$ for all $m$ and $v \in V$ solves the weak adjoint equation at $(u(\bar{m}),
\bar{m})$, then the Fréchet derivative of $Q(m) = q(u(m), m)$ at $\bar{m}$ avoids $Du(\bar{m})$. -/
theorem fderiv_comp_state_eq_adjoint {q : U × M → ℝ} {R : U × M → V} {u : M → U} {mBar : M} {v : V}
    (hq : DifferentiableAt ℝ q (u mBar, mBar)) (hR : DifferentiableAt ℝ R (u mBar, mBar))
    (hu : DifferentiableAt ℝ u mBar) (hstate : ∀ m, R (u m, m) = 0)
    (hadj : ∀ u_tilde : U,
      ⟪v, fderiv ℝ (fun u' ↦ R (u', mBar)) (u mBar) u_tilde⟫ =
        - fderiv ℝ (fun u' ↦ q (u', mBar)) (u mBar) u_tilde) (m_tilde : M) :
    fderiv ℝ (fun m ↦ q (u m, m)) mBar m_tilde =
      fderiv ℝ (fun m' ↦ q (u mBar, m')) mBar m_tilde +
        ⟪fderiv ℝ (fun m' ↦ R (u mBar, m')) mBar m_tilde, v⟫ := by
  have hsum0 : fderiv ℝ (fun u' ↦ R (u', mBar)) (u mBar) (fderiv ℝ u mBar m_tilde) +
      fderiv ℝ (fun m' ↦ R (u mBar, m')) mBar m_tilde = 0 := by
    rw [← fderiv_comp_graph_apply hR hu m_tilde]
    simp [show (fun m ↦ R (u m, m)) = fun _ ↦ (0 : V) from funext hstate]
  have hinn0 : ⟪v, fderiv ℝ (fun u' ↦ R (u', mBar)) (u mBar) (fderiv ℝ u mBar m_tilde)⟫ +
      ⟪fderiv ℝ (fun m' ↦ R (u mBar, m')) mBar m_tilde, v⟫ = 0 := by
    rw [real_inner_comm v (fderiv ℝ (fun m' ↦ R (u mBar, m')) mBar m_tilde),
      ← inner_add_right, hsum0, inner_zero_right]
  rw [hadj (fderiv ℝ u mBar m_tilde)] at hinn0
  rw [fderiv_comp_graph_apply hq hu m_tilde]; linarith

private lemma fderiv_pdeLagrangian_slice {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {fq : X → ℝ} {fR : X → V} {x₀ : X} (hq : DifferentiableAt ℝ fq x₀)
    (hR : DifferentiableAt ℝ fR x₀) (v : V) (dx : X) :
    fderiv ℝ (fun x ↦ fq x + ⟪fR x, v⟫) x₀ dx = fderiv ℝ fq x₀ dx + ⟪fderiv ℝ fR x₀ dx, v⟫ := by
  have h1 : HasFDerivAt (fun x ↦ ⟪v, fR x⟫) ((innerSL ℝ v).comp (fderiv ℝ fR x₀)) x₀ :=
    ((innerSL ℝ v).hasFDerivAt (x := fR x₀)).comp x₀ hR.hasFDerivAt
  have hfd : HasFDerivAt (fun x ↦ fq x + ⟪fR x, v⟫)
      (fderiv ℝ fq x₀ + (innerSL ℝ v).comp (fderiv ℝ fR x₀)) x₀ :=
    (hq.hasFDerivAt.add h1).congr_of_eventuallyEq
      (.of_forall fun x ↦ by dsimp only [Pi.add_apply]; rw [real_inner_comm])
  rw [hfd.fderiv, add_apply, comp_apply, innerSL_apply_apply, real_inner_comm]

/-- Lagrangian formulation of the PDE-constrained gradient: when the state equation holds and the
partial Fréchet derivative of `pdeLagrangian` with respect to $u$ vanishes at $(u(\bar{m}),
\bar{m}, v)$, the Fréchet derivative of $m \mapsto q(u(m), m)$ at $\bar{m}$ equals the partial
Fréchet derivative of `pdeLagrangian` with respect to $m$. -/
theorem fderiv_qoi_eq_fderiv_pdeLagrangian {q : U → M → ℝ} {R : U → M → V} {u : M → U}
    {mBar : M} {v : V} (hq : DifferentiableAt ℝ (Function.uncurry q) (u mBar, mBar))
    (hR : DifferentiableAt ℝ (Function.uncurry R) (u mBar, mBar))
    (hu : DifferentiableAt ℝ u mBar) (hstate : ∀ m, R (u m) m = 0)
    (hL_u : fderiv ℝ (fun u' ↦ pdeLagrangian q R u' mBar v) (u mBar) = 0) :
    fderiv ℝ (fun m ↦ q (u m) m) mBar =
      fderiv ℝ (fun m' ↦ pdeLagrangian q R (u mBar) m' v) mBar := by
  have hinl : DifferentiableAt ℝ (fun u' : U ↦ (u', mBar)) (u mBar) := by fun_prop
  have hinr : DifferentiableAt ℝ (fun m' : M ↦ (u mBar, m')) mBar := by fun_prop
  have hqu : DifferentiableAt ℝ (fun u' ↦ q u' mBar) (u mBar) :=
    DifferentiableAt.comp (g := Function.uncurry q) (f := fun u' ↦ (u', mBar)) (u mBar) hq hinl
  have hRu : DifferentiableAt ℝ (fun u' ↦ R u' mBar) (u mBar) :=
    DifferentiableAt.comp (g := Function.uncurry R) (f := fun u' ↦ (u', mBar)) (u mBar) hR hinl
  have hqm : DifferentiableAt ℝ (fun m' ↦ q (u mBar) m') mBar :=
    DifferentiableAt.comp (g := Function.uncurry q) (f := fun m' ↦ (u mBar, m')) mBar hq hinr
  have hRm : DifferentiableAt ℝ (fun m' ↦ R (u mBar) m') mBar :=
    DifferentiableAt.comp (g := Function.uncurry R) (f := fun m' ↦ (u mBar, m')) mBar hR hinr
  have hadj : ∀ u_tilde : U, ⟪v, fderiv ℝ (fun u' ↦ R u' mBar) (u mBar) u_tilde⟫ =
      - fderiv ℝ (fun u' ↦ q u' mBar) (u mBar) u_tilde := fun u_tilde ↦ by
    have h0 := DFunLike.congr_fun hL_u u_tilde; simp_rw [pdeLagrangian_apply] at h0
    rw [zero_apply, fderiv_pdeLagrangian_slice hqu hRu v u_tilde, real_inner_comm] at h0
    linarith
  ext m_tilde; simp_rw [pdeLagrangian_apply]
  rw [fderiv_pdeLagrangian_slice hqm hRm v m_tilde]
  exact fderiv_comp_state_eq_adjoint (q := Function.uncurry q) (R := Function.uncurry R)
    hq hR hu hstate hadj m_tilde

/-- Hilbert-space operator-adjoint form of the PDE-constrained gradient equation using
`ContinuousLinearMap.adjoint` on complete real Hilbert spaces $U$ and $V$. -/
theorem fderiv_qoi_eq_adjoint_hilbert {U₁ : Type*} [NormedAddCommGroup U₁]
    [InnerProductSpace ℝ U₁] [CompleteSpace U₁] [CompleteSpace V]
    {q : U₁ × M → ℝ} {R : U₁ × M → V} {u : M → U₁} {mBar : M} {v : V}
    (hq : DifferentiableAt ℝ q (u mBar, mBar)) (hR : DifferentiableAt ℝ R (u mBar, mBar))
    (hu : DifferentiableAt ℝ u mBar) (hstate : ∀ m, R (u m, m) = 0)
    (hadj : ∀ u_tilde : U₁,
      ⟪(fderiv ℝ (fun u' ↦ R (u', mBar)) (u mBar)).adjoint v, u_tilde⟫ =
        - fderiv ℝ (fun u' ↦ q (u', mBar)) (u mBar) u_tilde) (m_tilde : M) :
    fderiv ℝ (fun m ↦ q (u m, m)) mBar m_tilde =
      fderiv ℝ (fun m' ↦ q (u mBar, m')) mBar m_tilde +
        ⟪fderiv ℝ (fun m' ↦ R (u mBar, m')) mBar m_tilde, v⟫ :=
  fderiv_comp_state_eq_adjoint hq hR hu hstate
    (fun u_tilde ↦ by rw [← ContinuousLinearMap.adjoint_inner_left, hadj]) m_tilde

/-! ### Section 2.2: Second-order Hessian Lagrangian and incremental state/adjoint system -/

/-- Explicit expansion of `pdeHessianLagrangian` into partial Fréchet derivatives of $q$ and $R$
when $(u, m) \mapsto q(u, m)$ and $(u, m) \mapsto R(u, m)$ are differentiable at $(u_0, m_0)$. -/
theorem pdeHessianLagrangian_eq_slices {q : U → M → ℝ} {R : U → M → V} {u₀ : U} {m₀ : M}
    (hq : DifferentiableAt ℝ (Function.uncurry q) (u₀, m₀))
    (hR : DifferentiableAt ℝ (Function.uncurry R) (u₀, m₀))
    (v : V) (u_hat : U) (m_hat : M) (v_hat : V) :
    pdeHessianLagrangian q R u₀ m₀ v u_hat m_hat v_hat =
      (fderiv ℝ (fun u' ↦ q u' m₀) u₀ u_hat + ⟪fderiv ℝ (fun u' ↦ R u' m₀) u₀ u_hat, v⟫) +
        ⟪R u₀ m₀, v_hat⟫ +
        (fderiv ℝ (fun m' ↦ q u₀ m') m₀ m_hat + ⟪fderiv ℝ (fun m' ↦ R u₀ m') m₀ m_hat, v⟫) := by
  have hinl : DifferentiableAt ℝ (fun u' : U ↦ (u', m₀)) u₀ := by fun_prop
  have hinr : DifferentiableAt ℝ (fun m' : M ↦ (u₀, m')) m₀ := by fun_prop
  have hqu : DifferentiableAt ℝ (fun u' ↦ q u' m₀) u₀ :=
    DifferentiableAt.comp (g := Function.uncurry q) (f := fun u' ↦ (u', m₀)) u₀ hq hinl
  have hRu : DifferentiableAt ℝ (fun u' ↦ R u' m₀) u₀ :=
    DifferentiableAt.comp (g := Function.uncurry R) (f := fun u' ↦ (u', m₀)) u₀ hR hinl
  have hqm : DifferentiableAt ℝ (fun m' ↦ q u₀ m') m₀ :=
    DifferentiableAt.comp (g := Function.uncurry q) (f := fun m' ↦ (u₀, m')) m₀ hq hinr
  have hRm : DifferentiableAt ℝ (fun m' ↦ R u₀ m') m₀ :=
    DifferentiableAt.comp (g := Function.uncurry R) (f := fun m' ↦ (u₀, m')) m₀ hR hinr
  rw [pdeHessianLagrangian_apply, fderiv_pdeLagrangian_adjoint_apply]
  simp_rw [pdeLagrangian_apply]
  rw [fderiv_pdeLagrangian_slice hqu hRu v u_hat, fderiv_pdeLagrangian_slice hqm hRm v m_hat]

/-- Weak-form characterization of the incremental state equation via $\partial_v \mathcal{L}_H = 0$:
the partial Fréchet derivative of `pdeHessianLagrangian` with respect to $v$ vanishes if and only
if $\langle \partial_u R(u_0, \bar{m})\hat{u}, \tilde{v} \rangle = -\langle \partial_m R(u_0,
\bar{m})\hat{m}, \tilde{v} \rangle$ for all $\tilde{v} \in V$. -/
theorem fderiv_pdeHessianLagrangian_adjoint_eq_zero_iff
    {q : U → M → ℝ} {R : U → M → V} {u₀ : U} {mBar : M}
    (hq : DifferentiableAt ℝ (Function.uncurry q) (u₀, mBar))
    (hR : DifferentiableAt ℝ (Function.uncurry R) (u₀, mBar))
    (v : V) (u_hat : U) (m_hat : M) (v_hat : V) :
    fderiv ℝ (fun v' ↦ pdeHessianLagrangian q R u₀ mBar v' u_hat m_hat v_hat) v = 0 ↔
      ∀ v_tilde : V,
        ⟪fderiv ℝ (fun u' ↦ R u' mBar) u₀ u_hat, v_tilde⟫ =
          -⟪fderiv ℝ (fun m' ↦ R u₀ m') mBar m_hat, v_tilde⟫ := by
  let w : V := fderiv ℝ (fun u' ↦ R u' mBar) u₀ u_hat + fderiv ℝ (fun m' ↦ R u₀ m') mBar m_hat
  let c : ℝ := fderiv ℝ (fun u' ↦ q u' mBar) u₀ u_hat + ⟪R u₀ mBar, v_hat⟫ +
    fderiv ℝ (fun m' ↦ q u₀ m') mBar m_hat
  have hfd : HasFDerivAt (fun v' ↦ pdeHessianLagrangian q R u₀ mBar v' u_hat m_hat v_hat)
      (innerSL ℝ w) v := by
    have h1 := (hasFDerivAt_const c v).add ((innerSL ℝ w).hasFDerivAt (x := v))
    rw [zero_add] at h1
    refine h1.congr_of_eventuallyEq (.of_forall fun v' ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [pdeHessianLagrangian_eq_slices hq hR v' u_hat m_hat v_hat]
    dsimp only [c, w]
    rw [innerSL_apply_apply, inner_add_left]
    ring
  rw [hfd.fderiv, ContinuousLinearMap.ext_iff]
  simp only [zero_apply, innerSL_apply_apply, w, inner_add_left]
  exact ⟨fun h v_tilde ↦ by linarith [h v_tilde], fun h v_tilde ↦ by linarith [h v_tilde]⟩

private lemma fderiv_slice_fst_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : U × M → W} (u' : U) (m' : M) (hG : DifferentiableAt ℝ G (u', m')) (u_hat : U) :
    fderiv ℝ (fun u'' ↦ G (u'', m')) u' u_hat = fderiv ℝ G (u', m') (u_hat, 0) := by
  have hinl := (hasFDerivAt_id (𝕜 := ℝ) u').prodMk (hasFDerivAt_const m' u')
  have hc := HasFDerivAt.comp (g := G) (f := fun u'' : U ↦ (u'', m')) u' hG.hasFDerivAt hinl
  change fderiv ℝ (G ∘ fun u'' ↦ (u'', m')) u' u_hat = _
  rw [hc.fderiv]; simp

private lemma fderiv_slice_snd_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : U × M → W} (u' : U) (m' : M) (hG : DifferentiableAt ℝ G (u', m')) (m_hat : M) :
    fderiv ℝ (fun m'' ↦ G (u', m'')) m' m_hat = fderiv ℝ G (u', m') (0, m_hat) := by
  have hinr := (hasFDerivAt_const u' m').prodMk (hasFDerivAt_id (𝕜 := ℝ) m')
  have hc := HasFDerivAt.comp (g := G) (f := fun m'' : M ↦ (u', m'')) m' hG.hasFDerivAt hinr
  change fderiv ℝ (G ∘ fun m'' ↦ (u', m'')) m' m_hat = _
  rw [hc.fderiv]; simp

private lemma differentiable_fderiv_of_contDiff_two {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} (hG : ContDiff ℝ 2 G) : Differentiable ℝ (fderiv ℝ G) := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ G) Set.univ :=
    (contDiffOn_univ.mpr hG).fderiv_of_isOpen isOpen_univ (by norm_num)
  exact differentiableOn_univ.mp (h1.differentiableOn one_ne_zero)

private lemma fderiv_add_apply_at {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : X → W} {x₀ : X}
    (hf : DifferentiableAt ℝ f x₀) (hg : DifferentiableAt ℝ g x₀) (dx : X) :
    fderiv ℝ (fun x ↦ f x + g x) x₀ dx = fderiv ℝ f x₀ dx + fderiv ℝ g x₀ dx := by
  change fderiv ℝ (f + g) x₀ dx = _
  rw [fderiv_add hf hg, add_apply]

/-- Weak-form characterization of the repaired incremental adjoint equation via
$\partial_u \mathcal{L}_H = 0$, featuring the incremental adjoint $\hat{v} \in V$ in
$\langle \partial_u R(u_0, \bar{m})\tilde{u}, \hat{v} \rangle$. -/
theorem fderiv_pdeHessianLagrangian_state_eq_zero_iff
    {q : U → M → ℝ} {R : U → M → V}
    (hq : ContDiff ℝ 2 (Function.uncurry q)) (hR : ContDiff ℝ 2 (Function.uncurry R))
    (u₀ : U) (mBar : M) (v : V) (u_hat : U) (m_hat : M) (v_hat : V) :
    fderiv ℝ (fun u' ↦ pdeHessianLagrangian q R u' mBar v u_hat m_hat v_hat) u₀ = 0 ↔
      ∀ u_tilde : U,
        ⟪fderiv ℝ (fun u' ↦ R u' mBar) u₀ u_tilde, v_hat⟫ =
          -⟪fderiv ℝ (fun u' ↦ fderiv ℝ (fun u'' ↦ R u'' mBar) u' u_hat) u₀ u_tilde +
              fderiv ℝ (fun u' ↦ fderiv ℝ (fun m' ↦ R u' m') mBar m_hat) u₀ u_tilde, v⟫ -
            (fderiv ℝ (fun u' ↦ fderiv ℝ (fun u'' ↦ q u'' mBar) u' u_hat) u₀ u_tilde +
              fderiv ℝ (fun u' ↦ fderiv ℝ (fun m' ↦ q u' m') mBar m_hat) u₀ u_tilde) := by
  have hDq := differentiable_fderiv_of_contDiff_two hq
  have hDR := differentiable_fderiv_of_contDiff_two hR
  have hq1 : Differentiable ℝ (Function.uncurry q) := hq.differentiable (by norm_num)
  have hR1 : Differentiable ℝ (Function.uncurry R) := hR.differentiable (by norm_num)
  have hinl_d : ∀ u' : U, DifferentiableAt ℝ (fun x : U ↦ (x, mBar)) u' := fun _ ↦ by fun_prop
  have hqu_d : DifferentiableAt ℝ (fun u' ↦ fderiv ℝ (fun u'' ↦ q u'' mBar) u' u_hat) u₀ := by
    have heq : (fun u' ↦ fderiv ℝ (fun u'' ↦ q u'' mBar) u' u_hat) =
        fun u' ↦ (ContinuousLinearMap.apply ℝ ℝ (u_hat, (0 : M)))
          (fderiv ℝ (Function.uncurry q) (u', mBar)) :=
      funext fun u' ↦ fderiv_slice_fst_eq u' mBar (hq1 (u', mBar)) u_hat
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ _).differentiableAt.comp u₀
      ((hDq _).comp u₀ (hinl_d u₀))
  have hqm_d : DifferentiableAt ℝ (fun u' ↦ fderiv ℝ (fun m' ↦ q u' m') mBar m_hat) u₀ := by
    have heq : (fun u' ↦ fderiv ℝ (fun m' ↦ q u' m') mBar m_hat) =
        fun u' ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : U), m_hat))
          (fderiv ℝ (Function.uncurry q) (u', mBar)) :=
      funext fun u' ↦ fderiv_slice_snd_eq u' mBar (hq1 (u', mBar)) m_hat
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ _).differentiableAt.comp u₀
      ((hDq _).comp u₀ (hinl_d u₀))
  have hRu_d : DifferentiableAt ℝ (fun u' ↦ fderiv ℝ (fun u'' ↦ R u'' mBar) u' u_hat) u₀ := by
    have heq : (fun u' ↦ fderiv ℝ (fun u'' ↦ R u'' mBar) u' u_hat) =
        fun u' ↦ (ContinuousLinearMap.apply ℝ V (u_hat, (0 : M)))
          (fderiv ℝ (Function.uncurry R) (u', mBar)) :=
      funext fun u' ↦ fderiv_slice_fst_eq u' mBar (hR1 (u', mBar)) u_hat
    rw [heq]; exact (ContinuousLinearMap.apply ℝ V _).differentiableAt.comp u₀
      ((hDR _).comp u₀ (hinl_d u₀))
  have hRm_d : DifferentiableAt ℝ (fun u' ↦ fderiv ℝ (fun m' ↦ R u' m') mBar m_hat) u₀ := by
    have heq : (fun u' ↦ fderiv ℝ (fun m' ↦ R u' m') mBar m_hat) =
        fun u' ↦ (ContinuousLinearMap.apply ℝ V ((0 : U), m_hat))
          (fderiv ℝ (Function.uncurry R) (u', mBar)) :=
      funext fun u' ↦ fderiv_slice_snd_eq u' mBar (hR1 (u', mBar)) m_hat
    rw [heq]; exact (ContinuousLinearMap.apply ℝ V _).differentiableAt.comp u₀
      ((hDR _).comp u₀ (hinl_d u₀))
  have hR0_d : DifferentiableAt ℝ (fun u' ↦ R u' mBar) u₀ :=
    DifferentiableAt.comp (g := Function.uncurry R) (f := fun x : U ↦ (x, mBar)) u₀
      (hR1 _) (hinl_d u₀)
  let fq : U → ℝ := fun u' ↦ fderiv ℝ (fun u'' ↦ q u'' mBar) u' u_hat +
    fderiv ℝ (fun m' ↦ q u' m') mBar m_hat
  let fR : U → V := fun u' ↦ fderiv ℝ (fun u'' ↦ R u'' mBar) u' u_hat +
    fderiv ℝ (fun m' ↦ R u' m') mBar m_hat
  have hfq_d : DifferentiableAt ℝ fq u₀ := hqu_d.add hqm_d
  have hfR_d : DifferentiableAt ℝ fR u₀ := hRu_d.add hRm_d
  have hfqR_d : DifferentiableAt ℝ (fun u' ↦ fq u' + ⟪fR u', v⟫) u₀ :=
    hfq_d.add (((innerSL ℝ v).differentiableAt.comp u₀ hfR_d).congr_of_eventuallyEq
      (.of_forall fun u' ↦ by dsimp; rw [real_inner_comm]))
  have hfn : (fun u' ↦ pdeHessianLagrangian q R u' mBar v u_hat m_hat v_hat) =
      fun u' ↦ (fq u' + ⟪fR u', v⟫) + ⟪R u' mBar, v_hat⟫ := by
    ext u'
    rw [pdeHessianLagrangian_eq_slices (hq1 (u', mBar)) (hR1 (u', mBar))]
    dsimp only [fq, fR]; rw [inner_add_left]; ring
  have heval (u_tilde : U) :
      fderiv ℝ (fun u' ↦ pdeHessianLagrangian q R u' mBar v u_hat m_hat v_hat) u₀ u_tilde =
        (fderiv ℝ (fun u' ↦ fderiv ℝ (fun u'' ↦ q u'' mBar) u' u_hat) u₀ u_tilde +
          fderiv ℝ (fun u' ↦ fderiv ℝ (fun m' ↦ q u' m') mBar m_hat) u₀ u_tilde) +
        ⟪fderiv ℝ (fun u' ↦ fderiv ℝ (fun u'' ↦ R u'' mBar) u' u_hat) u₀ u_tilde +
          fderiv ℝ (fun u' ↦ fderiv ℝ (fun m' ↦ R u' m') mBar m_hat) u₀ u_tilde, v⟫ +
        ⟪fderiv ℝ (fun u' ↦ R u' mBar) u₀ u_tilde, v_hat⟫ := by
    rw [hfn, fderiv_pdeLagrangian_slice hfqR_d hR0_d v_hat u_tilde,
      fderiv_pdeLagrangian_slice hfq_d hfR_d v u_tilde]
    dsimp only [fq, fR]
    rw [fderiv_add_apply_at hqu_d hqm_d, fderiv_add_apply_at hRu_d hRm_d]
  rw [ContinuousLinearMap.ext_iff]
  simp only [zero_apply, heval]
  exact ⟨fun h u_tilde ↦ by linarith [h u_tilde], fun h u_tilde ↦ by linarith [h u_tilde]⟩

/-- Expansion of $\partial_m \mathcal{L}_H(\tilde{m})$ into the repaired second-order weak
Hessian-action form at $(u_0, \bar{m}, v, \hat{u}, \hat{m}, \hat{v})$. -/
theorem fderiv_pdeHessianLagrangian_param_apply
    {q : U → M → ℝ} {R : U → M → V}
    (hq : ContDiff ℝ 2 (Function.uncurry q)) (hR : ContDiff ℝ 2 (Function.uncurry R))
    (u₀ : U) (mBar : M) (v : V) (u_hat : U) (m_hat : M) (v_hat : V) (m_tilde : M) :
    fderiv ℝ (fun m' ↦ pdeHessianLagrangian q R u₀ m' v u_hat m_hat v_hat) mBar m_tilde =
      ⟪fderiv ℝ (fun m' ↦ R u₀ m') mBar m_tilde, v_hat⟫ +
        ⟪fderiv ℝ (fun m' ↦ fderiv ℝ (fun u' ↦ R u' m') u₀ u_hat) mBar m_tilde +
            fderiv ℝ (fun m' ↦ fderiv ℝ (fun m'' ↦ R u₀ m'') m' m_hat) mBar m_tilde, v⟫ +
        (fderiv ℝ (fun m' ↦ fderiv ℝ (fun u' ↦ q u' m') u₀ u_hat) mBar m_tilde +
          fderiv ℝ (fun m' ↦ fderiv ℝ (fun m'' ↦ q u₀ m'') m' m_hat) mBar m_tilde) := by
  have hDq := differentiable_fderiv_of_contDiff_two hq
  have hDR := differentiable_fderiv_of_contDiff_two hR
  have hq1 : Differentiable ℝ (Function.uncurry q) := hq.differentiable (by norm_num)
  have hR1 : Differentiable ℝ (Function.uncurry R) := hR.differentiable (by norm_num)
  have hinr_d : ∀ m' : M, DifferentiableAt ℝ (fun y : M ↦ (u₀, y)) m' := fun _ ↦ by fun_prop
  have hqu_d : DifferentiableAt ℝ (fun m' ↦ fderiv ℝ (fun u' ↦ q u' m') u₀ u_hat) mBar := by
    have heq : (fun m' ↦ fderiv ℝ (fun u' ↦ q u' m') u₀ u_hat) =
        fun m' ↦ (ContinuousLinearMap.apply ℝ ℝ (u_hat, (0 : M)))
          (fderiv ℝ (Function.uncurry q) (u₀, m')) :=
      funext fun m' ↦ fderiv_slice_fst_eq u₀ m' (hq1 (u₀, m')) u_hat
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ _).differentiableAt.comp mBar
      ((hDq _).comp mBar (hinr_d mBar))
  have hqm_d : DifferentiableAt ℝ (fun m' ↦ fderiv ℝ (fun m'' ↦ q u₀ m'') m' m_hat) mBar := by
    have heq : (fun m' ↦ fderiv ℝ (fun m'' ↦ q u₀ m'') m' m_hat) =
        fun m' ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : U), m_hat))
          (fderiv ℝ (Function.uncurry q) (u₀, m')) :=
      funext fun m' ↦ fderiv_slice_snd_eq u₀ m' (hq1 (u₀, m')) m_hat
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ _).differentiableAt.comp mBar
      ((hDq _).comp mBar (hinr_d mBar))
  have hRu_d : DifferentiableAt ℝ (fun m' ↦ fderiv ℝ (fun u' ↦ R u' m') u₀ u_hat) mBar := by
    have heq : (fun m' ↦ fderiv ℝ (fun u' ↦ R u' m') u₀ u_hat) =
        fun m' ↦ (ContinuousLinearMap.apply ℝ V (u_hat, (0 : M)))
          (fderiv ℝ (Function.uncurry R) (u₀, m')) :=
      funext fun m' ↦ fderiv_slice_fst_eq u₀ m' (hR1 (u₀, m')) u_hat
    rw [heq]; exact (ContinuousLinearMap.apply ℝ V _).differentiableAt.comp mBar
      ((hDR _).comp mBar (hinr_d mBar))
  have hRm_d : DifferentiableAt ℝ (fun m' ↦ fderiv ℝ (fun m'' ↦ R u₀ m'') m' m_hat) mBar := by
    have heq : (fun m' ↦ fderiv ℝ (fun m'' ↦ R u₀ m'') m' m_hat) =
        fun m' ↦ (ContinuousLinearMap.apply ℝ V ((0 : U), m_hat))
          (fderiv ℝ (Function.uncurry R) (u₀, m')) :=
      funext fun m' ↦ fderiv_slice_snd_eq u₀ m' (hR1 (u₀, m')) m_hat
    rw [heq]; exact (ContinuousLinearMap.apply ℝ V _).differentiableAt.comp mBar
      ((hDR _).comp mBar (hinr_d mBar))
  have hR0_d : DifferentiableAt ℝ (fun m' ↦ R u₀ m') mBar :=
    DifferentiableAt.comp (g := Function.uncurry R) (f := fun y : M ↦ (u₀, y)) mBar
      (hR1 _) (hinr_d mBar)
  let fq : M → ℝ := fun m' ↦ fderiv ℝ (fun u' ↦ q u' m') u₀ u_hat +
    fderiv ℝ (fun m'' ↦ q u₀ m'') m' m_hat
  let fR : M → V := fun m' ↦ fderiv ℝ (fun u' ↦ R u' m') u₀ u_hat +
    fderiv ℝ (fun m'' ↦ R u₀ m'') m' m_hat
  have hfq_d : DifferentiableAt ℝ fq mBar := hqu_d.add hqm_d
  have hfR_d : DifferentiableAt ℝ fR mBar := hRu_d.add hRm_d
  have hfqR_d : DifferentiableAt ℝ (fun m' ↦ fq m' + ⟪fR m', v⟫) mBar :=
    hfq_d.add (((innerSL ℝ v).differentiableAt.comp mBar hfR_d).congr_of_eventuallyEq
      (.of_forall fun m' ↦ by dsimp; rw [real_inner_comm]))
  have hfn : (fun m' ↦ pdeHessianLagrangian q R u₀ m' v u_hat m_hat v_hat) =
      fun m' ↦ (fq m' + ⟪fR m', v⟫) + ⟪R u₀ m', v_hat⟫ := by
    ext m'
    rw [pdeHessianLagrangian_eq_slices (hq1 (u₀, m')) (hR1 (u₀, m'))]
    dsimp only [fq, fR]; rw [inner_add_left]; ring
  rw [hfn, fderiv_pdeLagrangian_slice hfqR_d hR0_d v_hat m_tilde,
    fderiv_pdeLagrangian_slice hfq_d hfR_d v m_tilde]
  dsimp only [fq, fR]
  rw [fderiv_add_apply_at hqu_d hqm_d, fderiv_add_apply_at hRu_d hRm_d]
  ring

/-- **Second-order PDE-constrained Hessian Lagrangian identity ($D^2 Q(\bar{m})\hat{m} =
\partial_m \mathcal{L}_H$):** when $R(u(m), m) = 0$ for all $m$, $v \in V$ solves the first-order
adjoint equation $\partial_u \mathcal{L}(u(\bar{m}), \bar{m}, v) = 0$, $\hat{u} = Du(\bar{m})
\hat{m}$ is the incremental state sensitivity, and $\hat{v} \in V$ solves the incremental adjoint
equation $\partial_u \mathcal{L}_H(u(\bar{m}), \bar{m}, v, \hat{u}, \hat{m}, \hat{v}) = 0$, the
second Fréchet derivative of $Q(m) = q(u(m), m)$ in direction $\hat{m}$ equals the partial Fréchet
derivative of `pdeHessianLagrangian` with respect to $m$, avoiding $D^2 u(\bar{m})$. -/
theorem fderiv_fderiv_qoi_eq_fderiv_pdeHessianLagrangian
    {q : U → M → ℝ} {R : U → M → V} {u : M → U} {mBar m_hat : M} {v v_hat : V} {u_hat : U}
    (hq : ContDiff ℝ 2 (Function.uncurry q)) (hR : ContDiff ℝ 2 (Function.uncurry R))
    (hu : ContDiff ℝ 2 u) (hstate : ∀ m, R (u m) m = 0)
    (hL_u : fderiv ℝ (fun u' ↦ pdeLagrangian q R u' mBar v) (u mBar) = 0)
    (hu_hat : u_hat = fderiv ℝ u mBar m_hat)
    (hLH_u : fderiv ℝ (fun u' ↦ pdeHessianLagrangian q R u' mBar v u_hat m_hat v_hat)
      (u mBar) = 0) :
    fderiv ℝ (fun m ↦ fderiv ℝ (fun m' ↦ q (u m') m') m m_hat) mBar =
      fderiv ℝ (fun m' ↦ pdeHessianLagrangian q R (u mBar) m' v u_hat m_hat v_hat) mBar := by
  let F : U × M → ℝ := fun p ↦ pdeLagrangian q R p.1 p.2 v
  have hF_cd : ContDiff ℝ 2 F := by
    have hF_eq : F = fun p ↦ Function.uncurry q p + (innerSL ℝ v) (Function.uncurry R p) := by
      ext p; simp [F, pdeLagrangian_apply, Function.uncurry, real_inner_comm]
    rw [hF_eq]; exact hq.add ((innerSL ℝ v).contDiff.comp hR)
  have hDF := differentiable_fderiv_of_contDiff_two hF_cd
  have hF1 : Differentiable ℝ F := hF_cd.differentiable (by norm_num)
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hDu := differentiable_fderiv_of_contDiff_two hu
  have hR1 : Differentiable ℝ (Function.uncurry R) := hR.differentiable (by norm_num)
  have hQ_eq : (fun m' ↦ q (u m') m') = fun m' ↦ F (u m', m') := by
    ext m'; simp [F, pdeLagrangian_apply, hstate m']
  have hdQ_eq : (fun m ↦ fderiv ℝ (fun m' ↦ q (u m') m') m m_hat) =
      fun m ↦ fderiv ℝ F (u m, m) (fderiv ℝ u m m_hat, m_hat) := by
    ext m; rw [hQ_eq]
    have hpair := (hu1 m).hasFDerivAt.prodMk (hasFDerivAt_id (𝕜 := ℝ) m)
    have hc := HasFDerivAt.comp (g := F) (f := fun m' : M ↦ (u m', m')) m (hF1 _).hasFDerivAt hpair
    change fderiv ℝ (F ∘ fun m' ↦ (u m', m')) m m_hat = _
    rw [hc.fderiv]; rfl
  let A : M → (U × M →L[ℝ] ℝ) := fun m ↦ fderiv ℝ F (u m, m)
  let b : M → U × M := fun m ↦ (fderiv ℝ u m m_hat, m_hat)
  have hA_diff : DifferentiableAt ℝ A mBar :=
    (hDF _).comp mBar ((hu1 mBar).prodMk differentiableAt_id)
  have hb_diff : DifferentiableAt ℝ b mBar :=
    ((ContinuousLinearMap.apply ℝ U m_hat).differentiableAt.comp mBar (hDu mBar)).prodMk
      (differentiableAt_const m_hat)
  let Φ : U × M → ℝ := fun p ↦ fderiv ℝ F p (u_hat, m_hat)
  have hΦ_diff : Differentiable ℝ Φ :=
    (ContinuousLinearMap.apply ℝ ℝ (u_hat, m_hat)).differentiable.comp hDF
  have hΦ_eq (u' : U) (m' : M) :
      pdeHessianLagrangian q R u' m' v u_hat m_hat v_hat = Φ (u', m') + ⟪R u' m', v_hat⟫ := by
    have hsplit : (u_hat, m_hat) = (u_hat, (0 : M)) + ((0 : U), m_hat) := by simp
    have h1 := fderiv_slice_fst_eq (G := F) u' m' (hF1 (u', m')) u_hat
    have h2 := fderiv_slice_snd_eq (G := F) u' m' (hF1 (u', m')) m_hat
    dsimp only [Φ]
    rw [hsplit, map_add, ← h1, ← h2, pdeHessianLagrangian_apply,
      fderiv_pdeLagrangian_adjoint_apply]
    dsimp only [F]; ring
  ext m_tilde
  rw [hdQ_eq]
  have hclm := hA_diff.hasFDerivAt.clm_apply hb_diff.hasFDerivAt
  change fderiv ℝ (fun m ↦ A m (b m)) mBar m_tilde = _
  rw [hclm.fderiv]
  simp only [add_apply, comp_apply, ContinuousLinearMap.flip_apply]
  have hsecond_zero : A mBar (fderiv ℝ b mBar m_tilde) = 0 := by
    have hb2 : (fderiv ℝ b mBar m_tilde).2 = 0 := by
      have hpr := (ContinuousLinearMap.snd ℝ U M).hasFDerivAt.comp mBar hb_diff.hasFDerivAt
      have hcst : HasFDerivAt (ContinuousLinearMap.snd ℝ U M ∘ b) (0 : M →L[ℝ] M) mBar :=
        hasFDerivAt_const m_hat mBar
      simpa using DFunLike.congr_fun (hpr.unique hcst) m_tilde
    have hpair_eq : fderiv ℝ b mBar m_tilde = ((fderiv ℝ b mBar m_tilde).1, 0) := by
      ext <;> simp [hb2]
    rw [hpair_eq]
    dsimp only [A]
    rw [← fderiv_slice_fst_eq (G := F) (u mBar) mBar (hF1 _) (fderiv ℝ b mBar m_tilde).1]
    exact DFunLike.congr_fun hL_u _
  have hfirst_eq : fderiv ℝ A mBar m_tilde (b mBar) =
      fderiv ℝ (fun m ↦ Φ (u m, m)) mBar m_tilde := by
    have hbm : b mBar = (u_hat, m_hat) := by simp [b, hu_hat]
    rw [hbm]
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (u_hat, m_hat)).hasFDerivAt.comp mBar
      hA_diff.hasFDerivAt
    change _ = fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (u_hat, m_hat)) ∘ A) mBar m_tilde
    rw [hcomp.fderiv]; rfl
  rw [hsecond_zero, zero_add, hfirst_eq, fderiv_comp_graph_apply (hΦ_diff _) (hu1 mBar) m_tilde]
  set u_tilde₀ : U := fderiv ℝ u mBar m_tilde
  have hR_sum0 : fderiv ℝ (fun u' ↦ R u' mBar) (u mBar) u_tilde₀ +
      fderiv ℝ (fun m' ↦ R (u mBar) m') mBar m_tilde = 0 := by
    have hg := fderiv_comp_graph_apply (F := Function.uncurry R) (hR1 _) (hu1 mBar) m_tilde
    dsimp only [Function.uncurry] at hg
    have h0 : fderiv ℝ (fun m ↦ R (u m) m) mBar m_tilde = 0 := by
      simp [show (fun m ↦ R (u m) m) = fun _ ↦ (0 : V) from funext hstate]
    rw [h0] at hg; exact hg.symm
  have hLH_u_eval : fderiv ℝ (fun u' ↦ Φ (u', mBar)) (u mBar) u_tilde₀ +
      ⟪fderiv ℝ (fun u' ↦ R u' mBar) (u mBar) u_tilde₀, v_hat⟫ = 0 := by
    have h0 := DFunLike.congr_fun hLH_u u_tilde₀
    simp_rw [hΦ_eq _ mBar] at h0
    have hΦu : DifferentiableAt ℝ (fun u' ↦ Φ (u', mBar)) (u mBar) :=
      DifferentiableAt.comp (g := Φ) (f := fun u' : U ↦ (u', mBar)) (u mBar)
        (hΦ_diff _) (by fun_prop)
    have hRu : DifferentiableAt ℝ (fun u' ↦ R u' mBar) (u mBar) :=
      DifferentiableAt.comp (g := Function.uncurry R) (f := fun u' : U ↦ (u', mBar)) (u mBar)
        (hR1 _) (by fun_prop)
    rwa [zero_apply, fderiv_pdeLagrangian_slice hΦu hRu v_hat u_tilde₀] at h0
  have hLH_m_eval :
      fderiv ℝ (fun m' ↦ pdeHessianLagrangian q R (u mBar) m' v u_hat m_hat v_hat) mBar m_tilde =
        fderiv ℝ (fun m' ↦ Φ (u mBar, m')) mBar m_tilde +
          ⟪fderiv ℝ (fun m' ↦ R (u mBar) m') mBar m_tilde, v_hat⟫ := by
    simp_rw [hΦ_eq (u mBar) _]
    have hΦm : DifferentiableAt ℝ (fun m' ↦ Φ (u mBar, m')) mBar :=
      DifferentiableAt.comp (g := Φ) (f := fun m' : M ↦ (u mBar, m')) mBar
        (hΦ_diff _) (by fun_prop)
    have hRm : DifferentiableAt ℝ (fun m' ↦ R (u mBar) m') mBar :=
      DifferentiableAt.comp (g := Function.uncurry R) (f := fun m' : M ↦ (u mBar, m')) mBar
        (hR1 _) (by fun_prop)
    exact fderiv_pdeLagrangian_slice hΦm hRm v_hat m_tilde
  have hinn_sum0 : ⟪fderiv ℝ (fun u' ↦ R u' mBar) (u mBar) u_tilde₀, v_hat⟫ +
      ⟪fderiv ℝ (fun m' ↦ R (u mBar) m') mBar m_tilde, v_hat⟫ = 0 := by
    rw [← inner_add_left, hR_sum0, inner_zero_left]
  linarith

/-- Pure Lagrangian-system corollary of `fderiv_fderiv_qoi_eq_fderiv_pdeHessianLagrangian`: when
the linearized state operator $\partial_u R(u(\bar{m}), \bar{m})$ is injective, the three
stationarity equations $\partial_u \mathcal{L} = 0$, $\partial_v \mathcal{L}_H = 0$, and
$\partial_u \mathcal{L}_H = 0$ imply $D^2 Q(\bar{m})\hat{m} = \partial_m \mathcal{L}_H$. -/
theorem fderiv_fderiv_qoi_eq_fderiv_pdeHessianLagrangian_of_injective
    {q : U → M → ℝ} {R : U → M → V} {u : M → U} {mBar m_hat : M} {v v_hat : V} {u_hat : U}
    (hq : ContDiff ℝ 2 (Function.uncurry q)) (hR : ContDiff ℝ 2 (Function.uncurry R))
    (hu : ContDiff ℝ 2 u) (hstate : ∀ m, R (u m) m = 0)
    (hinj : Function.Injective (fderiv ℝ (fun u' ↦ R u' mBar) (u mBar)))
    (hL_u : fderiv ℝ (fun u' ↦ pdeLagrangian q R u' mBar v) (u mBar) = 0)
    (hLH_v : fderiv ℝ (fun v' ↦ pdeHessianLagrangian q R (u mBar) mBar v' u_hat m_hat v_hat) v = 0)
    (hLH_u : fderiv ℝ (fun u' ↦ pdeHessianLagrangian q R u' mBar v u_hat m_hat v_hat)
      (u mBar) = 0) :
    fderiv ℝ (fun m ↦ fderiv ℝ (fun m' ↦ q (u m') m') m m_hat) mBar =
      fderiv ℝ (fun m' ↦ pdeHessianLagrangian q R (u mBar) m' v u_hat m_hat v_hat) mBar := by
  have hq1 := (hq.differentiable (by norm_num)) (u mBar, mBar)
  have hR1 := (hR.differentiable (by norm_num)) (u mBar, mBar)
  have hu1 := (hu.differentiable (by norm_num)) mBar
  have hincr := (fderiv_pdeHessianLagrangian_adjoint_eq_zero_iff hq1 hR1 v u_hat m_hat v_hat).mp
    hLH_v
  have hsum1 : fderiv ℝ (fun u' ↦ R u' mBar) (u mBar) u_hat +
      fderiv ℝ (fun m' ↦ R (u mBar) m') mBar m_hat = 0 := by
    apply @inner_self_eq_zero ℝ V _ _ _ |>.mp
    rw [inner_add_left, hincr _]; ring
  have hsum2 : fderiv ℝ (fun u' ↦ R u' mBar) (u mBar) (fderiv ℝ u mBar m_hat) +
      fderiv ℝ (fun m' ↦ R (u mBar) m') mBar m_hat = 0 := by
    have hg := fderiv_comp_graph_apply (F := Function.uncurry R) hR1 hu1 m_hat
    dsimp only [Function.uncurry] at hg
    have h0 : fderiv ℝ (fun m ↦ R (u m) m) mBar m_hat = 0 := by
      simp [show (fun m ↦ R (u m) m) = fun _ ↦ (0 : V) from funext hstate]
    rw [h0] at hg; exact hg.symm
  have hu_hat : u_hat = fderiv ℝ u mBar m_hat :=
    hinj (add_right_cancel (hsum1.trans hsum2.symm))
  exact fderiv_fderiv_qoi_eq_fderiv_pdeHessianLagrangian hq hR hu hstate hL_u hu_hat hLH_u

/-- Repaired weak Hessian-action identity for $Q(m) = q(u(m), m)$ expanding
$D^2 Q(\bar{m})[\hat{m}, \tilde{m}]$ in terms of $(u(\bar{m}), \bar{m}, v, \hat{u}, \hat{m},
\hat{v})$. -/
theorem fderiv_fderiv_qoi_eq_adjoint_hessian
    {q : U → M → ℝ} {R : U → M → V} {u : M → U} {mBar m_hat : M} {v v_hat : V} {u_hat : U}
    (hq : ContDiff ℝ 2 (Function.uncurry q)) (hR : ContDiff ℝ 2 (Function.uncurry R))
    (hu : ContDiff ℝ 2 u) (hstate : ∀ m, R (u m) m = 0)
    (hL_u : fderiv ℝ (fun u' ↦ pdeLagrangian q R u' mBar v) (u mBar) = 0)
    (hu_hat : u_hat = fderiv ℝ u mBar m_hat)
    (hLH_u : fderiv ℝ (fun u' ↦ pdeHessianLagrangian q R u' mBar v u_hat m_hat v_hat)
      (u mBar) = 0) (m_tilde : M) :
    fderiv ℝ (fun m ↦ fderiv ℝ (fun m' ↦ q (u m') m') m m_hat) mBar m_tilde =
      ⟪fderiv ℝ (fun m' ↦ R (u mBar) m') mBar m_tilde, v_hat⟫ +
        ⟪fderiv ℝ (fun m' ↦ fderiv ℝ (fun u' ↦ R u' m') (u mBar) u_hat) mBar m_tilde +
            fderiv ℝ (fun m' ↦ fderiv ℝ (fun m'' ↦ R (u mBar) m'') m' m_hat) mBar m_tilde, v⟫ +
        (fderiv ℝ (fun m' ↦ fderiv ℝ (fun u' ↦ q u' m') (u mBar) u_hat) mBar m_tilde +
          fderiv ℝ (fun m' ↦ fderiv ℝ (fun m'' ↦ q (u mBar) m'') m' m_hat) mBar m_tilde) := by
  rw [fderiv_fderiv_qoi_eq_fderiv_pdeHessianLagrangian hq hR hu hstate hL_u hu_hat hLH_u,
    fderiv_pdeHessianLagrangian_param_apply hq hR]

/-- Hilbert-space Hessian-operator form of `fderiv_fderiv_qoi_eq_adjoint_hessian` expressing
$\langle \mathrm{hessianOperator}\,Q\,\bar{m}\,\hat{m}, \tilde{m} \rangle$ via the repaired
incremental state and incremental adjoint system. -/
theorem inner_hessianOperator_qoi_eq_adjoint_hilbert
    {M₁ : Type*} [NormedAddCommGroup M₁] [InnerProductSpace ℝ M₁] [CompleteSpace M₁]
    {q : U → M₁ → ℝ} {R : U → M₁ → V} {u : M₁ → U} {mBar m_hat : M₁} {v v_hat : V} {u_hat : U}
    (hq : ContDiff ℝ 2 (Function.uncurry q)) (hR : ContDiff ℝ 2 (Function.uncurry R))
    (hu : ContDiff ℝ 2 u) (hstate : ∀ m, R (u m) m = 0)
    (hL_u : fderiv ℝ (fun u' ↦ pdeLagrangian q R u' mBar v) (u mBar) = 0)
    (hu_hat : u_hat = fderiv ℝ u mBar m_hat)
    (hLH_u : fderiv ℝ (fun u' ↦ pdeHessianLagrangian q R u' mBar v u_hat m_hat v_hat)
      (u mBar) = 0) (m_tilde : M₁) :
    ⟪TauCeti.hessianOperator (fun m ↦ q (u m) m) mBar m_hat, m_tilde⟫ =
      ⟪fderiv ℝ (fun m' ↦ R (u mBar) m') mBar m_tilde, v_hat⟫ +
        ⟪fderiv ℝ (fun m' ↦ fderiv ℝ (fun u' ↦ R u' m') (u mBar) u_hat) mBar m_tilde +
            fderiv ℝ (fun m' ↦ fderiv ℝ (fun m'' ↦ R (u mBar) m'') m' m_hat) mBar m_tilde, v⟫ +
        (fderiv ℝ (fun m' ↦ fderiv ℝ (fun u' ↦ q u' m') (u mBar) u_hat) mBar m_tilde +
          fderiv ℝ (fun m' ↦ fderiv ℝ (fun m'' ↦ q (u mBar) m'') m' m_hat) mBar m_tilde) := by
  have hQ_cd : ContDiff ℝ 2 (fun m ↦ q (u m) m) := hq.comp (hu.prodMk contDiff_id)
  have hDF := differentiable_fderiv_of_contDiff_two hQ_cd
  have hev : fderiv ℝ (fun m ↦ fderiv ℝ (fun m' ↦ q (u m') m') m m_hat) mBar m_tilde =
      fderiv ℝ (fderiv ℝ (fun m' ↦ q (u m') m')) mBar m_tilde m_hat := by
    have hc := (ContinuousLinearMap.apply ℝ ℝ m_hat).hasFDerivAt.comp mBar (hDF mBar).hasFDerivAt
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ m_hat) ∘ fderiv ℝ (fun m' ↦ q (u m') m'))
      mBar m_tilde = _
    rw [hc.fderiv]; rfl
  have hsym : ⟪TauCeti.hessianOperator (fun m ↦ q (u m) m) mBar m_hat, m_tilde⟫ =
      ⟪TauCeti.hessianOperator (fun m ↦ q (u m) m) mBar m_tilde, m_hat⟫ := by
    have hs := ((hQ_cd.contDiffAt (x := mBar)).isSelfAdjoint_hessianOperator).isSymmetric
      m_tilde m_hat
    rw [real_inner_comm m_tilde]
    exact hs.symm
  rw [hsym, TauCeti.inner_hessianOperator_left, ← hev]
  exact fderiv_fderiv_qoi_eq_adjoint_hessian hq hR hu hstate hL_u hu_hat hLH_u m_tilde

/-- Smooth genuine-carrier counterexample on complete real Hilbert spaces $U = M = V = \mathbb{R}$
demonstrating the three typographical omissions in the literal second-order displays of Section 2.2:
for $R(u, m) = u - 2m$, $u(m) = 2m$, $q(u, m) = u m$ (so $Q(m) = 2m^2$), $\bar{m} = 0$, and
$\hat{m} = \tilde{m} = 1$:
1. $v = 0$ solves $\partial_u \mathcal{L} = 0$, $\hat{u} = 2$ solves $\partial_v \mathcal{L}_H = 0$,
   and $\hat{v} = -1$ solves $\partial_u \mathcal{L}_H = 0$ (giving the true Hessian action
   $D^2 Q(0)[1, 1] = \partial_m \mathcal{L}_H(1) = 4$);
2. replacing $\hat{v}$ by $v$ on the left-hand side of the incremental adjoint equation fails;
3. replacing $D^2 Q(\bar{m})\hat{m}$ by $\partial^2_{mm} q\,\hat{m}$ fails ($0 \neq 4$);
4. replacing $\hat{u}$ by $\hat{m}$ inside $\partial^2_{um} q$ fails ($3 \neq 4$). -/
theorem exists_counterexample_literal_pde_hessian_eqs :
    ∃ (q : ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (mBar m_hat m_tilde u_hat v v_hat : ℝ),
      ContDiff ℝ 2 (Function.uncurry q) ∧ ContDiff ℝ 2 (Function.uncurry R) ∧ ContDiff ℝ 2 u ∧
      (∀ m, R (u m) m = 0) ∧
      Function.Injective (fderiv ℝ (fun u' ↦ R u' mBar) (u mBar)) ∧
      fderiv ℝ (fun u' ↦ pdeLagrangian q R u' mBar v) (u mBar) = 0 ∧
      fderiv ℝ (fun v' ↦ pdeHessianLagrangian q R (u mBar) mBar v' u_hat m_hat v_hat) v = 0 ∧
      fderiv ℝ (fun u' ↦ pdeHessianLagrangian q R u' mBar v u_hat m_hat v_hat) (u mBar) = 0 ∧
      ⟪(fderiv ℝ (fun u' ↦ R u' mBar) (u mBar)).adjoint v, (1 : ℝ)⟫ ≠
        -⟪fderiv ℝ (fun u' ↦ fderiv ℝ (fun u'' ↦ R u'' mBar) u' u_hat) (u mBar) 1 +
            fderiv ℝ (fun u' ↦ fderiv ℝ (fun m' ↦ R u' m') mBar m_hat) (u mBar) 1, v⟫ -
          (fderiv ℝ (fun u' ↦ fderiv ℝ (fun u'' ↦ q u'' mBar) u' u_hat) (u mBar) 1 +
            fderiv ℝ (fun u' ↦ fderiv ℝ (fun m' ↦ q u' m') mBar m_hat) (u mBar) 1) ∧
      fderiv ℝ (fun m' ↦ fderiv ℝ (fun m'' ↦ q (u mBar) m'') m' m_hat) mBar m_tilde ≠
        fderiv ℝ (fun m' ↦ pdeHessianLagrangian q R (u mBar) m' v u_hat m_hat v_hat)
          mBar m_tilde ∧
      ⟪TauCeti.hessianOperator (fun m ↦ q (u m) m) mBar m_hat, m_tilde⟫ ≠
        ⟪fderiv ℝ (fun m' ↦ R (u mBar) m') mBar m_tilde, v_hat⟫ +
          ⟪fderiv ℝ (fun m' ↦ fderiv ℝ (fun u' ↦ R u' m') (u mBar) m_hat) mBar m_tilde +
              fderiv ℝ (fun m' ↦ fderiv ℝ (fun m'' ↦ R (u mBar) m'') m' m_hat) mBar m_tilde, v⟫ +
          (fderiv ℝ (fun m' ↦ fderiv ℝ (fun u' ↦ q u' m') (u mBar) m_hat) mBar m_tilde +
            fderiv ℝ (fun m' ↦ fderiv ℝ (fun m'' ↦ q (u mBar) m'') m' m_hat) mBar m_tilde) := by
  let q : ℝ → ℝ → ℝ := fun u' m' ↦ u' * m'
  let R : ℝ → ℝ → ℝ := fun u' m' ↦ u' - 2 * m'
  let u : ℝ → ℝ := fun m' ↦ 2 * m'
  have hq_cd : ContDiff ℝ 2 (Function.uncurry q) := contDiff_fst.mul contDiff_snd
  have hR_cd : ContDiff ℝ 2 (Function.uncurry R) :=
    contDiff_fst.sub (contDiff_const.mul contDiff_snd)
  have hu_cd : ContDiff ℝ 2 u := contDiff_const.mul contDiff_id
  have hlin (a b x₀ : ℝ) : fderiv ℝ (fun t : ℝ ↦ a * t + b) x₀ =
      a • ContinuousLinearMap.id ℝ ℝ := by
    have h : HasFDerivAt (fun t : ℝ ↦ a * t + b) (a • ContinuousLinearMap.id ℝ ℝ + 0) x₀ :=
      ((hasFDerivAt_id x₀).const_mul a).add (hasFDerivAt_const b x₀)
    rw [add_zero] at h; exact h.fderiv
  have hRu0 (u' m' : ℝ) : fderiv ℝ (fun x ↦ R x m') u' = ContinuousLinearMap.id ℝ ℝ := by
    have heq : (fun x : ℝ ↦ R x m') = fun x ↦ 1 * x + (-2 * m') := by ext x; simp [R]; ring
    rw [heq, hlin, one_smul]
  have hRm0 (u' m' : ℝ) : fderiv ℝ (fun y ↦ R u' y) m' = (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    have heq : (fun y : ℝ ↦ R u' y) = fun y ↦ (-2) * y + u' := by ext y; simp [R]; ring
    rw [heq, hlin]
  have hqu0 (u' m' : ℝ) : fderiv ℝ (fun x ↦ q x m') u' = m' • ContinuousLinearMap.id ℝ ℝ := by
    have heq : (fun x : ℝ ↦ q x m') = fun x ↦ m' * x + 0 := by ext x; simp [q]; ring
    rw [heq, hlin]
  have hqm0 (u' m' : ℝ) : fderiv ℝ (fun y ↦ q u' y) m' = u' • ContinuousLinearMap.id ℝ ℝ := by
    have heq : (fun y : ℝ ↦ q u' y) = fun y ↦ u' * y + 0 := by ext y; simp [q]
    rw [heq, hlin]
  have hL_u : fderiv ℝ (fun u' ↦ pdeLagrangian q R u' 0 (0 : ℝ)) (u 0) = 0 := by
    have hfn : (fun u' : ℝ ↦ pdeLagrangian q R u' 0 (0 : ℝ)) = fun _ ↦ 0 := by
      ext u'; simp [pdeLagrangian_apply, q, R]
    rw [hfn]; exact fderiv_const_apply 0
  have hLH_v :
      fderiv ℝ (fun v' ↦ pdeHessianLagrangian q R (u 0) 0 v' 2 1 (-1 : ℝ)) (0 : ℝ) = 0 := by
    rw [fderiv_pdeHessianLagrangian_adjoint_eq_zero_iff
      ((hq_cd.differentiable (by norm_num)) _) ((hR_cd.differentiable (by norm_num)) _)]
    intro v_tilde; simp [hRu0, hRm0]
  have hLH_u : fderiv ℝ (fun u' ↦ pdeHessianLagrangian q R u' 0 (0 : ℝ) 2 1 (-1 : ℝ))
      (u 0) = 0 := by
    have hfn : (fun u' : ℝ ↦ pdeHessianLagrangian q R u' 0 (0 : ℝ) 2 1 (-1 : ℝ)) =
        fun _ ↦ 0 := by
      ext u'
      rw [pdeHessianLagrangian_eq_slices
        ((hq_cd.differentiable (by norm_num)) _) ((hR_cd.differentiable (by norm_num)) _)]
      simp [hqu0, hqm0, R]
    rw [hfn]; exact fderiv_const_apply 0
  have hLH_m :
      fderiv ℝ (fun m' ↦ pdeHessianLagrangian q R (u 0) m' (0 : ℝ) 2 1 (-1 : ℝ)) 0 1 = 4 := by
    have hfn : (fun m' : ℝ ↦ pdeHessianLagrangian q R (u 0) m' (0 : ℝ) 2 1 (-1 : ℝ)) =
        fun m' ↦ 4 * m' + 0 := by
      ext m'
      rw [pdeHessianLagrangian_eq_slices
        ((hq_cd.differentiable (by norm_num)) _) ((hR_cd.differentiable (by norm_num)) _)]
      simp [u, hqu0, hqm0, R]; ring
    rw [hfn, hlin]; simp
  have hu_hat : (2 : ℝ) = fderiv ℝ u 0 1 := by
    have heq : u = fun m' : ℝ ↦ 2 * m' + 0 := by ext m'; simp [u]
    rw [heq, hlin]; simp
  have hhess : ⟪TauCeti.hessianOperator (fun m ↦ q (u m) m) 0 1, (1 : ℝ)⟫ = 4 := by
    rw [inner_hessianOperator_qoi_eq_adjoint_hilbert hq_cd hR_cd hu_cd (fun m ↦ by simp [R, u])
      hL_u hu_hat hLH_u 1, ← fderiv_pdeHessianLagrangian_param_apply hq_cd hR_cd, hLH_m]
  have hd_mm : fderiv ℝ (fun m' : ℝ ↦ fderiv ℝ (fun m'' ↦ q (u 0) m'') m' 1) 0 1 = 0 := by
    have heq : (fun m' : ℝ ↦ fderiv ℝ (fun m'' ↦ q (u 0) m'') m' 1) = fun _ ↦ 0 := by
      ext m'; simp [hqm0, u]
    rw [heq, fderiv_const_apply]; rfl
  refine ⟨q, R, u, 0, 1, 1, 2, 0, -1, hq_cd, hR_cd, hu_cd, fun m ↦ by simp [R, u],
    by rw [hRu0]; exact Function.injective_id, hL_u, hLH_v, hLH_u, ?_, ?_, ?_⟩
  · have hd1 : fderiv ℝ (fun u' : ℝ ↦ fderiv ℝ (fun u'' ↦ q u'' 0) u' 2) (u 0) 1 = 0 := by
      have heq : (fun u' : ℝ ↦ fderiv ℝ (fun u'' ↦ q u'' 0) u' 2) = fun _ ↦ 0 := by
        ext u'; simp [hqu0]
      rw [heq, fderiv_const_apply]; rfl
    have hd2 : fderiv ℝ (fun u' : ℝ ↦ fderiv ℝ (fun m' ↦ q u' m') 0 1) (u 0) 1 = 1 := by
      have heq : (fun u' : ℝ ↦ fderiv ℝ (fun m' ↦ q u' m') 0 1) = fun u' ↦ 1 * u' + 0 := by
        ext u'; simp [hqm0]
      rw [heq, hlin]; simp
    rw [map_zero, inner_zero_left, inner_zero_right, neg_zero, zero_sub, hd1, hd2]
    norm_num
  · rw [hd_mm, hLH_m]; norm_num
  · have hd_um_lit : fderiv ℝ (fun m' : ℝ ↦ fderiv ℝ (fun u' ↦ q u' m') (u 0) 1) 0 1 = 1 := by
      have heq : (fun m' : ℝ ↦ fderiv ℝ (fun u' ↦ q u' m') (u 0) 1) = fun m' ↦ 1 * m' + 0 := by
        ext m'; simp [hqu0]
      rw [heq, hlin]; simp
    rw [hhess, hRm0, inner_zero_right, add_zero, hd_um_lit, hd_mm]
    simp; norm_num

end AdjointGradient

end Papers.arxiv_2408_06615
