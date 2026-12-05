module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pipi Hu, "A note on the adjoint method for
   neural ordinary differential equation network", arXiv:2402.15141v1,
   https://arxiv.org/abs/2402.15141v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2402_15141.AdjointProof
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Flow Representation of the Adjoint Multiplier (Lemma 2) and Section 4 Direct Derivation

This module formalizes the second half of Section 3 (duality of linear ODE systems and Lemma 2)
and Section 4 (direct partial differentiation proof of the adjoint method) of
Pipi Hu, *"A note on the adjoint method for neural ordinary differential equation network"*
(`arXiv:2402.15141v1`):

1. **Duality of linear ODE systems (`main.tex:215-225`)**:
   - The forward variational ODE $\dot{\eta}(t) = A(t)\eta(t)$ and backward adjoint ODE
     $\dot{a}(t) = -(a(t) \circ_L A(t))$ conserve the bilinear pairing $a(t)(\eta(t))$ along
     $[t_0, t_f]$ (`hasDerivAt_adjoint_homogeneous_pairing`, `adjoint_homogeneous_pairing_const`).
2. **Lemma 2 (`\label{lemma.a}`, `main.tex:229-280`)**:
   - For time-independent control parameters $\theta$, the state-to-terminal loss sensitivity
     $\lambda(t) = -\frac{\partial L(z(t_f))}{\partial z(t)}$ defined via the nonautonomous ODE flow
     `ODE.nonautFlow F t₀ tf` (`flowTerminalMultiplier`) satisfies the semigroup chain rule
     (`flowTerminalMultiplier_chain_rule`), the difference identity
     (`flowTerminalMultiplier_sub_eq`), the terminal condition
     (`flowTerminalMultiplier_terminal`), and coincides with any solution $a(t)$ of the backward
     adjoint ODE (`lemma_a_eq_flowTerminalMultiplier`, `hasDerivWithinAt_flowTerminalMultiplier`).
3. **Section 4 (`main.tex:283-309`)**:
   - Rewriting the Lagrange cost functional via integration by parts before differentiating
     (`lagrangeCostByParts`, `lagrangeCost_eq_lagrangeCostByParts`) and differentiating directly
     with respect to $\theta$ (`section4_direct_gradient_decomposition`,
     `section4_direct_gradient_of_adjoint`, `section4_direct_gradient_of_ode`).

## Main declarations

- `Papers.arxiv_2402_15141.hasDerivAt_adjoint_variational_pairing`: pairing derivative for
  inhomogeneous variational and backward adjoint ODEs.
- `Papers.arxiv_2402_15141.adjoint_homogeneous_pairing_const`: conservation of $a(t)(\eta(t))$.
- `Papers.arxiv_2402_15141.flowTerminalMultiplier`:
  $\lambda(t) = -\frac{\partial L}{\partial z(t)}$ along `ODE.nonautFlow` (eq. (19)).
- `Papers.arxiv_2402_15141.flowTerminalMultiplier_chain_rule`: semigroup chain rule (eq. (21)).
- `Papers.arxiv_2402_15141.flowTerminalMultiplier_sub_eq`: increment identity (eq. (22)).
- `Papers.arxiv_2402_15141.lemma_a_eq_flowTerminalMultiplier`: Lemma 2.
- `Papers.arxiv_2402_15141.lagrangeCostByParts`: integrated-by-parts Lagrange cost (eq. (28)).
- `Papers.arxiv_2402_15141.section4_direct_gradient_of_adjoint`: Section 4 direct derivation
  (eq. (30)).

## Source correspondence

- Linear system duality (`main.tex:215-225`) ↔ `hasDerivAt_adjoint_homogeneous_pairing`,
  `adjoint_homogeneous_pairing_const`
- Lemma 2 (`\label{lemma.a}`, `main.tex:229-280`) ↔ `lemma_a_eq_flowTerminalMultiplier`,
  `flowTerminalMultiplier_chain_rule`, `flowTerminalMultiplier_sub_eq`,
  `hasDerivWithinAt_flowTerminalMultiplier`
- Section 4 (`main.tex:283-309`) ↔ `lagrangeCost_eq_lagrangeCostByParts`,
  `section4_direct_gradient_decomposition`, `section4_direct_gradient_of_adjoint`,
  `section4_direct_gradient_of_ode`

## Formalization Notes

None in Lemma 2 or Section 4.
-/

public section

namespace Papers.arxiv_2402_15141

open MeasureTheory Set Filter Topology intervalIntegral

section LinearAdjointDualityAndLemma2

variable {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Duality between the backward adjoint equation $\dot{a}(t) = -(a(t) \circ_L f_z(t))$ and the
inhomogeneous variational equation $\dot{\eta}(t) = f_z(t)\eta(t) + f_\theta(t)\zeta(t)$
(`main.tex:215-224`):
$\frac{d}{dt}\bigl(a(t)(\eta(t))\bigr) = a(t)\bigl(f_\theta(t)\zeta(t)\bigr)$. -/
theorem hasDerivAt_adjoint_variational_pairing {a : ℝ → Z →L[ℝ] ℝ}
    {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z} {η : ℝ → Z} {ζ : ℝ → Θ} {t : ℝ}
    (ha : HasDerivAt a (adjointRhs fz a t) t)
    (hη : HasDerivAt η (variationalRhs fz fθ η ζ t) t) :
    HasDerivAt (fun s ↦ a s (η s)) (a t (fθ t (ζ t))) t := by
  have h := ha.clm_apply hη
  have heq : adjointRhs fz a t (η t) + a t (variationalRhs fz fθ η ζ t) = a t (fθ t (ζ t)) := by
    simp only [adjointRhs_apply, variationalRhs_apply, map_add]
    ring
  rwa [heq] at h

/-- Duality of homogeneous linear systems $\dot{\eta}(t) = A(t)\eta(t)$ and
$\dot{a}(t) = -(a(t) \circ_L A(t))$ (`main.tex:215-224`): the pairing $t \mapsto a(t)(\eta(t))$ has
zero derivative. -/
theorem hasDerivAt_adjoint_homogeneous_pairing {a : ℝ → Z →L[ℝ] ℝ}
    {A : ℝ → Z →L[ℝ] Z} {η : ℝ → Z} {t : ℝ}
    (ha : HasDerivAt a (adjointRhs A a t) t)
    (hη : HasDerivAt η (A t (η t)) t) :
    HasDerivAt (fun s ↦ a s (η s)) 0 t := by
  have h := ha.clm_apply hη
  have heq : adjointRhs A a t (η t) + a t (A t (η t)) = 0 := by
    simp only [adjointRhs_apply, neg_add_cancel]
  rwa [heq] at h

/-- Conservation of the bilinear pairing $a(t)(\eta(t))$ along any interval $[t_0, t_f]$ for
mutually adjoint homogeneous linear ODE systems $\dot{\eta}(t) = A(t)\eta(t)$ and
$\dot{a}(t) = -(a(t) \circ_L A(t))$ (`main.tex:224`). -/
theorem adjoint_homogeneous_pairing_const {a : ℝ → Z →L[ℝ] ℝ} {A : ℝ → Z →L[ℝ] Z}
    {η : ℝ → Z} {t₀ tf : ℝ}
    (ha : ∀ t ∈ uIcc t₀ tf, HasDerivAt a (adjointRhs A a t) t)
    (hη : ∀ t ∈ uIcc t₀ tf, HasDerivAt η (A t (η t)) t) :
    a tf (η tf) = a t₀ (η t₀) := by
  have hftc := integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_adjoint_homogeneous_pairing (ha t ht) (hη t ht))
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  linarith

/-- Closed-interval form of pairing conservation: if $\dot{a}(s) = -(a(s) \circ_L A(s))$ and
$\dot{\eta}(s) = A(s)\eta(s)$ hold as derivatives within $[t_0, t_f]$ at every
$s \in [t_0, t_f]$, then $a(t_f)(\eta(t_f)) = a(t_0)(\eta(t_0))$. -/
theorem adjoint_homogeneous_pairing_const_within {a : ℝ → Z →L[ℝ] ℝ} {A : ℝ → Z →L[ℝ] Z}
    {η : ℝ → Z} {t₀ tf : ℝ} (hle : t₀ ≤ tf)
    (ha : ∀ s ∈ Icc t₀ tf, HasDerivWithinAt a (adjointRhs A a s) (Icc t₀ tf) s)
    (hη : ∀ s ∈ Icc t₀ tf, HasDerivWithinAt η (A s (η s)) (Icc t₀ tf) s) :
    a tf (η tf) = a t₀ (η t₀) := by
  have hpair : ∀ s ∈ Icc t₀ tf, HasDerivWithinAt (fun r ↦ a r (η r)) 0 (Icc t₀ tf) s := by
    intro s hs
    have h := (ha s hs).clm_apply (hη s hs)
    have heq : adjointRhs A a s (η s) + a s (A s (η s)) = 0 := by
      simp only [adjointRhs_apply, neg_add_cancel]
    rwa [heq] at h
  by_cases hlt : t₀ < tf
  · have hcont : ContinuousOn (fun s ↦ a s (η s)) (Icc t₀ tf) :=
      fun s hs ↦ (hpair s hs).continuousWithinAt
    have hderiv : ∀ s ∈ Ioo t₀ tf, HasDerivAt (fun r ↦ a r (η r)) 0 s :=
      fun s hs ↦ (hpair s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    obtain ⟨c, _, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun s ↦ a s (η s)) (fun _ ↦ 0) hlt hcont hderiv
    have hne : tf - t₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right hne)
  · have heq : t₀ = tf := le_antisymm hle (not_lt.mp hlt)
    rw [heq]

/-- State-to-terminal loss sensitivity multiplier
$\lambda(t) = -\frac{\partial L(z(t_f))}{\partial z(t)}$ defined along the nonautonomous ODE flow
`ODE.nonautFlow F t₀ tf` (`main.tex:238-240`). -/
noncomputable def flowTerminalMultiplier (L : Z → ℝ) (F : ℝ → Z → Z)
    (t₀ tf : ℝ) (z₀ : Z) (t : ℝ) : Z →L[ℝ] ℝ :=
  -fderiv ℝ (fun z : Z ↦ L (ODE.nonautFlow F t₀ tf t z tf))
    (ODE.nonautFlow F t₀ tf t₀ z₀ t)

theorem flowTerminalMultiplier_def (L : Z → ℝ) (F : ℝ → Z → Z)
    (t₀ tf : ℝ) (z₀ : Z) (t : ℝ) :
    flowTerminalMultiplier L F t₀ tf z₀ t =
      -fderiv ℝ (fun z : Z ↦ L (ODE.nonautFlow F t₀ tf t z tf))
        (ODE.nonautFlow F t₀ tf t₀ z₀ t) := by rfl

/-- Factored form of $\lambda(t)$ when $L$ is differentiable at $z^*(t_f)$ and the flow
$z \mapsto \Phi(t, t_f, z)$ is differentiable at $z^*(t)$:
$\lambda(t) = -dL(z^*(t_f)) \circ_L D_z\Phi(t, t_f)(z^*(t))$. -/
theorem flowTerminalMultiplier_eq_comp {L : Z → ℝ} {F : ℝ → Z → Z} {t₀ tf t : ℝ} {z₀ : Z}
    (ht₀ : t₀ ∈ Icc t₀ tf) (htf : tf ∈ Icc t₀ tf) (ht : t ∈ Icc t₀ tf)
    [CompleteSpace Z] {K : ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc t₀ tf ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc t₀ tf, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖)
    (hL : DifferentiableAt ℝ L (ODE.nonautFlow F t₀ tf t₀ z₀ tf))
    (hΦ : DifferentiableAt ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf t z tf)
      (ODE.nonautFlow F t₀ tf t₀ z₀ t)) :
    flowTerminalMultiplier L F t₀ tf z₀ t =
      -(fderiv ℝ L (ODE.nonautFlow F t₀ tf t₀ z₀ tf) ∘L
        fderiv ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf t z tf)
          (ODE.nonautFlow F t₀ tf t₀ z₀ t)) := by
  unfold flowTerminalMultiplier
  have hcomp_pt : ODE.nonautFlow F t₀ tf t (ODE.nonautFlow F t₀ tf t₀ z₀ t) tf =
      ODE.nonautFlow F t₀ tf t₀ z₀ tf :=
    ODE.nonautFlow_comp ht₀ ht htf hF_cont hF_lip z₀
  have hL' : DifferentiableAt ℝ L
      (ODE.nonautFlow F t₀ tf t (ODE.nonautFlow F t₀ tf t₀ z₀ t) tf) := by
    rwa [hcomp_pt]
  change -fderiv ℝ (L ∘ fun z : Z ↦ ODE.nonautFlow F t₀ tf t z tf)
      (ODE.nonautFlow F t₀ tf t₀ z₀ t) = _
  rw [fderiv_comp (ODE.nonautFlow F t₀ tf t₀ z₀ t) hL' hΦ, hcomp_pt]

/-- **Equation (27)** (`main.tex:275-278`): At the terminal time $t = t_f$,
$\lambda(t_f) = -\frac{\partial L}{\partial z(t_f)}$. -/
theorem flowTerminalMultiplier_terminal (L : Z → ℝ) (F : ℝ → Z → Z) {t₀ tf : ℝ}
    (hle : t₀ ≤ tf) (z₀ : Z) :
    flowTerminalMultiplier L F t₀ tf z₀ tf =
      -fderiv ℝ L (ODE.nonautFlow F t₀ tf t₀ z₀ tf) := by
  unfold flowTerminalMultiplier
  have htf : tf ∈ Icc t₀ tf := right_mem_Icc.mpr hle
  have hinit : (fun z : Z ↦ L (ODE.nonautFlow F t₀ tf tf z tf)) = L := by
    ext z; rw [ODE.nonautFlow_init F htf z]
  rw [hinit]

/-- **Equation (21)** (`main.tex:250-252`): Semigroup chain rule for the state-to-terminal loss
multiplier across intermediate times $t, s \in [t_0, t_f]$ (where $s = t + \epsilon$ in the paper):
$\lambda(t) = -\frac{\partial L}{\partial z(s)} \frac{\partial z(s)}{\partial z(t)}
= \lambda(s) \circ_L D_z\Phi(t, s)(z^*(t))$. -/
theorem flowTerminalMultiplier_chain_rule [CompleteSpace Z] {L : Z → ℝ} {F : ℝ → Z → Z}
    {t₀ tf K t s : ℝ} {z₀ : Z}
    (ht₀ : t₀ ∈ Icc t₀ tf) (htf : tf ∈ Icc t₀ tf)
    (ht : t ∈ Icc t₀ tf) (hs : s ∈ Icc t₀ tf)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc t₀ tf ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc t₀ tf, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖)
    (hL : DifferentiableAt ℝ L (ODE.nonautFlow F t₀ tf t₀ z₀ tf))
    (hΦ_s : DifferentiableAt ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf s z tf)
      (ODE.nonautFlow F t₀ tf t₀ z₀ s))
    (hΦ_ts : DifferentiableAt ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf t z s)
      (ODE.nonautFlow F t₀ tf t₀ z₀ t)) :
    flowTerminalMultiplier L F t₀ tf z₀ t =
      flowTerminalMultiplier L F t₀ tf z₀ s ∘L
        fderiv ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf t z s)
          (ODE.nonautFlow F t₀ tf t₀ z₀ t) := by
  unfold flowTerminalMultiplier
  have hflow_eq : (fun z : Z ↦ L (ODE.nonautFlow F t₀ tf t z tf)) =
      (fun w : Z ↦ L (ODE.nonautFlow F t₀ tf s w tf)) ∘
        (fun z : Z ↦ ODE.nonautFlow F t₀ tf t z s) := by
    ext z
    simp only [Function.comp_apply, ODE.nonautFlow_comp ht hs htf hF_cont hF_lip z]
  have hpt_s : ODE.nonautFlow F t₀ tf t (ODE.nonautFlow F t₀ tf t₀ z₀ t) s =
      ODE.nonautFlow F t₀ tf t₀ z₀ s :=
    ODE.nonautFlow_comp ht₀ ht hs hF_cont hF_lip z₀
  have hpt_tf : ODE.nonautFlow F t₀ tf s (ODE.nonautFlow F t₀ tf t₀ z₀ s) tf =
      ODE.nonautFlow F t₀ tf t₀ z₀ tf :=
    ODE.nonautFlow_comp ht₀ hs htf hF_cont hF_lip z₀
  have hL_tf : DifferentiableAt ℝ L
      (ODE.nonautFlow F t₀ tf s (ODE.nonautFlow F t₀ tf t₀ z₀ s) tf) := by
    rwa [hpt_tf]
  have hLs : DifferentiableAt ℝ (fun w : Z ↦ L (ODE.nonautFlow F t₀ tf s w tf))
      (ODE.nonautFlow F t₀ tf t (ODE.nonautFlow F t₀ tf t₀ z₀ t) s) := by
    rw [hpt_s]
    exact hL_tf.comp (ODE.nonautFlow F t₀ tf t₀ z₀ s) hΦ_s
  rw [hflow_eq, fderiv_comp (ODE.nonautFlow F t₀ tf t₀ z₀ t) hLs hΦ_ts, hpt_s,
    ContinuousLinearMap.neg_comp]

/-- **Equation (22)** (`\label{eq.lambdad}`, `main.tex:254-256`): Difference identity for
$\lambda(s) - \lambda(t)$ (with $s = t + \epsilon$):
$\lambda(s) - \lambda(t) = (-\lambda(s)) \circ_L \bigl(D_z\Phi(t, s)(z^*(t)) - I\bigr)
= \frac{\partial L}{\partial z(s)} \bigl(\frac{\partial z(s)}{\partial z(t)} - I\bigr)$. -/
theorem flowTerminalMultiplier_sub_eq [CompleteSpace Z] {L : Z → ℝ} {F : ℝ → Z → Z}
    {t₀ tf K t s : ℝ} {z₀ : Z}
    (ht₀ : t₀ ∈ Icc t₀ tf) (htf : tf ∈ Icc t₀ tf)
    (ht : t ∈ Icc t₀ tf) (hs : s ∈ Icc t₀ tf)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc t₀ tf ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc t₀ tf, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖)
    (hL : DifferentiableAt ℝ L (ODE.nonautFlow F t₀ tf t₀ z₀ tf))
    (hΦ_s : DifferentiableAt ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf s z tf)
      (ODE.nonautFlow F t₀ tf t₀ z₀ s))
    (hΦ_ts : DifferentiableAt ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf t z s)
      (ODE.nonautFlow F t₀ tf t₀ z₀ t)) :
    flowTerminalMultiplier L F t₀ tf z₀ s - flowTerminalMultiplier L F t₀ tf z₀ t =
      (-flowTerminalMultiplier L F t₀ tf z₀ s) ∘L
        (fderiv ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf t z s)
          (ODE.nonautFlow F t₀ tf t₀ z₀ t) - ContinuousLinearMap.id ℝ Z) := by
  rw [flowTerminalMultiplier_chain_rule ht₀ htf ht hs hF_cont hF_lip hL hΦ_s hΦ_ts]
  ext v
  simp only [sub_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_sub]
  ring

/-- **Lemma 2** (`\label{lemma.a}`, `main.tex:229-280`):
For the control problem of the neural ODE with time-independent control parameter $\theta$, any
multiplier $a : \mathbb{R} \to (Z \toL[\mathbb{R}] \mathbb{R})$ satisfying the backward adjoint ODE
$\dot{a}(t) = -(a(t) \circ_L \frac{\partial f}{\partial z}\big|_{z^*(t)})$ on $[t_0, t_f]$ with
terminal condition $a(t_f) = -\frac{\partial L}{\partial z(t_f)}\big|_{z^*(t_f)}$ has the form
$a(t) = -\frac{\partial L(z(t_f))}{\partial z(t)} = \mathrm{flowTerminalMultiplier}\ L\ F\ t_0\
t_f\ z_0\ t$ for every $t \in [t_0, t_f]$. -/
theorem lemma_a_eq_flowTerminalMultiplier [CompleteSpace Z] {L : Z → ℝ} {F : ℝ → Z → Z}
    {a : ℝ → Z →L[ℝ] ℝ} {t₀ tf K : ℝ} {z₀ : Z}
    (hle : t₀ ≤ tf)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc t₀ tf ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc t₀ tf, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖)
    (hL : DifferentiableAt ℝ L (ODE.nonautFlow F t₀ tf t₀ z₀ tf))
    (hΦ_diff : ∀ s ∈ Icc t₀ tf, ∀ r ∈ Icc t₀ tf,
      DifferentiableAt ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf s z r)
        (ODE.nonautFlow F t₀ tf t₀ z₀ s))
    (hJ_deriv : ∀ v : Z, ∀ s ∈ Icc t₀ tf,
      HasDerivWithinAt
        (fun r : ℝ ↦ fderiv ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf t₀ z r) z₀ v)
        (fderiv ℝ (F s) (ODE.nonautFlow F t₀ tf t₀ z₀ s)
          (fderiv ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf t₀ z s) z₀ v))
        (Icc t₀ tf) s)
    (ha_ode : ∀ s ∈ Icc t₀ tf,
      HasDerivWithinAt a
        (adjointRhs (fun r ↦ fderiv ℝ (F r) (ODE.nonautFlow F t₀ tf t₀ z₀ r)) a s)
        (Icc t₀ tf) s)
    (ha_tf : a tf = -fderiv ℝ L (ODE.nonautFlow F t₀ tf t₀ z₀ tf))
    {t : ℝ} (ht : t ∈ Icc t₀ tf) :
    a t = flowTerminalMultiplier L F t₀ tf z₀ t := by
  have ht₀ : t₀ ∈ Icc t₀ tf := left_mem_Icc.mpr hle
  have htf : tf ∈ Icc t₀ tf := right_mem_Icc.mpr hle
  ext w
  let v : Z := fderiv ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf t z t₀)
    (ODE.nonautFlow F t₀ tf t₀ z₀ t) w
  have hsub : Icc t tf ⊆ Icc t₀ tf := Icc_subset_Icc ht.1 le_rfl
  have hconst : a tf (fderiv ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf t₀ z tf) z₀ v) =
      a t (fderiv ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf t₀ z t) z₀ v) :=
    adjoint_homogeneous_pairing_const_within
      (A := fun r ↦ fderiv ℝ (F r) (ODE.nonautFlow F t₀ tf t₀ z₀ r)) ht.2
      (fun s hs ↦ (ha_ode s (hsub hs)).mono hsub) (fun s hs ↦ (hJ_deriv v s (hsub hs)).mono hsub)
  have hinv_fn :
      ((fun z : Z ↦ ODE.nonautFlow F t₀ tf t₀ z t) ∘
        (fun z : Z ↦ ODE.nonautFlow F t₀ tf t z t₀)) = fun z : Z ↦ z := by
    ext z
    exact ODE.nonautFlow_inv ht ht₀ hF_cont hF_lip z
  have hpt_t₀ : ODE.nonautFlow F t₀ tf t (ODE.nonautFlow F t₀ tf t₀ z₀ t) t₀ = z₀ :=
    ODE.nonautFlow_inv ht₀ ht hF_cont hF_lip z₀
  have hdiff_t₀t : DifferentiableAt ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf t₀ z t)
      (ODE.nonautFlow F t₀ tf t (ODE.nonautFlow F t₀ tf t₀ z₀ t) t₀) := by
    rw [hpt_t₀]
    simpa only [ODE.nonautFlow_init F ht₀ z₀] using hΦ_diff t₀ ht₀ t ht
  have hdiff_tt₀ : DifferentiableAt ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf t z t₀)
      (ODE.nonautFlow F t₀ tf t₀ z₀ t) :=
    hΦ_diff t ht t₀ ht₀
  have hfderiv_inv := congrArg (fun L : Z →L[ℝ] Z ↦ L w)
    ((congrArg (fun g : Z → Z ↦ fderiv ℝ g (ODE.nonautFlow F t₀ tf t₀ z₀ t)) hinv_fn).symm.trans
      (fderiv_comp (ODE.nonautFlow F t₀ tf t₀ z₀ t) hdiff_t₀t hdiff_tt₀))
  rw [fderiv_fun_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, hpt_t₀]
    at hfderiv_inv
  have hchain₀ := flowTerminalMultiplier_chain_rule ht₀ htf ht₀ ht hF_cont hF_lip hL
    (hΦ_diff t ht tf htf) (by simpa only [ODE.nonautFlow_init F ht₀ z₀] using hΦ_diff t₀ ht₀ t ht)
  have hchain_tf := flowTerminalMultiplier_chain_rule ht₀ htf ht₀ htf hF_cont hF_lip hL
    (hΦ_diff tf htf tf htf)
    (by simpa only [ODE.nonautFlow_init F ht₀ z₀] using hΦ_diff t₀ ht₀ tf htf)
  rw [flowTerminalMultiplier_terminal L F hle z₀] at hchain_tf
  have hlam_eq : a tf (fderiv ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf t₀ z tf) z₀ v) =
      flowTerminalMultiplier L F t₀ tf z₀ t
        (fderiv ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf t₀ z t) z₀ v) := by
    rw [ha_tf]
    have h1 := congrArg (fun L : Z →L[ℝ] ℝ ↦ L v) (hchain_tf.symm.trans hchain₀)
    simpa only [ContinuousLinearMap.comp_apply, ODE.nonautFlow_init F ht₀ z₀] using h1
  rw [hfderiv_inv]
  exact hconst.symm.trans hlam_eq

/-- **Equation (26)** (`main.tex:271-274`): As a consequence of Lemma 2, the state-to-terminal loss
multiplier $\lambda(t) = \mathrm{flowTerminalMultiplier}\ L\ F\ t_0\ t_f\ z_0\ t$ satisfies the
backward adjoint ODE
$\dot{\lambda}(t) = -\lambda(t) \frac{\partial f}{\partial z}\big|_{z^*(t)}$ on $[t_0, t_f]$. -/
theorem hasDerivWithinAt_flowTerminalMultiplier [CompleteSpace Z] {L : Z → ℝ} {F : ℝ → Z → Z}
    {a : ℝ → Z →L[ℝ] ℝ} {t₀ tf K : ℝ} {z₀ : Z}
    (hle : t₀ ≤ tf)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc t₀ tf ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc t₀ tf, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖)
    (hL : DifferentiableAt ℝ L (ODE.nonautFlow F t₀ tf t₀ z₀ tf))
    (hΦ_diff : ∀ s ∈ Icc t₀ tf, ∀ r ∈ Icc t₀ tf,
      DifferentiableAt ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf s z r)
        (ODE.nonautFlow F t₀ tf t₀ z₀ s))
    (hJ_deriv : ∀ v : Z, ∀ s ∈ Icc t₀ tf,
      HasDerivWithinAt
        (fun r : ℝ ↦ fderiv ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf t₀ z r) z₀ v)
        (fderiv ℝ (F s) (ODE.nonautFlow F t₀ tf t₀ z₀ s)
          (fderiv ℝ (fun z : Z ↦ ODE.nonautFlow F t₀ tf t₀ z s) z₀ v))
        (Icc t₀ tf) s)
    (ha_ode : ∀ s ∈ Icc t₀ tf,
      HasDerivWithinAt a
        (adjointRhs (fun r ↦ fderiv ℝ (F r) (ODE.nonautFlow F t₀ tf t₀ z₀ r)) a s)
        (Icc t₀ tf) s)
    (ha_tf : a tf = -fderiv ℝ L (ODE.nonautFlow F t₀ tf t₀ z₀ tf))
    {t : ℝ} (ht : t ∈ Icc t₀ tf) :
    HasDerivWithinAt (flowTerminalMultiplier L F t₀ tf z₀)
      (adjointRhs (fun r ↦ fderiv ℝ (F r) (ODE.nonautFlow F t₀ tf t₀ z₀ r))
        (flowTerminalMultiplier L F t₀ tf z₀) t)
      (Icc t₀ tf) t := by
  have heq : ∀ s ∈ Icc t₀ tf, flowTerminalMultiplier L F t₀ tf z₀ s = a s :=
    fun s hs ↦ (lemma_a_eq_flowTerminalMultiplier hle hF_cont hF_lip hL hΦ_diff hJ_deriv
      ha_ode ha_tf hs).symm
  have hrhs_eq :
      adjointRhs (fun r ↦ fderiv ℝ (F r) (ODE.nonautFlow F t₀ tf t₀ z₀ r))
        (flowTerminalMultiplier L F t₀ tf z₀) t =
      adjointRhs (fun r ↦ fderiv ℝ (F r) (ODE.nonautFlow F t₀ tf t₀ z₀ r)) a t := by
    simp only [adjointRhs_def, heq t ht]
  rw [hrhs_eq]
  exact (ha_ode t ht).congr heq (heq t ht)

end LinearAdjointDualityAndLemma2

section DirectPartialDifferentiationProof

variable {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Integrated-by-parts form of the Lagrange cost functional $J(\theta)$ from Section 4
(`main.tex:287-292`):
$J(\theta) = L(z(t_f)) + a(t)z(t)\big|_{t_0}^{t_f} - \int_{t_0}^{t_f} \dot{a}(t)z(t)\,dt
- \int_{t_0}^{t_f} a(t)f(t, z(t), \theta(t))\,dt$. -/
noncomputable def lagrangeCostByParts (L : Z → ℝ) (f : ℝ → Z → Θ → Z)
    (a a' : ℝ → Z →L[ℝ] ℝ) (t₀ tf : ℝ) (θ : ℝ → Θ) (z : ℝ → Z) : ℝ :=
  L (z tf) + (a tf (z tf) - a t₀ (z t₀)) -
    (∫ t in t₀..tf, a' t (z t)) -
    (∫ t in t₀..tf, a t (f t (z t) (θ t)))

@[simp]
theorem lagrangeCostByParts_apply (L : Z → ℝ) (f : ℝ → Z → Θ → Z)
    (a a' : ℝ → Z →L[ℝ] ℝ) (t₀ tf : ℝ) (θ : ℝ → Θ) (z : ℝ → Z) :
    lagrangeCostByParts L f a a' t₀ tf θ z =
      L (z tf) + (a tf (z tf) - a t₀ (z t₀)) -
        (∫ t in t₀..tf, a' t (z t)) -
        (∫ t in t₀..tf, a t (f t (z t) (θ t))) := by rfl

theorem lagrangeCostByParts_def (L : Z → ℝ) (f : ℝ → Z → Θ → Z)
    (a a' : ℝ → Z →L[ℝ] ℝ) (t₀ tf : ℝ) (θ : ℝ → Θ) (z : ℝ → Z) :
    lagrangeCostByParts L f a a' t₀ tf θ z =
      L (z tf) + (a tf (z tf) - a t₀ (z t₀)) -
        (∫ t in t₀..tf, a' t (z t)) -
        (∫ t in t₀..tf, a t (f t (z t) (θ t))) := by rfl

/-- **Equation (28)** (`\label{eq.J}`, `main.tex:287-292`): Integrating the $\int_{t_0}^{t_f}
a(t)\dot{z}(t)\,dt$ term in `lagrangeCost` by parts transforms `lagrangeCost` into
`lagrangeCostByParts`. -/
theorem lagrangeCost_eq_lagrangeCostByParts (L : Z → ℝ) (f : ℝ → Z → Θ → Z)
    {a a' : ℝ → Z →L[ℝ] ℝ} {z z' : ℝ → Z} {θ : ℝ → Θ} {t₀ tf : ℝ}
    (ha : ∀ t ∈ uIcc t₀ tf, HasDerivAt a (a' t) t)
    (hz : ∀ t ∈ uIcc t₀ tf, HasDerivAt z (z' t) t)
    (hia : IntervalIntegrable (fun t ↦ a' t (z t)) volume t₀ tf)
    (hiz : IntervalIntegrable (fun t ↦ a t (z' t)) volume t₀ tf)
    (hif : IntervalIntegrable (fun t ↦ a t (f t (z t) (θ t))) volume t₀ tf) :
    lagrangeCost L f a t₀ tf θ z z' = lagrangeCostByParts L f a a' t₀ tf θ z := by
  simp only [lagrangeCost_apply, lagrangeCostByParts_apply, map_sub]
  rw [integral_sub hiz hif, integral_clm_deriv_by_parts ha hz hia hiz]
  ring

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- **Equation (29)** (`main.tex:294-300`): Direct differentiation of the integrated-by-parts
Lagrange cost `lagrangeCostByParts` with respect to a time-independent parameter $\theta \in \Theta$
(for fixed multiplier trajectory $a(t)$ and fixed initial value $z(\theta, t_0) = z_0$ so
$\frac{d}{d\theta}(a(t_0)z(t_0)) = 0$). -/
theorem section4_direct_gradient_decomposition {L : Z → ℝ} {f : ℝ → Z → Θ → Z}
    {a a' : ℝ → Z →L[ℝ] ℝ} {Lz : Z →L[ℝ] ℝ} {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {θ_star : Θ} {z : Θ → ℝ → Z} {zθ : ℝ → Θ →L[ℝ] Z} {t₀ tf : ℝ} {z₀ : Z}
    (hinit : ∀ θ : Θ, z θ t₀ = z₀)
    (hL : HasFDerivAt L Lz (z θ_star tf))
    (hz_tf : HasFDerivAt (fun θ ↦ z θ tf) (zθ tf) θ_star)
    (ha'_int : HasFDerivAt (fun θ ↦ ∫ t in t₀..tf, a' t (z θ t))
      (∫ t in t₀..tf, a' t ∘L zθ t) θ_star)
    (hf_int : HasFDerivAt (fun θ ↦ ∫ t in t₀..tf, a t (f t (z θ t) θ))
      ((∫ t in t₀..tf, (a t ∘L fz t) ∘L zθ t) + (∫ t in t₀..tf, a t ∘L fθ t)) θ_star)
    (hia' : IntervalIntegrable (fun t ↦ a' t ∘L zθ t) volume t₀ tf)
    (hifz : IntervalIntegrable (fun t ↦ (a t ∘L fz t) ∘L zθ t) volume t₀ tf) :
    HasFDerivAt (fun θ ↦ lagrangeCostByParts L f a a' t₀ tf (fun _ ↦ θ) (z θ))
      ((a tf + Lz) ∘L zθ tf -
        (∫ t in t₀..tf, (a' t + a t ∘L fz t) ∘L zθ t) -
        (∫ t in t₀..tf, a t ∘L fθ t)) θ_star := by
  have h1 : HasFDerivAt (fun θ ↦ L (z θ tf)) (Lz ∘L zθ tf) θ_star :=
    hL.comp θ_star hz_tf
  have h2 : HasFDerivAt (fun θ ↦ a tf (z θ tf) - a t₀ (z θ t₀)) (a tf ∘L zθ tf) θ_star := by
    have hconst : (fun θ ↦ a tf (z θ tf) - a t₀ (z θ t₀)) =
        (fun θ ↦ a tf (z θ tf) - a t₀ z₀) := by
      ext θ; rw [hinit θ]
    rw [hconst]
    exact ((a tf).hasFDerivAt.comp θ_star hz_tf).sub_const (a t₀ z₀)
  have htotal := ((h1.add h2).sub ha'_int).sub hf_int
  refine htotal.congr_fderiv ?_
  have hadd_int : (∫ t in t₀..tf, (a' t + a t ∘L fz t) ∘L zθ t) =
      (∫ t in t₀..tf, a' t ∘L zθ t) + (∫ t in t₀..tf, (a t ∘L fz t) ∘L zθ t) := by
    rw [← integral_add hia' hifz]
    refine integral_congr fun t _ ↦ ?_
    ext ζ; rfl
  rw [hadd_int]
  ext ζ
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply]
  ring

/-- **Equation (30)** (`main.tex:302-306`): Substituting $\dot{a}(t) = -(a(t) \circ_L f_z(t))$ and
$a(t_f) = -L_z$ into the direct partial differentiation expansion of Section 4 immediately yields
$\frac{dJ(\theta^*)}{d\theta} = -\int_{t_0}^{t_f} a(t) \circ_L f_\theta(t)\,dt$. -/
theorem section4_direct_gradient_of_adjoint {L : Z → ℝ} {f : ℝ → Z → Θ → Z}
    {a a' : ℝ → Z →L[ℝ] ℝ} {Lz : Z →L[ℝ] ℝ} {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {θ_star : Θ} {z : Θ → ℝ → Z} {zθ : ℝ → Θ →L[ℝ] Z} {t₀ tf : ℝ} {z₀ : Z}
    (hinit : ∀ θ : Θ, z θ t₀ = z₀)
    (hadj_ode : ∀ t ∈ uIcc t₀ tf, a' t = adjointRhs fz a t)
    (hadj_tf : a tf = -Lz)
    (hL : HasFDerivAt L Lz (z θ_star tf))
    (hz_tf : HasFDerivAt (fun θ ↦ z θ tf) (zθ tf) θ_star)
    (ha'_int : HasFDerivAt (fun θ ↦ ∫ t in t₀..tf, a' t (z θ t))
      (∫ t in t₀..tf, a' t ∘L zθ t) θ_star)
    (hf_int : HasFDerivAt (fun θ ↦ ∫ t in t₀..tf, a t (f t (z θ t) θ))
      ((∫ t in t₀..tf, (a t ∘L fz t) ∘L zθ t) + (∫ t in t₀..tf, a t ∘L fθ t)) θ_star)
    (hia' : IntervalIntegrable (fun t ↦ a' t ∘L zθ t) volume t₀ tf)
    (hifz : IntervalIntegrable (fun t ↦ (a t ∘L fz t) ∘L zθ t) volume t₀ tf) :
    HasFDerivAt (fun θ ↦ lagrangeCostByParts L f a a' t₀ tf (fun _ ↦ θ) (z θ))
      (adjointGradCLM fθ a t₀ tf) θ_star := by
  have hdec := section4_direct_gradient_decomposition hinit hL hz_tf ha'_int hf_int hia' hifz
  refine hdec.congr_fderiv ?_
  rw [hadj_tf, neg_add_cancel, ContinuousLinearMap.zero_comp]
  have hzero : (∫ t in t₀..tf, (a' t + a t ∘L fz t) ∘L zθ t) = 0 := by
    have hcongr : (∫ t in t₀..tf, (a' t + a t ∘L fz t) ∘L zθ t) =
        ∫ _ in t₀..tf, (0 : Θ →L[ℝ] ℝ) :=
      integral_congr fun t ht ↦ by
        rw [hadj_ode t ht, adjointRhs_def, neg_add_cancel, ContinuousLinearMap.zero_comp]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hzero, sub_zero, zero_sub, adjointGradCLM_def]

/-- **Section 4 on ODE trajectories** (`main.tex:287-306`):
When every trajectory $z(\theta, \cdot)$ is differentiable on $[t_0, t_f]$ with derivative
$z'(\theta, \cdot)$, `lagrangeCostConst` agrees with `lagrangeCostByParts`, so the Section 4 direct
partial differentiation proof yields the Fréchet derivative of `lagrangeCostConst` directly. -/
theorem section4_direct_gradient_of_ode {L : Z → ℝ} {f : ℝ → Z → Θ → Z}
    {a a' : ℝ → Z →L[ℝ] ℝ} {Lz : Z →L[ℝ] ℝ} {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {θ_star : Θ} {z z' : Θ → ℝ → Z} {zθ : ℝ → Θ →L[ℝ] Z} {t₀ tf : ℝ} {z₀ : Z}
    (ha : ∀ t ∈ uIcc t₀ tf, HasDerivAt a (a' t) t)
    (hz : ∀ θ : Θ, ∀ t ∈ uIcc t₀ tf, HasDerivAt (z θ) (z' θ t) t)
    (hinit : ∀ θ : Θ, z θ t₀ = z₀)
    (hadj_ode : ∀ t ∈ uIcc t₀ tf, a' t = adjointRhs fz a t)
    (hadj_tf : a tf = -Lz)
    (hL : HasFDerivAt L Lz (z θ_star tf))
    (hz_tf : HasFDerivAt (fun θ ↦ z θ tf) (zθ tf) θ_star)
    (ha'_int : HasFDerivAt (fun θ ↦ ∫ t in t₀..tf, a' t (z θ t))
      (∫ t in t₀..tf, a' t ∘L zθ t) θ_star)
    (hf_int : HasFDerivAt (fun θ ↦ ∫ t in t₀..tf, a t (f t (z θ t) θ))
      ((∫ t in t₀..tf, (a t ∘L fz t) ∘L zθ t) + (∫ t in t₀..tf, a t ∘L fθ t)) θ_star)
    (hia_z : ∀ θ : Θ, IntervalIntegrable (fun t ↦ a' t (z θ t)) volume t₀ tf)
    (hiz' : ∀ θ : Θ, IntervalIntegrable (fun t ↦ a t (z' θ t)) volume t₀ tf)
    (hif : ∀ θ : Θ, IntervalIntegrable (fun t ↦ a t (f t (z θ t) θ)) volume t₀ tf)
    (hia' : IntervalIntegrable (fun t ↦ a' t ∘L zθ t) volume t₀ tf)
    (hifz : IntervalIntegrable (fun t ↦ (a t ∘L fz t) ∘L zθ t) volume t₀ tf) :
    HasFDerivAt (fun θ ↦ lagrangeCostConst L f a t₀ tf θ (z θ) (z' θ))
      (adjointGradCLM fθ a t₀ tf) θ_star := by
  have heq : (fun θ ↦ lagrangeCostConst L f a t₀ tf θ (z θ) (z' θ)) =
      (fun θ ↦ lagrangeCostByParts L f a a' t₀ tf (fun _ ↦ θ) (z θ)) := by
    ext θ
    rw [lagrangeCostConst_def]
    exact lagrangeCost_eq_lagrangeCostByParts L f ha (hz θ) (hia_z θ) (hiz' θ) (hif θ)
  rw [heq]
  exact section4_direct_gradient_of_adjoint hinit hadj_ode hadj_tf hL hz_tf ha'_int hf_int
    hia' hifz

end DirectPartialDifferentiationProof

section NonVacuityInstantiation

/-- Concrete non-vacuity instantiation of **Proposition 1** (`proposition_adjoint_method_of_ode`
and `hasFDerivAt_terminalCost_of_adjoint_ode`) on the nontrivial linear neural ODE
$\dot{z}(t) = z(t) + \theta$ on $[0, 1]$ with $z(\theta, 0) = 0$, $z(\theta, t) = \theta(e^t - 1)$,
nonzero state Jacobian $f_z = \mathrm{id}$, parameter Jacobian $f_\theta = \mathrm{id}$, and
terminal loss $L(z) = z$: the non-constant backward adjoint solution $a(t) = -e^{1 - t} \cdot
\mathrm{id}$ satisfies $\dot{a}(t) = -a(t) \circ_L f_z$ and $a(1) = -\mathrm{id}$, and the
integrated adjoint gradient $-\int_0^1 a(t) f_\theta(t)\,dt$ evaluates to $e^1 - 1$. -/
theorem proposition_adjoint_method_instantiation_nonvacuous (θ_star : ℝ) :
    let a : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ (-Real.exp (1 - t)) • ContinuousLinearMap.id ℝ ℝ
    HasFDerivAt
        (fun θ : ℝ ↦ terminalCost (fun z : ℝ ↦ z) (fun t : ℝ ↦ θ * (Real.exp t - 1)) 1)
        (adjointGradCLM (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ) a 0 1) θ_star ∧
      adjointGradCLM (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ) a 0 1 1 = Real.exp 1 - 1 := by
  intro a
  have hcont_exp : Continuous (fun t : ℝ ↦ Real.exp (1 - t)) :=
    Real.continuous_exp.comp (continuous_const.sub continuous_id)
  have hcont_a : Continuous a :=
    (hcont_exp.neg).smul continuous_const
  have ha_deriv : ∀ t : ℝ, HasDerivAt a (Real.exp (1 - t) • ContinuousLinearMap.id ℝ ℝ) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (1 - s)) (Real.exp (1 - t) * (-1)) t := h1.exp
    have h3 : HasDerivAt (fun s : ℝ ↦ -Real.exp (1 - s)) (Real.exp (1 - t)) t := by
      simpa [mul_neg, mul_one, neg_neg] using h2.fun_neg
    exact h3.smul_const (ContinuousLinearMap.id ℝ ℝ)
  have hderiv :
      HasFDerivAt
        (fun θ : ℝ ↦ terminalCost (fun z : ℝ ↦ z) (fun t : ℝ ↦ θ * (Real.exp t - 1)) 1)
        (adjointGradCLM (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ) a 0 1) θ_star := by
    refine hasFDerivAt_terminalCost_of_adjoint_ode
      (f := fun _ z θ ↦ z + θ)
      (a' := fun t ↦ Real.exp (1 - t) • ContinuousLinearMap.id ℝ ℝ)
      (Lz := ContinuousLinearMap.id ℝ ℝ)
      (fz := fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
      (z' := fun θ t ↦ θ * Real.exp t)
      (zθ := fun t ↦ (Real.exp t - 1) • ContinuousLinearMap.id ℝ ℝ)
      (z'θ := fun t ↦ Real.exp t • ContinuousLinearMap.id ℝ ℝ)
      (hode := fun θ t _ ↦ by ring)
      (hvar := fun t _ ↦ by ext; simp)
      (ha := fun t _ ↦ ha_deriv t)
      (hzθ_deriv := fun ζ t _ ↦ by
        simpa using ((Real.hasDerivAt_exp t).sub_const 1).smul_const ζ)
      (hzθ₀ := by ext; simp)
      (hadj_ode := fun t _ ↦ by ext; simp [a, adjointRhs_apply])
      (hadj_tf := by ext; simp [a])
      (hL := hasFDerivAt_id (θ_star * (Real.exp 1 - 1)))
      (hz_tf := by
        simpa using (hasFDerivAt_id θ_star).mul_const (Real.exp 1 - 1))
      (hia := fun ζ ↦ by
        have hfun : (fun t : ℝ ↦ (Real.exp (1 - t) • ContinuousLinearMap.id ℝ ℝ)
            (((Real.exp t - 1) • ContinuousLinearMap.id ℝ ℝ) ζ)) =
            fun t : ℝ ↦ Real.exp (1 - t) * ((Real.exp t - 1) * ζ) := by
          ext t; simp [smul_eq_mul]
        rw [hfun]
        exact (hcont_exp.mul
          ((Real.continuous_exp.sub continuous_const).mul continuous_const)).intervalIntegrable 0 1)
      (hiz' := by
        have hfun : (fun t : ℝ ↦ a t ∘L (Real.exp t • ContinuousLinearMap.id ℝ ℝ)) =
            fun t : ℝ ↦ (-Real.exp (1 - t) * Real.exp t) • ContinuousLinearMap.id ℝ ℝ := by
          ext t; simp [a, mul_comm]
        rw [hfun]
        exact ((hcont_exp.neg.mul Real.continuous_exp).smul
          continuous_const).intervalIntegrable 0 1)
      (hifz := by
        have hfun : (fun t : ℝ ↦ a t ∘L ContinuousLinearMap.id ℝ ℝ ∘L
            ((Real.exp t - 1) • ContinuousLinearMap.id ℝ ℝ)) =
            fun t : ℝ ↦ (-Real.exp (1 - t) * (Real.exp t - 1)) •
              ContinuousLinearMap.id ℝ ℝ := by
          ext t; simp [a, mul_comm]
        rw [hfun]
        exact ((hcont_exp.neg.mul (Real.continuous_exp.sub continuous_const)).smul
          continuous_const).intervalIntegrable 0 1)
      (hifθ := by
        have hfun : (fun t : ℝ ↦ a t ∘L ContinuousLinearMap.id ℝ ℝ) = a := by
          ext t; simp
        rw [hfun]
        exact hcont_a.intervalIntegrable 0 1)
  have hifθ : IntervalIntegrable (fun t : ℝ ↦ a t ∘L ContinuousLinearMap.id ℝ ℝ) volume 0 1 := by
    have hfun : (fun t : ℝ ↦ a t ∘L ContinuousLinearMap.id ℝ ℝ) = a := by ext t; simp
    rw [hfun]
    exact hcont_a.intervalIntegrable 0 1
  refine ⟨hderiv, ?_⟩
  rw [adjointGradCLM_apply hifθ 1]
  have hftc : (∫ t in (0 : ℝ)..1, -Real.exp (1 - t)) = 1 - Real.exp 1 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.exp (1 - s)) (-Real.exp (1 - t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      simpa [mul_neg, mul_one] using h1.exp
    have hres := integral_eq_sub_of_hasDerivAt hd (hcont_exp.neg.intervalIntegrable 0 1)
    simpa using hres
  have hcongr : (∫ t in (0 : ℝ)..1, a t (ContinuousLinearMap.id ℝ ℝ 1)) =
      ∫ t in (0 : ℝ)..1, -Real.exp (1 - t) :=
    integral_congr fun t _ ↦ by simp [a]
  rw [hcongr, hftc]
  ring

/-- Concrete non-vacuity instantiation of **Lemma 2** (`lemma_a_eq_flowTerminalMultiplier`) on the
nontrivial linear neural ODE $\dot{z}(t) = z(t)$ on $[0, 1]$ with nonzero state Jacobian
$f_z = I$ and terminal loss $L(z) = z$: the flow is $\Phi(s, r, z) = z e^{r - s}$, the backward
adjoint solution is the non-constant multiplier $a(t) = -e^{1 - t} \cdot \mathrm{id}$, and
`lemma_a_eq_flowTerminalMultiplier` establishes $a(t) = \mathrm{flowTerminalMultiplier}\ L\ F\ 0\
1\ z_0\ t$ for every $t \in [0, 1]$. -/
theorem lemma_a_instantiation_nonvacuous (z₀ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let F : ℝ → ℝ → ℝ := fun _ z ↦ z
    let L : ℝ → ℝ := fun z ↦ z
    let a : ℝ → ℝ →L[ℝ] ℝ := fun s ↦ (-Real.exp (1 - s)) • ContinuousLinearMap.id ℝ ℝ
    a t = flowTerminalMultiplier L F 0 1 z₀ t ∧
      flowTerminalMultiplier L F 0 1 z₀ t 1 = -Real.exp (1 - t) := by
  intro F L a
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    continuous_snd.continuousOn
  have hF_lip : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, ‖F τ x - F τ y‖ ≤ 1 * ‖x - y‖ := by
    intro _ _ x y; simp [F]
  have hflow : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, ∀ r ∈ Icc (0 : ℝ) 1,
      ODE.nonautFlow F 0 1 s z r = z * Real.exp (r - s) := by
    intro s hs z r hr
    have hcont_γ : ContinuousOn (fun u : ℝ ↦ z * Real.exp (u - s)) (Icc (0 : ℝ) 1) :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_id.sub continuous_const))).continuousOn
    have hsol := ODE.eq_nonautFlow_of_hasDerivAt (x₀ := z) hs hF_cont hF_lip hcont_γ (by simp)
      (fun u _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ u - s) 1 u := (hasDerivAt_id u).sub_const s
        have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (u - s)) (Real.exp (u - s) * 1) u :=
          h1.exp
        simpa [F, mul_one] using h2.const_mul z) hr
    exact hsol.symm
  have hfderiv_flow : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ z : ℝ,
      HasFDerivAt (fun w : ℝ ↦ ODE.nonautFlow F 0 1 s w r)
        (Real.exp (r - s) • ContinuousLinearMap.id ℝ ℝ) z := by
    intro s hs r hr z
    have hfun : (fun w : ℝ ↦ ODE.nonautFlow F 0 1 s w r) =
        fun w : ℝ ↦ w * Real.exp (r - s) := by
      ext w; exact hflow s hs w r hr
    rw [hfun]
    refine ((hasFDerivAt_id z).mul_const (Real.exp (r - s))).congr_fderiv ?_
    ext; simp
  have hΦ_diff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun w : ℝ ↦ ODE.nonautFlow F 0 1 s w r)
        (ODE.nonautFlow F 0 1 0 z₀ s) :=
    fun s hs r hr ↦ (hfderiv_flow s hs r hr _).differentiableAt
  have hJ_eq : ∀ v : ℝ, ∀ r ∈ Icc (0 : ℝ) 1,
      fderiv ℝ (fun w : ℝ ↦ ODE.nonautFlow F 0 1 0 w r) z₀ v = Real.exp r * v := by
    intro v r hr
    rw [(hfderiv_flow 0 (by norm_num) r hr z₀).fderiv]
    simp [smul_eq_mul]
  have hJ_deriv : ∀ v : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt
        (fun r : ℝ ↦ fderiv ℝ (fun w : ℝ ↦ ODE.nonautFlow F 0 1 0 w r) z₀ v)
        (fderiv ℝ (F s) (ODE.nonautFlow F 0 1 0 z₀ s)
          (fderiv ℝ (fun w : ℝ ↦ ODE.nonautFlow F 0 1 0 w s) z₀ v))
        (Icc (0 : ℝ) 1) s := by
    intro v s hs
    have hfz : fderiv ℝ (F s) (ODE.nonautFlow F 0 1 0 z₀ s) = ContinuousLinearMap.id ℝ ℝ :=
      fderiv_id
    rw [hfz, ContinuousLinearMap.id_apply, hJ_eq v s hs]
    have hrexp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp r * v) (Real.exp s * v)
        (Icc (0 : ℝ) 1) s :=
      ((Real.hasDerivAt_exp s).mul_const v).hasDerivWithinAt
    exact hrexp.congr (fun r hr ↦ hJ_eq v r hr) (hJ_eq v s hs)
  have ha_ode : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt a
        (adjointRhs (fun r ↦ fderiv ℝ (F r) (ODE.nonautFlow F 0 1 0 z₀ r)) a s)
        (Icc (0 : ℝ) 1) s := by
    intro s _
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s := (hasDerivAt_id s).const_sub 1
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (1 - r)) (Real.exp (1 - s) * (-1)) s := h1.exp
    have h3 : HasDerivAt (fun r : ℝ ↦ -Real.exp (1 - r)) (Real.exp (1 - s)) s := by
      simpa [mul_neg, mul_one, neg_neg] using h2.fun_neg
    have h4 : HasDerivAt a (Real.exp (1 - s) • ContinuousLinearMap.id ℝ ℝ) s :=
      h3.smul_const (ContinuousLinearMap.id ℝ ℝ)
    have hrhs : adjointRhs (fun r ↦ fderiv ℝ (F r) (ODE.nonautFlow F 0 1 0 z₀ r)) a s =
        Real.exp (1 - s) • ContinuousLinearMap.id ℝ ℝ := by
      have hfz : fderiv ℝ (F s) (ODE.nonautFlow F 0 1 0 z₀ s) = ContinuousLinearMap.id ℝ ℝ :=
        fderiv_id
      ext
      simp [adjointRhs_apply, hfz, a]
    rw [hrhs]
    exact h4.hasDerivWithinAt
  have ha_tf : a 1 = -fderiv ℝ L (ODE.nonautFlow F 0 1 0 z₀ 1) := by
    have hL_fderiv : fderiv ℝ L (ODE.nonautFlow F 0 1 0 z₀ 1) = ContinuousLinearMap.id ℝ ℝ :=
      fderiv_id
    rw [hL_fderiv]
    ext
    simp [a]
  have heq : a t = flowTerminalMultiplier L F 0 1 z₀ t :=
    lemma_a_eq_flowTerminalMultiplier (by norm_num) hF_cont hF_lip
      differentiableAt_id hΦ_diff hJ_deriv ha_ode ha_tf ht
  refine ⟨heq, ?_⟩
  rw [← heq]
  simp [a]

end NonVacuityInstantiation

end Papers.arxiv_2402_15141
