module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Adela Mihai, Cihan
   Özgür, "Rectifying submanifolds of Riemannian manifolds with anti-torqued axis",
   arXiv:2404.16788, https://arxiv.org/abs/2404.16788v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16788.Defs
public import Mathlib.Analysis.SpecialFunctions.Artanh
import Papers.arxiv_2404_16788.WarpedCharacterization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive

/-!
# Classification of Proper Rectifying Submanifolds with Anti-Torqued Axis

Formalization of Section 5 of Aydin, Mihai, and Özgür, *"Rectifying
submanifolds of Riemannian manifolds with anti-torqued axis"* (`arXiv:2404.16788v1`).

## Main declarations

- `Papers.arxiv_2404_16788.proper_rectifying_tangential_isAntiTorquedField`: for any proper
  rectifying submanifold $\varphi : M \to N$ with unit anti-torqued axis $V$ and conformal scalar
  $f$, the tangential component $V^\top$ is an anti-torqued vector field on $M$ with conformal
  scalar $f \circ \varphi$ and satisfies $0 < \|V^\top(x)\| < 1$ everywhere.
- `Papers.arxiv_2404_16788.proper_rectifying_submanifold_warpedProduct` (Theorem 5.1): any
  $n$-dimensional ($n \ge 2$) proper rectifying submanifold $M$ with unit anti-torqued axis $V$
  is locally isometric near any $p_0 \in M$ to a warped product $J \times_\mu N_0$ such that
  $\partial_s$ pushes forward to $V^\top / \|V^\top\|$, the tangential norm $\lambda(s) =
  \|V^\top(\Phi(s, y))\|$ satisfies the Riccati equation $\lambda'(s) = f_0(s)(1 - \lambda(s)^2)$
  with first integral
  $$\lambda(s) = \tanh\!\left(\mathrm{artanh}(\lambda(0)) + \int_0^s f_0(u)\,du\right),$$
  and the warping function $\mu(s)$ satisfies $\mu'(s)/\mu(s) = f_0(s)/\lambda(s)$, hence
  $$\mu(s) = \frac{\sinh\!\left(\mathrm{artanh}(\lambda(0)) +
    \int_0^s f_0(u)\,du\right)}{\sinh(\mathrm{artanh}(\lambda(0)))}.$$
- `Papers.arxiv_2404_16788.isRectifyingSubmanifold_puncturedEuclidean_iff_radial_orth`
  (Remark 5.2): in punctured Euclidean space $\mathbb{R}^m \setminus \{0\}$ with radial unit
  anti-torqued axis $V(x) = \|x\|^{-1} x$, an isometric immersion $\Psi$ with $\Psi^\perp \neq 0$
  is a rectifying submanifold with axis $V$ if and only if $\langle \Psi(p), \mathrm{Im}
  h_p \rangle = 0$ for all $p \in M$.

## Source correspondence (`main.tex`)

- Theorem 5.1: `proper_rectifying_tangential_isAntiTorquedField`,
  `proper_rectifying_submanifold_warpedProduct`.
- Remark 5.2:
  `isRectifyingSubmanifold_puncturedEuclidean_iff_radial_orth`.

## Formalization Notes

In Theorem 5.1, the formula $\tanh \int^s f(u)\,du$ gives the
tangential norm $\lambda(s) = \|V^\top\|$, whereas the warping function $\mu(s)$ of
$ds^2 + \mu(s)^2 g_N$ solves $\mu'(s)/\mu(s) = f(s)/\lambda(s)$ and therefore equals
$C \sinh(\int^s f(u)\,du)$; see `README.md#formalization-notes` and `ErrataCounterexamples.lean`
(`counterexample_thm_5_1_warping_formula`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module Set
open PaperLib.Geometry.Riemannian
open TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Interval Manifold Topology

namespace Papers.arxiv_2404_16788

universe u

/-! ### 1. Induced anti-torqued structure on the tangential component -/

section PullbackSection

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [IsManifold I ∞ M] in
private theorem contMDiff_pullback_section' (φ : C^∞⟮I, M; J, N⟯)
    {V : Π y : N, TangentSpace J y} (hV : CMDiff ∞ (T% V)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun x ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) x
        (V (φ x))) := fun x ↦
  ((Bundle.Pullback.contMDiffAt_iff φ φ.contMDiff.contMDiffAt).mpr
    ⟨contMDiffAt_id, (hV (φ x)).comp x φ.contMDiff.contMDiffAt⟩).contMDiffWithinAt

end PullbackSection

section TangentialAntiTorqued

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

omit [T2Space N] in
/-- **First step of Theorem 5.1**: If $\varphi : M \to N$ is a smooth
proper rectifying submanifold with unit anti-torqued axis $V$ and conformal scalar $f$, then the
tangential lift $V^\top(x) = (d\varphi_x)^*(V(\varphi(x)))$ is a smooth anti-torqued vector field
on $M$ with conformal scalar $f \circ \varphi$, and $0 < \|V^\top(x)\| < 1$ for every $x \in M$. -/
theorem proper_rectifying_tangential_isAntiTorquedField
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {V : Π y : N, TangentSpace J y} (hV_sm : CMDiff ∞ (T% V))
    (hV_unit : ∀ y : N, ‖V y‖ = 1)
    {f : N → ℝ} (hV : IsAntiTorquedField J V f)
    (hrect : IsProperRectifyingSubmanifold I J V φ) :
    let V_tan : Π x : M, TangentSpace I x :=
      fun x ↦ tangentialVector I J φ x (V (φ x))
    CMDiff ∞ (T% V_tan) ∧
      IsAntiTorquedField I V_tan (f ∘ φ) ∧
      (∀ x : M, 0 < ‖V_tan x‖ ∧ ‖V_tan x‖ < 1) := by
  intro V_tan
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let V_norm : Π x : M, TangentSpace J (φ x) :=
    fun x ↦ immersionNormalPart I J φ x (V (φ x))
  have hφ2 : ∀ x : M, ContMDiffAt I J 2 φ x := fun _ ↦ φ.contMDiff.contMDiffAt.of_le (by simp)
  obtain ⟨_, hperp_ne, hA_perp⟩ :=
    (isRectifyingSubmanifold_iff_immersionShapeOperator_eq_zero hφ2).mp
      (isProperRectifyingSubmanifold_iff.mp hrect).1
  have hV_tan_sm : CMDiff ∞ (T% V_tan) := fun x ↦
    (contMDiffOn_tangentialVector_apply φ isOpen_univ
      (contMDiff_pullback_section' φ hV_sm).contMDiffOn x (mem_univ x)).contMDiffAt
      (isOpen_univ.mem_nhds (mem_univ x))
  have hV_norm_sm : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun x ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) x
        (V_norm x)) :=
    contMDiffOn_univ.mp (contMDiffOn_immersionNormalPart_apply hφ isOpen_univ
      (contMDiff_pullback_section' φ hV_sm).contMDiffOn)
  have hAT_tan : IsAntiTorquedField I V_tan (f ∘ φ) := by
    refine (isAntiTorquedField_iff _ _ _).mpr
      ⟨(isProperRectifyingSubmanifold_iff.mp hrect).2, fun x u ↦ ?_⟩
    have hsplit_fn : (fun y ↦ V (φ y)) = fun y ↦ mfderiv I J φ y (V_tan y) + V_norm y :=
      funext fun y ↦ (mfderiv_tangentialVector_add_immersionNormalPart hφ y (V (φ y))).symm
    have hpb : pullbackCovDeriv I J φ (fun y ↦ mfderiv I J φ y (V_tan y) + V_norm y) x u =
        (leviCivitaConnection J N) V (φ x) (mfderiv I J φ x u) := by
      rw [← hsplit_fn, pullbackCovDeriv_def, pullback_comp_apply (leviCivitaConnection J N) φ
        (φ.contMDiff.mdifferentiable (by simp) x) ((hV_sm (φ x)).mdifferentiableAt (by simp)) u]
    have hgw := pullback_leviCivitaConnection_of_tangential_add_normal hφ
      ((hV_tan_sm x).mdifferentiableAt (by simp))
      ((hV_norm_sm x).mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun y ↦ immersionNormalPart_mem_orthogonal φ y (V (φ y))) u
    rw [hpb, hV.leviCivitaConnection_apply (φ x) (mfderiv I J φ x u), hA_perp x,
      LinearMap.zero_apply, sub_zero] at hgw
    have hinner_eq : inner ℝ (mfderiv I J φ x u) (V (φ x)) = inner ℝ u (V_tan x) := by
      rw [real_inner_comm, ← inner_tangentialVector_eq]; exact real_inner_comm _ _
    have htan_proj := congrArg (tangentialPart I J φ x) hgw
    simp only [tangentialPart_smul, tangentialPart_sub, tangentialPart_add, tangentialPart_mfderiv,
      hinner_eq,
      tangentialPart_of_mem_orthogonal (manifoldSecondFundamentalForm_mem_orthogonal φ x u _),
      tangentialPart_of_mem_orthogonal (normalCovDeriv_mem_orthogonal φ V_norm x u),
      add_zero] at htan_proj
    rw [← mfderiv_tangentialVector_eq_tangentialPart hφ x (V (φ x))] at htan_proj
    change f (φ x) • (mfderiv I J φ x u - inner ℝ u (V_tan x) • mfderiv I J φ x (V_tan x)) =
      mfderiv I J φ x ((leviCivitaConnection I M V_tan x) u) at htan_proj
    rw [← map_smul, ← map_sub, ← map_smul] at htan_proj
    exact hφ.mfderiv_injective x htan_proj.symm
  have hnorm_bounds : ∀ x : M, 0 < ‖V_tan x‖ ∧ ‖V_tan x‖ < 1 := by
    intro x
    refine ⟨norm_pos_iff.mpr ((isProperRectifyingSubmanifold_iff.mp hrect).2 x), ?_⟩
    have hsq := norm_sq_eq_norm_sq_tangentialVector_add_immersionNormalPart hφ x (V (φ x))
    rw [hV_unit (φ x), one_pow] at hsq
    have hperp_pos : 0 < ‖V_norm x‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hperp_ne x))
    have htan_sq_lt : ‖V_tan x‖ ^ 2 < 1 := by linarith
    have hdiff : (‖V_tan x‖ - 1) * (‖V_tan x‖ + 1) < 0 := by linarith
    have hpos_sum : 0 < ‖V_tan x‖ + 1 := by linarith [norm_nonneg (V_tan x)]
    nlinarith
  exact ⟨hV_tan_sm, hAT_tan, hnorm_bounds⟩

end TangentialAntiTorqued

/-! ### 2. Local warped-product classification and first-integral ODEs (Theorem 5.1) -/

section MainClassification

private theorem hasDerivAt_artanh_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt Real.artanh ((1 - x ^ 2)⁻¹) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (1 + y) / (1 - y))
      ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
    ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1)
      (by linarith [hx.2])
  have hquot_pos : 0 < (1 + x) / (1 - x) :=
    div_pos (by linarith [hx.1]) (by linarith [hx.2])
  have hlog : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + y) / (1 - y)))
      ((1 / 2 : ℝ) * (((1 + x) / (1 - x))⁻¹ *
        ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2))) x :=
    ((Real.hasDerivAt_log hquot_pos.ne').comp x h1).const_mul (1 / 2 : ℝ)
  have heq : Real.artanh =ᶠ[𝓝 x] fun y : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + y) / (1 - y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact Real.artanh_eq_half_log (Ioo_subset_Icc_self hy)
  refine (hlog.congr_of_eventuallyEq heq).congr_deriv ?_
  have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
  have h1px : 1 + x ≠ 0 := by linarith [hx.1]
  have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  field_simp [h1mx, h1px, h1mx2]
  ring

private theorem hasDerivAt_integral_of_contDiffOn {κ₀ : ℝ → ℝ} {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (hκ₀ : ContDiffOn ℝ ∞ κ₀ (Ioo a b))
    {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, κ₀ u) (κ₀ r) r := by
  have hsub : uIcc (0 : ℝ) r ⊆ Ioo a b := fun u hu ↦ by
    rw [mem_uIcc] at hu
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  exact intervalIntegral.integral_hasDerivAt_right
    ((hκ₀.continuousOn.mono hsub).intervalIntegrable)
    (hκ₀.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo r hr)
    (hκ₀.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hr))

/-- ODE helper for Theorem 5.1: on an open interval `(a, b)` containing `0`, if `lam₀` maps
`(a, b)` into `(0, 1)` and satisfies `lam₀'(s) = f₀(s) * (1 - lam₀(s)^2)`, while `μ₀` is
positive on `(a, b)`, satisfies `μ₀(0) = 1`, and satisfies `μ₀'(s) / μ₀(s) = f₀(s) / lam₀(s)`,
then `lam₀(s) = tanh(artanh(lam₀(0)) + ∫_0^s f₀(u) du)` and
`μ₀(s) = sinh(artanh(lam₀(0)) + ∫_0^s f₀(u) du) / sinh(artanh(lam₀(0)))`. -/
private theorem solve_riccati_and_warping_ode
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {f₀ lam₀ μ₀ : ℝ → ℝ}
    (hf₀_sm : ContDiffOn ℝ ∞ f₀ (Ioo a b))
    (hlam₀_bounds : ∀ s ∈ Ioo a b, 0 < lam₀ s ∧ lam₀ s < 1)
    (hlam₀_deriv : ∀ s ∈ Ioo a b, HasDerivAt lam₀ (f₀ s * (1 - lam₀ s ^ 2)) s)
    (_hμ₀_pos : ∀ s ∈ Ioo a b, 0 < μ₀ s)
    (hμ₀_zero : μ₀ 0 = 1)
    (hμ₀_deriv : ∀ s ∈ Ioo a b, HasDerivAt μ₀ (f₀ s / lam₀ s * μ₀ s) s) :
    let c₀ := Real.artanh (lam₀ 0)
    ∀ s ∈ Ioo a b,
      lam₀ s = Real.tanh (c₀ + ∫ u in (0 : ℝ)..s, f₀ u) ∧
      μ₀ s = Real.sinh (c₀ + ∫ u in (0 : ℝ)..s, f₀ u) / Real.sinh c₀ := by
  intro c₀
  let F : ℝ → ℝ := fun s ↦ c₀ + ∫ u in (0 : ℝ)..s, f₀ u
  have hF_deriv : ∀ s ∈ Ioo a b, HasDerivAt F (f₀ s) s := fun s hs ↦
    ((hasDerivAt_const s c₀).add
      (hasDerivAt_integral_of_contDiffOn ha hb hf₀_sm hs)).congr_deriv (zero_add (f₀ s))
  have hF0 : F 0 = c₀ := by simp [F]
  have hdiff_artanh : ∀ s ∈ Ioo a b,
      HasDerivAt (fun r ↦ Real.artanh (lam₀ r) - F r) 0 s := fun s hs ↦ by
    obtain ⟨hpos, hlt1⟩ := hlam₀_bounds s hs
    have ha_deriv : HasDerivAt Real.artanh ((1 - lam₀ s ^ 2)⁻¹) (lam₀ s) :=
      hasDerivAt_artanh_of_mem_Ioo ⟨by linarith, hlt1⟩
    have hcomp : HasDerivAt (fun r ↦ Real.artanh (lam₀ r))
        ((1 - lam₀ s ^ 2)⁻¹ * (f₀ s * (1 - lam₀ s ^ 2))) s :=
      ha_deriv.comp s (hlam₀_deriv s hs)
    have h1_ne : 1 - lam₀ s ^ 2 ≠ 0 := by nlinarith
    have hprod_eq : (1 - lam₀ s ^ 2)⁻¹ * (f₀ s * (1 - lam₀ s ^ 2)) = f₀ s := by
      field_simp [h1_ne]
    rw [hprod_eq] at hcomp
    exact (hcomp.sub (hF_deriv s hs)).congr_deriv (sub_self (f₀ s))
  have hartanh_eq : ∀ s ∈ Ioo a b, Real.artanh (lam₀ s) = F s := fun s hs ↦ by
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr ↦ (hdiff_artanh r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hdiff_artanh r hr).deriv) hs ⟨ha, hb⟩
    simp only [hF0, c₀, sub_self] at hconst
    exact sub_eq_zero.mp hconst
  have hlam_formula : ∀ s ∈ Ioo a b, lam₀ s = Real.tanh (F s) := fun s hs ↦ by
    obtain ⟨hpos, hlt1⟩ := hlam₀_bounds s hs
    rw [← hartanh_eq s hs, Real.tanh_artanh ⟨by linarith, hlt1⟩]
  have hsinh_pos : ∀ s ∈ Ioo a b, 0 < Real.sinh (F s) := fun s hs ↦ by
    have htanh_pos : 0 < Real.sinh (F s) / Real.cosh (F s) := by
      rw [← Real.tanh_eq_sinh_div_cosh, ← hlam_formula s hs]
      exact (hlam₀_bounds s hs).1
    exact (div_pos_iff_of_pos_right (Real.cosh_pos (F s))).mp htanh_pos
  have hdiff_ratio : ∀ s ∈ Ioo a b,
      HasDerivAt (fun r ↦ μ₀ r / Real.sinh (F r)) 0 s := fun s hs ↦ by
    have hs_deriv : HasDerivAt (fun r ↦ Real.sinh (F r)) (Real.cosh (F s) * f₀ s) s :=
      (Real.hasDerivAt_sinh (F s)).comp s (hF_deriv s hs)
    have hquot : HasDerivAt (fun r ↦ μ₀ r / Real.sinh (F r))
        ((f₀ s / lam₀ s * μ₀ s * Real.sinh (F s) - μ₀ s * (Real.cosh (F s) * f₀ s)) /
          Real.sinh (F s) ^ 2) s :=
      (hμ₀_deriv s hs).div hs_deriv (hsinh_pos s hs).ne'
    refine hquot.congr_deriv ?_
    rw [hlam_formula s hs, Real.tanh_eq_sinh_div_cosh]
    have hcosh_ne : Real.cosh (F s) ≠ 0 := (Real.cosh_pos (F s)).ne'
    have hsinh_ne : Real.sinh (F s) ≠ 0 := (hsinh_pos s hs).ne'
    field_simp [hcosh_ne, hsinh_ne]
    ring
  refine fun s hs ↦ ⟨hlam_formula s hs, ?_⟩
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr ↦ (hdiff_ratio r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hdiff_ratio r hr).deriv) hs ⟨ha, hb⟩
  have hsinh0_ne : Real.sinh c₀ ≠ 0 := by
    rw [← hF0]; exact (hsinh_pos 0 ⟨ha, hb⟩).ne'
  simp only [hF0, hμ₀_zero] at hconst
  rw [div_eq_div_iff (hsinh_pos s hs).ne' hsinh0_ne, one_mul] at hconst
  exact ((div_eq_iff hsinh0_ne).mpr hconst.symm).symm

private theorem inner_isometry_horz_vert_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {J_int : Opens ℝ} {N₀ : Type u} [TopologicalSpace N₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) N₀]
    [IsManifold (𝓡 (n - 1)) ∞ N₀]
    (gJ : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun t : J_int ↦ TangentSpace 𝓘(ℝ, ℝ) t))
    (gN₀ : ContMDiffRiemannianMetric (𝓡 (n - 1)) ∞ (EuclideanSpace ℝ (Fin (n - 1)))
      (fun y : N₀ ↦ TangentSpace (𝓡 (n - 1)) y))
    (μ : J_int → ℝ) (hμ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ μ) (hμ_ne : ∀ t, μ t ≠ 0)
    {W : Opens M}
    (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) I
      (WithMetric (gJ.warpedProdTangentSpace μ hμ_sm hμ_ne gN₀))
      (WithMetric (contMDiffRiemannianMetricOpen (I := I) (n := ∞) W)))
    (t : J_int) (y : N₀) (w : TangentSpace (𝓡 (n - 1)) y) :
    let ψ : J_int × N₀ → M := fun p ↦ (Φ { ofWithMetric := p }).ofWithMetric.1
    let q : WithMetric (gJ.warpedProdTangentSpace μ hμ_sm hμ_ne gN₀) := { ofWithMetric := (t, y) }
    inner ℝ
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) I (Subtype.val ∘ WithMetric.ofWithMetric ∘ Φ) q
        ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 (n - 1)) (t, y)).symm
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm 1, 0)))
      (mfderiv (𝓡 (n - 1)) I (fun z : N₀ ↦ ψ (t, z)) y w) = 0 := by
  intro ψ q
  let gW := gJ.warpedProdTangentSpace μ hμ_sm hμ_ne gN₀
  let e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 (n - 1)) (t, y)
  let u₁ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) q :=
    e.symm ((tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm 1, 0)
  let u₂ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) q := e.symm (0, w)
  have hcomp_val : ∀ (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) q),
      mfderiv I I (Subtype.val : W → M) (Φ q).ofWithMetric
        (mfderiv I I WithMetric.ofWithMetric (Φ q)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) I Φ q v)) =
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) I
          (Subtype.val ∘ WithMetric.ofWithMetric ∘ Φ) q v := by
    intro v
    have h1 : MDifferentiableAt I I (Subtype.val : W → M) (Φ q).ofWithMetric :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _
    have h2 : MDifferentiableAt I I
        (WithMetric.ofWithMetric :
          WithMetric (contMDiffRiemannianMetricOpen (I := I) (n := ∞) W) → W) (Φ q) :=
      (WithMetric.contMDiff_ofWithMetric (k := ∞)).mdifferentiable (by simp) _
    have h3 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) I Φ q :=
      Φ.contMDiff.mdifferentiable (by simp) _
    rw [← mfderiv_comp_apply q h2 h3 v]
    exact (mfderiv_comp_apply q h1 (h2.comp q h3) v).symm
  have hψ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) I ∞ ψ :=
    (contMDiff_subtype_val (n := ∞)).comp
      (WithMetric.contMDiff_ofWithMetric.comp
        (Φ.contMDiff.comp WithMetric.contMDiff_toWithMetric))
  have himg2 : mfderiv I I (Subtype.val : W → M) (Φ q).ofWithMetric
      (mfderiv I I WithMetric.ofWithMetric (Φ q)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) I Φ q u₂)) =
      mfderiv (𝓡 (n - 1)) I (fun z : N₀ ↦ ψ (t, z)) y w := by
    let emb : N₀ → J_int × N₀ := fun z ↦ (t, z)
    have hemb : HasMFDerivAt (𝓡 (n - 1)) (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) emb y
        ((0 : TangentSpace (𝓡 (n - 1)) y →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t).prod
          (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 (n - 1)) y))) :=
      (hasMFDerivAt_const t y).prodMk (hasMFDerivAt_id y)
    have hemb_w : mfderiv (𝓡 (n - 1)) (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) emb y w = e.symm (0, w) := by
      rw [hemb.mfderiv, tangentSpaceProdEquiv_symm_apply]; rfl
    have hto : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) (𝓘(ℝ, ℝ).prod (𝓡 (n - 1)))
        (WithMetric.toWithMetric gW) (t, y) (e.symm (0, w)) = u₂ :=
      WithMetric.mfderiv_toWithMetric_apply (t, y) (e.symm (0, w))
    have hcomp_big : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) I
        (Subtype.val ∘ WithMetric.ofWithMetric ∘ Φ) q :=
      ((contMDiff_subtype_val (n := ∞)).comp
        (WithMetric.contMDiff_ofWithMetric.comp Φ.contMDiff)).mdifferentiable (by simp) q
    have hto_d : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) (𝓘(ℝ, ℝ).prod (𝓡 (n - 1)))
        (WithMetric.toWithMetric gW) (t, y) :=
      (WithMetric.contMDiff_toWithMetric (k := ∞)).mdifferentiable (by simp) (t, y)
    have hψ_comp : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) I ψ (t, y) (e.symm (0, w)) =
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) I
          (Subtype.val ∘ WithMetric.ofWithMetric ∘ Φ) q u₂ := by
      have h_eq : ψ = (Subtype.val ∘ WithMetric.ofWithMetric ∘ Φ) ∘ WithMetric.toWithMetric gW :=
        rfl
      rw [h_eq, mfderiv_comp_apply (t, y) hcomp_big hto_d (e.symm (0, w)), hto]
    rw [hcomp_val u₂, ← hψ_comp, ← hemb_w,
      ← mfderiv_comp_apply y (hψ_sm.mdifferentiable (by simp) (t, y)) hemb.mdifferentiableAt]
    rfl
  have hsub_inner : ∀ (w' : W) (v₁ v₂ : TangentSpace I w'),
      inner ℝ (mfderiv I I (Subtype.val : W → M) w' v₁)
        (mfderiv I I (Subtype.val : W → M) w' v₂) =
        (contMDiffRiemannianMetricOpen (I := I) (n := ∞) W).inner w' v₁ v₂ := by
    intro w' v₁ v₂
    rw [contMDiffRiemannianMetricOpen_inner, mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply, tangentSpaceOpenEquiv_apply]
    rfl
  rw [← hcomp_val u₁, ← himg2, hsub_inner, ← WithMetric.inner_def (Φ q)]
  refine (Φ.inner_mfderiv' q u₁ u₂).trans ?_
  rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply,
    Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
    e.apply_symm_apply, e.apply_symm_apply]
  simp only [map_zero, zero_apply, mul_zero, add_zero]

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

private lemma hasDerivAt_of_hasMFDerivAt_real {g : ℝ → ℝ} {s : ℝ}
    {L : TangentSpace 𝓘(ℝ) s →L[ℝ] TangentSpace 𝓘(ℝ) (g s)}
    (h : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) g s L) :
    HasDerivAt g (L (1 : ℝ)) s := by
  have h2 := h.2
  simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h2
  exact h2.hasDerivAt

omit [T2Space N] in
/-- **Theorem 5.1**: Let $(N, \tilde{g})$ be a smooth Riemannian
manifold endowed with a smooth unit anti-torqued vector field $V$ with smooth conformal scalar
$f$, and let $\varphi : M \to N$ be a smooth $n$-dimensional ($n \ge 2$) proper rectifying
submanifold with axis $V$. Then around any point $p_0 \in M$, there exist an open interval
$J_0 = (a, b) \ni 0$, a connected smooth $(n - 1)$-dimensional Riemannian manifold $(N_0, g_{N_0})$,
a smooth positive warping function $\mu : J_0 \to (0, \infty)$ with $\mu(0) = 1$, an open
neighborhood $W \subseteq M$ of $p_0$, and a smooth Riemannian isometry
$\Phi : J_0 \times_\mu N_0 \xrightarrow{\sim} W$ such that:
1. $\Phi(0, y_0) = p_0$ for some $y_0 \in N_0$;
2. $\Phi_*(\partial_s) = V^\top / \|V^\top\|$;
3. both $f_0(s) = f(\varphi(\Phi(s, y)))$ and $\lambda_0(s) = \|V^\top(\Phi(s, y))\| \in (0, 1)$
   depend only on $s \in (a, b)$, with $\lambda_0$ given by the first integral
   $$\lambda_0(s) = \tanh\!\left(\mathrm{artanh}(\lambda_0(0)) +
     \int_0^s f_0(u)\,du\right)$$
   and the warping function $\mu$ given by
   $$\mu(s) = \frac{\sinh\!\left(\mathrm{artanh}(\lambda_0(0)) +
     \int_0^s f_0(u)\,du\right)}{\sinh(\mathrm{artanh}(\lambda_0(0)))}.$$ -/
theorem proper_rectifying_submanifold_warpedProduct
    {n : ℕ} (hn : 2 ≤ n) (hdimE : Module.finrank ℝ E = n)
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {V : Π y : N, TangentSpace J y} (hV_sm : CMDiff ∞ (T% V))
    (hV_unit : ∀ y : N, ‖V y‖ = 1)
    {f : N → ℝ} (hf_sm : ContMDiff J 𝓘(ℝ) ∞ f)
    (hV : IsAntiTorquedField J V f)
    (hrect : IsProperRectifyingSubmanifold I J V φ)
    (p₀ : M) :
    let V_tan : Π x : M, TangentSpace I x :=
      fun x ↦ tangentialVector I J φ x (V (φ x))
    ∃ (a b : ℝ) (ha : a < 0) (hb : 0 < b)
      (N₀ : Type u) (_ : TopologicalSpace N₀)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) N₀)
      (_ : T2Space N₀) (_ : ConnectedSpace N₀) (_ : IsManifold (𝓡 (n - 1)) ∞ N₀)
      (gN₀ : ContMDiffRiemannianMetric (𝓡 (n - 1)) ∞ (EuclideanSpace ℝ (Fin (n - 1)))
        (fun y : N₀ ↦ TangentSpace (𝓡 (n - 1)) y))
      (μ : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) → ℝ)
      (hμ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ μ) (hμ_pos : ∀ t, 0 < μ t) (W : Opens M)
      (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) I
        (WithMetric ((contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞)
          (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ)).warpedProdTangentSpace
          μ hμ_sm (fun t ↦ (hμ_pos t).ne') gN₀))
        (WithMetric (contMDiffRiemannianMetricOpen (I := I) (n := ∞) W)))
      (y₀ : N₀),
      p₀ ∈ W ∧ μ ⟨0, ha, hb⟩ = 1 ∧
      (Φ { ofWithMetric := (⟨0, ha, hb⟩, y₀) }).ofWithMetric.1 = p₀ ∧
      (∀ q,
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) I (Subtype.val ∘ WithMetric.ofWithMetric ∘ Φ) q
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 (n - 1)) q.ofWithMetric).symm
            ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.ofWithMetric.1).symm 1, 0)) =
          unitField V_tan ((Φ q).ofWithMetric.1)) ∧
      let f₀ : ℝ → ℝ := fun s ↦
        if hs : s ∈ Ioo a b then
          f (φ (Φ { ofWithMetric := (⟨s, hs⟩, y₀) }).ofWithMetric.1)
        else 0
      let lam₀ : ℝ → ℝ := fun s ↦
        if hs : s ∈ Ioo a b then
          ‖V_tan (Φ { ofWithMetric := (⟨s, hs⟩, y₀) }).ofWithMetric.1‖
        else 0
      ∀ (s : ℝ) (hs : s ∈ Ioo a b) (y : N₀),
        f (φ (Φ { ofWithMetric := (⟨s, hs⟩, y) }).ofWithMetric.1) = f₀ s ∧
        ‖V_tan (Φ { ofWithMetric := (⟨s, hs⟩, y) }).ofWithMetric.1‖ = lam₀ s ∧
        lam₀ s = Real.tanh (Real.artanh (lam₀ 0) + ∫ u in (0 : ℝ)..s, f₀ u) ∧
        μ ⟨s, hs⟩ =
          Real.sinh (Real.artanh (lam₀ 0) + ∫ u in (0 : ℝ)..s, f₀ u) /
            Real.sinh (Real.artanh (lam₀ 0)) := by
  intro V_tan
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨hV_tan_sm, hAT_tan, hnorm_bounds⟩ :=
    proper_rectifying_tangential_isAntiTorquedField hφ hV_sm hV_unit hV hrect
  have hV_tan_ne : ∀ x : M, V_tan x ≠ 0 := (isProperRectifyingSubmanifold_iff.mp hrect).2
  have hdim_succ : Module.finrank ℝ E = (n - 1) + 1 := by omega
  have hfφ_sm : ContMDiff I 𝓘(ℝ) ∞ (f ∘ φ) := hf_sm.comp φ.contMDiff
  have hnorm_p₀_ne : ‖V_tan p₀‖ ≠ 1 := (hnorm_bounds p₀).2.ne
  obtain ⟨a, b, ha, hb, N₀, hTN₀, hCN₀, hT2N₀, hConnN₀, hManN₀, gN₀, μ, hμ_sm, hμ_pos, W, Φ,
      hp₀W, _, hμ₀_one, ⟨y₀, hy₀_p₀⟩, hq⟩ :=
    exists_local_warpedProduct_of_antiTorquedField hdim_succ isOpen_univ (mem_univ p₀)
      hV_tan_sm hfφ_sm hAT_tan hnorm_p₀_ne
  let J_int : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
  let ψ : J_int × N₀ → M := fun p ↦ (Φ { ofWithMetric := p }).ofWithMetric.1
  have hψ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) I ∞ ψ :=
    (contMDiff_subtype_val (n := ∞)).comp
      (WithMetric.contMDiff_ofWithMetric.comp
        (Φ.contMDiff.comp WithMetric.contMDiff_toWithMetric))
  have horth_vert : ∀ (t : J_int) (y : N₀) (w : TangentSpace (𝓡 (n - 1)) y),
      inner ℝ (unitField V_tan (ψ (t, y)))
        (mfderiv (𝓡 (n - 1)) I (fun z : N₀ ↦ ψ (t, z)) y w) = 0 := by
    intro t y w
    rw [← (hq { ofWithMetric := (t, y) }).2.1]
    exact inner_isometry_horz_vert_eq_zero
      (contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞) J_int)
      gN₀ μ hμ_sm (fun r ↦ (hμ_pos r).ne') Φ t y w
  have hf_slice : ∀ (t : J_int) (y : N₀), f (φ (ψ (t, y))) = f (φ (ψ (t, y₀))) := by
    intro t y
    have hmf0 : ∀ z : N₀, mfderiv (𝓡 (n - 1)) 𝓘(ℝ) (fun z' : N₀ ↦ f (φ (ψ (t, z')))) z = 0 := by
      intro z; ext w
      have hdiff_sl : MDifferentiableAt (𝓡 (n - 1)) I (fun z' : N₀ ↦ ψ (t, z')) z :=
        (hψ_sm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) z
      change mvfderiv (𝓡 (n - 1)) ((f ∘ φ) ∘ fun z' : N₀ ↦ ψ (t, z')) z w = 0
      rw [mvfderiv_comp_apply z (hfφ_sm.mdifferentiable (by simp) _) hdiff_sl w]
      have horthV : inner ℝ (mfderiv (𝓡 (n - 1)) I (fun z' : N₀ ↦ ψ (t, z')) z w)
          (V_tan (ψ (t, z))) = 0 :=
        (inner_unitField_eq_zero_iff (hV_tan_ne (ψ (t, z))) _).1 (by
          rw [real_inner_comm]; exact horth_vert t z w)
      have h1_ne : 1 - ‖V_tan (ψ (t, z))‖ ^ 2 ≠ 0 := by
        have hlt := (hnorm_bounds (ψ (t, z))).2
        have hnn := norm_nonneg (V_tan (ψ (t, z)))
        nlinarith
      exact (mul_eq_zero.mp (hAT_tan.one_sub_norm_sq_mul_mvfderiv_eq_zero_of_orth
        (hV_tan_sm.of_le (by simp)) (hfφ_sm.mdifferentiable (by simp) _) horthV)).resolve_left h1_ne
    exact ((hfφ_sm.comp (hψ_sm.comp (contMDiff_const.prodMk contMDiff_id))).mdifferentiable
      (by simp)).apply_eq_of_mfderiv_eq_zero hmf0 y y₀
  have hlam_slice : ∀ (t : J_int) (y : N₀), ‖V_tan (ψ (t, y))‖ = ‖V_tan (ψ (t, y₀))‖ := by
    intro t y
    have hnorm_sm : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ‖V_tan x‖) :=
      contMDiff_norm_of_ne_zero hV_tan_sm hV_tan_ne
    have hmf0 : ∀ z : N₀, mfderiv (𝓡 (n - 1)) 𝓘(ℝ) (fun z' : N₀ ↦ ‖V_tan (ψ (t, z'))‖) z = 0 := by
      intro z; ext w
      have hdiff_sl : MDifferentiableAt (𝓡 (n - 1)) I (fun z' : N₀ ↦ ψ (t, z')) z :=
        (hψ_sm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) z
      change mvfderiv (𝓡 (n - 1)) ((fun x ↦ ‖V_tan x‖) ∘ fun z' : N₀ ↦ ψ (t, z')) z w = 0
      rw [mvfderiv_comp_apply z (hnorm_sm.mdifferentiable (by simp) _) hdiff_sl w]
      have horthV : inner ℝ (mfderiv (𝓡 (n - 1)) I (fun z' : N₀ ↦ ψ (t, z')) z w)
          (V_tan (ψ (t, z))) = 0 :=
        (inner_unitField_eq_zero_iff (hV_tan_ne (ψ (t, z))) _).1 (by
          rw [real_inner_comm]; exact horth_vert t z w)
      exact hAT_tan.mvfderiv_norm_eq_zero_of_orth
        ((hV_tan_sm _).mdifferentiableAt (by simp)) horthV
    exact ((hnorm_sm.comp (hψ_sm.comp (contMDiff_const.prodMk contMDiff_id))).mdifferentiable
      (by simp)).apply_eq_of_mfderiv_eq_zero hmf0 y y₀
  refine ⟨a, b, ha, hb, N₀, hTN₀, hCN₀, hT2N₀, hConnN₀, hManN₀, gN₀, μ, hμ_sm, hμ_pos, W, Φ, y₀,
    hp₀W, hμ₀_one, hy₀_p₀, fun q ↦ (hq q).2.1, ?_⟩
  intro f₀ lam₀
  have hchart_inv : ∀ (s₀ : ℝ) (hs₀ : s₀ ∈ Ioo a b),
      let t₀ : J_int := ⟨s₀, hs₀⟩
      let φ_inv : ℝ → J_int := fun s ↦ if hs : s ∈ Ioo a b then ⟨s, hs⟩ else t₀
      ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℝ) ∞ φ_inv s₀ ∧
        mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ) φ_inv s₀ 1 = (tangentSpaceCastModel 𝓘(ℝ, ℝ) t₀).symm 1 := by
    intro s₀ hs₀ t₀ φ_inv
    let ch := extChartAt 𝓘(ℝ, ℝ) t₀
    have ht_nhds : ch.target ∈ 𝓝 s₀ :=
      extChartAt_target_mem_nhds' (I := 𝓘(ℝ, ℝ)) (show s₀ ∈ ch.target from mem_extChartAt_target t₀)
    have hloc : φ_inv =ᶠ[𝓝 s₀] ch.symm := by
      filter_upwards [ht_nhds] with r hr
      have hval : (ch.symm r).1 = r := ch.right_inv hr
      have hr_ioo : r ∈ Ioo a b := by
        rw [← hval]
        exact (ch.symm r).2
      simp only [φ_inv, hr_ioo, ↓reduceDIte]
      exact Subtype.ext hval.symm
    have hsm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℝ) ∞ φ_inv s₀ :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℝ)) (x := t₀) (n := ∞)).contMDiffAt
        ht_nhds).congr_of_eventuallyEq hloc
    have hφ_inv_s₀ : φ_inv s₀ = t₀ := by simp only [φ_inv, hs₀, ↓reduceDIte, t₀]
    have hφ_inv_d : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ) φ_inv s₀ := hsm.mdifferentiableAt (by simp)
    have hsub_d : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ) (Subtype.val : J_int → ℝ) (φ_inv s₀) :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (φ_inv s₀)
    have hcomp_id : (Subtype.val : J_int → ℝ) ∘ φ_inv =ᶠ[𝓝 s₀] id := by
      filter_upwards [isOpen_Ioo.mem_nhds hs₀] with r hr
      simp only [Function.comp_apply, φ_inv, hr, ↓reduceDIte, id_eq]
    have hmf_id := hcomp_id.mfderiv_eq.trans (mfderiv_id (I := 𝓘(ℝ)) (x := s₀))
    have hcomp_mf := mfderiv_comp_apply s₀ hsub_d hφ_inv_d (1 : ℝ)
    rw [mfderiv_subtype_val] at hcomp_mf
    have hmf1_raw : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ) φ_inv s₀ 1 =
        (tangentSpaceCastModel 𝓘(ℝ, ℝ) (φ_inv s₀)).symm 1 := by
      apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) (φ_inv s₀)).injective
      have h1 : (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) (φ_inv s₀))
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ) φ_inv s₀ 1) = 1 :=
        hcomp_mf.symm.trans (DFunLike.congr_fun hmf_id 1)
      rw [tangentSpaceOpenEquiv_apply] at h1
      exact h1
    have hmf1 : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ) φ_inv s₀ 1 = (tangentSpaceCastModel 𝓘(ℝ, ℝ) t₀).symm 1 := by
      rw [← hφ_inv_s₀]; exact hmf1_raw
    exact ⟨hsm, hmf1⟩
  let γ : ℝ → M := fun s ↦ if hs : s ∈ Ioo a b then ψ (⟨s, hs⟩, y₀) else p₀
  have hγ_local : ∀ (s₀ : ℝ) (hs₀ : s₀ ∈ Ioo a b),
      let t₀ : J_int := ⟨s₀, hs₀⟩
      let φ_inv : ℝ → J_int := fun s ↦ if hs : s ∈ Ioo a b then ⟨s, hs⟩ else t₀
      γ =ᶠ[𝓝 s₀] (fun t : J_int ↦ ψ (t, y₀)) ∘ φ_inv := by
    intro s₀ hs₀ t₀ φ_inv
    filter_upwards [isOpen_Ioo.mem_nhds hs₀] with s hs
    simp only [γ, φ_inv, hs, ↓reduceDIte, Function.comp_apply]
  have hγ_md : ContMDiffOn 𝓘(ℝ) I ∞ γ (Ioo a b) := by
    intro s₀ hs₀
    let t₀ : J_int := ⟨s₀, hs₀⟩
    let φ_inv : ℝ → J_int := fun s ↦ if hs : s ∈ Ioo a b then ⟨s, hs⟩ else t₀
    have hsm_t₀ : ContMDiffAt 𝓘(ℝ) I ∞ ((fun t : J_int ↦ ψ (t, y₀)) ∘ φ_inv) s₀ :=
      ((hψ_sm.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt).comp s₀
        (hchart_inv s₀ hs₀).1
    exact (hsm_t₀.congr_of_eventuallyEq (hγ_local s₀ hs₀)).contMDiffWithinAt
  have hγ_vel : ∀ s₀ ∈ Ioo a b,
      HasMFDerivAt 𝓘(ℝ) I γ s₀ ((1 : ℝ →L[ℝ] ℝ).smulRight (unitField V_tan (γ s₀))) := by
    intro s₀ hs₀
    let t₀ : J_int := ⟨s₀, hs₀⟩
    let φ_inv : ℝ → J_int := fun s ↦ if hs : s ∈ Ioo a b then ⟨s, hs⟩ else t₀
    have hγs₀ : γ s₀ = ψ (t₀, y₀) := by simp only [γ, hs₀, ↓reduceDIte, t₀]
    have hφ_inv_s₀ : φ_inv s₀ = t₀ := by simp only [φ_inv, hs₀, ↓reduceDIte, t₀]
    obtain ⟨hφ_inv_sm, hmf_φ_inv⟩ := hchart_inv s₀ hs₀
    have hφ_inv_d : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ) φ_inv s₀ := hφ_inv_sm.mdifferentiableAt (by simp)
    let g_curve : J_int → M := fun t ↦ ψ (t, y₀)
    have hg_d : MDifferentiableAt 𝓘(ℝ, ℝ) I g_curve (φ_inv s₀) :=
      (hψ_sm.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) (φ_inv s₀)
    have hcomp := (hg_d.hasMFDerivAt.comp s₀ hφ_inv_d.hasMFDerivAt).congr_of_eventuallyEq
      (hγ_local s₀ hs₀)
    refine hcomp.congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
    let c : ℝ := tangentSpaceCastModel 𝓘(ℝ, ℝ) s₀ r
    have hr_eq : r = c • (tangentSpaceCastModel 𝓘(ℝ, ℝ) s₀).symm 1 := by
      apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) s₀).injective
      simp [c]
    have h1r : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ) φ_inv s₀ r =
        c • (tangentSpaceCastModel 𝓘(ℝ, ℝ) (φ_inv s₀)).symm 1 := by
      rw [hr_eq, map_smul]
      congr 1
    let emb : J_int → J_int × N₀ := fun t ↦ (t, y₀)
    have hemb : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) emb t₀
        ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] TangentSpace (𝓡 (n - 1)) y₀)) :=
      (hasMFDerivAt_id t₀).prodMk (hasMFDerivAt_const y₀ t₀)
    have h_emb_eq : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) emb t₀
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ) t₀).symm 1) =
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 (n - 1)) (t₀, y₀)).symm
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ) t₀).symm 1, 0) := by
      rw [hemb.mfderiv, tangentSpaceProdEquiv_symm_apply]; rfl
    have hg_t₀ : mfderiv 𝓘(ℝ, ℝ) I g_curve t₀ ((tangentSpaceCastModel 𝓘(ℝ, ℝ) t₀).symm 1) =
        unitField V_tan (ψ (t₀, y₀)) := by
      let f_emb := Subtype.val ∘ WithMetric.ofWithMetric ∘ ⇑Φ
      have hf_emb_d : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 (n - 1))) I f_emb
          { ofWithMetric := (t₀, y₀) } :=
        ((contMDiff_subtype_val (n := ∞)).comp
          (WithMetric.contMDiff_ofWithMetric.comp Φ.contMDiff)).mdifferentiable (by simp) _
      let toWM := WithMetric.toWithMetric
        (g := (contMDiffRiemannianMetricOpen J_int).warpedProdTangentSpace μ hμ_sm
          (fun r ↦ (hμ_pos r).ne') gN₀)
      have h_toWM := WithMetric.hasMFDerivAt_toWithMetric
        (g := (contMDiffRiemannianMetricOpen J_int).warpedProdTangentSpace μ hμ_sm
          (fun r ↦ (hμ_pos r).ne') gN₀) (t₀, y₀)
      rw [show g_curve = f_emb ∘ (toWM ∘ emb) from rfl,
        mfderiv_comp_apply t₀ hf_emb_d (h_toWM.mdifferentiableAt.comp t₀ hemb.mdifferentiableAt),
        mfderiv_comp_apply t₀ h_toWM.mdifferentiableAt hemb.mdifferentiableAt,
        h_toWM.mfderiv, h_emb_eq]
      exact (hq { ofWithMetric := (t₀, y₀) }).2.1
    have h_cast : (tangentSpaceCast I ((g_curve ∘ φ_inv) s₀) (γ s₀))
        (mfderiv 𝓘(ℝ, ℝ) I g_curve (φ_inv s₀)
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ) (φ_inv s₀)).symm 1)) =
        unitField V_tan (γ s₀) := by
      change (tangentSpaceCast I (g_curve (φ_inv s₀)) (γ s₀))
        (mfderiv 𝓘(ℝ, ℝ) I g_curve (φ_inv s₀)
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ) (φ_inv s₀)).symm 1)) = _
      generalize h_pt : φ_inv s₀ = p
      rw [hφ_inv_s₀] at h_pt
      subst h_pt
      rw [hg_t₀, ← hγs₀]
      rfl
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, h1r, map_smul, map_smul, h_cast]
    rfl
  have hf₀_sm : ContDiffOn ℝ ∞ f₀ (Ioo a b) := by
    have hcomp : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ ((f ∘ φ) ∘ γ) (Ioo a b) :=
      hfφ_sm.comp_contMDiffOn hγ_md
    exact (contMDiffOn_iff_contDiffOn.mp hcomp).congr fun s hs ↦ by
      simp only [Function.comp_apply, f₀, γ, hs, ↓reduceDIte, ψ]
  have hlam₀_bounds : ∀ s ∈ Ioo a b, 0 < lam₀ s ∧ lam₀ s < 1 := fun s hs ↦ by
    simp only [lam₀, hs, ↓reduceDIte]
    exact hnorm_bounds _
  have hlam₀_deriv : ∀ s ∈ Ioo a b, HasDerivAt lam₀ (f₀ s * (1 - lam₀ s ^ 2)) s := by
    intro s hs
    have hnorm_sm : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ‖V_tan x‖) :=
      contMDiff_norm_of_ne_zero hV_tan_sm hV_tan_ne
    have hγ_s : γ s = ψ (⟨s, hs⟩, y₀) := dite_eq_left hs
    have hcomp := ((hnorm_sm (γ s)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s (hγ_vel s hs)
    have hderiv := hasDerivAt_of_hasMFDerivAt_real hcomp
    have heq_nhds : (fun r ↦ ‖V_tan (γ r)‖) =ᶠ[𝓝 s] lam₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      have hγ_r : γ r = ψ (⟨r, hr⟩, y₀) := dite_eq_left hr
      dsimp only [lam₀]
      rw [dite_eq_left hr]
      exact congrArg (fun x ↦ ‖V_tan x‖) hγ_r
    refine (hderiv.congr_of_eventuallyEq heq_nhds.symm).congr_deriv ?_
    change mvfderiv I (fun x ↦ ‖V_tan x‖) (γ s)
        (((1 : ℝ →L[ℝ] ℝ).smulRight (unitField V_tan (γ s))) (1 : ℝ)) = _
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul, hγ_s,
      hAT_tan.mvfderiv_norm_unitField ((hV_tan_sm _).mdifferentiableAt (by simp))]
    simp only [f₀, lam₀, V_tan, ψ, hs, ↓reduceDIte]
    rfl
  let μ₀ : ℝ → ℝ := fun s ↦ if hs : s ∈ Ioo a b then μ ⟨s, hs⟩ else 1
  have hμ₀_pos : ∀ s ∈ Ioo a b, 0 < μ₀ s := fun s hs ↦ by
    simp only [μ₀, hs, ↓reduceDIte]
    exact hμ_pos _
  have hμ₀_zero : μ₀ 0 = 1 := by simp [μ₀, ha, hb, hμ₀_one]
  have hμ₀_deriv : ∀ s ∈ Ioo a b, HasDerivAt μ₀ (f₀ s / lam₀ s * μ₀ s) s := by
    intro s hs
    let t₀ : J_int := ⟨s, hs⟩
    let φ_inv : ℝ → J_int := fun r ↦ if hr : r ∈ Ioo a b then ⟨r, hr⟩ else t₀
    obtain ⟨hφ_inv_sm, hmf_φ_inv⟩ := hchart_inv s hs
    have hφ_inv_d : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ) φ_inv s := hφ_inv_sm.mdifferentiableAt (by simp)
    have hμ_d : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ) μ (φ_inv s) :=
      (hμ_sm (φ_inv s)).mdifferentiableAt (by simp)
    have hlocal : μ₀ =ᶠ[𝓝 s] μ ∘ φ_inv := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      simp only [Function.comp_apply, μ₀, φ_inv, hr, ↓reduceDIte]
    have hcomp := hasDerivAt_of_hasMFDerivAt_real (hμ_d.hasMFDerivAt.comp s hφ_inv_d.hasMFDerivAt)
    refine (hcomp.congr_of_eventuallyEq hlocal).congr_deriv ?_
    change mvfderiv 𝓘(ℝ, ℝ) μ (φ_inv s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ) φ_inv s (1 : ℝ)) = _
    have h_step : mvfderiv 𝓘(ℝ, ℝ) μ (φ_inv s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ) φ_inv s (1 : ℝ)) =
        mvfderiv 𝓘(ℝ, ℝ) μ t₀ ((tangentSpaceCastModel 𝓘(ℝ, ℝ) t₀).symm 1) := by
      dsimp only [φ_inv, t₀]
      rw [dite_eq_left hs]
      exact congrArg (mvfderiv 𝓘(ℝ, ℝ) μ ⟨s, hs⟩) hmf_φ_inv
    rw [h_step]
    have hratio := (hq { ofWithMetric := (t₀, y₀) }).2.2
    have hμt₀_ne : μ t₀ ≠ 0 := (hμ_pos t₀).ne'
    have hmvf : mvfderiv 𝓘(ℝ, ℝ) μ t₀ ((tangentSpaceCastModel 𝓘(ℝ, ℝ) t₀).symm 1) =
        f (φ (ψ (t₀, y₀))) / ‖V_tan (ψ (t₀, y₀))‖ * μ t₀ :=
      (div_eq_iff hμt₀_ne).mp hratio
    rw [hmvf]
    simp only [f₀, lam₀, μ₀, hs, ↓reduceDIte, t₀, ψ]
  have hode := solve_riccati_and_warping_ode ha hb hf₀_sm hlam₀_bounds hlam₀_deriv
    hμ₀_pos hμ₀_zero hμ₀_deriv
  intro s hs y
  have hμ_eq := (hode s hs).2
  simp only [μ₀, hs, ↓reduceDIte] at hμ_eq
  exact ⟨(hf_slice ⟨s, hs⟩ y).trans (by dsimp only [f₀]; split_ifs; rfl),
    (hlam_slice ⟨s, hs⟩ y).trans (by dsimp only [lam₀]; split_ifs; rfl),
    (hode s hs).1, hμ_eq⟩

end MainClassification

/-! ### 3. Euclidean ambient space specialization (Remark 5.2) -/

section EuclideanRemark

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M] in
/-- **Remark 5.2**: In punctured Euclidean space $\mathbb{R}^m \setminus \{0\}$
equipped with the unit radial anti-torqued vector field $V(x) = \|x\|^{-1} x$, an isometric
immersion $\Psi : M \to \mathbb{R}^m \setminus \{0\}$ with nowhere-vanishing normal component
$V^\perp \neq 0$ is a rectifying submanifold with axis $V$ if and only if
$\langle \Psi(p), \mathrm{Im} h_p \rangle = 0$ for every $p \in M$. -/
theorem isRectifyingSubmanifold_puncturedEuclidean_iff_radial_orth (m : ℕ)
    (Ψ : M → WithMetric (puncturedEuclideanMetric m))
    (hperp : ∀ p : M,
      immersionNormalPart I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) Ψ p
        (puncturedEuclideanUnitRadial m (Ψ p)) ≠ 0) :
    IsRectifyingSubmanifold I 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      (puncturedEuclideanUnitRadial m) Ψ ↔
      ∀ (p : M) (ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (Ψ p)),
        ξ ∈ firstNormalSpace I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) Ψ p →
        inner ℝ (puncturedEuclideanRadial m (Ψ p)) ξ = 0 := by
  let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 2
      (WithMetric (puncturedEuclideanMetric m)) :=
    IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1
      (EuclideanSpace ℝ (Fin m))
      (fun y : WithMetric (puncturedEuclideanMetric m) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [isRectifyingSubmanifold_iff]
  refine ⟨fun ⟨_, _, horth⟩ p ξ hξ ↦ ?_, fun horth ↦ ⟨fun y ↦
    ((isAntiTorquedField_iff _ _ _).mp (isAntiTorquedField_puncturedEuclideanUnitRadial m)).1 y,
    hperp, fun p ξ hξ ↦ ?_⟩⟩
  · have hrad : puncturedEuclideanRadial m (Ψ p) =
        ‖(Ψ p).ofWithMetric.1‖ • puncturedEuclideanUnitRadial m (Ψ p) := by
      rw [puncturedEuclideanUnitRadial_def, unitField_apply, norm_puncturedEuclideanRadial,
        smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (Ψ p).ofWithMetric.2), one_smul]
    rw [hrad, real_inner_smul_left, horth p ξ hξ, mul_zero]
  · rw [puncturedEuclideanUnitRadial_def, unitField_apply, norm_puncturedEuclideanRadial,
      real_inner_smul_left, horth p ξ hξ, mul_zero]

end EuclideanRemark

end Papers.arxiv_2404_16788

end
