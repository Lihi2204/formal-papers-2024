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

public import Papers.arxiv_2404_16788.SubmanifoldCharacterizations
public import Papers.arxiv_2404_16788.RectifyingSubmanifolds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Papers.arxiv_2404_16788.WarpedCharacterization
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Riemannian.Coercive
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Counterexamples for Discrepancies in `arXiv:2404.16788v1`

Formal Lean counterexamples on genuine Riemannian carriers documenting the three source
discrepancies recorded in `README.md#formalization-notes` for Muhittin Evren Aydin, Adela Mihai,
and Cihan Özgür, *"Rectifying submanifolds of Riemannian manifolds with anti-torqued axis"*
(`arXiv:2404.16788v1`).

## Main declarations

- `Papers.arxiv_2404_16788.counterexample_thm_3_1_unit_antiTorqued`: counterexample on
  $(\mathbb{R}^2, ds^2 + e^{2sy}\,dy^2)$ showing that a unit anti-torqued vector field
  $V = \partial_s$ with conformal scalar $f(s, y) = y$ need not admit a local warped-product
  isometry mapping $\partial_t$ to $V$ unless $df(u) = 0$ for $u \perp V$.
- `Papers.arxiv_2404_16788.counterexample_thm_5_1_warping_formula`: counterexample from
  Example 5.3 showing that the warping function $\mu(s) = s = \sinh(\mathrm{arsinh}(s))$ differs
  from $\tanh \int_0^s f(u)\,du = s / \sqrt{1 + s^2} = \|V^\top\|$.
- `Papers.arxiv_2404_16788.counterexample_prop_4_7_item1`: counterexample on
  $\mathbb{R}^2 \setminus \{0\}$ showing that without $W^\top = 0$ ($\omega|_{TM} = 0$), a
  torqued vector field with $V^\perp = 0$ need not have concircular tangential component $V^\top$.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold Metric Module Set TopologicalSpace
open VectorField Riemannian.Tensor TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2404_16788

section ErrataCounterexamples

private noncomputable def ce47EucVec {d : ℕ} (f : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm f

@[simp]
private theorem ce47EucVec_ofLp {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    (ce47EucVec f).ofLp i = f i := rfl

private theorem ce47EucVec_ne_zero_of_apply_ne_zero {d : ℕ} {f : Fin d → ℝ} {i : Fin d}
    (hi : f i ≠ 0) : ce47EucVec f ≠ 0 := by
  intro h0
  exact hi (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) h0)

private theorem contDiff_ce47EucVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {f : E → Fin d → ℝ} (hf : ∀ i : Fin d, ContDiff ℝ ∞ (fun x ↦ f x i)) :
    ContDiff ℝ ∞ (fun x ↦ ce47EucVec (f x)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp (contDiff_pi.mpr hf)

private theorem hasFDerivAt_ce47EucVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {f : E → Fin d → ℝ} {f' : Fin d → E →L[ℝ] ℝ} {x : E}
    (hf : ∀ i : Fin d, HasFDerivAt (fun y ↦ f y i) (f' i) x) :
    HasFDerivAt (fun y ↦ ce47EucVec (f y))
      ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi f'))
      x :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.hasFDerivAt.comp x (hasFDerivAt_pi.mpr hf)

private theorem mfderiv_puncturedIncl_apply (d : ℕ)
    (x : WithMetric (puncturedEuclideanMetric d))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun y : WithMetric (puncturedEuclideanMetric d) ↦
        (y.ofWithMetric : EuclideanSpace ℝ (Fin d))) x v = v := by
  have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (Subtype.val : puncturedEuclideanOpens d → EuclideanSpace ℝ (Fin d)) x.ofWithMetric :=
    (contMDiff_subtype_val (U := puncturedEuclideanOpens d) x.ofWithMetric).mdifferentiableAt
      one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (WithMetric.ofWithMetric :
        WithMetric (puncturedEuclideanMetric d) → puncturedEuclideanOpens d) x :=
    (WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt
  change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      ((Subtype.val : puncturedEuclideanOpens d → EuclideanSpace ℝ (Fin d)) ∘
        WithMetric.ofWithMetric) x v = v
  rw [mfderiv_comp_apply x h1 h2 v, WithMetric.mfderiv_ofWithMetric_apply, mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe]
  exact tangentSpaceOpenEquiv_apply x.ofWithMetric v

private noncomputable def tangentOneZero : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1

private theorem fromTangentSpace_tangentOneZero :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)) tangentOneZero = (1 : ℝ) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

private theorem mfderiv_eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (hf : HasDerivAt f v 0) :
    ((mfderiv 𝓘(ℝ) 𝓘(ℝ, E) f 0 tangentOneZero : TangentSpace 𝓘(ℝ, E) (f 0)) : E) = v := by
  rw [mfderiv_eq_fderiv, hf.hasFDerivAt.fderiv]
  change (NormedSpace.fromTangentSpace (f 0))
    (((NormedSpace.fromTangentSpace (f 0)).symm.toContinuousLinearMap.comp
      (((ContinuousLinearMap.id ℝ ℝ).smulRight v).comp
        (NormedSpace.fromTangentSpace (0 : ℝ)).toContinuousLinearMap)) tangentOneZero) = v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_id', id_eq, fromTangentSpace_tangentOneZero, one_smul]

private theorem mvfderiv_eq_of_hasDerivAt_zero {f : ℝ → ℝ} {v : ℝ} (hf : HasDerivAt f v 0) :
    mvfderiv 𝓘(ℝ) f 0 tangentOneZero = v := by
  rw [mvfderiv_eq_fderiv, hf.hasFDerivAt.fderiv]
  change (((ContinuousLinearMap.id ℝ ℝ).smulRight v).comp
    (NormedSpace.fromTangentSpace (0 : ℝ)).toContinuousLinearMap) tangentOneZero = v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq,
    fromTangentSpace_tangentOneZero, one_smul]

private noncomputable def puncturedEuclideanRay (d : ℕ)
    (x : WithMetric (puncturedEuclideanMetric d)) (t : ℝ) :
    WithMetric (puncturedEuclideanMetric d) :=
  WithMetric.toWithMetric (puncturedEuclideanMetric d)
    ⟨if ht : -1 < t then (1 + t) • (x.ofWithMetric : EuclideanSpace ℝ (Fin d))
     else (x.ofWithMetric : EuclideanSpace ℝ (Fin d)), by
      rw [mem_puncturedEuclideanOpens_iff]
      split_ifs with ht
      · exact smul_ne_zero (by linarith)
          ((mem_puncturedEuclideanOpens_iff d x.ofWithMetric).mp x.ofWithMetric.2)
      · exact (mem_puncturedEuclideanOpens_iff d x.ofWithMetric).mp x.ofWithMetric.2⟩

private theorem puncturedEuclideanRay_zero (d : ℕ)
    (x : WithMetric (puncturedEuclideanMetric d)) :
    puncturedEuclideanRay d x 0 = x := by
  apply (WithMetric.ofWithMetric_injective (g := puncturedEuclideanMetric d))
  apply Subtype.ext
  simp [puncturedEuclideanRay]

private theorem puncturedEuclideanRay_local (d : ℕ)
    (x : WithMetric (puncturedEuclideanMetric d)) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      (puncturedEuclideanRay d x t).ofWithMetric.1 =
        (1 + t) • (x.ofWithMetric : EuclideanSpace ℝ (Fin d)) := by
  filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
  have ht' : -1 < t := ht
  simp [puncturedEuclideanRay, ht']

private theorem contMDiffAt_puncturedEuclideanRay (d : ℕ)
    (x : WithMetric (puncturedEuclideanMetric d)) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (puncturedEuclideanRay d x) 0 := by
  refine WithMetric.contMDiff_toWithMetric.contMDiffAt.comp 0 ?_
  rw [← ContMDiffAt.subtypeVal_comp_iff (puncturedEuclideanOpens d)]
  refine (((contDiff_const (c := (1 : ℝ)) (n := ∞)).add (contDiff_id (n := ∞))).smul
    (contDiff_const (c := (x.ofWithMetric : EuclideanSpace ℝ (Fin d)))
      (n := ∞))).contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [puncturedEuclideanRay_local d x] with t ht
  exact ht

private theorem mfderiv_puncturedEuclideanRay_zero (d : ℕ)
    (x : WithMetric (puncturedEuclideanMetric d)) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (puncturedEuclideanRay d x) 0 tangentOneZero =
      puncturedEuclideanRadial d x := by
  let I_d := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  let incl : WithMetric (puncturedEuclideanMetric d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (y.ofWithMetric : EuclideanSpace ℝ (Fin d))
  have hinc_md : MDifferentiableAt I_d I_d incl (puncturedEuclideanRay d x 0) :=
    ((contMDiff_subtype_val (n := ∞)).comp
      (WithMetric.contMDiff_ofWithMetric (k := ∞))).mdifferentiable (by simp) _
  have hc := mfderiv_comp_apply (0 : ℝ) hinc_md
    ((contMDiffAt_puncturedEuclideanRay d x).mdifferentiableAt (by simp)) tangentOneZero
  have hγ0 : puncturedEuclideanRay d x 0 = x := puncturedEuclideanRay_zero d x
  generalize hy : puncturedEuclideanRay d x 0 = y at hc hγ0
  subst hy
  rw [hγ0] at hc
  rw [mfderiv_puncturedIncl_apply d x] at hc
  have hd : HasDerivAt (incl ∘ puncturedEuclideanRay d x)
      (x.ofWithMetric : EuclideanSpace ℝ (Fin d)) 0 := by
    have hd0 : HasDerivAt (fun t : ℝ ↦ (1 + t) • (x.ofWithMetric : EuclideanSpace ℝ (Fin d)))
        ((1 : ℝ) • (x.ofWithMetric : EuclideanSpace ℝ (Fin d))) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const _
    refine (hd0.congr_of_eventuallyEq (puncturedEuclideanRay_local d x)).congr_deriv ?_
    simp
  have hval : ((mfderiv 𝓘(ℝ) I_d (puncturedEuclideanRay d x) 0 tangentOneZero :
      TangentSpace I_d x) : EuclideanSpace ℝ (Fin d)) =
      (x.ofWithMetric : EuclideanSpace ℝ (Fin d)) := by
    have h1 := congrArg
      (fun v : TangentSpace I_d ((incl ∘ puncturedEuclideanRay d x) 0) ↦
        (v : EuclideanSpace ℝ (Fin d))) hc
    exact h1.symm.trans (mfderiv_eq_of_hasDerivAt_zero hd)
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (x.ofWithMetric : EuclideanSpace ℝ (Fin d))).injective
  change ((mfderiv 𝓘(ℝ) I_d (puncturedEuclideanRay d x) 0 tangentOneZero :
      TangentSpace I_d x) : EuclideanSpace ℝ (Fin d)) =
    ((puncturedEuclideanRadial d x : TangentSpace I_d x) : EuclideanSpace ℝ (Fin d))
  rw [hval, puncturedEuclideanRadial_apply]

/-- **Erratum counterexample for Theorem 5.1**:
In Example 5.3, the conformal scalar of $V = E / |E|$ along $\Psi(s, t)$ is
$f_0(s) = (1 + s^2)^{-1/2}$, whose antiderivative is $\int_0^s (1 + u^2)^{-1/2}\,du =
\mathrm{arsinh}(s)$. Thus $\tanh\!\left(\int_0^s f_0(u)\,du\right) = s / \sqrt{1 + s^2} =
\|V^\top(s, t)\|$ is the norm of the tangential component $V^\top$, whereas the warping
function of the induced metric $ds^2 + \mu(s)^2\,d\tilde{t}^2$ ($\tilde{t} = \sqrt{5/2}\,t$) is
$\mu(s) = s = \sinh\!\left(\int_0^s f_0(u)\,du\right) \neq \tanh\!\left(\int_0^s f_0(u)\,du\right)$
for every $s > 0$. -/
theorem counterexample_thm_5_1_warping_formula {s : ℝ} (hs : 0 < s) :
    let μ : ℝ → ℝ := fun u ↦ u
    let lam : ℝ → ℝ := fun u ↦ u / Real.sqrt (1 + u ^ 2)
    lam s = Real.tanh (Real.arsinh s) ∧
      μ s = Real.sinh (Real.arsinh s) ∧
      μ s ≠ lam s := by
  intro μ lam
  have hpos : 0 < 1 + s ^ 2 := by nlinarith
  have hsqrt_gt : 1 < Real.sqrt (1 + s ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + s ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
  have htanh : Real.tanh (Real.arsinh s) = s / Real.sqrt (1 + s ^ 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, Real.cosh_arsinh]
  refine ⟨htanh.symm, (Real.sinh_arsinh s).symm, fun heq ↦ ?_⟩
  dsimp only [μ, lam] at heq
  have hmul : s * Real.sqrt (1 + s ^ 2) = s * 1 := by
    rw [mul_one, ← (div_eq_iff (Real.sqrt_pos.mpr hpos).ne').mp heq.symm]
  have hsq1 : Real.sqrt (1 + s ^ 2) = 1 := mul_left_cancel₀ hs.ne' hmul
  linarith

private noncomputable def ce47Alpha (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + x.ofLp 0 ^ 2 / ‖x‖ ^ 2

private noncomputable def ce47Scalar (x : WithMetric (puncturedEuclideanMetric 2)) : ℝ :=
  ce47Alpha x.ofWithMetric.1

private noncomputable def ce47Field (x : WithMetric (puncturedEuclideanMetric 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  ce47Scalar x • puncturedEuclideanRadial 2 x

private noncomputable def ce47Form (x : WithMetric (puncturedEuclideanMetric 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ :=
  (ce47Scalar x)⁻¹ • mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ce47Scalar x

private theorem ce47Scalar_pos (x : WithMetric (puncturedEuclideanMetric 2)) :
    0 < ce47Scalar x := by
  have h1 : 0 ≤ x.ofWithMetric.1.ofLp 0 ^ 2 / ‖x.ofWithMetric.1‖ ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  dsimp only [ce47Scalar, ce47Alpha]; linarith

private theorem contMDiff_ce47Scalar :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ ce47Scalar := by
  have hα_sm_euc : ContDiffOn ℝ ∞ ce47Alpha {x : EuclideanSpace ℝ (Fin 2) | x ≠ 0} := by
    have hnorm_sm : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
        {x : EuclideanSpace ℝ (Fin 2) | x ≠ 0} := by
      have hsq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) =
          fun x ↦ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
        ext x; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      rw [hsq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).contDiffOn
    exact contDiffOn_const.add
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).contDiffOn.div
        hnorm_sm fun x hx ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hinc : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun x : WithMetric (puncturedEuclideanMetric 2) ↦
        (x.ofWithMetric : EuclideanSpace ℝ (Fin 2))) :=
    contMDiff_subtype_val.comp WithMetric.contMDiff_ofWithMetric
  exact (contMDiffOn_iff_contDiffOn.mpr hα_sm_euc).comp_contMDiff hinc
    fun x ↦ (mem_puncturedEuclideanOpens_iff 2 x.ofWithMetric).mp x.ofWithMetric.2

private theorem ce47Field_isTorqued :
    IsTorquedField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ce47Field ce47Scalar ce47Form := by
  refine (isTorquedField_iff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    ce47Field ce47Scalar ce47Form).mpr ⟨fun x ↦
    smul_ne_zero (ce47Scalar_pos x).ne' (puncturedEuclideanRadial_ne_zero 2 x),
    (isTorseFormingField_iff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ce47Field ce47Scalar ce47Form).mpr fun x u ↦ ?_,
    fun x ↦ ?_⟩
  · have hfd := (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (WithMetric (puncturedEuclideanMetric 2))).covariantDerivative_smul_section_apply
      ((contMDiff_ce47Scalar x).mdifferentiableAt (by simp))
      (((contMDiff_puncturedEuclideanRadial 2) x).mdifferentiableAt (by simp)) u
    have hcon := ((isConcircularField_iff _ _ _).mp
      (isConcircularField_puncturedEuclideanRadial 2)) x u
    simp only [one_smul] at hcon
    change leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (WithMetric (puncturedEuclideanMetric 2))
      (ce47Scalar • puncturedEuclideanRadial 2) x u =
      ce47Scalar x • u +
        ((ce47Scalar x)⁻¹ * mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ce47Scalar x u) •
          (ce47Scalar x • puncturedEuclideanRadial 2 x)
    rw [hfd, hcon, smul_smul, mul_comm _ (ce47Scalar x),
      mul_inv_cancel_left₀ (ce47Scalar_pos x).ne', add_comm]
  · change (ce47Scalar x)⁻¹ * mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ce47Scalar x (ce47Field x) = 0
    rw [mul_eq_zero]; right
    let γ := puncturedEuclideanRay 2 x
    have hf_const : ∀ᶠ t in 𝓝 (0 : ℝ), (ce47Scalar ∘ γ) t = (ce47Scalar ∘ γ) 0 := by
      dsimp only [γ]
      rw [Function.comp_apply, puncturedEuclideanRay_zero]
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num),
        puncturedEuclideanRay_local 2 x] with t ht hγt
      have ht' : -1 < t := ht
      have hpos : 0 < 1 + t := by linarith
      let y₀ : EuclideanSpace ℝ (Fin 2) := x.ofWithMetric.1
      dsimp only [Function.comp_apply, ce47Scalar]
      rw [hγt]
      change ce47Alpha ((1 + t) • y₀) = ce47Alpha y₀
      dsimp only [ce47Alpha]
      rw [norm_smul, Real.norm_of_nonneg hpos.le, PiLp.smul_apply, smul_eq_mul, mul_pow, mul_pow]
      have h1t_ne : (1 + t) ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
      rw [mul_div_mul_left _ _ h1t_ne]
    have hd0 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ce47Scalar x
        (puncturedEuclideanRadial 2 x) = 0 := by
      have hcomp_d := mvfderiv_comp_apply (0 : ℝ)
        ((contMDiff_ce47Scalar (γ 0)).mdifferentiableAt (by simp))
        ((contMDiffAt_puncturedEuclideanRay 2 x).mdifferentiableAt (by simp)) tangentOneZero
      have h0d : HasDerivAt (ce47Scalar ∘ γ) 0 0 :=
        (hasDerivAt_const (0 : ℝ) ((ce47Scalar ∘ γ) 0)).congr_of_eventuallyEq hf_const
      dsimp only [γ] at hcomp_d
      rw [mfderiv_puncturedEuclideanRay_zero 2 x, puncturedEuclideanRay_zero 2 x] at hcomp_d
      exact hcomp_d.symm.trans (mvfderiv_eq_of_hasDerivAt_zero h0d)
    change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ce47Scalar x
      (ce47Scalar x • puncturedEuclideanRadial 2 x) = 0
    rw [map_smul, hd0, smul_zero]

private theorem ce47Field_not_concircular :
    ¬ ∃ g : WithMetric (puncturedEuclideanMetric 2) → ℝ,
      IsConcircularField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ce47Field g := by
  rintro ⟨g, hg⟩
  let p₀_vec : EuclideanSpace ℝ (Fin 2) := ce47EucVec ![1, 1]
  have hp₀_ne : p₀_vec ≠ 0 := ce47EucVec_ne_zero_of_apply_ne_zero (i := 0) one_ne_zero
  let x₀ : WithMetric (puncturedEuclideanMetric 2) :=
    WithMetric.toWithMetric (puncturedEuclideanMetric 2)
      ⟨p₀_vec, (mem_puncturedEuclideanOpens_iff 2 p₀_vec).mpr hp₀_ne⟩
  let u₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀ :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (x₀.ofWithMetric : EuclideanSpace ℝ (Fin 2))).symm (ce47EucVec ![0, 1])
  have hu₁_val : (u₁ : EuclideanSpace ℝ (Fin 2)) = ce47EucVec ![0, 1] :=
    ContinuousLinearEquiv.apply_symm_apply
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x₀.ofWithMetric : EuclideanSpace ℝ (Fin 2)))
      (ce47EucVec ![0, 1])
  have hcon_u₁ := ((isConcircularField_iff _ _ _).mp hg) x₀ u₁
  have htorq_u₁ := ((isTorseFormingField_iff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    ce47Field ce47Scalar ce47Form).mp
    ((isTorquedField_iff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      ce47Field ce47Scalar ce47Form).mp ce47Field_isTorqued).2.1) x₀ u₁
  rw [hcon_u₁] at htorq_u₁
  let γ₂ : ℝ → WithMetric (puncturedEuclideanMetric 2) := fun t ↦
    WithMetric.toWithMetric (puncturedEuclideanMetric 2)
      ⟨ce47EucVec ![1, 1 + t], (mem_puncturedEuclideanOpens_iff 2 _).mpr
        (ce47EucVec_ne_zero_of_apply_ne_zero (i := 0) one_ne_zero)⟩
  have hγ₂_0 : γ₂ 0 = x₀ := by
    apply (WithMetric.ofWithMetric_injective (g := puncturedEuclideanMetric 2))
    apply Subtype.ext; ext i; fin_cases i <;> simp [γ₂, x₀, p₀_vec]
  have hγ₂_sm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ γ₂ 0 := by
    refine WithMetric.contMDiff_toWithMetric.contMDiffAt.comp 0 ?_
    rw [← ContMDiffAt.subtypeVal_comp_iff (puncturedEuclideanOpens 2)]
    refine (contDiff_ce47EucVec fun i ↦ ?_).contMDiff.contMDiffAt
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const.add contDiff_id
  have hγ₂_vel : mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ₂ 0 tangentOneZero = u₁ := by
    let incl2 : WithMetric (puncturedEuclideanMetric 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ (y.ofWithMetric : EuclideanSpace ℝ (Fin 2))
    have hinc_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) incl2 (γ₂ 0) :=
      ((contMDiff_subtype_val (n := ∞)).comp
        (WithMetric.contMDiff_ofWithMetric (k := ∞))).mdifferentiable (by simp) (γ₂ 0)
    have hc := mfderiv_comp_apply (0 : ℝ) hinc_md
      (hγ₂_sm.mdifferentiableAt (by simp)) tangentOneZero
    have hcomp_eq : (incl2 ∘ γ₂) = fun t : ℝ ↦ ce47EucVec ![1, 1 + t] := rfl
    rw [hcomp_eq] at hc
    have hd : HasDerivAt (fun t : ℝ ↦ ce47EucVec ![1, 1 + t]) (ce47EucVec ![0, 1]) 0 := by
      have hf : HasFDerivAt (fun t : ℝ ↦ ce47EucVec ![1, 1 + t])
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi ![0, (1 : ℝ →L[ℝ] ℝ)])) 0 := by
        refine hasFDerivAt_ce47EucVec fun i ↦ ?_
        fin_cases i
        · exact hasFDerivAt_const (1 : ℝ) 0
        · exact (hasFDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
      refine hf.hasDerivAt.congr_deriv ?_
      ext i; fin_cases i <;> simp
    rw [hγ₂_0, mfderiv_puncturedIncl_apply 2 x₀] at hc
    have hc_val := congrArg
      (fun v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        ((fun t : ℝ ↦ ce47EucVec ![1, 1 + t]) 0) ↦ (v : EuclideanSpace ℝ (Fin 2))) hc
    have hval : ((mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ₂ 0 tangentOneZero :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀) : EuclideanSpace ℝ (Fin 2)) =
        ((u₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀) :
          EuclideanSpace ℝ (Fin 2)) := by
      rw [hu₁_val]
      exact hc_val.symm.trans (mfderiv_eq_of_hasDerivAt_zero hd)
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (x₀.ofWithMetric : EuclideanSpace ℝ (Fin 2))).injective hval
  have hω_u₁ : ce47Form x₀ u₁ = (ce47Scalar x₀)⁻¹ * (-1 / 2 : ℝ) := by
    change (ce47Scalar x₀)⁻¹ * mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ce47Scalar x₀ u₁ = _
    congr 1
    have hcomp_d := mvfderiv_comp_apply (0 : ℝ)
      ((contMDiff_ce47Scalar (γ₂ 0)).mdifferentiableAt (by simp))
      (hγ₂_sm.mdifferentiableAt (by simp)) tangentOneZero
    have h1d : HasDerivAt (ce47Scalar ∘ γ₂) (-1 / 2 : ℝ) 0 := by
      have hden : HasDerivAt (fun t : ℝ ↦ 1 + (1 + t) ^ 2) 2 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2
        simpa using h1.const_add 1
      have hinv := (hden.inv (by norm_num)).const_add 1
      refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv
        (by norm_num)
      dsimp only [Function.comp_apply, ce47Scalar, γ₂, ce47Alpha]
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [hγ₂_vel, hγ₂_0] at hcomp_d
    exact hcomp_d.symm.trans (mvfderiv_eq_of_hasDerivAt_zero h1d)
  have hcoord0 : ((g x₀ • u₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀) :
      EuclideanSpace ℝ (Fin 2)).ofLp 0 =
      ((ce47Scalar x₀ • u₁ + ce47Form x₀ u₁ • ce47Field x₀ :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀) :
        EuclideanSpace ℝ (Fin 2)).ofLp 0 :=
    congrArg
      (fun v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀ ↦
        (v : EuclideanSpace ℝ (Fin 2)).ofLp 0) htorq_u₁
  have hrad_val : ((puncturedEuclideanRadial 2 x₀ :
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀) : EuclideanSpace ℝ (Fin 2)) =
      p₀_vec :=
    puncturedEuclideanRadial_apply 2 x₀
  dsimp only [ce47Field] at hcoord0
  change (g x₀ • (u₁ : EuclideanSpace ℝ (Fin 2))).ofLp 0 =
    (ce47Scalar x₀ • (u₁ : EuclideanSpace ℝ (Fin 2)) +
      ce47Form x₀ u₁ • (ce47Scalar x₀ •
        (puncturedEuclideanRadial 2 x₀ : EuclideanSpace ℝ (Fin 2)))).ofLp 0 at hcoord0
  rw [hω_u₁, hu₁_val, hrad_val] at hcoord0
  change g x₀ * 0 =
      ce47Scalar x₀ * 0 + (ce47Scalar x₀)⁻¹ * (-1 / 2) * (ce47Scalar x₀ * 1) at hcoord0
  have hf_ne : ce47Scalar x₀ ≠ 0 := (ce47Scalar_pos x₀).ne'
  have hhalf : (ce47Scalar x₀)⁻¹ * (-1 / 2 : ℝ) * ce47Scalar x₀ = -1 / 2 := by field_simp [hf_ne]
  linarith

/-- **Erratum counterexample for Proposition 4.7(1)**:
On $N = \mathbb{R}^2 \setminus \{0\}$ (`WithMetric (puncturedEuclideanMetric 2)`), consider the
smooth vector field $V(x) = (1 + x_0^2 / \|x\|^2) x$. Because $\alpha(x) = 1 + x_0^2 / \|x\|^2$ is
homogeneous of degree $0$, $d\alpha_x(V(x)) = 0$, so $V$ is a genuine smooth torqued vector
field on $N$ with conformal scalar $f(x) = \alpha(x)$ and generating 1-form
$\omega_x = \alpha(x)^{-1} d\alpha_x$. For the identity isometric immersion $\varphi = \mathrm{id} :
N \to N$, $V^\perp = 0$ identically, yet $V^\top = V$ is NOT a concircular vector field on $N$
for any scalar function $g : N \to \mathbb{R}$ (since $W^\top = \omega^\sharp \neq 0$). -/
theorem counterexample_prop_4_7_item1 :
    let α : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 + x.ofLp 0 ^ 2 / ‖x‖ ^ 2
    let V : Π x : WithMetric (puncturedEuclideanMetric 2),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x := fun x ↦
      α x.ofWithMetric.1 • puncturedEuclideanRadial 2 x
    let f : WithMetric (puncturedEuclideanMetric 2) → ℝ := fun x ↦ α x.ofWithMetric.1
    ∃ («ω» : Π x : WithMetric (puncturedEuclideanMetric 2),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞ (T% V) ∧
      IsTorquedField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) V f «ω» ∧
      (∀ x : WithMetric (puncturedEuclideanMetric 2),
        immersionNormalPart 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) id x (V x) = 0) ∧
      ¬ ∃ g : WithMetric (puncturedEuclideanMetric 2) → ℝ,
        IsConcircularField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun x ↦ tangentialVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) id x (V x)) g := by
  refine ⟨ce47Form,
    ContMDiff.smul_section (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) contMDiff_ce47Scalar
      (contMDiff_puncturedEuclideanRadial 2),
    ce47Field_isTorqued, fun x ↦ ?_, fun ⟨g, hg⟩ ↦ ce47Field_not_concircular ⟨g, ?_⟩⟩
  · rw [immersionNormalPart_eq_zero_iff_mem_range, mfderiv_id]
    exact LinearMap.mem_range.mpr ⟨ce47Field x, rfl⟩
  · change IsConcircularField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : WithMetric (puncturedEuclideanMetric 2) ↦
        tangentialVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) id x (ce47Field x)) g at hg
    have htan_eq : (fun x : WithMetric (puncturedEuclideanMetric 2) ↦
        tangentialVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) id x (ce47Field x)) = ce47Field := by
      ext x
      apply ext_inner_right ℝ; intro w
      rw [inner_tangentialVector_eq, mfderiv_id, ContinuousLinearMap.id_apply]
    rwa [htan_eq] at hg

end ErrataCounterexamples

section Theorem31Counterexample

private noncomputable def twXL : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ

private noncomputable def twYL : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

private noncomputable def twForm (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  twXL.smulRight twXL + (Real.exp (2 * p.1 * p.2) • twYL).smulRight twYL

private theorem twForm_apply (p v w : ℝ × ℝ) :
    twForm p v w = v.1 * w.1 + Real.exp (2 * p.1 * p.2) * (v.2 * w.2) := by
  simp only [twForm, twXL, twYL, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul]
  ring

private theorem contDiff_twForm : ContDiff ℝ ∞ twForm := by
  have hexp : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp (2 * p.1 * p.2)) :=
    ((contDiff_const.mul contDiff_fst).mul contDiff_snd).exp
  unfold twForm
  exact contDiff_const.add ((hexp.smul contDiff_const).smulRight contDiff_const)

private theorem isCoercive_twForm (p : ℝ × ℝ) : IsCoercive (twForm p) := by
  refine ⟨min 1 (Real.exp (2 * p.1 * p.2)), lt_min zero_lt_one (Real.exp_pos _), fun v ↦ ?_⟩
  have h1 : min 1 (Real.exp (2 * p.1 * p.2)) ≤ 1 := min_le_left _ _
  have h2 : min 1 (Real.exp (2 * p.1 * p.2)) ≤ Real.exp (2 * p.1 * p.2) := min_le_right _ _
  have hv1 : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
  have hv2 : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
  have hsq : ‖v‖ * ‖v‖ ≤ v.1 * v.1 + v.2 * v.2 := by
    rw [Prod.norm_def]
    rcases le_total ‖v.1‖ ‖v.2‖ with h | h
    · rw [max_eq_right h, Real.norm_eq_abs, ← sq, sq_abs]
      nlinarith [sq_nonneg v.1]
    · rw [max_eq_left h, Real.norm_eq_abs, ← sq, sq_abs]
      nlinarith [sq_nonneg v.2]
  rw [twForm_apply]
  calc min 1 (Real.exp (2 * p.1 * p.2)) * ‖v‖ * ‖v‖
      = min 1 (Real.exp (2 * p.1 * p.2)) * (‖v‖ * ‖v‖) := by ring
    _ ≤ min 1 (Real.exp (2 * p.1 * p.2)) * (v.1 * v.1 + v.2 * v.2) :=
        mul_le_mul_of_nonneg_left hsq (lt_min zero_lt_one (Real.exp_pos _)).le
    _ ≤ 1 * (v.1 * v.1) + Real.exp (2 * p.1 * p.2) * (v.2 * v.2) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 (mul_self_nonneg v.1),
          mul_le_mul_of_nonneg_right h2 (mul_self_nonneg v.2)]
    _ = v.1 * v.1 + Real.exp (2 * p.1 * p.2) * (v.2 * v.2) := by ring

/-- Smooth twisted-product Riemannian metric $ds^2 + e^{2sy}\,dy^2$ on $\mathbb{R}^2$ used in
`counterexample_thm_3_1_unit_antiTorqued`. -/
noncomputable def twistedMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
      (fun p : ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :=
  coerciveRiemannianMetric twForm contDiff_twForm
    (fun p v w ↦ by rw [twForm_apply, twForm_apply]; ring) isCoercive_twForm

private theorem twistedMetric_inner_eq (p : WithMetric twistedMetric)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    inner ℝ v w =
      (v : ℝ × ℝ).1 * (w : ℝ × ℝ).1 +
        Real.exp (2 * p.ofWithMetric.1 * p.ofWithMetric.2) *
          ((v : ℝ × ℝ).2 * (w : ℝ × ℝ).2) := by
  rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply]
  exact (coerciveRiemannianMetric_inner twForm contDiff_twForm
    (fun p v w ↦ by rw [twForm_apply, twForm_apply]; ring)
    isCoercive_twForm p.ofWithMetric v w).trans (twForm_apply _ _ _)

/-- Constant-coordinate vector field on `WithMetric twistedMetric`. -/
noncomputable def twField (u : ℝ × ℝ) (p : WithMetric twistedMetric) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p).symm u

private theorem contMDiff_twField (u : ℝ × ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (T% (twField u)) := by
  intro p
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have heq : (fun q : WithMetric twistedMetric ↦
      (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p ⟨q, twField u q⟩).2) =
      fun _ ↦ u := by
    funext q
    rw [WithMetric.trivializationAt_apply_snd]
    change (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p.ofWithMetric
      ⟨q.ofWithMetric, (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) q.ofWithMetric).symm u⟩).2 = u
    rw [← (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ))
      p.ofWithMetric).continuousLinearMapAt_apply_of_mem (R := ℝ) (mem_univ q.ofWithMetric),
      TangentBundle.continuousLinearMapAt_model_space]
    rfl
  rw [heq]
  exact contMDiffAt_const

private theorem mlieBracket_twField (u w : ℝ × ℝ) (p : WithMetric twistedMetric) :
    mlieBracket 𝓘(ℝ, ℝ × ℝ) (twField u) (twField w) p = 0 := by
  symm
  refine TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt
    ((contMDiff_twField u p).mdifferentiableAt (by simp))
    ((contMDiff_twField w p).mdifferentiableAt (by simp)) ?_
  have hext_eq : (extChartAt 𝓘(ℝ, ℝ × ℝ) p : WithMetric twistedMetric → ℝ × ℝ) =
      WithMetric.ofWithMetric := by
    ext1 q; exact WithMetric.extChartAt_apply p q
  have hderiv : ∀ (z : ℝ × ℝ) (y : WithMetric twistedMetric),
      mvfderiv 𝓘(ℝ, ℝ × ℝ) (extChartAt 𝓘(ℝ, ℝ × ℝ) p) y (twField z y) = z := by
    intro z y
    rw [hext_eq]
    change mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) WithMetric.ofWithMetric y (twField z y) = z
    rw [WithMetric.mfderiv_ofWithMetric_apply]
    rfl
  simp only [map_zero, hderiv w, hderiv u, mvfderiv_const, zero_apply, sub_self]

private theorem mvfderiv_inner_twField (u v w : ℝ × ℝ) (p : WithMetric twistedMetric) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q : WithMetric twistedMetric ↦ inner ℝ (twField u q) (twField v q))
        p (twField w p) =
      Real.exp (2 * p.ofWithMetric.1 * p.ofWithMetric.2) *
        (2 * w.1 * p.ofWithMetric.2 + 2 * p.ofWithMetric.1 * w.2) * (u.2 * v.2) := by
  let g_flat : ℝ × ℝ → ℝ := fun q ↦
    u.1 * v.1 + Real.exp (2 * q.1 * q.2) * (u.2 * v.2)
  have heq : (fun q : WithMetric twistedMetric ↦ inner ℝ (twField u q) (twField v q)) =
      g_flat ∘ WithMetric.ofWithMetric := by
    funext q
    exact twistedMetric_inner_eq q (twField u q) (twField v q)
  rw [heq, WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply]
  let q₀ := p.ofWithMetric
  have hmul : HasFDerivAt (fun q : ℝ × ℝ ↦ 2 * q.1 * q.2)
      ((2 * q₀.2) • twXL + (2 * q₀.1) • twYL) q₀ := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ 2 * q.1) ((2 : ℝ) • twXL) q₀ :=
      twXL.hasFDerivAt.const_mul 2
    have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) twYL q₀ := twYL.hasFDerivAt
    convert h1.mul h2 using 1
    apply ContinuousLinearMap.ext; intro z; simp [twXL, twYL]; ring
  have hexp : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.exp (2 * q.1 * q.2))
      (Real.exp (2 * q₀.1 * q₀.2) • ((2 * q₀.2) • twXL + (2 * q₀.1) • twYL)) q₀ :=
    hmul.exp
  have hg := (hexp.mul_const (u.2 * v.2)).const_add (u.1 * v.1)
  change mvfderiv 𝓘(ℝ, ℝ × ℝ) g_flat q₀ w = _
  rw [mvfderiv_eq_fderiv, hg.fderiv]
  change ((u.2 * v.2) • Real.exp (2 * q₀.1 * q₀.2) •
    ((2 * q₀.2) • twXL + (2 * q₀.1) • twYL)) w = _
  simp only [smul_apply, add_apply, smul_eq_mul, twXL, twYL,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', q₀]
  ring

private theorem twUnit_isAntiTorqued :
    let V : Π p : WithMetric twistedMetric, TangentSpace 𝓘(ℝ, ℝ × ℝ) p := twField (1, 0)
    let f : WithMetric twistedMetric → ℝ := fun p ↦ p.ofWithMetric.2
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (T% V) ∧
      (∀ p : WithMetric twistedMetric, ‖V p‖ = 1) ∧
      IsAntiTorquedField 𝓘(ℝ, ℝ × ℝ) V f := by
  intro V f
  refine ⟨contMDiff_twField (1, 0), fun p ↦ ?_, (isAntiTorquedField_iff _ _ _).mpr ⟨fun p h0 ↦ ?_,
    fun p u ↦ ?_⟩⟩
  · rw [norm_eq_sqrt_real_inner, twistedMetric_inner_eq]
    change Real.sqrt (1 * 1 + Real.exp (2 * p.ofWithMetric.1 * p.ofWithMetric.2) * (0 * 0)) = 1
    norm_num
  · have h1 : (V p : ℝ × ℝ).1 = 1 := rfl
    rw [h0] at h1
    exact zero_ne_one h1
  · let u₀ : ℝ × ℝ := u
    let y : ℝ := p.ofWithMetric.2
    apply ext_inner_right ℝ; intro w
    let w₀ : ℝ × ℝ := w
    have hkosz := two_inner_leviCivitaConnection_eq_koszul (I := 𝓘(ℝ, ℝ × ℝ))
      (M := WithMetric twistedMetric)
      ((contMDiff_twField u₀ p).mdifferentiableAt (by simp))
      ((contMDiff_twField (1, 0) p).mdifferentiableAt (by simp))
      ((contMDiff_twField w₀ p).mdifferentiableAt (by simp))
    rw [TauCeti.Manifold.koszul_apply] at hkosz
    simp only [mlieBracket_twField, inner_zero_left, sub_zero, add_zero] at hkosz
    have h1 : mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q ↦ inner ℝ (twField (1, 0) q) (twField w₀ q)) p
        (twField u₀ p) = 0 := by
      rw [mvfderiv_inner_twField]; simp
    have h2 : mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q ↦ inner ℝ (twField w₀ q) (twField u₀ q)) p
        (twField (1, 0) p) =
        Real.exp (2 * p.ofWithMetric.1 * p.ofWithMetric.2) * (2 * y) * (w₀.2 * u₀.2) := by
      rw [mvfderiv_inner_twField]; simp [y]
    have h3 : mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q ↦ inner ℝ (twField u₀ q) (twField (1, 0) q)) p
        (twField w₀ p) = 0 := by
      rw [mvfderiv_inner_twField]; simp
    rw [h1, h2, h3, zero_add, sub_zero] at hkosz
    change 2 * inner ℝ (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (WithMetric twistedMetric) V p u) w = _
      at hkosz
    have hrhs : inner ℝ (f p • (u - inner ℝ u (V p) • V p)) w =
        Real.exp (2 * p.ofWithMetric.1 * p.ofWithMetric.2) * y * (w₀.2 * u₀.2) := by
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left]
      have hV1 : (V p : ℝ × ℝ) = (1, 0) := rfl
      have huv : inner ℝ u (V p) = u₀.1 := by
        rw [twistedMetric_inner_eq, hV1]
        change u₀.1 * 1 + Real.exp _ * (u₀.2 * 0) = u₀.1
        ring
      have hvw : inner ℝ (V p) w = w₀.1 := by
        rw [twistedMetric_inner_eq, hV1]
        change 1 * w₀.1 + Real.exp _ * (0 * w₀.2) = w₀.1
        ring
      have huw : inner ℝ u w =
          u₀.1 * w₀.1 + Real.exp (2 * p.ofWithMetric.1 * p.ofWithMetric.2) * (u₀.2 * w₀.2) :=
        twistedMetric_inner_eq p u w
      rw [huv, hvw, huw]
      change y * (u₀.1 * w₀.1 +
        Real.exp (2 * p.ofWithMetric.1 * p.ofWithMetric.2) * (u₀.2 * w₀.2) - u₀.1 * w₀.1) = _
      ring
    linarith

private theorem openWithMetricInclIso
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (W : Opens M) :
    IsLocalRiemannianIsometry I I
      (fun y : WithMetric (contMDiffRiemannianMetricOpen (I := I) (n := ∞) W) ↦
        (y.ofWithMetric : M)) where
  contMDiff := (contMDiff_subtype_val (n := ∞)).comp WithMetric.contMDiff_ofWithMetric
  isInvertible_mfderiv y := by
    refine ⟨tangentSpaceOpenEquiv (I := I) y.ofWithMetric,
      ContinuousLinearMap.ext fun v ↦ ?_⟩
    have h1 : MDifferentiableAt I I (Subtype.val : W → M) y.ofWithMetric :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _
    have h2 : MDifferentiableAt I I
        (WithMetric.ofWithMetric :
          WithMetric (contMDiffRiemannianMetricOpen (I := I) (n := ∞) W) → W) y :=
      (WithMetric.contMDiff_ofWithMetric (k := ∞)).mdifferentiable (by simp) _
    symm
    change mfderiv I I ((Subtype.val : W → M) ∘ WithMetric.ofWithMetric) y v =
      tangentSpaceOpenEquiv (I := I) y.ofWithMetric v
    rw [mfderiv_comp_apply y h1 h2 v, WithMetric.mfderiv_ofWithMetric_apply,
      mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
  inner_mfderiv y v₁ v₂ := by
    have h1 : MDifferentiableAt I I (Subtype.val : W → M) y.ofWithMetric :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _
    have h2 : MDifferentiableAt I I
        (WithMetric.ofWithMetric :
          WithMetric (contMDiffRiemannianMetricOpen (I := I) (n := ∞) W) → W) y :=
      (WithMetric.contMDiff_ofWithMetric (k := ∞)).mdifferentiable (by simp) _
    change inner ℝ (mfderiv I I ((Subtype.val : W → M) ∘ WithMetric.ofWithMetric) y v₁)
        (mfderiv I I ((Subtype.val : W → M) ∘ WithMetric.ofWithMetric) y v₂) =
      inner ℝ v₁ v₂
    rw [mfderiv_comp_apply y h1 h2 v₁, mfderiv_comp_apply y h1 h2 v₂,
      mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      WithMetric.inner_def y v₁ v₂, contMDiffRiemannianMetricOpen_inner,
      tangentSpaceOpenEquiv_apply, tangentSpaceOpenEquiv_apply]
    rfl

private theorem antiTorquedField_scalar_eq_of_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {V : Π x : M, TangentSpace I x} {f₁ f₂ : M → ℝ}
    (hf₁ : IsAntiTorquedField I V f₁) (hf₂ : IsAntiTorquedField I V f₂)
    {q : M} {u : TangentSpace I q} (hu : u ≠ 0) (huV : inner ℝ u (V q) = 0) :
    f₁ q = f₂ q := by
  have h1 := hf₁.leviCivitaConnection_apply q u
  have h2 := hf₂.leviCivitaConnection_apply q u
  rw [huV, zero_smul, sub_zero] at h1 h2
  exact smul_left_injective ℝ hu (h1.symm.trans h2)

private theorem mfderiv_sliceEmb_apply
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    [IsManifold (𝓡 1) ∞ N]
    {J_int : Opens ℝ}
    (gW : ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ (ℝ × EuclideanSpace ℝ (Fin 1))
      (fun p : J_int × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) p))
    (t₀ : J_int) (y₀ : N) (w₀ : TangentSpace (𝓡 1) y₀) :
    mfderiv (𝓡 1) (𝓘(ℝ, ℝ).prod (𝓡 1))
        (fun y : N ↦ ({ ofWithMetric := (t₀, y) } : WithMetric gW)) y₀ w₀ =
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) (t₀, y₀)).symm (0, w₀) := by
  let emb₀ : N → J_int × N := fun y ↦ (t₀, y)
  have hemb₀ : HasMFDerivAt (𝓡 1) (𝓘(ℝ, ℝ).prod (𝓡 1)) emb₀ y₀
      ((0 : TangentSpace (𝓡 1) y₀ →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t₀).prod
        (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 1) y₀))) :=
    (hasMFDerivAt_const (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ)) t₀ y₀).prodMk
      (hasMFDerivAt_id (I := 𝓡 1) y₀)
  have h_to := WithMetric.hasMFDerivAt_toWithMetric (g := gW) (t₀, y₀)
  change mfderiv (𝓡 1) (𝓘(ℝ, ℝ).prod (𝓡 1)) (WithMetric.toWithMetric gW ∘ emb₀) y₀ w₀ = _
  rw [mfderiv_comp_apply y₀ h_to.mdifferentiableAt hemb₀.mdifferentiableAt,
    WithMetric.mfderiv_toWithMetric_apply, hemb₀.mfderiv, tangentSpaceProdEquiv_symm_apply]
  rfl

private theorem tw_no_warped_isometry
    (a b : ℝ) (ha : a < 0) (hb : 0 < b)
    (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    [IsManifold (𝓡 1) ∞ N]
    (gN : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun y : N ↦ TangentSpace (𝓡 1) y))
    (μ : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) → ℝ)
    (hμ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ μ) (hμ_pos : ∀ t, 0 < μ t)
    (W : Opens (WithMetric twistedMetric))
    (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ)
      (WithMetric ((contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞)
        (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ)).warpedProdTangentSpace
        μ hμ_sm (fun t ↦ (hμ_pos t).ne') gN))
      (WithMetric (contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) W)))
    (y₀ : N)
    (hy₀ : (Φ { ofWithMetric := (⟨0, ha, hb⟩, y₀) }).ofWithMetric.1 =
      WithMetric.toWithMetric twistedMetric (0, 0))
    (hq : ∀ q,
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ)
          (Subtype.val ∘ WithMetric.ofWithMetric ∘ Φ) q
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) q.ofWithMetric).symm
            ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.ofWithMetric.1).symm 1, 0)) =
        twField (1, 0) ((Φ q).ofWithMetric.1)) :
    False := by
  let M := WithMetric twistedMetric
  let I_M := 𝓘(ℝ, ℝ × ℝ)
  let p₀ : M := WithMetric.toWithMetric twistedMetric (0, 0)
  let V : Π p : M, TangentSpace I_M p := twField (1, 0)
  let f : M → ℝ := fun p ↦ p.ofWithMetric.2
  obtain ⟨hV_sm, _, hV_AT⟩ := twUnit_isAntiTorqued
  have hf_sm : ContMDiff I_M 𝓘(ℝ) ∞ f :=
    (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff.comp WithMetric.contMDiff_ofWithMetric
  let J_int : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
  let gJ := contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞) J_int
  let hμ_ne := fun t : J_int ↦ (hμ_pos t).ne'
  let gW := gJ.warpedProdTangentSpace μ hμ_sm hμ_ne gN
  let ψ : WithMetric gW → M := Subtype.val ∘ WithMetric.ofWithMetric ∘ Φ
  have hψ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) I_M ∞ ψ :=
    (contMDiff_subtype_val (n := ∞)).comp (WithMetric.contMDiff_ofWithMetric.comp Φ.contMDiff)
  have hψ_iso : IsLocalRiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 1)) I_M ψ :=
    (openWithMetricInclIso W).comp Φ.isLocalRiemannianIsometry
  let V_w := warpedProdOpenIntervalUnitLift gJ gN μ hμ_sm hμ_ne
  have : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 1)) 2 (WithMetric gW) := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I_M 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 1)) 1 (ℝ × EuclideanSpace ℝ (Fin 1))
      (fun q : WithMetric gW ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I_M 1 (ℝ × ℝ) (fun p : M ↦ TangentSpace I_M p) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hVw_eq : ∀ q : WithMetric gW, V_w q =
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) q.ofWithMetric).symm
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.ofWithMetric.1).symm 1, 0) := by
    intro q
    rw [← WithMetric.mfderiv_ofWithMetric_apply (g := gW) q (V_w q)]
    apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) q.ofWithMetric).injective
    rw [tangentSpaceProdEquiv_warpedProdOpenIntervalUnitLift,
      ContinuousLinearEquiv.apply_symm_apply, Prod.mk.injEq]
    refine ⟨?_, rfl⟩
    apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) q.ofWithMetric.1).injective
    rw [tangentSpaceOpenEquiv_openRealUnitField, tangentSpaceOpenEquiv_apply]
    rfl
  have hmp_eq : VectorField.mpullback (𝓘(ℝ, ℝ).prod (𝓡 1)) I_M ψ V = V_w := by
    ext q
    apply hψ_iso.mfderiv_injective q
    rw [hψ_iso.mfderiv_apply_mpullback, hVw_eq q]
    exact (hq q).symm
  have hAT_pull : IsAntiTorquedField (𝓘(ℝ, ℝ).prod (𝓡 1)) V_w (f ∘ ψ) := by
    rw [← hmp_eq]
    exact hV_AT.mpullback hψ_iso fun q ↦ (hV_sm (ψ q)).mdifferentiableAt (by simp)
  have hAT_warp : IsAntiTorquedField (𝓘(ℝ, ℝ).prod (𝓡 1)) V_w
      (fun p ↦ deriv (μ ∘ (extChartAt 𝓘(ℝ, ℝ) p.ofWithMetric.1).symm) p.ofWithMetric.1 /
        μ p.ofWithMetric.1) :=
    (warpedProd_admits_antiTorquedField J_int gN μ hμ_sm hμ_pos).2.2
  have hf_eq : ∀ q : WithMetric gW,
      f (ψ q) = deriv (μ ∘ (extChartAt 𝓘(ℝ, ℝ) q.ofWithMetric.1).symm) q.ofWithMetric.1 /
        μ q.ofWithMetric.1 := by
    intro q
    let w₀ : TangentSpace (𝓡 1) q.ofWithMetric.2 :=
      (tangentSpaceCastModel (𝓡 1) q.ofWithMetric.2).symm (EuclideanSpace.single 0 1)
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      have h1 := congrArg (fun z ↦ (tangentSpaceCastModel (𝓡 1) q.ofWithMetric.2 z) 0) h0
      simp [w₀, EuclideanSpace.single] at h1
    let u_vert : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) q :=
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) q.ofWithMetric).symm (0, w₀)
    have hu_ne : u_vert ≠ 0 := fun h0 ↦ hw₀_ne <| by
      have h1 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1))
          WithMetric.ofWithMetric q u_vert = 0 := by rw [h0, map_zero]
      rw [WithMetric.mfderiv_ofWithMetric_apply] at h1
      have h2 := congrArg
        (fun z ↦ (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) q.ofWithMetric z).2) h1
      rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h2
      exact h2
    have hu_orth : inner ℝ u_vert (V_w q) = 0 := by
      rw [WithMetric.inner_def q u_vert (V_w q),
        WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply,
        hVw_eq q, Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) q.ofWithMetric).apply_symm_apply,
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) q.ofWithMetric).apply_symm_apply]
      simp only [map_zero, zero_apply, mul_zero, add_zero]
    exact antiTorquedField_scalar_eq_of_eq hAT_pull hAT_warp hu_ne hu_orth
  let t₀ : J_int := ⟨0, ha, hb⟩
  let q₀ : WithMetric gW := { ofWithMetric := (t₀, y₀) }
  let w₀ : TangentSpace (𝓡 1) y₀ :=
    (tangentSpaceCastModel (𝓡 1) y₀).symm (EuclideanSpace.single 0 1)
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z ↦ (tangentSpaceCastModel (𝓡 1) y₀ z) 0) h0
    simp [w₀, EuclideanSpace.single] at h1
  let emb : N → WithMetric gW := fun y ↦ { ofWithMetric := (t₀, y) }
  have hemb_sm : ContMDiff (𝓡 1) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ emb :=
    WithMetric.contMDiff_toWithMetric.comp (contMDiff_const.prodMk contMDiff_id)
  have hconst_sl : ∀ y : N, f (ψ (emb y)) =
      deriv (μ ∘ (extChartAt 𝓘(ℝ, ℝ) t₀).symm) t₀ / μ t₀ :=
    fun y ↦ hf_eq (emb y)
  have hmv_zero : mvfderiv (𝓡 1) (f ∘ ψ ∘ emb) y₀ w₀ = 0 := by
    have heq_fn : f ∘ ψ ∘ emb = fun _ : N ↦
        deriv (μ ∘ (extChartAt 𝓘(ℝ, ℝ) t₀).symm) t₀ / μ t₀ := funext hconst_sl
    rw [heq_fn, mvfderiv_const]
    simp
  have hcomp_mv : mvfderiv (𝓡 1) (f ∘ ψ ∘ emb) y₀ w₀ =
      mvfderiv I_M f p₀ (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) I_M ψ q₀
        (mfderiv (𝓡 1) (𝓘(ℝ, ℝ).prod (𝓡 1)) emb y₀ w₀)) := by
    have hψq₀ : ψ q₀ = p₀ := hy₀
    have hd_f : MDifferentiableAt I_M 𝓘(ℝ) f (ψ (emb y₀)) :=
      (hf_sm _).mdifferentiableAt (by simp)
    have hd_ψ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) I_M ψ (emb y₀) :=
      (hψ_sm _).mdifferentiableAt (by simp)
    have hd_emb : MDifferentiableAt (𝓡 1) (𝓘(ℝ, ℝ).prod (𝓡 1)) emb y₀ :=
      (hemb_sm _).mdifferentiableAt (by simp)
    change mvfderiv (𝓡 1) (f ∘ (ψ ∘ emb)) y₀ w₀ = _
    rw [mvfderiv_comp_apply y₀ hd_f (hd_ψ.comp y₀ hd_emb),
      mfderiv_comp_apply y₀ hd_ψ hd_emb]
    change mvfderiv I_M f (ψ q₀) _ = _
    rw [hψq₀]
  let u_vert : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) q₀ :=
    (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) q₀.ofWithMetric).symm (0, w₀)
  have hemb_vel : mfderiv (𝓡 1) (𝓘(ℝ, ℝ).prod (𝓡 1)) emb y₀ w₀ = u_vert :=
    mfderiv_sliceEmb_apply gW t₀ y₀ w₀
  let u_img : TangentSpace I_M p₀ := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) I_M ψ q₀ u_vert
  have hu_img_ne : u_img ≠ 0 := by
    have hu_vert_ne : u_vert ≠ 0 := fun h0 ↦ hw₀_ne <| by
      have h1 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1))
          WithMetric.ofWithMetric q₀ u_vert = 0 := by rw [h0, map_zero]
      rw [WithMetric.mfderiv_ofWithMetric_apply] at h1
      have h2 := congrArg
        (fun z ↦ (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) q₀.ofWithMetric z).2) h1
      rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h2
      exact h2
    intro h0
    apply hu_vert_ne
    apply hψ_iso.mfderiv_injective q₀
    rwa [map_zero]
  have hu_img_orth : inner ℝ u_img (V p₀) = 0 := by
    have hψq₀ : ψ q₀ = p₀ := hy₀
    have hV_img : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) I_M ψ q₀ (V_w q₀) = V (ψ q₀) := by
      rw [hVw_eq q₀]
      exact hq q₀
    have h_inner_at :
        inner ℝ (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) I_M ψ q₀ u_vert)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) I_M ψ q₀ (V_w q₀)) = 0 := by
      rw [hψ_iso.inner_mfderiv, WithMetric.inner_def q₀ u_vert (V_w q₀),
        WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply,
        hVw_eq q₀, Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) q₀.ofWithMetric).apply_symm_apply,
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) q₀.ofWithMetric).apply_symm_apply]
      simp only [map_zero, zero_apply, mul_zero, add_zero]
    rw [hV_img] at h_inner_at
    have h_transport : ∀ (x : M) (_ : ψ q₀ = x),
        inner ℝ (show TangentSpace I_M x from mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) I_M ψ q₀ u_vert)
          (V x) = 0 := by
      rintro _ rfl
      exact h_inner_at
    exact h_transport p₀ hψq₀
  have hu_img_fst : (u_img : ℝ × ℝ).1 = 0 := by
    have h1 := hu_img_orth
    have hV1 : (V p₀ : ℝ × ℝ) = (1, 0) := rfl
    rw [twistedMetric_inner_eq, hV1] at h1
    change (u_img : ℝ × ℝ).1 * 1 + Real.exp _ * ((u_img : ℝ × ℝ).2 * 0) = 0 at h1
    linarith
  have hu_img_snd : (u_img : ℝ × ℝ).2 ≠ 0 := by
    intro h2
    apply hu_img_ne
    exact Prod.ext hu_img_fst h2
  have hmv_u : mvfderiv I_M f p₀ u_img = (u_img : ℝ × ℝ).2 := by
    rw [show f = twYL ∘ WithMetric.ofWithMetric from rfl,
      WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply]
    change mvfderiv I_M (twYL : ℝ × ℝ → ℝ) p₀.ofWithMetric u_img = _
    rw [mvfderiv_eq_fderiv, twYL.hasFDerivAt.fderiv]
    rfl
  rw [hemb_vel] at hcomp_mv
  have hcontra : (u_img : ℝ × ℝ).2 = 0 := hmv_u.symm.trans (hcomp_mv.symm.trans hmv_zero)
  exact hu_img_snd hcontra

/-- **Counterexample for the unit-norm case of Theorem 3.1**:
On $M = \mathbb{R}^2$ endowed with the smooth twisted-product metric $ds^2 + e^{2sy}\,dy^2$,
the horizontal unit vector field $V = \partial_s$ is a smooth unit anti-torqued vector field
with smooth conformal scalar $f(s, y) = y$, yet no local warped-product isometry
$\Phi : J \times_\mu N \xrightarrow{\sim} W$ around $(0, 0)$ can map $\partial_t$ to $V$
(since $df(\partial_y) = 1 \neq 0$ while $\partial_y \perp V$). -/
theorem counterexample_thm_3_1_unit_antiTorqued :
    let M := WithMetric twistedMetric
    let I_M := 𝓘(ℝ, ℝ × ℝ)
    let p₀ : M := WithMetric.toWithMetric twistedMetric (0, 0)
    let V : Π p : M, TangentSpace I_M p := twField (1, 0)
    let f : M → ℝ := fun p ↦ p.ofWithMetric.2
    ContMDiff I_M I_M.tangent ∞ (T% V) ∧
      ContMDiff I_M 𝓘(ℝ) ∞ f ∧
      (∀ p : M, ‖V p‖ = 1) ∧
      IsAntiTorquedField I_M V f ∧
      ¬ ∃ (a b : ℝ) (ha : a < 0) (hb : 0 < b)
        (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) N)
        (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 1) ∞ N)
        (gN : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
          (fun y : N ↦ TangentSpace (𝓡 1) y))
        (μ : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) → ℝ)
        (hμ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ μ) (hμ_pos : ∀ t, 0 < μ t) (W : Opens M)
        (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 1)) I_M
          (WithMetric ((contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞)
            (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ)).warpedProdTangentSpace
            μ hμ_sm (fun t ↦ (hμ_pos t).ne') gN))
          (WithMetric (contMDiffRiemannianMetricOpen (I := I_M) (n := ∞) W))),
        p₀ ∈ W ∧
        (∃ y₀ : N, (Φ { ofWithMetric := (⟨0, ha, hb⟩, y₀) }).ofWithMetric.1 = p₀) ∧
        ∀ q,
          mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) I_M (Subtype.val ∘ WithMetric.ofWithMetric ∘ Φ) q
            ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) q.ofWithMetric).symm
              ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.ofWithMetric.1).symm 1, 0)) =
            V ((Φ q).ofWithMetric.1) := by
  intro M I_M p₀ V f
  obtain ⟨hV_sm, hV_unit, hV_AT⟩ := twUnit_isAntiTorqued
  have hf_sm : ContMDiff I_M 𝓘(ℝ) ∞ f :=
    (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff.comp WithMetric.contMDiff_ofWithMetric
  refine ⟨hV_sm, hf_sm, hV_unit, hV_AT, ?_⟩
  rintro ⟨a, b, ha, hb, N, hTN, hCN, hT2N, hConnN, hManN, gN, μ, hμ_sm, hμ_pos, W, Φ,
    _, ⟨y₀, hy₀⟩, hq⟩
  exact tw_no_warped_isometry a b ha hb N gN μ hμ_sm hμ_pos W Φ y₀ hy₀ hq

end Theorem31Counterexample

end Papers.arxiv_2404_16788

end
