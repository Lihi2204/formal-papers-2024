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

/-!
# Errata Counterexamples for `arXiv:2404.16788v1`

Formal Lean counterexamples on genuine Riemannian carriers documenting the two source discrepancies
recorded in `README.md#formalization-notes` for Muhittin Evren Aydin, Adela Mihai, and Cihan
Özgür, *"Rectifying submanifolds of Riemannian manifolds with anti-torqued axis"*
(`arXiv:2404.16788v1`).

## Main declarations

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

end Papers.arxiv_2404_16788

end
