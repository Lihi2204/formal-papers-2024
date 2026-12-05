module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Vector Calculus Compatibility Helpers on `Vec3`

Local compatibility definitions and identities (`crossProduct3D`, linearity of `vecCurl`,
irrotationality of gradients, mixed space-time derivative symmetry, Lamb vector identity, and the
divergence-free vector Laplacian identity) replacing removed `PaperLib` modules.
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open ContinuousLinearMap EuclideanSpace InnerProductSpace
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

/-- Classical 3D cross product `a × b` on `Vec3 = EuclideanSpace ℝ (Fin 3)`. -/
def crossProduct3D (a b : Vec3) : Vec3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

@[simp] theorem crossProduct3D_apply_zero (a b : Vec3) :
    crossProduct3D a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

@[simp] theorem crossProduct3D_apply_one (a b : Vec3) :
    crossProduct3D a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

@[simp] theorem crossProduct3D_apply_two (a b : Vec3) :
    crossProduct3D a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

@[simp] theorem crossProduct3D_zero_right (a : Vec3) :
    crossProduct3D a 0 = 0 := by
  ext i
  fin_cases i <;> simp [crossProduct3D]

private lemma fderiv_const_mul_uncond (c : ℝ) (f : Vec3 → ℝ) (x : Vec3) :
    fderiv ℝ (fun y ↦ c * f y) x = c • fderiv ℝ f x := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, zero_smul]
    exact (hasFDerivAt_const (0 : ℝ) x).fderiv
  · by_cases hf : DifferentiableAt ℝ f x
    · exact fderiv_const_smul hf c
    · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := by
        intro h
        apply hf
        have h' := h.const_mul c⁻¹
        have heq : (fun y ↦ c⁻¹ * (c * f y)) = f :=
          funext fun y ↦ inv_mul_cancel_left₀ hc (f y)
        rwa [heq] at h'
      rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcf,
        smul_zero]

/-- Additivity of `vecCurl` at a point of differentiability. -/
theorem vecCurl_add {u v : Vec3 → Vec3} {x : Vec3}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    vecCurl (u + v) x = vecCurl u x + vecCurl v x := by
  ext m
  have hu' : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u y k) x := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x hu
  have hv' : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ v y k) x := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x hv
  have hadd : ∀ k : Fin 3,
      (fun y ↦ (u + v) y k) = (fun y ↦ u y k) + (fun y ↦ v y k) := fun _ ↦ rfl
  simp only [vecCurl_apply, PiLp.add_apply, hadd,
    fderiv_add (hu' _) (hv' _), add_apply]
  ring

/-- Subtractivity of `vecCurl` at a point of differentiability. -/
theorem vecCurl_sub {u v : Vec3 → Vec3} {x : Vec3}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    vecCurl (u - v) x = vecCurl u x - vecCurl v x := by
  ext m
  have hu' : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u y k) x := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x hu
  have hv' : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ v y k) x := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x hv
  have hsub : ∀ k : Fin 3,
      (fun y ↦ (u - v) y k) = (fun y ↦ u y k) - (fun y ↦ v y k) := fun _ ↦ rfl
  simp only [vecCurl_apply, PiLp.sub_apply, hsub,
    fderiv_sub (hu' _) (hv' _), sub_apply]
  ring

/-- Scalar homogeneity of `vecCurl`. -/
theorem vecCurl_smul (c : ℝ) (u : Vec3 → Vec3) (x : Vec3) :
    vecCurl (c • u) x = c • vecCurl u x := by
  ext m
  have hsmul : ∀ k : Fin 3, (fun y ↦ (c • u) y k) = fun y ↦ c * u y k := fun _ ↦ rfl
  simp only [vecCurl_apply, PiLp.smul_apply, hsmul, fderiv_const_mul_uncond,
    smul_apply, smul_eq_mul]
  ring

private lemma gradient_coord_eq_fderiv (f : Vec3 → ℝ) (y : Vec3) (j : Fin 3) :
    ∇ f y j = fderiv ℝ f y (single j 1) := by
  have h1 : ⟪∇ f y, single j 1⟫_ℝ = fderiv ℝ f y (single j 1) := by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← h1, PiLp.inner_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The curl of a $C^2$ gradient vanishes identically: `∇ × (∇ f) = 0`. -/
theorem vecCurl_gradient_eq_zero {f : Vec3 → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec3) :
    vecCurl (∇ f) x = 0 := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hsymm := hf.contDiffAt.isSymmSndFDerivAt (x := x)
    (by norm_num : minSmoothness ℝ 2 ≤ 2)
  ext m
  simp only [vecCurl_apply, PiLp.zero_apply]
  have hcoord : ∀ j : Fin 3,
      (fun y ↦ ∇ f y j) = fun y ↦ fderiv ℝ f y (single j 1) :=
    fun j ↦ funext fun y ↦ gradient_coord_eq_fderiv f y j
  rw [hcoord, hcoord, fderiv_clm_apply hfd_diff (differentiableAt_const _),
    fderiv_clm_apply hfd_diff (differentiableAt_const _)]
  simp only [ContinuousLinearMap.flip_apply, fderiv_const_apply, ContinuousLinearMap.comp_zero,
    zero_add]
  rw [hsymm.eq]
  exact sub_self _

/-- Commutation of time derivative and spatial gradient for a $C^2$ space-time scalar field. -/
theorem deriv_gradient_eq_gradient_deriv {f : Vec3 → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (x : Vec3) (t : ℝ) :
    deriv (fun s ↦ ∇ (fun y ↦ f y s) x) t = ∇ (fun y ↦ deriv (f y) t) x := by
  let F : Vec3 × ℝ → ℝ := Function.uncurry f
  have hF1 : ContDiff ℝ 1 (fderiv ℝ F) := hf.fderiv_right (m := 1) (by norm_num)
  have hF1_diff : DifferentiableAt ℝ (fderiv ℝ F) (x, t) :=
    hF1.differentiable one_ne_zero (x, t)
  have hsymm := hf.contDiffAt.isSymmSndFDerivAt (x := (x, t))
    (by norm_num : minSmoothness ℝ 2 ≤ 2)
  have hf_space : ∀ s (v : Vec3), fderiv ℝ (fun y ↦ f y s) x v = fderiv ℝ F (x, s) (v, 0) := by
    intro s v
    have hcomp : HasFDerivAt (fun y : Vec3 ↦ (y, s)) (inl ℝ Vec3 ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
    have hfun : (F ∘ fun y : Vec3 ↦ (y, s)) = fun y ↦ f y s := rfl
    rw [← hfun]
    exact congr_arg (fun L : Vec3 →L[ℝ] ℝ ↦ L v)
      (((hf.differentiable (by norm_num) (x, s)).hasFDerivAt.comp x hcomp).fderiv)
  have hf_time : ∀ y, deriv (f y) t = fderiv ℝ F (y, t) (0, 1) := by
    intro y
    have hcurve : HasDerivAt (fun s : ℝ ↦ (y, s)) ((0 : Vec3), (1 : ℝ)) t :=
      (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
    have hfun : (F ∘ fun s : ℝ ↦ (y, s)) = f y := rfl
    rw [← hfun]
    exact ((hf.differentiable (by norm_num) (y, t)).hasFDerivAt.comp_hasDerivAt t hcurve).deriv
  have hgrad_diff_t : DifferentiableAt ℝ (fun s ↦ ∇ (fun y ↦ f y s) x) t := by
    have hf_fst : (fun s ↦ fderiv ℝ (fun y ↦ f y s) x) =
        fun s ↦ (fderiv ℝ F (x, s)).comp (inl ℝ Vec3 ℝ) := by
      ext s v
      exact hf_space s v
    let compInl : (Vec3 × ℝ →L[ℝ] ℝ) →L[ℝ] (Vec3 →L[ℝ] ℝ) :=
      (compL ℝ Vec3 (Vec3 × ℝ) ℝ).flip (inl ℝ Vec3 ℝ)
    have hd : DifferentiableAt ℝ (fun s ↦ fderiv ℝ (fun y ↦ f y s) x) t := by
      rw [hf_fst]
      exact compInl.differentiableAt.comp t
        ((hF1.differentiable one_ne_zero (x, t)).comp t
          ((differentiableAt_const x).prodMk differentiableAt_id))
    exact ((toDual ℝ Vec3).symm.toLinearIsometry.toContinuousLinearMap.differentiableAt).comp t hd
  apply ext_inner_right ℝ
  intro v
  have hLHS : ⟪deriv (fun s ↦ ∇ (fun y ↦ f y s) x) t, v⟫_ℝ =
      fderiv ℝ (fderiv ℝ F) (x, t) ((0 : Vec3), (1 : ℝ)) (v, (0 : ℝ)) := by
    have hL1 : HasDerivAt (fun s ↦ ⟪∇ (fun y ↦ f y s) x, v⟫_ℝ)
        ⟪deriv (fun s ↦ ∇ (fun y ↦ f y s) x) t, v⟫_ℝ t := by
      have h := ((toDual ℝ Vec3 v).hasFDerivAt.comp_hasDerivAt t hgrad_diff_t.hasDerivAt)
      simpa only [Function.comp_def, toDual_apply_apply, real_inner_comm] using h
    have hL2 : HasDerivAt (fun s ↦ ⟪∇ (fun y ↦ f y s) x, v⟫_ℝ)
        (fderiv ℝ (fderiv ℝ F) (x, t) ((0 : Vec3), (1 : ℝ)) (v, (0 : ℝ))) t := by
      have hfun : (fun s ↦ ⟪∇ (fun y ↦ f y s) x, v⟫_ℝ) =
          fun s ↦ fderiv ℝ F (x, s) (v, (0 : ℝ)) := by
        ext s
        rw [← hf_space s v]
        simp [gradient, InnerProductSpace.toDual_symm_apply]
      rw [hfun]
      have hcurve : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : Vec3), (1 : ℝ)) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      have heval : HasFDerivAt (fun p : Vec3 × ℝ ↦ fderiv ℝ F p (v, (0 : ℝ)))
          ((ContinuousLinearMap.apply ℝ ℝ (v, (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ F) (x, t)))
          (x, t) :=
        (ContinuousLinearMap.apply ℝ ℝ (v, (0 : ℝ))).hasFDerivAt.comp (x, t)
          hF1_diff.hasFDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply] using heval.comp_hasDerivAt t hcurve
    exact hL1.unique hL2
  have hRHS : ⟪∇ (fun y ↦ deriv (f y) t) x, v⟫_ℝ =
      fderiv ℝ (fderiv ℝ F) (x, t) (v, (0 : ℝ)) ((0 : Vec3), (1 : ℝ)) := by
    have hR1 : ⟪∇ (fun y ↦ deriv (f y) t) x, v⟫_ℝ = fderiv ℝ (fun y ↦ deriv (f y) t) x v := by
      simp [gradient, InnerProductSpace.toDual_symm_apply]
    rw [hR1]
    have hfun : (fun y ↦ deriv (f y) t) = fun y ↦ fderiv ℝ F (y, t) ((0 : Vec3), (1 : ℝ)) :=
      funext hf_time
    rw [hfun]
    have harg : HasFDerivAt (fun y : Vec3 ↦ (y, t)) (inl ℝ Vec3 ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have heval : HasFDerivAt (fun p : Vec3 × ℝ ↦ fderiv ℝ F p ((0 : Vec3), (1 : ℝ)))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : Vec3), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ F) (x, t)))
        (x, t) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : Vec3), (1 : ℝ))).hasFDerivAt.comp (x, t)
        hF1_diff.hasFDerivAt
    have hcomp := heval.comp x harg
    have := congr_arg (fun L : Vec3 →L[ℝ] ℝ ↦ L v) hcomp.fderiv
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, inl_apply] using this
  rw [hLHS, hRHS, hsymm.eq]

/-- Lamb vector identity at a point of differentiability:
`(v · ∇) v = (1/2) ∇ ‖v‖² - v × (∇ × v)`. -/
theorem spatialConvection_self_eq_half_gradient_norm_sq_sub_cross_of_differentiableAt
    {v : Vec3 → Vec3} {x : Vec3} (hv : DifferentiableAt ℝ v x) :
    spatialConvection v v x =
      (1 / 2 : ℝ) • ∇ (fun y ↦ ‖v y‖ ^ 2) x - crossProduct3D (v x) (vecCurl v x) := by
  have hv' : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ v y k) x := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x hv
  have hnorm_fd : fderiv ℝ (fun y ↦ ‖v y‖ ^ 2) x =
      ∑ j : Fin 3, (2 * v x j) • fderiv ℝ (fun y ↦ v y j) x := by
    have hnorm_eq : (fun y ↦ ‖v y‖ ^ 2) = fun y ↦ ∑ j : Fin 3, (v y j) ^ 2 := by
      ext y
      rw [PiLp.norm_sq_eq_of_L2]
      simp [sq]
    have hsum : HasFDerivAt (fun y ↦ ∑ j : Fin 3, (v y j) ^ 2)
        (∑ j : Fin 3, (2 * v x j) • fderiv ℝ (fun y ↦ v y j) x) x := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hpow := (hv' j).hasFDerivAt.pow 2
      simpa [two_smul, add_smul, mul_smul] using hpow
    rw [hnorm_eq]
    exact hsum.fderiv
  ext i
  rw [spatialConvection_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    gradient_coord_eq_fderiv, hnorm_fd, sum_apply, PiLp.inner_apply,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, gradient_coord_eq_fderiv,
    smul_apply, smul_eq_mul]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      crossProduct3D_apply_zero, crossProduct3D_apply_one, crossProduct3D_apply_two,
      vecCurl_apply, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two] <;>
    ring

/-- Divergence-free vector Laplacian identity: for a $C^2$ divergence-free vector field `B`,
`Δ B = -∇ × (∇ × B)`. -/
theorem laplacian_eq_neg_vecCurl_vecCurl {B : Vec3 → Vec3}
    (hB : ContDiff ℝ 2 B) (hdivB : ∀ y, spatialDiv B y = 0) (x : Vec3) :
    Δ B x = -vecCurl (vecCurl B) x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he : ∀ j : Fin 3, e j = single j 1 := fun j ↦ by
    ext k
    simp [e, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hB1 : ContDiff ℝ 1 (fderiv ℝ B) := hB.fderiv_right (m := 1) (by norm_num)
  have hB1_diff : DifferentiableAt ℝ (fderiv ℝ B) x := hB1.differentiable one_ne_zero x
  have hBk : ∀ k : Fin 3, ContDiff ℝ 2 (fun y ↦ B y k) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hB
  have hBk_diff : ∀ k : Fin 3, DifferentiableAt ℝ (fderiv ℝ (fun y ↦ B y k)) x := fun k ↦
    ((hBk k).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hBk_symm : ∀ (k a b : Fin 3),
      fderiv ℝ (fderiv ℝ (fun y ↦ B y k)) x (single a 1) (single b 1) =
        fderiv ℝ (fderiv ℝ (fun y ↦ B y k)) x (single b 1) (single a 1) := fun k a b ↦
    ((hBk k).contDiffAt.isSymmSndFDerivAt (x := x) (by norm_num : minSmoothness ℝ 2 ≤ 2)).eq _ _
  have hpart_diff : ∀ (k a : Fin 3),
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ B z k) y (single a 1)) x := fun k a ↦
    (hBk_diff k).clm_apply (differentiableAt_const _)
  have hpart_fd : ∀ (k a b : Fin 3),
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ B z k) y (single a 1)) x (single b 1) =
        fderiv ℝ (fderiv ℝ (fun z ↦ B z k)) x (single b 1) (single a 1) := by
    intro k a b
    rw [fderiv_clm_apply (hBk_diff k) (differentiableAt_const _)]
    simp
  have hdiv_deriv : ∀ m : Fin 3,
      ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (fun z ↦ B z j)) x (single m 1) (single j 1) = 0 := by
    intro m
    have h0 : fderiv ℝ (fun y ↦ spatialDiv B y) x (single m 1) = 0 := by
      have hzero : (fun y ↦ spatialDiv B y) = fun _ ↦ (0 : ℝ) := funext hdivB
      rw [hzero, (hasFDerivAt_const (0 : ℝ) x).fderiv]
      simp
    have hsum : HasFDerivAt (fun y ↦ spatialDiv B y)
        (∑ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ B z j) y (single j 1)) x) x :=
      HasFDerivAt.fun_sum fun j _ ↦ (hpart_diff j j).hasFDerivAt
    rw [hsum.fderiv, sum_apply] at h0
    simpa only [hpart_fd] using h0
  have hlap_coord : ∀ m : Fin 3,
      Δ B x m =
        ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (fun z ↦ B z m)) x (single j 1) (single j 1) := by
    intro m
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hB1_diff]
    have hproj : (EuclideanSpace.proj (𝕜 := ℝ) m)
        (∑ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ B y (e j)) x (e j)) =
        ∑ j : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) m)
          (fderiv ℝ (fun y ↦ fderiv ℝ B y (e j)) x (e j)) :=
      map_sum _ _ _
    have h0 : ∀ v : Vec3, v.ofLp m = (EuclideanSpace.proj (𝕜 := ℝ) m) v := fun _ ↦ rfl
    rw [h0, hproj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [he j]
    have hinner : (fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) m) (fderiv ℝ B y (single j 1))) =
        fun y ↦ fderiv ℝ (fun z ↦ B z m) y (single j 1) := by
      ext y
      have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp y
        ((hB.differentiable (by norm_num) y).hasFDerivAt)
      exact (congr_arg (fun L : Vec3 →L[ℝ] ℝ ↦ L (single j 1)) hcomp.fderiv).symm
    have houter := (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp x
      ((hB1_diff.clm_apply (differentiableAt_const (single j 1))).hasFDerivAt)
    have houter_eq := congr_arg (fun L : Vec3 →L[ℝ] ℝ ↦ L (single j 1)) houter.fderiv
    rw [← ContinuousLinearMap.comp_apply, ← houter_eq]
    have hfun : ((EuclideanSpace.proj (𝕜 := ℝ) m) ∘ fun y ↦ fderiv ℝ B y (single j 1)) =
        fun y ↦ fderiv ℝ (fun z ↦ B z m) y (single j 1) := hinner
    rw [hfun, hpart_fd]
  have hcurl_coord : ∀ (k a : Fin 3),
      fderiv ℝ (fun y ↦ vecCurl B y k) x (single a 1) =
        fderiv ℝ (fderiv ℝ (fun z ↦ B z (curlIndexPair k).2)) x
          (single a 1) (single (curlIndexPair k).1 1) -
        fderiv ℝ (fderiv ℝ (fun z ↦ B z (curlIndexPair k).1)) x
          (single a 1) (single (curlIndexPair k).2 1) := by
    intro k a
    have hfun : (fun y ↦ vecCurl B y k) =
        (fun y ↦ fderiv ℝ (fun z ↦ B z (curlIndexPair k).2) y (single (curlIndexPair k).1 1)) -
        (fun y ↦ fderiv ℝ (fun z ↦ B z (curlIndexPair k).1) y (single (curlIndexPair k).2 1)) :=
      funext fun y ↦ vecCurl_apply _ _ k
    rw [hfun, fderiv_sub (hpart_diff _ _) (hpart_diff _ _), sub_apply,
      hpart_fd, hpart_fd]
  ext m
  rw [hlap_coord m, PiLp.neg_apply, vecCurl_apply, hcurl_coord, hcurl_coord, Fin.sum_univ_three]
  have hdiv_m := hdiv_deriv m
  rw [Fin.sum_univ_three] at hdiv_m
  fin_cases m
  · simp only [Fin.zero_eta, Fin.isValue, curlIndexPair_zero, curlIndexPair_one,
      curlIndexPair_two] at hdiv_m ⊢
    linarith [hdiv_m, hBk_symm 1 0 1, hBk_symm 2 0 2]
  · simp only [Fin.mk_one, Fin.isValue, curlIndexPair_zero, curlIndexPair_one,
      curlIndexPair_two] at hdiv_m ⊢
    linarith [hdiv_m, hBk_symm 0 1 0, hBk_symm 2 1 2]
  · simp only [Fin.reduceFinMk, Fin.isValue, curlIndexPair_zero, curlIndexPair_one,
      curlIndexPair_two] at hdiv_m ⊢
    linarith [hdiv_m, hBk_symm 0 2 0, hBk_symm 1 2 1]

end IncompressibleNavierStokes
