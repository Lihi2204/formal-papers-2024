module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thalia D. Jeffres, Leonardo Solanilla,
   "Gauss Curvature Flow on Surfaces of Revolution -- The Noncompact Case", arXiv:2401.02768v1,
   https://arxiv.org/abs/2401.02768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02768.AsymptoticDecay
public import Papers.arxiv_2401_02768.UniformSchauder

import PaperLib.Analysis.NonlinearParabolicRegularity.HigherOrderSchauder
import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearBarrier
import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearInterior
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Time-Uniform Interior Schauder Estimates for Problem Two

Formalizes the `T`-independent time-`1/2`-Hölder and interior `C^{2,α}` Schauder bootstrap for
Theorem Two of Jeffres & Solanilla (`arXiv:2401.02768`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. `finiteInterval_time_halfHolder_of_grad_bound`: `T`- and `R`-independent `C^{1, 1/2}` time
   oscillation estimate `|u(x₀, t₁) - u(x₀, t₀)| ≤ C_half √(t₁ - t₀)` from a uniform gradient
   bound `|u_x| ≤ B₁` and lower bound `0 < m ≤ u ≤ M` via parabolic barrier comparison.
2. `interior_c2alpha_bound_of_grad_bound`: `T`- and `R`-independent interior `C^{2,α}` bounds on
   `[x₀ - 1/8, x₀ + 1/8] × [t₀ - 1/64, t₀]` for arbitrary `α ∈ (0, 1)`, combining
   `TauCeti.PDE.quasilinear_interior_grad_holder`, `TauCeti.PDE.linear_schauder_interior_radii`,
   and `holderBound_val_grad_of_c21_box`.
3. `timeIndependent_global_c2alpha_patch`: `T`-independent patching corollary over
   `[-R₀', R₀'] × [1, T]` when `R₀' + 2 ≤ R` and `1 ≤ T`.

## Source correspondence

* Section 6 (`main.tex` L465–474): `T`-independent `C^{2,α}` bootstrap from the global gradient
  bound of Theorem Two using interior Krylov–Safonov (`Theorem 12.10` of Lieberman [18]) and
  linear Schauder theory.
-/

public section

namespace Papers.arxiv_2401_02768

noncomputable section

open Filter Function Metric Set Topology
open TauCeti (ParabolicSpaceTime)
open TauCeti.PDE (HolderBoundOn IsUniformlyParabolicMatrix hessianMatrix
  isUniformlyParabolicMatrix_smul_one linear_schauder_interior_radii parCyl parabolicDist
  quasilinear_interior_grad_holder)
open scoped ContDiff NNReal

/-! ### 1. Calculus, PDE Extension, and 1D Euclidean Helpers -/

private lemma hasDerivAt_slice_x {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t)) :
    HasDerivAt (fun y ↦ u y t) (fderiv ℝ (Function.uncurry u) (x, t) (1, 0)) x := by
  simpa [Function.comp_def] using
    hu.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))

private lemma hasDerivAt_slice_t {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t)) :
    HasDerivAt (u x) (fderiv ℝ (Function.uncurry u) (x, t) (0, 1)) t := by
  simpa [Function.comp_def] using
    hu.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

private lemma slice_x_contDiff {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (x, t) := by
  refine ((hu.fderiv_right (m := 2) (by norm_num)).clm_apply
    (contDiffAt_const (c := ((1 : ℝ), (0 : ℝ))))).congr_of_eventuallyEq ?_
  filter_upwards [hu.eventually (by simp)] with p hp
  exact (hasDerivAt_slice_x (hp.differentiableAt (by norm_num))).deriv

private lemma slice_t_contDiff {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (x, t) := by
  refine ((hu.fderiv_right (m := 2) (by norm_num)).clm_apply
    (contDiffAt_const (c := ((0 : ℝ), (1 : ℝ))))).congr_of_eventuallyEq ?_
  filter_upwards [hu.eventually (by simp)] with p hp
  exact (hasDerivAt_slice_t (hp.differentiableAt (by norm_num))).deriv

private lemma slice_xx_contDiff {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1) (x, t) := by
  have hfd2 : ContDiffAt ℝ 1
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (Function.uncurry u)) p (1, 0) (1, 0)) (x, t) :=
    (((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  refine hfd2.congr_of_eventuallyEq ?_
  filter_upwards [hu.eventually (by simp)] with ⟨x', t'⟩ hp
  have hev_x : (fun y : ℝ ↦ deriv (fun z ↦ u z t') y) =ᶠ[𝓝 x']
      fun y : ℝ ↦ fderiv ℝ (Function.uncurry u) (y, t') (1, 0) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hp.eventually (by simp))] with y hy
    exact (hasDerivAt_slice_x (hy.differentiableAt (by norm_num))).deriv
  have hd_fd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) (x', t') :=
    (hp.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hd_app := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
    (x', t') hd_fd.hasFDerivAt).comp_hasDerivAt x'
    ((hasDerivAt_id x').prodMk (hasDerivAt_const x' t'))
  rw [hev_x.deriv_eq]; exact hd_app.deriv

private lemma gcf_pde_extend_Ioc {R T : ℝ} (hR : 0 < R) (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hu_pos : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, 0 < u x t)
    (hpde : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      -deriv (u x) t + gcfDiffusivity u x t * deriv (deriv (fun y ↦ u y t)) x = 0) :
    ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioc 0 T,
      -deriv (u x) t + gcfDiffusivity u x t * deriv (deriv (fun y ↦ u y t)) x = 0 := by
  intro x hx t ht
  have hcd := hu_cd (x, t) ⟨Set.Ioo_subset_Icc_self hx, ht.1.le, ht.2⟩
  have hF_cont : ContinuousAt (fun p : ℝ × ℝ ↦
      -deriv (u p.1) p.2 + gcfDiffusivity u p.1 p.2 * deriv (deriv (fun y ↦ u y p.2)) p.1)
      (x, t) := by
    have hden_pos : 0 < u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ) :=
      mul_pos (hu_pos x (Set.Ioo_subset_Icc_self hx) t ⟨ht.1.le, ht.2⟩)
        (Real.rpow_pos_of_pos (by positivity) _)
    have hden_c : ContinuousAt
        (fun p : ℝ × ℝ ↦ u p.1 p.2 * (1 + deriv (fun y ↦ u y p.2) p.1 ^ 2) ^ (3 / 2 : ℝ))
        (x, t) :=
      hcd.continuousAt.mul (ContinuousAt.rpow
        (continuousAt_const.add ((slice_x_contDiff hcd).continuousAt.pow 2))
        continuousAt_const (Or.inl (by positivity)))
    have hgcf_c : ContinuousAt (fun p : ℝ × ℝ ↦ gcfDiffusivity u p.1 p.2) (x, t) := by
      simp_rw [gcfDiffusivity_apply]; exact continuousAt_const.div hden_c hden_pos.ne'
    exact (slice_t_contDiff hcd).continuousAt.neg.add
      (hgcf_c.mul (slice_xx_contDiff hcd).continuousAt)
  have hne : (𝓝[Set.Ioo (-R) R ×ˢ Set.Ioo 0 T] (x, t)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_prod_eq,
      closure_Ioo (by linarith : (-R : ℝ) ≠ R), closure_Ioo hT.ne]
    exact ⟨Set.Ioo_subset_Icc_self hx, ht.1.le, ht.2⟩
  exact tendsto_nhds_unique (hF_cont.continuousWithinAt (s := Set.Ioo (-R) R ×ˢ Set.Ioo 0 T))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
      fun p (hp : p ∈ Set.Ioo (-R) R ×ˢ Set.Ioo 0 T) ↦ (hpde p.1 hp.1 p.2 hp.2).symm))

private lemma euclFin1_norm_eq_abs (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ = |y 0| := by
  have heq : y = realToEuclFin1 (y 0) := by ext i; fin_cases i; simp
  conv_lhs => rw [heq, realToEuclFin1.norm_map, Real.norm_eq_abs]

private lemma parabolicDist_fin1_eq_dist_ofCoords (z₁ z₂ : EuclideanSpace ℝ (Fin 1) × ℝ) :
    parabolicDist z₁ z₂ =
      dist (ParabolicSpaceTime.ofCoords (z₁.1 0) z₁.2)
        (ParabolicSpaceTime.ofCoords (z₂.1 0) z₂.2) := by
  rw [TauCeti.PDE.parabolicDist_def, ParabolicSpaceTime.dist_ofCoords, Real.dist_eq,
    euclFin1_norm_eq_abs (z₁.1 - z₂.1)]; rfl

private lemma deriv_shift_add {g : ℝ → ℝ} {a x : ℝ} (hg : DifferentiableAt ℝ g (a + x)) :
    deriv (fun z ↦ g (a + z)) x = deriv g (a + x) := by
  have h := hg.hasDerivAt.comp x (by simpa using (hasDerivAt_id' x).const_add a)
  rw [mul_one] at h
  exact h.deriv

private lemma deriv2_shift_add {g : ℝ → ℝ} {a x : ℝ} (hg : ContDiffAt ℝ 2 g (a + x)) :
    deriv (deriv (fun z ↦ g (a + z))) x = deriv (deriv g) (a + x) := by
  have hev : deriv (fun z ↦ g (a + z)) =ᶠ[𝓝 x] fun z ↦ deriv g (a + z) := by
    filter_upwards
      [(continuousAt_const.add continuousAt_id).eventually (hg.eventually (by decide))]
      with z hz
    exact deriv_shift_add (hz.differentiableAt (by decide))
  rw [hev.deriv_eq]
  have hev_dg : deriv g =ᶠ[𝓝 (a + x)] fun r ↦ fderiv ℝ g r 1 := by
    filter_upwards [hg.eventually (by decide)] with r hr
    simp [fderiv_eq_smul_deriv]
  have hdg_d : DifferentiableAt ℝ (deriv g) (a + x) :=
    (((hg.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero).congr_of_eventuallyEq hev_dg.symm
  exact deriv_shift_add hdg_d

private lemma shifted_slice_fderiv_x {u : ℝ → ℝ → ℝ} {x₀ t₀ : ℝ}
    {y : EuclideanSpace ℝ (Fin 1)} {s : ℝ}
    (hu : DifferentiableAt ℝ (fun x ↦ u x (t₀ + s)) (x₀ + y 0)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ u (x₀ + z 0) (t₀ + s)) y =
      deriv (fun x ↦ u x (t₀ + s)) (x₀ + y 0) •
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
  let P₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hfn : (fun z : EuclideanSpace ℝ (Fin 1) ↦ u (x₀ + z 0) (t₀ + s)) =
      (fun x ↦ u x (t₀ + s)) ∘ (fun z ↦ x₀ + P₀ z) := by
    ext z; simp [P₀]
  rw [hfn, (hu.hasDerivAt.hasFDerivAt.comp y (P₀.hasFDerivAt.const_add x₀)).fderiv]
  ext w
  simp [P₀, smul_eq_mul, mul_comm]

private lemma shifted_slice_gradient_eq {u : ℝ → ℝ → ℝ} {x₀ t₀ : ℝ}
    {y : EuclideanSpace ℝ (Fin 1)} {s : ℝ}
    (hu : DifferentiableAt ℝ (fun x ↦ u x (t₀ + s)) (x₀ + y 0)) :
    gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ u (x₀ + z 0) (t₀ + s)) y 0 =
      deriv (fun x ↦ u x (t₀ + s)) (x₀ + y 0) := by
  rw [TauCeti.PDE.qb_grad_apply_eq_fderiv, shifted_slice_fderiv_x hu]; simp

private lemma shifted_slice_hessian_eq {u : ℝ → ℝ → ℝ} {x₀ t₀ : ℝ}
    {y : EuclideanSpace ℝ (Fin 1)} {s : ℝ}
    (hu : ContDiffAt ℝ 2 (fun x ↦ u x (t₀ + s)) (x₀ + y 0)) :
    fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ u (x₀ + z 0) (t₀ + s))) y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      deriv (deriv (fun x ↦ u x (t₀ + s))) (x₀ + y 0) := by
  let P₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hev_x : ∀ᶠ x in 𝓝 (x₀ + y 0), DifferentiableAt ℝ (fun r ↦ u r (t₀ + s)) x :=
    (hu.eventually (by decide)).mono fun _ hx ↦ hx.differentiableAt (by decide)
  have hev_z : (fun z : EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ (fun w ↦ u (x₀ + w 0) (t₀ + s)) z (EuclideanSpace.single 0 1)) =ᶠ[𝓝 y]
      fun z ↦ deriv (fun x ↦ u x (t₀ + s)) (x₀ + z 0) := by
    filter_upwards [(continuousAt_const.add P₀.continuous.continuousAt).eventually hev_x]
      with z hz
    rw [shifted_slice_fderiv_x hz]; simp
  have hv_cd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ u (x₀ + z 0) (t₀ + s)) y :=
    hu.comp y (contDiffAt_const.add P₀.contDiff.contDiffAt)
  have happ := (ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single (0 : Fin 1) 1)).hasFDerivAt.comp y
    ((hv_cd.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have hder_ux : DifferentiableAt ℝ (deriv (fun x ↦ u x (t₀ + s))) (x₀ + y 0) := by
    have hev_ux : deriv (fun x ↦ u x (t₀ + s)) =ᶠ[𝓝 (x₀ + y 0)]
        fun x ↦ fderiv ℝ (fun r ↦ u r (t₀ + s)) x 1 := by
      filter_upwards [hev_x] with _ _; simp [fderiv_eq_smul_deriv]
    exact (((hu.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero).congr_of_eventuallyEq hev_ux.symm
  have happ2 := hder_ux.hasDerivAt.hasFDerivAt.comp y (P₀.hasFDerivAt.const_add x₀)
  simpa [P₀] using congrArg (fun L ↦ L (EuclideanSpace.single (0 : Fin 1) 1))
    ((happ.congr_of_eventuallyEq hev_z.symm).unique happ2)

private lemma abs_hessian_single_le {D : EuclideanSpace ℝ (Fin 1) →L[ℝ]
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ} {B : ℝ} (hD : ‖D‖ ≤ B) :
    |D (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)| ≤ B := by
  have h1 : |D (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)| ≤
      ‖D (EuclideanSpace.single 0 1)‖ * ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ := by
    simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm
      (D (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have h2 := ContinuousLinearMap.le_opNorm D (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  rw [TauCeti.PDE.norm_euclideanSingle (0 : Fin 1), mul_one] at h1 h2
  exact (h1.trans h2).trans hD

private lemma parabolicDist_le_mul_rpow {γ C : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {z₁ z₂ : EuclideanSpace ℝ (Fin 1) × ℝ} (hd : parabolicDist z₁ z₂ ≤ C) :
    parabolicDist z₁ z₂ ≤ max C 1 * parabolicDist z₁ z₂ ^ γ := by
  rcases le_or_gt (parabolicDist z₁ z₂) 1 with hd1 | hd1
  · rcases eq_or_lt_of_le (TauCeti.PDE.parabolicDist_nonneg z₁ z₂) with hd0 | hd_pos
    · rw [← hd0]; exact mul_nonneg (le_trans zero_le_one (le_max_right _ _))
        (Real.rpow_nonneg le_rfl _)
    · exact ((Real.rpow_one _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hγ1)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hd_pos.le _) (le_max_right _ _))
  · calc parabolicDist z₁ z₂ ≤ max C 1 * 1 := by linarith [le_max_left C 1]
      _ ≤ max C 1 * parabolicDist z₁ z₂ ^ γ :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hd1.le hγ0) (by positivity)

private lemma modifiedDiffusivity_fin1_differentiable {m : ℝ} (hm : 0 < m) :
    Differentiable ℝ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      modifiedDiffusivity m q.2.1 (q.2.2 0)) := fun q ↦ by
  have hq1 : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦ smoothTruncG m w.2.1)
      q :=
    ((contDiff_smoothTruncG hm).differentiable (by simp) q.2.1).comp q
      (differentiableAt_fst.comp q differentiableAt_snd)
  have hproj : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦ w.2.2 0) q :=
    (ContinuousLinearMap.differentiableAt (𝕜 := ℝ)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))).comp
      (f := fun w : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦ w.2.2)
      q (differentiableAt_snd.comp q differentiableAt_snd)
  have hpow : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        (1 + (w.2.2 0) ^ 2) ^ (3 / 2 : ℝ)) q :=
    ((hproj.fun_pow 2).const_add 1).rpow_const (p := (3 / 2 : ℝ)) (Or.inl (by positivity))
  have hden_ne : smoothTruncG m q.2.1 * (1 + (q.2.2 0) ^ 2) ^ (3 / 2 : ℝ) ≠ 0 :=
    (mul_pos (lt_of_lt_of_le (by positivity) (smoothTruncG_ge_quarter hm))
      (Real.rpow_pos_of_pos (by positivity) _)).ne'
  simpa only [modifiedDiffusivity_def, one_div] using (hq1.fun_mul hpow).fun_inv hden_ne

private lemma modifiedDiffusivity_fin1_norm_fderiv_le {m : ℝ} {K : ℝ≥0}
    (hK : ∀ z₁ p₁ z₂ p₂ : ℝ,
      |modifiedDiffusivity m z₁ p₁ - modifiedDiffusivity m z₂ p₂| ≤
        K * (|z₁ - z₂| + |p₁ - p₂|))
    (q₀ : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1)) :
    ‖fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      modifiedDiffusivity m q.2.1 (q.2.2 0)) q₀‖ ≤ 2 * (K : ℝ) := by
  refine norm_fderiv_le_of_lip' ℝ (mul_nonneg zero_le_two K.coe_nonneg)
    (Filter.Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : |q.2.1 - q₀.2.1| ≤ ‖q - q₀‖ :=
    (le_max_left ‖(q - q₀).2.1‖ ‖(q - q₀).2.2‖).trans (le_max_right _ _)
  have h2 : |q.2.2 0 - q₀.2.2 0| ≤ ‖q - q₀‖ := by
    have hp := PiLp.norm_apply_le (q.2.2 - q₀.2.2) 0
    rw [Real.norm_eq_abs] at hp
    exact hp.trans ((le_max_right ‖(q - q₀).2.1‖ ‖(q - q₀).2.2‖).trans (le_max_right _ _))
  calc |modifiedDiffusivity m q.2.1 (q.2.2 0) - modifiedDiffusivity m q₀.2.1 (q₀.2.2 0)|
      ≤ (K : ℝ) * (|q.2.1 - q₀.2.1| + |q.2.2 0 - q₀.2.2 0|) := hK _ _ _ _
    _ ≤ (K : ℝ) * (‖q - q₀‖ + ‖q - q₀‖) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) K.coe_nonneg
    _ = (2 * (K : ℝ)) * ‖q - q₀‖ := by ring

/-! ### 2. `T`- and `R`-Independent Time `C^{1, 1/2}` Oscillation Estimate -/

private theorem finiteInterval_time_halfHolder_of_grad_bound_radius {m M B₁ r_b : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hB₁ : 0 ≤ B₁) (hr_b : 0 < r_b) :
    ∃ C_half : ℝ, 0 ≤ C_half ∧
      ∀ {R T : ℝ} {u : ℝ → ℝ → ℝ}, 0 < R → 0 < T →
        (∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z) →
        (∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, m ≤ u x t ∧ u x t ≤ M) →
        (∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, |deriv (fun y ↦ u y t) x| ≤ B₁) →
        (∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
          -deriv (u x) t + gcfDiffusivity u x t * deriv (deriv (fun y ↦ u y t)) x = 0) →
        ∀ {x₀ t₀ t₁ : ℝ},
          Set.Icc (x₀ - r_b) (x₀ + r_b) ⊆ Set.Icc (-R) R →
          t₀ ∈ Set.Icc 0 T → t₁ ∈ Set.Icc 0 T → t₀ ≤ t₁ →
          |u x₀ t₁ - u x₀ t₀| ≤ C_half * Real.sqrt (t₁ - t₀) := by
  let C_half : ℝ := (M - m) / r_b + B₁ / 2 + (2 / m) * ((M - m) / r_b + B₁ / 2)
  have hMm : 0 ≤ M - m := sub_nonneg.mpr hmM
  refine ⟨C_half, by dsimp only [C_half]; positivity,
    fun {R T u} hR hT hu_cd hu_bd hu_grad hpde {x₀ t₀ t₁} hsub ht₀ ht₁ hle ↦ ?_⟩
  have hx₀_mem : x₀ ∈ Set.Icc (-R) R := hsub ⟨by linarith, by linarith⟩
  rcases eq_or_lt_of_le hle with rfl | ht_lt
  · simp
  by_cases hfar : r_b ^ 2 ≤ t₁ - t₀
  · have h_rt : r_b ≤ Real.sqrt (t₁ - t₀) :=
      (Real.sqrt_sq hr_b.le).symm.trans_le (Real.sqrt_le_sqrt hfar)
    have hosc : |u x₀ t₁ - u x₀ t₀| ≤ M - m :=
      abs_le.mpr ⟨by linarith [(hu_bd x₀ hx₀_mem t₀ ht₀).2, (hu_bd x₀ hx₀_mem t₁ ht₁).1],
        by linarith [(hu_bd x₀ hx₀_mem t₀ ht₀).1, (hu_bd x₀ hx₀_mem t₁ ht₁).2]⟩
    calc |u x₀ t₁ - u x₀ t₀| ≤ ((M - m) / r_b) * r_b := by
          rw [div_mul_cancel₀ _ hr_b.ne']; exact hosc
      _ ≤ ((M - m) / r_b) * Real.sqrt (t₁ - t₀) :=
          mul_le_mul_of_nonneg_left h_rt (div_nonneg hMm hr_b.le)
      _ ≤ C_half * Real.sqrt (t₁ - t₀) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          dsimp only [C_half]
          linarith [show 0 ≤ B₁ / 2 + (2 / m) * ((M - m) / r_b + B₁ / 2) by positivity]
  · push Not at hfar
    let δ : ℝ := Real.sqrt (t₁ - t₀)
    have hdt_pos : 0 < t₁ - t₀ := sub_pos.mpr ht_lt
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hdt_pos
    have hδ_sq : δ ^ 2 = t₁ - t₀ := Real.sq_sqrt hdt_pos.le
    have hδ_lt_rb : δ < r_b :=
      (Real.sqrt_lt_sqrt hdt_pos.le hfar).trans_eq (Real.sqrt_sq hr_b.le)
    let K_x : ℝ := max ((M - m) / r_b ^ 2) (B₁ / (2 * δ))
    let K_t : ℝ := (2 / m) * K_x
    have hKx_nn : 0 ≤ K_x := le_trans (by positivity) (le_max_right _ _)
    have hKt_nn : 0 ≤ K_t := by positivity
    have hbox_sub : ∀ y ∈ Set.Icc (x₀ - r_b) (x₀ + r_b), ∀ s ∈ Set.Icc 0 (t₁ - t₀),
        (y, t₀ + s) ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T := fun y hy s hs ↦
      ⟨hsub hy, by linarith [ht₀.1, hs.1], by linarith [ht₁.2, hs.2]⟩
    have hu_cont_t : ContinuousOn (fun s ↦ u x₀ (t₀ + s)) (Set.Icc 0 (t₁ - t₀)) := by
      have hsub0 : Set.Icc (x₀ - r_b) (x₀ + r_b) ×ˢ Set.Icc t₀ t₁ ⊆
          Set.Icc (-R) R ×ˢ Set.Icc 0 T := fun _ hp ↦
        ⟨hsub hp.1, ht₀.1.trans hp.2.1, hp.2.2.trans ht₁.2⟩
      exact ((c21_hyps_of_contDiff3 (fun z hz ↦ hu_cd z (hsub0 hz))).2.2.2.2.1 x₀
        ⟨by linarith, by linarith⟩).comp (continuous_const.add continuous_id).continuousOn
        (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hbarrier_sign : ∀ (σ : ℝ), |σ| = 1 → ∀ s' ∈ Set.Ioo 0 (t₁ - t₀),
        σ * (u x₀ (t₀ + s') - u x₀ t₀) ≤ (B₁ / 2) * δ + K_t * s' := by
      intro σ hσ s' hs'
      let w : ℝ → ℝ → ℝ := fun y s ↦
        σ * (u y (t₀ + s) - u x₀ t₀) - ((B₁ / 2) * δ + K_x * (y - x₀) ^ 2 + K_t * s)
      let A : ℝ → ℝ → ℝ := fun y s ↦ gcfDiffusivity u y (t₀ + s)
      let wt : ℝ → ℝ → ℝ := fun y s ↦ σ * deriv (u y) (t₀ + s) - K_t
      have hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2)
          (Set.Icc (x₀ - r_b) (x₀ + r_b) ×ˢ Set.Icc 0 s') := by
        have hu_on : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 (t₀ + p.2))
            (Set.Icc (x₀ - r_b) (x₀ + r_b) ×ˢ Set.Icc 0 s') :=
          ContinuousOn.comp (fun p hp ↦ (hu_cd p hp).continuousAt.continuousWithinAt)
            (continuous_fst.prodMk (continuous_const.add continuous_snd)).continuousOn
            (fun p hp ↦ hbox_sub p.1 hp.1 p.2 ⟨hp.2.1, hp.2.2.trans hs'.2.le⟩)
        have hpoly : Continuous (fun p : ℝ × ℝ ↦
            (B₁ / 2) * δ + K_x * (p.1 - x₀) ^ 2 + K_t * p.2) := by fun_prop
        exact (continuousOn_const.mul (hu_on.sub continuousOn_const)).sub hpoly.continuousOn
      have hcd_in : ∀ y ∈ Set.Ioo (x₀ - r_b) (x₀ + r_b), ∀ s ∈ Set.Ioc 0 s',
          ContDiffAt ℝ 3 (Function.uncurry u) (y, t₀ + s) := fun y hy s hs ↦
        hu_cd (y, t₀ + s)
          (hbox_sub y (Set.Ioo_subset_Icc_self hy) s ⟨hs.1.le, hs.2.trans hs'.2.le⟩)
      have hw_x_ev : ∀ y ∈ Set.Ioo (x₀ - r_b) (x₀ + r_b), ∀ s ∈ Set.Ioc 0 s',
          deriv (fun z ↦ w z s) =ᶠ[𝓝 y]
            fun z ↦ σ * deriv (fun r ↦ u r (t₀ + s)) z - 2 * K_x * (z - x₀) := by
        intro y hy s hs
        filter_upwards
          [((hcd_in y hy s hs).comp y (contDiffAt_id.prodMk contDiffAt_const)).eventually
          (by decide)] with z hz
        have hux_z := (hz.differentiableAt (by decide)).hasDerivAt
        have hpoly_z : HasDerivAt (fun r ↦ (B₁ / 2) * δ + K_x * (r - x₀) ^ 2 + K_t * s)
            (2 * K_x * (z - x₀)) z := by
          have h1 : HasDerivAt (fun r : ℝ ↦ (r - x₀) ^ 2) (2 * (z - x₀)) z := by
            simpa using ((hasDerivAt_id z).sub_const x₀).fun_pow 2
          convert ((h1.const_mul K_x).const_add ((B₁ / 2) * δ)).add_const (K_t * s) using 1
          ring
        exact (((hux_z.sub_const _).const_mul σ).sub hpoly_z).deriv
      have hlateral : ∀ x_b ∈ Set.Icc (x₀ - r_b) (x₀ + r_b), (x_b - x₀) ^ 2 = r_b ^ 2 →
          ∀ s ∈ Set.Icc 0 s', w x_b s ≤ 0 := fun x_b hx_b hsq s hs ↦ by
        dsimp only [w]
        have hpt := hbox_sub x_b hx_b s ⟨hs.1, hs.2.trans hs'.2.le⟩
        have hu1 := hu_bd x_b hpt.1 (t₀ + s) hpt.2; have hu0 := hu_bd x₀ hx₀_mem t₀ ht₀
        have hdiff : σ * (u x_b (t₀ + s) - u x₀ t₀) ≤ M - m := by
          rcases abs_eq zero_le_one |>.mp hσ with rfl | rfl <;> linarith
        have hKx_ge : M - m ≤ K_x * (x_b - x₀) ^ 2 := by
          rw [hsq]; exact (by rw [div_mul_cancel₀ _ (sq_pos_of_pos hr_b).ne'] :
            M - m = ((M - m) / r_b ^ 2) * r_b ^ 2).trans_le
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        linarith [mul_nonneg hKt_nn hs.1, show 0 ≤ (B₁ / 2) * δ by positivity]
      have hmp := finiteInterval_parabolic_le_of_subsolution (a := x₀ - r_b) (b := x₀ + r_b)
        (T := s') (C₀ := 0) (by linarith) hs'.1 (w := w) (A := A) (B := fun _ _ ↦ 0) (wt := wt)
        hw_cont
        (fun y hy s hs ↦ by
          have hm_le := (hu_bd y (hsub (Set.Ioo_subset_Icc_self hy)) (t₀ + s)
            ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2, hs'.2, ht₁.2]⟩).1
          dsimp only [A]; rw [gcfDiffusivity_apply]
          exact div_nonneg zero_le_one
            (mul_nonneg (hm.le.trans hm_le) (Real.rpow_nonneg (by positivity) _)))
        (fun y hy s hs ↦ (((((hcd_in y hy s hs).comp y
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)).sub_const
          _).const_mul σ).sub (by fun_prop))
        (fun y hy s hs ↦ ((((slice_x_contDiff (hcd_in y hy s hs)).comp y
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)).const_mul
          σ |>.sub (by fun_prop)).congr_of_eventuallyEq (hw_x_ev y hy s hs))
        (fun y hy s hs ↦ by
          have hut := (((hcd_in y hy s hs).comp (t₀ + s)
            (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)).hasDerivAt
          have hshift : HasDerivAt (fun τ ↦ u y (t₀ + τ)) (deriv (u y) (t₀ + s)) s := by
            have h := hut.comp s (by simpa using (hasDerivAt_id s).const_add t₀)
            rw [mul_one] at h
            exact h
          have hlin_t :
              HasDerivAt (fun τ ↦ (B₁ / 2) * δ + K_x * (y - x₀) ^ 2 + K_t * τ) K_t s := by
            simpa using ((hasDerivAt_id s).const_mul K_t).const_add
              ((B₁ / 2) * δ + K_x * (y - x₀) ^ 2)
          exact (((hshift.sub_const _).const_mul σ).sub hlin_t).hasDerivWithinAt)
        (fun y hy s hs ↦ by
          have hux2 := ((slice_x_contDiff (hcd_in y hy s hs)).comp y
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)
          have hlin2 : HasDerivAt (fun z ↦ 2 * K_x * (z - x₀)) (2 * K_x) y := by
            simpa using ((hasDerivAt_id y).sub_const x₀).const_mul (2 * K_x)
          have hwxx : deriv (deriv (fun z ↦ w z s)) y =
              σ * deriv (deriv (fun r ↦ u r (t₀ + s))) y - 2 * K_x := by
            rw [(hw_x_ev y hy s hs).deriv_eq]
            exact ((hux2.hasDerivAt.const_mul σ).sub hlin2).deriv
          have hA_le : A y s ≤ 1 / m := by
            have hm_le := (hu_bd y (hsub (Set.Ioo_subset_Icc_self hy)) (t₀ + s)
              ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2, hs'.2, ht₁.2]⟩).1
            have hpow : (1 : ℝ) ≤ (1 + deriv (fun r ↦ u r (t₀ + s)) y ^ 2) ^ (3 / 2 : ℝ) :=
              Real.one_le_rpow
                (by linarith [sq_nonneg (deriv (fun r ↦ u r (t₀ + s)) y)]) (by norm_num)
            dsimp only [A]; rw [gcfDiffusivity_apply]
            exact one_div_le_one_div_of_le hm (by nlinarith)
          have hpde_pt := hpde y ⟨lt_of_le_of_lt (hsub ⟨le_rfl, by linarith⟩).1 hy.1,
            lt_of_lt_of_le hy.2 (hsub ⟨by linarith, le_rfl⟩).2⟩ (t₀ + s)
            ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2, hs'.2, ht₁.2]⟩
          dsimp only [wt]; rw [hwxx, zero_mul, add_zero]
          have hid : -(σ * deriv (u y) (t₀ + s) - K_t) +
              A y s * (σ * deriv (deriv (fun r ↦ u r (t₀ + s))) y - 2 * K_x) =
              σ * (-deriv (u y) (t₀ + s) +
                gcfDiffusivity u y (t₀ + s) * deriv (deriv (fun r ↦ u r (t₀ + s))) y) +
                (K_t - 2 * A y s * K_x) := by dsimp only [A]; ring
          rw [hid, hpde_pt, mul_zero, zero_add]
          have hAK : 2 * A y s * K_x ≤ (2 / m) * K_x := by
            calc 2 * A y s * K_x ≤ 2 * (1 / m) * K_x :=
                  mul_le_mul_of_nonneg_right (by linarith) hKx_nn
              _ = (2 / m) * K_x := by ring
          dsimp only [K_t]; linarith)
        (fun y hy ↦ by
          dsimp only [w]; rw [add_zero, mul_zero, add_zero]
          have hmvt : |u y t₀ - u x₀ t₀| ≤ B₁ * |y - x₀| := by
            have hconv : ‖u y t₀ - u x₀ t₀‖ ≤ B₁ * ‖y - x₀‖ :=
              (convex_Icc (x₀ - r_b) (x₀ + r_b)).norm_image_sub_le_of_norm_fderiv_le
                (f := fun z ↦ u z t₀) (C := B₁)
                (fun z hz ↦ ((hu_cd (z, t₀)
                  (by simpa using hbox_sub z hz 0 ⟨le_rfl, hdt_pos.le⟩)).comp z
                  (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide))
                (fun z hz ↦ ContinuousLinearMap.opNorm_le_bound _ hB₁ fun r ↦ by
                  rw [fderiv_eq_smul_deriv, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
                    abs_mul, mul_comm]
                  exact mul_le_mul_of_nonneg_right (hu_grad z (hsub hz) t₀ ht₀) (abs_nonneg r))
                ⟨by linarith, by linarith⟩ hy
            simpa only [Real.norm_eq_abs] using hconv
          have ham : B₁ * |y - x₀| ≤ (B₁ / 2) * δ + (B₁ / (2 * δ)) * (y - x₀) ^ 2 := by
            have hsq : 2 * δ * |y - x₀| ≤ δ ^ 2 + (y - x₀) ^ 2 := by
              nlinarith [sq_nonneg (δ - |y - x₀|), sq_abs (y - x₀)]
            have hmul : 2 * δ * (B₁ * |y - x₀|) ≤ B₁ * (δ ^ 2 + (y - x₀) ^ 2) := by
              nlinarith [mul_le_mul_of_nonneg_left hsq hB₁]
            calc B₁ * |y - x₀| = (2 * δ * (B₁ * |y - x₀|)) / (2 * δ) := by field_simp [hδ_pos.ne']
              _ ≤ (B₁ * (δ ^ 2 + (y - x₀) ^ 2)) / (2 * δ) :=
                  div_le_div_of_nonneg_right hmul (by positivity)
              _ = (B₁ / 2) * δ + (B₁ / (2 * δ)) * (y - x₀) ^ 2 := by field_simp [hδ_pos.ne']
          have h1 : σ * (u y t₀ - u x₀ t₀) ≤ |u y t₀ - u x₀ t₀| := by
            calc σ * (u y t₀ - u x₀ t₀) ≤ |σ * (u y t₀ - u x₀ t₀)| := le_abs_self _
              _ = |u y t₀ - u x₀ t₀| := by rw [abs_mul, hσ, one_mul]
          linarith [mul_le_mul_of_nonneg_right (le_max_right ((M - m) / r_b ^ 2) (B₁ / (2 * δ)))
            (sq_nonneg (y - x₀))])
        (hlateral (x₀ - r_b) (left_mem_Icc.mpr (by linarith)) (by ring))
        (hlateral (x₀ + r_b) (right_mem_Icc.mpr (by linarith)) (by ring))
        x₀ ⟨by linarith, by linarith⟩ s' ⟨hs'.1.le, le_rfl⟩
      dsimp only [w] at hmp
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero] at hmp
      linarith
    have hlimit_sign : ∀ (σ : ℝ), |σ| = 1 →
        σ * (u x₀ t₁ - u x₀ t₀) ≤ (B₁ / 2) * δ + K_t * (t₁ - t₀) := fun σ hσ ↦ by
      have hne : (𝓝[Set.Ioo 0 (t₁ - t₀)] (t₁ - t₀)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hdt_pos.ne]
        exact right_mem_Icc.mpr hdt_pos.le
      have htend_u : Tendsto (fun s' ↦ u x₀ (t₀ + s')) (𝓝[Set.Ioo 0 (t₁ - t₀)] (t₁ - t₀))
          (𝓝 (u x₀ t₁)) := by
        have ht01 : t₀ + (t₁ - t₀) = t₁ := by ring
        conv_rhs => rw [← ht01]
        exact ((hu_cont_t (t₁ - t₀) ⟨hdt_pos.le, le_rfl⟩).mono Set.Ioo_subset_Icc_self).tendsto
      exact le_of_tendsto_of_tendsto ((htend_u.sub tendsto_const_nhds).const_mul σ)
        (tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds
          (continuous_const.mul continuous_id).continuousAt))
        (eventually_nhdsWithin_of_forall fun s' hs' ↦ hbarrier_sign σ hσ s' hs')
    have habs : |u x₀ t₁ - u x₀ t₀| ≤ (B₁ / 2) * δ + K_t * (t₁ - t₀) :=
      abs_le.mpr ⟨by linarith [hlimit_sign (-1) (by simp)], by linarith [hlimit_sign 1 (by simp)]⟩
    have hKx_sq : K_x * (t₁ - t₀) ≤ ((M - m) / r_b + B₁ / 2) * δ := by
      have h1 : ((M - m) / r_b ^ 2) * δ ^ 2 ≤ ((M - m) / r_b) * δ := by
        have h1' : ((M - m) / r_b ^ 2) * (r_b * δ) = ((M - m) / r_b) * δ := by
          field_simp [hr_b.ne']
        nlinarith [div_nonneg hMm (sq_pos_of_pos hr_b).le, show δ ^ 2 ≤ r_b * δ by nlinarith]
      have h2 : (B₁ / (2 * δ)) * δ ^ 2 = (B₁ / 2) * δ := by field_simp [hδ_pos.ne']
      rw [← hδ_sq]; dsimp only [K_x]; rw [max_mul_of_nonneg _ _ (sq_nonneg δ)]
      exact (max_le_max h1 h2.le).trans
        (max_le (by nlinarith [hB₁, hδ_pos]) (by nlinarith [div_nonneg hMm hr_b.le, hδ_pos]))
    have hKt_bd : K_t * (t₁ - t₀) ≤ (2 / m) * ((M - m) / r_b + B₁ / 2) * δ := by
      dsimp only [K_t]; rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hKx_sq (by positivity)).trans_eq (by ring)
    have hMm_nn : 0 ≤ (M - m) / r_b := div_nonneg hMm hr_b.le
    calc |u x₀ t₁ - u x₀ t₀| ≤ (B₁ / 2) * δ + K_t * (t₁ - t₀) := habs
      _ ≤ (B₁ / 2) * δ + (2 / m) * ((M - m) / r_b + B₁ / 2) * δ := by linarith
      _ ≤ ((M - m) / r_b + B₁ / 2 + (2 / m) * ((M - m) / r_b + B₁ / 2)) * δ := by
          nlinarith [hδ_pos]
      _ = C_half * Real.sqrt (t₁ - t₀) := rfl

/-- **Time `C^{1, 1/2}` oscillation estimate** (`T`- and `R`-independent): if `u` is `C^3` on
`[-R, R] × [0, T]` with `m ≤ u ≤ M` (`0 < m`), `|u_x| ≤ B₁`, and
`-u_t + gcfDiffusivity u * u_{xx} = 0` on `(-R, R) × (0, T)`, then on `[x₀ - 1, x₀ + 1] ⊆ [-R, R]`
and `0 ≤ t₀ ≤ t₁ ≤ T`, `|u x₀ t₁ - u x₀ t₀| ≤ C_half * Real.sqrt (t₁ - t₀)` for `C_half`
depending only on `(m, M, B₁)`. -/
theorem finiteInterval_time_halfHolder_of_grad_bound {m M B₁ : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hB₁ : 0 ≤ B₁) :
    ∃ C_half : ℝ, 0 ≤ C_half ∧
      ∀ {R T : ℝ} {u : ℝ → ℝ → ℝ}, 0 < R → 0 < T →
        (∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z) →
        (∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, m ≤ u x t ∧ u x t ≤ M) →
        (∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, |deriv (fun y ↦ u y t) x| ≤ B₁) →
        (∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
          -deriv (u x) t + gcfDiffusivity u x t * deriv (deriv (fun y ↦ u y t)) x = 0) →
        ∀ {x₀ t₀ t₁ : ℝ},
          Set.Icc (x₀ - 1) (x₀ + 1) ⊆ Set.Icc (-R) R →
          t₀ ∈ Set.Icc 0 T → t₁ ∈ Set.Icc 0 T → t₀ ≤ t₁ →
          |u x₀ t₁ - u x₀ t₀| ≤ C_half * Real.sqrt (t₁ - t₀) :=
  finiteInterval_time_halfHolder_of_grad_bound_radius hm hmM hB₁ zero_lt_one

/-! ### 3. `T`-Independent Interior `C^{2, α}` Schauder Bootstrap and Global Patch -/

private lemma shifted_map_ball {R T x₀ t₀ : ℝ}
    (hx₀_sub : Set.Icc (x₀ - 1) (x₀ + 1) ⊆ Set.Ioo (-R) R)
    (ht₀_1 : 1 ≤ t₀) (ht₀_T : t₀ ≤ T)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    x₀ + y 0 ∈ Set.Ioo (-R) R ∧ t₀ + s ∈ Set.Icc 0 T := by
  have h1 : |y 0| < 1 := by rw [← euclFin1_norm_eq_abs]; simpa [mem_ball_zero_iff] using hy
  have hle := abs_le.mp h1.le
  exact ⟨hx₀_sub ⟨by linarith, by linarith⟩, by linarith [hs.1], by linarith [hs.2]⟩

private lemma shifted_contDiff_ball {R T x₀ t₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hx₀_sub : Set.Icc (x₀ - 1) (x₀ + 1) ⊆ Set.Ioo (-R) R)
    (ht₀_1 : 1 ≤ t₀) (ht₀_T : t₀ ≤ T) :
    ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Set.Icc (-1 : ℝ) 0,
      ContDiffAt ℝ 3 (Function.uncurry fun y s ↦ u (x₀ + y 0) (t₀ + s)) z := by
  rintro ⟨y, s⟩ hz
  have hm' := shifted_map_ball hx₀_sub ht₀_1 ht₀_T hz.1 hz.2
  let P₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  exact (hu_cd _ ⟨Set.Ioo_subset_Icc_self hm'.1, hm'.2⟩).comp (y, s)
    (((contDiff_const.add (P₀.contDiff.comp contDiff_fst)).prodMk
      (contDiff_const.add contDiff_snd)).of_le le_top).contDiffAt

private lemma shifted_slice_cd_x {R T x₀ t₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hx₀_sub : Set.Icc (x₀ - 1) (x₀ + 1) ⊆ Set.Ioo (-R) R)
    (ht₀_1 : 1 ≤ t₀) (ht₀_T : t₀ ≤ T)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    ContDiffAt ℝ 3 (fun x ↦ u x (t₀ + s)) (x₀ + y 0) :=
  have hm' := shifted_map_ball hx₀_sub ht₀_1 ht₀_T hy hs
  (hu_cd _ ⟨Set.Ioo_subset_Icc_self hm'.1, hm'.2⟩).comp (x₀ + y 0)
    (contDiffAt_id.prodMk contDiffAt_const)

private lemma shifted_slice_cd_t {R T x₀ t₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hx₀_sub : Set.Icc (x₀ - 1) (x₀ + 1) ⊆ Set.Ioo (-R) R)
    (ht₀_1 : 1 ≤ t₀) (ht₀_T : t₀ ≤ T)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    ContDiffAt ℝ 3 (u (x₀ + y 0)) (t₀ + s) :=
  have hm' := shifted_map_ball hx₀_sub ht₀_1 ht₀_T hy hs
  (hu_cd _ ⟨Set.Ioo_subset_Icc_self hm'.1, hm'.2⟩).comp (t₀ + s)
    (contDiffAt_const.prodMk contDiffAt_id)

private lemma shifted_parab_and_grad_ball {R T m M B₁ x₀ t₀ : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hu_bd : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, m ≤ u x t ∧ u x t ≤ M)
    (hu_grad : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, |deriv (fun y ↦ u y t) x| ≤ B₁)
    (hx₀_sub : Set.Icc (x₀ - 1) (x₀ + 1) ⊆ Set.Ioo (-R) R)
    (ht₀_1 : 1 ≤ t₀) (ht₀_T : t₀ ≤ T)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    (1 / (M * (1 + B₁ ^ 2) ^ (3 / 2 : ℝ)) ≤
        modifiedDiffusivity m (u (x₀ + y 0) (t₀ + s))
          (gradient (fun w ↦ u (x₀ + w 0) (t₀ + s)) y 0) ∧
      modifiedDiffusivity m (u (x₀ + y 0) (t₀ + s))
        (gradient (fun w ↦ u (x₀ + w 0) (t₀ + s)) y 0) ≤ 4 / m) ∧
    ‖gradient (fun w ↦ u (x₀ + w 0) (t₀ + s)) y‖ ≤ B₁ ∧
    |u (x₀ + y 0) (t₀ + s)| ≤ M := by
  have hm' := shifted_map_ball hx₀_sub ht₀_1 ht₀_T hy hs
  have h1 := hu_bd _ (Set.Ioo_subset_Icc_self hm'.1) _ hm'.2
  have hv_bd : |u (x₀ + y 0) (t₀ + s)| ≤ M := abs_le.mpr ⟨by linarith, h1.2⟩
  have hcd_x := (shifted_slice_cd_x hu_cd hx₀_sub ht₀_1 ht₀_T hy hs).differentiableAt (by decide)
  have hgx : gradient (fun w ↦ u (x₀ + w 0) (t₀ + s)) y 0 =
      deriv (fun x ↦ u x (t₀ + s)) (x₀ + y 0) := shifted_slice_gradient_eq hcd_x
  have hvx_bd : |gradient (fun w ↦ u (x₀ + w 0) (t₀ + s)) y 0| ≤ B₁ := by
    rw [hgx]; exact hu_grad _ (Set.Ioo_subset_Icc_self hm'.1) _ hm'.2
  have hlow := modifiedDiffusivity_ge_of_bounds hm hv_bd hvx_bd
  rw [max_eq_right (by linarith : m / 2 ≤ M)] at hlow
  refine ⟨⟨hlow, modifiedDiffusivity_le_four_div hm _ _⟩, ?_, hv_bd⟩
  rw [euclFin1_norm_eq_abs]; exact hvx_bd

private lemma shifted_pde_ball {R T m M x₀ t₀ : ℝ} (hm : 0 < m)
    {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hu_bd : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, m ≤ u x t ∧ u x t ≤ M)
    (hpde_Ioc : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioc 0 T,
      -deriv (u x) t + gcfDiffusivity u x t * deriv (deriv (fun y ↦ u y t)) x = 0)
    (hx₀_sub : Set.Icc (x₀ - 1) (x₀ + 1) ⊆ Set.Ioo (-R) R)
    (ht₀_1 : 1 ≤ t₀) (ht₀_T : t₀ ≤ T)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
    {s : ℝ} (hs : s ∈ Set.Ioc (-1 : ℝ) 0) :
    deriv (fun τ ↦ u (x₀ + y 0) (t₀ + τ)) s -
      modifiedDiffusivity m (u (x₀ + y 0) (t₀ + s))
        (gradient (fun w ↦ u (x₀ + w 0) (t₀ + s)) y 0) *
        fderiv ℝ (fderiv ℝ (fun w ↦ u (x₀ + w 0) (t₀ + s))) y
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 0 := by
  have hs' : s ∈ Set.Icc (-1 : ℝ) 0 := ⟨hs.1.le, hs.2⟩
  have hm' := shifted_map_ball hx₀_sub ht₀_1 ht₀_T hy hs'
  have hdt := deriv_shift_add
    ((shifted_slice_cd_t hu_cd hx₀_sub ht₀_1 ht₀_T hy hs').differentiableAt (by decide))
  have hcd_x := shifted_slice_cd_x hu_cd hx₀_sub ht₀_1 ht₀_T hy hs'
  rw [hdt, shifted_slice_gradient_eq (hcd_x.differentiableAt (by decide)),
    shifted_slice_hessian_eq (hcd_x.of_le (by decide))]
  have hu_low := (hu_bd _ (Set.Ioo_subset_Icc_self hm'.1) _ hm'.2).1
  rw [modifiedDiffusivity_def, smoothTruncG_eq_id hm (by linarith)]
  have hpt := hpde_Ioc _ hm'.1 _ ⟨by linarith [hs.1], hm'.2.2⟩
  rw [gcfDiffusivity_apply] at hpt
  linarith

private lemma shifted_grad_holder_apply {m lam Lam B₁ γ C_γ : ℝ} {K_md : ℝ≥0}
    (hm : 0 < m) (hlam : 0 < lam)
    (hK_md : ∀ z₁ p₁ z₂ p₂ : ℝ,
      |modifiedDiffusivity m z₁ p₁ - modifiedDiffusivity m z₂ p₂| ≤
        K_md * (|z₁ - z₂| + |p₁ - p₂|))
    (hgrad_holder :
      ∀ {a : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
        {b : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
        {F u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ},
        (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Set.Icc (-1 : ℝ) 0,
          ContDiffAt ℝ 3 (Function.uncurry u) z) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
          IsUniformlyParabolicMatrix lam Lam (a x (u x t) (gradient (fun y ↦ u y t) x))) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ t ∈ Set.Ioo (-1 : ℝ) 0, ∀ i j,
          DifferentiableAt ℝ
            (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦
              a q.1 q.2.1 q.2.2 i j) (x, u x t, gradient (fun y ↦ u y t) x)) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ t ∈ Set.Ioo (-1 : ℝ) 0, ∀ i j,
          ‖fderiv ℝ
            (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦
              a q.1 q.2.1 q.2.2 i j) (x, u x t, gradient (fun y ↦ u y t) x)‖ ≤
            2 * (K_md : ℝ)) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
          DifferentiableAt ℝ
            (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦
              b q.1 q.2.1 q.2.2) (x, u x t, gradient (fun y ↦ u y t) x)) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
          ‖fderiv ℝ
            (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦
              b q.1 q.2.1 q.2.2) (x, u x t, gradient (fun y ↦ u y t) x)‖ ≤ 0) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
          DifferentiableAt ℝ (fun y ↦ F y t) x) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
          ‖fderiv ℝ (fun y ↦ F y t) x‖ ≤ 0) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
          deriv (u x) t =
            (∑ i, ∑ j, a x (u x t) (gradient (fun z ↦ u z t) x) i j *
              hessianMatrix (fun z ↦ u z t) x i j) +
            b x (u x t) (gradient (fun z ↦ u z t) x) + F x t) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 0,
          ‖gradient (fun y ↦ u y t) x‖ ≤ B₁) →
        ∀ z₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ×ˢ Set.Icc (-1 / 4 : ℝ) 0,
        ∀ z₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ×ˢ Set.Icc (-1 / 4 : ℝ) 0,
          ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖ ≤
            C_γ * parabolicDist z₁ z₂ ^ γ)
    {v : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (hv_cd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Set.Icc (-1 : ℝ) 0,
      ContDiffAt ℝ 3 (Function.uncurry v) z)
    (ha_parab : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ s ∈ Set.Icc (-1 : ℝ) 0,
      lam ≤ modifiedDiffusivity m (v y s) (gradient (fun w ↦ v w s) y 0) ∧
        modifiedDiffusivity m (v y s) (gradient (fun w ↦ v w s) y 0) ≤ Lam)
    (hv_pde : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ s ∈ Set.Ioc (-1 : ℝ) 0,
      deriv (v y) s - modifiedDiffusivity m (v y s) (gradient (fun w ↦ v w s) y 0) *
        fderiv ℝ (fderiv ℝ (fun w ↦ v w s)) y
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 0)
    (hv_grad_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ s ∈ Set.Icc (-1 : ℝ) 0,
      ‖gradient (fun w ↦ v w s) y‖ ≤ B₁) :
    ∀ z₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ×ˢ Set.Icc (-1 / 4 : ℝ) 0,
    ∀ z₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ×ˢ Set.Icc (-1 / 4 : ℝ) 0,
      ‖gradient (fun y ↦ v y z₁.2) z₁.1 - gradient (fun y ↦ v y z₂.2) z₂.1‖ ≤
        C_γ * parabolicDist z₁ z₂ ^ γ := by
  let a_ql : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) →
      Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ z p ↦ modifiedDiffusivity m z (p 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  refine hgrad_holder (a := a_ql) (b := fun _ _ _ ↦ 0) (F := fun _ _ ↦ 0) (u := v) hv_cd
    (fun y hy s hs ↦ isUniformlyParabolicMatrix_smul_one hlam
      (ha_parab y hy s ⟨hs.1.le, hs.2.le⟩).1 (ha_parab y hy s ⟨hs.1.le, hs.2.le⟩).2)
    (fun _ _ _ _ i j ↦ by
      fin_cases i; fin_cases j; simpa [a_ql] using modifiedDiffusivity_fin1_differentiable hm _)
    (fun _ _ _ _ i j ↦ by
      fin_cases i; fin_cases j
      simpa [a_ql] using modifiedDiffusivity_fin1_norm_fderiv_le hK_md _)
    (fun _ _ _ _ ↦ differentiableAt_const _) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ differentiableAt_const _) (fun _ _ _ _ ↦ by simp)
    (fun y hy s hs ↦ by
      simp only [Fin.sum_univ_one, Fin.isValue, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, add_zero, a_ql, TauCeti.PDE.hessianMatrix_apply]
      exact sub_eq_zero.mp (hv_pde y hy s ⟨hs.1, hs.2.le⟩))
    hv_grad_bd

private lemma modifiedDiffusivity_holder_of {m M_c e H0 H1 : ℝ} {K_md : ℝ≥0}
    {S : Set (EuclideanSpace ℝ (Fin 1) × ℝ)} {v : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (hm : 0 < m) (hMc_lo : 4 / m ≤ M_c) (hMc_lip : (K_md : ℝ) * (H0 + H1) ≤ M_c)
    (hK_md : ∀ z₁ p₁ z₂ p₂ : ℝ,
      |modifiedDiffusivity m z₁ p₁ - modifiedDiffusivity m z₂ p₂| ≤
        K_md * (|z₁ - z₂| + |p₁ - p₂|))
    (hv_h : ∀ z₁ ∈ S, ∀ z₂ ∈ S, |v z₁.1 z₁.2 - v z₂.1 z₂.2| ≤ H0 * parabolicDist z₁ z₂ ^ e)
    (hvx_h : ∀ z₁ ∈ S, ∀ z₂ ∈ S,
      |gradient (fun w ↦ v w z₁.2) z₁.1 0 - gradient (fun w ↦ v w z₂.2) z₂.1 0| ≤
        H1 * parabolicDist z₁ z₂ ^ e) :
    ∀ _ _ : Fin 1, HolderBoundOn e S M_c
      (fun y s ↦ modifiedDiffusivity m (v y s) (gradient (fun w ↦ v w s) y 0)) := by
  intro _ _
  refine ⟨(by positivity : (0 : ℝ) ≤ 4 / m).trans hMc_lo, fun z _ ↦ ?_, fun z₁ h1 z₂ h2 ↦ ?_⟩
  · exact (abs_of_nonneg (modifiedDiffusivity_pos hm _ _).le).le.trans
      ((modifiedDiffusivity_le_four_div hm _ _).trans hMc_lo)
  · have hd := add_le_add (hv_h z₁ h1 z₂ h2) (hvx_h z₁ h1 z₂ h2)
    calc |modifiedDiffusivity m (v z₁.1 z₁.2) (gradient (fun w ↦ v w z₁.2) z₁.1 0) -
          modifiedDiffusivity m (v z₂.1 z₂.2) (gradient (fun w ↦ v w z₂.2) z₂.1 0)|
        ≤ (K_md : ℝ) * (|v z₁.1 z₁.2 - v z₂.1 z₂.2| +
            |gradient (fun w ↦ v w z₁.2) z₁.1 0 -
              gradient (fun w ↦ v w z₂.2) z₂.1 0|) := hK_md _ _ _ _
      _ ≤ (K_md : ℝ) * (H0 * parabolicDist z₁ z₂ ^ e + H1 * parabolicDist z₁ z₂ ^ e) :=
          mul_le_mul_of_nonneg_left hd K_md.coe_nonneg
      _ = (K_md : ℝ) * (H0 + H1) * parabolicDist z₁ z₂ ^ e := by ring
      _ ≤ M_c * parabolicDist z₁ z₂ ^ e :=
          mul_le_mul_of_nonneg_right hMc_lip
            (Real.rpow_nonneg (TauCeti.PDE.parabolicDist_nonneg _ _) _)

private lemma shifted_val_holder_gamma {R T m M B₁ C_half_half γ x₀ t₀ : ℝ}
    (hB₁ : 0 ≤ B₁) (hChalf_nn : 0 ≤ C_half_half) (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hR : 0 < R) (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hu_bd : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, m ≤ u x t ∧ u x t ≤ M)
    (hu_grad : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, |deriv (fun y ↦ u y t) x| ≤ B₁)
    (hpde : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      -deriv (u x) t + gcfDiffusivity u x t * deriv (deriv (fun y ↦ u y t)) x = 0)
    (hhalf_half : ∀ {R' T' : ℝ} {u' : ℝ → ℝ → ℝ}, 0 < R' → 0 < T' →
      (∀ z ∈ Set.Icc (-R') R' ×ˢ Set.Icc 0 T', ContDiffAt ℝ 3 (Function.uncurry u') z) →
      (∀ x ∈ Set.Icc (-R') R', ∀ t ∈ Set.Icc 0 T', m ≤ u' x t ∧ u' x t ≤ M) →
      (∀ x ∈ Set.Icc (-R') R', ∀ t ∈ Set.Icc 0 T', |deriv (fun y ↦ u' y t) x| ≤ B₁) →
      (∀ x ∈ Set.Ioo (-R') R', ∀ t ∈ Set.Ioo 0 T',
        -deriv (u' x) t + gcfDiffusivity u' x t * deriv (deriv (fun y ↦ u' y t)) x = 0) →
      ∀ {x₀' t₀' t₁' : ℝ},
        Set.Icc (x₀' - 1 / 2) (x₀' + 1 / 2) ⊆ Set.Icc (-R') R' →
        t₀' ∈ Set.Icc 0 T' → t₁' ∈ Set.Icc 0 T' → t₀' ≤ t₁' →
        |u' x₀' t₁' - u' x₀' t₀'| ≤ C_half_half * Real.sqrt (t₁' - t₀'))
    (hx₀_sub : Set.Icc (x₀ - 1) (x₀ + 1) ⊆ Set.Ioo (-R) R)
    (ht₀_1 : 1 ≤ t₀) (ht₀_T : t₀ ≤ T)
    (z₁ : EuclideanSpace ℝ (Fin 1) × ℝ) (h1 : z₁ ∈ parCyl (n := 1) (1 / 2))
    (z₂ : EuclideanSpace ℝ (Fin 1) × ℝ) (h2 : z₂ ∈ parCyl (n := 1) (1 / 2)) :
    |u (x₀ + z₁.1 0) (t₀ + z₁.2) - u (x₀ + z₂.1 0) (t₀ + z₂.2)| ≤
      2 * (B₁ + C_half_half) * parabolicDist z₁ z₂ ^ γ := by
  let v : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun y s ↦ u (x₀ + y 0) (t₀ + s)
  change |v z₁.1 z₁.2 - v z₂.1 z₂.2| ≤ _
  have hv_cd := shifted_contDiff_ball hu_cd hx₀_sub ht₀_1 ht₀_T
  have hv_x_diff : |v z₁.1 z₁.2 - v z₂.1 z₁.2| ≤ B₁ * ‖z₁.1 - z₂.1‖ := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun w ↦ v w z₁.2) (s := closedBall 0 (1 / 2)) (C := B₁)
      (fun w hw ↦ ((hv_cd (w, z₁.2) ⟨closedBall_subset_ball (by norm_num) hw,
        by linarith [h1.2.1], h1.2.2⟩).comp w
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide))
      (fun w hw ↦ by
        have hy := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hw
        have hs : z₁.2 ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [h1.2.1], h1.2.2⟩
        have hm' := shifted_map_ball hx₀_sub ht₀_1 ht₀_T hy hs
        have hcd_x := (shifted_slice_cd_x hu_cd hx₀_sub ht₀_1 ht₀_T hy hs).differentiableAt
          (by decide)
        rw [← TauCeti.norm_gradient_eq_norm_fderiv, euclFin1_norm_eq_abs,
          shifted_slice_gradient_eq hcd_x]
        exact hu_grad _ (Set.Ioo_subset_Icc_self hm'.1) _ hm'.2)
      (convex_closedBall _ _) h2.1 h1.1
  have hv_t_diff : |v z₂.1 z₁.2 - v z₂.1 z₂.2| ≤ C_half_half * Real.sqrt |z₁.2 - z₂.2| := by
    have hx2_abs : -(1 / 2 : ℝ) ≤ z₂.1 0 ∧ z₂.1 0 ≤ 1 / 2 :=
      abs_le.mp (by rw [← euclFin1_norm_eq_abs]; exact mem_closedBall_zero_iff.mp h2.1)
    have hx2_sub : Set.Icc ((x₀ + z₂.1 0) - 1 / 2) ((x₀ + z₂.1 0) + 1 / 2) ⊆
        Set.Icc (-R) R := fun y hy ↦
      Set.Ioo_subset_Icc_self (hx₀_sub ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have ht1' : t₀ + z₁.2 ∈ Set.Icc 0 T := ⟨by linarith [h1.2.1], by linarith [h1.2.2]⟩
    have ht2' : t₀ + z₂.2 ∈ Set.Icc 0 T := ⟨by linarith [h2.2.1], by linarith [h2.2.2]⟩
    rcases le_total z₁.2 z₂.2 with htle | htle
    · have hle' := hhalf_half hR hT hu_cd hu_bd hu_grad hpde hx2_sub ht1' ht2' (by linarith)
      rw [abs_sub_comm (v z₂.1 z₁.2), abs_sub_comm z₁.2 z₂.2,
        abs_of_nonneg (sub_nonneg.mpr htle)]
      simpa [v] using hle'
    · have hle' := hhalf_half hR hT hu_cd hu_bd hu_grad hpde hx2_sub ht2' ht1' (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr htle)]
      simpa [v] using hle'
  have hv_diff : |v z₁.1 z₁.2 - v z₂.1 z₂.2| ≤ (B₁ + C_half_half) * parabolicDist z₁ z₂ := by
    rw [TauCeti.PDE.parabolicDist_def]
    have htri := (abs_sub_le _ (v z₂.1 z₁.2) _).trans (add_le_add hv_x_diff hv_t_diff)
    nlinarith [norm_nonneg (z₁.1 - z₂.1), Real.sqrt_nonneg |z₁.2 - z₂.2|]
  have hpd_le : parabolicDist z₁ z₂ ≤ 2 := by
    rw [TauCeti.PDE.parabolicDist_def]
    have hx : ‖z₁.1 - z₂.1‖ ≤ 1 := (norm_sub_le _ _).trans
      (by linarith [mem_closedBall_zero_iff.mp h1.1, mem_closedBall_zero_iff.mp h2.1])
    have hrt : Real.sqrt |z₁.2 - z₂.2| ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
      rw [abs_le]; constructor <;> linarith [h1.2.1, h1.2.2, h2.2.1, h2.2.2]⟩
    linarith
  have hpow := parabolicDist_le_mul_rpow hγ_pos.le hγ_lt1.le hpd_le
  rw [max_eq_left (by norm_num)] at hpow
  calc |v z₁.1 z₁.2 - v z₂.1 z₂.2| ≤ (B₁ + C_half_half) * parabolicDist z₁ z₂ := hv_diff
    _ ≤ (B₁ + C_half_half) * (2 * parabolicDist z₁ z₂ ^ γ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 2 * (B₁ + C_half_half) * parabolicDist z₁ z₂ ^ γ := by ring

private lemma apply_schauder_zero_rhs {α : ℝ≥0} {r_in r_out lam Lam M_c M C_S : ℝ}
    (hM : 0 ≤ M) (hMc : 0 ≤ M_c)
    (hschauder :
      ∀ {a : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
        {b : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
        {c f u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ} {M₀ M_f H_f : ℝ},
        0 ≤ M₀ → 0 ≤ M_f → 0 ≤ H_f →
        (∀ z ∈ parCyl (n := 1) r_out, ContDiffAt ℝ 3 (Function.uncurry u) z) →
        (∀ z ∈ parCyl (n := 1) r_out, ∀ ξ : EuclideanSpace ℝ (Fin 1),
          lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ∧
            ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, HolderBoundOn (α : ℝ) (parCyl (n := 1) r_out) M_c (a i j)) →
        (∀ i, HolderBoundOn (α : ℝ) (parCyl (n := 1) r_out) M_c (b i)) →
        HolderBoundOn (α : ℝ) (parCyl (n := 1) r_out) M_c c →
        (∀ z ∈ parCyl (n := 1) r_out,
          deriv (u z.1) z.2 -
            ((∑ i, ∑ j, a i j z.1 z.2 * fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
             (∑ i, b i z.1 z.2 * fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single i 1)) +
             c z.1 z.2 * u z.1 z.2) = f z.1 z.2) →
        (∀ z ∈ parCyl (n := 1) r_out, |u z.1 z.2| ≤ M₀) →
        (∀ z ∈ parCyl (n := 1) r_out, |f z.1 z.2| ≤ M_f) →
        (∀ z₁ ∈ parCyl (n := 1) r_out, ∀ z₂ ∈ parCyl (n := 1) r_out,
          |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ H_f * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        let B := C_S * (M₀ + M_f + H_f)
        (∀ z ∈ parCyl (n := 1) r_in, ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤ B) ∧
        (∀ z ∈ parCyl (n := 1) r_in, ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1‖ ≤ B) ∧
        (∀ z ∈ parCyl (n := 1) r_in, |deriv (u z.1) z.2| ≤ B) ∧
        (∀ z₁ ∈ parCyl (n := 1) r_in, ∀ z₂ ∈ parCyl (n := 1) r_in,
          ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 -
            fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
            B * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
        (∀ z₁ ∈ parCyl (n := 1) r_in, ∀ z₂ ∈ parCyl (n := 1) r_in,
          ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
            fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
            B * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
        (∀ z₁ ∈ parCyl (n := 1) r_in, ∀ z₂ ∈ parCyl (n := 1) r_in,
          |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
            B * parabolicDist z₁ z₂ ^ (α : ℝ)))
    {m : ℝ} {v : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (hv_cd : ∀ z ∈ parCyl (n := 1) r_out, ContDiffAt ℝ 3 (Function.uncurry v) z)
    (ha_ellip : ∀ z ∈ parCyl (n := 1) r_out,
      lam ≤ modifiedDiffusivity m (v z.1 z.2) (gradient (fun w ↦ v w z.2) z.1 0) ∧
        modifiedDiffusivity m (v z.1 z.2) (gradient (fun w ↦ v w z.2) z.1 0) ≤ Lam)
    (ha_holder : ∀ _ _ : Fin 1, HolderBoundOn (α : ℝ) (parCyl (n := 1) r_out) M_c
      (fun y s ↦ modifiedDiffusivity m (v y s) (gradient (fun w ↦ v w s) y 0)))
    (hv_pde : ∀ z ∈ parCyl (n := 1) r_out,
      deriv (v z.1) z.2 - modifiedDiffusivity m (v z.1 z.2) (gradient (fun w ↦ v w z.2) z.1 0) *
        fderiv ℝ (fderiv ℝ (fun y ↦ v y z.2)) z.1
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 0)
    (hv_bd : ∀ z ∈ parCyl (n := 1) r_out, |v z.1 z.2| ≤ M) :
    (∀ z ∈ parCyl (n := 1) r_in, ‖fderiv ℝ (fun y ↦ v y z.2) z.1‖ ≤ C_S * M) ∧
    (∀ z ∈ parCyl (n := 1) r_in, ‖fderiv ℝ (fderiv ℝ (fun y ↦ v y z.2)) z.1‖ ≤ C_S * M) ∧
    (∀ z ∈ parCyl (n := 1) r_in, |deriv (v z.1) z.2| ≤ C_S * M) ∧
    (∀ z₁ ∈ parCyl (n := 1) r_in, ∀ z₂ ∈ parCyl (n := 1) r_in,
      ‖fderiv ℝ (fun y ↦ v y z₁.2) z₁.1 - fderiv ℝ (fun y ↦ v y z₂.2) z₂.1‖ ≤
        (C_S * M) * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
    (∀ z₁ ∈ parCyl (n := 1) r_in, ∀ z₂ ∈ parCyl (n := 1) r_in,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ v y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ v y z₂.2)) z₂.1‖ ≤
        (C_S * M) * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
    (∀ z₁ ∈ parCyl (n := 1) r_in, ∀ z₂ ∈ parCyl (n := 1) r_in,
      |deriv (v z₁.1) z₁.2 - deriv (v z₂.1) z₂.2| ≤
        (C_S * M) * parabolicDist z₁ z₂ ^ (α : ℝ)) := by
  let a_lin : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
    fun _ _ y s ↦ modifiedDiffusivity m (v y s) (gradient (fun w ↦ v w s) y 0)
  have hsch := hschauder (a := a_lin) (b := fun _ _ _ ↦ 0) (c := fun _ _ ↦ 0) (f := fun _ _ ↦ 0)
    (u := v) (M₀ := M) (M_f := 0) (H_f := 0) hM le_rfl le_rfl hv_cd
    (fun z hz ξ ↦ by
      have hp := ha_ellip z hz
      have hnorm : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 := by rw [euclFin1_norm_eq_abs, sq_abs]
      simp only [Fin.sum_univ_one, Fin.isValue, a_lin, hnorm]
      constructor <;> nlinarith [sq_nonneg (ξ 0), hp.1, hp.2])
    ha_holder
    (fun _ ↦ (HolderBoundOn.zero (α : ℝ) _).mono Subset.rfl hMc)
    ((HolderBoundOn.zero (α : ℝ) _).mono Subset.rfl hMc)
    (fun z hz ↦ by
      simp only [Fin.sum_univ_one, Fin.isValue, zero_mul, add_zero, a_lin]
      exact hv_pde z hz)
    hv_bd (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
  simpa only [add_zero] using hsch

private lemma shifted_box_holder_alpha {R T m M B₁ B_γ x₀ t₀ : ℝ} {α : ℝ≥0}
    (hα₁ : α < 1) (hm : 0 < m) (hmM : m ≤ M) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hu_bd : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, m ≤ u x t ∧ u x t ≤ M)
    (hu_grad : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, |deriv (fun y ↦ u y t) x| ≤ B₁)
    (hx₀_sub : Set.Icc (x₀ - 1) (x₀ + 1) ⊆ Set.Ioo (-R) R)
    (ht₀_1 : 1 ≤ t₀) (ht₀_T : t₀ ≤ T)
    (hsch_γ_xx : ∀ z ∈ parCyl (n := 1) (1 / 4),
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u (x₀ + y 0) (t₀ + z.2))) z.1‖ ≤ B_γ)
    (hsch_γ_t : ∀ z ∈ parCyl (n := 1) (1 / 4),
      |deriv (fun τ ↦ u (x₀ + z.1 0) (t₀ + τ)) z.2| ≤ B_γ) :
    (∀ z₁ ∈ parCyl (n := 1) (1 / 4), ∀ z₂ ∈ parCyl (n := 1) (1 / 4),
      |u (x₀ + z₁.1 0) (t₀ + z₁.2) - u (x₀ + z₂.1 0) (t₀ + z₂.2)| ≤
        (2 * M + B₁ + B_γ) * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
    (∀ z₁ ∈ parCyl (n := 1) (1 / 4), ∀ z₂ ∈ parCyl (n := 1) (1 / 4),
      |gradient (fun w ↦ u (x₀ + w 0) (t₀ + z₁.2)) z₁.1 0 -
          gradient (fun w ↦ u (x₀ + w 0) (t₀ + z₂.2)) z₂.1 0| ≤
        (2 * B₁ + 5 * B_γ) * parabolicDist z₁ z₂ ^ (α : ℝ)) := by
  let w : ℝ → ℝ → ℝ := fun y s ↦ u (x₀ + y) (t₀ + s)
  have hbox14_sub : ∀ y ∈ Set.Icc (-(1 / 4) : ℝ) (1 / 4), ∀ s ∈ Set.Icc (-(1 / 16) : ℝ) 0,
      x₀ + y ∈ Set.Icc (-R) R ∧ t₀ + s ∈ Set.Icc 0 T := fun y hy s hs ↦
    ⟨Set.Ioo_subset_Icc_self (hx₀_sub ⟨by linarith [hy.1], by linarith [hy.2]⟩),
     by linarith [hs.1], by linarith [hs.2]⟩
  have hw_cd : ∀ p ∈ Set.Icc (-(1 / 4) : ℝ) (1 / 4) ×ˢ Set.Icc (-(1 / 16) : ℝ) 0,
      ContDiffAt ℝ 3 (Function.uncurry w) p := fun p hp ↦
    (hu_cd (x₀ + p.1, t₀ + p.2)
      ⟨(hbox14_sub p.1 hp.1 p.2 hp.2).1, (hbox14_sub p.1 hp.1 p.2 hp.2).2⟩).comp p
      (((contDiff_const.add contDiff_fst).prodMk (contDiff_const.add contDiff_snd)).of_le
        le_top).contDiffAt
  have hhyps_w := c21_hyps_of_contDiff3 hw_cd
  have hR₀_box : min 1 (Real.sqrt (0 - (-(1 / 16) : ℝ))) ≤ 1 / 4 := by
    rw [show (0 : ℝ) - (-(1 / 16) : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hbox_14 : ∀ y ∈ Set.Icc (-(1 / 4) : ℝ) (1 / 4), ∀ s ∈ Set.Icc (-(1 / 16) : ℝ) 0,
      (realToEuclFin1 y, s) ∈ parCyl (n := 1) (1 / 4) := fun y hy s hs ↦
    ⟨mem_closedBall_zero_iff.mpr
      (by rw [realToEuclFin1.norm_map, Real.norm_eq_abs]; exact abs_le.mpr ⟨hy.1, hy.2⟩),
      ⟨by linarith [hs.1], hs.2⟩⟩
  have hinterp := holderBound_val_grad_of_c21_box (M := M) (M₁ := B₁) (M_t := B_γ) (M₂ := B_γ)
    (u := w) (by norm_num : (-(1 / 16) : ℝ) < 0)
    hR₀_box α.coe_nonneg (by exact_mod_cast hα₁.le) hhyps_w.1 hhyps_w.2.1 hhyps_w.2.2.1
    hhyps_w.2.2.2.1 hhyps_w.2.2.2.2.1 hhyps_w.2.2.2.2.2
    (fun y hy s hs ↦ by
      have hsub' := hbox14_sub y hy s hs
      have h1 := hu_bd (x₀ + y) hsub'.1 (t₀ + s) hsub'.2
      dsimp only [w]
      exact abs_le.mpr ⟨by linarith [hm, hmM, h1.1], h1.2⟩)
    (fun y hy s hs ↦ by
      have hsub' := hbox14_sub y hy s hs
      have hux : DifferentiableAt ℝ (fun x ↦ u x (t₀ + s)) (x₀ + y) :=
        ((hu_cd (x₀ + y, t₀ + s) ⟨hsub'.1, hsub'.2⟩).comp (x₀ + y)
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
      dsimp only [w]
      rw [deriv_shift_add hux]
      exact hu_grad (x₀ + y) hsub'.1 (t₀ + s) hsub'.2)
    (fun y hy s hs ↦ by
      have h1 := hsch_γ_t (realToEuclFin1 y, s) (hbox_14 y hy s ⟨hs.1.le, hs.2.le⟩)
      dsimp only [w]
      rwa [realToEuclFin1_apply] at h1)
    (fun y hy s hs ↦ by
      have hsub' := hbox14_sub y (Set.Ioo_subset_Icc_self hy) s hs
      have hux2 : ContDiffAt ℝ 2 (fun x ↦ u x (t₀ + s)) (x₀ + y) :=
        ((hu_cd (x₀ + y, t₀ + s) ⟨hsub'.1, hsub'.2⟩).comp (x₀ + y)
          (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num)
      have hux2' : ContDiffAt ℝ 2 (fun x ↦ u x (t₀ + s)) (x₀ + realToEuclFin1 y 0) := by
        rwa [realToEuclFin1_apply]
      have hhess := shifted_slice_hessian_eq
        (y := realToEuclFin1 y) (s := s) (x₀ := x₀) (t₀ := t₀) hux2'
      rw [realToEuclFin1_apply] at hhess
      dsimp only [w]
      rw [deriv2_shift_add hux2, ← hhess]
      exact abs_hessian_single_le
        (hsch_γ_xx (realToEuclFin1 y, s) (hbox_14 y (Set.Ioo_subset_Icc_self hy) s hs)))
  have hbox_prop : ∀ z ∈ parCyl (n := 1) (1 / 4),
      z.1 0 ∈ Set.Icc (-(1 / 4) : ℝ) (1 / 4) ∧ z.2 ∈ Set.Icc (-(1 / 16) : ℝ) 0 ∧
      deriv (fun y ↦ w y z.2) (z.1 0) =
        gradient (fun y ↦ u (x₀ + y 0) (t₀ + z.2)) z.1 0 := fun z hz ↦ by
    have hux_d := (shifted_slice_cd_x hu_cd hx₀_sub ht₀_1 ht₀_T
      (closedBall_subset_ball (by norm_num) hz.1)
      ⟨by linarith [hz.2.1], hz.2.2⟩).differentiableAt (by norm_num)
    refine ⟨abs_le.mp (by rw [← euclFin1_norm_eq_abs]; exact mem_closedBall_zero_iff.mp hz.1),
      ⟨by linarith [hz.2.1], hz.2.2⟩, ?_⟩
    rw [shifted_slice_gradient_eq hux_d]
    exact deriv_shift_add hux_d
  refine ⟨fun z₁ h1 z₂ h2 ↦ ?_, fun z₁ h1 z₂ h2 ↦ ?_⟩
  · obtain ⟨hx1, ht1, _⟩ := hbox_prop z₁ h1
    obtain ⟨hx2, ht2, _⟩ := hbox_prop z₂ h2
    rw [parabolicDist_fin1_eq_dist_ofCoords]
    exact (hinterp (z₁.1 0) hx1 z₁.2 ht1 (z₂.1 0) hx2 z₂.2 ht2).1
  · obtain ⟨hx1, ht1, hwx1⟩ := hbox_prop z₁ h1
    obtain ⟨hx2, ht2, hwx2⟩ := hbox_prop z₂ h2
    rw [← hwx1, ← hwx2, parabolicDist_fin1_eq_dist_ofCoords]
    calc |deriv (fun y ↦ w y z₁.2) (z₁.1 0) - deriv (fun y ↦ w y z₂.2) (z₂.1 0)|
        ≤ (2 * B₁ + 2 * B_γ + 3 * B_γ) * dist (ParabolicSpaceTime.ofCoords (z₁.1 0) z₁.2)
            (ParabolicSpaceTime.ofCoords (z₂.1 0) z₂.2) ^ (α : ℝ) :=
          (hinterp (z₁.1 0) hx1 z₁.2 ht1 (z₂.1 0) hx2 z₂.2 ht2).2
      _ = (2 * B₁ + 5 * B_γ) * dist (ParabolicSpaceTime.ofCoords (z₁.1 0) z₁.2)
            (ParabolicSpaceTime.ofCoords (z₂.1 0) z₂.2) ^ (α : ℝ) := by ring

private lemma transfer_parCyl18_to_box {R T C_int x₀ t₀ : ℝ} {α : ℝ≥0} {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hx₀_sub : Set.Icc (x₀ - 1) (x₀ + 1) ⊆ Set.Ioo (-R) R)
    (ht₀_1 : 1 ≤ t₀) (ht₀_T : t₀ ≤ T)
    (hsch_α_xx : ∀ z ∈ parCyl (n := 1) (1 / 8),
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u (x₀ + y 0) (t₀ + z.2))) z.1‖ ≤ C_int)
    (hsch_α_t : ∀ z ∈ parCyl (n := 1) (1 / 8),
      |deriv (fun τ ↦ u (x₀ + z.1 0) (t₀ + τ)) z.2| ≤ C_int)
    (hsch_α_xx_hol : ∀ z₁ ∈ parCyl (n := 1) (1 / 8), ∀ z₂ ∈ parCyl (n := 1) (1 / 8),
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u (x₀ + y 0) (t₀ + z₁.2))) z₁.1 -
          fderiv ℝ (fderiv ℝ (fun y ↦ u (x₀ + y 0) (t₀ + z₂.2))) z₂.1‖ ≤
        C_int * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hsch_α_t_hol : ∀ z₁ ∈ parCyl (n := 1) (1 / 8), ∀ z₂ ∈ parCyl (n := 1) (1 / 8),
      |deriv (fun τ ↦ u (x₀ + z₁.1 0) (t₀ + τ)) z₁.2 -
          deriv (fun τ ↦ u (x₀ + z₂.1 0) (t₀ + τ)) z₂.2| ≤
        C_int * parabolicDist z₁ z₂ ^ (α : ℝ)) :
    (∀ x ∈ Set.Icc (x₀ - 1 / 8) (x₀ + 1 / 8), ∀ t ∈ Set.Icc (t₀ - 1 / 64) t₀,
      |deriv (u x) t| ≤ C_int ∧ |deriv (deriv (fun y ↦ u y t)) x| ≤ C_int) ∧
    (∀ x₁ ∈ Set.Icc (x₀ - 1 / 8) (x₀ + 1 / 8), ∀ t₁ ∈ Set.Icc (t₀ - 1 / 64) t₀,
      ∀ x₂ ∈ Set.Icc (x₀ - 1 / 8) (x₀ + 1 / 8), ∀ t₂ ∈ Set.Icc (t₀ - 1 / 64) t₀,
        |deriv (u x₁) t₁ - deriv (u x₂) t₂| ≤
          C_int * dist (ParabolicSpaceTime.ofCoords x₁ t₁)
            (ParabolicSpaceTime.ofCoords x₂ t₂) ^ (α : ℝ) ∧
        |deriv (deriv (fun y ↦ u y t₁)) x₁ - deriv (deriv (fun y ↦ u y t₂)) x₂| ≤
          C_int * dist (ParabolicSpaceTime.ofCoords x₁ t₁)
            (ParabolicSpaceTime.ofCoords x₂ t₂) ^ (α : ℝ)) := by
  have hmem_cyl18 : ∀ x ∈ Set.Icc (x₀ - 1 / 8) (x₀ + 1 / 8), ∀ t ∈ Set.Icc (t₀ - 1 / 64) t₀,
      (realToEuclFin1 (x - x₀), t - t₀) ∈ parCyl (n := 1) (1 / 8) ∧
        deriv (fun τ ↦ u (x₀ + realToEuclFin1 (x - x₀) 0) (t₀ + τ)) (t - t₀) = deriv (u x) t ∧
        fderiv ℝ (fderiv ℝ (fun y ↦ u (x₀ + y 0) (t₀ + (t - t₀)))) (realToEuclFin1 (x - x₀))
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
          deriv (deriv (fun y ↦ u y t)) x := fun x hx t ht ↦ by
    have hm18 : (realToEuclFin1 (x - x₀), t - t₀) ∈ parCyl (n := 1) (1 / 8) :=
      ⟨mem_closedBall_zero_iff.mpr (by
        rw [realToEuclFin1.norm_map, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩),
        ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have hy1 := closedBall_subset_ball (by norm_num : (1 / 8 : ℝ) < 1) hm18.1
    have hs1 : t - t₀ ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [hm18.2.1], hm18.2.2⟩
    have hdt := deriv_shift_add
      ((shifted_slice_cd_t hu_cd hx₀_sub ht₀_1 ht₀_T hy1 hs1).differentiableAt (by norm_num))
    have hdxx := shifted_slice_hessian_eq
      ((shifted_slice_cd_x hu_cd hx₀_sub ht₀_1 ht₀_T hy1 hs1).of_le (by norm_num))
    conv at hdt => rhs; simp only [realToEuclFin1_apply, add_sub_cancel]
    conv at hdxx => rhs; simp only [realToEuclFin1_apply, add_sub_cancel]
    exact ⟨hm18, hdt, hdxx⟩
  refine ⟨fun x hx t ht ↦ ?_, fun x₁ hx₁ t₁ ht₁ x₂ hx₂ t₂ ht₂ ↦ ?_⟩
  · obtain ⟨hmem, hdt, hdxx⟩ := hmem_cyl18 x hx t ht
    refine ⟨?_, ?_⟩
    · rw [← hdt]; exact hsch_α_t (realToEuclFin1 (x - x₀), t - t₀) hmem
    · rw [← hdxx]
      exact abs_hessian_single_le (hsch_α_xx (realToEuclFin1 (x - x₀), t - t₀) hmem)
  · obtain ⟨hmem1, hdt1, hdxx1⟩ := hmem_cyl18 x₁ hx₁ t₁ ht₁
    obtain ⟨hmem2, hdt2, hdxx2⟩ := hmem_cyl18 x₂ hx₂ t₂ ht₂
    have hdist_eq : parabolicDist (realToEuclFin1 (x₁ - x₀), t₁ - t₀)
        (realToEuclFin1 (x₂ - x₀), t₂ - t₀) =
        dist (ParabolicSpaceTime.ofCoords x₁ t₁) (ParabolicSpaceTime.ofCoords x₂ t₂) := by
      rw [parabolicDist_fin1_eq_dist_ofCoords, ParabolicSpaceTime.dist_ofCoords,
        ParabolicSpaceTime.dist_ofCoords, Real.dist_eq, Real.dist_eq]
      simp [realToEuclFin1_apply]
    refine ⟨?_, ?_⟩
    · rw [← hdt1, ← hdt2, ← hdist_eq]
      exact hsch_α_t_hol (realToEuclFin1 (x₁ - x₀), t₁ - t₀) hmem1
        (realToEuclFin1 (x₂ - x₀), t₂ - t₀) hmem2
    · rw [← hdxx1, ← hdxx2, ← hdist_eq]
      exact abs_hessian_single_le (hsch_α_xx_hol (realToEuclFin1 (x₁ - x₀), t₁ - t₀) hmem1
        (realToEuclFin1 (x₂ - x₀), t₂ - t₀) hmem2)

/-- **`T`-independent interior `C^{2, α}` estimate** for Gauss curvature flow from uniform bounds
`m ≤ u ≤ M` and `|u_x| ≤ B₁` on `[-R, R] × [0, T]`. The constant `C_int > 0` depends only on
`(α, m, M, B₁)` and is independent of `(R, T, x₀, t₀)`. -/
theorem interior_c2alpha_bound_of_grad_bound {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {m M B₁ : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hB₁ : 0 ≤ B₁) :
    ∃ C_int : ℝ, 0 < C_int ∧
      ∀ {R T : ℝ} {u : ℝ → ℝ → ℝ}, 0 < R → 0 < T →
        (∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z) →
        (∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, m ≤ u x t ∧ u x t ≤ M) →
        (∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, |deriv (fun y ↦ u y t) x| ≤ B₁) →
        (∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
          -deriv (u x) t + gcfDiffusivity u x t * deriv (deriv (fun y ↦ u y t)) x = 0) →
        ∀ {x₀ t₀ : ℝ},
          Set.Icc (x₀ - 1) (x₀ + 1) ⊆ Set.Ioo (-R) R →
          1 ≤ t₀ → t₀ ≤ T →
          (∀ x ∈ Set.Icc (x₀ - 1 / 8) (x₀ + 1 / 8), ∀ t ∈ Set.Icc (t₀ - 1 / 64) t₀,
            |deriv (u x) t| ≤ C_int ∧ |deriv (deriv (fun y ↦ u y t)) x| ≤ C_int) ∧
          (∀ x₁ ∈ Set.Icc (x₀ - 1 / 8) (x₀ + 1 / 8), ∀ t₁ ∈ Set.Icc (t₀ - 1 / 64) t₀,
            ∀ x₂ ∈ Set.Icc (x₀ - 1 / 8) (x₀ + 1 / 8), ∀ t₂ ∈ Set.Icc (t₀ - 1 / 64) t₀,
              |deriv (u x₁) t₁ - deriv (u x₂) t₂| ≤
                C_int * dist (ParabolicSpaceTime.ofCoords x₁ t₁)
                  (ParabolicSpaceTime.ofCoords x₂ t₂) ^ (α : ℝ) ∧
              |deriv (deriv (fun y ↦ u y t₁)) x₁ - deriv (deriv (fun y ↦ u y t₂)) x₂| ≤
                C_int * dist (ParabolicSpaceTime.ofCoords x₁ t₁)
                  (ParabolicSpaceTime.ofCoords x₂ t₂) ^ (α : ℝ)) := by
  obtain ⟨C_half_half, hChalf_nn, hhalf_half⟩ :=
    finiteInterval_time_halfHolder_of_grad_bound_radius hm hmM hB₁ (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨K_md, hK_md⟩ := modifiedDiffusivity_lipschitz hm
  have hM_pos : 0 < M := hm.trans_le hmM
  let lam : ℝ := 1 / (M * (1 + B₁ ^ 2) ^ (3 / 2 : ℝ))
  let Lam : ℝ := 4 / m
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hLam : lam ≤ Lam := by
    dsimp only [lam, Lam]
    have hpow : (1 : ℝ) ≤ (1 + B₁ ^ 2) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith [sq_nonneg B₁]) (by norm_num)
    rw [div_le_div_iff₀ (by positivity) hm]; nlinarith
  obtain ⟨γ, C_γ, hγ_pos, hγ_lt1, _, hgrad_holder⟩ :=
    quasilinear_interior_grad_holder (n := 1) zero_lt_one hlam hLam hB₁
      (L_a := 2 * (K_md : ℝ)) (L_b := 0) (L_F := 0) (by positivity) le_rfl le_rfl
  let γ_nn : ℝ≥0 := ⟨γ, hγ_pos.le⟩
  let M_c_γ : ℝ := max (4 / m) ((K_md : ℝ) * (2 * (B₁ + C_half_half) + C_γ))
  have hMcγ_nn : 0 ≤ M_c_γ := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨C_S_γ, hCSγ_pos, hschauder_γ⟩ :=
    linear_schauder_interior_radii (n := 1) (α := γ_nn) hγ_pos hγ_lt1
      (r_in := 1 / 4) (r_out := 1 / 2) (by norm_num) (by norm_num) hlam hLam hMcγ_nn
  let B_γ : ℝ := C_S_γ * M
  let M_c_α : ℝ := max (4 / m) ((K_md : ℝ) * ((2 * M + B₁ + B_γ) + (2 * B₁ + 5 * B_γ)))
  have hMcα_nn : 0 ≤ M_c_α := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨C_S_α, hCSα_pos, hschauder_α⟩ :=
    linear_schauder_interior_radii (n := 1) (α := α) hα₀ hα₁
      (r_in := 1 / 8) (r_out := 1 / 4) (by norm_num) (by norm_num) hlam hLam hMcα_nn
  let C_int : ℝ := C_S_α * M
  refine ⟨C_int, mul_pos hCSα_pos hM_pos, ?_⟩
  intro R T u hR hT hu_cd hu_bd hu_grad hpde x₀ t₀ hx₀_sub ht₀_1 ht₀_T
  have hpde_Ioc := gcf_pde_extend_Ioc hR hT hu_cd
    (fun x hx t ht ↦ hm.trans_le (hu_bd x hx t ht).1) hpde
  let v : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun y s ↦ u (x₀ + y 0) (t₀ + s)
  have hv_cd := shifted_contDiff_ball hu_cd hx₀_sub ht₀_1 ht₀_T
  have hv_ball : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ s ∈ Set.Icc (-1 : ℝ) 0,
      (lam ≤ modifiedDiffusivity m (v y s) (gradient (fun w ↦ v w s) y 0) ∧
        modifiedDiffusivity m (v y s) (gradient (fun w ↦ v w s) y 0) ≤ Lam) ∧
      ‖gradient (fun w ↦ v w s) y‖ ≤ B₁ ∧ |v y s| ≤ M := fun y hy s hs ↦
    shifted_parab_and_grad_ball hm hmM hu_cd hu_bd hu_grad hx₀_sub ht₀_1 ht₀_T hy hs
  have hv_pde : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ s ∈ Set.Ioc (-1 : ℝ) 0,
      deriv (v y) s - modifiedDiffusivity m (v y s) (gradient (fun w ↦ v w s) y 0) *
        fderiv ℝ (fderiv ℝ (fun w ↦ v w s)) y
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 0 := fun y hy s hs ↦
    shifted_pde_ball hm hu_cd hu_bd hpde_Ioc hx₀_sub ht₀_1 ht₀_T hy hs
  have hv_grad_holder := shifted_grad_holder_apply hm hlam hK_md hgrad_holder hv_cd
    (fun y hy s hs ↦ (hv_ball y hy s hs).1) hv_pde (fun y hy s hs ↦ (hv_ball y hy s hs).2.1)
  have hparCyl12_sub : ∀ z ∈ parCyl (n := 1) (1 / 2),
      z.1 ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ∧ z.2 ∈ Set.Icc (-1 : ℝ) 0 := fun z hz ↦
    ⟨closedBall_subset_ball (by norm_num) hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  have ha_holder_γ : ∀ i j : Fin 1, HolderBoundOn (γ_nn : ℝ) (parCyl (n := 1) (1 / 2)) M_c_γ
      (fun y s ↦ modifiedDiffusivity m (v y s) (gradient (fun w ↦ v w s) y 0)) :=
    modifiedDiffusivity_holder_of hm (le_max_left _ _) (le_max_right _ _) hK_md
      (fun z₁ h1 z₂ h2 ↦
        shifted_val_holder_gamma hB₁ hChalf_nn hγ_pos hγ_lt1 hR hT hu_cd hu_bd hu_grad hpde
          hhalf_half hx₀_sub ht₀_1 ht₀_T z₁ h1 z₂ h2)
      (fun z₁ h1 z₂ h2 ↦ by
        have hpt := PiLp.norm_apply_le
          (gradient (fun w ↦ v w z₁.2) z₁.1 - gradient (fun w ↦ v w z₂.2) z₂.1) 0
        rw [PiLp.sub_apply, Real.norm_eq_abs] at hpt
        exact hpt.trans (hv_grad_holder z₁ ⟨h1.1, by linarith [h1.2.1], h1.2.2⟩
          z₂ ⟨h2.1, by linarith [h2.2.1], h2.2.2⟩))
  have hsch_γ := apply_schauder_zero_rhs hM_pos.le hMcγ_nn hschauder_γ
    (fun z hz ↦ hv_cd z (hparCyl12_sub z hz))
    (fun z hz ↦ (hv_ball z.1 (hparCyl12_sub z hz).1 z.2 (hparCyl12_sub z hz).2).1)
    ha_holder_γ
    (fun z hz ↦ hv_pde z.1 (hparCyl12_sub z hz).1 z.2
      ⟨by linarith [hz.2.1], hz.2.2⟩)
    (fun z hz ↦ (hv_ball z.1 (hparCyl12_sub z hz).1 z.2 (hparCyl12_sub z hz).2).2.2)
  obtain ⟨hval_α, hgrad_α⟩ := shifted_box_holder_alpha hα₁ hm hmM hu_cd hu_bd hu_grad
    hx₀_sub ht₀_1 ht₀_T hsch_γ.2.1 hsch_γ.2.2.1
  have hparCyl14_sub : parCyl (n := 1) (1 / 4) ⊆ parCyl (n := 1) (1 / 2) := fun z hz ↦
    ⟨closedBall_subset_closedBall (by norm_num) hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  have ha_holder_α : ∀ i j : Fin 1, HolderBoundOn (α : ℝ) (parCyl (n := 1) (1 / 4)) M_c_α
      (fun y s ↦ modifiedDiffusivity m (v y s) (gradient (fun w ↦ v w s) y 0)) :=
    modifiedDiffusivity_holder_of hm (le_max_left _ _) (le_max_right _ _) hK_md hval_α hgrad_α
  have hsch_α := apply_schauder_zero_rhs hM_pos.le hMcα_nn hschauder_α
    (fun z hz ↦ hv_cd z (hparCyl12_sub z (hparCyl14_sub hz)))
    (fun z hz ↦ (hv_ball z.1 (hparCyl12_sub z (hparCyl14_sub hz)).1
      z.2 (hparCyl12_sub z (hparCyl14_sub hz)).2).1)
    ha_holder_α
    (fun z hz ↦ hv_pde z.1 (hparCyl12_sub z (hparCyl14_sub hz)).1 z.2
      ⟨by linarith [(hparCyl14_sub hz).2.1], (hparCyl14_sub hz).2.2⟩)
    (fun z hz ↦ (hv_ball z.1 (hparCyl12_sub z (hparCyl14_sub hz)).1
      z.2 (hparCyl12_sub z (hparCyl14_sub hz)).2).2.2)
  exact transfer_parCyl18_to_box hu_cd hx₀_sub ht₀_1 ht₀_T
    hsch_α.2.1 hsch_α.2.2.1 hsch_α.2.2.2.2.1 hsch_α.2.2.2.2.2

/-- **`T`-independent global interior `C^{2, α}` patching corollary** over `[-R₀', R₀'] × [1, T]`
when `R₀' + 2 ≤ R` and `1 ≤ T`: the constant `C_patch > 0` depends only on `(α, m, M, B₁)` and is
independent of `(R, R₀', T)`. -/
theorem timeIndependent_global_c2alpha_patch {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {m M B₁ : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hB₁ : 0 ≤ B₁) :
    ∃ C_patch : ℝ, 0 < C_patch ∧
      ∀ {R R₀' T : ℝ} {u : ℝ → ℝ → ℝ}, R₀' + 2 ≤ R → 1 ≤ T →
        (∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z) →
        (∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, m ≤ u x t ∧ u x t ≤ M) →
        (∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, |deriv (fun y ↦ u y t) x| ≤ B₁) →
        (∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
          -deriv (u x) t + gcfDiffusivity u x t * deriv (deriv (fun y ↦ u y t)) x = 0) →
        (∀ x ∈ Set.Icc (-R₀') R₀', ∀ t ∈ Set.Icc 1 T,
          |deriv (u x) t| ≤ C_patch ∧ |deriv (deriv (fun y ↦ u y t)) x| ≤ C_patch) ∧
        (∀ x₁ ∈ Set.Icc (-R₀') R₀', ∀ t₁ ∈ Set.Icc 1 T,
          ∀ x₂ ∈ Set.Icc (-R₀') R₀', ∀ t₂ ∈ Set.Icc 1 T,
            |deriv (u x₁) t₁ - deriv (u x₂) t₂| ≤
              C_patch * dist (ParabolicSpaceTime.ofCoords x₁ t₁)
                (ParabolicSpaceTime.ofCoords x₂ t₂) ^ (α : ℝ) ∧
            |deriv (deriv (fun y ↦ u y t₁)) x₁ - deriv (deriv (fun y ↦ u y t₂)) x₂| ≤
              C_patch * dist (ParabolicSpaceTime.ofCoords x₁ t₁)
                (ParabolicSpaceTime.ofCoords x₂ t₂) ^ (α : ℝ)) := by
  obtain ⟨C_int, hCint_pos, hint⟩ := interior_c2alpha_bound_of_grad_bound hα₀ hα₁ hm hmM hB₁
  refine ⟨16 * C_int, by positivity, fun {R R₀' T u} hR hT hu_cd hu_bd hu_grad hpde ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hpt : ∀ x ∈ Set.Icc (-R₀') R₀', ∀ t ∈ Set.Icc 1 T,
      |deriv (u x) t| ≤ C_int ∧ |deriv (deriv (fun y ↦ u y t)) x| ≤ C_int := fun x hx t ht ↦
    (hint (by linarith [hx.1, hx.2]) hT_pos hu_cd hu_bd hu_grad hpde
      (fun y hy ↦ ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩) ht.1 ht.2).1
      x ⟨by linarith, by linarith⟩ t ⟨by linarith, le_rfl⟩
  refine ⟨fun x hx t ht ↦ ⟨(hpt x hx t ht).1.trans (by linarith),
      (hpt x hx t ht).2.trans (by linarith)⟩, fun x₁ hx₁ t₁ ht₁ x₂ hx₂ t₂ ht₂ ↦ ?_⟩
  have hR_pos : 0 < R := by linarith [hx₁.1, hx₁.2]
  by_cases hnear : |x₁ - x₂| ≤ 1 / 8 ∧ |t₁ - t₂| ≤ 1 / 64
  · let x₀ : ℝ := (x₁ + x₂) / 2
    let t₀ : ℝ := max t₁ t₂
    have hx₀_bd : -R₀' ≤ x₀ ∧ x₀ ≤ R₀' := by
      dsimp only [x₀]; exact ⟨by linarith [hx₁.1, hx₂.1], by linarith [hx₁.2, hx₂.2]⟩
    have hx_d := abs_le.mp hnear.1
    have ht_d := abs_le.mp hnear.2
    have ht₁_lb : t₀ - 1 / 64 ≤ t₁ := by
      dsimp only [t₀]
      have hmax : max t₁ t₂ ≤ t₁ + 1 / 64 := max_le (by linarith) (by linarith [ht_d.1, ht_d.2])
      linarith
    have ht₂_lb : t₀ - 1 / 64 ≤ t₂ := by
      dsimp only [t₀]
      have hmax : max t₁ t₂ ≤ t₂ + 1 / 64 := max_le (by linarith [ht_d.1, ht_d.2]) (by linarith)
      linarith
    have hres := (hint hR_pos hT_pos hu_cd hu_bd hu_grad hpde (x₀ := x₀) (t₀ := t₀)
      (fun y hy ↦ ⟨by linarith [hx₀_bd.1, hy.1], by linarith [hx₀_bd.2, hy.2]⟩)
      (le_trans ht₁.1 (le_max_left _ _)) (max_le ht₁.2 ht₂.2)).2
      x₁ ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
      t₁ ⟨ht₁_lb, le_max_left _ _⟩
      x₂ ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
      t₂ ⟨ht₂_lb, le_max_right _ _⟩
    have hd_nn : 0 ≤ dist (ParabolicSpaceTime.ofCoords x₁ t₁)
        (ParabolicSpaceTime.ofCoords x₂ t₂) ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    exact ⟨hres.1.trans (mul_le_mul_of_nonneg_right (by linarith) hd_nn),
      hres.2.trans (mul_le_mul_of_nonneg_right (by linarith) hd_nn)⟩
  · have hfar : 1 / 8 ≤ dist (ParabolicSpaceTime.ofCoords x₁ t₁)
        (ParabolicSpaceTime.ofCoords x₂ t₂) := by
      rw [ParabolicSpaceTime.dist_ofCoords, Real.dist_eq]
      by_cases hx_far : 1 / 8 < |x₁ - x₂|
      · linarith [Real.sqrt_nonneg |t₁ - t₂|]
      · have ht_far : 1 / 64 < |t₁ - t₂| :=
          by_contra fun hle ↦ hnear ⟨not_lt.mp hx_far, not_lt.mp hle⟩
        have hrt : 1 / 8 ≤ Real.sqrt |t₁ - t₂| := by
          rw [show (1 / 8 : ℝ) = Real.sqrt (1 / 64) by
            rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt ht_far.le
        linarith [abs_nonneg (x₁ - x₂)]
    have h1_le : 1 ≤ (8 : ℝ) * dist (ParabolicSpaceTime.ofCoords x₁ t₁)
        (ParabolicSpaceTime.ofCoords x₂ t₂) ^ (α : ℝ) := by
      have h1' : 1 ≤ ((8 : ℝ) * dist (ParabolicSpaceTime.ofCoords x₁ t₁)
          (ParabolicSpaceTime.ofCoords x₂ t₂)) ^ (α : ℝ) :=
        Real.one_le_rpow (by linarith) α.coe_nonneg
      rw [Real.mul_rpow (by norm_num) dist_nonneg] at h1'
      have h8_le : (8 : ℝ) ^ (α : ℝ) ≤ 8 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hα₁.le)).trans_eq
          (Real.rpow_one 8)
      exact h1'.trans (mul_le_mul_of_nonneg_right h8_le (Real.rpow_nonneg dist_nonneg _))
    have hfar_bd : ∀ {a b : ℝ}, |a| ≤ C_int → |b| ≤ C_int →
        |a - b| ≤ (16 * C_int) * dist (ParabolicSpaceTime.ofCoords x₁ t₁)
          (ParabolicSpaceTime.ofCoords x₂ t₂) ^ (α : ℝ) := fun {a b} ha hb ↦ by
      calc |a - b| ≤ |a| + |b| := abs_sub _ _
        _ ≤ (2 * C_int) * 1 := by linarith
        _ ≤ (2 * C_int) * (8 * dist (ParabolicSpaceTime.ofCoords x₁ t₁)
            (ParabolicSpaceTime.ofCoords x₂ t₂) ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = (16 * C_int) * dist (ParabolicSpaceTime.ofCoords x₁ t₁)
            (ParabolicSpaceTime.ofCoords x₂ t₂) ^ (α : ℝ) := by ring
    exact ⟨hfar_bd (hpt _ hx₁ _ ht₁).1 (hpt _ hx₂ _ ht₂).1,
      hfar_bd (hpt _ hx₁ _ ht₁).2 (hpt _ hx₂ _ ht₂).2⟩

end

end Papers.arxiv_2401_02768
