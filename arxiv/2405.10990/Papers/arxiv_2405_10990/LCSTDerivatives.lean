module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Qiao Xu, Bing-Zhao Li, "Linear canonical
   space-time transform and convolution theorems", arXiv:2405.10990 (v1),
   https://arxiv.org/abs/2405.10990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2405_10990.TransformDefs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Temporal and Spatial Derivative Properties of the LCST

This module formalizes Theorem `\ref{thm8}` (parts (1)–(4), lines 408–422) of
`arXiv:2405.10990v1`, establishing the temporal and spatial domain and frequency partial
derivative laws for the one-sided linear canonical space-time transform (LCST) across
$SL(2, \mathbb{R})$ (all $A \in SL(2, \mathbb{R})$ for parts (1) and (3), and $b \neq 0$ for
parts (2) and (4)), including the corrected frequency-derivative coefficient $d$ in part (4).

## Main results

* `Papers.arxiv_2405_10990.lcst_deriv_t`: temporal domain derivative rule
  $\mathcal{L}_A[\partial_t f](\boldsymbol{w}) = w_t e_t \mathcal{L}_A[f](\boldsymbol{w})$
  for all $A \in SL(2, \mathbb{R})$ (Theorem `\ref{thm8}`(1)).
* `Papers.arxiv_2405_10990.lcst_deriv_x`: spatial domain derivative rule
  $\mathcal{L}_A[\partial_{x_k} f](\boldsymbol{w}) =
  (w_k \mathcal{L}_A[f](\boldsymbol{w}) - a \mathcal{L}_A[x_k f](\boldsymbol{w})) (i_3 / b)$
  for $b \neq 0$ (Theorem `\ref{thm8}`(2)).
* `Papers.arxiv_2405_10990.lcst_freq_deriv_t`: temporal frequency derivative rule
  $\partial_{w_t} \mathcal{L}_A[f](\boldsymbol{w}) = -e_t \mathcal{L}_A[t f](\boldsymbol{w})$
  for all $A \in SL(2, \mathbb{R})$ (Theorem `\ref{thm8}`(3)).
* `Papers.arxiv_2405_10990.lcst_freq_deriv_x`: spatial frequency derivative rule
  $\partial_{w_k} \mathcal{L}_A[f](\boldsymbol{w}) =
  ((d w_k) \mathcal{L}_A[f](\boldsymbol{w}) - \mathcal{L}_A[x_k f](\boldsymbol{w})) (i_3 / b)$
  for $b \neq 0$ (Theorem `\ref{thm8}`(4) with the repaired coefficient $d$ replacing $a$).

## Source correspondence

* Section 3.2: Theorem `\ref{thm8}`(1)–(4) (lines 408–442 of
  `20240509.tex`).
-/

public section

namespace Papers.arxiv_2405_10990

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace MatrixGroups

/-! ### Continuous Multiplication, Norms, and Exponential Derivatives on `STA` -/

private noncomputable instance instContinuousMulSTA : ContinuousMul STA where
  continuous_mul := by
    let b := Module.finBasis ℝ STA
    have hcoord : ∀ i, Continuous (fun x : STA ↦ b.repr x i) := fun i ↦
      (b.coord i).continuous_of_finiteDimensional
    have hsum : ∀ (s : Finset (Fin (Module.finrank ℝ STA))) (g : _ → STA × STA → STA),
        (∀ i ∈ s, Continuous (g i)) → Continuous (fun p ↦ ∑ i ∈ s, g i p) := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have hrew : (fun p : STA × STA ↦ p.1 * p.2) =
        fun p : STA × STA ↦ ∑ i, ∑ j, (b.repr p.1 i * b.repr p.2 j) • (b i * b j) := by
      funext p
      conv_lhs => rw [← b.sum_repr p.1, ← b.sum_repr p.2]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, mul_comm]
    rw [hrew]
    refine hsum _ _ fun i _ ↦ hsum _ _ fun j _ ↦ ?_
    exact (((hcoord i).comp continuous_fst).mul ((hcoord j).comp continuous_snd)).smul
      continuous_const

private noncomputable def mulLeftSTA (M : STA) : STA →L[ℝ] STA :=
  (LinearMap.mulLeft ℝ M).toContinuousLinearMap

private noncomputable def mulRightSTA (N : STA) : STA →L[ℝ] STA :=
  (LinearMap.mulRight ℝ N).toContinuousLinearMap

private noncomputable def mulBilinearSTA : STA →L[ℝ] STA →L[ℝ] STA :=
  ({ toFun := mulLeftSTA
     map_add' := fun x y ↦ by
       ext z; simp [mulLeftSTA, add_mul]
     map_smul' := fun r x ↦ by
       ext z; simp [mulLeftSTA, Algebra.smul_mul_assoc] } :
    STA →ₗ[ℝ] STA →L[ℝ] STA).toContinuousLinearMap

private theorem continuous_expEt {α : Type*} [TopologicalSpace α] {θ : α → ℝ}
    (hθ : Continuous θ) : Continuous (fun a ↦ expEt (θ a)) := by
  have hrew : (fun a ↦ expEt (θ a)) =
      fun a ↦ Real.cos (θ a) • (1 : STA) + Real.sin (θ a) • eₜ := by
    funext a; exact expEt_def (θ a)
  rw [hrew]
  exact ((Real.continuous_cos.comp hθ).smul
      (continuous_const : Continuous fun _ : α ↦ (1 : STA))).add
    ((Real.continuous_sin.comp hθ).smul (continuous_const : Continuous fun _ : α ↦ eₜ))

private theorem continuous_expI3 {α : Type*} [TopologicalSpace α] {θ : α → ℝ}
    (hθ : Continuous θ) : Continuous (fun a ↦ expI3 (θ a)) := by
  have hrew : (fun a ↦ expI3 (θ a)) =
      fun a ↦ Real.cos (θ a) • (1 : STA) + Real.sin (θ a) • i₃ := by
    funext a; exact expI3_def (θ a)
  rw [hrew]
  exact ((Real.continuous_cos.comp hθ).smul
      (continuous_const : Continuous fun _ : α ↦ (1 : STA))).add
    ((Real.continuous_sin.comp hθ).smul (continuous_const : Continuous fun _ : α ↦ i₃))

private theorem norm_expEt_mul_mul_expI3 (α α' : ℝ) (h : STA) :
    ‖expEt α * h * expI3 α'‖ = ‖h‖ := by
  rw [norm_eq_staNorm, norm_eq_staNorm, staNorm_expEt_mul_mul_expI3]

private theorem norm_expEt_mul (α : ℝ) (h : STA) : ‖expEt α * h‖ = ‖h‖ := by
  simpa using norm_expEt_mul_mul_expI3 α 0 h

private theorem norm_mul_expI3 (α' : ℝ) (h : STA) : ‖h * expI3 α'‖ = ‖h‖ := by
  simpa using norm_expEt_mul_mul_expI3 0 α' h

private theorem norm_eₜ_mul (h : STA) : ‖eₜ * h‖ = ‖h‖ := by
  have he : expEt (Real.pi / 2) = eₜ := by
    simp [expEt_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [← he]
  exact norm_expEt_mul (Real.pi / 2) h

private theorem norm_mul_i₃ (h : STA) : ‖h * i₃‖ = ‖h‖ := by
  have hi : expI3 (Real.pi / 2) = i₃ := by
    simp [expI3_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [← hi]
  exact norm_mul_expI3 (Real.pi / 2) h

private theorem norm_mul_lcstKernel {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    (x w : EuclideanSpace ℝ (Fin 3)) (h : STA) :
    ‖h * lcstKernel A x w‖ = lcstScale (A 0 1) * ‖h‖ := by
  rw [lcstKernel_apply, mul_smul_comm, norm_smul, Real.norm_of_nonneg (lcstScale_pos hb).le,
    norm_mul_expI3]

private theorem norm_expEt_mul_mul_lcstKernel {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (α : ℝ)
    (x w : EuclideanSpace ℝ (Fin 3)) (h : STA) :
    ‖expEt α * h * lcstKernel A x w‖ = lcstScale (A 0 1) * ‖h‖ := by
  rw [norm_mul_lcstKernel hb, norm_expEt_mul]

private theorem hasDerivAt_expEt (α : ℝ) : HasDerivAt expEt (eₜ * expEt α) α := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos t • (1 : STA)) ((-Real.sin α) • (1 : STA)) α :=
    (Real.hasDerivAt_cos α).smul_const (1 : STA)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin t • eₜ) ((Real.cos α) • eₜ) α :=
    (Real.hasDerivAt_sin α).smul_const eₜ
  have hval : (-Real.sin α) • (1 : STA) + (Real.cos α) • eₜ = eₜ * expEt α := by
    simp only [expEt_def, mul_add, mul_smul_comm, mul_one, eₜ_mul_eₜ]
    module
  exact ((h1.add h2).congr_of_eventuallyEq (.of_forall fun t ↦ expEt_def t)).congr_deriv hval

private theorem hasDerivAt_expI3 (α : ℝ) : HasDerivAt expI3 (expI3 α * i₃) α := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos t • (1 : STA)) ((-Real.sin α) • (1 : STA)) α :=
    (Real.hasDerivAt_cos α).smul_const (1 : STA)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin t • i₃) ((Real.cos α) • i₃) α :=
    (Real.hasDerivAt_sin α).smul_const i₃
  have hval : (-Real.sin α) • (1 : STA) + (Real.cos α) • i₃ = expI3 α * i₃ := by
    simp only [expI3_def, add_mul, smul_mul_assoc, one_mul, i₃_mul_i₃]
    module
  exact ((h1.add h2).congr_of_eventuallyEq (.of_forall fun t ↦ expI3_def t)).congr_deriv hval

private theorem integral_mul_hasDerivAt_right_eq_neg_left
    {u u' v v' : ℝ → STA}
    (hu : ∀ t : ℝ, HasDerivAt u (u' t) t)
    (hv : ∀ t : ℝ, HasDerivAt v (v' t) t)
    (huv' : Integrable (fun t ↦ u t * v' t))
    (hu'v : Integrable (fun t ↦ u' t * v t))
    (huv : Integrable (fun t ↦ u t * v t)) :
    ∫ t : ℝ, u t * v' t = -∫ t : ℝ, u' t * v t :=
  integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable (L := mulBilinearSTA)
    (fun t _ ↦ hu t) (fun t _ ↦ hv t) huv' hu'v huv

private theorem continuous_lcstKernel_right (A : SL(2, ℝ)) (w : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ lcstKernel A y w) := by
  have hθ : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦
      A 0 0 / (2 * A 0 1) * ‖y‖ ^ 2 + A 1 1 / (2 * A 0 1) * ‖w‖ ^ 2 - ⟪y, w⟫ / A 0 1) := by
    fun_prop
  have hrew : (fun y : EuclideanSpace ℝ (Fin 3) ↦ lcstKernel A y w) =
      fun y ↦ lcstScale (A 0 1) • expI3
        (A 0 0 / (2 * A 0 1) * ‖y‖ ^ 2 + A 1 1 / (2 * A 0 1) * ‖w‖ ^ 2 - ⟪y, w⟫ / A 0 1) := by
    funext y; exact lcstKernel_apply A y w
  rw [hrew]
  exact (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 3) ↦ lcstScale (A 0 1)).smul
    (continuous_expI3 hθ)

private theorem integrable_expEt_mul_mul_lcstKernel {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {g : SpaceTime → STA} (hg : Integrable g) (w : SpaceTime) :
    Integrable (fun x : SpaceTime ↦ expEt (-w.1 * x.1) * g x * lcstKernel A x.2 w.2) := by
  have hcont₁ : Continuous (fun x : SpaceTime ↦ expEt (-w.1 * x.1)) :=
    continuous_expEt (by fun_prop)
  have hcont₂ : Continuous (fun x : SpaceTime ↦ lcstKernel A x.2 w.2) :=
    (continuous_lcstKernel_right A w.2).comp continuous_snd
  have haesm : AEStronglyMeasurable
      (fun x : SpaceTime ↦ expEt (-w.1 * x.1) * g x * lcstKernel A x.2 w.2) :=
    ((hcont₁.aestronglyMeasurable.mul hg.aestronglyMeasurable).mul hcont₂.aestronglyMeasurable)
  refine Integrable.mono' (hg.norm.const_mul (lcstScale (A 0 1))) haesm (.of_forall fun x ↦ ?_)
  exact le_of_eq (norm_expEt_mul_mul_lcstKernel hb (-w.1 * x.1) x.2 w.2 (g x))

private theorem integrable_expEt_mul (α : ℝ) {g : ℝ → STA} (hg : Integrable g) :
    Integrable (fun t : ℝ ↦ expEt (α * t) * g t) := by
  have hcont : Continuous (fun t : ℝ ↦ expEt (α * t)) := continuous_expEt (by fun_prop)
  refine Integrable.mono' hg.norm (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  exact le_of_eq (norm_expEt_mul (α * t) (g t))

/-! ### Theorem 8(1): Temporal Domain Partial Derivative -/

/-- Temporal domain derivative property of the LCST for all $A \in SL(2, \mathbb{R})$
(Theorem `\ref{thm8}`(1), line 412): if $f, \partial_t f \in L^1(\mathbb{R}^{3,1}, C\ell_{3,1})$
(with temporal slice integrability at $d \underline{w}$ when $b = 0$) and
$t \mapsto f(t, \underline{x})$ has derivative $\partial_t f(t, \underline{x})$ everywhere, then
$\mathcal{L}_A[\partial_t f](\boldsymbol{w}) = w_t e_t \mathcal{L}_A[f](\boldsymbol{w})
= e_t w_t \mathcal{L}_A[f](\boldsymbol{w})$. -/
theorem lcst_deriv_t (A : SL(2, ℝ)) {f dfₜ : SpaceTime → STA}
    (hf : Integrable f) (hdf : Integrable dfₜ)
    (hderiv : ∀ x : SpaceTime, HasDerivAt (fun t : ℝ ↦ f (t, x.2)) (dfₜ x) x.1)
    (w : SpaceTime)
    (hf₀ : A 0 1 = 0 → Integrable (fun t : ℝ ↦ f (t, A 1 1 • w.2)))
    (hdf₀ : A 0 1 = 0 → Integrable (fun t : ℝ ↦ dfₜ (t, A 1 1 • w.2))) :
    lcst A dfₜ w = w.1 • (eₜ * lcst A f w) := by
  by_cases hb : A 0 1 = 0
  · rw [lcst_apply_of_b_eq_zero hb, lcst_apply_of_b_eq_zero hb]
    have hfy := hf₀ hb
    have hdfy := hdf₀ hb
    have hu : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ expEt (-w.1 * s))
        ((-w.1) • (eₜ * expEt (-w.1 * t))) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ ↦ -w.1 * s) (-w.1) t := by
        simpa using (hasDerivAt_id t).const_mul (-w.1)
      have hcomp := (hasDerivAt_expEt (-w.1 * t)).scomp t hlin
      simpa [Function.comp_def, smul_eq_mul] using hcomp
    have hv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (s, A 1 1 • w.2)) (dfₜ (t, A 1 1 • w.2)) t :=
      fun t ↦ hderiv (t, A 1 1 • w.2)
    have huv' : Integrable (fun t : ℝ ↦ expEt (-w.1 * t) * dfₜ (t, A 1 1 • w.2)) :=
      integrable_expEt_mul (-w.1) hdfy
    have hu'v : Integrable (fun t : ℝ ↦
        ((-w.1) • (eₜ * expEt (-w.1 * t))) * f (t, A 1 1 • w.2)) := by
      have hrew : (fun t : ℝ ↦ ((-w.1) • (eₜ * expEt (-w.1 * t))) * f (t, A 1 1 • w.2)) =
          fun t ↦ (-w.1) • (eₜ * (expEt (-w.1 * t) * f (t, A 1 1 • w.2))) := by
        funext t
        rw [smul_mul_assoc, mul_assoc]
      rw [hrew]
      exact ((mulLeftSTA eₜ).integrable_comp (integrable_expEt_mul (-w.1) hfy)).smul (-w.1)
    have huv : Integrable (fun t : ℝ ↦ expEt (-w.1 * t) * f (t, A 1 1 • w.2)) :=
      integrable_expEt_mul (-w.1) hfy
    have hibp := integral_mul_hasDerivAt_right_eq_neg_left hu hv huv' hu'v huv
    have hinner : ∫ t : ℝ, expEt (-w.1 * t) * dfₜ (t, A 1 1 • w.2) =
        w.1 • (eₜ * ∫ t : ℝ, expEt (-w.1 * t) * f (t, A 1 1 • w.2)) := by
      rw [hibp]
      have hrew : (fun t : ℝ ↦ ((-w.1) • (eₜ * expEt (-w.1 * t))) * f (t, A 1 1 • w.2)) =
          fun t ↦ (-w.1) • (mulLeftSTA eₜ (expEt (-w.1 * t) * f (t, A 1 1 • w.2))) := by
        funext t
        simp [mulLeftSTA, mul_assoc]
      rw [hrew, integral_smul, (mulLeftSTA eₜ).integral_comp_comm huv]
      simp only [mulLeftSTA, LinearMap.coe_toContinuousLinearMap', LinearMap.mulLeft_apply,
        neg_smul, neg_neg]
    let K : STA := expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)
    have hR1 : ∫ t : ℝ, expEt (-w.1 * t) * dfₜ (t, A 1 1 • w.2) * K =
        (∫ t : ℝ, expEt (-w.1 * t) * dfₜ (t, A 1 1 • w.2)) * K :=
      (mulRightSTA K).integral_comp_comm huv'
    have hR2 : ∫ t : ℝ, expEt (-w.1 * t) * f (t, A 1 1 • w.2) * K =
        (∫ t : ℝ, expEt (-w.1 * t) * f (t, A 1 1 • w.2)) * K :=
      (mulRightSTA K).integral_comp_comm huv
    change (|A 1 1| ^ (3 / 2 : ℝ)) • (∫ t : ℝ, expEt (-w.1 * t) * dfₜ (t, A 1 1 • w.2) * K) =
      w.1 • (eₜ * ((|A 1 1| ^ (3 / 2 : ℝ)) •
        ∫ t : ℝ, expEt (-w.1 * t) * f (t, A 1 1 • w.2) * K))
    rw [hR1, hR2, hinner, smul_mul_assoc, mul_assoc, Algebra.mul_smul_comm, smul_comm w.1]
  · rw [lcst_apply_of_b_ne_zero hb, lcst_apply_of_b_ne_zero hb]
    have hint_df : Integrable
        (fun x : SpaceTime ↦ expEt (-w.1 * x.1) * dfₜ x * lcstKernel A x.2 w.2) :=
      integrable_expEt_mul_mul_lcstKernel hb hdf w
    have hint_f : Integrable
        (fun x : SpaceTime ↦ expEt (-w.1 * x.1) * f x * lcstKernel A x.2 w.2) :=
      integrable_expEt_mul_mul_lcstKernel hb hf w
    have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin 3),
        ∫ t : ℝ, expEt (-w.1 * t) * dfₜ (t, y) * lcstKernel A y w.2 =
          w.1 • (eₜ * ∫ t : ℝ, expEt (-w.1 * t) * f (t, y) * lcstKernel A y w.2) := by
      filter_upwards [hf.prod_left_ae, hdf.prod_left_ae] with y hfy hdfy
      have hu : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ expEt (-w.1 * s))
          ((-w.1) • (eₜ * expEt (-w.1 * t))) t := by
        intro t
        have hlin : HasDerivAt (fun s : ℝ ↦ -w.1 * s) (-w.1) t := by
          simpa using (hasDerivAt_id t).const_mul (-w.1)
        have hcomp := (hasDerivAt_expEt (-w.1 * t)).scomp t hlin
        simpa [Function.comp_def, smul_eq_mul] using hcomp
      have hv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (s, y)) (dfₜ (t, y)) t :=
        fun t ↦ hderiv (t, y)
      have huv' : Integrable (fun t : ℝ ↦ expEt (-w.1 * t) * dfₜ (t, y)) :=
        integrable_expEt_mul (-w.1) hdfy
      have hu'v : Integrable (fun t : ℝ ↦ ((-w.1) • (eₜ * expEt (-w.1 * t))) * f (t, y)) := by
        have hrew : (fun t : ℝ ↦ ((-w.1) • (eₜ * expEt (-w.1 * t))) * f (t, y)) =
            fun t ↦ (-w.1) • (eₜ * (expEt (-w.1 * t) * f (t, y))) := by
          funext t
          rw [smul_mul_assoc, mul_assoc]
        rw [hrew]
        exact ((mulLeftSTA eₜ).integrable_comp (integrable_expEt_mul (-w.1) hfy)).smul (-w.1)
      have huv : Integrable (fun t : ℝ ↦ expEt (-w.1 * t) * f (t, y)) :=
        integrable_expEt_mul (-w.1) hfy
      have hibp := integral_mul_hasDerivAt_right_eq_neg_left hu hv huv' hu'v huv
      have hinner : ∫ t : ℝ, expEt (-w.1 * t) * dfₜ (t, y) =
          w.1 • (eₜ * ∫ t : ℝ, expEt (-w.1 * t) * f (t, y)) := by
        rw [hibp]
        have hrew : (fun t : ℝ ↦ ((-w.1) • (eₜ * expEt (-w.1 * t))) * f (t, y)) =
            fun t ↦ (-w.1) • (mulLeftSTA eₜ (expEt (-w.1 * t) * f (t, y))) := by
          funext t
          simp [mulLeftSTA, mul_assoc]
        rw [hrew, integral_smul, (mulLeftSTA eₜ).integral_comp_comm huv]
        simp only [mulLeftSTA, LinearMap.coe_toContinuousLinearMap', LinearMap.mulLeft_apply,
          neg_smul, neg_neg]
      have hR1 : ∫ t : ℝ, expEt (-w.1 * t) * dfₜ (t, y) * lcstKernel A y w.2 =
          (∫ t : ℝ, expEt (-w.1 * t) * dfₜ (t, y)) * lcstKernel A y w.2 :=
        (mulRightSTA (lcstKernel A y w.2)).integral_comp_comm huv'
      have hR2 : ∫ t : ℝ, expEt (-w.1 * t) * f (t, y) * lcstKernel A y w.2 =
          (∫ t : ℝ, expEt (-w.1 * t) * f (t, y)) * lcstKernel A y w.2 :=
        (mulRightSTA (lcstKernel A y w.2)).integral_comp_comm huv
      rw [hR1, hR2, hinner, smul_mul_assoc, mul_assoc]
    rw [Measure.volume_eq_prod, integral_prod_symm _ hint_df, integral_prod_symm _ hint_f]
    rw [integral_congr_ae hae, integral_smul]
    congr 1
    exact (mulLeftSTA eₜ).integral_comp_comm hint_f.integral_prod_right

/-! ### Theorem 8(3): Temporal Frequency Partial Derivative -/

/-- Temporal frequency derivative property of the LCST for all $A \in SL(2, \mathbb{R})$
(Theorem `\ref{thm8}`(3), line 418): if $f, t f \in L^1(\mathbb{R}^{3,1}, C\ell_{3,1})$ (with
temporal slice integrability at $d \underline{w}$ when $b = 0$), then
$\partial_{w_t} \mathcal{L}_A[f](\boldsymbol{w}) = -e_t \mathcal{L}_A[t f](\boldsymbol{w})$. -/
theorem lcst_freq_deriv_t (A : SL(2, ℝ)) {f : SpaceTime → STA}
    (hf : Integrable f) (htf : Integrable (fun x : SpaceTime ↦ x.1 • f x))
    (w : SpaceTime)
    (hf₀ : A 0 1 = 0 → Integrable (fun t : ℝ ↦ f (t, A 1 1 • w.2)))
    (htf₀ : A 0 1 = 0 → Integrable (fun t : ℝ ↦ t • f (t, A 1 1 • w.2))) :
    HasDerivAt (fun wₜ : ℝ ↦ lcst A f (wₜ, w.2))
      (-(eₜ * lcst A (fun x ↦ x.1 • f x) w)) w.1 := by
  by_cases hb : A 0 1 = 0
  · let K : STA := expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)
    let F : ℝ → ℝ → STA := fun wₜ t ↦ expEt (-wₜ * t) * f (t, A 1 1 • w.2) * K
    let F' : ℝ → ℝ → STA :=
      fun wₜ t ↦ -(eₜ * (expEt (-wₜ * t) * (t • f (t, A 1 1 • w.2)) * K))
    let bound : ℝ → ℝ := fun t ↦ ‖t • f (t, A 1 1 • w.2)‖
    have hfy := hf₀ hb
    have htfy := htf₀ hb
    have hF_meas : ∀ᶠ wₜ in 𝓝 w.1, AEStronglyMeasurable (F wₜ) := by
      refine Filter.Eventually.of_forall fun wₜ ↦ ?_
      exact ((mulRightSTA K).integrable_comp
        (integrable_expEt_mul (-wₜ) hfy)).aestronglyMeasurable
    have hF_int : Integrable (F w.1) :=
      (mulRightSTA K).integrable_comp (integrable_expEt_mul (-w.1) hfy)
    have hF'_int : Integrable (F' w.1) := by
      have hbase := (mulRightSTA K).integrable_comp (integrable_expEt_mul (-w.1) htfy)
      exact ((mulLeftSTA (-eₜ)).integrable_comp hbase).congr (.of_forall fun t ↦ by
        simp [F', mulLeftSTA, mulRightSTA])
    have h_bound : ∀ᵐ t : ℝ, ∀ wₜ ∈ (Set.univ : Set ℝ), ‖F' wₜ t‖ ≤ bound t := by
      refine Filter.Eventually.of_forall fun t wₜ _ ↦ ?_
      dsimp only [F', bound, K]
      rw [norm_neg, norm_eₜ_mul, norm_expEt_mul_mul_expI3]
    have h_diff : ∀ᵐ t : ℝ, ∀ wₜ ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun s ↦ F s t) (F' wₜ t) wₜ := by
      refine Filter.Eventually.of_forall fun t wₜ _ ↦ ?_
      have hlin : HasDerivAt (fun s : ℝ ↦ -s * t) (-t) wₜ := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) wₜ := (hasDerivAt_id wₜ).neg
        simpa using h1.mul_const t
      have hexp : HasDerivAt (fun s : ℝ ↦ expEt (-s * t))
          ((-t) • (eₜ * expEt (-wₜ * t))) wₜ := by
        have hcomp := (hasDerivAt_expEt (-wₜ * t)).scomp wₜ hlin
        simpa [Function.comp_def, smul_eq_mul] using hcomp
      have hmul := (mulRightSTA (f (t, A 1 1 • w.2) * K)).hasFDerivAt.comp_hasDerivAt wₜ hexp
      refine (hmul.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp [F, mulRightSTA, mul_assoc]
      · simp only [mulRightSTA, LinearMap.coe_toContinuousLinearMap', LinearMap.mulRight_apply,
          F']
        simp only [neg_mul, neg_smul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    have hmain := ((hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem hF_meas hF_int
      hF'_int.aestronglyMeasurable h_bound htfy.norm h_diff).2).const_smul (|A 1 1| ^ (3 / 2 : ℝ))
    have hderiv_val : (|A 1 1| ^ (3 / 2 : ℝ)) • ∫ t : ℝ, F' w.1 t =
        -(eₜ * lcst A (fun x ↦ x.1 • f x) w) := by
      rw [lcst_apply_of_b_eq_zero hb]
      have hbase := (mulRightSTA K).integrable_comp (integrable_expEt_mul (-w.1) htfy)
      have hcomm := (mulLeftSTA (-eₜ)).integral_comp_comm hbase
      have hF'eq : ∫ t : ℝ, F' w.1 t = -(eₜ * ∫ t : ℝ, expEt (-w.1 * t) *
          (t • f (t, A 1 1 • w.2)) * K) := by
        simpa [F', mulLeftSTA, mulRightSTA] using hcomm
      rw [hF'eq, smul_neg, Algebra.mul_smul_comm]
    exact (hmain.congr_of_eventuallyEq (.of_forall fun wₜ ↦
      lcst_apply_of_b_eq_zero hb f (wₜ, w.2))).congr_deriv hderiv_val
  · let F : ℝ → SpaceTime → STA := fun wₜ x ↦ expEt (-wₜ * x.1) * f x * lcstKernel A x.2 w.2
    let F' : ℝ → SpaceTime → STA :=
      fun wₜ x ↦ -(eₜ * (expEt (-wₜ * x.1) * (x.1 • f x) * lcstKernel A x.2 w.2))
    let bound : SpaceTime → ℝ := fun x ↦ lcstScale (A 0 1) * ‖x.1 • f x‖
    have hF_meas : ∀ᶠ wₜ in 𝓝 w.1, AEStronglyMeasurable (F wₜ) := by
      refine Filter.Eventually.of_forall fun wₜ ↦ ?_
      exact (integrable_expEt_mul_mul_lcstKernel hb hf (wₜ, w.2)).aestronglyMeasurable
    have hF_int : Integrable (F w.1) := integrable_expEt_mul_mul_lcstKernel hb hf w
    have hF'_int : Integrable (F' w.1) := by
      have hbase := integrable_expEt_mul_mul_lcstKernel hb htf w
      exact ((mulLeftSTA (-eₜ)).integrable_comp hbase).congr (.of_forall fun x ↦ by
        simp [F', mulLeftSTA])
    have h_bound : ∀ᵐ x : SpaceTime, ∀ wₜ ∈ (Set.univ : Set ℝ), ‖F' wₜ x‖ ≤ bound x := by
      refine Filter.Eventually.of_forall fun x wₜ _ ↦ ?_
      dsimp only [F', bound]
      rw [norm_neg, norm_eₜ_mul, norm_expEt_mul_mul_lcstKernel hb]
    have h_diff : ∀ᵐ x : SpaceTime, ∀ wₜ ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun s ↦ F s x) (F' wₜ x) wₜ := by
      refine Filter.Eventually.of_forall fun x wₜ _ ↦ ?_
      have hlin : HasDerivAt (fun s : ℝ ↦ -s * x.1) (-x.1) wₜ := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) wₜ := (hasDerivAt_id wₜ).neg
        simpa using h1.mul_const x.1
      have hexp : HasDerivAt (fun s : ℝ ↦ expEt (-s * x.1))
          ((-x.1) • (eₜ * expEt (-wₜ * x.1))) wₜ := by
        have hcomp := (hasDerivAt_expEt (-wₜ * x.1)).scomp wₜ hlin
        simpa [Function.comp_def, smul_eq_mul] using hcomp
      have hmul := (mulRightSTA (f x * lcstKernel A x.2 w.2)).hasFDerivAt.comp_hasDerivAt wₜ hexp
      refine (hmul.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp [F, mulRightSTA, mul_assoc]
      · simp only [mulRightSTA, LinearMap.coe_toContinuousLinearMap', LinearMap.mulRight_apply,
          F']
        simp only [neg_mul, neg_smul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem hF_meas hF_int
      hF'_int.aestronglyMeasurable h_bound (htf.norm.const_mul (lcstScale (A 0 1))) h_diff).2
    have hfun : (fun wₜ : ℝ ↦ lcst A f (wₜ, w.2)) = fun wₜ ↦ ∫ x : SpaceTime, F wₜ x := by
      funext wₜ; exact lcst_apply_of_b_ne_zero hb f (wₜ, w.2)
    have hderiv_val : ∫ x : SpaceTime, F' w.1 x = -(eₜ * lcst A (fun x ↦ x.1 • f x) w) := by
      rw [lcst_apply_of_b_ne_zero hb]
      have hbase := integrable_expEt_mul_mul_lcstKernel hb htf w
      have hcomm := (mulLeftSTA (-eₜ)).integral_comp_comm hbase
      simpa [F', mulLeftSTA] using hcomm
    rw [← hfun, hderiv_val] at hmain
    exact hmain

/-! ### Coordinate Splitting and Spatial Kernel Derivatives along Coordinate $k$ -/

private noncomputable def coordBase (k : Fin 3) (z : Fin 2 → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k).symm (0, z))

private noncomputable def coordLine (k : Fin 3) (z : Fin 2 → ℝ) (r : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  coordBase k z + r • EuclideanSpace.single k 1

private theorem coordLine_apply_self (k : Fin 3) (z : Fin 2 → ℝ) (r : ℝ) :
    (coordLine k z r).ofLp k = r := by
  simp [coordLine, coordBase, MeasurableEquiv.piFinSuccAbove_symm_apply]

private theorem coordLine_eq_symm (k : Fin 3) (z : Fin 2 → ℝ) (r : ℝ) :
    coordLine k z r =
      WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k).symm (r, z)) := by
  ext i
  by_cases hik : i = k
  · subst hik
    simp [coordLine_apply_self, MeasurableEquiv.piFinSuccAbove_symm_apply]
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := i) (y := k) hik
    rw [← hj]
    simp only [coordLine, coordBase, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_apply_succAbove, PiLp.single_apply, Fin.succAbove_ne, ↓reduceIte,
      smul_eq_mul, mul_zero, add_zero]

private noncomputable def coordSplit (k : Fin 3) :
    SpaceTime ≃ᵐ (ℝ × (Fin 2 → ℝ)) × ℝ where
  toFun x := ((x.1, k.removeNth x.2.ofLp), x.2.ofLp k)
  invFun p := (p.1.1, coordLine k p.1.2 p.2)
  left_inv x := by
    dsimp only
    ext
    · rfl
    · rw [coordLine_eq_symm, WithLp.ofLp_toLp]
      have h2 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k) x.2.ofLp =
          (x.2.ofLp k, k.removeNth x.2.ofLp) := rfl
      rw [← h2, MeasurableEquiv.symm_apply_apply]
  right_inv p := by
    rcases p with ⟨⟨t, z⟩, r⟩
    dsimp only
    ext j
    · rfl
    · rw [coordLine_eq_symm, WithLp.ofLp_toLp]
      have h := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k).apply_symm_apply (r, z)
      exact congrFun (congrArg Prod.snd h) j
    · exact coordLine_apply_self k z r
  measurable_toFun := by
    have hof : Measurable (fun x : SpaceTime ↦ x.2.ofLp) :=
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.comp measurable_snd
    have hpi := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k).measurable.comp hof
    exact (measurable_fst.prodMk (measurable_snd.comp hpi)).prodMk (measurable_fst.comp hpi)
  measurable_invFun := by
    have hline : Measurable (fun p : (ℝ × (Fin 2 → ℝ)) × ℝ ↦ coordLine k p.1.2 p.2) := by
      have heq : (fun p : (ℝ × (Fin 2 → ℝ)) × ℝ ↦ coordLine k p.1.2 p.2) =
          fun p ↦ WithLp.toLp 2
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k).symm (p.2, p.1.2)) := by
        funext p; exact coordLine_eq_symm k p.1.2 p.2
      rw [heq]
      exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k).symm.measurable.comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact (measurable_fst.comp measurable_fst).prodMk hline

private theorem coordSplit_symm_apply (k : Fin 3) (q : ℝ × (Fin 2 → ℝ)) (r : ℝ) :
    (coordSplit k).symm (q, r) = (q.1, coordLine k q.2 r) := rfl

private theorem volume_preserving_coordSplit (k : Fin 3) :
    MeasurePreserving (coordSplit k) := by
  let eOf : EuclideanSpace ℝ (Fin 3) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hmpOf : MeasurePreserving eOf :=
    ⟨eOf.measurable, (PiLp.volume_preserving_ofLp (Fin 3)).map_eq⟩
  let e₁ : SpaceTime ≃ᵐ ℝ × (ℝ × (Fin 2 → ℝ)) :=
    (MeasurableEquiv.refl ℝ).prodCongr
      (eOf.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k))
  let e₂ : ℝ × (ℝ × (Fin 2 → ℝ)) ≃ᵐ (ℝ × (Fin 2 → ℝ)) × ℝ :=
    ((MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (Fin 2 → ℝ)))).trans
      MeasurableEquiv.prodAssoc).trans MeasurableEquiv.prodComm
  have heq : coordSplit k = e₁.trans e₂ := by ext x <;> rfl
  have hmp₁ : MeasurePreserving e₁ :=
    (MeasurePreserving.id volume).prod
      (hmpOf.trans (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k))
  have hmp₂ : MeasurePreserving e₂ :=
    (((MeasureTheory.measurePreserving_prodAssoc volume volume volume).symm.trans
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id volume))).trans
      (MeasureTheory.measurePreserving_prodAssoc volume volume volume)).trans
      Measure.measurePreserving_swap
  rw [heq]
  exact hmp₁.trans hmp₂

private theorem hasDerivAt_inner_line (k : Fin 3) (y₀ v : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪y₀ + s • EuclideanSpace.single k 1, v⟫) (v.ofLp k) r := by
  have hrew : (fun s : ℝ ↦ ⟪y₀ + s • EuclideanSpace.single k 1, v⟫) =
      fun s : ℝ ↦ ⟪y₀, v⟫ + v.ofLp k * s := by
    funext s
    rw [inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp only [starRingEnd_apply, star_one, one_mul]
    ring
  rw [hrew]
  simpa using ((hasDerivAt_id r).const_mul (v.ofLp k)).const_add ⟪y₀, v⟫

private theorem hasDerivAt_normSq_line (k : Fin 3) (y₀ : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖y₀ + s • EuclideanSpace.single k 1‖ ^ 2)
      (2 * (y₀ + r • EuclideanSpace.single k 1).ofLp k) r := by
  have hrew : (fun s : ℝ ↦ ‖y₀ + s • EuclideanSpace.single k 1‖ ^ 2) =
      fun s : ℝ ↦ ‖y₀‖ ^ 2 + (2 * y₀.ofLp k) * s + s * s := by
    funext s
    rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, PiLp.norm_single]
    simp only [Real.norm_eq_abs, abs_one, mul_one, starRingEnd_apply, star_trivial, sq]
    ring
  rw [hrew]
  have h1 : HasDerivAt (fun s : ℝ ↦ ‖y₀‖ ^ 2 + (2 * y₀.ofLp k) * s) (2 * y₀.ofLp k) r := by
    simpa using ((hasDerivAt_id r).const_mul (2 * y₀.ofLp k)).const_add (‖y₀‖ ^ 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ s * s) (1 * r + r * 1) r :=
    (hasDerivAt_id r).mul (hasDerivAt_id r)
  have h1k : (EuclideanSpace.single k (1 : ℝ)).ofLp k = 1 := by simp
  refine (h1.add h2).congr_deriv ?_
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1k]
  ring

private theorem hasDerivAt_lcstKernel_left {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (k : Fin 3)
    (y₀ w₂ : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ lcstKernel A (y₀ + s • EuclideanSpace.single k 1) w₂)
      (lcstKernel A (y₀ + r • EuclideanSpace.single k 1) w₂ *
        (((A 0 0 * (y₀ + r • EuclideanSpace.single k 1).ofLp k - w₂.ofLp k) / A 0 1) • i₃)) r := by
  let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ y₀ + s • EuclideanSpace.single k 1
  let θ : ℝ → ℝ := fun s ↦
    A 0 0 / (2 * A 0 1) * ‖y s‖ ^ 2 + A 1 1 / (2 * A 0 1) * ‖w₂‖ ^ 2 - ⟪y s, w₂⟫ / A 0 1
  have hθ : HasDerivAt θ ((A 0 0 * (y r).ofLp k - w₂.ofLp k) / A 0 1) r := by
    have h1 := (hasDerivAt_normSq_line k y₀ r).const_mul (A 0 0 / (2 * A 0 1))
    have h2 := (hasDerivAt_inner_line k y₀ w₂ r).div_const (A 0 1)
    refine ((h1.add_const (A 1 1 / (2 * A 0 1) * ‖w₂‖ ^ 2)).sub h2).congr_deriv ?_
    dsimp only [y]
    field_simp [hb]
  have hexp := (hasDerivAt_expI3 (θ r)).scomp r hθ
  have hsmul := hexp.const_smul (lcstScale (A 0 1))
  refine (hsmul.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · exact lcstKernel_apply A (y s) w₂
  · simp only [lcstKernel_apply, y, θ, smul_mul_assoc, mul_smul_comm]
    rw [smul_comm (lcstScale (A 0 1))]

private theorem hasDerivAt_lcstKernel_right {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (k : Fin 3)
    (x₂ w₂ : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ lcstKernel A x₂ (w₂ + (s - w₂.ofLp k) • EuclideanSpace.single k 1))
      (lcstKernel A x₂ (w₂ + (r - w₂.ofLp k) • EuclideanSpace.single k 1) *
        (((A 1 1 * r - x₂.ofLp k) / A 0 1) • i₃)) r := by
  let w₀ : EuclideanSpace ℝ (Fin 3) := w₂ - w₂.ofLp k • EuclideanSpace.single k 1
  let w_line : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ w₂ + (s - w₂.ofLp k) • EuclideanSpace.single k 1
  have hw_eq : ∀ s : ℝ, w_line s = w₀ + s • EuclideanSpace.single k 1 := by
    intro s; dsimp only [w_line, w₀]; module
  have hw_k : ∀ s : ℝ, (w₀ + s • EuclideanSpace.single k 1).ofLp k = s := by
    intro s; simp [w₀]
  let θ : ℝ → ℝ := fun s ↦
    A 0 0 / (2 * A 0 1) * ‖x₂‖ ^ 2 +
      A 1 1 / (2 * A 0 1) * ‖w₀ + s • EuclideanSpace.single k 1‖ ^ 2 -
      ⟪w₀ + s • EuclideanSpace.single k 1, x₂⟫ / A 0 1
  have hθ : HasDerivAt θ ((A 1 1 * r - x₂.ofLp k) / A 0 1) r := by
    have h1 := (hasDerivAt_normSq_line k w₀ r).const_mul (A 1 1 / (2 * A 0 1))
    have h2 := (hasDerivAt_inner_line k w₀ x₂ r).div_const (A 0 1)
    refine ((h1.const_add (A 0 0 / (2 * A 0 1) * ‖x₂‖ ^ 2)).sub h2).congr_deriv ?_
    rw [hw_k r]
    field_simp [hb]
  have hexp := (hasDerivAt_expI3 (θ r)).scomp r hθ
  have hsmul := hexp.const_smul (lcstScale (A 0 1))
  refine (hsmul.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · have hwk : w₂ + (s - w₂.ofLp k) • EuclideanSpace.single k 1 =
        w₀ + s • EuclideanSpace.single k 1 := hw_eq s
    simp only [lcstKernel_apply, θ, real_inner_comm, hwk]
    rfl
  · simp only [lcstKernel_apply, θ, real_inner_comm, smul_mul_assoc, mul_smul_comm]
    rw [smul_comm (lcstScale (A 0 1)), ← hw_eq r]

private theorem integrable_mul_lcstKernel_line {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (k : Fin 3)
    (w₂ : EuclideanSpace ℝ (Fin 3)) (z' : Fin 2 → ℝ) {g : ℝ → STA} (hg : Integrable g) :
    Integrable (fun r : ℝ ↦ g r * lcstKernel A (coordLine k z' r) w₂) := by
  have hline_cont : Continuous (coordLine k z') := by
    rw [show coordLine k z' = fun r ↦ coordBase k z' + r • EuclideanSpace.single k 1 from rfl]
    fun_prop
  have hcont : Continuous (fun r : ℝ ↦ lcstKernel A (coordLine k z' r) w₂) :=
    (continuous_lcstKernel_right A w₂).comp hline_cont
  refine Integrable.mono' (hg.norm.const_mul (lcstScale (A 0 1)))
    (hg.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (.of_forall fun r ↦ ?_)
  exact le_of_eq (norm_mul_lcstKernel hb (coordLine k z' r) w₂ (g r))

private theorem integral_linComb_mul_right {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c₁ c₂ : ℝ) {g₁ g₂ : α → STA} (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ) (d : STA) :
    ∫ a : α, (c₁ • g₁ a - c₂ • g₂ a) * d ∂μ =
      (c₁ • (∫ a : α, g₁ a ∂μ) - c₂ • (∫ a : α, g₂ a ∂μ)) * d := by
  have hsub : Integrable (fun a : α ↦ c₁ • g₁ a - c₂ • g₂ a) μ :=
    (hg₁.smul c₁).sub (hg₂.smul c₂)
  have hcomm := (mulRightSTA d).integral_comp_comm hsub
  simp only [mulRightSTA, LinearMap.coe_toContinuousLinearMap', LinearMap.mulRight_apply] at hcomm
  rw [hcomm]
  congr 1
  exact (integral_sub (hg₁.smul c₁) (hg₂.smul c₂)).trans
    (by simp only [Pi.smul_apply, integral_smul])

private theorem scalar_sub_smul (a r w b : ℝ) (X : STA) :
    ((a * r - w) / b) • X = (1 / b) • (a • (r • X) - w • X) := by
  rw [smul_smul, ← sub_smul, smul_smul]
  congr 1
  ring

private theorem neg_scalar_sub_smul (a r w b : ℝ) (X : STA) :
    -(((a * r - w) / b) • X) = (1 / b) • (w • X - a • (r • X)) := by
  rw [← neg_smul, smul_smul, ← sub_smul, smul_smul]
  congr 1
  ring

/-! ### Theorem 8(2): Spatial Domain Partial Derivative -/

/-- Spatial domain derivative property of the LCST (Theorem `\ref{thm8}`(2), line 415):
for $b \neq 0$, $k \in \{0, 1, 2\}$, and
$f, \partial_{x_k} f, x_k f \in L^1(\mathbb{R}^{3,1}, C\ell_{3,1})$
where $f$ is differentiable along the $k$-th spatial coordinate everywhere,
$\mathcal{L}_A[\partial_{x_k} f](\boldsymbol{w}) =
(w_k \mathcal{L}_A[f](\boldsymbol{w}) - a \mathcal{L}_A[x_k f](\boldsymbol{w})) (i_3 / b)$. -/
theorem lcst_deriv_x {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (k : Fin 3) {f dfₓ : SpaceTime → STA}
    (hf : Integrable f) (hdf : Integrable dfₓ)
    (hxf : Integrable (fun x : SpaceTime ↦ x.2 k • f x))
    (hderiv : ∀ x : SpaceTime,
      HasDerivAt (fun r : ℝ ↦ f (x.1, x.2 + (r - x.2 k) • EuclideanSpace.single k 1))
        (dfₓ x) (x.2 k))
    (w : SpaceTime) :
    lcst A dfₓ w =
      (w.2 k • lcst A f w - A 0 0 • lcst A (fun x ↦ x.2 k • f x) w) * ((1 / A 0 1) • i₃) := by
  rw [lcst_apply_of_b_ne_zero hb, lcst_apply_of_b_ne_zero hb, lcst_apply_of_b_ne_zero hb]
  let Gdf : SpaceTime → STA := fun x ↦ expEt (-w.1 * x.1) * dfₓ x * lcstKernel A x.2 w.2
  let Gf : SpaceTime → STA := fun x ↦ expEt (-w.1 * x.1) * f x * lcstKernel A x.2 w.2
  let Gxf : SpaceTime → STA :=
    fun x ↦ expEt (-w.1 * x.1) * (x.2 k • f x) * lcstKernel A x.2 w.2
  have hGdf : Integrable Gdf := integrable_expEt_mul_mul_lcstKernel hb hdf w
  have hGf : Integrable Gf := integrable_expEt_mul_mul_lcstKernel hb hf w
  have hGxf : Integrable Gxf := integrable_expEt_mul_mul_lcstKernel hb hxf w
  let e := coordSplit k
  have hmp : MeasurePreserving e := volume_preserving_coordSplit k
  have hme : MeasurableEmbedding e.symm := e.symm.measurableEmbedding
  have hf_sp : Integrable (fun p : (ℝ × (Fin 2 → ℝ)) × ℝ ↦ f (e.symm p)) :=
    (hmp.symm.integrable_comp_emb hme).mpr hf
  have hdf_sp : Integrable (fun p : (ℝ × (Fin 2 → ℝ)) × ℝ ↦ dfₓ (e.symm p)) :=
    (hmp.symm.integrable_comp_emb hme).mpr hdf
  have hxf_sp : Integrable (fun p : (ℝ × (Fin 2 → ℝ)) × ℝ ↦ (e.symm p).2 k • f (e.symm p)) :=
    (hmp.symm.integrable_comp_emb hme).mpr hxf
  have hGdf_sp : Integrable (fun p : (ℝ × (Fin 2 → ℝ)) × ℝ ↦ Gdf (e.symm p)) :=
    (hmp.symm.integrable_comp_emb hme).mpr hGdf
  have hGf_sp : Integrable (fun p : (ℝ × (Fin 2 → ℝ)) × ℝ ↦ Gf (e.symm p)) :=
    (hmp.symm.integrable_comp_emb hme).mpr hGf
  have hGxf_sp : Integrable (fun p : (ℝ × (Fin 2 → ℝ)) × ℝ ↦ Gxf (e.symm p)) :=
    (hmp.symm.integrable_comp_emb hme).mpr hGxf
  have hae : ∀ᵐ q : ℝ × (Fin 2 → ℝ),
      ∫ r : ℝ, Gdf (e.symm (q, r)) =
        (w.2 k • (∫ r : ℝ, Gf (e.symm (q, r))) -
          A 0 0 • (∫ r : ℝ, Gxf (e.symm (q, r)))) * ((1 / A 0 1) • i₃) := by
    filter_upwards [hf_sp.prod_right_ae, hdf_sp.prod_right_ae, hxf_sp.prod_right_ae] with
      q hfq hdfq hxfq
    have hu : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ f (q.1, coordLine k q.2 s))
        (dfₓ (q.1, coordLine k q.2 r)) r := by
      intro r
      have h0 := hderiv (q.1, coordLine k q.2 r)
      rw [coordLine_apply_self] at h0
      refine h0.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
      dsimp only [coordLine]
      congr 2
      module
    have hv : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ lcstKernel A (coordLine k q.2 s) w.2)
        (lcstKernel A (coordLine k q.2 r) w.2 * (((A 0 0 * r - w.2 k) / A 0 1) • i₃)) r := by
      intro r
      have hbase : (coordBase k q.2).ofLp k = 0 := by
        simp [coordBase, MeasurableEquiv.piFinSuccAbove_symm_apply]
      simpa [coordLine, hbase] using
        hasDerivAt_lcstKernel_left hb k (coordBase k q.2) w.2 r
    have hfq' : Integrable (fun r : ℝ ↦ f (q.1, coordLine k q.2 r)) := by
      simpa [e, coordSplit_symm_apply] using hfq
    have hdfq' : Integrable (fun r : ℝ ↦ dfₓ (q.1, coordLine k q.2 r)) := by
      simpa [e, coordSplit_symm_apply] using hdfq
    have hrf : Integrable (fun r : ℝ ↦ r • f (q.1, coordLine k q.2 r)) := by
      simpa [e, coordSplit_symm_apply, coordLine_apply_self] using hxfq
    have huv' : Integrable (fun r : ℝ ↦
        f (q.1, coordLine k q.2 r) *
          (lcstKernel A (coordLine k q.2 r) w.2 * (((A 0 0 * r - w.2 k) / A 0 1) • i₃))) := by
      have hrew : (fun r : ℝ ↦ f (q.1, coordLine k q.2 r) *
            (lcstKernel A (coordLine k q.2 r) w.2 * (((A 0 0 * r - w.2 k) / A 0 1) • i₃))) =
          fun r ↦ (mulRightSTA ((1 / A 0 1) • i₃))
            ((A 0 0 • (r • f (q.1, coordLine k q.2 r)) - w.2 k • f (q.1, coordLine k q.2 r)) *
              lcstKernel A (coordLine k q.2 r) w.2) := by
        funext r
        simp only [mulRightSTA, LinearMap.coe_toContinuousLinearMap', LinearMap.mulRight_apply,
          sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
        exact scalar_sub_smul (A 0 0) r (w.2 k) (A 0 1) _
      rw [hrew]
      exact (mulRightSTA ((1 / A 0 1) • i₃)).integrable_comp
        (integrable_mul_lcstKernel_line hb k w.2 q.2 ((hrf.smul (A 0 0)).sub (hfq'.smul (w.2 k))))
    have hu'v := integrable_mul_lcstKernel_line hb k w.2 q.2 hdfq'
    have huv := integrable_mul_lcstKernel_line hb k w.2 q.2 hfq'
    have hrfK := integrable_mul_lcstKernel_line hb k w.2 q.2 hrf
    have hibp := integral_mul_hasDerivAt_right_eq_neg_left hu hv huv' hu'v huv
    have hinner : ∫ r : ℝ, dfₓ (q.1, coordLine k q.2 r) * lcstKernel A (coordLine k q.2 r) w.2 =
        (w.2 k • (∫ r : ℝ, f (q.1, coordLine k q.2 r) * lcstKernel A (coordLine k q.2 r) w.2) -
          A 0 0 • (∫ r : ℝ, (r • f (q.1, coordLine k q.2 r)) *
            lcstKernel A (coordLine k q.2 r) w.2)) * ((1 / A 0 1) • i₃) := by
      rw [neg_eq_iff_eq_neg.mp hibp.symm, ← integral_neg]
      have hrew : (fun r : ℝ ↦ -(f (q.1, coordLine k q.2 r) *
            (lcstKernel A (coordLine k q.2 r) w.2 * (((A 0 0 * r - w.2 k) / A 0 1) • i₃)))) =
          fun r ↦ (w.2 k • (f (q.1, coordLine k q.2 r) * lcstKernel A (coordLine k q.2 r) w.2) -
              A 0 0 • ((r • f (q.1, coordLine k q.2 r)) * lcstKernel A (coordLine k q.2 r) w.2)) *
            ((1 / A 0 1) • i₃) := by
        funext r
        simp only [sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
        exact neg_scalar_sub_smul (A 0 0) r (w.2 k) (A 0 1) _
      simp_rw [hrew]
      exact integral_linComb_mul_right (w.2 k) (A 0 0) huv hrfK ((1 / A 0 1) • i₃)
    have hL : ∀ g : ℝ → STA, Integrable g →
        ∫ r : ℝ, expEt (-w.1 * q.1) * g r = expEt (-w.1 * q.1) * ∫ r : ℝ, g r :=
      fun g hg ↦ (mulLeftSTA (expEt (-w.1 * q.1))).integral_comp_comm hg
    have hL1 : ∫ r : ℝ, Gdf (e.symm (q, r)) =
        expEt (-w.1 * q.1) *
          ∫ r : ℝ, dfₓ (q.1, coordLine k q.2 r) * lcstKernel A (coordLine k q.2 r) w.2 := by
      simpa [Gdf, e, coordSplit_symm_apply, mul_assoc] using hL _ hu'v
    have hL2 : ∫ r : ℝ, Gf (e.symm (q, r)) =
        expEt (-w.1 * q.1) *
          ∫ r : ℝ, f (q.1, coordLine k q.2 r) * lcstKernel A (coordLine k q.2 r) w.2 := by
      simpa [Gf, e, coordSplit_symm_apply, mul_assoc] using hL _ huv
    have hL3 : ∫ r : ℝ, Gxf (e.symm (q, r)) =
        expEt (-w.1 * q.1) *
          ∫ r : ℝ, (r • f (q.1, coordLine k q.2 r)) * lcstKernel A (coordLine k q.2 r) w.2 := by
      simpa [Gxf, e, coordSplit_symm_apply, coordLine_apply_self, mul_assoc] using hL _ hrfK
    rw [hL1, hL2, hL3, hinner]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hback1 : ∫ x : SpaceTime, Gdf x = ∫ q : ℝ × (Fin 2 → ℝ), ∫ r : ℝ, Gdf (e.symm (q, r)) := by
    rw [← hmp.symm.integral_comp hme Gdf, Measure.volume_eq_prod, integral_prod _ hGdf_sp]
  have hback2 : ∫ x : SpaceTime, Gf x = ∫ q : ℝ × (Fin 2 → ℝ), ∫ r : ℝ, Gf (e.symm (q, r)) := by
    rw [← hmp.symm.integral_comp hme Gf, Measure.volume_eq_prod, integral_prod _ hGf_sp]
  have hback3 : ∫ x : SpaceTime, Gxf x = ∫ q : ℝ × (Fin 2 → ℝ), ∫ r : ℝ, Gxf (e.symm (q, r)) := by
    rw [← hmp.symm.integral_comp hme Gxf, Measure.volume_eq_prod, integral_prod _ hGxf_sp]
  have hhae : ∫ q : ℝ × (Fin 2 → ℝ), ∫ r : ℝ, Gdf (e.symm (q, r)) =
      ((w.2 k • ∫ q : ℝ × (Fin 2 → ℝ), ∫ r : ℝ, Gf (e.symm (q, r))) -
        A 0 0 • ∫ q : ℝ × (Fin 2 → ℝ), ∫ r : ℝ, Gxf (e.symm (q, r))) * ((1 / A 0 1) • i₃) := by
    rw [integral_congr_ae hae]
    exact integral_linComb_mul_right (w.2 k) (A 0 0)
      hGf_sp.integral_prod_left hGxf_sp.integral_prod_left ((1 / A 0 1) • i₃)
  dsimp only [Gdf, Gf, Gxf] at hback1 hback2 hback3 hhae
  rw [hback1, hback2, hback3, hhae]

/-! ### Theorem 8(4): Spatial Frequency Partial Derivative (Erratum 2 Repair) -/

/-- Spatial frequency derivative property of the LCST (Theorem `\ref{thm8}`(4), line 421,
with Erratum 2 repair replacing $a$ by $d$): for $b \neq 0$, $k \in \{0, 1, 2\}$, and
$f, x_k f \in L^1(\mathbb{R}^{3,1}, C\ell_{3,1})$,
$\partial_{w_k} \mathcal{L}_A[f](\boldsymbol{w}) =
((d w_k) \mathcal{L}_A[f](\boldsymbol{w}) - \mathcal{L}_A[x_k f](\boldsymbol{w})) (i_3 / b)$. -/
theorem lcst_freq_deriv_x {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (k : Fin 3) {f : SpaceTime → STA}
    (hf : Integrable f) (hxf : Integrable (fun x : SpaceTime ↦ x.2 k • f x))
    (w : SpaceTime) :
    HasDerivAt (fun r : ℝ ↦ lcst A f (w.1, w.2 + (r - w.2 k) • EuclideanSpace.single k 1))
      (((A 1 1 * w.2 k) • lcst A f w - lcst A (fun x ↦ x.2 k • f x) w) * ((1 / A 0 1) • i₃))
      (w.2 k) := by
  let w_line : ℝ → EuclideanSpace ℝ (Fin 3) := fun r ↦ w.2 + (r - w.2 k) • EuclideanSpace.single k 1
  let F : ℝ → SpaceTime → STA := fun r x ↦ expEt (-w.1 * x.1) * f x * lcstKernel A x.2 (w_line r)
  let F' : ℝ → SpaceTime → STA := fun r x ↦
    (expEt (-w.1 * x.1) * f x * lcstKernel A x.2 (w_line r)) * (((A 1 1 * r - x.2 k) / A 0 1) • i₃)
  let bound : SpaceTime → ℝ := fun x ↦
    lcstScale (A 0 1) *
      (((|A 1 1| * (|w.2 k| + 1)) / |A 0 1|) * ‖f x‖ + (1 / |A 0 1|) * ‖x.2 k • f x‖)
  have hw_self : w_line (w.2 k) = w.2 := by simp [w_line]
  have hF_meas : ∀ᶠ r in 𝓝 (w.2 k), AEStronglyMeasurable (F r) :=
    Filter.Eventually.of_forall fun r ↦
      (integrable_expEt_mul_mul_lcstKernel hb hf (w.1, w_line r)).aestronglyMeasurable
  have hF_int : Integrable (F (w.2 k)) :=
    integrable_expEt_mul_mul_lcstKernel hb hf (w.1, w_line (w.2 k))
  have hF'_eq : F' (w.2 k) = fun x : SpaceTime ↦
      ((A 1 1 * w.2 k) • (expEt (-w.1 * x.1) * f x * lcstKernel A x.2 w.2) -
        (1 : ℝ) • (expEt (-w.1 * x.1) * (x.2 k • f x) * lcstKernel A x.2 w.2)) *
        ((1 / A 0 1) • i₃) := by
    funext x
    simp only [F', hw_self, one_smul, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [scalar_sub_smul, smul_smul]
  have h1 := integrable_expEt_mul_mul_lcstKernel hb hf w
  have h2 := integrable_expEt_mul_mul_lcstKernel hb hxf w
  have hF'_int : Integrable (F' (w.2 k)) := by
    rw [hF'_eq]
    exact (mulRightSTA ((1 / A 0 1) • i₃)).integrable_comp
      ((h1.smul (A 1 1 * w.2 k)).sub (h2.smul (1 : ℝ)))
  have h_bound : ∀ᵐ x : SpaceTime, ∀ r ∈ Metric.ball (w.2 k) 1, ‖F' r x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x r hr ↦ ?_
    have hr_dist : |r - w.2 k| < 1 := by simpa [Real.dist_eq] using hr
    have hr_abs : |r| ≤ |w.2 k| + 1 := by
      have htri : |r| - |w.2 k| ≤ |r - w.2 k| := abs_sub_abs_le_abs_sub r (w.2 k)
      linarith
    have hnorm_elem : ‖F' r x‖ = lcstScale (A 0 1) * (|(A 1 1 * r - x.2 k) / A 0 1| * ‖f x‖) := by
      dsimp only [F']
      rw [mul_smul_comm, norm_smul, norm_mul_i₃, norm_expEt_mul_mul_lcstKernel hb,
        Real.norm_eq_abs]
      ring
    rw [hnorm_elem]
    dsimp only [bound]
    refine mul_le_mul_of_nonneg_left ?_ (lcstScale_pos hb).le
    have hab : 0 < |A 0 1| := abs_pos.mpr hb
    have hnum : |(A 1 1 * r - x.2 k) / A 0 1| ≤
        (|A 1 1| * (|w.2 k| + 1)) / |A 0 1| + |x.2 k| / |A 0 1| := by
      rw [abs_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hab.le
      calc |A 1 1 * r - x.2 k| ≤ |A 1 1 * r| + |x.2 k| := abs_sub _ _
        _ = |A 1 1| * |r| + |x.2 k| := by rw [abs_mul]
        _ ≤ |A 1 1| * (|w.2 k| + 1) + |x.2 k| := by gcongr
    calc |(A 1 1 * r - x.2 k) / A 0 1| * ‖f x‖
        ≤ ((|A 1 1| * (|w.2 k| + 1)) / |A 0 1| + |x.2 k| / |A 0 1|) * ‖f x‖ :=
          mul_le_mul_of_nonneg_right hnum (norm_nonneg _)
      _ = ((|A 1 1| * (|w.2 k| + 1)) / |A 0 1|) * ‖f x‖ + (1 / |A 0 1|) * ‖x.2 k • f x‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          ring
  have hbound_int : Integrable bound :=
    ((hf.norm.const_mul ((|A 1 1| * (|w.2 k| + 1)) / |A 0 1|)).add
      (hxf.norm.const_mul (1 / |A 0 1|))).const_mul (lcstScale (A 0 1))
  have h_diff : ∀ᵐ x : SpaceTime, ∀ r ∈ Metric.ball (w.2 k) 1,
      HasDerivAt (fun s ↦ F s x) (F' r x) r := by
    refine Filter.Eventually.of_forall fun x r _ ↦ ?_
    have hk := hasDerivAt_lcstKernel_right hb k x.2 w.2 r
    have hmul := (mulLeftSTA (expEt (-w.1 * x.1) * f x)).hasFDerivAt.comp_hasDerivAt r hk
    refine (hmul.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp [F, w_line, mulLeftSTA, mul_assoc]
    · simp [F', w_line, mulLeftSTA, mul_assoc]
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (w.2 k) zero_lt_one) hF_meas hF_int
    hF'_int.aestronglyMeasurable h_bound hbound_int h_diff).2
  have hfun : (fun r : ℝ ↦ lcst A f (w.1, w_line r)) = fun r ↦ ∫ x : SpaceTime, F r x := by
    funext r; exact lcst_apply_of_b_ne_zero hb f (w.1, w_line r)
  have hderiv_val : ∫ x : SpaceTime, F' (w.2 k) x =
      (((A 1 1 * w.2 k) • lcst A f w - lcst A (fun x ↦ x.2 k • f x) w) * ((1 / A 0 1) • i₃)) := by
    rw [lcst_apply_of_b_ne_zero hb, lcst_apply_of_b_ne_zero hb, hF'_eq]
    simpa only [one_smul] using
      integral_linComb_mul_right (A 1 1 * w.2 k) 1 h1 h2 ((1 / A 0 1) • i₃)
  rw [← hfun, hderiv_val] at hmain
  exact hmain

end Papers.arxiv_2405_10990
