module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v2, https://arxiv.org/abs/2408.09661v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09661.EBSASpecs
public import Papers.arxiv_2408_09661.GradientConsistency
public import Papers.arxiv_2408_09661.Sensitivity

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.Compact

/-!
# Necessary C-Stationarity Optimality Conditions for `(SP)`

Clarke stationarity (Theorem 2.1) of any local minimizer $(\bar{x}, \bar{y})$ of the single-level
reformulation $(SP)$ satisfying lower-level strong regularity (`HasLowerStrongRegularity`) and the
extended no nonzero abnormal multiplier constraint qualification (`HasENNAMCQ`), proved
constructively via the SBAL smoothing solution mapping $(y_r^\rho, s_r^\rho)$ and Theorem 3.2(a)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_09661.BilevelProblem.isCStationarySP_of_isLocalMinSP`: Theorem 2.1.

## Source correspondence

- `arXiv:2408.09661v2`, Section 2.1 (`Theorem \ref{gradF-r}`, lines 676-693).
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators VariationalAnalysis
open scoped Gradient NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Sol (l m : ℕ) := WithLp 2 (Euc l × Euc m)

private lemma lpInj {A B : Type*} {x y : WithLp 2 (A × B)}
    (h1 : x.ofLp.1 = y.ofLp.1) (h2 : x.ofLp.2 = y.ofLp.2) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma lpNormLe {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2
  nlinarith [norm_nonneg a, norm_nonneg b]

private lemma continuousOn_finset_sum {α ι E : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] {s : Set α} (t : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (t : Finset ι) {l : Filter α} {f : ι → α → E} {b : ι → E}
    (hf : ∀ i ∈ t, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ t, f i x) l (𝓝 (∑ i ∈ t, b i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_of_compact_subseq_eq {X : Type*} [MetricSpace X] {S : Set X}
    (hS : IsCompact S) {xSeq : ℕ → X} {xBar : X} (hxS : ∀ k : ℕ, xSeq k ∈ S)
    (huniq : ∀ (φ : ℕ → ℕ) (xStar : X), StrictMono φ →
      Tendsto (fun j ↦ xSeq (φ j)) atTop (𝓝 xStar) → xStar = xBar) :
    Tendsto xSeq atTop (𝓝 xBar) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot
  have hfreq : ∀ N : ℕ, ∃ k ≥ N, ε ≤ dist (xSeq k) xBar := by
    have h1 : ∃ᶠ k in atTop, ε ≤ dist (xSeq k) xBar := by
      simpa only [not_eventually, not_lt] using hnot
    exact Filter.frequently_atTop.mp h1
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0)) fun _ prev ↦
    Classical.choose (hfreq (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hfreq (φ n + 1))).1
  have hφ_ge : ∀ n : ℕ, ε ≤ dist (xSeq (φ n)) xBar := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hfreq 0)).2
    | succ n => exact (Classical.choose_spec (hfreq (φ n + 1))).2
  obtain ⟨xStar, _, ψ, hψ_mono, hψ_lim⟩ := hS.tendsto_subseq fun j ↦ hxS (φ j)
  have heq := huniq (φ ∘ ψ) xStar (hφ_mono.comp hψ_mono) hψ_lim
  subst heq
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hψ_lim ε hε).exists_forall_of_atTop
  exact absurd (hφ_ge (ψ N)) (not_le.mpr (hN N le_rfl))

private lemma fdSlicePair {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {Φ : WithLp 2 (A × B) → C} (hΦ : ContDiff ℝ 1 Φ) (a : A) (b : B) :
    fderiv ℝ (fun a' ↦ Φ (WithLp.toLp 2 (a', b))) a =
      (fderiv ℝ Φ (WithLp.toLp 2 (a, b))).comp (colCLM (.id ℝ A) 0) ∧
    fderiv ℝ (fun b' ↦ Φ (WithLp.toLp 2 (a, b'))) b =
      (fderiv ℝ Φ (WithLp.toLp 2 (a, b))).comp (colCLM 0 (.id ℝ B)) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ A B).symm
  have hlineX : HasFDerivAt (fun a' ↦ WithLp.toLp 2 (a', b)) (colCLM (.id ℝ A) 0) a := by
    have he : (fun a' ↦ (WithLp.toLp 2 (a', b) : WithLp 2 (A × B))) =
        fun a' ↦ e (0, b) + colCLM (.id ℝ A) 0 a' := by
      ext a' : 1; apply WithLp.ofLp_injective 2; simp [e]
    rw [he]; exact (colCLM (.id ℝ A) 0).hasFDerivAt.const_add _
  have hlineY : HasFDerivAt (fun b' ↦ WithLp.toLp 2 (a, b')) (colCLM 0 (.id ℝ B)) b := by
    have he : (fun b' ↦ (WithLp.toLp 2 (a, b') : WithLp 2 (A × B))) =
        fun b' ↦ e (a, 0) + colCLM 0 (.id ℝ B) b' := by
      ext b' : 1; apply WithLp.ofLp_injective 2; simp [e]
    rw [he]; exact (colCLM 0 (.id ℝ B)).hasFDerivAt.const_add _
  exact
    ⟨((hΦ.differentiable one_ne_zero (WithLp.toLp 2 (a, b))).hasFDerivAt.comp a
        hlineX).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.fderiv,
     ((hΦ.differentiable one_ne_zero (WithLp.toLp 2 (a, b))).hasFDerivAt.comp b
        hlineY).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.fderiv⟩

private lemma fdCompScalar {d l : ℕ} {Φ : Euc d → Euc l → ℝ}
    (hΦ : ContDiff ℝ 1 (fun z : WithLp 2 (Euc d × Euc l) ↦ Φ z.ofLp.1 z.ofLp.2))
    {yF : Euc d → Euc l} {x : Euc d} (hy : DifferentiableAt ℝ yF x) :
    HasGradientAt (fun x' ↦ Φ x' (yF x'))
      (∇ (fun x' ↦ Φ x' (yF x)) x + (fderiv ℝ yF x).adjoint (∇ (Φ x) (yF x))) x := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm
  let Φ_tot : WithLp 2 (Euc d × Euc l) → ℝ := fun z ↦ Φ z.ofLp.1 z.ofLp.2
  have hΦd := (hΦ.differentiable one_ne_zero (WithLp.toLp 2 (x, yF x))).hasFDerivAt
  have hpair : HasFDerivAt (fun x' ↦ WithLp.toLp 2 (x', yF x'))
      (colCLM (.id ℝ (Euc d)) (fderiv ℝ yF x)) x :=
    ((e.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hy.hasFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [e])).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
  have hcomp : HasFDerivAt (fun x' ↦ Φ x' (yF x'))
      ((fderiv ℝ Φ_tot (WithLp.toLp 2 (x, yF x))).comp
        (colCLM (.id ℝ (Euc d)) (fderiv ℝ yF x))) x :=
    (hΦd.comp x hpair).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
  rw [InnerProductSpace.toDual_apply_apply, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, inner_gradient_left, inner_gradient_left]
  rcases fdSlicePair hΦ x (yF x) with ⟨hx_s, hy_s⟩
  have h1 : (fderiv ℝ (fun x' ↦ Φ x' (yF x)) x) dx =
      (fderiv ℝ Φ_tot (WithLp.toLp 2 (x, yF x))) (colCLM (.id ℝ (Euc d)) 0 dx) :=
    congr_arg (fun T : Euc d →L[ℝ] ℝ ↦ T dx) hx_s
  have h2 : (fderiv ℝ (Φ x) (yF x)) (fderiv ℝ yF x dx) =
      (fderiv ℝ Φ_tot (WithLp.toLp 2 (x, yF x))) (colCLM 0 (.id ℝ (Euc l)) (fderiv ℝ yF x dx)) :=
    congr_arg (fun T : Euc l →L[ℝ] ℝ ↦ T (fderiv ℝ yF x dx)) hy_s
  rw [ContinuousLinearMap.comp_apply, h1, h2, ← map_add]
  exact congr_arg (fderiv ℝ Φ_tot (WithLp.toLp 2 (x, yF x))) (lpInj (by simp) (by simp))

private lemma fdCompVec {d l r : ℕ} {Ψ : Euc d → Euc l → Euc r}
    (hΨ : ContDiff ℝ 1 (fun z : WithLp 2 (Euc d × Euc l) ↦ Ψ z.ofLp.1 z.ofLp.2))
    {yF : Euc d → Euc l} {x : Euc d} (hy : DifferentiableAt ℝ yF x) :
    HasFDerivAt (fun x' ↦ Ψ x' (yF x'))
      (fderiv ℝ (fun x' ↦ Ψ x' (yF x)) x +
        (fderiv ℝ (Ψ x) (yF x)).comp (fderiv ℝ yF x)) x := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm
  let Ψ_tot : WithLp 2 (Euc d × Euc l) → Euc r := fun z ↦ Ψ z.ofLp.1 z.ofLp.2
  have hΨd := (hΨ.differentiable one_ne_zero (WithLp.toLp 2 (x, yF x))).hasFDerivAt
  have hpair : HasFDerivAt (fun x' ↦ WithLp.toLp 2 (x', yF x'))
      (colCLM (.id ℝ (Euc d)) (fderiv ℝ yF x)) x :=
    ((e.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hy.hasFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [e])).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
  have hcomp : HasFDerivAt (fun x' ↦ Ψ x' (yF x'))
      ((fderiv ℝ Ψ_tot (WithLp.toLp 2 (x, yF x))).comp
        (colCLM (.id ℝ (Euc d)) (fderiv ℝ yF x))) x :=
    (hΨd.comp x hpair).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
  rcases fdSlicePair hΨ x (yF x) with ⟨hx_s, hy_s⟩
  have h1 : (fderiv ℝ (fun x' ↦ Ψ x' (yF x)) x) dx =
      (fderiv ℝ Ψ_tot (WithLp.toLp 2 (x, yF x))) (colCLM (.id ℝ (Euc d)) 0 dx) :=
    congr_arg (fun T : Euc d →L[ℝ] Euc r ↦ T dx) hx_s
  have h2 : (fderiv ℝ (Ψ x) (yF x)) (fderiv ℝ yF x dx) =
      (fderiv ℝ Ψ_tot (WithLp.toLp 2 (x, yF x))) (colCLM 0 (.id ℝ (Euc l)) (fderiv ℝ yF x dx)) :=
    congr_arg (fun T : Euc l →L[ℝ] Euc r ↦ T (fderiv ℝ yF x dx)) hy_s
  rw [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.comp_apply, h1, h2, ← map_add]
  exact congr_arg (fderiv ℝ Ψ_tot (WithLp.toLp 2 (x, yF x))) (lpInj (by simp) (by simp))

private lemma hasGradientAt_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (xBar x : E) :
    HasGradientAt (fun x' : E ↦ (1 / 2 : ℝ) * ‖x' - xBar‖ ^ 2) (x - xBar) x := by
  have hid : HasFDerivAt (fun x' : E ↦ x' - xBar) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const xBar
  have hsq := hid.norm_sq.const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hsq.congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  ring

private lemma contSlicePair {d l : ℕ} {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]
    {Φ : Euc d → Euc l → C}
    (hΦ : ContDiff ℝ 1 (fun z : WithLp 2 (Euc d × Euc l) ↦ Φ z.ofLp.1 z.ofLp.2)) :
    Continuous (fun xy : Euc d × Euc l ↦ fderiv ℝ (fun x' ↦ Φ x' xy.2) xy.1) ∧
    Continuous (fun xy : Euc d × Euc l ↦ fderiv ℝ (Φ xy.1) xy.2) := by
  let toLP : Euc d × Euc l → WithLp 2 (Euc d × Euc l) := fun z ↦ WithLp.toLp 2 z
  have htoLP : Continuous toLP :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.continuous
  have hfd := (hΦ.continuous_fderiv one_ne_zero).comp htoLP
  refine ⟨?_, ?_⟩
  · rw [show (fun xy : Euc d × Euc l ↦ fderiv ℝ (fun x' ↦ Φ x' xy.2) xy.1) =
        fun xy ↦ (fderiv ℝ (fun z : WithLp 2 (Euc d × Euc l) ↦ Φ z.ofLp.1 z.ofLp.2)
          (toLP xy)).comp (colCLM (.id ℝ (Euc d)) 0) from
        funext fun xy ↦ (fdSlicePair hΦ xy.1 xy.2).1]
    exact (((ContinuousLinearMap.compL ℝ (Euc d) _ C).flip
      (colCLM (.id ℝ (Euc d)) 0)).continuous).comp hfd
  · rw [show (fun xy : Euc d × Euc l ↦ fderiv ℝ (Φ xy.1) xy.2) =
        fun xy ↦ (fderiv ℝ (fun z : WithLp 2 (Euc d × Euc l) ↦ Φ z.ofLp.1 z.ofLp.2)
          (toLP xy)).comp (colCLM 0 (.id ℝ (Euc l))) from
        funext fun xy ↦ (fdSlicePair hΦ xy.1 xy.2).2]
    exact (((ContinuousLinearMap.compL ℝ (Euc l) _ C).flip
      (colCLM 0 (.id ℝ (Euc l)))).continuous).comp hfd

namespace BilevelProblem

variable {d l m p q : ℕ}

private lemma contUpperDerivs (P : BilevelProblem d l m p q) (hsmooth : P.HasStandingSmoothness) :
    Continuous (fun xy : Euc d × Euc l ↦ ∇ (fun x' ↦ P.upperObj x' xy.2) xy.1) ∧
    Continuous (fun xy : Euc d × Euc l ↦ ∇ (P.upperObj xy.1) xy.2) ∧
    Continuous (fun xy : Euc d × Euc l ↦ fderiv ℝ (fun x' ↦ P.upperIneq x' xy.2) xy.1) ∧
    Continuous (fun xy : Euc d × Euc l ↦ fderiv ℝ (P.upperIneq xy.1) xy.2) ∧
    Continuous (fun xy : Euc d × Euc l ↦ fderiv ℝ (fun x' ↦ P.upperEq x' xy.2) xy.1) ∧
    Continuous (fun xy : Euc d × Euc l ↦ fderiv ℝ (P.upperEq xy.1) xy.2) := by
  rcases P.hasStandingSmoothness_def.mp hsmooth with ⟨hF1, hG1, hH1, _, _⟩
  obtain ⟨hFx, hFy⟩ := contSlicePair hF1
  obtain ⟨hGx, hGy⟩ := contSlicePair hG1
  obtain ⟨hHx, hHy⟩ := contSlicePair hH1
  exact ⟨(InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp hFx,
    (InnerProductSpace.toDual ℝ (Euc l)).symm.continuous.comp hFy, hGx, hGy, hHx, hHy⟩

private lemma hasGradientAt_penaltyObj (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) (c : ℝ) (xBar x : Euc d)
    {yF : Euc d → Euc l} (hy : DifferentiableAt ℝ yF x) :
    let lam : Euc p := WithLp.toLp 2 fun i ↦ c * max (0 : ℝ) (P.upperIneq x (yF x) i)
    let mu : Euc q := WithLp.toLp 2 fun j ↦ c * P.upperEq x (yF x) j
    let V : Euc d →L[ℝ] Euc l := fderiv ℝ yF x
    HasGradientAt (fun x' : Euc d ↦ P.upperObj x' (yF x') +
        (c / 2) * (∑ i : Fin p, max (0 : ℝ) (P.upperIneq x' (yF x') i) ^ 2 +
          ∑ j : Fin q, P.upperEq x' (yF x') j ^ 2) +
        (1 / 2 : ℝ) * ‖x' - xBar‖ ^ 2)
      (∇ (fun x' ↦ P.upperObj x' (yF x)) x +
        (fderiv ℝ (fun x' ↦ P.upperIneq x' (yF x)) x).adjoint lam +
        (fderiv ℝ (fun x' ↦ P.upperEq x' (yF x)) x).adjoint mu +
        V.adjoint (∇ (P.upperObj x) (yF x) +
          (fderiv ℝ (P.upperIneq x) (yF x)).adjoint lam +
          (fderiv ℝ (P.upperEq x) (yF x)).adjoint mu) +
        (x - xBar)) x := by
  intro lam mu V
  rcases P.hasStandingSmoothness_def.mp hsmooth with ⟨hF1, hG1, hH1, _, _⟩
  have hF_grad := fdCompScalar hF1 hy
  have hG_fd := fdCompVec hG1 hy
  have hH_fd := fdCompVec hH1 hy
  have hG_term : ∀ i : Fin p, HasFDerivAt
      (fun x' : Euc d ↦ c * ((1 / 2 : ℝ) * max (0 : ℝ) (P.upperIneq x' (yF x') i) ^ 2))
      (lam i • ((EuclideanSpace.proj i : Euc p →L[ℝ] ℝ).comp
        (fderiv ℝ (fun x' ↦ P.upperIneq x' (yF x)) x +
          (fderiv ℝ (P.upperIneq x) (yF x)).comp (fderiv ℝ yF x)))) x := fun i ↦ by
    have hGi := ((EuclideanSpace.proj i : Euc p →L[ℝ] ℝ).hasFDerivAt.comp x hG_fd)
    have hsq := ((hasDerivAt_half_max_zero_sq (P.upperIneq x (yF x) i)).comp_hasFDerivAt x
      hGi).const_mul c
    refine hsq.congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
    simp only [lam, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, add_apply,
      EuclideanSpace.coe_proj]
    change c * (max (0 : ℝ) (P.upperIneq x (yF x) i) * _) =
      (c * max (0 : ℝ) (P.upperIneq x (yF x) i)) * _
    ring
  have hH_term : ∀ j : Fin q, HasFDerivAt
      (fun x' : Euc d ↦ (c / 2) * P.upperEq x' (yF x') j ^ 2)
      (mu j • ((EuclideanSpace.proj j : Euc q →L[ℝ] ℝ).comp
        (fderiv ℝ (fun x' ↦ P.upperEq x' (yF x)) x +
          (fderiv ℝ (P.upperEq x) (yF x)).comp (fderiv ℝ yF x)))) x := fun j ↦ by
    have hHj := ((EuclideanSpace.proj j : Euc q →L[ℝ] ℝ).hasFDerivAt.comp x hH_fd)
    have hsq := ((hasDerivAt_pow 2 (P.upperEq x (yF x) j)).const_mul (c / 2)).comp_hasFDerivAt
      x hHj
    refine hsq.congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
    simp only [mu, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, add_apply,
      EuclideanSpace.coe_proj, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    change (c / 2) * (2 * P.upperEq x (yF x) j) * _ = (c * P.upperEq x (yF x) j) * _
    ring
  have hG_sum : HasGradientAt
      (fun x' ↦ (c / 2) * ∑ i : Fin p, max (0 : ℝ) (P.upperIneq x' (yF x') i) ^ 2)
      ((fderiv ℝ (fun x' ↦ P.upperIneq x' (yF x)) x).adjoint lam +
        V.adjoint ((fderiv ℝ (P.upperIneq x) (yF x)).adjoint lam)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hs : HasFDerivAt
        (fun x' : Euc d ↦ (c / 2) * ∑ i : Fin p, max (0 : ℝ) (P.upperIneq x' (yF x') i) ^ 2)
        (∑ i : Fin p, lam i • ((EuclideanSpace.proj i : Euc p →L[ℝ] ℝ).comp
          (fderiv ℝ (fun x' ↦ P.upperIneq x' (yF x)) x +
            (fderiv ℝ (P.upperIneq x) (yF x)).comp (fderiv ℝ yF x)))) x :=
      (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hG_term i).congr_of_eventuallyEq
        (Eventually.of_forall fun x' ↦ by
          simp only [Finset.sum_apply, ← Finset.mul_sum]; ring)
    refine hs.congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
    simp only [InnerProductSpace.toDual_apply_apply, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, add_apply,
      EuclideanSpace.coe_proj, V]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.add_apply]; ring
  have hH_sum : HasGradientAt
      (fun x' ↦ (c / 2) * ∑ j : Fin q, P.upperEq x' (yF x') j ^ 2)
      ((fderiv ℝ (fun x' ↦ P.upperEq x' (yF x)) x).adjoint mu +
        V.adjoint ((fderiv ℝ (P.upperEq x) (yF x)).adjoint mu)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hs : HasFDerivAt
        (fun x' : Euc d ↦ (c / 2) * ∑ j : Fin q, P.upperEq x' (yF x') j ^ 2)
        (∑ j : Fin q, mu j • ((EuclideanSpace.proj j : Euc q →L[ℝ] ℝ).comp
          (fderiv ℝ (fun x' ↦ P.upperEq x' (yF x)) x +
            (fderiv ℝ (P.upperEq x) (yF x)).comp (fderiv ℝ yF x)))) x :=
      (HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hH_term j).congr_of_eventuallyEq
        (Eventually.of_forall fun x' ↦ by
          simp only [Finset.sum_apply, ← Finset.mul_sum])
    refine hs.congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
    simp only [InnerProductSpace.toDual_apply_apply, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, add_apply,
      EuclideanSpace.coe_proj, V]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.add_apply]; ring
  rw [hasGradientAt_iff_hasFDerivAt]
  have hF_fd := hasGradientAt_iff_hasFDerivAt.mp hF_grad
  have hG_fd' := hasGradientAt_iff_hasFDerivAt.mp hG_sum
  have hH_fd' := hasGradientAt_iff_hasFDerivAt.mp hH_sum
  have hP_fd := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_half_norm_sq_sub xBar x)
  have htot : HasFDerivAt
      (fun x' : Euc d ↦ P.upperObj x' (yF x') +
        (c / 2) * (∑ i : Fin p, max (0 : ℝ) (P.upperIneq x' (yF x') i) ^ 2 +
          ∑ j : Fin q, P.upperEq x' (yF x') j ^ 2) +
        (1 / 2 : ℝ) * ‖x' - xBar‖ ^ 2) _ x :=
    ((hF_fd.add (hG_fd'.add hH_fd')).add hP_fd).congr_of_eventuallyEq
      (Eventually.of_forall fun x' ↦ by dsimp only [Pi.add_apply]; ring)
  refine htot.congr_fderiv ?_
  simp only [← map_add]
  congr 1; simp only [map_add]; abel

private lemma exists_penalty_min_seq (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness)
    {xBar : Euc d} {yBar : Euc l} {uBar : Euc m}
    (hG_bar : ∀ i : Fin p, P.upperIneq xBar yBar i ≤ 0) (hH_bar : P.upperEq xBar yBar = 0)
    {δs δloc : ℝ} (hδs : 0 < δs) (hδloc : 0 < δloc)
    (hS_sub_sm : Metric.closedBall xBar δloc ⊆ Metric.ball xBar δs)
    {Ks : ℝ≥0} {ySm : ℝ → ℝ → Euc d → Euc l} {sSm : ℝ → ℝ → Euc d → Euc m}
    (hsm_bar : ∀ ρ : ℝ, 0 < ρ → WithLp.toLp 2 ((0 : ℝ), ρ) ∈
      Metric.ball (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) δs →
      ySm 0 ρ xBar = yBar ∧ sSm 0 ρ xBar = uBar)
    (hsm_lip : ∀ r₁ r₂ ρ₁ ρ₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ → 0 < ρ₁ → 0 < ρ₂ →
      WithLp.toLp 2 (r₁, ρ₁) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) δs →
      WithLp.toLp 2 (r₂, ρ₂) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) δs →
      ∀ x₁ x₂ : Euc d, x₁ ∈ Metric.ball xBar δs → x₂ ∈ Metric.ball xBar δs →
        ‖WithLp.toLp 2 (ySm r₁ ρ₁ x₁, sSm r₁ ρ₁ x₁) -
          WithLp.toLp 2 (ySm r₂ ρ₂ x₂, sSm r₂ ρ₂ x₂)‖ ≤
          (Ks : ℝ) * (‖x₁ - x₂‖ + |Real.sqrt r₁ - Real.sqrt r₂|))
    (hsm_diff : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) δs →
      ∀ x ∈ Metric.ball xBar δs,
        DifferentiableAt ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x)
    {ySol : Euc d → Euc l} (hy_bar : ySol xBar = yBar)
    (hS_y_eq : ∀ x ∈ Metric.closedBall xBar δloc, ySm 0 1 x = ySol x)
    (hU_min_le : ∀ x ∈ Metric.closedBall xBar δloc, x ∈ P.spFeasibleSet ySol →
      P.upperObj xBar (ySol xBar) ≤ P.upperObj x (ySol x)) :
    ∃ (rSeq : ℕ → ℝ) (cSeq : ℕ → ℝ) (xSeq : ℕ → Euc d),
      (∀ k : ℕ, 0 < rSeq k ∧ 0 < cSeq k ∧ xSeq k ∈ Metric.closedBall xBar δloc ∧
        WithLp.toLp 2 (rSeq k, (1 : ℝ)) ∈
          Metric.ball (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) δs) ∧
      Tendsto rSeq atTop (𝓝 0) ∧ Tendsto xSeq atTop (𝓝 xBar) ∧
      ∀ᶠ k in atTop,
        let lam : Euc p := WithLp.toLp 2 fun i ↦
          cSeq k * max (0 : ℝ) (P.upperIneq (xSeq k) (ySm (rSeq k) 1 (xSeq k)) i)
        let mu : Euc q := WithLp.toLp 2 fun j ↦
          cSeq k * P.upperEq (xSeq k) (ySm (rSeq k) 1 (xSeq k)) j
        let V : Euc d →L[ℝ] Euc l := fderiv ℝ (ySm (rSeq k) 1) (xSeq k)
        ∇ (fun x' ↦ P.upperObj x' (ySm (rSeq k) 1 (xSeq k))) (xSeq k) +
          (fderiv ℝ (fun x' ↦ P.upperIneq x' (ySm (rSeq k) 1 (xSeq k))) (xSeq k)).adjoint lam +
          (fderiv ℝ (fun x' ↦ P.upperEq x' (ySm (rSeq k) 1 (xSeq k))) (xSeq k)).adjoint mu +
          V.adjoint (∇ (P.upperObj (xSeq k)) (ySm (rSeq k) 1 (xSeq k)) +
            (fderiv ℝ (P.upperIneq (xSeq k)) (ySm (rSeq k) 1 (xSeq k))).adjoint lam +
            (fderiv ℝ (P.upperEq (xSeq k)) (ySm (rSeq k) 1 (xSeq k))).adjoint mu) +
          (xSeq k - xBar) = 0 := by
  let S : Set (Euc d) := Metric.closedBall xBar δloc
  have hS_compact : IsCompact S := isCompact_closedBall xBar δloc
  have hS_ne : S.Nonempty := ⟨xBar, Metric.mem_closedBall_self hδloc.le⟩
  let r₀ : ℝ := min (δs / 2) 1
  have hr₀ : 0 < r₀ := lt_min (half_pos hδs) zero_lt_one
  let rSeq : ℕ → ℝ := fun k ↦ r₀ / ((k : ℝ) + 1) ^ 4
  let cSeq : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hr_pos : ∀ k : ℕ, 0 < rSeq k := fun k ↦ div_pos hr₀ (by positivity)
  have hc_pos : ∀ k : ℕ, 0 < cSeq k := fun k ↦ by positivity
  have hr_ball : ∀ k : ℕ,
      WithLp.toLp 2 (rSeq k, (1 : ℝ)) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) δs := by
    intro k
    rw [Metric.mem_ball, dist_eq_norm,
      show WithLp.toLp 2 (rSeq k, (1 : ℝ)) - WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) =
        WithLp.toLp 2 (rSeq k, (0 : ℝ)) from lpInj (by simp) (by simp),
      WithLp.norm_toLp_fst, Real.norm_eq_abs, abs_of_pos (hr_pos k)]
    have hpow : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    exact (div_le_self hr₀.le hpow).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hr_lim : Tendsto rSeq atTop (𝓝 0) := by
    simpa [rSeq, div_eq_mul_inv] using
      (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 4).const_mul r₀).congr
        fun k ↦ by simp [div_eq_mul_inv, inv_pow]
  rcases P.hasStandingSmoothness_def.mp hsmooth with ⟨hF1, hG1, hH1, _, _⟩
  have hF_cont : Continuous (fun z : WithLp 2 (Euc d × Euc l) ↦ P.upperObj z.ofLp.1 z.ofLp.2) :=
    hF1.continuous
  have hG_cont : Continuous (fun z : WithLp 2 (Euc d × Euc l) ↦ P.upperIneq z.ofLp.1 z.ofLp.2) :=
    hG1.continuous
  have hH_cont : Continuous (fun z : WithLp 2 (Euc d × Euc l) ↦ P.upperEq z.ofLp.1 z.ofLp.2) :=
    hH1.continuous
  let Φ : ℕ → Euc d → ℝ := fun k x ↦ P.upperObj x (ySm (rSeq k) 1 x) +
    (cSeq k / 2) * (∑ i : Fin p, max (0 : ℝ) (P.upperIneq x (ySm (rSeq k) 1 x) i) ^ 2 +
      ∑ j : Fin q, P.upperEq x (ySm (rSeq k) 1 x) j ^ 2) +
    (1 / 2 : ℝ) * ‖x - xBar‖ ^ 2
  have hySm_diff : ∀ k : ℕ, ∀ x ∈ Metric.ball xBar δs,
      DifferentiableAt ℝ (ySm (rSeq k) 1) x := fun k x hx ↦
    (WithLp.fstL 2 ℝ (Euc l) (Euc m)).differentiableAt.comp x
      (hsm_diff (rSeq k) 1 (hr_pos k) zero_lt_one (hr_ball k) x hx)
  have hΦ_cont : ∀ k : ℕ, ContinuousOn (Φ k) S := fun k ↦ by
    have hy_c : ContinuousOn (ySm (rSeq k) 1) S := fun x hx ↦
      (hySm_diff k x (hS_sub_sm hx)).continuousAt.continuousWithinAt
    have hxy_c : ContinuousOn (fun x ↦ WithLp.toLp 2 (x, ySm (rSeq k) 1 x)) S :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.continuous.comp_continuousOn
        (continuousOn_id.prodMk hy_c)
    have hFc : ContinuousOn (fun x ↦ P.upperObj x (ySm (rSeq k) 1 x)) S :=
      hF_cont.comp_continuousOn hxy_c
    have hGc : ContinuousOn (fun x ↦ ∑ i : Fin p,
        max (0 : ℝ) (P.upperIneq x (ySm (rSeq k) 1 x) i) ^ 2) S :=
      continuousOn_finset_sum Finset.univ fun i _ ↦
        ((continuous_const.max ((EuclideanSpace.proj i : Euc p →L[ℝ] ℝ).continuous.comp
          hG_cont)).pow 2).comp_continuousOn hxy_c
    have hHc : ContinuousOn (fun x ↦ ∑ j : Fin q, P.upperEq x (ySm (rSeq k) 1 x) j ^ 2) S :=
      continuousOn_finset_sum Finset.univ fun j _ ↦
        (((EuclideanSpace.proj j : Euc q →L[ℝ] ℝ).continuous.comp hH_cont).pow 2).comp_continuousOn
          hxy_c
    exact (hFc.add (continuousOn_const.mul (hGc.add hHc))).add
      (continuousOn_const.mul ((continuous_id.sub continuous_const).norm.pow 2).continuousOn)
  have hex_min : ∀ k : ℕ, ∃ x ∈ S, IsMinOn (Φ k) S x := fun k ↦
    hS_compact.exists_isMinOn hS_ne (hΦ_cont k)
  choose xSeq hxSeq_S hxSeq_min using hex_min
  have hySm_err : ∀ (k : ℕ) {x : Euc d}, x ∈ S →
      ‖ySm (rSeq k) 1 x - ySol x‖ ≤ (Ks : ℝ) * Real.sqrt (rSeq k) := fun k x hx ↦ by
    rw [← hS_y_eq x hx]
    have hl := hsm_lip (rSeq k) 0 1 1 (hr_pos k).le le_rfl zero_lt_one zero_lt_one
      (hr_ball k) (Metric.mem_ball_self hδs) x x (hS_sub_sm hx) (hS_sub_sm hx)
    rw [sub_self, norm_zero, zero_add, Real.sqrt_zero, sub_zero,
      abs_of_nonneg (Real.sqrt_nonneg _)] at hl
    exact (WithLp.norm_fst_le (x := WithLp.toLp 2 (ySm (rSeq k) 1 x, sSm (rSeq k) 1 x) -
      WithLp.toLp 2 (ySm 0 1 x, sSm 0 1 x))).trans hl
  have hySm_xBar_lim : Tendsto (fun k ↦ ySm (rSeq k) 1 xBar) atTop (𝓝 yBar) := by
    rw [← hy_bar, Metric.tendsto_nhds]
    intro ε' hε'
    have hsr_lim : Tendsto (fun k ↦ (Ks : ℝ) * Real.sqrt (rSeq k)) atTop (𝓝 0) := by
      simpa using (hr_lim.sqrt).const_mul (Ks : ℝ)
    filter_upwards [Metric.tendsto_nhds.mp hsr_lim ε' hε'] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg Ks.coe_nonneg (Real.sqrt_nonneg _))] at hk
    rw [dist_eq_norm]
    exact (hySm_err k (Metric.mem_closedBall_self hδloc.le)).trans_lt hk
  have hΦ_xBar_lim : Tendsto (fun k ↦ Φ k xBar) atTop (𝓝 (P.upperObj xBar yBar)) := by
    have hF_lim : Tendsto (fun k ↦ P.upperObj xBar (ySm (rSeq k) 1 xBar)) atTop
        (𝓝 (P.upperObj xBar yBar)) :=
      (hF_cont.tendsto (WithLp.toLp 2 (xBar, yBar))).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.continuous.tendsto _ |>.comp
          (tendsto_const_nhds.prodMk_nhds hySm_xBar_lim))
    let R_g : ℝ := (Ks : ℝ) * Real.sqrt r₀ + 1
    have hR_g : 0 < R_g := by positivity
    let B_g : Set (WithLp 2 (Euc d × Euc l)) := Metric.closedBall (WithLp.toLp 2 (xBar, yBar)) R_g
    have hB_compact : IsCompact B_g := isCompact_closedBall _ _
    have hB_ne : B_g.Nonempty := ⟨WithLp.toLp 2 (xBar, yBar), Metric.mem_closedBall_self hR_g.le⟩
    obtain ⟨zG, _, hzG_max⟩ := hB_compact.exists_isMaxOn hB_ne
      (hG1.continuous_fderiv one_ne_zero).norm.continuousOn
    obtain ⟨zH, _, hzH_max⟩ := hB_compact.exists_isMaxOn hB_ne
      (hH1.continuous_fderiv one_ne_zero).norm.continuousOn
    let LG : ℝ := ‖fderiv ℝ (fun z : WithLp 2 (Euc d × Euc l) ↦ P.upperIneq z.ofLp.1 z.ofLp.2) zG‖
    let LH : ℝ := ‖fderiv ℝ (fun z : WithLp 2 (Euc d × Euc l) ↦ P.upperEq z.ofLp.1 z.ofLp.2) zH‖
    have hmem_B : ∀ k : ℕ, WithLp.toLp 2 (xBar, ySm (rSeq k) 1 xBar) ∈ B_g := fun k ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show WithLp.toLp 2 (xBar, ySm (rSeq k) 1 xBar) - WithLp.toLp 2 (xBar, yBar) =
          WithLp.toLp 2 ((0 : Euc d), ySm (rSeq k) 1 xBar - yBar) from lpInj (by simp) rfl,
        WithLp.norm_toLp_snd, ← hy_bar]
      have hpow : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
      have hle : Real.sqrt (rSeq k) ≤ Real.sqrt r₀ :=
        Real.sqrt_le_sqrt (div_le_self hr₀.le hpow)
      exact (hySm_err k (Metric.mem_closedBall_self hδloc.le)).trans
        ((mul_le_mul_of_nonneg_left hle Ks.coe_nonneg).trans (by dsimp [R_g]; linarith))
    have hG_lip_k : ∀ k : ℕ,
        ‖P.upperIneq xBar (ySm (rSeq k) 1 xBar) - P.upperIneq xBar yBar‖ ≤
          LG * ((Ks : ℝ) * Real.sqrt (rSeq k)) := fun k ↦ by
      have hmv := (convex_closedBall (WithLp.toLp 2 (xBar, yBar))
          R_g).norm_image_sub_le_of_norm_fderiv_le
        (f := fun z : WithLp 2 (Euc d × Euc l) ↦ P.upperIneq z.ofLp.1 z.ofLp.2)
        (fun z _ ↦ hG1.differentiable one_ne_zero z) (fun z hz ↦ hzG_max hz)
        (Metric.mem_closedBall_self hR_g.le) (hmem_B k)
      have hdist : ‖WithLp.toLp 2 (xBar, ySm (rSeq k) 1 xBar) - WithLp.toLp 2 (xBar, yBar)‖ =
          ‖ySm (rSeq k) 1 xBar - ySol xBar‖ := by
        rw [show WithLp.toLp 2 (xBar, ySm (rSeq k) 1 xBar) - WithLp.toLp 2 (xBar, yBar) =
            WithLp.toLp 2 ((0 : Euc d), ySm (rSeq k) 1 xBar - yBar) from lpInj (by simp) rfl,
          WithLp.norm_toLp_snd, hy_bar]
      rw [hdist] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left (hySm_err k (Metric.mem_closedBall_self hδloc.le))
        (norm_nonneg _))
    have hH_lip_k : ∀ k : ℕ,
        ‖P.upperEq xBar (ySm (rSeq k) 1 xBar) - P.upperEq xBar yBar‖ ≤
          LH * ((Ks : ℝ) * Real.sqrt (rSeq k)) := fun k ↦ by
      have hmv := (convex_closedBall (WithLp.toLp 2 (xBar, yBar))
          R_g).norm_image_sub_le_of_norm_fderiv_le
        (f := fun z : WithLp 2 (Euc d × Euc l) ↦ P.upperEq z.ofLp.1 z.ofLp.2)
        (fun z _ ↦ hH1.differentiable one_ne_zero z) (fun z hz ↦ hzH_max hz)
        (Metric.mem_closedBall_self hR_g.le) (hmem_B k)
      have hdist : ‖WithLp.toLp 2 (xBar, ySm (rSeq k) 1 xBar) - WithLp.toLp 2 (xBar, yBar)‖ =
          ‖ySm (rSeq k) 1 xBar - ySol xBar‖ := by
        rw [show WithLp.toLp 2 (xBar, ySm (rSeq k) 1 xBar) - WithLp.toLp 2 (xBar, yBar) =
            WithLp.toLp 2 ((0 : Euc d), ySm (rSeq k) 1 xBar - yBar) from lpInj (by simp) rfl,
          WithLp.norm_toLp_snd, hy_bar]
      rw [hdist] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left (hySm_err k (Metric.mem_closedBall_self hδloc.le))
        (norm_nonneg _))
    let Cpen : ℝ := ((p : ℝ) * (LG * (Ks : ℝ)) ^ 2 + (q : ℝ) * (LH * (Ks : ℝ)) ^ 2) * r₀ / 2
    have hpen_le : ∀ k : ℕ,
        (cSeq k / 2) * (∑ i : Fin p, max (0 : ℝ) (P.upperIneq xBar (ySm (rSeq k) 1 xBar) i) ^ 2 +
          ∑ j : Fin q, P.upperEq xBar (ySm (rSeq k) 1 xBar) j ^ 2) ≤ Cpen / ((k : ℝ) + 1) ^ 3 := by
      intro k
      have hG_i : ∀ i : Fin p,
          max (0 : ℝ) (P.upperIneq xBar (ySm (rSeq k) 1 xBar) i) ^ 2 ≤
            (LG * (Ks : ℝ)) ^ 2 * rSeq k := fun i ↦ by
        have hc : |P.upperIneq xBar (ySm (rSeq k) 1 xBar) i - P.upperIneq xBar yBar i| ≤
            LG * ((Ks : ℝ) * Real.sqrt (rSeq k)) :=
          (show |P.upperIneq xBar (ySm (rSeq k) 1 xBar) i - P.upperIneq xBar yBar i| ≤
              ‖P.upperIneq xBar (ySm (rSeq k) 1 xBar) - P.upperIneq xBar yBar‖ by
            simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le
              (P.upperIneq xBar (ySm (rSeq k) 1 xBar) - P.upperIneq xBar yBar) i).trans (hG_lip_k k)
        have hm : max (0 : ℝ) (P.upperIneq xBar (ySm (rSeq k) 1 xBar) i) ≤
            LG * (Ks : ℝ) * Real.sqrt (rSeq k) :=
          max_le (by positivity) (by linarith [(abs_le.mp hc).2, hG_bar i])
        exact (pow_le_pow_left₀ (le_max_left _ _) hm 2).trans_eq (by
          rw [mul_pow, Real.sq_sqrt (hr_pos k).le])
      have hH_j : ∀ j : Fin q, P.upperEq xBar (ySm (rSeq k) 1 xBar) j ^ 2 ≤
          (LH * (Ks : ℝ)) ^ 2 * rSeq k := fun j ↦ by
        have hj0 : P.upperEq xBar yBar j = 0 := by rw [hH_bar]; rfl
        have hc : |P.upperEq xBar (ySm (rSeq k) 1 xBar) j| ≤
            LH * ((Ks : ℝ) * Real.sqrt (rSeq k)) := by
          simpa [hj0, Real.norm_eq_abs] using (PiLp.norm_apply_le
            (P.upperEq xBar (ySm (rSeq k) 1 xBar) - P.upperEq xBar yBar) j).trans (hH_lip_k k)
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hc 2).trans_eq (by
          rw [mul_pow, mul_pow, Real.sq_sqrt (hr_pos k).le]; ring)
      have hsumG : ∑ i : Fin p, max (0 : ℝ) (P.upperIneq xBar (ySm (rSeq k) 1 xBar) i) ^ 2 ≤
          (p : ℝ) * (LG * (Ks : ℝ)) ^ 2 * rSeq k :=
        (Finset.sum_le_sum fun i _ ↦ hG_i i).trans_eq (by
          simp [Finset.sum_const, nsmul_eq_mul]; ring)
      have hsumH : ∑ j : Fin q, P.upperEq xBar (ySm (rSeq k) 1 xBar) j ^ 2 ≤
          (q : ℝ) * (LH * (Ks : ℝ)) ^ 2 * rSeq k :=
        (Finset.sum_le_sum fun j _ ↦ hH_j j).trans_eq (by
          simp [Finset.sum_const, nsmul_eq_mul]; ring)
      calc (cSeq k / 2) * (∑ i : Fin p, max (0 : ℝ) (P.upperIneq xBar (ySm (rSeq k) 1 xBar) i) ^ 2 +
            ∑ j : Fin q, P.upperEq xBar (ySm (rSeq k) 1 xBar) j ^ 2)
          ≤ (cSeq k / 2) * (((p : ℝ) * (LG * (Ks : ℝ)) ^ 2 +
              (q : ℝ) * (LH * (Ks : ℝ)) ^ 2) * rSeq k) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = Cpen / ((k : ℝ) + 1) ^ 3 := by
            dsimp only [Cpen, cSeq, rSeq]
            have hne : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]
    have h_cpen : Tendsto (fun k : ℕ ↦ Cpen / ((k : ℝ) + 1) ^ 3) atTop (𝓝 0) := by
      have h0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 3).const_mul Cpen
      simpa [div_eq_mul_inv, inv_pow] using h0
    have hpen_lim : Tendsto (fun k ↦ (cSeq k / 2) *
        (∑ i : Fin p, max (0 : ℝ) (P.upperIneq xBar (ySm (rSeq k) 1 xBar) i) ^ 2 +
          ∑ j : Fin q, P.upperEq xBar (ySm (rSeq k) 1 xBar) j ^ 2)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_cpen
        (fun k ↦ mul_nonneg (by positivity) (add_nonneg
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
        hpen_le
    simpa [Φ, sub_self, norm_zero] using
      (hF_lim.add hpen_lim).add (tendsto_const_nhds (x := (0 : ℝ)))
  obtain ⟨MF_ub, hMF_ub⟩ := hΦ_xBar_lim.bddAbove_range
  let B_big : Set (WithLp 2 (Euc d × Euc l)) :=
    Metric.closedBall (WithLp.toLp 2 (xBar, yBar)) (δloc + (Ks : ℝ) * (δloc + Real.sqrt r₀) + 1)
  have hB_big_compact : IsCompact B_big := isCompact_closedBall _ _
  have hB_big_ne : B_big.Nonempty :=
    ⟨WithLp.toLp 2 (xBar, yBar), Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨zF_min, _, hzF_min⟩ := hB_big_compact.exists_isMinOn hB_big_ne hF_cont.continuousOn
  have hy_in_B_big : ∀ k : ℕ, WithLp.toLp 2 (xSeq k, ySm (rSeq k) 1 (xSeq k)) ∈ B_big := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show WithLp.toLp 2 (xSeq k, ySm (rSeq k) 1 (xSeq k)) - WithLp.toLp 2 (xBar, yBar) =
        WithLp.toLp 2 (xSeq k - xBar, ySm (rSeq k) 1 (xSeq k) - yBar) from lpInj rfl rfl]
    have hx_d : ‖xSeq k - xBar‖ ≤ δloc := by
      simpa [S, Metric.mem_closedBall, dist_eq_norm] using hxSeq_S k
    have hl := hsm_lip (rSeq k) 0 1 1 (hr_pos k).le le_rfl zero_lt_one zero_lt_one
      (hr_ball k) (Metric.mem_ball_self hδs) (xSeq k) xBar (hS_sub_sm (hxSeq_S k))
      (Metric.mem_ball_self hδs)
    have hb := hsm_bar 1 zero_lt_one (Metric.mem_ball_self hδs)
    rw [hb.1, hb.2, Real.sqrt_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hl
    have hpow : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    have hsq : Real.sqrt (rSeq k) ≤ Real.sqrt r₀ := Real.sqrt_le_sqrt (div_le_self hr₀.le hpow)
    have hy_d : ‖ySm (rSeq k) 1 (xSeq k) - yBar‖ ≤ (Ks : ℝ) * (δloc + Real.sqrt r₀) :=
      (WithLp.norm_fst_le (x := WithLp.toLp 2 (ySm (rSeq k) 1 (xSeq k), sSm (rSeq k) 1
        (xSeq k)) - WithLp.toLp 2 (yBar, uBar))).trans (hl.trans
        (mul_le_mul_of_nonneg_left (add_le_add hx_d hsq) Ks.coe_nonneg))
    exact (lpNormLe _ _).trans (by linarith)
  have hxSeq_lim : Tendsto xSeq atTop (𝓝 xBar) := by
    refine tendsto_of_compact_subseq_eq hS_compact hxSeq_S fun φ xStar hφ hx_sub ↦ ?_
    have hxStar_S : xStar ∈ S := hS_compact.isClosed.mem_of_tendsto hx_sub (Eventually.of_forall
      fun j ↦ hxSeq_S (φ j))
    have hy_sub : Tendsto (fun j ↦ ySm (rSeq (φ j)) 1 (xSeq (φ j))) atTop (𝓝 (ySol xStar)) := by
      rw [Metric.tendsto_nhds]
      intro ε' hε'
      have hx_d := Metric.tendsto_nhds.mp hx_sub (ε' / (2 * ((Ks : ℝ) + 1))) (by positivity)
      have hr_d := Metric.tendsto_nhds.mp (hr_lim.comp hφ.tendsto_atTop)
        ((ε' / (2 * ((Ks : ℝ) + 1))) ^ 2) (by positivity)
      filter_upwards [hx_d, hr_d] with j hxj hrj
      dsimp only [Function.comp_apply] at hrj
      rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos (φ j))] at hrj
      rw [dist_eq_norm, ← hS_y_eq xStar hxStar_S]
      have hl := hsm_lip (rSeq (φ j)) 0 1 1 (hr_pos (φ j)).le le_rfl zero_lt_one zero_lt_one
        (hr_ball (φ j)) (Metric.mem_ball_self hδs) (xSeq (φ j)) xStar
        (hS_sub_sm (hxSeq_S (φ j))) (hS_sub_sm hxStar_S)
      rw [Real.sqrt_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hl
      have hy_j := (WithLp.norm_fst_le (x := WithLp.toLp 2 (ySm (rSeq (φ j)) 1 (xSeq (φ j)),
        sSm (rSeq (φ j)) 1 (xSeq (φ j))) - WithLp.toLp 2 (ySm 0 1 xStar, sSm 0 1 xStar))).trans hl
      rw [dist_eq_norm] at hxj
      have hsq_j : Real.sqrt (rSeq (φ j)) < ε' / (2 * ((Ks : ℝ) + 1)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ ε' / (2 * ((Ks : ℝ) + 1)))]
        exact Real.sqrt_lt_sqrt (hr_pos (φ j)).le hrj
      calc ‖ySm (rSeq (φ j)) 1 (xSeq (φ j)) - ySm 0 1 xStar‖
          ≤ (Ks : ℝ) * (‖xSeq (φ j) - xStar‖ + Real.sqrt (rSeq (φ j))) := hy_j
        _ ≤ ((Ks : ℝ) + 1) * (‖xSeq (φ j) - xStar‖ + Real.sqrt (rSeq (φ j))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ < ((Ks : ℝ) + 1) * (ε' / (2 * ((Ks : ℝ) + 1)) + ε' / (2 * ((Ks : ℝ) + 1))) :=
            mul_lt_mul_of_pos_left (add_lt_add hxj hsq_j) (by positivity)
        _ = ε' := by field_simp [(by positivity : 0 < (Ks : ℝ) + 1)]; ring
    have hxy_sub : Tendsto (fun j ↦ WithLp.toLp 2 (xSeq (φ j), ySm (rSeq (φ j)) 1 (xSeq (φ j))))
        atTop (𝓝 (WithLp.toLp 2 (xStar, ySol xStar))) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.continuous.tendsto _ |>.comp
        (hx_sub.prodMk_nhds hy_sub)
    let pen : ℕ → ℝ := fun k ↦
      ∑ i : Fin p, max (0 : ℝ) (P.upperIneq (xSeq k) (ySm (rSeq k) 1 (xSeq k)) i) ^ 2 +
        ∑ j : Fin q, P.upperEq (xSeq k) (ySm (rSeq k) 1 (xSeq k)) j ^ 2
    have hpen_bd : ∀ k : ℕ, 0 ≤ pen k ∧ pen k ≤ (2 / cSeq k) * (MF_ub - P.upperObj zF_min.ofLp.1
        zF_min.ofLp.2) := fun k ↦ by
      have hp_nn : 0 ≤ pen k := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hmin_k : Φ k (xSeq k) ≤ Φ k xBar := hxSeq_min k (Metric.mem_closedBall_self hδloc.le)
      have hΦ_k_le : Φ k xBar ≤ MF_ub := hMF_ub ⟨k, rfl⟩
      have hF_ge : P.upperObj zF_min.ofLp.1 zF_min.ofLp.2 ≤
          P.upperObj (xSeq k) (ySm (rSeq k) 1 (xSeq k)) := hzF_min (hy_in_B_big k)
      have hprox_nn : 0 ≤ (1 / 2 : ℝ) * ‖xSeq k - xBar‖ ^ 2 := by positivity
      have hprod : (cSeq k / 2) * pen k ≤ MF_ub - P.upperObj zF_min.ofLp.1 zF_min.ofLp.2 := by
        dsimp only [Φ, pen] at hmin_k hΦ_k_le ⊢
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, add_zero] at hmin_k hΦ_k_le
        linarith
      refine ⟨hp_nn, ?_⟩
      calc pen k = (2 / cSeq k) * ((cSeq k / 2) * pen k) := by field_simp [(hc_pos k).ne']
        _ ≤ (2 / cSeq k) * (MF_ub - P.upperObj zF_min.ofLp.1 zF_min.ofLp.2) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
    have hpen_ub_lim : Tendsto (fun j ↦ (2 / cSeq (φ j)) * (MF_ub - P.upperObj zF_min.ofLp.1
        zF_min.ofLp.2)) atTop (𝓝 0) := by
      have h0 := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        hφ.tendsto_atTop).const_mul 2).mul_const (MF_ub - P.upperObj zF_min.ofLp.1 zF_min.ofLp.2)
      simpa [cSeq, div_eq_mul_inv] using h0
    have hpen_zero : Tendsto (fun j ↦ pen (φ j)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpen_ub_lim
        (fun j ↦ (hpen_bd (φ j)).1) (fun j ↦ (hpen_bd (φ j)).2)
    have hpen_lim : Tendsto (fun j ↦ pen (φ j)) atTop
        (𝓝 (∑ i : Fin p, max (0 : ℝ) (P.upperIneq xStar (ySol xStar) i) ^ 2 +
          ∑ j : Fin q, P.upperEq xStar (ySol xStar) j ^ 2)) :=
      (tendsto_finset_sum Finset.univ fun i _ ↦
        ((continuous_const.max ((EuclideanSpace.proj i : Euc p →L[ℝ] ℝ).continuous.comp
          hG_cont)).pow 2).tendsto _ |>.comp hxy_sub).add
        (tendsto_finset_sum Finset.univ fun j _ ↦
          (((EuclideanSpace.proj j : Euc q →L[ℝ] ℝ).continuous.comp
            hH_cont).pow 2).tendsto _ |>.comp hxy_sub)
    have hpen_eq0 := tendsto_nhds_unique hpen_lim hpen_zero
    have hxStar_sp : xStar ∈ P.spFeasibleSet ySol := by
      rw [P.mem_spFeasibleSet_iff]
      have hsumG0 : ∑ i : Fin p, max (0 : ℝ) (P.upperIneq xStar (ySol xStar) i) ^ 2 = 0 := by
        have ha := Finset.sum_nonneg (s := Finset.univ)
          fun i _ ↦ sq_nonneg (max (0 : ℝ) (P.upperIneq xStar (ySol xStar) i))
        have hb := Finset.sum_nonneg (s := Finset.univ)
          fun j _ ↦ sq_nonneg (P.upperEq xStar (ySol xStar) j)
        linarith
      have hsumH0 : ∑ j : Fin q, P.upperEq xStar (ySol xStar) j ^ 2 = 0 := by
        have ha := Finset.sum_nonneg (s := Finset.univ)
          fun i _ ↦ sq_nonneg (max (0 : ℝ) (P.upperIneq xStar (ySol xStar) i))
        have hb := Finset.sum_nonneg (s := Finset.univ)
          fun j _ ↦ sq_nonneg (P.upperEq xStar (ySol xStar) j)
        linarith
      refine ⟨fun i ↦ ?_, by ext j; exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun _ _ ↦ sq_nonneg _).mp hsumH0 j (Finset.mem_univ j))⟩
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsumG0 i
        (Finset.mem_univ i)
      exact (max_eq_left_iff.mp (sq_eq_zero_iff.mp hsq0))
    have hF_opt : P.upperObj xBar yBar ≤ P.upperObj xStar (ySol xStar) := by
      rw [← hy_bar]; exact hU_min_le xStar hxStar_S hxStar_sp
    have hsub_ub : Tendsto (fun j ↦ P.upperObj (xSeq (φ j)) (ySm (rSeq (φ j)) 1 (xSeq (φ j))) +
        (1 / 2 : ℝ) * ‖xSeq (φ j) - xBar‖ ^ 2) atTop
        (𝓝 (P.upperObj xStar (ySol xStar) + (1 / 2 : ℝ) * ‖xStar - xBar‖ ^ 2)) :=
      (hF_cont.tendsto _ |>.comp hxy_sub).add
        ((continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).tendsto _ |>.comp
          hx_sub)
    have hle_lim : P.upperObj xStar (ySol xStar) + (1 / 2 : ℝ) * ‖xStar - xBar‖ ^ 2 ≤
        P.upperObj xBar yBar :=
      le_of_tendsto_of_tendsto hsub_ub (hΦ_xBar_lim.comp hφ.tendsto_atTop)
        (Eventually.of_forall fun j ↦ by
          have hp_nn : 0 ≤ (cSeq (φ j) / 2) * pen (φ j) := mul_nonneg (by positivity)
            (hpen_bd (φ j)).1
          have hmin_j : Φ (φ j) (xSeq (φ j)) ≤ Φ (φ j) xBar :=
            hxSeq_min (φ j) (Metric.mem_closedBall_self hδloc.le)
          dsimp only [Φ, pen, Function.comp_apply] at hmin_j hp_nn ⊢
          simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero, add_zero] at hmin_j ⊢
          linarith)
    have hns0 : ‖xStar - xBar‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hns0 (sq_nonneg _))))
  refine ⟨rSeq, cSeq, xSeq, fun k ↦ ⟨hr_pos k, hc_pos k, hxSeq_S k, hr_ball k⟩,
    hr_lim, hxSeq_lim, ?_⟩
  filter_upwards [hxSeq_lim.eventually (Metric.ball_mem_nhds xBar hδloc)] with k hk_ball
  have hloc_min : IsLocalMin (Φ k) (xSeq k) := by
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
    exact ⟨Metric.ball xBar δloc, Metric.isOpen_ball.mem_nhds hk_ball,
      fun x' hx' ↦ hxSeq_min k (Metric.ball_subset_closedBall hx')⟩
  have hgr := hloc_min.hasFDerivAt_eq_zero
    ((hasGradientAt_iff_hasFDerivAt.mp (P.hasGradientAt_penaltyObj hsmooth (cSeq k) xBar
      (xSeq k) (hySm_diff k (xSeq k) (hS_sub_sm (hxSeq_S k))))).congr_fderiv rfl)
    |> congr_arg (InnerProductSpace.toDual ℝ (Euc d)).symm |>.trans (map_zero _)
  simpa [gradient] using hgr

private lemma penalty_multipliers_bdd (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness)
    {xBar : Euc d} {yBar : Euc l} {uBar : Euc m}
    (henn : P.HasENNAMCQ xBar yBar uBar)
    (hG_bar : ∀ i : Fin p, P.upperIneq xBar yBar i ≤ 0) (hH_bar : P.upperEq xBar yBar = 0)
    {xSeq : ℕ → Euc d} {ySeq : ℕ → Euc l} {VSeq : ℕ → (Euc d →L[ℝ] Euc l)}
    {lamSeq : ℕ → Euc p} {muSeq : ℕ → Euc q}
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) {VBar : Euc d →L[ℝ] Euc l}
    (hVBar_mem : VBar ∈ P.clarkePrimalBoundSet xBar yBar uBar)
    (hx_lim : Tendsto (fun j ↦ xSeq (φ j)) atTop (𝓝 xBar))
    (hy_lim : Tendsto (fun j ↦ ySeq (φ j)) atTop (𝓝 yBar))
    (hV_lim : Tendsto (fun j ↦ VSeq (φ j)) atTop (𝓝 VBar))
    (hlam_nn : ∀ k i, 0 ≤ lamSeq k i)
    (hlam_inact : ∀ i : Fin p, P.upperIneq xBar yBar i < 0 → ∀ᶠ k in atTop, lamSeq k i = 0)
    (hstat_ev : ∀ᶠ k in atTop,
      ∇ (fun x' ↦ P.upperObj x' (ySeq k)) (xSeq k) +
        (fderiv ℝ (fun x' ↦ P.upperIneq x' (ySeq k)) (xSeq k)).adjoint (lamSeq k) +
        (fderiv ℝ (fun x' ↦ P.upperEq x' (ySeq k)) (xSeq k)).adjoint (muSeq k) +
        (VSeq k).adjoint (∇ (P.upperObj (xSeq k)) (ySeq k) +
          (fderiv ℝ (P.upperIneq (xSeq k)) (ySeq k)).adjoint (lamSeq k) +
          (fderiv ℝ (P.upperEq (xSeq k)) (ySeq k)).adjoint (muSeq k)) +
        (xSeq k - xBar) = 0) :
    Bornology.IsBounded (Set.range fun j : ℕ ↦ WithLp.toLp 2 (lamSeq (φ j), muSeq (φ j))) := by
  rcases P.contUpperDerivs hsmooth with ⟨hc_Fx, hc_Fy, hc_Gx, hc_Gy, hc_Hx, hc_Hy⟩
  have hxy_sub : Tendsto (fun j ↦ (xSeq (φ j), ySeq (φ j))) atTop (𝓝 (xBar, yBar)) :=
    hx_lim.prodMk_nhds hy_lim
  rw [Metric.isBounded_iff_subset_closedBall (0 : WithLp 2 (Euc p × Euc q))]
  by_contra hnot
  push Not at hnot
  have hex_n : ∀ n : ℕ, ∃ j ≥ n,
      (n : ℝ) + 1 ≤ ‖WithLp.toLp 2 (lamSeq (φ j), muSeq (φ j))‖ := fun n ↦ by
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Set.not_subset.mp (hnot ((n : ℝ) + 1))
    by_cases hjn : n ≤ j
    · exact ⟨j, hjn, (not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hj)).le⟩
    · obtain ⟨_, ⟨j', rfl⟩, hj'⟩ := Set.not_subset.mp (hnot (max ((n : ℝ) + 1)
        (∑ a ∈ Finset.range (n + 1), ‖WithLp.toLp 2 (lamSeq (φ a), muSeq (φ a))‖ + 1)))
      have hj'_gt : max ((n : ℝ) + 1)
          (∑ a ∈ Finset.range (n + 1), ‖WithLp.toLp 2 (lamSeq (φ a), muSeq (φ a))‖ + 1) <
          ‖WithLp.toLp 2 (lamSeq (φ j'), muSeq (φ j'))‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hj'
      have hj'_ge : n ≤ j' := by
        by_contra hlt
        have hmem : j' ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum (f := fun a ↦
          ‖WithLp.toLp 2 (lamSeq (φ a), muSeq (φ a))‖) (fun _ _ ↦ norm_nonneg _) hmem
        linarith [le_max_right ((n : ℝ) + 1)
          (∑ a ∈ Finset.range (n + 1), ‖WithLp.toLp 2 (lamSeq (φ a), muSeq (φ a))‖ + 1)]
      exact ⟨j', hj'_ge, (le_max_left _ _).trans hj'_gt.le⟩
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex_n 0)) fun k prev ↦
    Classical.choose (hex_n (max (k + 1) (prev + 1)))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
    have hk := (Classical.choose_spec (hex_n (max (k + 1) (ψ k + 1)))).1
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) hk
  have hψ_norm : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖WithLp.toLp 2 (lamSeq (φ (ψ k)),
      muSeq (φ (ψ k)))‖ := fun k ↦ by
    cases k with
    | zero => simpa [ψ] using (Classical.choose_spec (hex_n 0)).2
    | succ k =>
      have hk := (Classical.choose_spec (hex_n (max (k + 1) (ψ k + 1)))).2
      have hle : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((max (k + 1) (ψ k + 1) : ℕ) : ℝ) + 1 := by
        gcongr; exact le_max_left _ _
      exact hle.trans hk
  let nSeq : ℕ → ℝ := fun k ↦ ‖WithLp.toLp 2 (lamSeq (φ (ψ k)), muSeq (φ (ψ k)))‖
  have hn_pos : ∀ k : ℕ, 0 < nSeq k := fun k ↦ lt_of_lt_of_le (by positivity) (hψ_norm k)
  have hn_inv : Tendsto (fun k ↦ (nSeq k)⁻¹) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun k ↦ inv_nonneg.mpr (hn_pos k).le)
      (fun k ↦ by
        dsimp only [nSeq]
        exact (one_div _).symm.le.trans (one_div_le_one_div_of_le (by positivity) (hψ_norm k)))
  let uUnit : ℕ → WithLp 2 (Euc p × Euc q) := fun k ↦
    (nSeq k)⁻¹ • WithLp.toLp 2 (lamSeq (φ (ψ k)), muSeq (φ (ψ k)))
  have hu_sph : ∀ k : ℕ, uUnit k ∈ Metric.sphere (0 : WithLp 2 (Euc p × Euc q)) 1 := fun k ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hn_pos k)]
    exact inv_mul_cancel₀ (hn_pos k).ne'
  obtain ⟨u0, hu0_sph, χ, hχ_mono, hu0_lim⟩ :=
    (isCompact_sphere (0 : WithLp 2 (Euc p × Euc q)) 1).tendsto_subseq hu_sph
  let lam0 : Euc p := u0.ofLp.1
  let mu0 : Euc q := u0.ofLp.2
  have hlam0_lim : Tendsto (fun n ↦ (nSeq (χ n))⁻¹ • lamSeq (φ (ψ (χ n)))) atTop (𝓝 lam0) :=
    (WithLp.fstL 2 ℝ (Euc p) (Euc q)).continuous.tendsto u0 |>.comp hu0_lim
  have hmu0_lim : Tendsto (fun n ↦ (nSeq (χ n))⁻¹ • muSeq (φ (ψ (χ n)))) atTop (𝓝 mu0) :=
    (WithLp.sndL 2 ℝ (Euc p) (Euc q)).continuous.tendsto u0 |>.comp hu0_lim
  have hlam0_nn : ∀ i : Fin p, 0 ≤ lam0 i := fun i ↦
    ge_of_tendsto (((EuclideanSpace.proj i : Euc p →L[ℝ] ℝ).continuous.tendsto lam0).comp
      hlam0_lim) (Eventually.of_forall fun n ↦
        smul_nonneg (inv_nonneg.mpr (hn_pos _).le) (hlam_nn _ i))
  have hidx : Tendsto (fun n ↦ φ (ψ (χ n))) atTop atTop :=
    (hφ_mono.comp (hψ_mono.comp hχ_mono)).tendsto_atTop
  have hxy_χ : Tendsto (fun n ↦ (xSeq (φ (ψ (χ n))), ySeq (φ (ψ (χ n))))) atTop
      (𝓝 (xBar, yBar)) := hxy_sub.comp (hψ_mono.comp hχ_mono).tendsto_atTop
  have hV_χ : Tendsto (fun n ↦ VSeq (φ (ψ (χ n)))) atTop (𝓝 VBar) :=
    hV_lim.comp (hψ_mono.comp hχ_mono).tendsto_atTop
  have hn_inv_χ : Tendsto (fun n ↦ (nSeq (χ n))⁻¹) atTop (𝓝 0) :=
    hn_inv.comp hχ_mono.tendsto_atTop
  have hscale_stat : Tendsto (fun n ↦
      (nSeq (χ n))⁻¹ • ∇ (fun x' ↦ P.upperObj x' (ySeq (φ (ψ (χ n))))) (xSeq (φ (ψ (χ n)))) +
      (fderiv ℝ (fun x' ↦ P.upperIneq x' (ySeq (φ (ψ (χ n))))) (xSeq (φ (ψ (χ n))))).adjoint
        ((nSeq (χ n))⁻¹ • lamSeq (φ (ψ (χ n)))) +
      (fderiv ℝ (fun x' ↦ P.upperEq x' (ySeq (φ (ψ (χ n))))) (xSeq (φ (ψ (χ n))))).adjoint
        ((nSeq (χ n))⁻¹ • muSeq (φ (ψ (χ n)))) +
      (VSeq (φ (ψ (χ n)))).adjoint
        ((nSeq (χ n))⁻¹ • ∇ (P.upperObj (xSeq (φ (ψ (χ n))))) (ySeq (φ (ψ (χ n)))) +
        (fderiv ℝ (P.upperIneq (xSeq (φ (ψ (χ n))))) (ySeq (φ (ψ (χ n))))).adjoint
          ((nSeq (χ n))⁻¹ • lamSeq (φ (ψ (χ n)))) +
        (fderiv ℝ (P.upperEq (xSeq (φ (ψ (χ n))))) (ySeq (φ (ψ (χ n))))).adjoint
          ((nSeq (χ n))⁻¹ • muSeq (φ (ψ (χ n))))) +
      (nSeq (χ n))⁻¹ • (xSeq (φ (ψ (χ n))) - xBar)) atTop
      (𝓝 (0 + (fderiv ℝ (fun x ↦ P.upperIneq x yBar) xBar).adjoint lam0 +
        (fderiv ℝ (fun x ↦ P.upperEq x yBar) xBar).adjoint mu0 +
        VBar.adjoint (0 + (fderiv ℝ (P.upperIneq xBar) yBar).adjoint lam0 +
          (fderiv ℝ (P.upperEq xBar) yBar).adjoint mu0) + 0)) := by
    have htF1 : Tendsto (fun n ↦ (nSeq (χ n))⁻¹ •
        ∇ (fun x' ↦ P.upperObj x' (ySeq (φ (ψ (χ n))))) (xSeq (φ (ψ (χ n)))))
        atTop (𝓝 (0 : Euc d)) := by
      simpa [zero_smul] using hn_inv_χ.smul ((hc_Fx.tendsto _).comp hxy_χ)
    have htF2 : Tendsto (fun n ↦ (nSeq (χ n))⁻¹ •
        ∇ (P.upperObj (xSeq (φ (ψ (χ n))))) (ySeq (φ (ψ (χ n)))))
        atTop (𝓝 (0 : Euc l)) := by
      simpa [zero_smul] using hn_inv_χ.smul ((hc_Fy.tendsto _).comp hxy_χ)
    have htGx : Tendsto (fun n ↦ (fderiv ℝ (fun x' ↦ P.upperIneq x' (ySeq (φ (ψ (χ n)))))
        (xSeq (φ (ψ (χ n))))).adjoint ((nSeq (χ n))⁻¹ • lamSeq (φ (ψ (χ n))))) atTop
        (𝓝 ((fderiv ℝ (fun x ↦ P.upperIneq x yBar) xBar).adjoint lam0)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
          ((hc_Gx.tendsto _).comp hxy_χ)).prodMk_nhds hlam0_lim)
    have htHx : Tendsto (fun n ↦ (fderiv ℝ (fun x' ↦ P.upperEq x' (ySeq (φ (ψ (χ n)))))
        (xSeq (φ (ψ (χ n))))).adjoint ((nSeq (χ n))⁻¹ • muSeq (φ (ψ (χ n))))) atTop
        (𝓝 ((fderiv ℝ (fun x ↦ P.upperEq x yBar) xBar).adjoint mu0)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
          ((hc_Hx.tendsto _).comp hxy_χ)).prodMk_nhds hmu0_lim)
    have htGy : Tendsto (fun n ↦ (fderiv ℝ (P.upperIneq (xSeq (φ (ψ (χ n)))))
        (ySeq (φ (ψ (χ n))))).adjoint ((nSeq (χ n))⁻¹ • lamSeq (φ (ψ (χ n))))) atTop
        (𝓝 ((fderiv ℝ (P.upperIneq xBar) yBar).adjoint lam0)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
          ((hc_Gy.tendsto _).comp hxy_χ)).prodMk_nhds hlam0_lim)
    have htHy : Tendsto (fun n ↦ (fderiv ℝ (P.upperEq (xSeq (φ (ψ (χ n)))))
        (ySeq (φ (ψ (χ n))))).adjoint ((nSeq (χ n))⁻¹ • muSeq (φ (ψ (χ n))))) atTop
        (𝓝 ((fderiv ℝ (P.upperEq xBar) yBar).adjoint mu0)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
          ((hc_Hy.tendsto _).comp hxy_χ)).prodMk_nhds hmu0_lim)
    have htV : Tendsto (fun n ↦ (VSeq (φ (ψ (χ n)))).adjoint
        ((nSeq (χ n))⁻¹ • ∇ (P.upperObj (xSeq (φ (ψ (χ n))))) (ySeq (φ (ψ (χ n)))) +
          (fderiv ℝ (P.upperIneq (xSeq (φ (ψ (χ n))))) (ySeq (φ (ψ (χ n))))).adjoint
            ((nSeq (χ n))⁻¹ • lamSeq (φ (ψ (χ n)))) +
          (fderiv ℝ (P.upperEq (xSeq (φ (ψ (χ n))))) (ySeq (φ (ψ (χ n))))).adjoint
            ((nSeq (χ n))⁻¹ • muSeq (φ (ψ (χ n)))))) atTop
        (𝓝 (VBar.adjoint (0 + (fderiv ℝ (P.upperIneq xBar) yBar).adjoint lam0 +
          (fderiv ℝ (P.upperEq xBar) yBar).adjoint mu0))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp hV_χ).prodMk_nhds
          ((htF2.add htGy).add htHy))
    have htx : Tendsto (fun n ↦ (nSeq (χ n))⁻¹ • (xSeq (φ (ψ (χ n))) - xBar))
        atTop (𝓝 (0 : Euc d)) := by
      simpa [sub_self, smul_zero] using
        hn_inv_χ.smul ((hx_lim.comp (hψ_mono.comp hχ_mono).tendsto_atTop).sub tendsto_const_nhds)
    exact (((htF1.add htGx).add htHx).add htV).add htx
  have hscale_ev0 : Tendsto (fun n ↦
      (nSeq (χ n))⁻¹ • ∇ (fun x' ↦ P.upperObj x' (ySeq (φ (ψ (χ n))))) (xSeq (φ (ψ (χ n)))) +
      (fderiv ℝ (fun x' ↦ P.upperIneq x' (ySeq (φ (ψ (χ n))))) (xSeq (φ (ψ (χ n))))).adjoint
        ((nSeq (χ n))⁻¹ • lamSeq (φ (ψ (χ n)))) +
      (fderiv ℝ (fun x' ↦ P.upperEq x' (ySeq (φ (ψ (χ n))))) (xSeq (φ (ψ (χ n))))).adjoint
        ((nSeq (χ n))⁻¹ • muSeq (φ (ψ (χ n)))) +
      (VSeq (φ (ψ (χ n)))).adjoint
        ((nSeq (χ n))⁻¹ • ∇ (P.upperObj (xSeq (φ (ψ (χ n))))) (ySeq (φ (ψ (χ n)))) +
        (fderiv ℝ (P.upperIneq (xSeq (φ (ψ (χ n))))) (ySeq (φ (ψ (χ n))))).adjoint
          ((nSeq (χ n))⁻¹ • lamSeq (φ (ψ (χ n)))) +
        (fderiv ℝ (P.upperEq (xSeq (φ (ψ (χ n))))) (ySeq (φ (ψ (χ n))))).adjoint
          ((nSeq (χ n))⁻¹ • muSeq (φ (ψ (χ n))))) +
      (nSeq (χ n))⁻¹ • (xSeq (φ (ψ (χ n))) - xBar)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hidx.eventually hstat_ev] with n hn
    have heq := congr_arg ((nSeq (χ n))⁻¹ • ·) hn
    rw [smul_zero] at heq
    simp only [smul_add, map_add, map_smul, ← add_assoc] at heq ⊢
    exact heq.symm
  have henn_eq := tendsto_nhds_unique hscale_stat hscale_ev0
  simp only [zero_add, add_zero] at henn_eq
  have hlam0_compl : ∀ i : Fin p, lam0 i * P.upperIneq xBar yBar i = 0 := fun i ↦ by
    rcases (hG_bar i).eq_or_lt with h0 | hlt
    · rw [h0, mul_zero]
    · have h0 : lam0 i = 0 := tendsto_nhds_unique
        (((EuclideanSpace.proj i : Euc p →L[ℝ] ℝ).continuous.tendsto lam0).comp hlam0_lim)
        (tendsto_const_nhds.congr' (by
          filter_upwards [hidx.eventually (hlam_inact i hlt)] with n hn
          have hval : (EuclideanSpace.proj i : Euc p →L[ℝ] ℝ)
              ((nSeq (χ n))⁻¹ • lamSeq (φ (ψ (χ n)))) =
              (nSeq (χ n))⁻¹ * lamSeq (φ (ψ (χ n))) i := rfl
          rw [Function.comp_apply, hval, hn, mul_zero]))
      rw [h0, zero_mul]
  have hsum_nn : 0 ≤ (∑ i : Fin p, lam0 i * P.upperIneq xBar yBar i) +
      (∑ j : Fin q, mu0 j * P.upperEq xBar yBar j) := by
    simp [hlam0_compl, hH_bar]
  obtain ⟨hl0, hm0⟩ := (P.hasENNAMCQ_def xBar yBar uBar).mp henn lam0 mu0 hlam0_nn
    ⟨VBar, hVBar_mem, henn_eq⟩ hsum_nn
  have hu0_zero : u0 = 0 := lpInj hl0 hm0
  have h1 := mem_sphere_zero_iff_norm.mp hu0_sph
  simp [hu0_zero] at h1

private lemma isCStationarySP_of_penalty_subseq (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness)
    {xBar : Euc d} {yBar : Euc l} {uBar : Euc m}
    (hkkt : P.IsLowerKKT xBar yBar uBar)
    (henn : P.HasENNAMCQ xBar yBar uBar)
    (hG_bar : ∀ i : Fin p, P.upperIneq xBar yBar i ≤ 0) (hH_bar : P.upperEq xBar yBar = 0)
    {xSeq : ℕ → Euc d} {ySeq : ℕ → Euc l} {VSeq : ℕ → (Euc d →L[ℝ] Euc l)}
    {lamSeq : ℕ → Euc p} {muSeq : ℕ → Euc q}
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) {VBar : Euc d →L[ℝ] Euc l}
    (hVBar_mem : VBar ∈ P.clarkePrimalBoundSet xBar yBar uBar)
    (hx_lim : Tendsto (fun j ↦ xSeq (φ j)) atTop (𝓝 xBar))
    (hy_lim : Tendsto (fun j ↦ ySeq (φ j)) atTop (𝓝 yBar))
    (hV_lim : Tendsto (fun j ↦ VSeq (φ j)) atTop (𝓝 VBar))
    (hlam_nn : ∀ k i, 0 ≤ lamSeq k i)
    (hlam_inact : ∀ i : Fin p, P.upperIneq xBar yBar i < 0 → ∀ᶠ k in atTop, lamSeq k i = 0)
    (hstat_ev : ∀ᶠ k in atTop,
      ∇ (fun x' ↦ P.upperObj x' (ySeq k)) (xSeq k) +
        (fderiv ℝ (fun x' ↦ P.upperIneq x' (ySeq k)) (xSeq k)).adjoint (lamSeq k) +
        (fderiv ℝ (fun x' ↦ P.upperEq x' (ySeq k)) (xSeq k)).adjoint (muSeq k) +
        (VSeq k).adjoint (∇ (P.upperObj (xSeq k)) (ySeq k) +
          (fderiv ℝ (P.upperIneq (xSeq k)) (ySeq k)).adjoint (lamSeq k) +
          (fderiv ℝ (P.upperEq (xSeq k)) (ySeq k)).adjoint (muSeq k)) +
        (xSeq k - xBar) = 0) :
    P.IsCStationarySP xBar yBar uBar := by
  rcases P.contUpperDerivs hsmooth with ⟨hc_Fx, hc_Fy, hc_Gx, hc_Gy, hc_Hx, hc_Hy⟩
  have hmult_bdd := P.penalty_multipliers_bdd hsmooth henn hG_bar hH_bar hφ_mono hVBar_mem
    hx_lim hy_lim hV_lim hlam_nn hlam_inact hstat_ev
  obtain ⟨R_m, hR_m⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hmult_bdd
  obtain ⟨lmBar, _, ψ, hψ_mono, hlm_lim⟩ :=
    (isCompact_closedBall (0 : WithLp 2 (Euc p × Euc q)) R_m).tendsto_subseq
      fun j ↦ hR_m ⟨j, rfl⟩
  let lamBar : Euc p := lmBar.ofLp.1
  let muBar : Euc q := lmBar.ofLp.2
  have hlamBar_lim : Tendsto (fun j ↦ lamSeq (φ (ψ j))) atTop (𝓝 lamBar) :=
    (WithLp.fstL 2 ℝ (Euc p) (Euc q)).continuous.tendsto lmBar |>.comp hlm_lim
  have hmuBar_lim : Tendsto (fun j ↦ muSeq (φ (ψ j))) atTop (𝓝 muBar) :=
    (WithLp.sndL 2 ℝ (Euc p) (Euc q)).continuous.tendsto lmBar |>.comp hlm_lim
  have hidx : Tendsto (fun j ↦ φ (ψ j)) atTop atTop := (hφ_mono.comp hψ_mono).tendsto_atTop
  have hxy_ψ : Tendsto (fun j ↦ (xSeq (φ (ψ j)), ySeq (φ (ψ j)))) atTop (𝓝 (xBar, yBar)) :=
    (hx_lim.prodMk_nhds hy_lim).comp hψ_mono.tendsto_atTop
  have hV_ψ : Tendsto (fun j ↦ VSeq (φ (ψ j))) atTop (𝓝 VBar) :=
    hV_lim.comp hψ_mono.tendsto_atTop
  have hstat_lim : Tendsto (fun j ↦
      ∇ (fun x' ↦ P.upperObj x' (ySeq (φ (ψ j)))) (xSeq (φ (ψ j))) +
        (fderiv ℝ (fun x' ↦ P.upperIneq x' (ySeq (φ (ψ j)))) (xSeq (φ (ψ j)))).adjoint
          (lamSeq (φ (ψ j))) +
        (fderiv ℝ (fun x' ↦ P.upperEq x' (ySeq (φ (ψ j)))) (xSeq (φ (ψ j)))).adjoint
          (muSeq (φ (ψ j))) +
        (VSeq (φ (ψ j))).adjoint (∇ (P.upperObj (xSeq (φ (ψ j)))) (ySeq (φ (ψ j))) +
          (fderiv ℝ (P.upperIneq (xSeq (φ (ψ j)))) (ySeq (φ (ψ j)))).adjoint
            (lamSeq (φ (ψ j))) +
          (fderiv ℝ (P.upperEq (xSeq (φ (ψ j)))) (ySeq (φ (ψ j)))).adjoint
            (muSeq (φ (ψ j)))) +
        (xSeq (φ (ψ j)) - xBar)) atTop
      (𝓝 (∇ (fun x' ↦ P.upperObj x' yBar) xBar +
        (fderiv ℝ (fun x' ↦ P.upperIneq x' yBar) xBar).adjoint lamBar +
        (fderiv ℝ (fun x' ↦ P.upperEq x' yBar) xBar).adjoint muBar +
        VBar.adjoint (∇ (P.upperObj xBar) yBar +
          (fderiv ℝ (P.upperIneq xBar) yBar).adjoint lamBar +
          (fderiv ℝ (P.upperEq xBar) yBar).adjoint muBar) + 0)) := by
    have htFx := (hc_Fx.tendsto _).comp hxy_ψ
    have htFy := (hc_Fy.tendsto _).comp hxy_ψ
    have htGx : Tendsto (fun j ↦ (fderiv ℝ (fun x' ↦ P.upperIneq x' (ySeq (φ (ψ j))))
        (xSeq (φ (ψ j)))).adjoint (lamSeq (φ (ψ j)))) atTop
        (𝓝 ((fderiv ℝ (fun x' ↦ P.upperIneq x' yBar) xBar).adjoint lamBar)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
          ((hc_Gx.tendsto _).comp hxy_ψ)).prodMk_nhds hlamBar_lim)
    have htHx : Tendsto (fun j ↦ (fderiv ℝ (fun x' ↦ P.upperEq x' (ySeq (φ (ψ j))))
        (xSeq (φ (ψ j)))).adjoint (muSeq (φ (ψ j)))) atTop
        (𝓝 ((fderiv ℝ (fun x' ↦ P.upperEq x' yBar) xBar).adjoint muBar)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
          ((hc_Hx.tendsto _).comp hxy_ψ)).prodMk_nhds hmuBar_lim)
    have htGy : Tendsto (fun j ↦ (fderiv ℝ (P.upperIneq (xSeq (φ (ψ j))))
        (ySeq (φ (ψ j)))).adjoint (lamSeq (φ (ψ j)))) atTop
        (𝓝 ((fderiv ℝ (P.upperIneq xBar) yBar).adjoint lamBar)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
          ((hc_Gy.tendsto _).comp hxy_ψ)).prodMk_nhds hlamBar_lim)
    have htHy : Tendsto (fun j ↦ (fderiv ℝ (P.upperEq (xSeq (φ (ψ j))))
        (ySeq (φ (ψ j)))).adjoint (muSeq (φ (ψ j)))) atTop
        (𝓝 ((fderiv ℝ (P.upperEq xBar) yBar).adjoint muBar)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
          ((hc_Hy.tendsto _).comp hxy_ψ)).prodMk_nhds hmuBar_lim)
    have htV : Tendsto (fun j ↦ (VSeq (φ (ψ j))).adjoint
        (∇ (P.upperObj (xSeq (φ (ψ j)))) (ySeq (φ (ψ j))) +
          (fderiv ℝ (P.upperIneq (xSeq (φ (ψ j)))) (ySeq (φ (ψ j)))).adjoint
            (lamSeq (φ (ψ j))) +
          (fderiv ℝ (P.upperEq (xSeq (φ (ψ j)))) (ySeq (φ (ψ j)))).adjoint
            (muSeq (φ (ψ j))))) atTop
        (𝓝 (VBar.adjoint (∇ (P.upperObj xBar) yBar +
          (fderiv ℝ (P.upperIneq xBar) yBar).adjoint lamBar +
          (fderiv ℝ (P.upperEq xBar) yBar).adjoint muBar))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp hV_ψ).prodMk_nhds
          ((htFy.add htGy).add htHy))
    have htx : Tendsto (fun j ↦ xSeq (φ (ψ j)) - xBar) atTop (𝓝 0) := by
      simpa using (hx_lim.comp hψ_mono.tendsto_atTop).sub (tendsto_const_nhds (x := xBar))
    exact (((htFx.add htGx).add htHx).add htV).add htx
  have hstat_zero : Tendsto (fun j ↦
      ∇ (fun x' ↦ P.upperObj x' (ySeq (φ (ψ j)))) (xSeq (φ (ψ j))) +
        (fderiv ℝ (fun x' ↦ P.upperIneq x' (ySeq (φ (ψ j)))) (xSeq (φ (ψ j)))).adjoint
          (lamSeq (φ (ψ j))) +
        (fderiv ℝ (fun x' ↦ P.upperEq x' (ySeq (φ (ψ j)))) (xSeq (φ (ψ j)))).adjoint
          (muSeq (φ (ψ j))) +
        (VSeq (φ (ψ j))).adjoint (∇ (P.upperObj (xSeq (φ (ψ j)))) (ySeq (φ (ψ j))) +
          (fderiv ℝ (P.upperIneq (xSeq (φ (ψ j)))) (ySeq (φ (ψ j)))).adjoint
            (lamSeq (φ (ψ j))) +
          (fderiv ℝ (P.upperEq (xSeq (φ (ψ j)))) (ySeq (φ (ψ j)))).adjoint
            (muSeq (φ (ψ j)))) +
        (xSeq (φ (ψ j)) - xBar)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hidx.eventually hstat_ev |>.mono fun _ h ↦ h.symm)
  have hfinal := tendsto_nhds_unique hstat_lim hstat_zero
  rw [add_zero] at hfinal
  refine (P.isCStationarySP_def xBar yBar uBar).mpr ⟨hG_bar, hH_bar, hkkt, lamBar, muBar,
    fun i ↦ ge_of_tendsto (((EuclideanSpace.proj i : Euc p →L[ℝ] ℝ).continuous.tendsto
      lamBar).comp hlamBar_lim) (Eventually.of_forall fun _ ↦ hlam_nn _ i),
    fun i ↦ ?_, VBar, hVBar_mem, hfinal⟩
  rcases (hG_bar i).eq_or_lt with h0 | hlt
  · rw [h0, mul_zero]
  · have h0 : lamBar i = 0 := tendsto_nhds_unique
      (((EuclideanSpace.proj i : Euc p →L[ℝ] ℝ).continuous.tendsto lamBar).comp hlamBar_lim)
      (tendsto_const_nhds.congr' (by
        filter_upwards [hidx.eventually (hlam_inact i hlt)] with j hj
        exact hj.symm))
    rw [h0, zero_mul]

/-- **Theorem 2.1**: If $(\bar{x}, \bar{y})$ is a local minimizer of the single-level reformulation
$(SP)$ along the lower-level KKT solution branch $(y_{\mathrm{sol}}, u_{\mathrm{sol}})$ with
$\bar{u} = u_{\mathrm{sol}}(\bar{x})$ satisfying lower-level strong regularity
(`HasLowerStrongRegularity`) and the extended no nonzero abnormal multiplier constraint
qualification (`HasENNAMCQ`), then $(\bar{x}, \bar{y}, \bar{u})$ is a Clarke stationary point
(`IsCStationarySP`) of $(SP)$. -/
theorem isCStationarySP_of_isLocalMinSP (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)}
    (hsmooth : P.HasStandingSmoothness) (hkkt : P.IsLowerKKT xBar yBar uBar)
    (hsr : P.HasLowerStrongRegularity xBar yBar uBar) (henn : P.HasENNAMCQ xBar yBar uBar)
    {ySol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {uSol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hlocal : P.IsLocalMinSP ySol xBar yBar) (hu_bar : uSol xBar = uBar)
    (hcont_kkt : ContinuousAt (fun x ↦ WithLp.toLp 2 (ySol x, uSol x)) xBar)
    (hkkt_ev : ∀ᶠ x in 𝓝 xBar, P.IsLowerKKT x (ySol x) (uSol x)) :
    P.IsCStationarySP xBar yBar uBar := by
  rcases P.isLocalMinSP_iff.mp hlocal with ⟨hy_bar, hxBar_sp, hmin_on⟩
  rw [P.mem_spFeasibleSet_iff, hy_bar] at hxBar_sp
  rcases hxBar_sp with ⟨hG_bar, hH_bar⟩
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin_on
  rw [Filter.eventually_iff_exists_mem] at hmin_on
  rcases hmin_on with ⟨U_min, hU_min_nhd, hU_min_le⟩
  obtain ⟨δ₀, hδ₀, ε₀, hε₀, _, yKkt, uKkt, _, _, hkkt_map⟩ :=
    P.exists_local_kkt_solution_mapping hsmooth hkkt hsr
  obtain ⟨δs, hδs, _, _, Ks, ySm, sSm, hsm_bar, hsm_sol, hsm_lip, hsm_cd⟩ :=
    P.exists_smoothing_solution_mapping hsmooth hkkt hsr zero_lt_one
  have hySol_eq_kkt : ∀ᶠ x in 𝓝 xBar, ySol x = yKkt x ∧ uSol x = uKkt x := by
    have hball_y : ∀ᶠ x in 𝓝 xBar,
        WithLp.toLp 2 (ySol x, uSol x) ∈ Metric.ball (WithLp.toLp 2 (yBar, uBar)) ε₀ := by
      have hm : Metric.ball (WithLp.toLp 2 (yBar, uBar)) ε₀ ∈
          𝓝 (WithLp.toLp 2 (ySol xBar, uSol xBar)) := by
        rw [hy_bar, hu_bar]; exact Metric.ball_mem_nhds _ hε₀
      exact hcont_kkt.eventually hm
    filter_upwards [Metric.ball_mem_nhds xBar hδ₀, hball_y, hkkt_ev] with x hx hball hkkt_x
    exact (hkkt_map x hx).2.2.1 (ySol x) (uSol x) hball hkkt_x
  have hsm_zero_eq_kkt : ∀ᶠ x in 𝓝 xBar, ySm 0 1 x = yKkt x := by
    have hsm_lip0 : ContinuousAt (fun x ↦ WithLp.toLp 2 (ySm 0 1 x, sSm 0 1 x)) xBar := by
      rw [Metric.continuousAt_iff]
      intro ε' hε'
      refine ⟨min δs (ε' / ((Ks : ℝ) + 1)), lt_min hδs (by positivity), fun {x} hx ↦ ?_⟩
      have hb := hsm_bar 1 zero_lt_one (Metric.mem_ball_self hδs)
      rw [dist_eq_norm] at hx ⊢
      rw [hb.1, hb.2]
      have hx_ds : x ∈ Metric.ball xBar δs :=
        Metric.mem_ball.mpr ((dist_eq_norm x xBar).symm ▸ hx.trans_le (min_le_left _ _))
      have hl := hsm_lip 0 0 1 1 le_rfl le_rfl zero_lt_one zero_lt_one
        (Metric.mem_ball_self hδs) (Metric.mem_ball_self hδs) x xBar hx_ds
        (Metric.mem_ball_self hδs)
      rw [hb.1, hb.2, sub_self, abs_zero, add_zero] at hl
      have hx_e : ‖x - xBar‖ < ε' / ((Ks : ℝ) + 1) := hx.trans_le (min_le_right _ _)
      calc ‖WithLp.toLp 2 (ySm 0 1 x, sSm 0 1 x) - WithLp.toLp 2 (yBar, uBar)‖
          ≤ (Ks : ℝ) * ‖x - xBar‖ := hl
        _ ≤ ((Ks : ℝ) + 1) * ‖x - xBar‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < ((Ks : ℝ) + 1) * (ε' / ((Ks : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hx_e (by positivity)
        _ = ε' := mul_div_cancel₀ ε' (by positivity)
    have hball_sm : ∀ᶠ x in 𝓝 xBar,
        WithLp.toLp 2 (ySm 0 1 x, sSm 0 1 x) ∈ Metric.ball (WithLp.toLp 2 (yBar, uBar)) ε₀ := by
      have hm : Metric.ball (WithLp.toLp 2 (yBar, uBar)) ε₀ ∈
          𝓝 (WithLp.toLp 2 (ySm 0 1 xBar, sSm 0 1 xBar)) := by
        have hb := hsm_bar 1 zero_lt_one (Metric.mem_ball_self hδs)
        rw [hb.1, hb.2]; exact Metric.ball_mem_nhds _ hε₀
      exact hsm_lip0.eventually hm
    filter_upwards [Metric.ball_mem_nhds xBar hδ₀, Metric.ball_mem_nhds xBar hδs,
      hball_sm] with x hx₀ hxs hball
    have hC0 := (hsm_sol 0 1 le_rfl zero_lt_one (Metric.mem_ball_self hδs) x hxs).2.1
    have hsol := (P.sbalMapC_eq_zero_iff le_rfl zero_lt_one x (ySm 0 1 x) (sSm 0 1 x)).mp hC0
    have hkkt0 : P.IsLowerKKT x (ySm 0 1 x) (sSm 0 1 x) :=
      P.isLowerKKT_iff_gradient.mpr ⟨fun i ↦ (hsol.2 i).1, fun i ↦ (hsol.2 i).2.1,
        fun i ↦ by simpa using (hsol.2 i).2.2, hsol.1⟩
    exact ((hkkt_map x hx₀).2.2.1 (ySm 0 1 x) (sSm 0 1 x) hball hkkt0).1
  have hloc_nhd : ∀ᶠ x in 𝓝 xBar,
      x ∈ Metric.ball xBar δs ∧ x ∈ U_min ∧ ySm 0 1 x = ySol x := by
    filter_upwards [Metric.ball_mem_nhds xBar hδs,
      Filter.mem_sets.mpr hU_min_nhd, hySol_eq_kkt, hsm_zero_eq_kkt] with x hxs hxU h1 h2
    exact ⟨hxs, hxU, h2.trans h1.1.symm⟩
  obtain ⟨δ_loc, hδ_loc, hloc_ball⟩ := Metric.mem_nhds_iff.mp hloc_nhd
  let δloc : ℝ := δ_loc / 2
  have hδloc : 0 < δloc := half_pos hδ_loc
  have hS_sub_ball : Metric.closedBall xBar δloc ⊆ Metric.ball xBar δ_loc :=
    Metric.closedBall_subset_ball (by dsimp [δloc]; linarith)
  have hsm_diff : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) δs →
      ∀ x ∈ Metric.ball xBar δs,
        DifferentiableAt ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x :=
    fun r ρ hr hρ hrρ x hx ↦
      (((hsm_cd r ρ hr hρ hrρ).1.differentiableOn one_ne_zero x hx).differentiableAt
        (Metric.isOpen_ball.mem_nhds hx))
  obtain ⟨rSeq, cSeq, xSeq, hseq_prop, hr_lim, hxSeq_lim, hstat_ev⟩ :=
    P.exists_penalty_min_seq hsmooth hG_bar hH_bar hδs hδloc
      (fun x hx ↦ (hloc_ball (hS_sub_ball hx)).1) hsm_bar hsm_lip hsm_diff hy_bar
      (fun x hx ↦ (hloc_ball (hS_sub_ball hx)).2.2)
      (fun x hx hx_sp ↦ hU_min_le x (hloc_ball (hS_sub_ball hx)).2.1 hx_sp)
  have hsm_tend : ∀ ε' > (0 : ℝ), ∃ η > (0 : ℝ), ∀ r ρ : ℝ, 0 < r → r < η → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) η →
      ∀ x ∈ Metric.ball xBar η,
        ‖WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yBar, uBar)‖ < ε' := by
    intro ε' hε'
    let t : ℝ := ε' / (2 * ((Ks : ℝ) + 1))
    have ht : 0 < t := by positivity
    refine ⟨min δs (min t (t ^ 2)), lt_min hδs (lt_min ht (sq_pos_of_pos ht)),
      fun r ρ hr hrt hρ hrρ x hx ↦ ?_⟩
    have hx_ds : x ∈ Metric.ball xBar δs := Metric.ball_subset_ball (min_le_left _ _) hx
    have hrρ_ds : WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) δs :=
      Metric.ball_subset_ball (min_le_left _ _) hrρ
    have hl := hsm_lip r 0 ρ 1 hr.le le_rfl hρ zero_lt_one hrρ_ds (Metric.mem_ball_self hδs)
      x xBar hx_ds (Metric.mem_ball_self hδs)
    have hb := hsm_bar 1 zero_lt_one (Metric.mem_ball_self hδs)
    rw [hb.1, hb.2, Real.sqrt_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hl
    have hx_t : ‖x - xBar‖ < t :=
      (dist_eq_norm x xBar ▸ Metric.mem_ball.mp hx).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
    have hsq_t : Real.sqrt r < t := by
      rw [← Real.sqrt_sq ht.le]
      exact Real.sqrt_lt_sqrt hr.le (hrt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    calc ‖WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yBar, uBar)‖
        ≤ (Ks : ℝ) * (‖x - xBar‖ + Real.sqrt r) := hl
      _ ≤ ((Ks : ℝ) + 1) * (‖x - xBar‖ + Real.sqrt r) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < ((Ks : ℝ) + 1) * (t + t) := mul_lt_mul_of_pos_left (add_lt_add hx_t hsq_t) (by positivity)
      _ = ε' := by dsimp [t]; field_simp [(by positivity : 0 < (Ks : ℝ) + 1)]; ring
  obtain ⟨VFull, hVFull, φ, hφ_mono, hVFull_lim⟩ :=
    P.exists_subseq_tendsto_mem_clarkeBoundSet hsmooth hkkt hsr zero_lt_one hδs
      (fun r ρ hr hρ hrρ x hx ↦ (hsm_sol r ρ hr.le hρ hrρ x hx).2.1) hsm_diff hsm_tend
      (fun k ↦ (hseq_prop k).1) (fun _ ↦ zero_lt_one) hr_lim tendsto_const_nhds hxSeq_lim
  let VBar : Euc d →L[ℝ] Euc l := (primalProjCLM (Euc l) (Euc m)).comp VFull
  have hVBar_mem : VBar ∈ P.clarkePrimalBoundSet xBar yBar uBar :=
    (P.mem_clarkePrimalBoundSet_iff).mpr ⟨VFull, hVFull, rfl⟩
  let ySeq : ℕ → Euc l := fun k ↦ ySm (rSeq k) 1 (xSeq k)
  let VSeq : ℕ → (Euc d →L[ℝ] Euc l) := fun k ↦ fderiv ℝ (ySm (rSeq k) 1) (xSeq k)
  let lamSeq : ℕ → Euc p := fun k ↦ WithLp.toLp 2 fun i ↦
    cSeq k * max (0 : ℝ) (P.upperIneq (xSeq k) (ySeq k) i)
  let muSeq : ℕ → Euc q := fun k ↦ WithLp.toLp 2 fun j ↦
    cSeq k * P.upperEq (xSeq k) (ySeq k) j
  have hy_lim_full : Tendsto ySeq atTop (𝓝 yBar) := by
    have hS_y0 : ySm 0 1 xBar = yBar := (hsm_bar 1 zero_lt_one (Metric.mem_ball_self hδs)).1
    rw [← hS_y0, Metric.tendsto_nhds]
    intro ε' hε'
    have hx_d := Metric.tendsto_nhds.mp hxSeq_lim (ε' / (2 * ((Ks : ℝ) + 1))) (by positivity)
    have hr_d := Metric.tendsto_nhds.mp hr_lim ((ε' / (2 * ((Ks : ℝ) + 1))) ^ 2) (by positivity)
    filter_upwards [hx_d, hr_d] with k hxk hrk
    rw [Real.dist_eq, sub_zero, abs_of_pos (hseq_prop k).1] at hrk
    rw [dist_eq_norm] at hxk ⊢
    have hl := hsm_lip (rSeq k) 0 1 1 (hseq_prop k).1.le le_rfl zero_lt_one zero_lt_one
      (hseq_prop k).2.2.2 (Metric.mem_ball_self hδs) (xSeq k) xBar
      ((hloc_ball (hS_sub_ball (hseq_prop k).2.2.1)).1) (Metric.mem_ball_self hδs)
    rw [Real.sqrt_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hl
    have hy_k := (WithLp.norm_fst_le (x := WithLp.toLp 2 (ySm (rSeq k) 1 (xSeq k),
      sSm (rSeq k) 1 (xSeq k)) - WithLp.toLp 2 (ySm 0 1 xBar, sSm 0 1 xBar))).trans hl
    have hsq_k : Real.sqrt (rSeq k) < ε' / (2 * ((Ks : ℝ) + 1)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ε' / (2 * ((Ks : ℝ) + 1)))]
      exact Real.sqrt_lt_sqrt (hseq_prop k).1.le hrk
    calc ‖ySeq k - ySm 0 1 xBar‖
        ≤ (Ks : ℝ) * (‖xSeq k - xBar‖ + Real.sqrt (rSeq k)) := hy_k
      _ ≤ ((Ks : ℝ) + 1) * (‖xSeq k - xBar‖ + Real.sqrt (rSeq k)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < ((Ks : ℝ) + 1) * (ε' / (2 * ((Ks : ℝ) + 1)) + ε' / (2 * ((Ks : ℝ) + 1))) :=
          mul_lt_mul_of_pos_left (add_lt_add hxk hsq_k) (by positivity)
      _ = ε' := by field_simp [(by positivity : 0 < (Ks : ℝ) + 1)]; ring
  have hV_lim : Tendsto (fun j ↦ VSeq (φ j)) atTop (𝓝 VBar) := by
    have hcomp_lim := ((ContinuousLinearMap.compL ℝ (Euc d) (Sol l m) (Euc l))
      (primalProjCLM (Euc l) (Euc m))).continuous.tendsto VFull |>.comp hVFull_lim
    refine hcomp_lim.congr fun j ↦ ?_
    have hd_j := hsm_diff (rSeq (φ j)) 1 (hseq_prop (φ j)).1 zero_lt_one (hseq_prop (φ j)).2.2.2
      (xSeq (φ j)) ((hloc_ball (hS_sub_ball (hseq_prop (φ j)).2.2.1)).1)
    have heq_f : ySm (rSeq (φ j)) 1 =
        (primalProjCLM (Euc l) (Euc m)) ∘
          fun x' ↦ WithLp.toLp 2 (ySm (rSeq (φ j)) 1 x', sSm (rSeq (φ j)) 1 x') :=
      funext fun x' ↦ (primalProjCLM_apply (WithLp.toLp 2 (ySm (rSeq (φ j)) 1 x',
        sSm (rSeq (φ j)) 1 x'))).symm
    exact ((primalProjCLM (Euc l) (Euc m)).hasFDerivAt.comp (xSeq (φ j))
      hd_j.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun x' ↦
        congrFun heq_f x') |>.fderiv.symm
  have hG_cont := (P.hasStandingSmoothness_def.mp hsmooth).2.1.continuous
  have hxy_lim : Tendsto (fun k ↦ WithLp.toLp 2 (xSeq k, ySeq k))
      atTop (𝓝 (WithLp.toLp 2 (xBar, yBar))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.continuous.tendsto _
      |>.comp (hxSeq_lim.prodMk_nhds hy_lim_full)
  have hlam_inact : ∀ i : Fin p, P.upperIneq xBar yBar i < 0 →
      ∀ᶠ k in atTop, lamSeq k i = 0 := fun i hi ↦ by
    have hg_lim : Tendsto (fun k ↦ P.upperIneq (xSeq k) (ySeq k) i) atTop
        (𝓝 (P.upperIneq xBar yBar i)) :=
      ((EuclideanSpace.proj i : Euc p →L[ℝ] ℝ).continuous.comp hG_cont).tendsto
        (WithLp.toLp 2 (xBar, yBar)) |>.comp hxy_lim
    filter_upwards [hg_lim.eventually (Iio_mem_nhds hi)] with k hk
    change cSeq k * max (0 : ℝ) (P.upperIneq (xSeq k) (ySeq k) i) = 0
    rw [max_eq_left hk.le, mul_zero]
  exact P.isCStationarySP_of_penalty_subseq hsmooth hkkt henn hG_bar hH_bar hφ_mono hVBar_mem
    (hxSeq_lim.comp hφ_mono.tendsto_atTop) (hy_lim_full.comp hφ_mono.tendsto_atTop) hV_lim
    (fun k i ↦ mul_nonneg (hseq_prop k).2.1.le (le_max_left _ _)) hlam_inact hstat_ev

end BilevelProblem

end Papers.arxiv_2408_09661
