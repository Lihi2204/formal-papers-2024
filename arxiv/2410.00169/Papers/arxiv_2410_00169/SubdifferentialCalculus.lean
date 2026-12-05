module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rossen Nenov, Daniel Haider, Peter Balazs,
   "(Almost) Smooth Sailing: Towards Numerical Stability of Neural Networks Through
   Differentiable Regularization of the Condition Number", arXiv:2410.00169 (v1),
   https://arxiv.org/abs/2410.00169. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.UnitarilyInvariantCalculus
public import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Convex.BoundaryC1
import PaperLib.Optimization.VariationalAnalysis.LimitingCalculus
import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Appendix B: Subdifferential Calculus and Unitarily Invariant Functions

Appendix B of Nenov, Haider, and Balazs (`arXiv:2410.00169v1`).
Covers extended-real definitions (Definitions B.1, B.2, B.4, B.10 and Remarks B.3, B.5),
Theorem B.6 (convex coincidence), Theorem B.7 (differentiability vs. subdifferentials:
counterexamples plus the convex repair and `C¹` repair
`innerLimitingSubdiff_eq_singleton_gradient_of_contDiffAt`), Theorem B.8 (singleton
subdifferential), Theorem B.9 (sum rule: counterexample + `C¹` repair), Theorem B.11 (finite
pointwise maximum rule), and Definition B.12 (absolute symmetry characterizations
`isAbsolutelySymmetric_iff_genPermMatrix` and `isAbsolutelySymmetric_iff_perm_and_neg` +
counterexample), together with shared Euclidean helpers `norm_signedPerm_eq` and
`convexOn_norm_sq`.
Appendix B Theorems B.13–B.15 (convexity/lsc transfer over `ℂ`, `[RCLike 𝕜]`, and `ℝ`;
unitarily invariant subdifferential; and extended-real gradient formula) live in
`Papers.arxiv_2410_00169.UnitarilyInvariantConvexity` and
`Papers.arxiv_2410_00169.UnitarilyInvariantGradient`.
See `README.md` (`## Formalization Notes`) for Theorem B.7, Theorem B.9, and Definition B.12.
-/

open Filter Set
open scoped Matrix Matrix.Norms.Frobenius Pointwise RealInnerProductSpace Topology

public section
namespace Papers.arxiv_2410_00169
noncomputable section

private lemma toDual_eq_innerSL_euclid {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v = innerSL ℝ v := by ext w; rfl

/-! ### 1. Extended-Real Properness, Effective Domain, Convexity, and Subdifferentials -/

section ExtendedRealDefs

/-- Proper extended-real function (`L567`), effective domain (`dom(f)`), and epigraph convexity. -/
@[expose] def IsProperERealFun {E : Type*} (f : E → EReal) : Prop := (∀ x, f x ≠ ⊥) ∧ ∃ x, f x < ⊤

theorem isProperERealFun_iff {E : Type*} {f : E → EReal} :
    IsProperERealFun f ↔ (∀ x, f x ≠ ⊥) ∧ ∃ x, f x < ⊤ := Iff.rfl

theorem isProperERealFun_coe {E : Type*} [Nonempty E] (g : E → ℝ) :
    IsProperERealFun (fun x ↦ (g x : EReal)) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, Classical.arbitrary E, EReal.coe_lt_top _⟩

/-- Effective domain `{x | f x < ⊤}` of an extended-real function (`L567`). -/
@[expose] def effDomEReal {E : Type*} (f : E → EReal) : Set E := {x | f x < ⊤}

@[simp] theorem mem_effDomEReal_iff {E : Type*} {f : E → EReal} {x : E} :
    x ∈ effDomEReal f ↔ f x < ⊤ := Iff.rfl

theorem mem_effDomEReal_iff_ne_top {E : Type*} {f : E → EReal} {x : E} :
    x ∈ effDomEReal f ↔ f x ≠ ⊤ := @lt_top_iff_ne_top EReal _ _ (f x)

@[simp] theorem effDomEReal_coe {E : Type*} (g : E → ℝ) :
    effDomEReal (fun x ↦ (g x : EReal)) = Set.univ :=
  Set.eq_univ_iff_forall.2 fun _ ↦ EReal.coe_lt_top _

/-- Epigraph convexity for an extended-real function (`L572`). -/
@[expose] def IsConvexERealFun {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : E → EReal) : Prop :=
  Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}

theorem isConvexERealFun_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → EReal} :
    IsConvexERealFun f ↔ Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := Iff.rfl

/-- Coerced real functions are epigraph-convex iff `ConvexOn ℝ Set.univ`. -/
theorem isConvexERealFun_coe_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] (g : E → ℝ) :
    IsConvexERealFun (fun x ↦ (g x : EReal)) ↔ ConvexOn ℝ Set.univ g :=
  ⟨fun h ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simpa only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, EReal.coe_le_coe_iff] using h (x := (x, g x)) (y := (y, g y))
        (by simp) (by simp) ha hb hab⟩,
   fun h ↦ by simpa only [IsConvexERealFun, EReal.coe_le_coe_iff, Set.mem_univ, true_and] using
    h.convex_epigraph⟩

/-- Effective domain of a convex function is convex; outside `effDomEReal f`, `∂f = ∂_M f = ∅`. -/
theorem convex_effDomEReal_of_isConvex {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → EReal} (hf : IsConvexERealFun f) : Convex ℝ (effDomEReal f) := by
  rw [show effDomEReal f = {x | f x ≠ ⊤} from Set.ext fun _ ↦ mem_effDomEReal_iff_ne_top]
  exact TauCeti.convex_setOf_ne_top hf

theorem subdifferential_eq_empty_of_notMem_effDom {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} {x : E}
    (hx : x ∉ effDomEReal f) : TauCeti.subdifferential B f x = ∅ :=
  TauCeti.subdifferential_eq_empty_of_eq_top B (mt mem_effDomEReal_iff_ne_top.2 hx |> not_not.1)

theorem innerLimitingSubdiff_eq_empty_of_notMem_effDom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {x : H} (hx : x ∉ effDomEReal f) :
    VariationalAnalysis.innerLimitingSubdiff f x = ∅ := by
  rw [VariationalAnalysis.innerLimitingSubdiff_def,
    VariationalAnalysis.limitingSubdiff_eq_empty_of_eq_top
      (mt mem_effDomEReal_iff_ne_top.2 hx |> not_not.1)]; ext g; simp

/-- **Appendix B, Fréchet subdifferential (`L591`)**: `liminf`-quotient characterization. -/
theorem mem_innerFrechetSubdiff_iff_liminf {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {x v : H} :
    v ∈ VariationalAnalysis.innerFrechetSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ (0 : EReal) ≤
      Filter.liminf (fun y : H ↦ if f y = ⊤ then (⊤ : EReal) else if f y = ⊥ then (⊥ : EReal)
        else ((((f y).toReal - (f x).toReal - inner ℝ v (y - x)) / ‖y - x‖ : ℝ) : EReal))
        (𝓝[≠] x) := by
  let Q : H → EReal := fun y ↦ if f y = ⊤ then (⊤ : EReal) else if f y = ⊥ then (⊥ : EReal)
    else ((((f y).toReal - (f x).toReal - inner ℝ v (y - x)) / ‖y - x‖ : ℝ) : EReal)
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, VariationalAnalysis.mem_frechetSubdiff_iff]
  refine ⟨fun ⟨hbot, htop, hineq⟩ ↦ ⟨hbot, htop, (Filter.le_liminf_iff).2 fun b hb ↦ ?_⟩,
    fun ⟨hbot, htop, hlim⟩ ↦ ⟨hbot, htop, fun ε hε ↦ ?_⟩⟩
  · cases b using EReal.rec with
    | bot => filter_upwards [nhdsWithin_le_nhds (hineq 1 zero_lt_one)] with y hy
             by_cases ht : f y = ⊤ <;> [simp [ht];
               simp [ht, show f y ≠ ⊥ from fun h ↦ (EReal.bot_lt_coe _).not_ge (h ▸ hy)]]
    | top => exact False.elim (not_top_lt hb)
    | coe c =>
      have hc : c < 0 := EReal.coe_lt_coe_iff.1 hb
      filter_upwards [nhdsWithin_le_nhds (hineq (-(c / 2)) (by linarith)),
        self_mem_nhdsWithin] with y hy hne
      by_cases ht : f y = ⊤; · simp [ht]
      · have hb' : f y ≠ ⊥ := fun h ↦ (EReal.bot_lt_coe _).not_ge (h ▸ hy)
        have hle := EReal.coe_le_coe_iff.1 (hy.trans (EReal.coe_toReal ht hb').symm.le)
        simp only [innerSL_apply_apply] at hle
        simpa [Q, ht, hb', EReal.coe_lt_coe_iff] using lt_of_lt_of_le (by linarith)
          ((le_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))).2
            (by linarith : c / 2 * ‖y - x‖ ≤ (f y).toReal - (f x).toReal - inner ℝ v (y - x)))
  · filter_upwards [eventually_nhdsWithin_iff.1 (Filter.eventually_lt_of_lt_liminf
      (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (neg_lt_zero.2 hε)) hlim))] with y hy
    rcases eq_or_ne y x with rfl | hne; · simp [EReal.coe_toReal htop hbot]
    · have hyQ := hy hne; by_cases ht : f y = ⊤; · rw [ht]; exact le_top
      · have hb' : f y ≠ ⊥ := fun h ↦ by
          simp only [h, ↓reduceIte] at hyQ; exact (EReal.bot_lt_coe (-ε)).not_gt hyQ
        simp only [ht, hb', ↓reduceIte, EReal.coe_lt_coe_iff] at hyQ
        rw [← EReal.coe_toReal ht hb', EReal.coe_le_coe_iff]; simp only [innerSL_apply_apply]
        linarith [(lt_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))).1 hyQ]

/-- **Appendix B, Mordukhovich subdifferential (`L587`)**: sequential characterization. -/
theorem mem_innerLimitingSubdiff_iff_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {x v : H} :
    v ∈ VariationalAnalysis.innerLimitingSubdiff f x ↔ f x ≠ ⊥ ∧ x ∈ effDomEReal f ∧
      ∃ (u w : ℕ → H), (∀ k, w k ∈ VariationalAnalysis.innerFrechetSubdiff f (u k)) ∧
        Tendsto u atTop (𝓝 x) ∧ Tendsto w atTop (𝓝 v) ∧
        Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f x)) := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq, mem_effDomEReal_iff_ne_top]
  refine and_congr_right fun hbot ↦ and_congr_right fun htop ↦ exists₂_congr fun u w ↦
    ⟨fun ⟨hm, hu, hv, hw⟩ ↦ ⟨hm, hu, hw, ?_⟩,
     fun ⟨hm, hu, hw, hv⟩ ↦ ⟨hm, hu, (EReal.tendsto_toReal htop hbot).comp hv, hw⟩⟩
  have hcoe := (continuous_coe_real_ereal.tendsto (f x).toReal).comp hv
  rw [EReal.coe_toReal htop hbot] at hcoe
  exact hcoe.congr fun k ↦ EReal.coe_toReal (hm k).2.1 (hm k).1

/-- Extended-real differentiability at `x`: `f` is finite on a neighborhood of `x` and its
real representative `y ↦ (f y).toReal` is Fréchet differentiable at `x`. -/
@[expose] def DifferentiableAtEReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x : E) : Prop :=
  (∀ᶠ y in 𝓝 x, f y ≠ ⊥ ∧ f y ≠ ⊤) ∧ DifferentiableAt ℝ (fun y ↦ (f y).toReal) x

@[simp] theorem differentiableAtEReal_coe_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : E → ℝ) (x : E) :
    DifferentiableAtEReal (fun y ↦ (g y : EReal)) x ↔ DifferentiableAt ℝ g x := by
  simp [DifferentiableAtEReal]

theorem differentiableAtEReal_iff_mem_interior_effDom {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} (hbot : ∀ y, f y ≠ ⊥) (x : E) :
    DifferentiableAtEReal f x ↔
      x ∈ interior (effDomEReal f) ∧ DifferentiableAt ℝ (fun y ↦ (f y).toReal) x := by
  refine and_congr_left fun _ ↦ ?_
  rw [mem_interior_iff_mem_nhds]
  exact Filter.eventually_congr <| Filter.Eventually.of_forall fun y ↦ by
    simp only [hbot y, ne_eq, not_false_eq_true, true_and, lt_top_iff_ne_top]

end ExtendedRealDefs

/-! ### 2. Theorem B.6: Convex Coincidence -/

section TheoremB6

/-- **Appendix B, Theorem B.6**: for convex `f : EuclideanSpace ℝ (Fin n) → EReal`
(even without properness or lsc), `∂_M f(x) = ∂f(x)`. -/
theorem innerLimitingSubdiff_eq_subdifferential_of_convex {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hconv : IsConvexERealFun f)
    (x : EuclideanSpace ℝ (Fin n)) : VariationalAnalysis.innerLimitingSubdiff f x =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x := by
  ext v; rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, ← toDual_eq_innerSL_euclid,
    VariationalAnalysis.toDual_mem_limitingSubdiff_iff_mem_subdifferential hconv]

end TheoremB6

/-! ### 3. Theorem B.7: Differentiability vs Subdifferentials -/

section TheoremB7

/-- Counterexample B.7a: `x ↦ -‖x‖²` on `ℝ¹`, smooth at `0`, yet `∂f(0) = ∅`. -/
@[expose] def negNormSq1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ := -‖x‖ ^ 2

theorem negNormSq1D_apply (x : EuclideanSpace ℝ (Fin 1)) : negNormSq1D x = -‖x‖ ^ 2 := rfl

theorem contDiff_negNormSq1D : ContDiff ℝ ⊤ negNormSq1D := (contDiff_id.norm_sq ℝ).neg

theorem gradient_negNormSq1D_zero : gradient negNormSq1D 0 = 0 := by
  refine HasGradientAt.gradient <| (hasGradientAt_iff_isLittleO).2 <|
    Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1)) hc] with y hy
  rw [Metric.mem_ball, dist_zero_right] at hy; simp only [negNormSq1D, norm_zero, zero_pow
    two_ne_zero, neg_zero, sub_zero, inner_zero_left, Real.norm_eq_abs, abs_neg, sq,
    abs_of_nonneg (mul_self_nonneg ‖y‖)]
  exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg y)

/-- The convex subdifferential of `negNormSq1D` at `0` is empty, refuting `∂f(0) = {∇f(0)}`. -/
theorem subdifferential_negNormSq1D_zero : TauCeti.subdifferential
    (innerₗ (EuclideanSpace ℝ (Fin 1))) (fun x ↦ (negNormSq1D x : EReal)) 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun v hv ↦ ?_
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ ‖v‖ + 1
  have hy : ‖y‖ = ‖v‖ + 1 := by
    rw [EuclideanSpace.norm_eq]; simp [y, Real.sqrt_sq (by positivity : 0 ≤ ‖v‖ + 1)]
  have h1 := (TauCeti.mem_subdifferential_coe_iff _ _).1 hv y
  simp only [negNormSq1D_apply, norm_zero, zero_pow two_ne_zero, neg_zero, sub_zero, zero_add,
    innerₗ_apply_apply] at h1
  have hcs := (abs_le.1 (abs_real_inner_le_norm v y)).1
  rw [real_inner_comm] at hcs; rw [hy] at h1 hcs; nlinarith [norm_nonneg v]

theorem subdifferential_negNormSq1D_ne_singleton_gradient :
    DifferentiableAt ℝ negNormSq1D 0 ∧ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun x ↦ (negNormSq1D x : EReal)) 0 ≠ {gradient negNormSq1D 0} := by
  refine ⟨(contDiff_negNormSq1D.differentiable (by simp)) 0, ?_⟩
  rw [subdifferential_negNormSq1D_zero, gradient_negNormSq1D_zero]
  exact (Set.singleton_nonempty 0).ne_empty.symm

/-- Oscillating witness `t ↦ t² sin(1 / t)` (`0` at `0`) & `x ↦ oscSqSin (x 0)` (`L605–610`). -/
@[expose] def oscSqSin (t : ℝ) : ℝ := if t = 0 then 0 else t ^ 2 * Real.sin (1 / t)

@[simp] theorem oscSqSin_zero : oscSqSin 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp] theorem oscSqSin_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    oscSqSin t = t ^ 2 * Real.sin (1 / t) := ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Lift `x ↦ oscSqSin (x 0)` on `EuclideanSpace ℝ (Fin 1)` (`L605–610`). -/
@[expose] def oscSqSin1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ := oscSqSin (x 0)

theorem oscSqSin1D_apply (x : EuclideanSpace ℝ (Fin 1)) :
    oscSqSin1D x = oscSqSin (x 0) := rfl

private noncomputable def coord0Proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)

private lemma hasFDerivAt_oscSqSin1D_zero :
    HasFDerivAt oscSqSin1D (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 := by
  have hd : HasDerivAt oscSqSin 0 0 := (hasDerivAt_iff_isLittleO_nhds_zero).2 <|
    Asymptotics.IsLittleO.of_bound fun c hc ↦ by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      simp only [zero_add, oscSqSin_zero, sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs]
      by_cases h0 : h = 0; · subst h0; simp
      · rw [oscSqSin_of_ne_zero h0, abs_mul, abs_pow, sq]
        exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans
          (by rw [mul_one]; exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h))
  exact (hd.hasFDerivAt.comp 0 coord0Proj.hasFDerivAt).congr_fderiv (by ext y; simp)

/-- `oscSqSin1D` is differentiable at `0` with `gradient oscSqSin1D 0 = 0`. -/
theorem differentiableAt_oscSqSin1D_zero : DifferentiableAt ℝ oscSqSin1D 0 :=
  hasFDerivAt_oscSqSin1D_zero.differentiableAt

theorem gradient_oscSqSin1D_zero : gradient oscSqSin1D 0 = 0 := by
  rw [gradient, hasFDerivAt_oscSqSin1D_zero.fderiv, map_zero]

private lemma oscSqSin_hasDerivAt_inv_two_pi (k : ℕ) :
    let t : ℝ := (2 * Real.pi * ((k : ℝ) + 1))⁻¹; oscSqSin t = 0 ∧ HasDerivAt oscSqSin (-1) t := by
  intro t; have ht_ne : t ≠ 0 := by dsimp [t]; positivity
  have hinv : t⁻¹ = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by dsimp [t]; push_cast; field_simp
  have hsin : Real.sin t⁻¹ = 0 := by
    rw [hinv, show ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = ((2 * (k + 1) : ℕ) : ℝ) * Real.pi by
      push_cast; ring]; exact Real.sin_nat_mul_pi (2 * (k + 1))
  have hcos : Real.cos t⁻¹ = 1 := by rw [hinv]; exact Real.cos_nat_mul_two_pi (k + 1)
  have hev : (fun s : ℝ ↦ s ^ 2 * Real.sin s⁻¹) =ᶠ[𝓝 t] oscSqSin :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds ht_ne) fun s hs ↦ by
      simp [oscSqSin_of_ne_zero hs, one_div]
  refine ⟨by simp [oscSqSin_of_ne_zero ht_ne, one_div, hsin], (((by simpa using hasDerivAt_pow 2 t :
    HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t).mul ((Real.hasDerivAt_sin t⁻¹).comp t
      (hasDerivAt_inv ht_ne))).congr_of_eventuallyEq hev.symm).congr_deriv ?_⟩
  dsimp only [Function.comp_apply]; rw [hsin, hcos]; field_simp [pow_ne_zero 2 ht_ne]; ring

/-- `-e₀ ∈ ∂_M oscSqSin1D(0)` along `x_k = (2π(k+1))⁻¹ e₀`, refuting `∂_M f(0) = {∇f(0)}`. -/
theorem single_neg_one_mem_innerLimitingSubdiff_oscSqSin1D_zero :
    EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) ∈
      VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (oscSqSin1D x : EReal)) 0 := by
  let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦
    EuclideanSpace.single (0 : Fin 1) (2 * Real.pi * ((k : ℝ) + 1))⁻¹
  let w : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)
  have ht : Tendsto (fun k : ℕ ↦ (2 * Real.pi * ((k : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop (by positivity : 0 < 2 * Real.pi))
  have hu_lim : Tendsto u atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) := by
    rw [show u = fun k : ℕ ↦ (2 * Real.pi * ((k : ℝ) + 1))⁻¹ •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from funext fun k ↦ by ext i; fin_cases i; simp [u]]
    simpa using ht.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hmem : ∀ k, w k ∈ VariationalAnalysis.innerFrechetSubdiff
      (fun x ↦ (oscSqSin1D x : EReal)) (u k) := fun k ↦
    (((oscSqSin_hasDerivAt_inv_two_pi k).2.hasFDerivAt.comp (u k)
      coord0Proj.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun y ↦ by
      dsimp [w, coord0Proj]; rw [EuclideanSpace.inner_single_left]; simp [mul_comm])
    ).mem_frechetSubdiff
  have hval : ∀ k, oscSqSin1D (u k) = 0 := fun k ↦ by
    simpa [oscSqSin1D, u] using (oscSqSin_hasDerivAt_inv_two_pi k).1
  refine VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.2
    ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, w, hmem, hu_lim, ?_, tendsto_const_nhds⟩
  simp only [EReal.toReal_coe, hval, oscSqSin1D_apply, PiLp.zero_apply, oscSqSin_zero]
  exact tendsto_const_nhds

theorem innerLimitingSubdiff_oscSqSin1D_ne_singleton_gradient :
    DifferentiableAt ℝ oscSqSin1D 0 ∧ VariationalAnalysis.innerLimitingSubdiff
      (fun x ↦ (oscSqSin1D x : EReal)) 0 ≠ {gradient oscSqSin1D 0} := by
  refine ⟨differentiableAt_oscSqSin1D_zero, fun heq ↦ ?_⟩
  have hmem := single_neg_one_mem_innerLimitingSubdiff_oscSqSin1D_zero
  rw [heq, gradient_oscSqSin1D_zero, Set.mem_singleton_iff] at hmem
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hmem; norm_num at h0

/-- **Repaired Theorem B.7a (convex differentiable case)**. -/
theorem subdifferential_eq_singleton_gradient_of_convex {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    {x : EuclideanSpace ℝ (Fin n)} (hdiff : DifferentiableAt ℝ f x) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun y ↦ (f y : EReal)) x =
      {gradient f x} := by
  have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | (f p.1 : EReal) ≤ p.2} :=
    (isConvexERealFun_coe_iff f).2 hconv
  ext v; rw [Set.mem_singleton_iff]; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · simpa using (TauCeti.gradient_toReal_eq_of_mem_subdifferential hv
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) (by simpa using hdiff)).symm
  · subst hv; simpa using TauCeti.gradient_toReal_mem_subdifferential hepi
      (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) (by simpa using hdiff)

/-- **Repaired Theorem B.7a (limiting)** & **B.7b (`C¹` smooth)**: `∂_M f(x) = {∇f(x)}`. -/
theorem innerLimitingSubdiff_eq_singleton_gradient_of_convex {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    {x : EuclideanSpace ℝ (Fin n)} (hdiff : DifferentiableAt ℝ f x) :
    VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (f y : EReal)) x = {gradient f x} := by
  rw [VariationalAnalysis.innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn hconv,
    subdifferential_eq_singleton_gradient_of_convex hconv hdiff]

theorem innerLimitingSubdiff_eq_singleton_gradient_of_contDiffAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hc1 : ContDiffAt ℝ 1 f x) : VariationalAnalysis.innerLimitingSubdiff
      (fun y ↦ (f y : EReal)) x = {gradient f x} :=
  VariationalAnalysis.innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt hc1

end TheoremB7

/-! ### 4. Theorem B.8: Singleton Subdifferential -/

section TheoremB8

/-- If convex `f` satisfies `∂f(x) = {v}`, then `x ∈ interior (effDomEReal f)`. -/
theorem mem_interior_effDom_of_subdifferential_eq_singleton {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hconv : IsConvexERealFun f)
    {x v : EuclideanSpace ℝ (Fin n)} (hsub : TauCeti.subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin n))) f x = {v}) : x ∈ interior (effDomEReal f) := by
  have hv : v ∈ TauCeti.subdifferential (innerₗ _) f x := hsub ▸ Set.mem_singleton v
  have hbot := TauCeti.apply_ne_bot_of_mem_subdifferential _ hv
  have hx_top := TauCeti.ne_top_of_mem_subdifferential _ hv
  have hD_conv := convex_effDomEReal_of_isConvex hconv; by_contra hx_not
  suffices hw : ∃ w : EuclideanSpace ℝ (Fin n),
      w ≠ 0 ∧ ∀ z ∈ effDomEReal f, inner ℝ (z - x) w ≤ 0 by
    obtain ⟨w, hw_ne, hw_le⟩ := hw
    have hvw : v + w ∈ TauCeti.subdifferential (innerₗ _) f x := by
      rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le _ hbot hx_top]; intro z hz
      have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ hv hz
      have h2 := hw_le z (mem_effDomEReal_iff_ne_top.2 hz)
      simp only [innerₗ_apply_apply, inner_add_right] at h1 ⊢; linarith
    rw [hsub, Set.mem_singleton_iff, add_eq_left] at hvw; exact hw_ne hvw
  by_cases hne : (interior (effDomEReal f)).Nonempty
  · obtain ⟨L, hL_ne, hL⟩ :=
      _root_.geometric_hahn_banach_of_nonempty_interior_point hD_conv hx_not hne
    refine ⟨(InnerProductSpace.toDual ℝ _).symm L,
      fun hw0 ↦ hL_ne (by simpa using congrArg (InnerProductSpace.toDual ℝ _) hw0), fun z hz ↦ ?_⟩
    rw [real_inner_comm, inner_sub_right]; simp only [InnerProductSpace.toDual_symm_apply]
    linarith [hL z hz]
  · have hspan_ne := (hD_conv.interior_nonempty_iff_affineSpan_eq_top).not.1 hne
    let K := (affineSpan ℝ (effDomEReal f)).direction
    have hK_ne : K ≠ ⊤ := fun hK ↦ hspan_ne <| eq_top_iff.2 fun y _ ↦ by
      simpa using AffineSubspace.vadd_mem_of_mem_direction (hK.symm ▸ trivial : y -ᵥ x ∈ K)
        (subset_affineSpan ℝ (effDomEReal f) (mem_effDomEReal_iff_ne_top.2 hx_top))
    obtain ⟨w, hw_mem, hw_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (mt Submodule.orthogonal_eq_bot_iff.1 hK_ne)
    exact ⟨w, hw_ne, fun z hz ↦ le_of_eq <| hw_mem (z -ᵥ x) (AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ (effDomEReal f) hz)
      (subset_affineSpan ℝ (effDomEReal f) (mem_effDomEReal_iff_ne_top.2 hx_top)))⟩

/-- **Appendix B, Theorem B.8**: if convex `f` has `∂f(x) = {v}`, then `(f ·).toReal` has
gradient `v` at `x`. -/
theorem hasGradientAt_toReal_of_subdifferential_eq_singleton {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hconv : IsConvexERealFun f)
    {x v : EuclideanSpace ℝ (Fin n)} (hsub : TauCeti.subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin n))) f x = {v}) :
    HasGradientAt (fun y ↦ (f y).toReal) v x := by
  have hv : v ∈ TauCeti.subdifferential (innerₗ _) f x := hsub ▸ Set.mem_singleton v
  have hbot := TauCeti.apply_ne_bot_of_mem_subdifferential _ hv
  have hx_top := TauCeti.ne_top_of_mem_subdifferential _ hv
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (mem_interior_iff_mem_nhds.1 (mem_interior_effDom_of_subdifferential_eq_singleton hconv hsub))
  have hconv_ball : ConvexOn ℝ (Metric.ball x r) fun y ↦ (f y).toReal :=
    (TauCeti.convexOn_toReal hconv hbot).subset
      (fun y hy ↦ mem_effDomEReal_iff_ne_top.1 (hball hy)) (convex_ball x r)
  have hg₀ : ∀ y ∈ Metric.ball x r, (f x).toReal + inner ℝ (y - x) v ≤ (f y).toReal :=
    fun y hy ↦ by
      simpa only [innerₗ_apply_apply] using TauCeti.toReal_add_le_toReal_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin n))) hv (mem_effDomEReal_iff_ne_top.1 (hball hy))
  refine hconv_ball.hasGradientAt_of_unique_subgradient Metric.isOpen_ball (Metric.mem_ball_self hr)
    hg₀ fun g hg ↦ ?_
  suffices g ∈ TauCeti.subdifferential (innerₗ _) f x by rwa [hsub, Set.mem_singleton_iff] at this
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le _ hbot hx_top]; intro z hz
  rcases eq_or_ne z x with rfl | hne; · simp
  · have hz_norm : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    let t : ℝ := min 1 (r / (2 * ‖z - x‖))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hr (by positivity))
    let y : EuclideanSpace ℝ (Fin n) := (1 - t) • x + t • z
    have hyx : y - x = t • (z - x) := by dsimp [y]; rw [sub_smul, one_smul, smul_sub]; abel
    have hyU : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, hyx, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have ht_le : t * ‖z - x‖ ≤ r / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
        hz_norm.le).trans_eq (by field_simp [hz_norm.ne']); linarith [half_lt_self hr]
    have hfy := (EReal.toReal_le_toReal (TauCeti.le_coe_of_convex_epigraph hconv hx_top hz
      (sub_nonneg.2 (min_le_left _ _)) ht_pos.le (sub_add_cancel 1 t))
      (hbot _) (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)
    have hy_ineq := hg y hyU; rw [hyx, inner_smul_left, RCLike.conj_to_real] at hy_ineq
    have hdiv := le_of_mul_le_mul_left (show t * inner ℝ (z - x) g ≤
      t * ((f z).toReal - (f x).toReal) by linarith) ht_pos
    simp only [innerₗ_apply_apply]; linarith

/-- Extended-real & real differentiability and gradient equality forms of Theorem B.8. -/
theorem differentiableAt_and_gradient_toReal_of_subdifferential_eq_singleton {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hconv : IsConvexERealFun f)
    {x v : EuclideanSpace ℝ (Fin n)} (hsub : TauCeti.subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin n))) f x = {v}) :
    DifferentiableAt ℝ (fun y ↦ (f y).toReal) x ∧ gradient (fun y ↦ (f y).toReal) x = v :=
  have hg := hasGradientAt_toReal_of_subdifferential_eq_singleton hconv hsub
  ⟨hg.differentiableAt, hg.gradient⟩

theorem hasGradientAt_of_subdifferential_eq_singleton {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) {x v : EuclideanSpace ℝ (Fin n)} (hsub : TauCeti.subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin n))) (fun y ↦ (f y : EReal)) x = {v}) :
    HasGradientAt f v x := by
  simpa using hasGradientAt_toReal_of_subdifferential_eq_singleton
    ((isConvexERealFun_coe_iff f).2 hconv) hsub

theorem differentiableAt_and_gradient_of_subdifferential_eq_singleton {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    {x v : EuclideanSpace ℝ (Fin n)} (hsub : TauCeti.subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin n))) (fun y ↦ (f y : EReal)) x = {v}) :
    DifferentiableAt ℝ f x ∧ gradient f x = v :=
  have hg := hasGradientAt_of_subdifferential_eq_singleton hconv hsub
  ⟨hg.differentiableAt, hg.gradient⟩

end TheoremB8

/-! ### 5. Theorem B.9: Sum Rule -/

section TheoremB9

/-- `oscSqSin1D` is differentiable everywhere on `EuclideanSpace ℝ (Fin 1)`. -/
theorem differentiable_oscSqSin1D : Differentiable ℝ oscSqSin1D := by
  intro x
  by_cases hx0 : x 0 = 0
  · have hx : x = 0 := by ext i; fin_cases i; exact hx0
    exact hx ▸ differentiableAt_oscSqSin1D_zero
  · have hev : (fun s : ℝ ↦ s ^ 2 * Real.sin (1 / s)) =ᶠ[𝓝 (x 0)] oscSqSin :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hx0) fun s hs ↦ (oscSqSin_of_ne_zero hs).symm
    have hd : DifferentiableAt ℝ oscSqSin (x 0) :=
      (((differentiableAt_id.pow 2).mul
        (Real.differentiableAt_sin.comp (x 0)
          ((differentiableAt_const (1 : ℝ)).div differentiableAt_id hx0)))).congr_of_eventuallyEq
        hev.symm
    exact hd.comp x coord0Proj.differentiableAt

/-- Counterexample B.9a: `f = 0` and globally differentiable `g = oscSqSin1D` fail
`∂_M(f + g)(0) = ∂f(0) + {∇g(0)}`. -/
theorem innerLimitingSubdiff_zero_add_oscSqSin1D_ne :
    let f : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ 0
    IsProperERealFun f ∧ LowerSemicontinuous f ∧ IsConvexERealFun f ∧
      Differentiable ℝ oscSqSin1D ∧ VariationalAnalysis.innerLimitingSubdiff
        (fun y ↦ f y + (oscSqSin1D y : EReal)) 0 ≠ TauCeti.subdifferential
          (innerₗ (EuclideanSpace ℝ (Fin 1))) f 0 + {gradient oscSqSin1D 0} := by
  refine ⟨⟨fun _ ↦ EReal.zero_ne_bot, 0, by simp⟩, lowerSemicontinuous_const,
    ((isConvexERealFun_coe_iff (fun _ ↦ (0 : ℝ))).2 (convexOn_const 0 convex_univ)),
    differentiable_oscSqSin1D, fun heq ↦ ?_⟩
  have hsub0 : TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal)) 0 = {0} := by
    simpa using subdifferential_eq_singleton_gradient_of_convex
      (convexOn_const (0 : ℝ) convex_univ) (differentiableAt_const (0 : ℝ))
  have hmem := single_neg_one_mem_innerLimitingSubdiff_oscSqSin1D_zero
  rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal) + (oscSqSin1D y : EReal)) =
    fun y ↦ (oscSqSin1D y : EReal) from funext fun y ↦ zero_add _] at heq
  rw [heq, hsub0, gradient_oscSqSin1D_zero, Set.singleton_add_singleton, add_zero,
    Set.mem_singleton_iff] at hmem
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hmem; norm_num at h0

/-- **Repaired Theorem B.9**: for convex `f` and `C¹` `g` at `x`,
`∂_M(f + g)(x) = {v + ∇g(x) | v ∈ ∂f(x)} = ∂f(x) + {∇g(x)}`. -/
theorem innerLimitingSubdiff_add_coe_eq_subdifferential_add_gradient {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : IsConvexERealFun f) {x : EuclideanSpace ℝ (Fin n)} (hc1 : ContDiffAt ℝ 1 g x) :
    VariationalAnalysis.innerLimitingSubdiff (fun y ↦ f y + (g y : EReal)) x =
      {w | ∃ v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x,
        w = v + gradient g x} := by
  have hfderiv : fderiv ℝ g x = innerSL ℝ (gradient g x) := by
    have hg := (hc1.differentiableAt one_ne_zero).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL_euclid] at hg; exact hg.fderiv
  ext w; rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hc1, hfderiv,
    ← map_sub (innerSL ℝ), ← VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    innerLimitingSubdiff_eq_subdifferential_of_convex hconv]
  exact ⟨fun hw ↦ ⟨w - gradient g x, hw, (sub_add_cancel w _).symm⟩,
    by rintro ⟨v, hv, rfl⟩; simpa using hv⟩

theorem innerLimitingSubdiff_add_coe_eq_subdifferential_vadd_gradient {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : IsConvexERealFun f) {x : EuclideanSpace ℝ (Fin n)} (hc1 : ContDiffAt ℝ 1 g x) :
    VariationalAnalysis.innerLimitingSubdiff (fun y ↦ f y + (g y : EReal)) x =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x + {gradient g x} := by
  rw [innerLimitingSubdiff_add_coe_eq_subdifferential_add_gradient hconv hc1]
  ext w; simp only [Set.mem_ofPred_eq, Set.mem_add, Set.mem_singleton_iff]
  exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, gradient g x, rfl, h.symm⟩,
    fun ⟨v, hv, _, h1, h2⟩ ↦ ⟨v, hv, h1 ▸ h2.symm⟩⟩

end TheoremB9

/-! ### 6. Theorem B.11: Finite Pointwise Maximum Rule -/

section TheoremB11

/-- Pointwise maximum `x ↦ max_{i ∈ I} f i x` (`L633`) and active index set `I_x` (`L639`). -/
@[expose] def pointwiseMaxFun {ι E : Type*} [Fintype ι] [Nonempty ι] (f : ι → E → ℝ) (x : E) :
    ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ f i x

/-- Active index set `{i | f i x = pointwiseMaxFun f x}` (`L639`). -/
@[expose] def activeMaxIndices {ι E : Type*} [Fintype ι] [Nonempty ι] (f : ι → E → ℝ) (x : E) :
    Finset ι := Finset.univ.filter fun i ↦ f i x = pointwiseMaxFun f x

@[simp] theorem mem_activeMaxIndices_iff {ι E : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → E → ℝ} {x : E} {i : ι} : i ∈ activeMaxIndices f x ↔ f i x = pointwiseMaxFun f x := by
  simp [activeMaxIndices]

theorem nonempty_activeMaxIndices {ι E : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → E → ℝ) (x : E) : (activeMaxIndices f x).Nonempty :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ f i x)
  ⟨i, mem_activeMaxIndices_iff.2 hi.symm⟩

/-- Pointwise finite maximum of convex real functions is convex. -/
theorem convexOn_pointwiseMaxFun {ι E : Type*} [Fintype ι] [Nonempty ι] [AddCommMonoid E]
    [Module ℝ E] {f : ι → E → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (pointwiseMaxFun f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_⟩
  have hi := (hconv i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hx : f i x ≤ pointwiseMaxFun f x := Finset.le_sup' (fun j ↦ f j x) (Finset.mem_univ i)
  have hy : f i y ≤ pointwiseMaxFun f y := Finset.le_sup' (fun j ↦ f j y) (Finset.mem_univ i)
  simp only [smul_eq_mul] at hi ⊢; nlinarith

/-- Convex & limiting subdifferential forms of Theorem B.11. -/
theorem subdifferential_pointwiseMaxFun_eq {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    {x : EuclideanSpace ℝ (Fin n)} (hdiff : ∀ i, DifferentiableAt ℝ (f i) x) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun y ↦ (pointwiseMaxFun f y : EReal)) x =
      convexHull ℝ ((fun i ↦ gradient (f i) x) '' (activeMaxIndices f x : Set ι)) := by
  refine Set.Subset.antisymm (fun g hg ↦ ?_)
    (convexHull_min ?_ (TauCeti.convex_subdifferential _ _ _))
  · have hlip : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (f i) x := fun i ↦
      VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt (hconv i)
        (hdiff i).continuousAt
    rw [← VariationalAnalysis.innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn
      (convexOn_pointwiseMaxFun hconv)] at hg
    obtain ⟨w, ⟨hw_nn, hw_sum, hw_comp⟩, hg_w⟩ := Set.mem_iUnion₂.1
      (VariationalAnalysis.innerLimitingSubdiff_sup'_subset hlip hg)
    have hw_zero : ∀ i, i ∉ activeMaxIndices f x → w i = 0 := fun i hi ↦
      (mul_eq_zero.1 (hw_comp i)).resolve_right (sub_ne_zero.2 (mt mem_activeMaxIndices_iff.2 hi))
    have hconv_w : ConvexOn ℝ Set.univ (fun z ↦ ∑ i, w i * f i z) :=
      ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
        simp only [smul_eq_mul, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ by
          have hi := (hconv i).2 (mem_univ u) (mem_univ v) ha hb hab
          simp only [smul_eq_mul] at hi; nlinarith [hw_nn i]⟩
    have hgrad_w : HasGradientAt (fun z ↦ ∑ i, w i * f i z)
        (∑ i ∈ activeMaxIndices f x, w i • gradient (f i) x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1 := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
        (hasGradientAt_iff_hasFDerivAt.1 (hdiff i).hasGradientAt).const_mul (w i)
      rw [show (∑ i ∈ Finset.univ, fun y ↦ w i * f i y) = fun z ↦ ∑ i, w i * f i z from
        funext fun z ↦ Finset.sum_apply z _ _] at h1
      refine h1.congr_fderiv ?_
      rw [map_sum, ← Finset.sum_subset (Finset.subset_univ (activeMaxIndices f x)) fun i _ hi ↦ by
        rw [hw_zero i hi, zero_smul]]
      exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
    rw [innerLimitingSubdiff_eq_singleton_gradient_of_convex hconv_w hgrad_w.differentiableAt,
      hgrad_w.gradient, Set.mem_singleton_iff] at hg_w
    have hsum_act : ∑ i ∈ activeMaxIndices f x, w i = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hw_zero i hi]; exact hw_sum
    simpa [Finset.centerMass, hsum_act, ← hg_w] using
      (activeMaxIndices f x).centerMass_mem_convexHull (fun i _ ↦ hw_nn i) (by linarith)
        (s := (fun i ↦ gradient (f i) x) '' (activeMaxIndices f x : Set ι))
        (fun i hi ↦ Set.mem_image_of_mem _ (Finset.mem_coe.2 hi))
  · rintro _ ⟨i, hi, rfl⟩; rw [TauCeti.mem_subdifferential_coe_iff]; intro y
    have hact := (mem_activeMaxIndices_iff.1 (Finset.mem_coe.1 hi)).symm
    have h1 := (hconv i).inner_gradient_sub_le (hdiff i) y
    have h2 : f i y ≤ pointwiseMaxFun f y := Finset.le_sup' (fun j ↦ f j y) (Finset.mem_univ i)
    dsimp only; rw [innerₗ_apply_apply, hact]; linarith [real_inner_comm (y - x) (gradient (f i) x)]

theorem innerLimitingSubdiff_pointwiseMaxFun_eq {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    {x : EuclideanSpace ℝ (Fin n)} (hdiff : ∀ i, DifferentiableAt ℝ (f i) x) :
    VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (pointwiseMaxFun f y : EReal)) x =
      convexHull ℝ ((fun i ↦ gradient (f i) x) '' (activeMaxIndices f x : Set ι)) := by
  rw [VariationalAnalysis.innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn
    (convexOn_pointwiseMaxFun hconv), subdifferential_pointwiseMaxFun_eq hconv hdiff]

end TheoremB11

/-! ### 7. Definition B.12: Absolute Symmetry and Unitarily Invariant Helpers -/

section UnitarilyInvariant

/-- **Appendix B, Definition B.12**: generalized permutation matrix and sign-flip/permutation
characterizations of `Matrix.IsAbsolutelySymmetric`. -/
theorem isAbsolutelySymmetric_iff_genPermMatrix {q : ℕ} {α : Type*}
    (f : EuclideanSpace ℝ (Fin q) → α) : Matrix.IsAbsolutelySymmetric f ↔
      ∀ (Q : Matrix (Fin q) (Fin q) ℝ), Q.IsGeneralizedPermMatrix →
        ∀ x : EuclideanSpace ℝ (Fin q), f (WithLp.toLp 2 (Q *ᵥ x.ofLp)) = f x :=
  Matrix.isAbsolutelySymmetric_iff_forall_isGeneralizedPermMatrix f

theorem isAbsolutelySymmetric_iff_perm_and_neg {q : ℕ} {α : Type*}
    (f : EuclideanSpace ℝ (Fin q) → α) : Matrix.IsAbsolutelySymmetric f ↔
      (∀ (σ : Equiv.Perm (Fin q)) (x : EuclideanSpace ℝ (Fin q)),
        f (WithLp.toLp 2 fun i ↦ x (σ i)) = f x) ∧
      (∀ (x : EuclideanSpace ℝ (Fin q)) (i : Fin q),
        f (WithLp.toLp 2 (Function.update x.ofLp i (-x i))) = f x) :=
  Matrix.isAbsolutelySymmetric_iff_perm_and_neg f

/-- Witness `x ↦ -x 0` on `ℝ¹`: permutation-invariant and convex, yet failing absolute symmetry
and convexity of `f ∘ σ` on `1 × 1` matrices (Definition B.12). -/
@[expose] def negIdCoord1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ := -x 0

theorem negIdCoord1D_apply (x : EuclideanSpace ℝ (Fin 1)) : negIdCoord1D x = -x 0 := rfl

theorem negIdCoord1D_perm_invariant (σ : Equiv.Perm (Fin 1)) (x : EuclideanSpace ℝ (Fin 1)) :
    negIdCoord1D (WithLp.toLp 2 fun i ↦ x (σ i)) = negIdCoord1D x := by
  simp [negIdCoord1D, Fin.eq_zero (σ 0)]

theorem convexOn_negIdCoord1D : ConvexOn ℝ Set.univ negIdCoord1D :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [negIdCoord1D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩

theorem not_isAbsolutelySymmetric_negIdCoord1D : ¬ Matrix.IsAbsolutelySymmetric negIdCoord1D := by
  intro h; have h1 := h (Equiv.refl (Fin 1)) (fun _ ↦ -1) (fun _ ↦ Or.inr rfl)
    (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
  change -(WithLp.toLp 2 fun i : Fin 1 ↦ (-1 : ℝ) * 1) 0 = -1 at h1; norm_num at h1

theorem not_convexOn_negIdCoord1D_comp_singularValuesVec : ¬ ConvexOn ℝ Set.univ
    (negIdCoord1D ∘ Matrix.singularValuesVec : Matrix (Fin 1) (Fin 1) ℝ → ℝ) := by
  intro hconv
  let e₁ : EuclideanSpace ℝ (Fin (min (Fintype.card (Fin 1)) (Fintype.card (Fin 1)))) :=
    WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let X₁ := Matrix.diagRect (Fin 1) (Fin 1) e₁; let X₂ := Matrix.diagRect (Fin 1) (Fin 1) (-e₁)
  have hmid : (1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂ = 0 := by
    dsimp only [X₁, X₂]; rw [← Matrix.diagRect_smul, ← Matrix.diagRect_smul, ← Matrix.diagRect_add,
      show (1 / 2 : ℝ) • e₁ + (1 / 2 : ℝ) • -e₁ = 0 by rw [smul_neg, add_neg_cancel],
      Matrix.diagRect_zero]
  have hsv (y : EuclideanSpace ℝ (Fin (min (Fintype.card (Fin 1)) (Fintype.card (Fin 1)))))
      (hy : ∀ i, |y i| = 1) : (Matrix.diagRect (Fin 1) (Fin 1) y).singularValuesVec = e₁ := by
    obtain ⟨σ, hσ⟩ := Matrix.exists_perm_singularValuesVec_diagRect (m := Fin 1) (n := Fin 1) y
    ext i; rw [hσ i, hy (σ i)]
  have hv0 : negIdCoord1D (0 : Matrix (Fin 1) (Fin 1) ℝ).singularValuesVec = 0 := by
    rw [Matrix.singularValuesVec_zero]; change -((0 : EuclideanSpace ℝ (Fin 1)).ofLp 0) = 0; simp
  have hineq := hconv.2 (Set.mem_univ X₁) (Set.mem_univ X₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  change negIdCoord1D ((1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂).singularValuesVec ≤
    1 / 2 * negIdCoord1D X₁.singularValuesVec + 1 / 2 * negIdCoord1D X₂.singularValuesVec at hineq
  rw [hmid, hv0, hsv e₁ (fun _ ↦ by simp [e₁]), hsv (-e₁) (fun _ ↦ by simp [e₁])] at hineq
  change (0 : ℝ) ≤
    1 / 2 * (-(e₁.ofLp ⟨0, by decide⟩)) + 1 / 2 * (-(e₁.ofLp ⟨0, by decide⟩)) at hineq
  simp [e₁] at hineq; norm_num at hineq

/-- Signed coordinate permutations preserve the Euclidean norm on `EuclideanSpace ℝ (Fin q)`. -/
theorem norm_signedPerm_eq {q : ℕ} (σ : Equiv.Perm (Fin q)) (ε : Fin q → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : EuclideanSpace ℝ (Fin q)) :
    ‖WithLp.toLp 2 fun i ↦ ε i * x (σ i)‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hsq : ∀ i, (ε i * x (σ i)) ^ 2 = x (σ i) ^ 2 := fun i ↦ by
    rcases hε i with h | h <;> simp [h]
  simp_rw [hsq]; exact Equiv.sum_comp σ fun i ↦ x i ^ 2

/-- The squared norm `x ↦ ‖x‖ ^ 2` is convex on any convex subset `s` of a real normed space. -/
theorem convexOn_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) : ConvexOn ℝ s fun x ↦ ‖x‖ ^ 2 := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hle : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hgap : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by
    linear_combination -(‖x‖ ^ 2 * a + ‖y‖ ^ 2 * b) * hab
  have hpos := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  simp only [smul_eq_mul]; linarith

end UnitarilyInvariant
end
end Papers.arxiv_2410_00169
