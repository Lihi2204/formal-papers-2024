module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingrong Wei, Long Chen, "Accelerated
   Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
   Generalization", arXiv:2406.09772 (v2), https://arxiv.org/abs/2406.09772v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09772.CompositeAOR
public import Papers.arxiv_2406_09772.SaddleAOR
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Two-Dimensional Counterexamples to Printed Sign and Factor Discrepancies

Two-dimensional Euclidean counterexamples (`EuclideanSpace ℝ (Fin 2)`) satisfying every standing
and local assumption of Jingrong Wei and Long Chen (`arXiv:2406.09772v2`), formalizing the
statement discrepancies recorded in `## Formalization Notes` of
`Papers/arxiv_2406_09772/README.md` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Composite sign discrepancies**: `IsPrintedCompositeAORHBFlow`,
  `isPrintedCompositeAORHBFlow_def`, `IsPrintedCompositeAORHBStep`,
  `isPrintedCompositeAORHBStep_def`, `counterexample_printed_composite_flow`,
  `counterexample_printed_composite_step`.
- **Saddle factor & coupling-sign discrepancies**: `printedSaddleBsymQuad`,
  `printedSaddleBsymQuad_def`, `printedSaddleBsymQuad_eq_dotProduct_saddleBsym`,
  `printedSaddleModifiedLyapunov`, `printedSaddleModifiedLyapunov_def`,
  `counterexample_printed_saddle_lyapunov_bounds`,
  `counterexample_printed_saddle_correction_and_bridge`.

## Source correspondence

From `AOR-HB-ICLR.tex` (`arXiv:2406.09772v2`):
- Section 2, Eq. (23) (line 529), line 538, and Algorithm 2 (lines 549–551), compared with
  Appendix E, line 1577 and Theorem E.1 (Eq. (49)).
- Appendix G.3, Eq. (58) (lines 1818, 1827), Lemma G.2 (Eq. (61) line 1903, Eq. (62) line 1909),
  and the proof of Theorem 1.2 (Eq. (65) line 1971, Eq. (66) line 2004, Eq. (67) line 2033).

## Formalization notes

- **Section 2, Eq. (23) (line 529) & line 538**: omitting the outer minus sign on the left-hand
  side of `∈ ∂ g(·)` makes `!₂[1, 1]` stationary for `f(x) = (1 / 2) ‖x‖^2` and
  `g(x) = |x_0| + |x_1|`, violating exponential decay, proximal equivalence, and convergence.
- **Appendix G.3 (lines 1818, 1827, 1903, 1909, 1971, 2004, 2033)**: omitting `1 / 2` in
  `‖y - y*‖²_{B^{sym}} = 2 ⟪B(v - u*), q - p*⟫` makes `ℰ^α < 0` at admissible step sizes in Lemma
  G.2, and the printed minus signs on coupling terms in Eqs. (65) and (67) fail along
  `aorhbSaddleSeq`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2406_09772

/-! ### 1. Discrepancy 1: Section 2 printed composite flow & discretization (lines 529 & 538) -/

section PrintedCompositeDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Differential inclusion on `[0, ∞)` with un-negated left-hand side in `∂g(y t)`. -/
def IsPrintedCompositeAORHBFlow (μ : ℝ) (gradf : E → E) (g : E → ℝ) (x y : ℝ → E) : Prop :=
  ∀ t ≥ (0 : ℝ), HasDerivAt x (y t - x t) t ∧ ∃ y' : E, HasDerivAt y y' t ∧
    μ • y' - (μ • (x t - y t) - gradf (x t)) ∈ Optimization.hilbertSubdiff g (y t)

/-- Definitional formula for `IsPrintedCompositeAORHBFlow`. -/
theorem isPrintedCompositeAORHBFlow_def (μ : ℝ) (gradf : E → E) (g : E → ℝ) (x y : ℝ → E) :
    IsPrintedCompositeAORHBFlow μ gradf g x y = (∀ t ≥ (0 : ℝ), HasDerivAt x (y t - x t) t ∧
      ∃ y' : E, HasDerivAt y y' t ∧
        μ • y' - (μ • (x t - y t) - gradf (x t)) ∈ Optimization.hilbertSubdiff g (y t)) := rfl

/-- Single-step composite discretization with un-negated left-hand side in `∂g(y (k + 1))`. -/
def IsPrintedCompositeAORHBStep (μ α : ℝ) (gradf : E → E) (g : E → ℝ) (x y : ℕ → E)
    (k : ℕ) : Prop :=
  α⁻¹ • (x (k + 1) - x k) = y k - x (k + 1) ∧
    μ • (α⁻¹ • (y (k + 1) - y k)) - μ • (x (k + 1) - y (k + 1)) +
      ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)) ∈ Optimization.hilbertSubdiff g (y (k + 1))

/-- Definitional formula for `IsPrintedCompositeAORHBStep`. -/
theorem isPrintedCompositeAORHBStep_def (μ α : ℝ) (gradf : E → E) (g : E → ℝ) (x y : ℕ → E)
    (k : ℕ) : IsPrintedCompositeAORHBStep μ α gradf g x y k =
      (α⁻¹ • (x (k + 1) - x k) = y k - x (k + 1) ∧
        μ • (α⁻¹ • (y (k + 1) - y k)) - μ • (x (k + 1) - y (k + 1)) +
          ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)) ∈
          Optimization.hilbertSubdiff g (y (k + 1))) := rfl

end PrintedCompositeDefs

section CompositeCounterexamples2D

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma euclid2_half_norm_sq_props :
    let f : E2 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    StrongConvexOn univ 1 f ∧ (∀ z : E2, HasFDerivAt f (innerSL ℝ (id z)) z) ∧
      TauCeti.HasLipschitzGrad 1 f id ∧
      (∀ z : E2, bregmanDivergence f z 0 = (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  intro f; have hA : ((ContinuousLinearMap.id ℝ E2 : E2 →ₗ[ℝ] E2)).IsSymmetric := fun _ _ ↦ rfl
  have heq : f = quadObj (.id ℝ E2) 0 0 := by funext z; rw [quadObj_def]; simp [f]
  have hsc : StrongConvexOn univ 1 f := by
    rw [heq]; exact strongConvexOn_quadObj (μ := 1) hA (fun v ↦ by simp) 0 0
  have hfg : ∀ z : E2, HasFDerivAt f (innerSL ℝ (id z)) z := fun z ↦ by
    rw [heq]; simpa [quadGrad_def] using hasFDerivAt_quadObj hA 0 0 z
  exact ⟨hsc, hfg, TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, hfg, fun _ _ ↦ by simp⟩,
    fun z ↦ by rw [bregmanDivergence_eq_sub_inner (hfg 0) z]; simp [f]⟩

private lemma euclid2_ell1_props :
    let f : E2 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let g : E2 → ℝ := fun z ↦ |z 0| + |z 1|; let w : E2 := !₂[1, 1]
    ConvexOn ℝ univ g ∧ LowerSemicontinuous g ∧ ¬ DifferentiableAt ℝ g 0 ∧
      IsMinOn (compositeObjReal f g) univ 0 ∧ (∀ z, IsMinOn (compositeObjReal f g) univ z → z = 0) ∧
      w ≠ 0 ∧ ‖w‖ ^ 2 = 2 ∧
      w ∈ Optimization.hilbertSubdiff g w ∧ w ∈ Optimization.hilbertSubdiff g 0 := by
  intro f g w; obtain ⟨hsc, hfg, _, _⟩ := euclid2_half_norm_sq_props
  have hg_conv : ConvexOn ℝ univ g := ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    have h0 := abs_add_le (a * x 0) (b * y 0); have h1 := abs_add_le (a * x 1) (b * y 1)
    simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha,
      abs_of_nonneg hb] at *; linarith⟩
  have hg_cont : Continuous g := (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)).add
    (continuous_abs.comp (PiLp.continuous_apply 2 _ 1))
  have hg_ndiff : ¬ DifferentiableAt ℝ g 0 := fun hd ↦ by
    have hcomp : DifferentiableAt ℝ (g ∘ fun t : ℝ ↦ t • (!₂[1, 0] : E2)) 0 :=
      DifferentiableAt.comp (0 : ℝ) (by simpa using hd)
        (((hasDerivAt_id (0 : ℝ)).smul_const (!₂[1, 0] : E2)).differentiableAt)
    have heq : (g ∘ fun t : ℝ ↦ t • (!₂[1, 0] : E2)) = abs := by funext t; simp [g]
    exact not_differentiableAt_abs_zero (heq ▸ hcomp)
  have hsub0 : -id (0 : E2) ∈ Optimization.hilbertSubdiff g 0 := by
    rw [Optimization.mem_hilbertSubdiff_iff]; intro z; have hg0 : g 0 = 0 := by simp [g]
    have hgz : 0 ≤ g z := by dsimp [g]; positivity
    simp only [id_eq, neg_zero, sub_zero, inner_zero_left, add_zero, hg0]; exact hgz
  have hmin0 : IsMinOn (compositeObjReal f g) univ 0 :=
    (isMinOn_compositeObjReal_iff_neg_grad_mem_hilbertSubdiff
      (hsc.convexOn (fun _ ↦ by positivity)) hg_conv (hfg 0)).mpr hsub0
  obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_composite_of_strongConvexOn
    zero_lt_one hsc hfg hg_conv hg_cont.lowerSemicontinuous
  have huniq0 : ∀ z, IsMinOn (compositeObjReal f g) univ z → z = 0 := fun z hz ↦
    (huniq z ⟨hz, neg_grad_mem_hilbertSubdiff_of_isMinOn_add hg_conv (hfg z) hz⟩).trans
      (huniq 0 ⟨hmin0, hsub0⟩).symm
  have hw_ne : w ≠ 0 := fun h ↦ by have h0 := congrArg (fun z : E2 ↦ z 0) h; norm_num [w] at h0
  have hw_norm : ‖w‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [w]
  have hw_in : ∀ z : E2, ⟪w, z⟫_ℝ = z 0 + z 1 := fun z ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w]
  refine ⟨hg_conv, hg_cont.lowerSemicontinuous, hg_ndiff, hmin0, huniq0, hw_ne, hw_norm, ?_, ?_⟩
  · rw [Optimization.mem_hilbertSubdiff_iff]; intro z
    rw [inner_sub_right, hw_in z, real_inner_self_eq_norm_sq, hw_norm]
    have hgw : g w = 2 := by norm_num [g, w]
    linarith [le_abs_self (z 0), le_abs_self (z 1)]
  · rw [Optimization.mem_hilbertSubdiff_iff]; intro z; rw [sub_zero, hw_in z]
    have hg0 : g 0 = 0 := by simp [g]
    linarith [le_abs_self (z 0), le_abs_self (z 1)]

/-- On `EuclideanSpace ℝ (Fin 2)` with `1`-strongly convex `1`-smooth `f(z) = (1 / 2) * ‖z‖ ^ 2`
and non-smooth convex lower semicontinuous `g(z) = |z 0| + |z 1|` (uniquely minimized at `0`),
the constant trajectory `x(t) = y(t) = !₂[1, 1]` solves `IsPrintedCompositeAORHBFlow 1 id g x y`
yet violates exponential Lyapunov decay at every `t > 0` (and hence does not satisfy
`IsCompositeAORHBFlow 1 id g x y`). -/
theorem counterexample_printed_composite_flow :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ |z 0| + |z 1|
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 1]
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 1]
    StrongConvexOn univ 1 f ∧ TauCeti.HasLipschitzGrad 1 f id ∧
      ConvexOn ℝ univ g ∧ LowerSemicontinuous g ∧ ¬ DifferentiableAt ℝ g 0 ∧
      IsMinOn (compositeObjReal f g) univ 0 ∧
      (∀ z, IsMinOn (compositeObjReal f g) univ z → z = 0) ∧
      x 0 ≠ 0 ∧ IsPrintedCompositeAORHBFlow 1 id g x y ∧ ¬ IsCompositeAORHBFlow 1 id g x y ∧
      ∀ t > (0 : ℝ), Real.exp (-t) * agdLyapunovBregman 1 f (x 0) (y 0) 0 0 <
        agdLyapunovBregman 1 f (x t) (y t) 0 0 := by
  intro f g x y; obtain ⟨hsc, hfg, hsmooth, hbreg⟩ := euclid2_half_norm_sq_props
  obtain ⟨hg_conv, hg_lsc, hg_ndiff, hmin0, huniq0, hw_ne, hw_norm, hsub_w, _⟩ := euclid2_ell1_props
  have hflow : IsPrintedCompositeAORHBFlow 1 id g x y := fun t _ ↦
    ⟨(hasDerivAt_const t !₂[1, 1]).congr_deriv (sub_self _).symm, 0, hasDerivAt_const t !₂[1, 1],
      by rw [show (1 : ℝ) • (0 : E2) - ((1 : ℝ) • (x t - y t) - id (x t)) = !₂[1, 1] by
            dsimp [x, y]; module]; exact hsub_w⟩
  have hlya : agdLyapunovBregman 1 f !₂[1, 1] !₂[1, 1] 0 0 = 2 := by
    rw [agdLyapunovBregman_def, hbreg, sub_zero]; linarith [hw_norm]
  have hstrict : ∀ t > (0 : ℝ), Real.exp (-t) * agdLyapunovBregman 1 f (x 0) (y 0) 0 0 <
      agdLyapunovBregman 1 f (x t) (y t) 0 0 := fun t ht ↦ by
    dsimp only [x, y]; rw [hlya]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -t < 0)]
  have hnot_corr : ¬ IsCompositeAORHBFlow 1 id g x y := fun hcorr ↦ by
    linarith [compositeFlow_exp_decay zero_lt_one hsc hfg
      (neg_grad_mem_hilbertSubdiff_of_isMinOn_add hg_conv (hfg 0) hmin0) hcorr 1 zero_le_one,
      hstrict 1 zero_lt_one]
  exact ⟨hsc, hsmooth, hg_conv, hg_lsc, hg_ndiff, hmin0, huniq0, hw_ne, hflow, hnot_corr, hstrict⟩

/-- On `EuclideanSpace ℝ (Fin 2)` with `f(z) = (1 / 2) * ‖z‖ ^ 2`, `g(z) = |z 0| + |z 1|`, and
step size `α = √(1 / 1) = 1`, the constant sequence `x k = y k = !₂[1, 1]` satisfies
`IsPrintedCompositeAORHBStep 1 α id g x y k` for all `k : ℕ`, yet disagrees at `k = 1` with the
proximal iterate `(compositeAORHBSeq 1 α id g (x 0) (y 0) 1).2 = 0` and fails geometric decay to
the unique minimizer `0`. -/
theorem counterexample_printed_composite_step :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ |z 0| + |z 1|; let α : ℝ := Real.sqrt (1 / 1)
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 1]
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 1]
    StrongConvexOn univ 1 f ∧ TauCeti.HasLipschitzGrad 1 f id ∧
      ConvexOn ℝ univ g ∧ LowerSemicontinuous g ∧ ¬ DifferentiableAt ℝ g 0 ∧
      IsMinOn (compositeObjReal f g) univ 0 ∧
      (∀ z, IsMinOn (compositeObjReal f g) univ z → z = 0) ∧ α = 1 ∧ x 0 ≠ 0 ∧
      (∀ k : ℕ, IsPrintedCompositeAORHBStep 1 α id g x y k) ∧
      (compositeAORHBSeq 1 α id g (x 0) (y 0) 1).2 = 0 ∧
      (compositeAORHBSeq 1 α id g (x 0) (y 0) 1).2 ≠ y 1 ∧
      ¬ ∃ C₀ : ℝ, ∀ k : ℕ,
        bregmanDivergence f (x (k + 1)) 0 + (1 / 2 : ℝ) * ‖y (k + 1) - 0‖ ^ 2 ≤
          C₀ * (1 / (1 + (1 / 2 : ℝ) * α)) ^ k := by
  intro f g α x y; obtain ⟨hsc, _, hsmooth, hbreg⟩ := euclid2_half_norm_sq_props
  obtain ⟨hg_conv, hg_lsc, hg_ndiff, hmin0, huniq0, hw_ne, hw_norm, hsub_w, hsub_w0⟩ :=
    euclid2_ell1_props
  have hα : α = 1 := by simp [α]
  have hsteps : ∀ k : ℕ, IsPrintedCompositeAORHBStep 1 α id g x y k := fun k ↦ ⟨by simp [x, y], by
    rw [show (1 : ℝ) • (α⁻¹ • (y (k + 1) - y k)) - (1 : ℝ) • (x (k + 1) - y (k + 1)) +
        ((2 : ℝ) • id (x (k + 1)) - id (x k)) = !₂[1, 1] by dsimp [x, y]; module]; exact hsub_w⟩
  let yTrue : ℕ → E2 := fun k ↦ if k = 0 then !₂[1, 1] else 0
  have htrue0 : IsCompositeAORHBStep 1 α id g x yTrue 0 := by
    rw [isCompositeAORHBStep_def, hα]; refine ⟨by simp [x, yTrue], ?_⟩
    rw [show -((1 : ℝ) • ((1 : ℝ)⁻¹ • (yTrue 1 - yTrue 0)) - (1 : ℝ) • (x 1 - yTrue 1) +
        ((2 : ℝ) • id (x 1) - id (x 0))) = !₂[1, 1] by
      change -((1 : ℝ) • ((1 : ℝ)⁻¹ • ((0 : E2) - !₂[1, 1])) - (1 : ℝ) • (!₂[1, 1] - 0) +
        ((2 : ℝ) • !₂[1, 1] - !₂[1, 1])) = !₂[1, 1]; module]; exact hsub_w0
  have hprox := (isCompositeAORHBStep_iff_proximalMap zero_lt_one (hα ▸ zero_lt_one) id
    hg_conv hg_lsc x yTrue 0).mp htrue0
  have hseq1 : (compositeAORHBSeq 1 α id g (x 0) (y 0) 1).2 = 0 := by
    rw [compositeAORHBSeq_succ, compositeAORHBSeq_zero]; dsimp only
    change TauCeti.proximalMap (fun w ↦ (g w : EReal)) (Real.toNNReal (α / ((1 + α) * 1)))
      ((1 + α)⁻¹ • (yTrue 0 + α • ((1 + α)⁻¹ • (x 0 + α • yTrue 0))) -
        (α / ((1 + α) * 1)) • ((2 : ℝ) • id ((1 + α)⁻¹ • (x 0 + α • yTrue 0)) - id (x 0))) =
      yTrue 1
    rw [← hprox.1]; exact hprox.2.symm
  have hno_conv : ¬ ∃ C₀ : ℝ, ∀ k : ℕ,
      bregmanDivergence f (x (k + 1)) 0 + (1 / 2 : ℝ) * ‖y (k + 1) - 0‖ ^ 2 ≤
        C₀ * (1 / (1 + (1 / 2 : ℝ) * α)) ^ k := by
    rintro ⟨C₀, hC⟩
    have hlhs : ∀ k : ℕ,
        bregmanDivergence f (x (k + 1)) 0 + (1 / 2 : ℝ) * ‖y (k + 1) - 0‖ ^ 2 = 2 := fun k ↦ by
      rw [hbreg (x (k + 1)), sub_zero]; dsimp only [x, y]; linarith [hw_norm]
    have hr : 1 / (1 + (1 / 2 : ℝ) * α) = 2 / 3 := by rw [hα]; norm_num
    rcases le_or_gt C₀ 0 with hle | hpos
    · have h0 := hC 0; rw [hlhs 0, pow_zero, mul_one] at h0; linarith
    · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos zero_lt_two hpos)
        (by norm_num : (2 / 3 : ℝ) < 1)
      have hck := hC k; rw [hlhs k, hr] at hck; linarith [(lt_div_iff₀' hpos).mp hk]
  exact ⟨hsc, hsmooth, hg_conv, hg_lsc, hg_ndiff, hmin0, huniq0, hα, hw_ne, hsteps, hseq1,
    hseq1 ▸ hw_ne.symm, hno_conv⟩

end CompositeCounterexamples2D

/-! ### 2. Discrepancy 2: Appendix G.3 saddle Lyapunov & step identities (lines 1818–2033) -/

section PrintedSaddleDefs

variable {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Symmetrized coupling quadratic form `‖(v, q)‖²_{B^{sym}} = 2 * ⟪B v, q⟫_ℝ`. -/
def printedSaddleBsymQuad (B : U →L[ℝ] P) (v : U) (q : P) : ℝ := 2 * ⟪B v, q⟫_ℝ

/-- Definitional formula for `printedSaddleBsymQuad`. -/
theorem printedSaddleBsymQuad_def (B : U →L[ℝ] P) (v : U) (q : P) :
    printedSaddleBsymQuad B v q = 2 * ⟪B v, q⟫_ℝ := rfl

/-- Modified saddle Lyapunov functional `ℰ^α` with un-halved `-α * printedSaddleBsymQuad`. -/
def printedSaddleModifiedLyapunov (μf μg α : ℝ) (f : U → ℝ) (g : P → ℝ) (gradf : U → U)
    (gradg : P → P) (B : U →L[ℝ] P) (uStar : U) (pStar : P) (u v : U) (p q : P) : ℝ :=
  saddleLyapunov μf μg f g uStar pStar u v p q +
    α * (⟪gradf u - gradf uStar, v - uStar⟫_ℝ + ⟪gradg p - gradg pStar, q - pStar⟫_ℝ) -
    α * printedSaddleBsymQuad B (v - uStar) (q - pStar)

/-- Definitional formula for `printedSaddleModifiedLyapunov`. -/
theorem printedSaddleModifiedLyapunov_def (μf μg α : ℝ) (f : U → ℝ) (g : P → ℝ)
    (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P) (uStar : U) (pStar : P) (u v : U)
    (p q : P) : printedSaddleModifiedLyapunov μf μg α f g gradf gradg B uStar pStar u v p q =
      saddleLyapunov μf μg f g uStar pStar u v p q +
        α * (⟪gradf u - gradf uStar, v - uStar⟫_ℝ + ⟪gradg p - gradg pStar, q - pStar⟫_ℝ) -
        α * printedSaddleBsymQuad B (v - uStar) (q - pStar) := rfl

end PrintedSaddleDefs

/-- Matrix-operator bridge identifying `printedSaddleBsymQuad` on `EuclideanSpace` with the block
quadratic form `Sum.elim v q ⬝ᵥ saddleBsym B *ᵥ Sum.elim v q`. -/
theorem printedSaddleBsymQuad_eq_dotProduct_saddleBsym {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (B : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) (q : EuclideanSpace ℝ κ) :
    printedSaddleBsymQuad B.toEuclideanLin.toContinuousLinearMap v q =
      Sum.elim v q ⬝ᵥ saddleBsym B *ᵥ Sum.elim v q := by
  have htr : (v : ι → ℝ) ⬝ᵥ (Bᵀ *ᵥ (q : κ → ℝ)) = (q : κ → ℝ) ⬝ᵥ (B *ᵥ (v : ι → ℝ)) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hin : ⟪B.toEuclideanLin.toContinuousLinearMap v, q⟫_ℝ =
      (q : κ → ℝ) ⬝ᵥ (B *ᵥ (v : ι → ℝ)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Matrix.toLpLin_apply]
  rw [printedSaddleBsymQuad_def, hin, saddleBsym_def, Matrix.fromBlocks_mulVec,
    Matrix.dotProduct_block]
  simp only [Matrix.zero_mulVec, zero_add, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr]; linarith

section SaddleCounterexamples2D

private abbrev S2 := EuclideanSpace ℝ (Fin 2)

private lemma euclid2_saddle_model_props :
    let f : S2 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let B : S2 →L[ℝ] S2 := (2 : ℝ) • ContinuousLinearMap.id ℝ S2
    StrongConvexOn univ 1 f ∧ TauCeti.HasLipschitzGrad 1 f id ∧ B ≠ 0 ∧ ‖B‖ = 2 ∧
      IsSaddleKKT id id B B.adjoint 0 0 ∧ IsSaddlePointOn univ univ (saddleLagrangian f f B) 0 0 ∧
      (∀ z : S2 × S2, IsSaddlePointOn univ univ (saddleLagrangian f f B) z.1 z.2 → z = (0, 0)) := by
  intro f B; obtain ⟨hsc, hfg, hsmooth, _⟩ := euclid2_half_norm_sq_props
  have hnt : Nontrivial S2 := ⟨!₂[1, 0], 0, fun h ↦ by
    have h0 := congrArg (fun z : S2 ↦ z 0) h; norm_num at h0⟩
  have hnormB : ‖B‖ = 2 := by rw [norm_smul, ContinuousLinearMap.norm_id]; norm_num
  have hB_ne : B ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnormB; norm_num at hnormB
  have hkkt : IsSaddleKKT id id B B.adjoint 0 0 := by rw [isSaddleKKT_def]; simp
  have hsad : IsSaddlePointOn univ univ (saddleLagrangian f f B) 0 0 :=
    (isSaddlePointOn_iff_isSaddleKKT_adjoint B (hsc.convexOn (fun _ ↦ by positivity))
      (hsc.convexOn (fun _ ↦ by positivity)) (hfg 0) (hfg 0)).mpr hkkt
  obtain ⟨_, _, huniq⟩ := existsUnique_isSaddlePointOn_of_strongConvexOn
    zero_lt_one zero_lt_one hsc hsc hsmooth hsmooth B
  exact ⟨hsc, hsmooth, hB_ne, hnormB, hkkt, hsad,
    fun z hz ↦ (huniq z hz).trans (huniq (0, 0) hsad).symm⟩

private lemma saddle_at_e0_formulas (α : ℝ) :
    let f : S2 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let B : S2 →L[ℝ] S2 := (2 : ℝ) • ContinuousLinearMap.id ℝ S2; let e₀ : S2 := !₂[1, 0]
    saddleLyapunov 1 1 f f 0 0 0 e₀ 0 e₀ = 1 ∧
      printedSaddleModifiedLyapunov 1 1 α f f id id B 0 0 0 e₀ 0 e₀ = 1 - 4 * α ∧
      saddleModifiedLyapunov 1 1 α f f id id B 0 0 0 e₀ 0 e₀ = 1 - 2 * α ∧
      saddleLyapunovBregman 1 1 f f 0 e₀ 0 e₀ 0 0 0 0 +
        α * (⟪0 - e₀, id 0 - id (0 : S2)⟫_ℝ + ⟪0 - e₀, id 0 - id (0 : S2)⟫_ℝ) -
        α * printedSaddleBsymQuad B (e₀ - 0) (e₀ - 0) = 1 - 4 * α := by
  intro f B e₀; obtain ⟨_, _, _, hbreg⟩ := euclid2_half_norm_sq_props
  have he0_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [e₀]
  have hBe0 : ⟪B e₀, e₀⟫_ℝ = 2 := by
    rw [show B e₀ = (2 : ℝ) • e₀ from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he0_sq]; norm_num
  have hlya : saddleLyapunov 1 1 f f 0 0 0 e₀ 0 e₀ = 1 := by
    rw [saddleLyapunov_def, hbreg 0, norm_zero, sub_zero, he0_sq]; norm_num
  refine ⟨hlya, ?_, ?_, ?_⟩
  · rw [printedSaddleModifiedLyapunov_def, printedSaddleBsymQuad_def, hlya, sub_zero, hBe0]
    simp only [id_eq, sub_self, inner_zero_left, add_zero, mul_zero]; ring
  · rw [saddleModifiedLyapunov_def, hlya, sub_zero, hBe0]
    simp only [id_eq, sub_self, inner_zero_left, add_zero, mul_zero]; ring
  · rw [saddleLyapunovBregman_eq_saddleLyapunov, hlya, printedSaddleBsymQuad_def, sub_zero, hBe0]
    simp only [id_eq, sub_self, inner_zero_right, add_zero, mul_zero]; ring

/-- On `U = P = EuclideanSpace ℝ (Fin 2)` with `f(u) = (1 / 2) * ‖u‖ ^ 2`,
`g(p) = (1 / 2) * ‖p‖ ^ 2`, and `B = 2 • id` (`‖B‖ = 2`, unique saddle point `(0, 0)`), at both
`β = 1 / 4 ∈ (0, 1)` (`α = 3 / 8`) and `βStar = 3 - 2 * √2 ∈ (0, 1)` (`αStar = √2 - 1`), the state
`u = 0, p = 0, v = !₂[1, 0], q = !₂[1, 0]` makes `printedSaddleModifiedLyapunov < 0` and violates
the printed cross-term lower bound, while `saddleModifiedLyapunov` satisfies `0 < ℰ^α ≤ 2 * ℰ`. -/
theorem counterexample_printed_saddle_lyapunov_bounds :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let u : EuclideanSpace ℝ (Fin 2) := 0; let p : EuclideanSpace ℝ (Fin 2) := 0
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let q : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let β : ℝ := 1 / 4; let α : ℝ := aorhbSaddleStepBound 1 1 1 1 ‖B‖ β
    let βStar : ℝ := 3 - 2 * Real.sqrt 2; let αStar : ℝ := aorhbSaddleOptAlpha 1 1 1 1 ‖B‖
    StrongConvexOn univ 1 f ∧ StrongConvexOn univ 1 g ∧
      TauCeti.HasLipschitzGrad 1 f id ∧ TauCeti.HasLipschitzGrad 1 g id ∧
      B ≠ 0 ∧ ‖B‖ = 2 ∧ IsSaddleKKT id id B B.adjoint 0 0 ∧
      IsSaddlePointOn univ univ (saddleLagrangian f g B) 0 0 ∧
      (∀ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        IsSaddlePointOn univ univ (saddleLagrangian f g B) z.1 z.2 → z = (0, 0)) ∧
      β ∈ Ioo (0 : ℝ) 1 ∧ α = 3 / 8 ∧
      printedSaddleModifiedLyapunov 1 1 α f g id id B 0 0 u v p q < 0 ∧
      (1 - α / aorhbSaddleStepBound 1 1 1 1 ‖B‖ β) *
          saddleLyapunovBregman 1 1 f g u v p q 0 0 0 0 >
        saddleLyapunovBregman 1 1 f g u v p q 0 0 0 0 +
          α * (⟪0 - v, id 0 - id u⟫_ℝ + ⟪0 - q, id 0 - id p⟫_ℝ) -
          α * printedSaddleBsymQuad B (v - 0) (q - 0) ∧
      0 < saddleModifiedLyapunov 1 1 α f g id id B 0 0 u v p q ∧
      saddleModifiedLyapunov 1 1 α f g id id B 0 0 u v p q ≤
        2 * saddleLyapunov 1 1 f g 0 0 u v p q ∧
      βStar ∈ Ioo (0 : ℝ) 1 ∧ αStar = Real.sqrt 2 - 1 ∧
      aorhbSaddleStepBound 1 1 1 1 ‖B‖ βStar = αStar ∧
      printedSaddleModifiedLyapunov 1 1 αStar f g id id B 0 0 u v p q < 0 ∧
      (1 - αStar / aorhbSaddleStepBound 1 1 1 1 ‖B‖ βStar) *
          saddleLyapunovBregman 1 1 f g u v p q 0 0 0 0 >
        saddleLyapunovBregman 1 1 f g u v p q 0 0 0 0 +
          αStar * (⟪0 - v, id 0 - id u⟫_ℝ + ⟪0 - q, id 0 - id p⟫_ℝ) -
          αStar * printedSaddleBsymQuad B (v - 0) (q - 0) ∧
      0 < saddleModifiedLyapunov 1 1 αStar f g id id B 0 0 u v p q ∧
      saddleModifiedLyapunov 1 1 αStar f g id id B 0 0 u v p q ≤
        2 * saddleLyapunov 1 1 f g 0 0 u v p q := by
  intro f g B u p v q β α βStar αStar
  obtain ⟨hsc, hsmooth, hB_ne, hnormB, hkkt, hsad, huniq⟩ := euclid2_saddle_model_props
  have hs_lo : (5 / 4 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs_hi : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsqrt_q : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hα_eq : α = 3 / 8 := by
    dsimp only [α, β]; rw [aorhbSaddleStepBound_def, hnormB, hsqrt_q]; norm_num
  have hsqrt_β : Real.sqrt βStar = Real.sqrt 2 - 1 := by
    dsimp only [βStar]; rw [show 3 - 2 * Real.sqrt 2 = (Real.sqrt 2 - 1) ^ 2 by
      nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)], Real.sqrt_sq (by linarith)]
  have hαStar_eq : αStar = Real.sqrt 2 - 1 := by
    dsimp only [αStar]; rw [aorhbSaddleOptAlpha_def, hnormB]; norm_num
  have hstepStar : aorhbSaddleStepBound 1 1 1 1 ‖B‖ βStar = αStar := by
    rw [hαStar_eq, aorhbSaddleStepBound_def, hnormB, hsqrt_β]; dsimp only [βStar]
    simp only [div_one, mul_one, min_self, Real.sqrt_one]; exact min_eq_left (le_of_eq (by ring))
  obtain ⟨hlya, hp1, hc1, hd1⟩ := saddle_at_e0_formulas α
  obtain ⟨_, hp2, hc2, hd2⟩ := saddle_at_e0_formulas αStar
  dsimp only [u, p, v, q]
  refine ⟨hsc, hsc, hsmooth, hsmooth, hB_ne, hnormB, hkkt, hsad, huniq,
    ⟨by norm_num [β], by norm_num [β]⟩, hα_eq, by linarith, ?_, by linarith, by linarith,
    ⟨by dsimp [βStar]; linarith, by dsimp [βStar]; linarith⟩, hαStar_eq, hstepStar,
    by linarith, ?_, by linarith, by linarith⟩
  · rw [div_self (by linarith : α ≠ 0), hd1]; linarith
  · rw [hstepStar, div_self (by linarith : αStar ≠ 0), hd2]; linarith

private lemma irrational_lin_sqrt_two_ne_zero {a b : ℝ} (hne : a ^ 2 ≠ 2 * b ^ 2) :
    a - b * Real.sqrt 2 ≠ 0 := fun h0 ↦
  hne (by rw [sub_eq_zero.mp h0, mul_pow, Real.sq_sqrt zero_le_two]; ring)

/-- Along `aorhbSaddleSeq` on `U = P = EuclideanSpace ℝ (Fin 2)` with `f(u) = (1 / 2) * ‖u‖ ^ 2`,
`g(p) = (1 / 2) * ‖p‖ ^ 2`, `B = 2 • id`, `α = aorhbSaddleOptAlpha 1 1 1 1 ‖B‖ = √2 - 1`, and
`u₀ = 0, v₀ = !₂[1, 0], p₀ = 0, q₀ = 0`, at step `k = 0` both the printed
`-α • (μg⁻¹ • B (v 1 - v 0))` correction sign and the printed telescoping equation (for both
`printedSaddleModifiedLyapunov` and `saddleModifiedLyapunov` with the printed cross-term sign and
factor) fail strictly, while `saddle_aorhb_correctionIE` and `saddleModifiedLyapunov_diff_eq`
hold. -/
theorem counterexample_printed_saddle_correction_and_bridge :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let α : ℝ := aorhbSaddleOptAlpha 1 1 1 1 ‖B‖
    let seq := aorhbSaddleSeq 1 1 α id id B B.adjoint 0 !₂[1, 0] 0 0
    let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (seq k).1.1
    let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (seq k).1.2
    let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (seq k).2.1
    let q : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (seq k).2.2
    let w₁ := WithLp.toLp 2 (WithLp.toLp 2 (u 1, p 1), WithLp.toLp 2 (v 1, q 1))
    let printedBridgeRHS : ℝ :=
      α * ⟪saddleLyapunovGrad 1 1 id id 0 0 w₁, hbSaddleFlowField 1 1 id id B B.adjoint w₁⟫_ℝ -
        saddleLyapunovBregman 1 1 f g (u 0) (v 0) (p 0) (q 0) (u 1) (v 1) (p 1) (q 1) +
        α * (⟪v 1 - v 0, id (u 1) - id (u 0)⟫_ℝ + ⟪q 1 - q 0, id (p 1) - id (p 0)⟫_ℝ) -
        α * printedSaddleBsymQuad B (v 0 - v 1) (q 0 - q 1)
    StrongConvexOn univ 1 f ∧ StrongConvexOn univ 1 g ∧
      TauCeti.HasLipschitzGrad 1 f id ∧ TauCeti.HasLipschitzGrad 1 g id ∧
      B ≠ 0 ∧ ‖B‖ = 2 ∧ IsSaddleKKT id id B B.adjoint 0 0 ∧
      IsSaddlePointOn univ univ (saddleLagrangian f g B) 0 0 ∧
      (∀ k : ℕ, IsAORHBSaddleStep 1 1 α id id B B.adjoint u v p q k) ∧
      q 1 - q 0 = α • (p 1 - q 1 - (1 : ℝ)⁻¹ • (id (p 1) - B (v 1))) -
        α • ((1 : ℝ)⁻¹ • (id (p 1) - id (p 0))) + α • ((1 : ℝ)⁻¹ • B (v 1 - v 0)) ∧
      q 1 - q 0 ≠ α • (p 1 - q 1 - (1 : ℝ)⁻¹ • (id (p 1) - B (v 1))) -
        α • ((1 : ℝ)⁻¹ • (id (p 1) - id (p 0))) - α • ((1 : ℝ)⁻¹ • B (v 1 - v 0)) ∧
      saddleModifiedLyapunov 1 1 α f g id id B 0 0 (u 1) (v 1) (p 1) (q 1) -
          saddleModifiedLyapunov 1 1 α f g id id B 0 0 (u 0) (v 0) (p 0) (q 0) =
        α * ⟪saddleLyapunovGrad 1 1 id id 0 0 w₁, hbSaddleFlowField 1 1 id id B B.adjoint w₁⟫_ℝ -
          saddleLyapunovBregman 1 1 f g (u 0) (v 0) (p 0) (q 0) (u 1) (v 1) (p 1) (q 1) -
          α * (⟪v 1 - v 0, id (u 1) - id (u 0)⟫_ℝ + ⟪q 1 - q 0, id (p 1) - id (p 0)⟫_ℝ) +
          α * ⟪B (v 1 - v 0), q 1 - q 0⟫_ℝ ∧
      printedSaddleModifiedLyapunov 1 1 α f g id id B 0 0 (u 1) (v 1) (p 1) (q 1) -
          printedSaddleModifiedLyapunov 1 1 α f g id id B 0 0 (u 0) (v 0) (p 0) (q 0) ≠
        printedBridgeRHS ∧
      saddleModifiedLyapunov 1 1 α f g id id B 0 0 (u 1) (v 1) (p 1) (q 1) -
          saddleModifiedLyapunov 1 1 α f g id id B 0 0 (u 0) (v 0) (p 0) (q 0) ≠
        printedBridgeRHS := by
  intro f g B α seq u v p q w₁ printedBridgeRHS
  obtain ⟨hsc, hfg, hsmooth, _⟩ := euclid2_half_norm_sq_props
  obtain ⟨_, _, hB_ne, hnormB, hkkt, hsad, _⟩ := euclid2_saddle_model_props
  let e₀ : S2 := !₂[1, 0]; let s : ℝ := Real.sqrt 2
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs_pos : 1 < s := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hα_eq : α = s - 1 := by dsimp only [α]; rw [aorhbSaddleOptAlpha_def, hnormB]; norm_num [s]
  have hα_ne : α ≠ 0 := by linarith
  have h1α_ne : 1 + α ≠ 0 := by linarith
  have h1α_inv : (1 + α)⁻¹ = (1 / 2 : ℝ) * s := by
    rw [show 1 + α = s by linarith]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (1 / 2 : ℝ) * hs2)
  have hsteps : ∀ k : ℕ, IsAORHBSaddleStep 1 1 α id id B B.adjoint u v p q k :=
    aorhbSaddleSeq_isStep hα_ne h1α_ne id id B B.adjoint 0 e₀ 0 0
  have hexp := (isAORHBSaddleStep_iff_explicit hα_ne h1α_ne id id B B.adjoint u v p q 0).mp
    (hsteps 0)
  have ⟨hu0, hv0, hp0, hq0⟩ : u 0 = 0 ∧ v 0 = e₀ ∧ p 0 = 0 ∧ q 0 = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hu1 : u 1 = (1 - (1 / 2 : ℝ) * s) • e₀ := by
    rw [hexp.1, hu0, hv0, zero_add, h1α_inv, hα_eq, smul_smul]
    congr 1; linear_combination (1 / 2 : ℝ) * hs2
  have hp1 : p 1 = 0 := by rw [hexp.2.1, hp0, hq0]; simp
  have hv1 : v 1 = ((3 / 2 : ℝ) * s - 3 / 2) • e₀ := by
    rw [hexp.2.2.1, hv0, hu0, hq0, hu1, h1α_inv, hα_eq, map_zero]
    simp only [div_one, id_eq, sub_zero, add_zero, smul_add, smul_sub, smul_smul]
    rw [show ((1 / 2 : ℝ) * s) • e₀ + ((1 / 2 : ℝ) * s * ((s - 1) * (1 - (1 / 2 : ℝ) * s))) • e₀ -
        ((1 / 2 : ℝ) * s * ((s - 1) * (2 * (1 - (1 / 2 : ℝ) * s)))) • e₀ =
        ((1 / 2 : ℝ) * s * (1 - (s - 1) * (1 - (1 / 2 : ℝ) * s))) • e₀ by module]
    congr 1; linear_combination ((1 / 4 : ℝ) * s - 3 / 4) * hs2
  have hB_apply : ∀ w : S2, B w = (2 : ℝ) • w := fun _ ↦ rfl
  have hq1 : q 1 = (10 * s - 14) • e₀ := by
    rw [hexp.2.2.2, hq0, hp0, hp1, hv0, hv1, h1α_inv, hα_eq, hB_apply]
    simp only [div_one, id_eq, smul_zero, sub_zero, zero_add, zero_sub, smul_neg, neg_neg,
      smul_sub, smul_smul]
    rw [show ((1 / 2 : ℝ) * s * ((s - 1) * (2 * (2 * ((3 / 2 : ℝ) * s - 3 / 2))))) • e₀ -
        ((1 / 2 : ℝ) * s * ((s - 1) * 2)) • e₀ =
        ((1 / 2 : ℝ) * s * ((s - 1) * (2 * (2 * ((3 / 2 : ℝ) * s - 3 / 2) - 1)))) • e₀ by module]
    congr 1; linear_combination (3 * s - 7) * hs2
  have he0_in : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [e₀]
  have hcF : ⟪v 1 - v 0, id (u 1) - id (u 0)⟫_ℝ + ⟪q 1 - q 0, id (p 1) - id (p 0)⟫_ℝ =
      (11 / 4 : ℝ) * s - 4 := by
    have hv_sub : v 1 - v 0 = ((3 / 2 : ℝ) * s - 5 / 2) • e₀ := by rw [hv1, hv0]; module
    rw [hv_sub, hu1, hu0, hp1, hp0]; simp only [id_eq, sub_zero, sub_self, inner_zero_right,
      add_zero, real_inner_smul_left, real_inner_smul_right, he0_in, mul_one]
    linear_combination -(3 / 4 : ℝ) * hs2
  have hcB : ⟪B (v 1 - v 0), q 1 - q 0⟫_ℝ = 130 - 92 * s := by
    rw [hB_apply, hv1, hv0, hq1, hq0, sub_zero,
      show (2 : ℝ) • (((3 / 2 : ℝ) * s - 3 / 2) • e₀ - e₀) = (3 * s - 5) • e₀ by module,
      real_inner_smul_left, real_inner_smul_right, he0_in, mul_one]
    linear_combination 30 * hs2
  have hcB1 : ⟪B (v 1 - 0), q 1 - 0⟫_ℝ = 102 - 72 * s := by
    rw [sub_zero, sub_zero, hB_apply, hv1, hq1, smul_smul, real_inner_smul_left,
      real_inner_smul_right, he0_in, mul_one]
    linear_combination 30 * hs2
  have hcorr_ie := (saddle_aorhb_correctionIE hα_ne (hsteps 0)).2.2.2
  have hnot_ie : q 1 - q 0 ≠ α • (p 1 - q 1 - (1 : ℝ)⁻¹ • (id (p 1) - B (v 1))) -
      α • ((1 : ℝ)⁻¹ • (id (p 1) - id (p 0))) - α • ((1 : ℝ)⁻¹ • B (v 1 - v 0)) := fun hbad ↦ by
    have hd := congrArg (fun z ↦ ⟪z, q 1 - q 0⟫_ℝ) (hcorr_ie.symm.trans hbad)
    simp only [inv_one, one_smul, inner_add_left, inner_sub_left, real_inner_smul_left, hcB] at hd
    exact irrational_lin_sqrt_two_ne_zero (a := 130) (b := 92) (by norm_num)
      ((mul_eq_zero.mp (by linarith : α * (130 - 92 * s) = 0)).resolve_left hα_ne)
  have hdiff_corr := saddleModifiedLyapunov_diff_eq one_ne_zero one_ne_zero hα_ne
    (fun u' p' ↦ (B.adjoint_inner_right u' p').symm) 0 0 (hfg 0) (hfg 0) (hfg (u 1)) (hfg (p 1))
    (hsteps 0)
  have hBquad_rev : printedSaddleBsymQuad B (v 0 - v 1) (q 0 - q 1) = 2 * (130 - 92 * s) := by
    rw [printedSaddleBsymQuad_def, show v 0 - v 1 = -(v 1 - v 0) by abel,
      show q 0 - q 1 = -(q 1 - q 0) by abel, map_neg, inner_neg_neg, hcB]
  refine ⟨hsc, hsc, hsmooth, hsmooth, hB_ne, hnormB, hkkt, hsad, hsteps, hcorr_ie, hnot_ie,
    hdiff_corr, fun hbad ↦ ?_, fun hbad ↦ ?_⟩
  · have hrel : printedSaddleModifiedLyapunov 1 1 α f g id id B 0 0 (u 1) (v 1) (p 1) (q 1) -
        printedSaddleModifiedLyapunov 1 1 α f g id id B 0 0 (u 0) (v 0) (p 0) (q 0) =
      (saddleModifiedLyapunov 1 1 α f g id id B 0 0 (u 1) (v 1) (p 1) (q 1) -
        saddleModifiedLyapunov 1 1 α f g id id B 0 0 (u 0) (v 0) (p 0) (q 0)) -
        α * (102 - 72 * s) := by
      rw [printedSaddleModifiedLyapunov_def, printedSaddleModifiedLyapunov_def,
        saddleModifiedLyapunov_def, saddleModifiedLyapunov_def, printedSaddleBsymQuad_def,
        printedSaddleBsymQuad_def, hcB1]
      simp only [hq0, sub_self, inner_zero_right, mul_zero, sub_zero]; ring
    dsimp only [printedBridgeRHS] at hbad; rw [hrel, hdiff_corr, hcF, hcB, hBquad_rev] at hbad
    exact irrational_lin_sqrt_two_ne_zero (a := 296) (b := 419 / 2) (by norm_num)
      ((mul_eq_zero.mp (by linarith : α * (296 - (419 / 2 : ℝ) * s) = 0)).resolve_left hα_ne)
  · dsimp only [printedBridgeRHS] at hbad; rw [hdiff_corr, hcF, hcB, hBquad_rev] at hbad
    exact irrational_lin_sqrt_two_ne_zero (a := 398) (b := 563 / 2) (by norm_num)
      ((mul_eq_zero.mp (by linarith : α * (398 - (563 / 2 : ℝ) * s) = 0)).resolve_left hα_ne)

end SaddleCounterexamples2D

end Papers.arxiv_2406_09772
