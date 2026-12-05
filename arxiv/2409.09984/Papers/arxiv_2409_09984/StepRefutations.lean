module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hinata Harada, Hideaki Iiduka, "Convergence
   of Sharpness-Aware Minimization Algorithms using Increasing Batch Size and Decaying Learning
   Rate", arXiv:2409.09984 (v3), https://arxiv.org/abs/2409.09984v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09984.Defs

import Papers.arxiv_2409_09984.WithoutReplacement
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn

/-!
# One-Step Descent Decomposition, Refutations of `prop:y_t` / `prop:z_t`, and Non-Vacuity Witness

One-step descent inequality (`Proposition B.1`) for mini-batch GSAM in
`arXiv:2409.09984v3`, counterexamples and formal refutations of the claimed step-difference bounds
(`Proposition B.3`; `Proposition B.4`), and a joint
non-vacuity witness for the standing GSAM hypotheses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `stepXT`, `stepYT`, `stepZT` (`_def` APIs) and `prop_b1`: one-step descent terms and upper
  bound for `empiricalLoss` at the perturbed GSAM iterate (`Proposition B.1`).
- `prop_yt_disproof`, `prop_zt_disproof`, `prop_yt_counterexample`, `prop_zt_counterexample`:
  formal refutations of `Proposition B.3` and `Proposition B.4` under all standing and local
  assumptions, driven by unit-gradient sign
  flips across vanishing steps.
- `exists_nontrivial_gsam_witness`: genuine 2D stochastic GSAM witness satisfying
  `IsWithoutReplacementAssumption` with positive `σ`, `ρ`, `α`, `u`, `L`, decaying `η`, `b < n`,
  and uniform gradient bounds `G`, `Gperp`.

## Source correspondence

- `acml26_submission_template.tex:1137-1153` (`Proposition B.1`):
  `stepXT`, `stepYT`, `stepZT`, `prop_b1`.
- `acml26_submission_template.tex:1337-1350` (`Proposition B.3`):
  `prop_yt_disproof`, `prop_yt_counterexample`.
- `acml26_submission_template.tex:1450-1460` (`Proposition B.4`):
  `prop_zt_disproof`, `prop_zt_counterexample`.

## Formalization notes

In `arXiv:2409.09984v3`, `IsWithoutReplacementAssumption` (`Assumption 2.1`)
is the standing sampling assumption, and `Proposition B.4` has upper
bound using `4 ρ² C² / n²` and `6 ρ² C² σ² / b_t` with `C ≥ 0` (matching `C ≥ 0` in
`Proposition B.3`). Both `Proposition B.3` (`\label{prop:y_t}`,
`acml26_submission_template.tex:1337-1350`) and `Proposition B.4` (`\label{prop:z_t}`,
`acml26_submission_template.tex:1450-1460`) are false because unit normalization `g ↦ g / ‖g‖` is
discontinuous at `0`: when `∇ f_{S_t}(x_t)` crosses `0` along a smooth trajectory with `σ = 0`
and `η_t → 0`, `‖ε̂_{t+1} - ε̂_t‖ = 2ρ` remains bounded away from `0` while the claimed upper
bounds tend to `0`. See `Papers/arxiv_2409_09984/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2409_09984

open Filter MeasureTheory ProbabilityTheory Metric Set Topology
open scoped RealInnerProductSpace

noncomputable section

section PropB1

variable {n d : ℕ} {Ω : Type*}

/-- Inner-product descent term `X_t` in the one-step perturbed empirical loss bound. -/
def stepXT (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (α : ℝ) {b : ℕ → ℕ}
    (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : ℝ :=
  ⟪gradient (empiricalLoss f) (x t ω + hatEpsilon (miniBatchGrad f (ξ t ω) (x t ω)) ρ u),
    gsamDirection f ρ u α (ξ t ω) (x t ω)⟫

/-- Defining formula for `stepXT`. -/
theorem stepXT_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (α : ℝ) {b : ℕ → ℕ}
    (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    stepXT f ρ u α ξ x t ω =
      ⟪gradient (empiricalLoss f) (x t ω + hatEpsilon (miniBatchGrad f (ξ t ω) (x t ω)) ρ u),
        gsamDirection f ρ u α (ξ t ω) (x t ω)⟫ := by
  rw [stepXT]

/-- Perturbation-drift term `Y_t` in the one-step perturbed empirical loss bound. -/
def stepYT (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {b : ℕ → ℕ}
    (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : ℝ :=
  ⟪gradient (empiricalLoss f) (x t ω + hatEpsilon (miniBatchGrad f (ξ t ω) (x t ω)) ρ u),
    hatEpsilon (miniBatchGrad f (ξ (t + 1) ω) (x (t + 1) ω)) ρ u -
      hatEpsilon (miniBatchGrad f (ξ t ω) (x t ω)) ρ u⟫

/-- Defining formula for `stepYT`. -/
theorem stepYT_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {b : ℕ → ℕ}
    (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    stepYT f ρ u ξ x t ω =
      ⟪gradient (empiricalLoss f) (x t ω + hatEpsilon (miniBatchGrad f (ξ t ω) (x t ω)) ρ u),
        hatEpsilon (miniBatchGrad f (ξ (t + 1) ω) (x (t + 1) ω)) ρ u -
          hatEpsilon (miniBatchGrad f (ξ t ω) (x t ω)) ρ u⟫ := by
  rw [stepYT]

/-- Squared-step term `Z_t` in the one-step perturbed empirical loss bound. -/
def stepZT (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (α : ℝ) {b : ℕ → ℕ}
    (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n) (η : ℕ → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : ℝ :=
  η t ^ 2 * ‖gsamDirection f ρ u α (ξ t ω) (x t ω)‖ ^ 2 +
    ‖hatEpsilon (miniBatchGrad f (ξ (t + 1) ω) (x (t + 1) ω)) ρ u -
      hatEpsilon (miniBatchGrad f (ξ t ω) (x t ω)) ρ u‖ ^ 2

/-- Defining formula for `stepZT`. -/
theorem stepZT_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (α : ℝ) {b : ℕ → ℕ}
    (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n) (η : ℕ → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    stepZT f ρ u α ξ η x t ω =
      η t ^ 2 * ‖gsamDirection f ρ u α (ξ t ω) (x t ω)‖ ^ 2 +
        ‖hatEpsilon (miniBatchGrad f (ξ (t + 1) ω) (x (t + 1) ω)) ρ u -
          hatEpsilon (miniBatchGrad f (ξ t ω) (x t ω)) ρ u‖ ^ 2 := by
  rw [stepZT]

/-- One-step smoothness bound on the perturbed empirical loss along GSAM iterates. -/
theorem prop_b1 (hn : 0 < n) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin n → ℝ)
    (hf : IsSmoothLossFamily f L) (ρ : ℝ) (u x₀ : EuclideanSpace ℝ (Fin d))
    (b : ℕ → ℕ) (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n) (η : ℕ → ℝ) (α : ℝ)
    (t : ℕ) (ω : Ω) :
    let x := gsamIterate f ρ u x₀ b ξ η α
    empiricalLoss f
        (x (t + 1) ω + hatEpsilon (miniBatchGrad f (ξ (t + 1) ω) (x (t + 1) ω)) ρ u) ≤
      empiricalLoss f (x t ω + hatEpsilon (miniBatchGrad f (ξ t ω) (x t ω)) ρ u) +
        η t * stepXT f ρ u α ξ x t ω +
        stepYT f ρ u ξ x t ω +
        ((∑ i : Fin n, L i) / (n : ℝ)) * stepZT f ρ u α ξ η x t ω := by
  intro x
  let e₀ := hatEpsilon (miniBatchGrad f (ξ t ω) (x t ω)) ρ u
  let e₁ := hatEpsilon (miniBatchGrad f (ξ (t + 1) ω) (x (t + 1) ω)) ρ u
  let d₀ := gsamDirection f ρ u α (ξ t ω) (x t ω)
  have hf' := (isSmoothLossFamily_iff f L).mp hf
  have hs : TauCeti.HasLipschitzGrad ((n : ℝ)⁻¹ * ∑ i : Fin n, L i)
      (empiricalLoss f) (gradient (empiricalLoss f)) :=
    hasLipschitzGrad_empiricalLoss hn f L fun i ↦ (hf' i).2
  have hdesc := descent_lemma hs (x t ω + e₀) (x (t + 1) ω + e₁)
  have hstep : x (t + 1) ω = x t ω + η t • d₀ := gsamIterate_succ f ρ u x₀ b ξ η α t ω
  have hdiff : (x (t + 1) ω + e₁) - (x t ω + e₀) = η t • d₀ + (e₁ - e₀) := by
    rw [hstep]; abel
  have hinner : ⟪gradient (empiricalLoss f) (x t ω + e₀), (x (t + 1) ω + e₁) - (x t ω + e₀)⟫ =
      η t * stepXT f ρ u α ξ x t ω + stepYT f ρ u ξ x t ω := by
    rw [hdiff, inner_add_right, real_inner_smul_right, stepXT_def, stepYT_def]
  have hnorm_sq : ‖(x (t + 1) ω + e₁) - (x t ω + e₀)‖ ^ 2 ≤
      2 * stepZT f ρ u α ξ η x t ω := by
    rw [hdiff, stepZT_def]
    have htri := norm_add_le (η t • d₀) (e₁ - e₀)
    have hadd : ‖η t • d₀ + (e₁ - e₀)‖ ^ 2 ≤ 2 * (‖η t • d₀‖ ^ 2 + ‖e₁ - e₀‖ ^ 2) := by
      nlinarith [norm_nonneg (η t • d₀ + (e₁ - e₀)), norm_nonneg (η t • d₀),
        norm_nonneg (e₁ - e₀), sq_nonneg (‖η t • d₀‖ - ‖e₁ - e₀‖)]
    have hsq : ‖η t • d₀‖ ^ 2 = η t ^ 2 * ‖d₀‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linarith [hadd, hsq]
  have hL_nonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, L i := hs.nonneg
  have hquad : (((n : ℝ)⁻¹ * ∑ i : Fin n, L i) / 2) * ‖(x (t + 1) ω + e₁) - (x t ω + e₀)‖ ^ 2 ≤
      ((∑ i : Fin n, L i) / (n : ℝ)) * stepZT f ρ u α ξ η x t ω := by
    calc (((n : ℝ)⁻¹ * ∑ i : Fin n, L i) / 2) * ‖(x (t + 1) ω + e₁) - (x t ω + e₀)‖ ^ 2
        ≤ (((n : ℝ)⁻¹ * ∑ i : Fin n, L i) / 2) * (2 * stepZT f ρ u α ξ η x t ω) :=
          mul_le_mul_of_nonneg_left hnorm_sq (div_nonneg hL_nonneg zero_le_two)
      _ = ((∑ i : Fin n, L i) / (n : ℝ)) * stepZT f ρ u α ξ η x t ω := by ring
  rw [hinner] at hdesc
  linarith

end PropB1

private def uniformOnFin2 : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))

private instance instIsProbUniformFin2 : IsProbabilityMeasure uniformOnFin2 := by
  dsimp [uniformOnFin2]
  infer_instance

section Counterexample

private def ceScalar (r : ℝ) : ℝ := (1 + r ^ 2)⁻¹

private def ceScalarDeriv (r : ℝ) : ℝ := (-2 * r) / (1 + r ^ 2) ^ 2

private def ceScalarDeriv2 (r : ℝ) : ℝ := (6 * r ^ 2 - 2) / (1 + r ^ 2) ^ 3

private lemma one_add_sq_pos (r : ℝ) : 0 < 1 + r ^ 2 := by positivity

private lemma hasDerivAt_ceScalar (r : ℝ) : HasDerivAt ceScalar (ceScalarDeriv r) r := by
  have hbase : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
  have hinv := hbase.inv (one_add_sq_pos r).ne'
  refine hinv.congr_deriv ?_
  simp only [ceScalarDeriv]
  ring

private lemma hasDerivAt_ceScalarDeriv (r : ℝ) :
    HasDerivAt ceScalarDeriv (ceScalarDeriv2 r) r := by
  have hnum : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) r := by
    simpa using (hasDerivAt_id r).const_mul (-2 : ℝ)
  have hbase : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
  have hden : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) ^ 2)
      ((2 * (1 + r ^ 2) ^ 1) * (2 * r)) r :=
    (hbase.pow 2).congr_deriv (by ring)
  have hdiv := hnum.div hden (pow_ne_zero 2 (one_add_sq_pos r).ne')
  refine hdiv.congr_deriv ?_
  have hpos : 0 < 1 + r ^ 2 := one_add_sq_pos r
  simp only [ceScalarDeriv2]
  field_simp [hpos.ne']
  ring

private lemma abs_ceScalarDeriv2_le_two (r : ℝ) : |ceScalarDeriv2 r| ≤ 2 := by
  have hpos : 0 < (1 + r ^ 2) ^ 3 := pow_pos (one_add_sq_pos r) 3
  rw [ceScalarDeriv2, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_le]
  constructor <;> nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]

private lemma abs_ceScalarDeriv_sub_le (r₁ r₂ : ℝ) :
    |ceScalarDeriv r₁ - ceScalarDeriv r₂| ≤ 2 * |r₁ - r₂| := by
  have hdiff : ∀ x ∈ (univ : Set ℝ), DifferentiableAt ℝ ceScalarDeriv x :=
    fun x _ ↦ (hasDerivAt_ceScalarDeriv x).differentiableAt
  have hbound : ∀ x ∈ (univ : Set ℝ), ‖deriv ceScalarDeriv x‖ ≤ (2 : ℝ) := by
    intro x _
    rw [(hasDerivAt_ceScalarDeriv x).deriv, Real.norm_eq_abs]
    exact abs_ceScalarDeriv2_le_two x
  simpa [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff hbound (mem_univ r₂) (mem_univ r₁)

private lemma contDiff_ceScalar : ContDiff ℝ 2 ceScalar := by
  have hpoly : ContDiff ℝ 2 (fun s : ℝ ↦ 1 + s ^ 2) := contDiff_const.add (contDiff_id.pow 2)
  exact hpoly.inv fun r ↦ (one_add_sq_pos r).ne'

private lemma abs_ceScalarDeriv_le_one (r : ℝ) : |ceScalarDeriv r| ≤ 1 := by
  have hpos : 0 < (1 + r ^ 2) ^ 2 := pow_pos (one_add_sq_pos r) 2
  rw [ceScalarDeriv, abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
  constructor <;> nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]

private def ceE0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)

private lemma ceE0_ne_zero : ceE0 ≠ 0 := by
  intro h
  have h0 : ceE0 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 := congrArg (fun v ↦ v 0) h
  simp [ceE0] at h0

private lemma ceE0_norm : ‖ceE0‖ = 1 := by simp [ceE0]

private lemma inner_ceE0_self : ⟪ceE0, ceE0⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, ceE0_norm, one_pow]

private def ceLoss (_ : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ := ceScalar (x 0)

private def ceL : Fin 2 → ℝ := fun _ ↦ 2

private lemma hasFDerivAt_ceLoss (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (ceLoss i) (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      ((ceScalarDeriv (x 0)) • ceE0)) x := by
  have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0) x :=
    (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0).hasFDerivAt
  have hd : HasFDerivAt (ceLoss i)
      (ceScalarDeriv (x 0) • EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0) x :=
    (hasDerivAt_ceScalar (x 0)).comp_hasFDerivAt x hcoord
  refine hd.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, ceE0, EuclideanSpace.inner_single_left]

private lemma gradient_ceLoss (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (ceLoss i) x = (ceScalarDeriv (x 0)) • ceE0 :=
  (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_ceLoss i x)).gradient

private lemma isSmoothLossFamily_ceLoss : IsSmoothLossFamily ceLoss ceL := by
  refine (isSmoothLossFamily_iff ceLoss ceL).mpr fun i ↦ ?_
  constructor
  · exact contDiff_ceScalar.comp (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0).contDiff
  · refine ⟨by norm_num [ceL], fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [gradient_ceLoss]
      exact (hasFDerivAt_ceLoss i x).congr_fderiv
        (by ext v; simp [InnerProductSpace.toDual_apply_apply])
    · rw [gradient_ceLoss, gradient_ceLoss, ← sub_smul, norm_smul, ceE0_norm, mul_one,
        Real.norm_eq_abs]
      have hcoord : |x 0 - y 0| = ‖x - y‖ := by
        have hsq : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs]
        nlinarith [norm_nonneg (x - y), abs_nonneg (x 0 - y 0), sq_abs (x 0 - y 0)]
      rw [← hcoord]
      simpa [ceL] using abs_ceScalarDeriv_sub_le (x 0) (y 0)

private lemma empiricalLoss_ceLoss (x : EuclideanSpace ℝ (Fin 1)) :
    empiricalLoss ceLoss x = ceScalar (x 0) := by
  simp [empiricalLoss_def, ceLoss]

private lemma gradient_empiricalLoss_ceLoss (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (empiricalLoss ceLoss) x = (ceScalarDeriv (x 0)) • ceE0 := by
  have heq : empiricalLoss ceLoss = ceLoss 0 := funext empiricalLoss_ceLoss
  rw [heq]
  exact gradient_ceLoss 0 x

private def ceEps (r : ℝ) : ℝ :=
  if ceScalarDeriv r ≠ 0 then (if 0 < r then -1 / 2 else 1 / 2) else 0

private def ceSlope (r : ℝ) : ℝ := ceScalarDeriv (r + ceEps r)

private def ceEtaOf (t : ℕ) (r : ℝ) : ℝ :=
  if r - (2 * (t : ℝ) + 20)⁻¹ * ceSlope r = 0 then (2 * (t : ℝ) + 21)⁻¹
  else (2 * (t : ℝ) + 20)⁻¹

private def ceCoord : ℕ → ℝ
  | 0 => 1 / 8
  | t + 1 => ceCoord t - ceEtaOf t (ceCoord t) * ceSlope (ceCoord t)

private def ceEta (t : ℕ) : ℝ := ceEtaOf t (ceCoord t)

private lemma ceScalarDeriv_pos_of_neg {r : ℝ} (hr : r < 0) : 0 < ceScalarDeriv r := by
  rw [ceScalarDeriv]
  exact div_pos (by linarith) (pow_pos (one_add_sq_pos r) 2)

private lemma ceScalarDeriv_neg_of_pos {r : ℝ} (hr : 0 < r) : ceScalarDeriv r < 0 := by
  rw [ceScalarDeriv]
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos (one_add_sq_pos r) 2)

private lemma ceSlope_pos_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    8 / 25 < ceSlope r ∧ ceSlope r < 1 := by
  have hne : ceScalarDeriv r ≠ 0 := (ceScalarDeriv_neg_of_pos hr0).ne
  have heps : ceEps r = -1 / 2 := by simp [ceEps, hne, hr0]
  rw [ceSlope, heps, ceScalarDeriv]
  set v : ℝ := 1 / 2 - r
  have hv0 : 1 / 4 < v := by dsimp [v]; linarith
  have hv1 : v < 1 / 2 := by dsimp [v]; linarith
  have h1 : 1 + v ^ 2 < 5 / 4 := by nlinarith
  have h2 : (1 + v ^ 2) ^ 2 < 25 / 16 := by nlinarith
  have heq : -2 * (r + -1 / 2) = 2 * v := by dsimp [v]; ring
  have hden_eq : (1 + (r + -1 / 2) ^ 2) ^ 2 = (1 + v ^ 2) ^ 2 := by dsimp [v]; ring
  rw [heq, hden_eq]
  have hden_pos : 0 < (1 + v ^ 2) ^ 2 := pow_pos (one_add_sq_pos v) 2
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    nlinarith
  · rw [div_lt_one hden_pos]
    nlinarith [sq_nonneg v, sq_nonneg (v ^ 2)]

private lemma ceSlope_neg_bounds {r : ℝ} (hr0 : -(1 / 4) < r) (hr1 : r < 0) :
    -1 < ceSlope r ∧ ceSlope r < -(8 / 25) := by
  have hne : ceScalarDeriv r ≠ 0 := (ceScalarDeriv_pos_of_neg hr1).ne'
  have heps : ceEps r = 1 / 2 := by simp [ceEps, hne, not_lt.2 hr1.le]
  rw [ceSlope, heps, ceScalarDeriv]
  set v : ℝ := r + 1 / 2
  have hv0 : 1 / 4 < v := by dsimp [v]; linarith
  have hv1 : v < 1 / 2 := by dsimp [v]; linarith
  have h1 : 1 + v ^ 2 < 5 / 4 := by nlinarith
  have h2 : (1 + v ^ 2) ^ 2 < 25 / 16 := by nlinarith
  have hden_pos : 0 < (1 + v ^ 2) ^ 2 := pow_pos (one_add_sq_pos v) 2
  constructor
  · rw [lt_div_iff₀ hden_pos]
    nlinarith [sq_nonneg v, sq_nonneg (v ^ 2)]
  · rw [div_lt_iff₀ hden_pos]
    nlinarith

private lemma ceEtaOf_bounds (t : ℕ) (r : ℝ) :
    (2 * (t : ℝ) + 21)⁻¹ ≤ ceEtaOf t r ∧ ceEtaOf t r ≤ (2 * (t : ℝ) + 20)⁻¹ := by
  have h0 : (0 : ℝ) < 2 * (t : ℝ) + 20 := by positivity
  have hle : (2 * (t : ℝ) + 21)⁻¹ ≤ (2 * (t : ℝ) + 20)⁻¹ := inv_anti₀ h0 (by linarith)
  rw [ceEtaOf]
  split_ifs <;> constructor <;> linarith

private lemma ceCoord_inv (t : ℕ) : |ceCoord t| < 1 / 4 ∧ ceCoord t ≠ 0 := by
  induction t with
  | zero =>
    norm_num [ceCoord]
  | succ t ih =>
    rcases ih with ⟨habs, hne⟩
    obtain ⟨hlo, hhi⟩ := abs_lt.1 habs
    have hη_lo : (2 * (t : ℝ) + 21)⁻¹ ≤ ceEtaOf t (ceCoord t) := (ceEtaOf_bounds t (ceCoord t)).1
    have hη_hi : ceEtaOf t (ceCoord t) ≤ (2 * (t : ℝ) + 20)⁻¹ := (ceEtaOf_bounds t (ceCoord t)).2
    have hη_pos : 0 < ceEtaOf t (ceCoord t) := lt_of_lt_of_le (by positivity) hη_lo
    have hη_le : ceEtaOf t (ceCoord t) ≤ 1 / 20 := by
      refine hη_hi.trans ?_
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) t])
    have hs_nz : ceSlope (ceCoord t) ≠ 0 := by
      rcases lt_or_gt_of_ne hne with hr_neg | hr_pos
      · exact ((ceSlope_neg_bounds hlo hr_neg).2.trans (by norm_num)).ne
      · exact ((ceSlope_pos_bounds hr_pos hhi).1.trans' (by norm_num)).ne'
    have hne_succ : ceCoord (t + 1) ≠ 0 := by
      simp only [ceCoord, ceEtaOf]
      split_ifs with hz
      · intro hzero
        have hdiff_eq : (2 * (t : ℝ) + 20)⁻¹ * ceSlope (ceCoord t) =
            (2 * (t : ℝ) + 21)⁻¹ * ceSlope (ceCoord t) := by linarith
        have hinj := mul_right_cancel₀ hs_nz hdiff_eq
        have hlt : (2 * (t : ℝ) + 21)⁻¹ < (2 * (t : ℝ) + 20)⁻¹ :=
          inv_strictAnti₀ (by positivity) (by linarith)
        linarith
      · exact hz
    have habs_succ : |ceCoord (t + 1)| < 1 / 4 := by
      rw [ceCoord]
      rcases lt_or_gt_of_ne hne with hr_neg | hr_pos
      · obtain ⟨hs1, hs2⟩ := ceSlope_neg_bounds hlo hr_neg
        have hmul1 : -ceEtaOf t (ceCoord t) < ceEtaOf t (ceCoord t) * ceSlope (ceCoord t) := by
          nlinarith
        have hmul2 : ceEtaOf t (ceCoord t) * ceSlope (ceCoord t) < 0 :=
          mul_neg_of_pos_of_neg hη_pos (hs2.trans (by norm_num))
        rw [abs_lt]
        constructor <;> linarith
      · obtain ⟨hs1, hs2⟩ := ceSlope_pos_bounds hr_pos hhi
        have hmul1 : 0 < ceEtaOf t (ceCoord t) * ceSlope (ceCoord t) :=
          mul_pos hη_pos (lt_trans (by norm_num) hs1)
        have hmul2 : ceEtaOf t (ceCoord t) * ceSlope (ceCoord t) < ceEtaOf t (ceCoord t) := by
          nlinarith
        rw [abs_lt]
        constructor <;> linarith
    exact ⟨habs_succ, hne_succ⟩

private lemma ceEta_pos (t : ℕ) : 0 < ceEta t :=
  lt_of_lt_of_le (by positivity) (ceEtaOf_bounds t (ceCoord t)).1

private lemma ceEta_strictAnti (t : ℕ) : ceEta (t + 1) < ceEta t := by
  have h1 : ceEta (t + 1) ≤ (2 * ((t + 1 : ℕ) : ℝ) + 20)⁻¹ :=
    (ceEtaOf_bounds (t + 1) (ceCoord (t + 1))).2
  have h2 : (2 * (t : ℝ) + 21)⁻¹ ≤ ceEta t := (ceEtaOf_bounds t (ceCoord t)).1
  have h3 : (2 * ((t + 1 : ℕ) : ℝ) + 20)⁻¹ < (2 * (t : ℝ) + 21)⁻¹ := by
    apply inv_strictAnti₀ (by positivity)
    push_cast
    linarith
  linarith

private lemma tendsto_ceEta_zero : Tendsto ceEta atTop (𝓝 0) := by
  have hup : Tendsto (fun t : ℕ ↦ (2 * (t : ℝ) + 20)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun t ↦ (ceEta_pos t).le) (fun t ↦ (ceEtaOf_bounds t (ceCoord t)).2)

private lemma not_summable_ceEta : ¬ Summable ceEta := by
  intro hsum
  have hle : ∀ t : ℕ, (1 / 2 : ℝ) * ((t + 11 : ℕ) : ℝ)⁻¹ ≤ ceEta t := by
    intro t
    have hinv : (2 * ((t + 11 : ℕ) : ℝ))⁻¹ ≤ (2 * (t : ℝ) + 21)⁻¹ := by
      apply inv_anti₀ (by positivity)
      push_cast
      linarith
    have heq : (1 / 2 : ℝ) * ((t + 11 : ℕ) : ℝ)⁻¹ = (2 * ((t + 11 : ℕ) : ℝ))⁻¹ := by ring
    rw [heq]
    exact hinv.trans (ceEtaOf_bounds t (ceCoord t)).1
  have hsum_shift : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) * ((t + 11 : ℕ) : ℝ)⁻¹) :=
    hsum.of_nonneg_of_le (fun t ↦ by positivity) hle
  have hsum_inv_shift : Summable (fun t : ℕ ↦ ((t + 11 : ℕ) : ℝ)⁻¹) := by
    simpa [mul_assoc] using hsum_shift.mul_left (2 : ℝ)
  have hsum_inv : Summable (fun t : ℕ ↦ (t : ℝ)⁻¹) :=
    (summable_nat_add_iff 11).1 hsum_inv_shift
  exact Real.not_summable_natCast_inv hsum_inv

private def ceU : EuclideanSpace ℝ (Fin 1) := 0

private def ceX0 : EuclideanSpace ℝ (Fin 1) := (1 / 8 : ℝ) • ceE0

private abbrev ceB : ℕ → ℕ := fun _ ↦ 1

private def ceZeta : (ℕ → Fin 2) → Fin 2 := fun ω ↦ ω 0

private def ceXi : (t : ℕ) → (ℕ → Fin 2) → Fin (ceB t) → Fin 2 := fun t ω _ ↦ ω t

private def ceP : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ ↦ uniformOnFin2)

private instance instIsProbCeP : IsProbabilityMeasure ceP := by
  dsimp [ceP]
  infer_instance

private lemma ce_miniBatchLoss (idx : Fin 1 → Fin 2) :
    miniBatchLoss ceLoss idx = ceLoss 0 := by
  ext x
  simp [miniBatchLoss_def, ceLoss]

private lemma ce_miniBatchGrad (idx : Fin 1 → Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    miniBatchGrad ceLoss idx x = (ceScalarDeriv (x 0)) • ceE0 := by
  simp [miniBatchGrad_def, gradient_ceLoss]

private lemma ce_hatEpsilon_smul (r : ℝ) (hr : r ≠ 0) :
    hatEpsilon ((ceScalarDeriv r) • ceE0) (1 / 2) ceU = (ceEps r) • ceE0 := by
  have hd_ne : ceScalarDeriv r ≠ 0 := by
    rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
    · exact (ceScalarDeriv_pos_of_neg hr_neg).ne'
    · exact (ceScalarDeriv_neg_of_pos hr_pos).ne
  have hg_ne : (ceScalarDeriv r) • ceE0 ≠ 0 := smul_ne_zero hd_ne ceE0_ne_zero
  rw [hatEpsilon_of_ne_zero hg_ne, norm_smul, ceE0_norm, mul_one, Real.norm_eq_abs, smul_smul]
  congr 1
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · have hd_pos : 0 < ceScalarDeriv r := ceScalarDeriv_pos_of_neg hr_neg
    rw [abs_of_pos hd_pos, ceEps, ite_eq_left_iff.2 (fun h ↦ absurd hd_ne h),
      ite_eq_right_iff.2 (fun h ↦ absurd h (not_lt.2 hr_neg.le))]
    field_simp [hd_pos.ne']
  · have hd_neg : ceScalarDeriv r < 0 := ceScalarDeriv_neg_of_pos hr_pos
    rw [abs_of_neg hd_neg, ceEps, ite_eq_left_iff.2 (fun h ↦ absurd hd_ne h),
      ite_eq_left_iff.2 (fun h ↦ absurd hr_pos h)]
    field_simp [hd_neg.ne]

private lemma ce_orthGrad_smul (a b : ℝ) (hb : b ≠ 0) :
    orthGrad (a • ceE0) (b • ceE0) = 0 := by
  have hne : b • ceE0 ≠ 0 := smul_ne_zero hb ceE0_ne_zero
  simp only [orthGrad_def, projGrad_def, hne, ↓reduceIte]
  rw [real_inner_smul_left, real_inner_smul_right, inner_ceE0_self, mul_one,
    norm_smul, ceE0_norm, mul_one, Real.norm_eq_abs, sq_abs, smul_smul]
  have hcoeff : a * b / b ^ 2 * b = a := by field_simp [hb]
  rw [hcoeff, sub_self]

private lemma ce_iterate_eq (α : ℝ) (t : ℕ) (ω : ℕ → Fin 2) :
    gsamIterate ceLoss (1 / 2) ceU ceX0 ceB ceXi ceEta α t ω = (ceCoord t) • ceE0 := by
  induction t with
  | zero =>
    simp [gsamIterate_zero, ceX0, ceCoord]
  | succ t ih =>
    rw [gsamIterate_succ, ih, gsamDirection_def]
    have hcoord_ne : ceCoord t ≠ 0 := (ceCoord_inv t).2
    have hcoord_abs : |ceCoord t| < 1 / 4 := (ceCoord_inv t).1
    have hmbg : miniBatchGrad ceLoss (ceXi t ω) ((ceCoord t) • ceE0) =
        (ceScalarDeriv (ceCoord t)) • ceE0 := by
      rw [ce_miniBatchGrad]
      simp [ceE0]
    have hmbl : miniBatchLoss ceLoss (ceXi t ω) = ceLoss 0 := ce_miniBatchLoss _
    have hgrad_mbl : gradient (miniBatchLoss ceLoss (ceXi t ω)) ((ceCoord t) • ceE0) =
        (ceScalarDeriv (ceCoord t)) • ceE0 := by
      rw [hmbl, gradient_ceLoss]
      simp [ceE0]
    have hsam : approxSamGrad (miniBatchLoss ceLoss (ceXi t ω)) (1 / 2) ceU
        ((ceCoord t) • ceE0) = (ceSlope (ceCoord t)) • ceE0 := by
      rw [approxSamGrad_def, hgrad_mbl, ce_hatEpsilon_smul (ceCoord t) hcoord_ne, hmbl,
        gradient_ceLoss, ← add_smul]
      simp [ceE0, ceSlope]
    have hs_nz : ceSlope (ceCoord t) ≠ 0 := by
      obtain ⟨hlo, hhi⟩ := abs_lt.1 hcoord_abs
      rcases lt_or_gt_of_ne hcoord_ne with hr_neg | hr_pos
      · exact ((ceSlope_neg_bounds hlo hr_neg).2.trans (by norm_num)).ne
      · exact ((ceSlope_pos_bounds hr_pos hhi).1.trans' (by norm_num)).ne'
    have horth : orthGrad (miniBatchGrad ceLoss (ceXi t ω) ((ceCoord t) • ceE0))
        (approxSamGrad (miniBatchLoss ceLoss (ceXi t ω)) (1 / 2) ceU ((ceCoord t) • ceE0)) =
        0 := by
      rw [hmbg, hsam]
      exact ce_orthGrad_smul (ceScalarDeriv (ceCoord t)) (ceSlope (ceCoord t)) hs_nz
    rw [horth, hsam, smul_zero, sub_zero, smul_neg, smul_smul, ← sub_eq_add_neg, ← sub_smul]
    rfl

private lemma ceCoord_sign_crossings :
    ∀ N : ℕ, ∃ t ≥ N, ceCoord t * ceCoord (t + 1) < 0 := by
  intro N
  by_contra hno
  push Not at hno
  have hsame : ∀ k : ℕ, 0 < ceCoord N * ceCoord (N + k) := by
    intro k
    induction k with
    | zero =>
      simpa using mul_self_pos.2 (ceCoord_inv N).2
    | succ k ih =>
      have hnonneg : 0 ≤ ceCoord (N + k) * ceCoord (N + k + 1) :=
        hno (N + k) (Nat.le_add_right _ _)
      have hpos_step : 0 < ceCoord (N + k) * ceCoord (N + k + 1) :=
        lt_of_le_of_ne hnonneg (Ne.symm (mul_ne_zero (ceCoord_inv (N + k)).2
          (ceCoord_inv (N + k + 1)).2))
      have hprod : 0 < (ceCoord N * ceCoord (N + k)) * (ceCoord (N + k) * ceCoord (N + k + 1)) :=
        mul_pos ih hpos_step
      have hsq : 0 < ceCoord (N + k) ^ 2 := sq_pos_of_ne_zero (ceCoord_inv (N + k)).2
      have heq : (ceCoord N * ceCoord (N + k)) * (ceCoord (N + k) * ceCoord (N + k + 1)) =
          (ceCoord N * ceCoord (N + (k + 1))) * ceCoord (N + k) ^ 2 := by
        rw [Nat.add_assoc N k 1]
        ring
      rw [heq] at hprod
      exact pos_of_mul_pos_left hprod hsq.le
  have hsum_bound : ∀ k : ℕ,
      (8 / 25 : ℝ) * ∑ j ∈ Finset.range k, ceEta (N + j) ≤ 1 / 2 := by
    rcases lt_or_gt_of_ne (ceCoord_inv N).2 with hN_neg | hN_pos
    · have hall_neg : ∀ k : ℕ, ceCoord (N + k) < 0 := fun k ↦ by
        have hk := hsame k
        nlinarith
      have hstep : ∀ k : ℕ,
          ceCoord (N + k) + (8 / 25 : ℝ) * ceEta (N + k) ≤ ceCoord (N + k + 1) := by
        intro k
        have hlo : -(1 / 4) < ceCoord (N + k) := (abs_lt.1 (ceCoord_inv (N + k)).1).1
        have hs := (ceSlope_neg_bounds hlo (hall_neg k)).2
        have hη := (ceEta_pos (N + k)).le
        have hdef : ceCoord (N + k + 1) =
            ceCoord (N + k) - ceEta (N + k) * ceSlope (ceCoord (N + k)) := rfl
        nlinarith
      intro k
      have hind : ceCoord N + (8 / 25 : ℝ) * ∑ j ∈ Finset.range k, ceEta (N + j) ≤
          ceCoord (N + k) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, ← add_assoc]
          have hsk := hstep k
          rw [Nat.add_assoc N k 1] at hsk
          linarith
      have hlo_N : -(1 / 4) < ceCoord N := (abs_lt.1 (ceCoord_inv N).1).1
      linarith [hall_neg k]
    · have hall_pos : ∀ k : ℕ, 0 < ceCoord (N + k) := fun k ↦ by
        have hk := hsame k
        nlinarith
      have hstep : ∀ k : ℕ,
          ceCoord (N + k + 1) ≤ ceCoord (N + k) - (8 / 25 : ℝ) * ceEta (N + k) := by
        intro k
        have hhi : ceCoord (N + k) < 1 / 4 := (abs_lt.1 (ceCoord_inv (N + k)).1).2
        have hs := (ceSlope_pos_bounds (hall_pos k) hhi).1
        have hη := (ceEta_pos (N + k)).le
        have hdef : ceCoord (N + k + 1) =
            ceCoord (N + k) - ceEta (N + k) * ceSlope (ceCoord (N + k)) := rfl
        nlinarith
      intro k
      have hind : ceCoord (N + k) + (8 / 25 : ℝ) * ∑ j ∈ Finset.range k, ceEta (N + j) ≤
          ceCoord N := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, ← add_assoc]
          have hsk := hstep k
          rw [Nat.add_assoc N k 1] at hsk
          linarith
      have hhi_N : ceCoord N < 1 / 4 := (abs_lt.1 (ceCoord_inv N).1).2
      linarith [hall_pos k]
  have hbound : ∀ k : ℕ, ∑ j ∈ Finset.range k, ceEta (N + j) ≤ 25 / 16 := fun k ↦ by
    linarith [hsum_bound k]
  have hsum_tail : Summable (fun j ↦ ceEta (j + N)) := by
    simpa [add_comm N] using summable_of_sum_range_le (fun j ↦ (ceEta_pos (N + j)).le) hbound
  exact not_summable_ceEta ((summable_nat_add_iff N).1 hsum_tail)

private lemma ce_wor_assumption :
    IsWithoutReplacementAssumption ceP ceLoss ceL 0 ceZeta ceB ceXi := by
  have hindep_eval : iIndepFun (fun (t : ℕ) (ω : ℕ → Fin 2) ↦ ω t) ceP := by
    simpa [ceP] using
      (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformOnFin2)
        (X := fun _ x ↦ x) (fun _ ↦ measurable_id))
  have hindep_xi : iIndepFun (fun t ω ↦ ceXi t ω) ceP := by
    have hcomp := hindep_eval.comp (fun t (k : Fin 2) (_ : Fin (ceB t)) ↦ k)
      (fun t ↦ Measurable.of_eval fun _ ↦ measurable_id)
    rw [show (fun t ω ↦ ceXi t ω) = (fun t ω _ ↦ ω t) by ext t ω i; rfl]
    simpa [Function.comp_def] using hcomp
  refine (isWithoutReplacementAssumption_iff ceP ceLoss ceL 0 ceZeta ceB ceXi).mpr
    ⟨by norm_num, isSmoothLossFamily_ceLoss, le_rfl, measurable_pi_apply 0, ?_, ?_,
      fun _ ↦ by norm_num, fun t _ ↦ measurable_pi_apply t, hindep_xi,
      fun _ _ ↦ Function.injective_of_subsingleton _, ?_, fun t ↦ ?_⟩
  · intro x
    have heq : (fun ω : ℕ → Fin 2 ↦ gradient (ceLoss (ceZeta ω)) x) =
        fun _ ↦ gradient (empiricalLoss ceLoss) x := by
      ext ω
      rw [gradient_ceLoss, gradient_empiricalLoss_ceLoss]
    rw [heq, integral_const, probReal_univ, one_smul]
  · intro x
    have heq : (fun ω : ℕ → Fin 2 ↦
        ‖gradient (ceLoss (ceZeta ω)) x - gradient (empiricalLoss ceLoss) x‖ ^ 2) =
        fun _ ↦ (0 : ℝ) := by
      ext ω
      rw [gradient_ceLoss, gradient_empiricalLoss_ceLoss, sub_self, norm_zero, zero_pow two_ne_zero]
    rw [heq, integral_zero]
    norm_num
  · dsimp [ceZeta, ceP]
    exact Measure.infinitePi_map_eval _ 0
  · have hcomp : ceXi t = (fun a : Fin 2 ↦ fun _ : Fin 1 ↦ a) ∘ fun ω : ℕ → Fin 2 ↦ ω t := rfl
    have hm1 : Measurable (fun a : Fin 2 ↦ fun _ : Fin 1 ↦ a) :=
      Measurable.of_eval fun _ ↦ measurable_id
    dsimp [ceB]
    rw [hcomp, ← Measure.map_map hm1 (measurable_pi_apply t)]
    dsimp [ceP]
    rw [Measure.infinitePi_map_eval]
    exact uniformOn_fin2_map_unique

private lemma ce_grad_bounds (α : ℝ) :
    let x := gsamIterate ceLoss (1 / 2) ceU ceX0 ceB ceXi ceEta α
    (∀ t ω, ‖gradient (empiricalLoss ceLoss)
        (x t ω + hatEpsilon (miniBatchGrad ceLoss (ceXi t ω) (x t ω)) (1 / 2) ceU)‖ ≤ 1) ∧
    (∀ t ω, ‖approxSamGrad (miniBatchLoss ceLoss (ceXi t ω)) (1 / 2) ceU (x t ω)‖ ≤ 1) ∧
    (∀ t ω, ‖approxSamGrad (empiricalLoss ceLoss) (1 / 2) ceU (x t ω)‖ ≤ 1) ∧
    (∀ t ω, ‖orthGrad (miniBatchGrad ceLoss (ceXi t ω) (x t ω))
        (approxSamGrad (miniBatchLoss ceLoss (ceXi t ω)) (1 / 2) ceU (x t ω))‖ ≤ 1) := by
  intro x
  have hnorm_grad : ∀ (i : Fin 2) (z : EuclideanSpace ℝ (Fin 1)),
      ‖gradient (ceLoss i) z‖ ≤ 1 := fun i z ↦ by
    rw [gradient_ceLoss, norm_smul, ceE0_norm, mul_one, Real.norm_eq_abs]
    exact abs_ceScalarDeriv_le_one (z 0)
  have hnorm_emp : ∀ z : EuclideanSpace ℝ (Fin 1),
      ‖gradient (empiricalLoss ceLoss) z‖ ≤ 1 := fun z ↦ by
    rw [gradient_empiricalLoss_ceLoss, norm_smul, ceE0_norm, mul_one, Real.norm_eq_abs]
    exact abs_ceScalarDeriv_le_one (z 0)
  refine ⟨fun t ω ↦ hnorm_emp _, fun t ω ↦ ?_, fun t ω ↦ ?_, fun t ω ↦ ?_⟩
  · rw [approxSamGrad_def, ce_miniBatchLoss]
    exact hnorm_grad 0 _
  · rw [approxSamGrad_def]
    exact hnorm_emp _
  · have hx : x t ω = (ceCoord t) • ceE0 := ce_iterate_eq α t ω
    have hmbg : miniBatchGrad ceLoss (ceXi t ω) (x t ω) =
        (ceScalarDeriv (ceCoord t)) • ceE0 := by
      rw [hx, ce_miniBatchGrad]
      simp [ceE0]
    have hgrad_mbl : gradient (miniBatchLoss ceLoss (ceXi t ω)) (x t ω) =
        (ceScalarDeriv (ceCoord t)) • ceE0 := by
      rw [ce_miniBatchLoss, gradient_ceLoss, hx]
      simp [ceE0]
    have hsam : approxSamGrad (miniBatchLoss ceLoss (ceXi t ω)) (1 / 2) ceU (x t ω) =
        (ceSlope (ceCoord t)) • ceE0 := by
      rw [approxSamGrad_def, hgrad_mbl, ce_hatEpsilon_smul (ceCoord t) (ceCoord_inv t).2,
        ce_miniBatchLoss, gradient_ceLoss, hx, ← add_smul]
      simp [ceE0, ceSlope]
    have hs_nz : ceSlope (ceCoord t) ≠ 0 := by
      obtain ⟨hlo, hhi⟩ := abs_lt.1 (ceCoord_inv t).1
      rcases lt_or_gt_of_ne (ceCoord_inv t).2 with hr_neg | hr_pos
      · exact ((ceSlope_neg_bounds hlo hr_neg).2.trans (by norm_num)).ne
      · exact ((ceSlope_pos_bounds hr_pos hhi).1.trans' (by norm_num)).ne'
    rw [hmbg, hsam, ce_orthGrad_smul _ _ hs_nz, norm_zero]
    norm_num

private lemma ce_step_const_values (α : ℝ) (t : ℕ) (ω : ℕ → Fin 2) :
    let x := gsamIterate ceLoss (1 / 2) ceU ceX0 ceB ceXi ceEta α
    stepYT ceLoss (1 / 2) ceU ceXi x t ω =
      stepYT ceLoss (1 / 2) ceU ceXi x t (fun _ ↦ 0) ∧
    stepZT ceLoss (1 / 2) ceU α ceXi ceEta x t ω =
      stepZT ceLoss (1 / 2) ceU α ceXi ceEta x t (fun _ ↦ 0) := by
  intro x
  have hxt : ∀ ω', x t ω' = (ceCoord t) • ceE0 := ce_iterate_eq α t
  have hxt1 : ∀ ω', x (t + 1) ω' = (ceCoord (t + 1)) • ceE0 := ce_iterate_eq α (t + 1)
  have hmbg : ∀ s ω' z, miniBatchGrad ceLoss (ceXi s ω') z = (ceScalarDeriv (z 0)) • ceE0 :=
    fun s ω' z ↦ ce_miniBatchGrad _ z
  have hmbl : ∀ s ω', miniBatchLoss ceLoss (ceXi s ω') = ceLoss 0 :=
    fun s ω' ↦ ce_miniBatchLoss _
  refine ⟨?_, ?_⟩
  · simp only [stepYT_def, hxt, hxt1, hmbg]
  · simp only [stepZT_def, gsamDirection_def, approxSamGrad_def, hxt, hxt1, hmbg, hmbl]

private lemma ce_step_lower_at_crossing (α : ℝ) {t : ℕ}
    (hcross : ceCoord t * ceCoord (t + 1) < 0) (ω : ℕ → Fin 2) :
    let x := gsamIterate ceLoss (1 / 2) ceU ceX0 ceB ceXi ceEta α
    8 / 25 < stepYT ceLoss (1 / 2) ceU ceXi x t ω ∧
      1 ≤ stepZT ceLoss (1 / 2) ceU α ceXi ceEta x t ω := by
  intro x
  have hxt : x t ω = (ceCoord t) • ceE0 := ce_iterate_eq α t ω
  have hxt1 : x (t + 1) ω = (ceCoord (t + 1)) • ceE0 := ce_iterate_eq α (t + 1) ω
  have hmbg0 : miniBatchGrad ceLoss (ceXi t ω) (x t ω) =
      (ceScalarDeriv (ceCoord t)) • ceE0 := by
    rw [hxt, ce_miniBatchGrad]
    simp [ceE0]
  have hmbg1 : miniBatchGrad ceLoss (ceXi (t + 1) ω) (x (t + 1) ω) =
      (ceScalarDeriv (ceCoord (t + 1))) • ceE0 := by
    rw [hxt1, ce_miniBatchGrad]
    simp [ceE0]
  have heps0 : hatEpsilon (miniBatchGrad ceLoss (ceXi t ω) (x t ω)) (1 / 2) ceU =
      (ceEps (ceCoord t)) • ceE0 := by
    rw [hmbg0]
    exact ce_hatEpsilon_smul (ceCoord t) (ceCoord_inv t).2
  have heps1 : hatEpsilon (miniBatchGrad ceLoss (ceXi (t + 1) ω) (x (t + 1) ω)) (1 / 2) ceU =
      (ceEps (ceCoord (t + 1))) • ceE0 := by
    rw [hmbg1]
    exact ce_hatEpsilon_smul (ceCoord (t + 1)) (ceCoord_inv (t + 1)).2
  have hgrad : gradient (empiricalLoss ceLoss)
      (x t ω + hatEpsilon (miniBatchGrad ceLoss (ceXi t ω) (x t ω)) (1 / 2) ceU) =
      (ceSlope (ceCoord t)) • ceE0 := by
    rw [heps0, hxt, gradient_empiricalLoss_ceLoss]
    simp [ceE0, ceSlope]
  have hde : hatEpsilon (miniBatchGrad ceLoss (ceXi (t + 1) ω) (x (t + 1) ω)) (1 / 2) ceU -
      hatEpsilon (miniBatchGrad ceLoss (ceXi t ω) (x t ω)) (1 / 2) ceU =
      (ceEps (ceCoord (t + 1)) - ceEps (ceCoord t)) • ceE0 := by
    rw [heps1, heps0, sub_smul]
  have hyt : stepYT ceLoss (1 / 2) ceU ceXi x t ω =
      ceSlope (ceCoord t) * (ceEps (ceCoord (t + 1)) - ceEps (ceCoord t)) := by
    rw [stepYT_def, hgrad, hde, real_inner_smul_left, real_inner_smul_right, inner_ceE0_self]
    ring
  have hzt : (ceEps (ceCoord (t + 1)) - ceEps (ceCoord t)) ^ 2 ≤
      stepZT ceLoss (1 / 2) ceU α ceXi ceEta x t ω := by
    rw [stepZT_def, hde, norm_smul, ceE0_norm, mul_one, Real.norm_eq_abs, sq_abs]
    linarith [mul_nonneg (sq_nonneg (ceEta t))
      (sq_nonneg ‖gsamDirection ceLoss (1 / 2) ceU α (ceXi t ω) (x t ω)‖)]
  obtain ⟨hlo0, hhi0⟩ := abs_lt.1 (ceCoord_inv t).1
  rcases mul_neg_iff.1 hcross with ⟨hpos0, hneg1⟩ | ⟨hneg0, hpos1⟩
  · have hd0 : ceScalarDeriv (ceCoord t) ≠ 0 := (ceScalarDeriv_neg_of_pos hpos0).ne
    have hd1 : ceScalarDeriv (ceCoord (t + 1)) ≠ 0 := (ceScalarDeriv_pos_of_neg hneg1).ne'
    have he0 : ceEps (ceCoord t) = -1 / 2 := by simp [ceEps, hd0, hpos0]
    have he1 : ceEps (ceCoord (t + 1)) = 1 / 2 := by simp [ceEps, hd1, not_lt.2 hneg1.le]
    have hdiff_e : ceEps (ceCoord (t + 1)) - ceEps (ceCoord t) = 1 := by rw [he1, he0]; norm_num
    rw [hyt, hdiff_e, mul_one]
    rw [hdiff_e, one_pow] at hzt
    exact ⟨(ceSlope_pos_bounds hpos0 hhi0).1, hzt⟩
  · have hd0 : ceScalarDeriv (ceCoord t) ≠ 0 := (ceScalarDeriv_pos_of_neg hneg0).ne'
    have hd1 : ceScalarDeriv (ceCoord (t + 1)) ≠ 0 := (ceScalarDeriv_neg_of_pos hpos1).ne
    have he0 : ceEps (ceCoord t) = 1 / 2 := by simp [ceEps, hd0, not_lt.2 hneg0.le]
    have he1 : ceEps (ceCoord (t + 1)) = -1 / 2 := by simp [ceEps, hd1, hpos1]
    have hdiff_e : ceEps (ceCoord (t + 1)) - ceEps (ceCoord t) = -1 := by rw [he1, he0]; norm_num
    rw [hyt, hdiff_e]
    rw [hdiff_e] at hzt
    norm_num at hzt
    have hs := (ceSlope_neg_bounds hlo0 hneg0).2
    exact ⟨by linarith, hzt⟩

/-- Counterexample witness satisfying all standing smoothness, sampling, decaying step-size, and
uniform gradient-bound hypotheses while refuting the claimed `𝔼[Y_t]` expectation bound for
every `α : ℝ` and every constant `C ≥ 0`. -/
theorem prop_yt_counterexample :
    ∃ (n d : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin n → ℝ) (σ : ℝ)
      (ζ : Ω → Fin n) (b : ℕ → ℕ) (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n)
      (ρ : ℝ) (u x₀ : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (G Gperp : ℝ),
      0 < n ∧ 0 < d ∧ IsProbabilityMeasure P ∧
      IsWithoutReplacementAssumption P f L σ ζ b ξ ∧
      (∀ i, 0 < L i) ∧
      (∀ i x, 0 ≤ f i x) ∧
      0 < ρ ∧ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∧
      (∀ t, 0 < η t) ∧ (∀ t, η (t + 1) < η t) ∧ Tendsto η atTop (𝓝 0) ∧
      (∀ t, 0 < b t ∧ b t < n) ∧ (∀ t, b t ≤ b (t + 1)) ∧
      0 < G ∧ 0 < Gperp ∧ Gperp ≤ G ∧
      ∀ α : ℝ,
        (let x := gsamIterate f ρ u x₀ b ξ η α
        (∀ t ω, ‖gradient (empiricalLoss f)
            (x t ω + hatEpsilon (miniBatchGrad f (ξ t ω) (x t ω)) ρ u)‖ ≤ G) ∧
        (∀ t ω, ‖approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u (x t ω)‖ ≤ G) ∧
        (∀ t ω, ‖approxSamGrad (empiricalLoss f) ρ u (x t ω)‖ ≤ G) ∧
        (∀ t ω, ‖orthGrad (miniBatchGrad f (ξ t ω) (x t ω))
            (approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u (x t ω))‖ ≤ Gperp)) ∧
        ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ,
          ∫ ω, stepYT f ρ u ξ (gsamIterate f ρ u x₀ b ξ η α) t ω ∂P ≤
            ρ * C * G * (η t * (|α| + 1) * G / (n : ℝ) * ∑ i : Fin n, L i +
              2 * σ / Real.sqrt (b t : ℝ)) := by
  refine ⟨2, 1, ℕ → Fin 2, inferInstance, ceP, ceLoss, ceL, 0, ceZeta, ceB, ceXi, 1 / 2, ceU,
    ceX0, ceEta, 1, 1, by norm_num, by norm_num, instIsProbCeP, ce_wor_assumption,
    fun _ ↦ by norm_num [ceL], fun _ _ ↦ by dsimp [ceLoss, ceScalar]; positivity,
    by norm_num, ?_, ceEta_pos, ceEta_strictAnti, tendsto_ceEta_zero,
    fun _ ↦ by norm_num [ceB], fun _ ↦ le_rfl, one_pos, one_pos, le_rfl,
    fun α ↦ ⟨ce_grad_bounds α, ?_⟩⟩
  · simp [ceU]
  · rintro ⟨C, _, hbound⟩
    let M : ℝ := max 1 C * (|α| + 1)
    have hM_pos : 0 < M := mul_pos (lt_of_lt_of_le one_pos (le_max_left 1 C)) (by positivity)
    have hlim : Tendsto (fun t : ℕ ↦ M * ceEta t) atTop (𝓝 0) := by
      simpa using tendsto_ceEta_zero.const_mul M
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim (8 / 25) (by norm_num)
    obtain ⟨t, htN, hcross⟩ := ceCoord_sign_crossings N
    have hstep := (ce_step_lower_at_crossing α hcross (fun _ ↦ 0)).1
    have hle := hbound t
    have hint : ∫ ω, stepYT ceLoss (1 / 2) ceU ceXi
        (gsamIterate ceLoss (1 / 2) ceU ceX0 ceB ceXi ceEta α) t ω ∂ceP =
        stepYT ceLoss (1 / 2) ceU ceXi
        (gsamIterate ceLoss (1 / 2) ceU ceX0 ceB ceXi ceEta α) t (fun _ ↦ 0) := by
      have hfun : (fun ω : ℕ → Fin 2 ↦ stepYT ceLoss (1 / 2) ceU ceXi
          (gsamIterate ceLoss (1 / 2) ceU ceX0 ceB ceXi ceEta α) t ω) =
          fun _ ↦ stepYT ceLoss (1 / 2) ceU ceXi
            (gsamIterate ceLoss (1 / 2) ceU ceX0 ceB ceXi ceEta α) t (fun _ ↦ 0) :=
        funext fun ω ↦ (ce_step_const_values α t ω).1
      rw [hfun, integral_const, probReal_univ, one_smul]
    have hrhs : (1 / 2 : ℝ) * C * 1 *
        (ceEta t * (|α| + 1) * 1 / ((2 : ℕ) : ℝ) * ∑ i : Fin 2, ceL i +
          2 * 0 / Real.sqrt (ceB t : ℝ)) = C * (|α| + 1) * ceEta t := by
      simp [ceL]
      ring
    rw [hint, hrhs] at hle
    have hC_le : C * (|α| + 1) * ceEta t ≤ M * ceEta t := by
      have h1 : C * (|α| + 1) ≤ M :=
        mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity)
      exact mul_le_mul_of_nonneg_right h1 (ceEta_pos t).le
    have hsmall : M * ceEta t < 8 / 25 := by
      have hd := hN t htN
      rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hM_pos (ceEta_pos t))] at hd
      exact hd
    linarith

/-- Disproof of the claimed universal `𝔼[Y_t]` expectation bound even when the
without-replacement sampling assumption, strict learning-rate decay, `0 < b_t < n`, and uniform
gradient bounds hold. -/
theorem prop_yt_disproof :
    ¬ ∀ (n d : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin n → ℝ) (σ : ℝ)
      (ζ : Ω → Fin n) (b : ℕ → ℕ) (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n)
      (ρ : ℝ) (u x₀ : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (α G Gperp : ℝ),
      0 < n → 0 < d →
      IsWithoutReplacementAssumption P f L σ ζ b ξ →
      (∀ i, 0 < L i) →
      0 < ρ → u ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ →
      (∀ t, 0 < η t) → (∀ t, η (t + 1) < η t) → Tendsto η atTop (𝓝 0) →
      (∀ t, 0 < b t ∧ b t < n) → (∀ t, b t ≤ b (t + 1)) →
      0 < G → 0 < Gperp → Gperp ≤ G →
      (let x := gsamIterate f ρ u x₀ b ξ η α
      (∀ t ω, ‖gradient (empiricalLoss f)
          (x t ω + hatEpsilon (miniBatchGrad f (ξ t ω) (x t ω)) ρ u)‖ ≤ G) ∧
      (∀ t ω, ‖approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u (x t ω)‖ ≤ G) ∧
      (∀ t ω, ‖approxSamGrad (empiricalLoss f) ρ u (x t ω)‖ ≤ G) ∧
      (∀ t ω, ‖orthGrad (miniBatchGrad f (ξ t ω) (x t ω))
          (approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u (x t ω))‖ ≤ Gperp)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ,
        ∫ ω, stepYT f ρ u ξ (gsamIterate f ρ u x₀ b ξ η α) t ω ∂P ≤
          ρ * C * G * (η t * (|α| + 1) * G / (n : ℝ) * ∑ i : Fin n, L i +
            2 * σ / Real.sqrt (b t : ℝ)) := by
  intro hall
  obtain ⟨n, d, Ω, mΩ, P, f, L, σ, ζ, b, ξ, ρ, u, x₀, η, G, Gperp,
    hn, hd, hP, hwor, hL, _, hρ, hu, hη0, hηdec, hηlim, hb, hbinc, hG, hGp, hGpG, hα⟩ :=
    prop_yt_counterexample
  obtain ⟨⟨h1, h2, h3, h4⟩, hneg⟩ := hα (1 : ℝ)
  exact hneg (hall n d Ω P f L σ ζ b ξ ρ u x₀ η 1 G Gperp
    hn hd hwor hL hρ hu hη0 hηdec hηlim hb hbinc hG hGp hGpG ⟨h1, h2, h3, h4⟩)

/-- Counterexample witness satisfying all standing smoothness, sampling, decaying step-size, and
uniform gradient-bound hypotheses while refuting the claimed `𝔼[Z_t]` expectation bound for
every `α : ℝ` and every constant `C ≥ 0`. -/
theorem prop_zt_counterexample :
    ∃ (n d : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin n → ℝ) (σ : ℝ)
      (ζ : Ω → Fin n) (b : ℕ → ℕ) (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n)
      (ρ : ℝ) (u x₀ : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (G Gperp : ℝ),
      0 < n ∧ 0 < d ∧ IsProbabilityMeasure P ∧
      IsWithoutReplacementAssumption P f L σ ζ b ξ ∧
      (∀ i, 0 < L i) ∧
      (∀ i x, 0 ≤ f i x) ∧
      0 < ρ ∧ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∧
      (∀ t, 0 < η t) ∧ (∀ t, η (t + 1) < η t) ∧ Tendsto η atTop (𝓝 0) ∧
      (∀ t, 0 < b t ∧ b t < n) ∧ (∀ t, b t ≤ b (t + 1)) ∧
      0 < G ∧ 0 < Gperp ∧ Gperp ≤ G ∧
      ∀ α : ℝ,
        (let x := gsamIterate f ρ u x₀ b ξ η α
        (∀ t ω, ‖gradient (empiricalLoss f)
            (x t ω + hatEpsilon (miniBatchGrad f (ξ t ω) (x t ω)) ρ u)‖ ≤ G) ∧
        (∀ t ω, ‖approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u (x t ω)‖ ≤ G) ∧
        (∀ t ω, ‖approxSamGrad (empiricalLoss f) ρ u (x t ω)‖ ≤ G) ∧
        (∀ t ω, ‖orthGrad (miniBatchGrad f (ξ t ω) (x t ω))
            (approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u (x t ω))‖ ≤ Gperp)) ∧
        ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ,
          ∫ ω, stepZT f ρ u α ξ η (gsamIterate f ρ u x₀ b ξ η α) t ω ∂P ≤
            η t ^ 2 * (|α| + 1) ^ 2 * G ^ 2 *
              (1 + 4 * ρ ^ 2 * C ^ 2 / (n : ℝ) ^ 2 * (∑ i : Fin n, L i) ^ 2) +
              6 * ρ ^ 2 * C ^ 2 * σ ^ 2 / (b t : ℝ) := by
  refine ⟨2, 1, ℕ → Fin 2, inferInstance, ceP, ceLoss, ceL, 0, ceZeta, ceB, ceXi, 1 / 2, ceU,
    ceX0, ceEta, 1, 1, by norm_num, by norm_num, instIsProbCeP, ce_wor_assumption,
    fun _ ↦ by norm_num [ceL], fun _ _ ↦ by dsimp [ceLoss, ceScalar]; positivity,
    by norm_num, ?_, ceEta_pos, ceEta_strictAnti, tendsto_ceEta_zero,
    fun _ ↦ by norm_num [ceB], fun _ ↦ le_rfl, one_pos, one_pos, le_rfl,
    fun α ↦ ⟨ce_grad_bounds α, ?_⟩⟩
  · simp [ceU]
  · rintro ⟨C, _, hbound⟩
    let M : ℝ := (|α| + 1) ^ 2 * (1 + 4 * C ^ 2)
    have hM_pos : 0 < M := mul_pos (by positivity) (by positivity)
    have hlim : Tendsto (fun t : ℕ ↦ ceEta t ^ 2 * M) atTop (𝓝 0) := by
      simpa using (tendsto_ceEta_zero.pow 2).mul_const M
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim 1 one_pos
    obtain ⟨t, htN, hcross⟩ := ceCoord_sign_crossings N
    have hstep := (ce_step_lower_at_crossing α hcross (fun _ ↦ 0)).2
    have hle := hbound t
    have hint : ∫ ω, stepZT ceLoss (1 / 2) ceU α ceXi ceEta
        (gsamIterate ceLoss (1 / 2) ceU ceX0 ceB ceXi ceEta α) t ω ∂ceP =
        stepZT ceLoss (1 / 2) ceU α ceXi ceEta
        (gsamIterate ceLoss (1 / 2) ceU ceX0 ceB ceXi ceEta α) t (fun _ ↦ 0) := by
      have hfun : (fun ω : ℕ → Fin 2 ↦ stepZT ceLoss (1 / 2) ceU α ceXi ceEta
          (gsamIterate ceLoss (1 / 2) ceU ceX0 ceB ceXi ceEta α) t ω) =
          fun _ ↦ stepZT ceLoss (1 / 2) ceU α ceXi ceEta
            (gsamIterate ceLoss (1 / 2) ceU ceX0 ceB ceXi ceEta α) t (fun _ ↦ 0) :=
        funext fun ω ↦ (ce_step_const_values α t ω).2
      rw [hfun, integral_const, probReal_univ, one_smul]
    have hrhs : ceEta t ^ 2 * (|α| + 1) ^ 2 * 1 ^ 2 *
        (1 + 4 * (1 / 2 : ℝ) ^ 2 * C ^ 2 / ((2 : ℕ) : ℝ) ^ 2 * (∑ i : Fin 2, ceL i) ^ 2) +
          6 * (1 / 2 : ℝ) ^ 2 * C ^ 2 * 0 ^ 2 / (ceB t : ℝ) = ceEta t ^ 2 * M := by
      simp only [M, ceL, Fin.sum_univ_two]
      norm_num
      ring
    rw [hint, hrhs] at hle
    have hsmall : ceEta t ^ 2 * M < 1 := by
      have hd := hN t htN
      rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (sq_pos_of_pos (ceEta_pos t)) hM_pos)] at hd
      exact hd
    linarith

/-- Disproof of the claimed universal `𝔼[Z_t]` expectation bound under the same standing and
local hypotheses. -/
theorem prop_zt_disproof :
    ¬ ∀ (n d : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin n → ℝ) (σ : ℝ)
      (ζ : Ω → Fin n) (b : ℕ → ℕ) (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n)
      (ρ : ℝ) (u x₀ : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (α G Gperp : ℝ),
      0 < n → 0 < d →
      IsWithoutReplacementAssumption P f L σ ζ b ξ →
      (∀ i, 0 < L i) →
      0 < ρ → u ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ →
      (∀ t, 0 < η t) → (∀ t, η (t + 1) < η t) → Tendsto η atTop (𝓝 0) →
      (∀ t, 0 < b t ∧ b t < n) → (∀ t, b t ≤ b (t + 1)) →
      0 < G → 0 < Gperp → Gperp ≤ G →
      (let x := gsamIterate f ρ u x₀ b ξ η α
      (∀ t ω, ‖gradient (empiricalLoss f)
          (x t ω + hatEpsilon (miniBatchGrad f (ξ t ω) (x t ω)) ρ u)‖ ≤ G) ∧
      (∀ t ω, ‖approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u (x t ω)‖ ≤ G) ∧
      (∀ t ω, ‖approxSamGrad (empiricalLoss f) ρ u (x t ω)‖ ≤ G) ∧
      (∀ t ω, ‖orthGrad (miniBatchGrad f (ξ t ω) (x t ω))
          (approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u (x t ω))‖ ≤ Gperp)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ,
        ∫ ω, stepZT f ρ u α ξ η (gsamIterate f ρ u x₀ b ξ η α) t ω ∂P ≤
          η t ^ 2 * (|α| + 1) ^ 2 * G ^ 2 *
            (1 + 4 * ρ ^ 2 * C ^ 2 / (n : ℝ) ^ 2 * (∑ i : Fin n, L i) ^ 2) +
            6 * ρ ^ 2 * C ^ 2 * σ ^ 2 / (b t : ℝ) := by
  intro hall
  obtain ⟨n, d, Ω, mΩ, P, f, L, σ, ζ, b, ξ, ρ, u, x₀, η, G, Gperp,
    hn, hd, hP, hwor, hL, _, hρ, hu, hη0, hηdec, hηlim, hb, hbinc, hG, hGp, hGpG, hα⟩ :=
    prop_zt_counterexample
  obtain ⟨⟨h1, h2, h3, h4⟩, hneg⟩ := hα (1 : ℝ)
  exact hneg (hall n d Ω P f L σ ζ b ξ ρ u x₀ η 1 G Gperp
    hn hd hwor hL hρ hu hη0 hηdec hηlim hb hbinc hG hGp hGpG ⟨h1, h2, h3, h4⟩)

end Counterexample

section NonVacuityWitness

private def witP : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ ↦ uniformOnFin2)

private instance instIsProbWitP : IsProbabilityMeasure witP := by
  dsimp [witP]
  infer_instance

private def witZeta : (ℕ → Fin 2) → Fin 2 := fun ω ↦ ω 0

private abbrev witB : ℕ → ℕ := fun _ ↦ 1

private def witXi : (t : ℕ) → (ℕ → Fin 2) → Fin (witB t) → Fin 2 := fun t ω _ ↦ ω t

private def witE0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)

private def witE1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)

private lemma witE0_norm : ‖witE0‖ = 1 := by simp [witE0]

private lemma witE1_norm : ‖witE1‖ = 1 := by simp [witE1]

private lemma witE0_ne_zero : witE0 ≠ 0 := by
  intro h
  have h0 : witE0 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h
  simp [witE0] at h0

private lemma wit_norm_sq_add_smul (a b : ℝ) :
    ‖a • witE0 + b • witE1‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, witE0, witE1, Real.norm_eq_abs]

private lemma wit_norm_sq_vec (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs]

private def witF (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then Real.sin (x 0) + Real.sin (x 1) else -Real.sin (x 0) + Real.sin (x 1)

private def witL : Fin 2 → ℝ := fun _ ↦ 1

private lemma hasFDerivAt_witF_0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (witF 0) (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (Real.cos (x 0) • witE0 + Real.cos (x 1) • witE1)) x := by
  have h0 := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
    (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).hasFDerivAt
  have h1 := (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x
    (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).hasFDerivAt
  have heq : witF 0 = fun y ↦ Real.sin (y 0) + Real.sin (y 1) := by ext y; simp [witF]
  rw [heq]
  refine (h0.add h1).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, witE0, witE1, EuclideanSpace.inner_single_left]

private lemma hasFDerivAt_witF_1 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (witF 1) (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      ((-Real.cos (x 0)) • witE0 + Real.cos (x 1) • witE1)) x := by
  have h0 := ((Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
    (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).hasFDerivAt).neg
  have h1 := (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x
    (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).hasFDerivAt
  have heq : witF 1 = fun y ↦ -Real.sin (y 0) + Real.sin (y 1) := by ext y; simp [witF]
  rw [heq]
  refine (h0.add h1).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, witE0, witE1, EuclideanSpace.inner_single_left]

private lemma gradient_witF_0 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (witF 0) x = Real.cos (x 0) • witE0 + Real.cos (x 1) • witE1 :=
  (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_witF_0 x)).gradient

private lemma gradient_witF_1 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (witF 1) x = (-Real.cos (x 0)) • witE0 + Real.cos (x 1) • witE1 :=
  (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_witF_1 x)).gradient

private lemma cos_diff_sq_le (a b : ℝ) : (Real.cos a - Real.cos b) ^ 2 ≤ (a - b) ^ 2 := by
  have hc := Real.abs_cos_sub_cos_le a b
  rw [← sq_abs (Real.cos a - Real.cos b), ← sq_abs (a - b)]
  nlinarith [abs_nonneg (Real.cos a - Real.cos b), abs_nonneg (a - b)]

private lemma isSmoothLossFamily_witF : IsSmoothLossFamily witF witL := by
  refine (isSmoothLossFamily_iff witF witL).mpr fun i ↦ ?_
  fin_cases i <;> dsimp
  · constructor
    · have heq : witF 0 = fun y ↦ Real.sin (y 0) + Real.sin (y 1) := by ext y; simp [witF]
      rw [heq]
      exact ((Real.contDiff_sin.of_le le_top).comp
          (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).contDiff).add
        ((Real.contDiff_sin.of_le le_top).comp
          (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).contDiff)
    · refine ⟨by norm_num [witL], fun x ↦ ?_, fun x y ↦ ?_⟩
      · rw [gradient_witF_0]
        exact (hasFDerivAt_witF_0 x).congr_fderiv
          (by ext v; simp [InnerProductSpace.toDual_apply_apply])
      · rw [gradient_witF_0, gradient_witF_0, witL, one_mul]
        have hdiff : Real.cos (x 0) • witE0 + Real.cos (x 1) • witE1 -
            (Real.cos (y 0) • witE0 + Real.cos (y 1) • witE1) =
            (Real.cos (x 0) - Real.cos (y 0)) • witE0 +
              (Real.cos (x 1) - Real.cos (y 1)) • witE1 := by
          simp only [sub_smul]; abel
        rw [hdiff]
        have hsq : ‖(Real.cos (x 0) - Real.cos (y 0)) • witE0 +
            (Real.cos (x 1) - Real.cos (y 1)) • witE1‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
          rw [wit_norm_sq_add_smul, wit_norm_sq_vec]
          exact add_le_add (cos_diff_sq_le (x 0) (y 0)) (cos_diff_sq_le (x 1) (y 1))
        nlinarith [norm_nonneg ((Real.cos (x 0) - Real.cos (y 0)) • witE0 +
          (Real.cos (x 1) - Real.cos (y 1)) • witE1), norm_nonneg (x - y)]
  · constructor
    · have heq : witF 1 = fun y ↦ -Real.sin (y 0) + Real.sin (y 1) := by ext y; simp [witF]
      rw [heq]
      exact ((Real.contDiff_sin.of_le le_top).comp
          (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).contDiff).neg.add
        ((Real.contDiff_sin.of_le le_top).comp
          (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).contDiff)
    · refine ⟨by norm_num [witL], fun x ↦ ?_, fun x y ↦ ?_⟩
      · rw [gradient_witF_1]
        exact (hasFDerivAt_witF_1 x).congr_fderiv
          (by ext v; simp [InnerProductSpace.toDual_apply_apply])
      · rw [gradient_witF_1, gradient_witF_1, witL, one_mul]
        have hdiff : (-Real.cos (x 0)) • witE0 + Real.cos (x 1) • witE1 -
            ((-Real.cos (y 0)) • witE0 + Real.cos (y 1) • witE1) =
            (Real.cos (y 0) - Real.cos (x 0)) • witE0 +
              (Real.cos (x 1) - Real.cos (y 1)) • witE1 := by
          simp only [sub_smul, neg_smul]; abel
        rw [hdiff]
        have hsq : ‖(Real.cos (y 0) - Real.cos (x 0)) • witE0 +
            (Real.cos (x 1) - Real.cos (y 1)) • witE1‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
          rw [wit_norm_sq_add_smul, wit_norm_sq_vec]
          have h0 := cos_diff_sq_le (y 0) (x 0)
          rw [show (y 0 - x 0) ^ 2 = (x 0 - y 0) ^ 2 by ring] at h0
          exact add_le_add h0 (cos_diff_sq_le (x 1) (y 1))
        nlinarith [norm_nonneg ((Real.cos (y 0) - Real.cos (x 0)) • witE0 +
          (Real.cos (x 1) - Real.cos (y 1)) • witE1), norm_nonneg (x - y)]

private lemma empiricalLoss_witF (x : EuclideanSpace ℝ (Fin 2)) :
    empiricalLoss witF x = Real.sin (x 1) := by
  simp [empiricalLoss_def, Fin.sum_univ_two, witF]
  ring

private lemma gradient_empiricalLoss_witF (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (empiricalLoss witF) x = Real.cos (x 1) • witE1 := by
  have heq : empiricalLoss witF = fun y ↦ Real.sin (y 1) := funext empiricalLoss_witF
  rw [heq]
  have hd := (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x
    (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).hasFDerivAt
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y 1))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (Real.cos (x 1) • witE1)) x := by
    refine hd.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, witE1, EuclideanSpace.inner_single_left]
  exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient

private lemma integral_uniformOnFin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Fin 2 → E) :
    ∫ k : Fin 2, g k ∂uniformOnFin2 = (2 : ℝ)⁻¹ • (g 0 + g 1) := by
  rw [integral_fintype (Integrable.of_finite), Fin.sum_univ_two]
  have hreal : ∀ k : Fin 2, uniformOnFin2.real {k} = (2 : ℝ)⁻¹ := fun k ↦ by
    dsimp [uniformOnFin2, Measure.real]
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
    norm_num
  rw [hreal 0, hreal 1, ← smul_add]

private lemma wit_map_eval (t : ℕ) :
    Measure.map (fun ω : ℕ → Fin 2 ↦ ω t) witP = uniformOnFin2 := by
  simpa [witP] using
    (Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ uniformOnFin2) (i := t))

private lemma wit_eval_mean_var (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, gradient (witF (ω t)) x ∂witP = gradient (empiricalLoss witF) x) ∧
    (∫ ω, ‖gradient (witF (ω t)) x - gradient (empiricalLoss witF) x‖ ^ 2 ∂witP ≤ 1 ^ 2) := by
  have hm : Measurable (fun ω : ℕ → Fin 2 ↦ ω t) := measurable_pi_apply t
  have hmean : ∫ ω, gradient (witF (ω t)) x ∂witP = gradient (empiricalLoss witF) x := by
    have hsm : StronglyMeasurable (fun k : Fin 2 ↦ gradient (witF k) x) :=
      StronglyMeasurable.of_discrete
    change ∫ ω, (fun k ↦ gradient (witF k) x) ((fun ω' : ℕ → Fin 2 ↦ ω' t) ω) ∂witP =
      gradient (empiricalLoss witF) x
    rw [← integral_map hm.aemeasurable hsm.aestronglyMeasurable, wit_map_eval,
      integral_uniformOnFin2, gradient_witF_0, gradient_witF_1, gradient_empiricalLoss_witF]
    have hadd : (Real.cos (x 0) • witE0 + Real.cos (x 1) • witE1) +
        ((-Real.cos (x 0)) • witE0 + Real.cos (x 1) • witE1) =
        (2 : ℝ) • (Real.cos (x 1) • witE1) := by
      rw [two_smul ℝ]; simp only [neg_smul]; abel
    rw [hadd, smul_smul]
    norm_num
  have hvar :
      ∫ ω, ‖gradient (witF (ω t)) x - gradient (empiricalLoss witF) x‖ ^ 2 ∂witP ≤ 1 ^ 2 := by
    have hsm : StronglyMeasurable
        (fun k : Fin 2 ↦ ‖gradient (witF k) x - gradient (empiricalLoss witF) x‖ ^ 2) :=
      StronglyMeasurable.of_discrete
    change ∫ ω, (fun k ↦ ‖gradient (witF k) x - gradient (empiricalLoss witF) x‖ ^ 2)
      ((fun ω' : ℕ → Fin 2 ↦ ω' t) ω) ∂witP ≤ 1 ^ 2
    rw [← integral_map hm.aemeasurable hsm.aestronglyMeasurable, wit_map_eval,
      integral_uniformOnFin2]
    have h0 : ‖gradient (witF 0) x - gradient (empiricalLoss witF) x‖ ^ 2 ≤ 1 := by
      rw [gradient_witF_0, gradient_empiricalLoss_witF, add_sub_cancel_right, norm_smul,
        witE0_norm, mul_one, Real.norm_eq_abs, sq_abs]
      exact Real.cos_sq_le_one (x 0)
    have h1 : ‖gradient (witF 1) x - gradient (empiricalLoss witF) x‖ ^ 2 ≤ 1 := by
      rw [gradient_witF_1, gradient_empiricalLoss_witF, add_sub_cancel_right, norm_smul,
        witE0_norm, mul_one, Real.norm_eq_abs, sq_abs, neg_sq]
      exact Real.cos_sq_le_one (x 0)
    rw [smul_eq_mul]
    nlinarith
  exact ⟨hmean, hvar⟩

private lemma wit_wor_assumption :
    IsWithoutReplacementAssumption witP witF witL 1 witZeta witB witXi := by
  have hindep_eval : iIndepFun (fun (t : ℕ) (ω : ℕ → Fin 2) ↦ ω t) witP := by
    simpa [witP] using
      (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformOnFin2)
        (X := fun _ x ↦ x) (fun _ ↦ measurable_id))
  have hindep_xi : iIndepFun (fun t ω ↦ witXi t ω) witP := by
    have hcomp := hindep_eval.comp (fun t (k : Fin 2) (_ : Fin (witB t)) ↦ k)
      (fun t ↦ Measurable.of_eval fun _ ↦ measurable_id)
    rw [show (fun t ω ↦ witXi t ω) = (fun t ω _ ↦ ω t) by ext t ω i; rfl]
    simpa [Function.comp_def] using hcomp
  refine (isWithoutReplacementAssumption_iff witP witF witL 1 witZeta witB witXi).mpr
    ⟨by norm_num, isSmoothLossFamily_witF, zero_le_one, measurable_pi_apply 0,
      fun x ↦ (wit_eval_mean_var 0 x).1, fun x ↦ (wit_eval_mean_var 0 x).2,
      fun _ ↦ by norm_num [witB], fun t _ ↦ measurable_pi_apply t, hindep_xi,
      fun _ _ ↦ Function.injective_of_subsingleton _, ?_, fun t ↦ ?_⟩
  · have hz : witZeta = fun ω ↦ ω 0 := rfl
    have hu : uniformOnFin2 = uniformOn (Set.univ : Set (Fin 2)) := rfl
    rw [hz, wit_map_eval 0, hu]
  · have hcomp : witXi t = (fun a : Fin 2 ↦ fun _ : Fin 1 ↦ a) ∘ fun ω : ℕ → Fin 2 ↦ ω t := rfl
    have hm1 : Measurable (fun a : Fin 2 ↦ fun _ : Fin 1 ↦ a) :=
      Measurable.of_eval fun _ ↦ measurable_id
    dsimp [witB]
    rw [hcomp, ← Measure.map_map hm1 (measurable_pi_apply t), wit_map_eval t]
    dsimp [uniformOnFin2]
    exact uniformOn_fin2_map_unique

private lemma norm_gradient_witF_le_two (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient (witF i) z‖ ≤ 2 := by
  have hsq : ‖gradient (witF i) z‖ ^ 2 ≤ 2 ^ 2 := by
    fin_cases i <;> dsimp
    · rw [gradient_witF_0, wit_norm_sq_add_smul]
      nlinarith [Real.cos_sq_le_one (z 0), Real.cos_sq_le_one (z 1)]
    · rw [gradient_witF_1, wit_norm_sq_add_smul, neg_sq]
      nlinarith [Real.cos_sq_le_one (z 0), Real.cos_sq_le_one (z 1)]
  nlinarith [norm_nonneg (gradient (witF i) z)]

private lemma norm_gradient_empiricalLoss_witF_le_two (z : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient (empiricalLoss witF) z‖ ≤ 2 := by
  rw [gradient_empiricalLoss_witF, norm_smul, witE1_norm, mul_one, Real.norm_eq_abs]
  exact (Real.abs_cos_le_one (z 1)).trans (by norm_num)

/-- Standing-hypothesis non-vacuity witness: a genuine 2D stochastic mini-batch GSAM system on
`EuclideanSpace ℝ (Fin 2)` satisfying `IsWithoutReplacementAssumption` with strictly positive
`σ`, `ρ`, `α`, `u ≠ 0`, `L`, `b < n`, decaying `η`, and uniform gradient bounds `G` and `Gperp`. -/
theorem exists_nontrivial_gsam_witness :
    ∃ (n d : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin n → ℝ) (σ : ℝ)
      (ζ : Ω → Fin n) (b : ℕ → ℕ) (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n)
      (ρ : ℝ) (u x₀ : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (α G Gperp : ℝ),
      1 < n ∧ 1 < d ∧ IsProbabilityMeasure P ∧
      IsWithoutReplacementAssumption P f L σ ζ b ξ ∧
      0 < σ ∧ 0 < ρ ∧ α ≠ 0 ∧ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∧ u ≠ 0 ∧
      (∀ i, 0 < L i) ∧ (∀ t, 0 < η t) ∧ (∀ t, η (t + 1) < η t) ∧
      Tendsto η atTop (𝓝 0) ∧ (∀ t, 0 < b t ∧ b t < n) ∧
      0 < G ∧ 0 < Gperp ∧ Gperp ≤ G ∧
      let x := gsamIterate f ρ u x₀ b ξ η α
      (∀ t ω, ‖gradient (empiricalLoss f)
          (x t ω + hatEpsilon (miniBatchGrad f (ξ t ω) (x t ω)) ρ u)‖ ≤ G) ∧
      (∀ t ω, ‖approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u (x t ω)‖ ≤ G) ∧
      (∀ t ω, ‖approxSamGrad (empiricalLoss f) ρ u (x t ω)‖ ≤ G) ∧
      (∀ t ω, ‖orthGrad (miniBatchGrad f (ξ t ω) (x t ω))
          (approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u (x t ω))‖ ≤ Gperp) := by
  let η : ℕ → ℝ := fun t ↦ (t + 1 : ℝ)⁻¹
  refine ⟨2, 2, ℕ → Fin 2, inferInstance, witP, witF, witL, 1, witZeta, witB, witXi, 1, witE0,
    0, η, 1, 2, 2, by norm_num, by norm_num, instIsProbWitP, wit_wor_assumption, one_pos, one_pos,
    one_ne_zero, ?_, witE0_ne_zero,
    fun _ ↦ by norm_num [witL], fun t ↦ by dsimp [η]; positivity, ?_, ?_,
    fun _ ↦ by norm_num [witB], two_pos, two_pos, le_rfl, ?_⟩
  · simp [mem_closedBall, dist_zero_right, witE0_norm]
  · intro t
    dsimp [η]
    apply inv_strictAnti₀ (by positivity)
    push_cast
    linarith
  · dsimp [η]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · intro x
    refine ⟨fun t ω ↦ norm_gradient_empiricalLoss_witF_le_two _, fun t ω ↦ ?_, fun t ω ↦ ?_,
      fun t ω ↦ ?_⟩
    · have hmbl : miniBatchLoss witF (witXi t ω) = witF (ω t) := by
        ext y; simp [miniBatchLoss_def, witXi]
      rw [approxSamGrad_def, hmbl]
      exact norm_gradient_witF_le_two (ω t) _
    · rw [approxSamGrad_def]
      exact norm_gradient_empiricalLoss_witF_le_two _
    · have hmbg : miniBatchGrad witF (witXi t ω) (x t ω) = gradient (witF (ω t)) (x t ω) := by
        simp [miniBatchGrad_def, witXi]
      refine (norm_orthGrad_le _ _).trans ?_
      rw [hmbg]
      exact norm_gradient_witF_le_two (ω t) (x t ω)

end NonVacuityWitness

end

end Papers.arxiv_2409_09984
