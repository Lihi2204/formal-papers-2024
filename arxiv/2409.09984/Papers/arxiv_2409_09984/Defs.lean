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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions, Problem 2.1, Gradient Decomposition, and Calculus Lemmas for Mini-Batch GSAM

Core mathematical definitions and preliminary calculus results for the sharpness-aware minimization
(SAM) and gap-guided SAM (GSAM) algorithms studied in `arXiv:2409.09984v3`:

- Empirical risk objective `empiricalLoss`, perturbed SAM loss `samLoss`, and linearized
  approximated SAM objective `approxSamObj` with exact evaluation (`Problem 2.1`).
- Perturbation vector `hatEpsilon`, approximated SAM gradient `approxSamGrad`, and orthogonal
  gradient decomposition `projGrad` / `orthGrad` (`Algorithm 1`).
- Mini-batch empirical loss `miniBatchLoss`, mini-batch gradient `miniBatchGrad`, and the
  stochastic GSAM recursion `gsamIterate` (`Algorithm 1`).
- Standing stochastic smoothness and uniform without-replacement sampling predicates
  `IsSmoothLossFamily` and `IsWithoutReplacementAssumption` (`Assumption 2.1`).
- Second-order fundamental theorem of calculus for gradients (`Proposition A.2`)
  and the descent lemma (`Lemma B.1`).

## Source correspondence

- `acml26_submission_template.tex:232-240`: `empiricalLoss`,
  `samLoss`.
- `acml26_submission_template.tex:266-282` (`Problem 2.1`): `approxSamObj`,
  `approxSamObj_eq`.
- `acml26_submission_template.tex:284-294`: `hatEpsilon`, `approxSamGrad`.
- `acml26_submission_template.tex:299-309` (`Assumption 2.1`):
  `IsSmoothLossFamily`, `IsWithoutReplacementAssumption`.
- `acml26_submission_template.tex:305-377` (`\label{minibatch_gradeint}`, `Algorithm 1`):
  `miniBatchLoss`, `miniBatchGrad`, `projGrad`, `orthGrad`, `gsamDirection`,
  `gsamIterate`.
- `acml26_submission_template.tex:381-388`: `searchDirNoise`,
  `gsamIterate_succ_eq_gd_add_noise`.
- `acml26_submission_template.tex:790-795` (`Proposition A.2`):
  `gradient_sub_eq_intervalIntegral_hessian`, `opNorm_fderiv_gradient_le`.
- `acml26_submission_template.tex:1126-1133` (`Lemma B.1`): `descent_lemma`.

## Formalization notes

See `Papers/arxiv_2409_09984/README.md` (`## Formalization Notes`) for details on the `C²`
regularity convention in `Proposition A.2` and the formal refutations in
downstream modules.
-/

public section

namespace Papers.arxiv_2409_09984

open Filter MeasureTheory ProbabilityTheory Metric Set Topology
open scoped RealInnerProductSpace

noncomputable section

section EmpiricalAndSAM

variable {n d : ℕ}

/-- Empirical loss `f_S(x) = n⁻¹ ∑_{i < n} f_i(x)` on `EuclideanSpace ℝ (Fin d)`. -/
def empiricalLoss (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i x

/-- Defining formula for `empiricalLoss`. -/
theorem empiricalLoss_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    empiricalLoss f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := by rfl

/-- Perturbed SAM loss `f_{S,ρ}^{SAM}(x) = sup_{‖ε‖ ≤ ρ} f_S(x + ε)`. -/
def samLoss (fS : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | ∃ ε ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ, r = fS (x + ε)}

/-- Defining formula for `samLoss`. -/
theorem samLoss_def (fS : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    samLoss fS ρ x =
      sSup {r : ℝ | ∃ ε ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ, r = fS (x + ε)} := by rfl

/-- For `ρ ≥ 0`, `fS x ≤ samLoss fS ρ x` whenever the perturbed loss set is bounded above. -/
theorem samLoss_ge_self (fS : EuclideanSpace ℝ (Fin d) → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : EuclideanSpace ℝ (Fin d))
    (hbdd : BddAbove {r : ℝ |
      ∃ ε ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ, r = fS (x + ε)}) :
    fS x ≤ samLoss fS ρ x := by
  rw [samLoss_def]
  exact le_csSup hbdd ⟨0, mem_closedBall_self hρ, by simp⟩

/-- For `ρ ≥ 0` and continuous `fS` on `closedBall x ρ`, the perturbed SAM supremum
`samLoss fS ρ x` is attained at some `εStar ∈ closedBall 0 ρ`. -/
theorem exists_samLoss_eq (fS : EuclideanSpace ℝ (Fin d) → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : EuclideanSpace ℝ (Fin d))
    (hcont : ContinuousOn (fun ε ↦ fS (x + ε))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ)) :
    ∃ εStar ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ,
      samLoss fS ρ x = fS (x + εStar) := by
  have hcomp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ) :=
    isCompact_closedBall 0 ρ
  have hne : (closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ).Nonempty :=
    ⟨0, mem_closedBall_self hρ⟩
  obtain ⟨εStar, hεStar_mem, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨εStar, hεStar_mem, ?_⟩
  rw [samLoss_def]
  have hmem : fS (x + εStar) ∈
      {r : ℝ | ∃ ε ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ, r = fS (x + ε)} :=
    ⟨εStar, hεStar_mem, rfl⟩
  have hub : ∀ r ∈
      {r : ℝ | ∃ ε ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ, r = fS (x + ε)},
      r ≤ fS (x + εStar) := by
    rintro r ⟨ε, hε, rfl⟩
    exact hmax hε
  exact le_antisymm (csSup_le ⟨fS (x + εStar), hmem⟩ hub)
    (le_csSup ⟨fS (x + εStar), hub⟩ hmem)

/-- Approximated SAM objective `f̂_{S,ρ}^{SAM}(x) = sup_{‖ε‖ ≤ ρ} (f_S(x) + ⟪∇ f_S(x), ε⟫)`. -/
def approxSamObj (fS : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ |
    ∃ ε ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ, r = fS x + ⟪gradient fS x, ε⟫}

/-- Defining formula for `approxSamObj`. -/
theorem approxSamObj_def (fS : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    approxSamObj fS ρ x = sSup {r : ℝ |
      ∃ ε ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ,
        r = fS x + ⟪gradient fS x, ε⟫} := by rfl

/-- For `ρ ≥ 0` and any function `fS`, the linearized SAM objective simplifies to
`fS x + ρ * ‖gradient fS x‖`. -/
theorem approxSamObj_eq (fS : EuclideanSpace ℝ (Fin d) → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : EuclideanSpace ℝ (Fin d)) :
    approxSamObj fS ρ x = fS x + ρ * ‖gradient fS x‖ := by
  rw [approxSamObj_def]
  set S : Set ℝ := {r : ℝ |
    ∃ ε ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ, r = fS x + ⟪gradient fS x, ε⟫}
  have hmem_zero : fS x ∈ S := ⟨0, mem_closedBall_self hρ, by simp⟩
  have hne : S.Nonempty := ⟨fS x, hmem_zero⟩
  have hub : ∀ r ∈ S, r ≤ fS x + ρ * ‖gradient fS x‖ := by
    rintro r ⟨ε, hε, rfl⟩
    have hε' : ‖ε‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hε
    have hcs : ⟪gradient fS x, ε⟫ ≤ ‖gradient fS x‖ * ‖ε‖ :=
      real_inner_le_norm (gradient fS x) ε
    have hmul : ‖gradient fS x‖ * ‖ε‖ ≤ ‖gradient fS x‖ * ρ :=
      mul_le_mul_of_nonneg_left hε' (norm_nonneg _)
    linarith
  apply le_antisymm
  · exact csSup_le hne hub
  · by_cases hg : gradient fS x = 0
    · simpa [hg] using le_csSup ⟨fS x + ρ * ‖gradient fS x‖, hub⟩ hmem_zero
    · have hg_pos : 0 < ‖gradient fS x‖ := norm_pos_iff.mpr hg
      let ε₀ : EuclideanSpace ℝ (Fin d) := (ρ / ‖gradient fS x‖) • gradient fS x
      have hε₀_mem : ε₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ := by
        rw [mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_nonneg hρ hg_pos.le), div_mul_cancel₀ _ hg_pos.ne']
      have hval : fS x + ρ * ‖gradient fS x‖ ∈ S := by
        refine ⟨ε₀, hε₀_mem, ?_⟩
        dsimp [ε₀]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          div_mul_cancel₀ _ hg_pos.ne', mul_comm]
      exact le_csSup ⟨fS x + ρ * ‖gradient fS x‖, hub⟩ hval

/-- Selected adversarial perturbation `ε̂(g, ρ, u)` achieving the linearized SAM maximum,
returning `u` when `g = 0`. -/
def hatEpsilon (g : EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if g ≠ 0 then (ρ / ‖g‖) • g else u

/-- Defining formula for `hatEpsilon`. -/
theorem hatEpsilon_def (g : EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    hatEpsilon g ρ u = if g ≠ 0 then (ρ / ‖g‖) • g else u := by rfl

@[simp]
theorem hatEpsilon_of_ne_zero {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    hatEpsilon g ρ u = (ρ / ‖g‖) • g := by simp [hatEpsilon_def, hg]

@[simp]
theorem hatEpsilon_zero (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    hatEpsilon (0 : EuclideanSpace ℝ (Fin d)) ρ u = u := by
  simp [hatEpsilon]

@[simp]
theorem hatEpsilon_zero_radius (g : EuclideanSpace ℝ (Fin d)) :
    hatEpsilon g 0 (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  by_cases hg : g = 0 <;> simp [hatEpsilon, hg]

/-- Norm bound `‖hatEpsilon g ρ u‖ ≤ ρ` whenever `0 ≤ ρ` and `‖u‖ ≤ ρ`. -/
theorem norm_hatEpsilon_le {g : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ ρ) :
    ‖hatEpsilon g ρ u‖ ≤ ρ := by
  by_cases hg : g = 0
  · simpa [hg] using hu
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    rw [hatEpsilon_of_ne_zero hg, norm_smul, Real.norm_of_nonneg (div_nonneg hρ hg_pos.le),
      div_mul_cancel₀ _ hg_pos.ne']

/-- Inner product identity `⟪g, hatEpsilon g ρ u⟫ = ρ * ‖g‖`. -/
theorem inner_hatEpsilon_eq (g : EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ⟪g, hatEpsilon g ρ u⟫ = ρ * ‖g‖ := by
  by_cases hg : g = 0
  · simp [hg]
  · have hg_norm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    rw [hatEpsilon_of_ne_zero hg, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, div_mul_cancel₀ _ hg_norm]

/-- For `ρ ≥ 0` and `‖u‖ ≤ ρ`, `hatEpsilon (gradient fS x) ρ u` lies in `closedBall 0 ρ`
and attains `approxSamObj fS ρ x` (`Problem 2.1`). -/
theorem f_add_inner_hatEpsilon_eq_approxSamObj (fS : EuclideanSpace ℝ (Fin d) → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ ρ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hatEpsilon (gradient fS x) ρ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∧
      fS x + ⟪gradient fS x, hatEpsilon (gradient fS x) ρ u⟫ = approxSamObj fS ρ x := by
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right]
    exact norm_hatEpsilon_le hρ hu
  · rw [inner_hatEpsilon_eq, approxSamObj_eq fS hρ x]

/-- Approximated SAM gradient `∇ f̂_{S,ρ}^{SAM}(x) = ∇ f(x + ε̂(∇ f(x), ρ, u))`. -/
def approxSamGrad (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient f (x + hatEpsilon (gradient f x) ρ u)

/-- Defining formula for `approxSamGrad`. -/
theorem approxSamGrad_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u x : EuclideanSpace ℝ (Fin d)) :
    approxSamGrad f ρ u x = gradient f (x + hatEpsilon (gradient f x) ρ u) := by rfl

@[simp]
theorem approxSamGrad_zero_radius (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    approxSamGrad f 0 (0 : EuclideanSpace ℝ (Fin d)) x = gradient f x := by
  simp [approxSamGrad_def]

end EmpiricalAndSAM

section OrthDecomposition

variable {d : ℕ}

/-- Component of `g` parallel to `gTilde` (zero when `gTilde = 0`). -/
def projGrad (g gTilde : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if gTilde = 0 then 0 else (⟪g, gTilde⟫ / ‖gTilde‖ ^ 2) • gTilde

/-- Defining formula for `projGrad`. -/
theorem projGrad_def (g gTilde : EuclideanSpace ℝ (Fin d)) :
    projGrad g gTilde =
      if gTilde = 0 then 0 else (⟪g, gTilde⟫ / ‖gTilde‖ ^ 2) • gTilde := by rfl

/-- Component of `g` orthogonal to `gTilde`. -/
def orthGrad (g gTilde : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  g - projGrad g gTilde

/-- Defining formula for `orthGrad`. -/
theorem orthGrad_def (g gTilde : EuclideanSpace ℝ (Fin d)) :
    orthGrad g gTilde = g - projGrad g gTilde := by rfl

/-- Orthogonal decomposition identity `projGrad g gTilde + orthGrad g gTilde = g`. -/
theorem projGrad_add_orthGrad (g gTilde : EuclideanSpace ℝ (Fin d)) :
    projGrad g gTilde + orthGrad g gTilde = g := by
  rw [orthGrad_def, add_sub_cancel]

@[simp]
theorem orthGrad_self (g : EuclideanSpace ℝ (Fin d)) : orthGrad g g = 0 := by
  by_cases hg : g = 0
  · simp [orthGrad_def, projGrad_def, hg]
  · have hnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    simp only [orthGrad_def, projGrad_def, hg, ↓reduceIte]
    rw [real_inner_self_eq_norm_sq, div_self (pow_ne_zero 2 hnorm), one_smul, sub_self]

@[simp]
theorem inner_orthGrad_right (g gTilde : EuclideanSpace ℝ (Fin d)) :
    ⟪orthGrad g gTilde, gTilde⟫ = 0 := by
  by_cases hg : gTilde = 0
  · simp [hg]
  · have hnorm : ‖gTilde‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    simp only [orthGrad_def, projGrad_def, hg, ↓reduceIte]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 hnorm), sub_self]

/-- Symmetry of orthogonality between `gTilde` and `orthGrad g gTilde`. -/
theorem inner_right_orthGrad (g gTilde : EuclideanSpace ℝ (Fin d)) :
    ⟪gTilde, orthGrad g gTilde⟫ = 0 := by
  rw [real_inner_comm, inner_orthGrad_right]

/-- Squared norm bound `‖orthGrad g gTilde‖ ^ 2 ≤ ‖g - gTilde‖ ^ 2`. -/
theorem norm_orthGrad_sq_le (g gTilde : EuclideanSpace ℝ (Fin d)) :
    ‖orthGrad g gTilde‖ ^ 2 ≤ ‖g - gTilde‖ ^ 2 := by
  by_cases hg : gTilde = 0
  · simp [orthGrad_def, projGrad_def, hg]
  · have hdiff : g - gTilde = orthGrad g gTilde + (projGrad g gTilde - gTilde) := by
      rw [orthGrad_def]; abel
    have horth : ⟪orthGrad g gTilde, projGrad g gTilde - gTilde⟫ = 0 := by
      simp only [projGrad_def, hg, ↓reduceIte]
      rw [inner_sub_right, real_inner_smul_right, inner_orthGrad_right, mul_zero, sub_self]
    have hpyth := norm_add_sq_real (orthGrad g gTilde) (projGrad g gTilde - gTilde)
    rw [← hdiff, horth, mul_zero, add_zero] at hpyth
    linarith [sq_nonneg ‖projGrad g gTilde - gTilde‖]

/-- Norm bound `‖orthGrad g gTilde‖ ≤ ‖g - gTilde‖`. -/
theorem norm_orthGrad_le_norm_sub (g gTilde : EuclideanSpace ℝ (Fin d)) :
    ‖orthGrad g gTilde‖ ≤ ‖g - gTilde‖ := by
  have hsq := norm_orthGrad_sq_le g gTilde
  nlinarith [norm_nonneg (orthGrad g gTilde), norm_nonneg (g - gTilde)]

/-- Contraction bound `‖orthGrad g gTilde‖ ≤ ‖g‖`. -/
theorem norm_orthGrad_le (g gTilde : EuclideanSpace ℝ (Fin d)) :
    ‖orthGrad g gTilde‖ ≤ ‖g‖ := by
  by_cases hg : gTilde = 0
  · simp [orthGrad_def, projGrad_def, hg]
  · have hsum : g = orthGrad g gTilde + projGrad g gTilde := by
      rw [add_comm, projGrad_add_orthGrad]
    have horth : ⟪orthGrad g gTilde, projGrad g gTilde⟫ = 0 := by
      simp only [projGrad_def, hg, ↓reduceIte]
      rw [real_inner_smul_right, inner_orthGrad_right, mul_zero]
    have hpyth := norm_add_sq_real (orthGrad g gTilde) (projGrad g gTilde)
    rw [← hsum, horth, mul_zero, add_zero] at hpyth
    nlinarith [sq_nonneg ‖projGrad g gTilde‖, norm_nonneg (orthGrad g gTilde), norm_nonneg g]

end OrthDecomposition

section CalculusLemmas

variable {n d : ℕ}

/-- Smoothness predicate for a finite loss family: each `f_i` is `C²` and has
`L_i`-Lipschitz gradient (`0 ≤ L_i`). -/
def IsSmoothLossFamily (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ContDiff ℝ 2 (f i) ∧ TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i))

/-- Characterizing equivalence for `IsSmoothLossFamily`. -/
theorem isSmoothLossFamily_iff (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin n → ℝ) :
    IsSmoothLossFamily f L ↔
      ∀ i : Fin n, ContDiff ℝ 2 (f i) ∧ TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i)) :=
  Iff.rfl

/-- Average of `L_i`-smooth component functions has Lipschitz gradient equal to the average
of the component gradients. -/
theorem hasLipschitzGrad_weightedAvg {b : ℕ} (hb : 0 < b)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin n → ℝ)
    (hf : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i))) (idx : Fin b → Fin n) :
    TauCeti.HasLipschitzGrad ((b : ℝ)⁻¹ * ∑ i : Fin b, L (idx i))
      (fun x ↦ (b : ℝ)⁻¹ * ∑ i : Fin b, f (idx i) x)
      (fun x ↦ (b : ℝ)⁻¹ • ∑ i : Fin b, gradient (f (idx i)) x) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hsum_nonneg : 0 ≤ (b : ℝ)⁻¹ * ∑ i : Fin b, L (idx i) :=
    mul_nonneg (inv_nonneg.mpr hb_pos.le) (Finset.sum_nonneg fun i _ ↦ (hf (idx i)).nonneg)
  refine ⟨hsum_nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfd := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hf (idx i)).hasFDerivAt x
    refine ((hfd.const_smul (b : ℝ)⁻¹).congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    ext v
    simp [smul_eq_mul, Finset.mul_sum]
  · rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le)]
    have hnorm : ‖∑ i : Fin b, (gradient (f (idx i)) x - gradient (f (idx i)) y)‖ ≤
        (∑ i : Fin b, L (idx i)) * ‖x - y‖ := by
      calc ‖∑ i : Fin b, (gradient (f (idx i)) x - gradient (f (idx i)) y)‖
          ≤ ∑ i : Fin b, ‖gradient (f (idx i)) x - gradient (f (idx i)) y‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin b, L (idx i) * ‖x - y‖ :=
            Finset.sum_le_sum fun i _ ↦ (hf (idx i)).lipschitz x y
        _ = (∑ i : Fin b, L (idx i)) * ‖x - y‖ := by rw [Finset.sum_mul]
    calc (b : ℝ)⁻¹ * ‖∑ i : Fin b, (gradient (f (idx i)) x - gradient (f (idx i)) y)‖
        ≤ (b : ℝ)⁻¹ * ((∑ i : Fin b, L (idx i)) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hb_pos.le)
      _ = ((b : ℝ)⁻¹ * ∑ i : Fin b, L (idx i)) * ‖x - y‖ := by ring

/-- Gradient of a uniform weighted average of `L_i`-smooth component functions equals the average
of the component gradients. -/
theorem gradient_weightedAvg {b : ℕ} (hb : 0 < b)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin n → ℝ)
    (hf : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i))) (idx : Fin b → Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ (b : ℝ)⁻¹ * ∑ i : Fin b, f (idx i) y) x =
      (b : ℝ)⁻¹ • ∑ i : Fin b, gradient (f (idx i)) x := by
  have havg := hasLipschitzGrad_weightedAvg hb f L hf idx
  have hg : HasGradientAt (fun y ↦ (b : ℝ)⁻¹ * ∑ i : Fin b, f (idx i) y)
      ((b : ℝ)⁻¹ • ∑ i : Fin b, gradient (f (idx i)) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert havg.hasFDerivAt x using 1
    ext v
    simp
  exact hg.gradient

/-- Smoothness of `empiricalLoss f` with Lipschitz constant `n⁻¹ * ∑ i, L i`. -/
theorem hasLipschitzGrad_empiricalLoss (hn : 0 < n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin n → ℝ)
    (hf : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i))) :
    TauCeti.HasLipschitzGrad ((n : ℝ)⁻¹ * ∑ i : Fin n, L i)
      (empiricalLoss f) (gradient (empiricalLoss f)) := by
  have havg := hasLipschitzGrad_weightedAvg hn f L hf id
  have hemp : empiricalLoss f = fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (id i) y := by
    ext y; exact empiricalLoss_def f y
  refine ⟨havg.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hemp, gradient_weightedAvg hn f L hf id x]
    exact havg.hasFDerivAt x
  · rw [hemp, gradient_weightedAvg hn f L hf id x, gradient_weightedAvg hn f L hf id y]
    exact havg.lipschitz x y

/-- Higher regularity `ContDiff ℝ k` passes from component losses to `empiricalLoss f`. -/
theorem contDiff_empiricalLoss (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {k : ℕ∞}
    (hf : ∀ i, ContDiff ℝ k (f i)) : ContDiff ℝ k (empiricalLoss f) := by
  unfold empiricalLoss
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ hf i)

/-- Higher regularity `ContDiff ℝ k` passes to uniform averages of indexed component losses. -/
theorem contDiff_weightedAvg (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {b : ℕ}
    (idx : Fin b → Fin n) {k : ℕ∞} (hf : ∀ i, ContDiff ℝ k (f i)) :
    ContDiff ℝ k (fun x ↦ (b : ℝ)⁻¹ * ∑ i : Fin b, f (idx i) x) :=
  contDiff_const.mul (ContDiff.sum fun i _ ↦ hf (idx i))

/-- Descent lemma for `L`-smooth functions on `EuclideanSpace ℝ (Fin d)`. -/
theorem descent_lemma {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (x y : EuclideanSpace ℝ (Fin d)) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2 :=
  hf.apply_le_add_inner_add_div_norm_sq x y

/-- The gradient of a `C²` scalar function is `C¹`. -/
theorem contDiff_gradient_of_contDiff_two {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (gradient f) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) le_rfl
  have hgrad : gradient f = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘
      fderiv ℝ f := by
    ext x
    rfl
  rw [hgrad]
  have hlin : ContDiff ℝ 1
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    ContinuousLinearMap.contDiff _
  exact hlin.comp hfd

/-- Operator norm bound on the Hessian `fderiv ℝ (gradient f) z` of a `C²` `L`-smooth function. -/
theorem opNorm_fderiv_gradient_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf2 : ContDiff ℝ 2 f) (hfL : TauCeti.HasLipschitzGrad L f (gradient f))
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (gradient f) z‖ ≤ L := by
  have hcd1 : ContDiff ℝ 1 (gradient f) := contDiff_gradient_of_contDiff_two hf2
  have hdiff : DifferentiableAt ℝ (gradient f) z :=
    (hcd1.differentiable one_ne_zero).differentiableAt
  refine ContinuousLinearMap.opNorm_le_bound _ hfL.nonneg fun v ↦ ?_
  have hd : HasDerivAt (fun t : ℝ ↦ gradient f (z + t • v)) (fderiv ℝ (gradient f) z v) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hf0 : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) z) (z + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    exact hf0.comp_hasDerivAt (0 : ℝ) hline
  have hlim : Tendsto (fun t : ℝ ↦ ‖(t⁻¹ : ℝ) • (gradient f (z + t • v) - gradient f z)‖)
      (𝓝[≠] 0) (𝓝 ‖fderiv ℝ (gradient f) z v‖) := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).norm
    simpa [slope_def_module] using hslope
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  have hlip := hfL.lipschitz (z + t • v) z
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
  calc |t|⁻¹ * ‖gradient f (z + t • v) - gradient f z‖
      ≤ |t|⁻¹ * (L * (|t| * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg t))
    _ = L * ‖v‖ := by
        have ht0 : |t| ≠ 0 := abs_ne_zero.mpr ht
        field_simp [ht0]

/-- Second-order fundamental theorem of calculus for the gradient of a `C²` function
`f : EuclideanSpace ℝ (Fin d) → ℝ`. -/
theorem gradient_sub_eq_intervalIntegral_hessian {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf2 : ContDiff ℝ 2 f) (x y : EuclideanSpace ℝ (Fin d)) :
    gradient f y =
      gradient f x + ∫ t in (0 : ℝ)..1, fderiv ℝ (gradient f) (x + t • (y - x)) (y - x) := by
  have hcd1 : ContDiff ℝ 1 (gradient f) := contDiff_gradient_of_contDiff_two hf2
  have hdiff : ∀ z : EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ (gradient f) z :=
    fun z ↦ (hcd1.differentiable one_ne_zero).differentiableAt
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ gradient f (x + t • (y - x))
  let γ' : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ fderiv ℝ (gradient f) (x + t • (y - x)) (y - x)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    exact (hdiff (x + t • (y - x))).hasFDerivAt.comp_hasDerivAt t hline
  have hcont_fderiv : Continuous (fderiv ℝ (gradient f)) := hcd1.continuous_fderiv one_ne_zero
  have hcont_line : Continuous (fun t : ℝ ↦ x + t • (y - x)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont_γ' : Continuous γ' := (hcont_fderiv.comp hcont_line).clm_apply continuous_const
  have hint : IntervalIntegrable γ' volume 0 1 := hcont_γ'.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h0 : γ 0 = gradient f x := by simp [γ]
  have h1 : γ 1 = gradient f y := by simp [γ]
  rw [h0, h1] at hftc
  calc gradient f y = gradient f x + (gradient f y - gradient f x) := by abel
    _ = gradient f x + ∫ t in (0 : ℝ)..1, γ' t := by rw [hftc]

end CalculusLemmas

section MiniBatchAndGSAM

variable {n d : ℕ} {Ω : Type*}

/-- Mini-batch empirical loss `f_{S_t}(x) = b⁻¹ ∑_{i < b} f_{idx i}(x)`. -/
def miniBatchLoss (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {b : ℕ}
    (idx : Fin b → Fin n) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (b : ℝ)⁻¹ * ∑ i : Fin b, f (idx i) x

/-- Defining formula for `miniBatchLoss`. -/
theorem miniBatchLoss_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {b : ℕ}
    (idx : Fin b → Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    miniBatchLoss f idx x = (b : ℝ)⁻¹ * ∑ i : Fin b, f (idx i) x := by rfl

/-- Mini-batch gradient `∇ f_{S_t}(x) = b⁻¹ ∑_{i < b} ∇ f_{idx i}(x)`. -/
def miniBatchGrad (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {b : ℕ}
    (idx : Fin b → Fin n) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (b : ℝ)⁻¹ • ∑ i : Fin b, gradient (f (idx i)) x

/-- Defining formula for `miniBatchGrad`. -/
theorem miniBatchGrad_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {b : ℕ}
    (idx : Fin b → Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    miniBatchGrad f idx x = (b : ℝ)⁻¹ • ∑ i : Fin b, gradient (f (idx i)) x := by rfl

/-- The gradient of a positive-size mini-batch loss equals `miniBatchGrad`. -/
theorem gradient_miniBatchLoss {b : ℕ} (hb : 0 < b)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin n → ℝ)
    (hf : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i)))
    (idx : Fin b → Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (miniBatchLoss f idx) x = miniBatchGrad f idx x :=
  gradient_weightedAvg hb f L hf idx x

/-- Smoothness of a positive-size mini-batch loss with Lipschitz constant
`b⁻¹ * ∑ i, L (idx i)`. -/
theorem hasLipschitzGrad_miniBatchLoss {b : ℕ} (hb : 0 < b)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin n → ℝ)
    (hf : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i)))
    (idx : Fin b → Fin n) :
    TauCeti.HasLipschitzGrad ((b : ℝ)⁻¹ * ∑ i : Fin b, L (idx i))
      (miniBatchLoss f idx) (miniBatchGrad f idx) :=
  hasLipschitzGrad_weightedAvg hb f L hf idx

/-- Full-batch equality `miniBatchLoss f idx = empiricalLoss f` for bijective index maps. -/
theorem miniBatchLoss_eq_empiricalLoss_of_bijective {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {idx : Fin n → Fin n} (hbij : Function.Bijective idx) :
    miniBatchLoss f idx = empiricalLoss f := by
  ext x
  simp only [miniBatchLoss_def, empiricalLoss_def]
  congr 1
  exact Fintype.sum_bijective idx hbij _ _ fun _ ↦ rfl

/-- Full-batch gradient equality `miniBatchGrad f idx x = gradient (empiricalLoss f) x` for
bijective index maps. -/
theorem miniBatchGrad_eq_gradient_empiricalLoss_of_bijective
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L : Fin n → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i)))
    {idx : Fin n → Fin n} (hbij : Function.Bijective idx)
    (x : EuclideanSpace ℝ (Fin d)) :
    miniBatchGrad f idx x = gradient (empiricalLoss f) x := by
  by_cases hn : n = 0
  · subst hn
    have hemp : empiricalLoss f = fun _ ↦ (0 : ℝ) := by ext y; simp [empiricalLoss_def]
    simp [miniBatchGrad_def, hemp]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    rw [← gradient_miniBatchLoss hn_pos f L hf idx x,
      miniBatchLoss_eq_empiricalLoss_of_bijective hbij]

/-- GSAM search direction `d_t(x, S_t) = -(∇ f̂_{S_t,ρ}^{SAM}(x) - α ∇ f_{S_t⊥}(x))`. -/
def gsamDirection (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (α : ℝ) {b : ℕ} (idx : Fin b → Fin n)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(approxSamGrad (miniBatchLoss f idx) ρ u x -
    α • orthGrad (miniBatchGrad f idx x) (approxSamGrad (miniBatchLoss f idx) ρ u x))

/-- Defining formula for `gsamDirection`. -/
theorem gsamDirection_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (α : ℝ) {b : ℕ} (idx : Fin b → Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    gsamDirection f ρ u α idx x =
      -(approxSamGrad (miniBatchLoss f idx) ρ u x -
        α • orthGrad (miniBatchGrad f idx x) (approxSamGrad (miniBatchLoss f idx) ρ u x)) := by
  rfl

/-- SAM specialization (`α = 0`) of `gsamDirection` (`Algorithm 1`). -/
theorem gsamDirection_sam (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {b : ℕ} (idx : Fin b → Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    gsamDirection f ρ u 0 idx x = -approxSamGrad (miniBatchLoss f idx) ρ u x := by
  simp [gsamDirection_def]

/-- SGD specialization (`α = 0`, `ρ = 0`, `u = 0`) of `gsamDirection`
(`Algorithm 1`). -/
theorem gsamDirection_sgd {b : ℕ} (hb : 0 < b)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin n → ℝ)
    (hf : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i)))
    (idx : Fin b → Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    gsamDirection f 0 0 0 idx x = -miniBatchGrad f idx x := by
  rw [gsamDirection_sam, approxSamGrad_zero_radius, gradient_miniBatchLoss hb f L hf idx x]

/-- Full-batch gradient descent specialization (`b = n` bijective, `α = 0`) of
`gsamDirection`. -/
theorem gsamDirection_gd (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {idx : Fin n → Fin n} (hbij : Function.Bijective idx)
    (x : EuclideanSpace ℝ (Fin d)) :
    gsamDirection f ρ u 0 idx x = -approxSamGrad (empiricalLoss f) ρ u x := by
  rw [gsamDirection_sam, miniBatchLoss_eq_empiricalLoss_of_bijective hbij]

/-- Sequence `(x_t)_{t ≥ 0}` generated by the mini-batch GSAM recursion
`x_{t+1} = x_t + η_t d_t(x_t, S_t)`. -/
def gsamIterate (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u x₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ → ℕ) (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n)
    (η : ℕ → ℝ) (α : ℝ) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => x₀
  | t + 1, ω =>
      let x := gsamIterate f ρ u x₀ b ξ η α t ω
      x + η t • gsamDirection f ρ u α (ξ t ω) x

@[simp]
theorem gsamIterate_zero (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u x₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ → ℕ) (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n)
    (η : ℕ → ℝ) (α : ℝ) (ω : Ω) :
    gsamIterate f ρ u x₀ b ξ η α 0 ω = x₀ := by rfl

@[simp]
theorem gsamIterate_succ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u x₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ → ℕ) (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n)
    (η : ℕ → ℝ) (α : ℝ) (t : ℕ) (ω : Ω) :
    gsamIterate f ρ u x₀ b ξ η α (t + 1) ω =
      gsamIterate f ρ u x₀ b ξ η α t ω +
        η t • gsamDirection f ρ u α (ξ t ω) (gsamIterate f ρ u x₀ b ξ η α t ω) := by rfl

/-- Search direction noise vector `ω_t = ∇ f̂_{S,ρ}^{SAM}(x_t) - ∇ f̂_{S_t,ρ}^{SAM}(x_t) +
α ∇ f_{S_t⊥}(x_t)`. -/
def searchDirNoise (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (α : ℝ) {b : ℕ} (idx : Fin b → Fin n)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (approxSamGrad (empiricalLoss f) ρ u x - approxSamGrad (miniBatchLoss f idx) ρ u x) +
    α • orthGrad (miniBatchGrad f idx x) (approxSamGrad (miniBatchLoss f idx) ρ u x)

/-- Defining formula for `searchDirNoise`. -/
theorem searchDirNoise_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (α : ℝ) {b : ℕ} (idx : Fin b → Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    searchDirNoise f ρ u α idx x =
      (approxSamGrad (empiricalLoss f) ρ u x - approxSamGrad (miniBatchLoss f idx) ρ u x) +
        α • orthGrad (miniBatchGrad f idx x) (approxSamGrad (miniBatchLoss f idx) ρ u x) := by
  rfl

/-- Splitting identity `x_{t+1} = x_t - η_t ∇ f̂_{S,ρ}^{SAM}(x_t) + η_t ω_t`. -/
theorem gsamIterate_succ_eq_gd_add_noise (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u x₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ → ℕ) (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n)
    (η : ℕ → ℝ) (α : ℝ) (t : ℕ) (ω : Ω) :
    gsamIterate f ρ u x₀ b ξ η α (t + 1) ω =
      (gsamIterate f ρ u x₀ b ξ η α t ω -
        η t • approxSamGrad (empiricalLoss f) ρ u (gsamIterate f ρ u x₀ b ξ η α t ω)) +
      η t • searchDirNoise f ρ u α (ξ t ω) (gsamIterate f ρ u x₀ b ξ η α t ω) := by
  simp only [gsamIterate_succ, gsamDirection_def, searchDirNoise_def]
  rw [neg_sub, smul_sub, smul_add, smul_sub]
  abel

/-- Mini-batch sampling assumptions (`Assumption 2.1`):
- `0 < n`, `C²` and `L_i`-smoothness of `f_i`, and `0 ≤ σ`,
- `ζ` is uniform on `Fin n` with unbiased stochastic gradient `∇ f_ζ(x)` and variance `≤ σ²`,
- `1 ≤ b_t ≤ n`, step batches `ξ_t` are mutually independent across time `t`, take injective
  `b_t`-tuples of indices, and follow the uniform law on injective tuples
  `{idx : Fin (b t) → Fin n | Function.Injective idx}`. -/
def IsWithoutReplacementAssumption [MeasurableSpace Ω] (P : Measure Ω)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin n → ℝ) (σ : ℝ)
    (ζ : Ω → Fin n) (b : ℕ → ℕ) (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n) : Prop :=
  0 < n ∧
  IsSmoothLossFamily f L ∧
  0 ≤ σ ∧
  Measurable ζ ∧
  (∀ x : EuclideanSpace ℝ (Fin d),
    ∫ ω, gradient (f (ζ ω)) x ∂P = gradient (empiricalLoss f) x) ∧
  (∀ x : EuclideanSpace ℝ (Fin d),
    ∫ ω, ‖gradient (f (ζ ω)) x - gradient (empiricalLoss f) x‖ ^ 2 ∂P ≤ σ ^ 2) ∧
  (∀ t, 1 ≤ b t ∧ b t ≤ n) ∧
  (∀ t i, Measurable (fun ω ↦ ξ t ω i)) ∧
  iIndepFun (fun t ω ↦ ξ t ω) P ∧
  (∀ t ω, Function.Injective (ξ t ω)) ∧
  Measure.map ζ P = uniformOn (Set.univ : Set (Fin n)) ∧
  (∀ t, Measure.map (ξ t) P = uniformOn {idx : Fin (b t) → Fin n | Function.Injective idx})

/-- Characterizing equivalence for `IsWithoutReplacementAssumption`. -/
theorem isWithoutReplacementAssumption_iff [MeasurableSpace Ω] (P : Measure Ω)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin n → ℝ) (σ : ℝ)
    (ζ : Ω → Fin n) (b : ℕ → ℕ) (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n) :
    IsWithoutReplacementAssumption P f L σ ζ b ξ ↔
      0 < n ∧
      IsSmoothLossFamily f L ∧
      0 ≤ σ ∧
      Measurable ζ ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        ∫ ω, gradient (f (ζ ω)) x ∂P = gradient (empiricalLoss f) x) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        ∫ ω, ‖gradient (f (ζ ω)) x - gradient (empiricalLoss f) x‖ ^ 2 ∂P ≤ σ ^ 2) ∧
      (∀ t, 1 ≤ b t ∧ b t ≤ n) ∧
      (∀ t i, Measurable (fun ω ↦ ξ t ω i)) ∧
      iIndepFun (fun t ω ↦ ξ t ω) P ∧
      (∀ t ω, Function.Injective (ξ t ω)) ∧
      Measure.map ζ P = uniformOn (Set.univ : Set (Fin n)) ∧
      (∀ t, Measure.map (ξ t) P =
        uniformOn {idx : Fin (b t) → Fin n | Function.Injective idx}) :=
  Iff.rfl

end MiniBatchAndGSAM

end

end Papers.arxiv_2409_09984
