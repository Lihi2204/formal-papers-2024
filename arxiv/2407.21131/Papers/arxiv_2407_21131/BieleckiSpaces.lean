module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup and Andrei Stan, "A mutual control
   problem for semilinear systems via fixed point approach", arXiv:2407.21131,
   https://arxiv.org/abs/2407.21131. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ParabolicSPDE.MildSolution
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2407_21131.MatrixConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bielecki Spaces, Semigroups, and Fixed-Point Formulation of Mutual Control

Formalization under standard Lean axioms of the Bielecki norms (`\S 1.1`), the matrix exponential
semigroup $S_A(t) = e^{-tA}$ (`\S 1.2`), and the classical, mild, and fixed-point formulations of
the semilinear mutual control system (`\S 2.2`, Lemma `\label{lms}`) of Radu Precup and Andrei
Stan, *A mutual control problem for semilinear systems via fixed point approach*
(`arXiv:2407.21131`, `main.tex`, lines 221–344 and 660–749).

## Main declarations

* **Matrix semigroup $S_A(t) = e^{-tA}$**: `Papers.«arxiv-2407.21131».semigroupCLM`,
  `Papers.«arxiv-2407.21131».semigroupCLM_zero`, `Papers.«arxiv-2407.21131».semigroupCLM_add`,
  `Papers.«arxiv-2407.21131».semigroupCLM_sub`,
  `Papers.«arxiv-2407.21131».hasDerivAt_semigroupCLM`,
  `Papers.«arxiv-2407.21131».exists_semigroupCLM_bound`,
  `Papers.«arxiv-2407.21131».norm_semigroupCLM_apply_le`,
  `Papers.«arxiv-2407.21131».norm_semigroupCLM_le_one_of_transpose_eq_neg`.
* **Bielecki spaces and $C_\beta([0, T]; \mathbb{R}^n)$**:
  `Papers.«arxiv-2407.21131».controlPathSet`, `Papers.«arxiv-2407.21131».bieleckiBall`,
  `Papers.«arxiv-2407.21131».controlBall`, building directly on
  `ProbabilityTheory.bieleckiRescale` and `ProbabilityTheory.bieleckiNorm` (covering
  `ProbabilityTheory.bieleckiNorm_zero_weight`, `bieleckiNorm_le_norm`, and
  `exp_neg_mul_norm_le_bieleckiNorm`).
* **Classical, mild, and fixed-point mutual control**:
  `Papers.«arxiv-2407.21131».IsMutualControlDiffSol`,
  `Papers.«arxiv-2407.21131».IsMutualControlMildSol`, `Papers.«arxiv-2407.21131».opN₁`,
  `Papers.«arxiv-2407.21131».opN₁_def`, `Papers.«arxiv-2407.21131».opN₂`,
  `Papers.«arxiv-2407.21131».opN₂_def`, `Papers.«arxiv-2407.21131».opN₂_zero`,
  `Papers.«arxiv-2407.21131».hasDerivAt_opN₁Value`,
  `Papers.«arxiv-2407.21131».hasDerivAt_opN₂Value`,
  `Papers.«arxiv-2407.21131».isMutualControlDiffSol_iff_isMutualControlMildSol`,
  `Papers.«arxiv-2407.21131».isMutualControlMildSol_iff_fixedPoint`,
  `Papers.«arxiv-2407.21131».isMutualControlDiffSol_iff_fixedPoint`, and the connection to Section
  1's `IsAbstractMutualControlSol` via
  `Papers.«arxiv-2407.21131».isAbstractMutualControlSol_iff_isMutualControlDiffSol`.

## Paper correspondence

* `main.tex` lines 291–304 (Section 1.1 Bielecki norms): `ProbabilityTheory.bieleckiNorm`,
  `ProbabilityTheory.bieleckiNorm_zero_weight`, `ProbabilityTheory.bieleckiNorm_le_norm`,
  `ProbabilityTheory.exp_neg_mul_norm_le_bieleckiNorm`, `bieleckiBall`.
* `main.tex` lines 334–344 (Euclidean norms, $S_A(t) = e^{-tA}$, and $C_A$): `semigroupCLM`,
  `exists_semigroupCLM_bound`, `norm_semigroupCLM_apply_le`.
* `main.tex` lines 221–266 and 660–749 (system `\eqref{se}`–`\eqref{cc0}`,
  `\eqref{semi-observability}`–`\eqref{cc1}`, operators `(N₁, N₂)`, and Lemma `\label{lms}`):
  `controlPathSet`, `IsMutualControlDiffSol`, `IsMutualControlMildSol`, `opN₁`, `opN₂`,
  `isMutualControlDiffSol_iff_isMutualControlMildSol`,
  `isMutualControlMildSol_iff_fixedPoint`, `isMutualControlDiffSol_iff_fixedPoint`,
  `isAbstractMutualControlSol_iff_isMutualControlDiffSol`.
-/

@[expose] public section

namespace Papers.arxiv_2407_21131

open Filter MeasureTheory Real Set Topology

section Semigroup

open scoped Matrix RealInnerProductSpace

/-- Matrix exponential semigroup `S_A(t) = exp(-t A)` acting as a continuous linear endomorphism
on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def semigroupCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  NormedSpace.exp ((-t) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)

/-- Definitional equation for `Papers.«arxiv-2407.21131».semigroupCLM`. -/
lemma semigroupCLM_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    semigroupCLM A t = NormedSpace.exp ((-t) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) := rfl

/-- At `t = 0`, `semigroupCLM A 0 = 1`. -/
@[simp, grind =] lemma semigroupCLM_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    semigroupCLM A 0 = 1 := by
  simp [semigroupCLM]

/-- Group law `S_A(t + s) = S_A(t) * S_A(s)`. -/
theorem semigroupCLM_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) :
    semigroupCLM A (t + s) = semigroupCLM A t * semigroupCLM A s := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hcomm : Commute ((-t) • L) ((-s) • L) := by
    ext1 v
    change (-t) • L ((-s) • L v) = (-s) • L ((-t) • L v)
    simp only [map_smul, smul_smul, mul_comm (-t) (-s)]
  have h1 := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
    ((NormedSpace.expSeries_radius_eq_top ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).symm ▸ edist_lt_top _ _)
  have hadd : (-t) • L + (-s) • L = (-(t + s)) • L := by
    rw [← add_smul, show -t + -s = -(t + s) by ring]
  rw [hadd] at h1
  exact h1

/-- Group composition law `S_A(t + s) v = S_A(t) (S_A(s) v)`. -/
theorem semigroupCLM_add_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    semigroupCLM A (t + s) v = semigroupCLM A t (semigroupCLM A s v) := by
  rw [semigroupCLM_add]
  rfl

/-- Difference semigroup identity `S_A(t - s) = S_A(t) * S_A(-s)`. -/
theorem semigroupCLM_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) :
    semigroupCLM A (t - s) = semigroupCLM A t * semigroupCLM A (-s) := by
  rw [sub_eq_add_neg, semigroupCLM_add]

/-- Difference semigroup application `S_A(t - s) v = S_A(t) (S_A(-s) v)`. -/
theorem semigroupCLM_sub_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    semigroupCLM A (t - s) v = semigroupCLM A t (semigroupCLM A (-s) v) := by
  rw [semigroupCLM_sub]
  rfl

/-- Inverse identity `S_A(t) (S_A(-t) v) = v`. -/
@[simp, grind =] theorem semigroupCLM_apply_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : semigroupCLM A t (semigroupCLM A (-t) v) = v := by
  rw [← semigroupCLM_add_apply, add_neg_cancel, semigroupCLM_zero]
  rfl

/-- Inverse identity `S_A(-t) (S_A(t) v) = v`. -/
@[simp, grind =] theorem semigroupCLM_neg_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : semigroupCLM A (-t) (semigroupCLM A t v) = v := by
  rw [← semigroupCLM_add_apply, neg_add_cancel, semigroupCLM_zero]
  rfl

/-- Operator derivative `d/dt S_A(t) = -(Matrix.toEuclideanCLM A * S_A(t))`. -/
theorem hasDerivAt_semigroupCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (semigroupCLM A) (-(Matrix.toEuclideanCLM (𝕜 := ℝ) A * semigroupCLM A t)) t := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • L))
      (L * NormedSpace.exp ((-t) • L)) (-t) :=
    hasDerivAt_exp_smul_const' L (-t)
  have h2 := h1.scomp t (hasDerivAt_neg t)
  change HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • L)) _ t
  exact h2.congr_deriv (by simp [L, semigroupCLM_def])

/-- Vector-valued derivative `d/dt (S_A(t) v) = -(Matrix.toEuclideanCLM A (S_A(t) v))`. -/
theorem hasDerivAt_semigroupCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s : ℝ ↦ semigroupCLM A s v)
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ) A (semigroupCLM A t v))) t := by
  simpa using (hasDerivAt_semigroupCLM A t).clm_apply (hasDerivAt_const t v)

/-- Continuity of `t ↦ semigroupCLM A t`. -/
@[fun_prop] theorem continuous_semigroupCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (semigroupCLM A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_semigroupCLM A t).continuousAt

/-- Joint continuity of `(t, v) ↦ semigroupCLM A t v`. -/
@[fun_prop] theorem continuous_uncurry_semigroupCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ semigroupCLM A p.1 p.2) :=
  ((continuous_semigroupCLM A).comp continuous_fst).clm_apply continuous_snd

/-- Existence of an operator-norm bound `C_A` for `S_A(t)` over `t ∈ [-T, T]`. -/
theorem exists_semigroupCLM_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    ∃ C_A : ℝ, ∀ t ∈ Icc (-T) T, ‖semigroupCLM A t‖ ≤ C_A := by
  have hc : Continuous fun t : ℝ ↦ ‖semigroupCLM A t‖ :=
    (continuous_norm (E := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).comp
      (continuous_semigroupCLM A)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun t ht ↦ by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hC t ht⟩

/-- Every upper bound `C_A` of `‖S_A(t)‖` on `[-T, T]` (`T ≥ 0`) is nonnegative. -/
theorem nonneg_of_semigroupCLM_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {T C_A : ℝ}
    (hT : 0 ≤ T) (hCA : ∀ t ∈ Icc (-T) T, ‖semigroupCLM A t‖ ≤ C_A) : 0 ≤ C_A :=
  (norm_nonneg (semigroupCLM A 0)).trans (hCA 0 ⟨neg_nonpos.mpr hT, hT⟩)

/-- Vector bound `‖S_A(t) v‖ ≤ C_A * ‖v‖` for `t ∈ [-T, T]`. -/
theorem norm_semigroupCLM_apply_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {T C_A : ℝ}
    (hCA : ∀ t ∈ Icc (-T) T, ‖semigroupCLM A t‖ ≤ C_A) {t : ℝ} (ht : t ∈ Icc (-T) T)
    (v : EuclideanSpace ℝ (Fin n)) : ‖semigroupCLM A t v‖ ≤ C_A * ‖v‖ :=
  ((semigroupCLM A t).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hCA t ht) (norm_nonneg v))

/-- Vector norm domination `‖v‖ ≤ C_A * ‖v‖` valid for all `n : ℕ` when `0 ≤ T`. -/
theorem norm_le_mul_of_semigroupCLM_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {T C_A : ℝ}
    (hT : 0 ≤ T) (hCA : ∀ t ∈ Icc (-T) T, ‖semigroupCLM A t‖ ≤ C_A)
    (v : EuclideanSpace ℝ (Fin n)) : ‖v‖ ≤ C_A * ‖v‖ := by
  simpa using norm_semigroupCLM_apply_le hCA ⟨neg_nonpos.mpr hT, hT⟩ v

/-- Operator norm bound `‖S_A(t)‖ ≤ 1` for skew-symmetric matrices `Aᵀ = -A`. -/
theorem norm_semigroupCLM_le_one_of_transpose_eq_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hskew : Aᵀ = -A) (t : ℝ) : ‖semigroupCLM A t‖ ≤ 1 := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hinner : ∀ v : EuclideanSpace ℝ (Fin n), ⟪v, L v⟫ = 0 := fun v ↦ by
    rw [Matrix.inner_toEuclideanCLM]
    have hdot : v.ofLp ⬝ᵥ A *ᵥ v.ofLp = -(v.ofLp ⬝ᵥ A *ᵥ v.ofLp) := by
      calc v.ofLp ⬝ᵥ A *ᵥ v.ofLp
          = v.ofLp ᵥ* A ⬝ᵥ v.ofLp := (Matrix.dotProduct_mulVec v.ofLp A v.ofLp)
        _ = (Aᵀ *ᵥ v.ofLp) ⬝ᵥ v.ofLp := by rw [← Matrix.mulVec_transpose]
        _ = (-A *ᵥ v.ofLp) ⬝ᵥ v.ofLp := by rw [hskew]
        _ = -(v.ofLp ⬝ᵥ A *ᵥ v.ofLp) := by
          rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ semigroupCLM A s v
  have hsq : ∀ s : ℝ, HasDerivAt (fun r ↦ ‖φ r‖ ^ 2) 0 s := fun s ↦ by
    have h0 : ⟪φ s, Matrix.toEuclideanCLM (𝕜 := ℝ) A (φ s)⟫ = 0 := hinner (φ s)
    simpa [φ, inner_neg_right, h0] using (hasDerivAt_semigroupCLM_apply A s v).norm_sq
  have hconst : ‖φ t‖ ^ 2 = ‖φ 0‖ ^ 2 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hsq s).differentiableAt) (fun s ↦ (hsq s).deriv) t 0
  have h0 : φ 0 = v := by simp [φ]
  rw [h0] at hconst
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hconst.le

end Semigroup

section BieleckiControlSpace

open ProbabilityTheory

/-- Affine subspace `C_β([0, T]; E) = { y ∈ C([0, T]; E) | y(0) = β }`. -/
def controlPathSet {E : Type*} [TopologicalSpace E] (T : ℝ) (hT : 0 ≤ T) (β : E) :
    Set C(Icc (0 : ℝ) T, E) :=
  {y | y ⟨0, le_rfl, hT⟩ = β}

/-- Definitional equation for `Papers.«arxiv-2407.21131».controlPathSet`. -/
lemma controlPathSet_def {E : Type*} [TopologicalSpace E] (T : ℝ) (hT : 0 ≤ T) (β : E) :
    controlPathSet T hT β = {y | y ⟨0, le_rfl, hT⟩ = β} := rfl

/-- Membership characterization for `Papers.«arxiv-2407.21131».controlPathSet`. -/
@[simp, grind =] lemma mem_controlPathSet_iff {E : Type*} [TopologicalSpace E] (T : ℝ)
    (hT : 0 ≤ T) (β : E) (y : C(Icc (0 : ℝ) T, E)) :
    y ∈ controlPathSet T hT β ↔ y ⟨0, le_rfl, hT⟩ = β := Iff.rfl

/-- `C_β([0, T]; E)` is closed in `C([0, T]; E)`. -/
theorem isClosed_controlPathSet {E : Type*} [TopologicalSpace E] [T2Space E] (T : ℝ) (hT : 0 ≤ T)
    (β : E) : IsClosed (controlPathSet T hT β) := by
  rw [controlPathSet_def]
  exact isClosed_singleton.preimage (continuous_eval_const (⟨0, le_rfl, hT⟩ : Icc (0 : ℝ) T))

/-- `C_β([0, T]; E)` is convex in `C([0, T]; E)`. -/
theorem convex_controlPathSet {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (T : ℝ) (hT : 0 ≤ T) (β : E) :
    Convex ℝ (controlPathSet T hT β) := by
  intro x hx y hy a b _ _ hab
  simp only [mem_controlPathSet_iff] at hx hy ⊢
  change a • x ⟨0, le_rfl, hT⟩ + b • y ⟨0, le_rfl, hT⟩ = β
  rw [hx, hy, ← add_smul, hab, one_smul]

/-- The constant path `t ↦ β` belongs to `C_β([0, T]; E)`. -/
theorem const_mem_controlPathSet {E : Type*} [TopologicalSpace E] (T : ℝ) (hT : 0 ≤ T)
    (β : E) : ContinuousMap.const (Icc (0 : ℝ) T) β ∈ controlPathSet T hT β := rfl

/-- Bielecki rescaling preserves membership in `C_β([0, T]; E)` because `exp(-θ * 0) = 1`. -/
theorem bieleckiRescale_mem_controlPathSet_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (θ T : ℝ) (hT : 0 ≤ T) (β : E)
    (y : C(Icc (0 : ℝ) T, E)) :
    bieleckiRescale E θ T y ∈ controlPathSet T hT β ↔ y ∈ controlPathSet T hT β := by
  simp [mem_controlPathSet_iff]

/-- Inverse Bielecki rescaling preserves membership in `C_β([0, T]; E)`. -/
theorem bieleckiRescale_symm_mem_controlPathSet_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (θ T : ℝ) (hT : 0 ≤ T) (β : E)
    (w : C(Icc (0 : ℝ) T, E)) :
    (bieleckiRescale E θ T).symm w ∈ controlPathSet T hT β ↔ w ∈ controlPathSet T hT β := by
  simp [mem_controlPathSet_iff]

/-- Closed ball `{ y ∈ C([0, T]; E) | ‖y‖_θ ≤ R }` in the Bielecki norm. -/
def bieleckiBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ T R : ℝ) :
    Set C(Icc (0 : ℝ) T, E) :=
  {y | bieleckiNorm θ T y ≤ R}

/-- Definitional equation for `Papers.«arxiv-2407.21131».bieleckiBall`. -/
lemma bieleckiBall_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (θ T R : ℝ) :
    bieleckiBall (E := E) θ T R = {y | bieleckiNorm θ T y ≤ R} := rfl

/-- Membership characterization for `Papers.«arxiv-2407.21131».bieleckiBall`. -/
@[simp, grind =] lemma mem_bieleckiBall_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ T R : ℝ) (y : C(Icc (0 : ℝ) T, E)) :
    y ∈ bieleckiBall θ T R ↔ bieleckiNorm θ T y ≤ R := Iff.rfl

/-- Preimage characterization `bieleckiBall θ T R = (bieleckiRescale E θ T) ⁻¹' closedBall 0 R`.
-/
theorem bieleckiBall_eq_preimage (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ T R : ℝ) :
    bieleckiBall (E := E) θ T R = (bieleckiRescale E θ T) ⁻¹' Metric.closedBall 0 R := by
  ext y
  simp only [mem_bieleckiBall_iff, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
    bieleckiNorm_def]

/-- `bieleckiBall θ T R` is closed in `C([0, T]; E)`. -/
theorem isClosed_bieleckiBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ T R : ℝ) : IsClosed (bieleckiBall (E := E) θ T R) := by
  rw [bieleckiBall_eq_preimage E θ T R]
  exact Metric.isClosed_closedBall.preimage (bieleckiRescale E θ T).continuous

/-- `bieleckiBall θ T R` is convex in `C([0, T]; E)`. -/
theorem convex_bieleckiBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ T R : ℝ) : Convex ℝ (bieleckiBall (E := E) θ T R) := by
  rw [bieleckiBall_eq_preimage E θ T R]
  exact (convex_closedBall (0 : C(Icc (0 : ℝ) T, E)) R).linear_preimage
    (bieleckiRescale E θ T).toLinearMap

/-- Pointwise bound `‖y t‖ ≤ exp(θ * T) * R` on `bieleckiBall θ T R` when `0 ≤ θ`. -/
theorem norm_apply_le_exp_mul_of_mem_bieleckiBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {θ T R : ℝ} (hθ : 0 ≤ θ) {y : C(Icc (0 : ℝ) T, E)}
    (hy : y ∈ bieleckiBall θ T R) (t : Icc (0 : ℝ) T) :
    ‖y t‖ ≤ Real.exp (θ * T) * R := by
  calc ‖y t‖ ≤ Real.exp (θ * (t : ℝ)) * bieleckiNorm θ T y :=
        norm_apply_le_exp_mul_bieleckiNorm θ T y t
    _ ≤ Real.exp (θ * T) * R :=
        mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hθ)) hy
          (bieleckiNorm_nonneg θ T y) (Real.exp_pos _).le

/-- Uniform norm bound on `bieleckiBall θ T R` when `0 ≤ θ`. -/
theorem norm_le_exp_mul_of_mem_bieleckiBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {θ T R : ℝ} (hθ : 0 ≤ θ) (hR : 0 ≤ R) {y : C(Icc (0 : ℝ) T, E)}
    (hy : y ∈ bieleckiBall θ T R) : ‖y‖ ≤ Real.exp (θ * T) * R :=
  (ContinuousMap.norm_le y (mul_nonneg (Real.exp_pos _).le hR)).mpr
    (norm_apply_le_exp_mul_of_mem_bieleckiBall hθ hy)

/-- `bieleckiBall θ T R` is bounded in `C([0, T]; E)` when `0 ≤ θ`. -/
theorem isBounded_bieleckiBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ T R : ℝ} (hθ : 0 ≤ θ) : Bornology.IsBounded (bieleckiBall (E := E) θ T R) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max 0 (Real.exp (θ * T) * R), ?_⟩
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (ContinuousMap.norm_le y (le_max_left _ _)).mpr fun t ↦ ?_
  exact (norm_apply_le_exp_mul_of_mem_bieleckiBall hθ hy t).trans (le_max_right _ _)

/-- The constant path `t ↦ β` lies in `bieleckiBall θ T R` when `0 ≤ θ` and `‖β‖ ≤ R`. -/
theorem const_mem_bieleckiBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ T R : ℝ} (hθ : 0 ≤ θ) {β : E} (hβ : ‖β‖ ≤ R) :
    ContinuousMap.const (Icc (0 : ℝ) T) β ∈ bieleckiBall θ T R := by
  have hR : 0 ≤ R := (norm_nonneg β).trans hβ
  rw [mem_bieleckiBall_iff, bieleckiNorm_le_iff hR]
  intro t
  simp only [ContinuousMap.const_apply]
  exact (mul_le_of_le_one_left (norm_nonneg β)
    (Real.exp_le_one_iff.mpr (by nlinarith [t.2.1]))).trans hβ

/-- Ball `B_R = { y ∈ C_β([0, T]; E) | ‖y‖_θ ≤ R }` inside `C_β([0, T]; E)`. -/
def controlBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ T : ℝ) (hT : 0 ≤ T)
    (β : E) (R : ℝ) : Set C(Icc (0 : ℝ) T, E) :=
  controlPathSet T hT β ∩ bieleckiBall θ T R

/-- Definitional equation for `Papers.«arxiv-2407.21131».controlBall`. -/
lemma controlBall_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ T : ℝ)
    (hT : 0 ≤ T) (β : E) (R : ℝ) :
    controlBall θ T hT β R = controlPathSet T hT β ∩ bieleckiBall θ T R := rfl

/-- Membership characterization for `Papers.«arxiv-2407.21131».controlBall`. -/
@[simp, grind =] lemma mem_controlBall_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ T : ℝ) (hT : 0 ≤ T) (β : E) (R : ℝ) (y : C(Icc (0 : ℝ) T, E)) :
    y ∈ controlBall θ T hT β R ↔ y ⟨0, le_rfl, hT⟩ = β ∧ bieleckiNorm θ T y ≤ R := Iff.rfl

/-- `controlBall θ T hT β R` is closed in `C([0, T]; E)`. -/
theorem isClosed_controlBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ T : ℝ) (hT : 0 ≤ T) (β : E) (R : ℝ) : IsClosed (controlBall θ T hT β R) :=
  (isClosed_controlPathSet T hT β).inter (isClosed_bieleckiBall θ T R)

/-- `controlBall θ T hT β R` is convex in `C([0, T]; E)`. -/
theorem convex_controlBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ T : ℝ) (hT : 0 ≤ T) (β : E) (R : ℝ) : Convex ℝ (controlBall θ T hT β R) :=
  (convex_controlPathSet T hT β).inter (convex_bieleckiBall θ T R)

/-- `controlBall θ T hT β R` is bounded in `C([0, T]; E)` when `0 ≤ θ`. -/
theorem isBounded_controlBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ T : ℝ} (hθ : 0 ≤ θ) (hT : 0 ≤ T) (β : E) (R : ℝ) :
    Bornology.IsBounded (controlBall θ T hT β R) :=
  (isBounded_bieleckiBall (E := E) hθ).subset Set.inter_subset_right

/-- The constant path `t ↦ β` lies in `controlBall θ T hT β R` when `0 ≤ θ` and `‖β‖ ≤ R`. -/
theorem const_mem_controlBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ T R : ℝ} (hθ : 0 ≤ θ) (hT : 0 ≤ T) {β : E} (hβ : ‖β‖ ≤ R) :
    ContinuousMap.const (Icc (0 : ℝ) T) β ∈ controlBall θ T hT β R :=
  ⟨const_mem_controlPathSet T hT β, const_mem_bieleckiBall hθ hβ⟩

end BieleckiControlSpace

section MutualControlFormulation

/-- Classical $C^1$ solution `(x, y)` to the coupled semilinear differential mutual control problem
`x' + A x = f(x, y)`, `y' + B y = g(x, y)` on `[0, T]` with initial condition `y(0) = β` and
terminal coupling `x(T) = k • y(T)`. -/
def IsMutualControlDiffSol {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T k : ℝ) (hT : 0 < T) (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) : Prop :=
  y ∈ controlPathSet T hT.le β ∧
    x ⟨T, hT.le, le_rfl⟩ = k • y ⟨T, hT.le, le_rfl⟩ ∧
    (∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun s ↦ x (projIcc 0 T hT.le s))
        (-(Matrix.toEuclideanCLM (𝕜 := ℝ) A (x ⟨t, ht⟩)) + f (x ⟨t, ht⟩, y ⟨t, ht⟩))
        (Icc 0 T) t) ∧
    (∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun s ↦ y (projIcc 0 T hT.le s))
        (-(Matrix.toEuclideanCLM (𝕜 := ℝ) B (y ⟨t, ht⟩)) + g (x ⟨t, ht⟩, y ⟨t, ht⟩))
        (Icc 0 T) t)

/-- Definitional equation for `Papers.«arxiv-2407.21131».IsMutualControlDiffSol`. -/
lemma isMutualControlDiffSol_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T k : ℝ) (hT : 0 < T) (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    IsMutualControlDiffSol A B f g T k hT β x y =
      (y ∈ controlPathSet T hT.le β ∧
        x ⟨T, hT.le, le_rfl⟩ = k • y ⟨T, hT.le, le_rfl⟩ ∧
        (∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
          HasDerivWithinAt (fun s ↦ x (projIcc 0 T hT.le s))
            (-(Matrix.toEuclideanCLM (𝕜 := ℝ) A (x ⟨t, ht⟩)) + f (x ⟨t, ht⟩, y ⟨t, ht⟩))
            (Icc 0 T) t) ∧
        (∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
          HasDerivWithinAt (fun s ↦ y (projIcc 0 T hT.le s))
            (-(Matrix.toEuclideanCLM (𝕜 := ℝ) B (y ⟨t, ht⟩)) + g (x ⟨t, ht⟩, y ⟨t, ht⟩))
            (Icc 0 T) t)) := rfl

/-- Definitional characterization of `Papers.«arxiv-2407.21131».IsMutualControlDiffSol`. -/
@[simp, grind =] lemma isMutualControlDiffSol_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T k : ℝ) (hT : 0 < T) (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    IsMutualControlDiffSol A B f g T k hT β x y ↔
      y ∈ controlPathSet T hT.le β ∧
        x ⟨T, hT.le, le_rfl⟩ = k • y ⟨T, hT.le, le_rfl⟩ ∧
        (∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
          HasDerivWithinAt (fun s ↦ x (projIcc 0 T hT.le s))
            (-(Matrix.toEuclideanCLM (𝕜 := ℝ) A (x ⟨t, ht⟩)) + f (x ⟨t, ht⟩, y ⟨t, ht⟩))
            (Icc 0 T) t) ∧
        (∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
          HasDerivWithinAt (fun s ↦ y (projIcc 0 T hT.le s))
            (-(Matrix.toEuclideanCLM (𝕜 := ℝ) B (y ⟨t, ht⟩)) + g (x ⟨t, ht⟩, y ⟨t, ht⟩))
            (Icc 0 T) t) := Iff.rfl

/-- Mild integral solution `(x, y)` on `[0, T]` with `y(0) = β`, variation-of-constants integral
identities for `x` and `y` via `semigroupCLM`, and the coupled initial-state formula `x(0)`. -/
def IsMutualControlMildSol {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T k : ℝ) (hT : 0 < T) (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) : Prop :=
  y ∈ controlPathSet T hT.le β ∧
    (∀ t : Icc (0 : ℝ) T,
      x t = semigroupCLM A (t : ℝ) (x ⟨0, le_rfl, hT.le⟩) +
        ∫ s in (0 : ℝ)..(t : ℝ),
          semigroupCLM A ((t : ℝ) - s)
            (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))) ∧
    (∀ t : Icc (0 : ℝ) T,
      y t = semigroupCLM B (t : ℝ) β +
        ∫ s in (0 : ℝ)..(t : ℝ),
          semigroupCLM B ((t : ℝ) - s)
            (g (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))) ∧
    x ⟨0, le_rfl, hT.le⟩ =
      k • semigroupCLM A (-T) (semigroupCLM B T β) +
      k • (∫ s in (0 : ℝ)..T,
        semigroupCLM A (-T) (semigroupCLM B (T - s)
          (g (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))))) -
      ∫ s in (0 : ℝ)..T,
        semigroupCLM A (-s) (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))

/-- Definitional equation for `Papers.«arxiv-2407.21131».IsMutualControlMildSol`. -/
lemma isMutualControlMildSol_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T k : ℝ) (hT : 0 < T) (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    IsMutualControlMildSol A B f g T k hT β x y =
      (y ∈ controlPathSet T hT.le β ∧
        (∀ t : Icc (0 : ℝ) T,
          x t = semigroupCLM A (t : ℝ) (x ⟨0, le_rfl, hT.le⟩) +
            ∫ s in (0 : ℝ)..(t : ℝ),
              semigroupCLM A ((t : ℝ) - s)
                (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))) ∧
        (∀ t : Icc (0 : ℝ) T,
          y t = semigroupCLM B (t : ℝ) β +
            ∫ s in (0 : ℝ)..(t : ℝ),
              semigroupCLM B ((t : ℝ) - s)
                (g (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))) ∧
        x ⟨0, le_rfl, hT.le⟩ =
          k • semigroupCLM A (-T) (semigroupCLM B T β) +
          k • (∫ s in (0 : ℝ)..T,
            semigroupCLM A (-T) (semigroupCLM B (T - s)
              (g (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))))) -
          ∫ s in (0 : ℝ)..T,
            semigroupCLM A (-s)
              (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))) := rfl

/-- Raw integral evaluation formula `N₁(x, y)(t)` extended to `t : ℝ` via projection to `[0, T]`.
-/
noncomputable def opN₁Value {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T k : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  k • semigroupCLM A (t - T) (semigroupCLM B T β) +
    k • (∫ s in (0 : ℝ)..T,
      semigroupCLM A (t - T) (semigroupCLM B (T - s)
        (g (x (projIcc 0 T hT s), y (projIcc 0 T hT s))))) -
    ∫ s in t..T,
      semigroupCLM A (t - s) (f (x (projIcc 0 T hT s), y (projIcc 0 T hT s)))

/-- Definitional equation for `Papers.«arxiv-2407.21131».opN₁Value`. -/
lemma opN₁Value_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T k : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    opN₁Value A B f g T k hT β x y t =
      k • semigroupCLM A (t - T) (semigroupCLM B T β) +
        k • (∫ s in (0 : ℝ)..T,
          semigroupCLM A (t - T) (semigroupCLM B (T - s)
            (g (x (projIcc 0 T hT s), y (projIcc 0 T hT s))))) -
        ∫ s in t..T,
          semigroupCLM A (t - s) (f (x (projIcc 0 T hT s), y (projIcc 0 T hT s))) := rfl

/-- Raw integral evaluation formula `N₂(x, y)(t)` extended to `t : ℝ` via projection to `[0, T]`.
-/
noncomputable def opN₂Value {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  semigroupCLM B t β +
    ∫ s in (0 : ℝ)..t,
      semigroupCLM B (t - s) (g (x (projIcc 0 T hT s), y (projIcc 0 T hT s)))

/-- Definitional equation for `Papers.«arxiv-2407.21131».opN₂Value`. -/
lemma opN₂Value_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    opN₂Value B g T hT β x y t =
      semigroupCLM B t β +
        ∫ s in (0 : ℝ)..t,
          semigroupCLM B (t - s) (g (x (projIcc 0 T hT s), y (projIcc 0 T hT s))) := rfl

/-- Initial value `opN₂Value ... 0 = β`. -/
@[simp, grind =] lemma opN₂Value_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    opN₂Value B g T hT β x y 0 = β := by
  simp [opN₂Value_def]

/-- Factorizing `S_A(t - T)` and `S_A(t)` outside the integrals in `opN₁Value`. -/
theorem opN₁Value_eq_factorized {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) (T k : ℝ) (hT : 0 ≤ T)
    (β : EuclideanSpace ℝ (Fin n)) (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)))
    (t : ℝ) :
    opN₁Value A B f g T k hT β x y t =
      k • semigroupCLM A (t - T) (opN₂Value B g T hT β x y T) -
        semigroupCLM A t
          (∫ s in t..T,
            semigroupCLM A (-s) (f (x (projIcc 0 T hT s), y (projIcc 0 T hT s)))) := by
  have hint_g : IntervalIntegrable (fun s ↦ semigroupCLM B (T - s)
      (g (x (projIcc 0 T hT s), y (projIcc 0 T hT s)))) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  have hint_f : IntervalIntegrable (fun s ↦ semigroupCLM A (-s)
      (f (x (projIcc 0 T hT s), y (projIcc 0 T hT s)))) volume t T :=
    Continuous.intervalIntegrable (by fun_prop) t T
  have h1 : (∫ s in (0 : ℝ)..T, semigroupCLM A (t - T) (semigroupCLM B (T - s)
      (g (x (projIcc 0 T hT s), y (projIcc 0 T hT s))))) =
      semigroupCLM A (t - T) (∫ s in (0 : ℝ)..T, semigroupCLM B (T - s)
        (g (x (projIcc 0 T hT s), y (projIcc 0 T hT s)))) :=
    (semigroupCLM A (t - T)).intervalIntegral_comp_comm hint_g
  have h2 : (∫ s in t..T, semigroupCLM A (t - s)
      (f (x (projIcc 0 T hT s), y (projIcc 0 T hT s)))) =
      semigroupCLM A t (∫ s in t..T, semigroupCLM A (-s)
        (f (x (projIcc 0 T hT s), y (projIcc 0 T hT s)))) := by
    rw [← (semigroupCLM A t).intervalIntegral_comp_comm hint_f]
    exact intervalIntegral.integral_congr fun s _ ↦ semigroupCLM_sub_apply A t s _
  rw [opN₁Value_def, opN₂Value_def, h1, h2, map_add, smul_add]

/-- Factorizing `S_B(t)` outside the integral in `opN₂Value`. -/
theorem opN₂Value_eq_factorized {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Continuous g) (T : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    opN₂Value B g T hT β x y t =
      semigroupCLM B t (β +
        ∫ s in (0 : ℝ)..t,
          semigroupCLM B (-s) (g (x (projIcc 0 T hT s), y (projIcc 0 T hT s)))) := by
  have hint_g : IntervalIntegrable (fun s ↦ semigroupCLM B (-s)
      (g (x (projIcc 0 T hT s), y (projIcc 0 T hT s)))) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have h1 : (∫ s in (0 : ℝ)..t, semigroupCLM B (t - s)
      (g (x (projIcc 0 T hT s), y (projIcc 0 T hT s)))) =
      semigroupCLM B t (∫ s in (0 : ℝ)..t, semigroupCLM B (-s)
        (g (x (projIcc 0 T hT s), y (projIcc 0 T hT s)))) := by
    rw [← (semigroupCLM B t).intervalIntegral_comp_comm hint_g]
    exact intervalIntegral.integral_congr fun s _ ↦ semigroupCLM_sub_apply B t s _
  rw [opN₂Value_def, h1, map_add]

/-- Smooth differentiability `d/dt N₁(x, y)(t) = -A N₁(x, y)(t) + f(x(t), y(t))` on `ℝ`. -/
theorem hasDerivAt_opN₁Value {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) (T k : ℝ) (hT : 0 ≤ T)
    (β : EuclideanSpace ℝ (Fin n)) (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)))
    (t : ℝ) :
    HasDerivAt (opN₁Value A B f g T k hT β x y)
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ) A (opN₁Value A B f g T k hT β x y t)) +
        f (x (projIcc 0 T hT t), y (projIcc 0 T hT t))) t := by
  let v₂ : EuclideanSpace ℝ (Fin n) := opN₂Value B g T hT β x y T
  let φ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ semigroupCLM A (-s) (f (x (projIcc 0 T hT s), y (projIcc 0 T hT s)))
  have hφ_cont : Continuous φ := by fun_prop
  have hd_left : HasDerivAt (fun r : ℝ ↦ ∫ s in r..T, φ s) (-φ t) t :=
    intervalIntegral.integral_hasDerivAt_left (hφ_cont.intervalIntegrable t T)
      (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hφ_cont.continuousAt
  have hd_A1 : HasDerivAt (fun r : ℝ ↦ semigroupCLM A (r - T) v₂)
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ) A (semigroupCLM A (t - T) v₂))) t := by
    have hshift : HasDerivAt (fun r : ℝ ↦ r - T) 1 t := (hasDerivAt_id t).sub_const T
    have hcomp := (hasDerivAt_semigroupCLM A (t - T)).scomp t hshift
    simpa using hcomp.clm_apply (hasDerivAt_const t v₂)
  have hd_A2 : HasDerivAt (fun r : ℝ ↦ semigroupCLM A r (∫ s in r..T, φ s))
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ) A (semigroupCLM A t (∫ s in t..T, φ s))) +
        semigroupCLM A t (-φ t)) t := by
    simpa using (hasDerivAt_semigroupCLM A t).clm_apply hd_left
  have hd_comb := (hd_A1.const_smul k).sub hd_A2
  have hfun_eq : (fun r ↦ k • semigroupCLM A (r - T) v₂ -
      semigroupCLM A r (∫ s in r..T, φ s)) = opN₁Value A B f g T k hT β x y := by
    ext1 r
    exact (opN₁Value_eq_factorized A B hf hg T k hT β x y r).symm
  have hd' := hd_comb.congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ (congr_fun hfun_eq r).symm)
  refine hd'.congr_deriv ?_
  have hSt : semigroupCLM A t (-φ t) = -f (x (projIcc 0 T hT t), y (projIcc 0 T hT t)) := by
    rw [map_neg]
    dsimp [φ]
    rw [semigroupCLM_apply_neg]
  rw [opN₁Value_eq_factorized A B hf hg T k hT β x y t, hSt]
  dsimp only [v₂, φ]
  simp only [map_sub, map_smul, smul_neg]
  abel

/-- Smooth differentiability `d/dt N₂(x, y)(t) = -B N₂(x, y)(t) + g(x(t), y(t))` on `ℝ`. -/
theorem hasDerivAt_opN₂Value {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Continuous g) (T : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    HasDerivAt (opN₂Value B g T hT β x y)
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ) B (opN₂Value B g T hT β x y t)) +
        g (x (projIcc 0 T hT t), y (projIcc 0 T hT t))) t := by
  let ψ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ semigroupCLM B (-s) (g (x (projIcc 0 T hT s), y (projIcc 0 T hT s)))
  have hψ_cont : Continuous ψ := by fun_prop
  have hd_right : HasDerivAt (fun r : ℝ ↦ β + ∫ s in (0 : ℝ)..r, ψ s) (ψ t) t := by
    have h0 := intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 t)
      (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hψ_cont.continuousAt
    have hsum := (hasDerivAt_const t β).add h0
    exact hsum.congr_deriv (zero_add _)
  have hd_comb := (hasDerivAt_semigroupCLM B t).clm_apply hd_right
  have hfun_eq : (fun r ↦ semigroupCLM B r (β + ∫ s in (0 : ℝ)..r, ψ s)) =
      opN₂Value B g T hT β x y := by
    ext1 r
    exact (opN₂Value_eq_factorized B hg T hT β x y r).symm
  rw [hfun_eq] at hd_comb
  refine hd_comb.congr_deriv ?_
  have hSt : semigroupCLM B t (ψ t) = g (x (projIcc 0 T hT t), y (projIcc 0 T hT t)) := by
    dsimp [ψ]
    exact semigroupCLM_apply_neg B t _
  rw [opN₂Value_eq_factorized B hg T hT β x y t, hSt]
  rfl

/-- Continuity in `t` of `opN₁Value`. -/
@[fun_prop] theorem continuous_opN₁Value {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) (T k : ℝ) (hT : 0 ≤ T)
    (β : EuclideanSpace ℝ (Fin n)) (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    Continuous (opN₁Value A B f g T k hT β x y) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_opN₁Value A B hf hg T k hT β x y t).continuousAt

/-- Continuity in `t` of `opN₂Value`. -/
@[fun_prop] theorem continuous_opN₂Value {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Continuous g) (T : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    Continuous (opN₂Value B g T hT β x y) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_opN₂Value B hg T hT β x y t).continuousAt

/-- First integral fixed-point operator
`opN₁ : C([0, T]; ℝⁿ) × C([0, T]; ℝⁿ) → C([0, T]; ℝⁿ)`. -/
noncomputable def opN₁ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) (T k : ℝ) (hT : 0 ≤ T)
    (β : EuclideanSpace ℝ (Fin n))
    (p : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) ×
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) :=
  ⟨fun t ↦ opN₁Value A B f g T k hT β p.1 p.2 (t : ℝ),
    (continuous_opN₁Value A B hf hg T k hT β p.1 p.2).comp continuous_subtype_val⟩

/-- Definitional equation for `Papers.«arxiv-2407.21131».opN₁`. -/
lemma opN₁_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) (T k : ℝ) (hT : 0 ≤ T)
    (β : EuclideanSpace ℝ (Fin n))
    (p : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) ×
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    opN₁ A B hf hg T k hT β p =
      ⟨fun t ↦ opN₁Value A B f g T k hT β p.1 p.2 (t : ℝ),
        (continuous_opN₁Value A B hf hg T k hT β p.1 p.2).comp continuous_subtype_val⟩ := rfl

/-- Second integral fixed-point operator
`opN₂ : C([0, T]; ℝⁿ) × C([0, T]; ℝⁿ) → C([0, T]; ℝⁿ)`. -/
noncomputable def opN₂ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Continuous g) (T : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n))
    (p : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) ×
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) :=
  ⟨fun t ↦ opN₂Value B g T hT β p.1 p.2 (t : ℝ),
    (continuous_opN₂Value B hg T hT β p.1 p.2).comp continuous_subtype_val⟩

/-- Definitional equation for `Papers.«arxiv-2407.21131».opN₂`. -/
lemma opN₂_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Continuous g) (T : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n))
    (p : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) ×
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    opN₂ B hg T hT β p =
      ⟨fun t ↦ opN₂Value B g T hT β p.1 p.2 (t : ℝ),
        (continuous_opN₂Value B hg T hT β p.1 p.2).comp continuous_subtype_val⟩ := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2407.21131».opN₁`. -/
@[simp, grind =] lemma opN₁_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) (T k : ℝ) (hT : 0 ≤ T)
    (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) (t : Icc (0 : ℝ) T) :
    opN₁ A B hf hg T k hT β (x, y) t = opN₁Value A B f g T k hT β x y (t : ℝ) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2407.21131».opN₂`. -/
@[simp, grind =] lemma opN₂_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Continuous g) (T : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) (t : Icc (0 : ℝ) T) :
    opN₂ B hg T hT β (x, y) t = opN₂Value B g T hT β x y (t : ℝ) := rfl

/-- Initial condition `N₂(x, y)(0) = β`. -/
theorem opN₂_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Continuous g) (T : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    opN₂ B hg T hT β (x, y) ⟨0, le_rfl, hT⟩ = β := by
  simp [opN₂_apply]

/-- `N₂(x, y)` always lies in `C_β([0, T]; ℝⁿ)`. -/
theorem opN₂_mem_controlPathSet {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Continuous g) (T : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    opN₂ B hg T hT β (x, y) ∈ controlPathSet T hT β :=
  opN₂_zero B hg T hT β x y

/-- Terminal controllability identity `N₁(x, y)(T) = k • N₂(x, y)(T)`. -/
theorem opN₁_T_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) (T k : ℝ) (hT : 0 ≤ T)
    (β : EuclideanSpace ℝ (Fin n))
    (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    opN₁ A B hf hg T k hT β (x, y) ⟨T, hT, le_rfl⟩ =
      k • opN₂ B hg T hT β (x, y) ⟨T, hT, le_rfl⟩ := by
  simp only [opN₁_apply, opN₂_apply]
  rw [opN₁Value_eq_factorized A B hf hg T k hT β x y T]
  simp

private lemma hasDerivWithinAt_of_mild_integral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (u F : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)))
    (hmild : ∀ t : Icc (0 : ℝ) T, u t = semigroupCLM A (t : ℝ) (u ⟨0, le_rfl, hT⟩) +
      ∫ s in (0 : ℝ)..(t : ℝ), semigroupCLM A ((t : ℝ) - s) (F (projIcc 0 T hT s)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s ↦ u (projIcc 0 T hT s))
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ) A (u ⟨t, ht⟩)) + F ⟨t, ht⟩) (Icc 0 T) t := by
  let ψ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ semigroupCLM A (-s) (F (projIcc 0 T hT s))
  let G : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun r ↦ semigroupCLM A r (u ⟨0, le_rfl, hT⟩ + ∫ s in (0 : ℝ)..r, ψ s)
  have hψ_cont : Continuous ψ := by fun_prop
  have hd_int : HasDerivAt (fun r : ℝ ↦ u ⟨0, le_rfl, hT⟩ + ∫ s in (0 : ℝ)..r, ψ s) (ψ t) t := by
    have h0 := intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 t)
      (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hψ_cont.continuousAt
    exact ((hasDerivAt_const t (u ⟨0, le_rfl, hT⟩)).add h0).congr_deriv (zero_add _)
  have hd_G : HasDerivAt G
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ) A (G t)) + F (projIcc 0 T hT t)) t := by
    have hd := (hasDerivAt_semigroupCLM A t).clm_apply hd_int
    refine hd.congr_deriv ?_
    have hSt : semigroupCLM A t (ψ t) = F (projIcc 0 T hT t) := semigroupCLM_apply_neg A t _
    dsimp [G]
    rw [hSt]
    rfl
  have heq : EqOn G (fun s ↦ u (projIcc 0 T hT s)) (Icc 0 T) := fun r hr ↦ by
    dsimp only
    rw [projIcc_of_mem hT hr, hmild ⟨r, hr⟩]
    have hint : IntervalIntegrable ψ volume 0 r := hψ_cont.intervalIntegrable 0 r
    have hcomm := (semigroupCLM A r).intervalIntegral_comp_comm hint
    have hsub : (∫ s in (0 : ℝ)..r, semigroupCLM A (r - s) (F (projIcc 0 T hT s))) =
        semigroupCLM A r (∫ s in (0 : ℝ)..r, ψ s) := by
      rw [← hcomm]
      exact intervalIntegral.integral_congr fun s _ ↦ semigroupCLM_sub_apply A r s _
    dsimp [G]
    rw [map_add, hsub]
  have hGt : G t = u ⟨t, ht⟩ := by
    simpa only [projIcc_of_mem hT ht] using heq ht
  rw [hGt, projIcc_of_mem hT ht] at hd_G
  exact hd_G.hasDerivWithinAt.congr (fun s hs ↦ (heq hs).symm) (heq ht).symm

private lemma mild_integral_of_hasDerivWithinAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) (u F : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)))
    (hd : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun s ↦ u (projIcc 0 T hT.le s))
        (-(Matrix.toEuclideanCLM (𝕜 := ℝ) A (u ⟨t, ht⟩)) + F ⟨t, ht⟩) (Icc 0 T) t)
    (t : Icc (0 : ℝ) T) :
    u t = semigroupCLM A (t : ℝ) (u ⟨0, le_rfl, hT.le⟩) +
      ∫ s in (0 : ℝ)..(t : ℝ), semigroupCLM A ((t : ℝ) - s) (F (projIcc 0 T hT.le s)) := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ semigroupCLM A (-s) (u (projIcc 0 T hT.le s))
  let g' : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ semigroupCLM A (-s) (F (projIcc 0 T hT.le s))
  have hg_cont : Continuous g := by fun_prop
  have hg'_cont : Continuous g' := by fun_prop
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ), HasDerivAt g (g' s) s := by
    intro s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
    have hS : HasDerivAt (fun r : ℝ ↦ semigroupCLM A (-r))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A * semigroupCLM A (-s)) s := by
      have hc := (hasDerivAt_semigroupCLM A (-s)).scomp s (hasDerivAt_neg s)
      exact hc.congr_deriv (by simp)
    have hdu : HasDerivAt (fun r ↦ u (projIcc 0 T hT.le r))
        (-(Matrix.toEuclideanCLM (𝕜 := ℝ) A (u ⟨s, hsT⟩)) + F ⟨s, hsT⟩) s :=
      (hd s hsT).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le t.2.2))
    have hcomb := hS.clm_apply hdu
    refine hcomb.congr_deriv ?_
    have hcomm : Matrix.toEuclideanCLM (𝕜 := ℝ) A (semigroupCLM A (-s) (u ⟨s, hsT⟩)) =
        semigroupCLM A (-s) (Matrix.toEuclideanCLM (𝕜 := ℝ) A (u ⟨s, hsT⟩)) := by
      let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
      have hcomm1 : Commute L (semigroupCLM A (-s)) := by
        rw [semigroupCLM_def]
        exact Commute.exp_right
          (by change L * ((- -s) • L) = ((- -s) • L) * L
              ext v; simp [L])
      exact congrArg (fun M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
        M (u ⟨s, hsT⟩)) hcomm1.eq
    dsimp [g']
    rw [projIcc_of_mem hT.le hsT]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) A (semigroupCLM A (-s) (u ⟨s, hsT⟩)) +
        semigroupCLM A (-s) (-(Matrix.toEuclideanCLM (𝕜 := ℝ) A (u ⟨s, hsT⟩)) + F ⟨s, hsT⟩) =
      semigroupCLM A (-s) (F ⟨s, hsT⟩)
    rw [hcomm, map_add, map_neg]
    abel
  have hftc : (∫ s in (0 : ℝ)..(t : ℝ), g' s) = g (t : ℝ) - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1 hg_cont.continuousOn
      hderiv (hg'_cont.intervalIntegrable 0 (t : ℝ))
  have hg_diff : semigroupCLM A (- (t : ℝ)) (u t) - u ⟨0, le_rfl, hT.le⟩ =
      ∫ s in (0 : ℝ)..(t : ℝ), g' s := by
    rw [hftc]
    simp [g, projIcc_of_mem hT.le t.2]
  have hS_app := congrArg (semigroupCLM A (t : ℝ)) hg_diff
  rw [map_sub, semigroupCLM_apply_neg] at hS_app
  have hint_g' : IntervalIntegrable g' volume 0 (t : ℝ) := hg'_cont.intervalIntegrable 0 (t : ℝ)
  have hcomm := ((semigroupCLM A (t : ℝ)).intervalIntegral_comp_comm hint_g').symm
  have hcongr : (∫ s in (0 : ℝ)..(t : ℝ), semigroupCLM A (t : ℝ) (g' s)) =
      ∫ s in (0 : ℝ)..(t : ℝ),
        semigroupCLM A ((t : ℝ) - s) (F (projIcc 0 T hT.le s)) :=
    intervalIntegral.integral_congr fun s _ ↦ (semigroupCLM_sub_apply A (t : ℝ) s _).symm
  rw [hcomm, hcongr] at hS_app
  exact eq_add_of_sub_eq' hS_app

/-- Equivalence between classical $C^1$ ODE mutual control solutions (`IsMutualControlDiffSol`)
and mild integral solutions (`IsMutualControlMildSol`). -/
theorem isMutualControlDiffSol_iff_isMutualControlMildSol {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) (T k : ℝ) (hT : 0 < T)
    (β : EuclideanSpace ℝ (Fin n)) (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    IsMutualControlDiffSol A B f g T k hT β x y ↔
      IsMutualControlMildSol A B f g T k hT β x y := by
  let Fx : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun t ↦ f (x t, y t), hf.comp (x.continuous.prodMk y.continuous)⟩
  let Gy : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun t ↦ g (x t, y t), hg.comp (x.continuous.prodMk y.continuous)⟩
  constructor
  · rintro ⟨hy0, hcc, hdx, hdy⟩
    have hy_eq : y ⟨0, le_rfl, hT.le⟩ = β := (mem_controlPathSet_iff T hT.le β y).mp hy0
    have hx_mild := mild_integral_of_hasDerivWithinAt A hT x Fx hdx
    have hy_mild : ∀ t : Icc (0 : ℝ) T, y t = semigroupCLM B (t : ℝ) β +
        ∫ s in (0 : ℝ)..(t : ℝ), semigroupCLM B ((t : ℝ) - s) (Gy (projIcc 0 T hT.le s)) := by
      intro t
      have h := mild_integral_of_hasDerivWithinAt B hT y Gy hdy t
      rwa [hy_eq] at h
    have hxT := hx_mild ⟨T, hT.le, le_rfl⟩
    have hyT := hy_mild ⟨T, hT.le, le_rfl⟩
    rw [hcc, hyT, smul_add] at hxT
    have hSA := congrArg (semigroupCLM A (-T)) hxT
    dsimp only at hSA
    have hfx_int : IntervalIntegrable (fun s ↦ semigroupCLM A (T - s)
        (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))) volume 0 T :=
      Continuous.intervalIntegrable (by fun_prop) 0 T
    have hgy_int : IntervalIntegrable (fun s ↦ semigroupCLM B (T - s)
        (g (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))) volume 0 T :=
      Continuous.intervalIntegrable (by fun_prop) 0 T
    have hcomm_f := (semigroupCLM A (-T)).intervalIntegral_comp_comm hfx_int
    have hcomm_g := (semigroupCLM A (-T)).intervalIntegral_comp_comm hgy_int
    have hcongr_f : (∫ s in (0 : ℝ)..T, semigroupCLM A (-T) (semigroupCLM A (T - s)
        (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))))) =
        ∫ s in (0 : ℝ)..T, semigroupCLM A (-s)
          (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← semigroupCLM_add_apply, show -T + (T - s) = -s by ring]
    dsimp only [Fx, Gy] at hSA
    simp_rw [map_add, map_smul, ContinuousMap.coe_mk] at hSA
    rw [semigroupCLM_neg_apply, ← hcomm_g, ← hcomm_f, hcongr_f] at hSA
    refine ⟨hy0, hx_mild, hy_mild, ?_⟩
    rw [eq_sub_iff_add_eq]
    exact hSA.symm
  · rintro ⟨hy0, hx_mild, hy_mild, hx0⟩
    have hy_eq : y ⟨0, le_rfl, hT.le⟩ = β := (mem_controlPathSet_iff T hT.le β y).mp hy0
    refine ⟨hy0, ?_, fun t ht ↦ hasDerivWithinAt_of_mild_integral A hT.le x Fx hx_mild ht,
        fun t ht ↦ ?_⟩
    · have hxT := hx_mild ⟨T, hT.le, le_rfl⟩
      have hyT := hy_mild ⟨T, hT.le, le_rfl⟩
      have hfx_int : IntervalIntegrable (fun s ↦ semigroupCLM A (-s)
          (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))) volume 0 T :=
        Continuous.intervalIntegrable (by fun_prop) 0 T
      have hgy_int : IntervalIntegrable (fun s ↦ semigroupCLM A (-T) (semigroupCLM B (T - s)
          (g (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))))) volume 0 T :=
        Continuous.intervalIntegrable (by fun_prop) 0 T
      have hST := congrArg (semigroupCLM A T) hx0
      rw [map_sub, map_add, map_smul, map_smul, semigroupCLM_apply_neg,
        ← (semigroupCLM A T).intervalIntegral_comp_comm hgy_int,
        ← (semigroupCLM A T).intervalIntegral_comp_comm hfx_int] at hST
      have hcongr_g : (∫ s in (0 : ℝ)..T, semigroupCLM A T (semigroupCLM A (-T)
          (semigroupCLM B (T - s) (g (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))))) =
          ∫ s in (0 : ℝ)..T, semigroupCLM B (T - s)
            (g (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))) :=
        intervalIntegral.integral_congr fun s _ ↦ semigroupCLM_apply_neg A T _
      have hcongr_f : (∫ s in (0 : ℝ)..T, semigroupCLM A T (semigroupCLM A (-s)
          (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))))) =
          ∫ s in (0 : ℝ)..T, semigroupCLM A (T - s)
            (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))) :=
        intervalIntegral.integral_congr fun s _ ↦ (semigroupCLM_sub_apply A T s _).symm
      rw [hcongr_g, hcongr_f] at hST
      rw [hxT, hST, hyT, smul_add]
      abel
    · refine hasDerivWithinAt_of_mild_integral B hT.le y Gy (fun s ↦ ?_) ht
      rw [hy_eq]
      exact hy_mild s

/-- Equivalence between mild integral mutual control solutions (`IsMutualControlMildSol`)
and fixed points of `(opN₁, opN₂)`. -/
theorem isMutualControlMildSol_iff_fixedPoint {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) (T k : ℝ) (hT : 0 < T)
    (β : EuclideanSpace ℝ (Fin n)) (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    IsMutualControlMildSol A B f g T k hT β x y ↔
      x = opN₁ A B hf hg T k hT.le β (x, y) ∧ y = opN₂ B hg T hT.le β (x, y) := by
  have hx_semigroup : ∀ (t : Icc (0 : ℝ) T),
      semigroupCLM A (t : ℝ) (k • semigroupCLM A (-T) (semigroupCLM B T β) +
        k • (∫ s in (0 : ℝ)..T, semigroupCLM A (-T) (semigroupCLM B (T - s)
          (g (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))))) -
        ∫ s in (0 : ℝ)..T, semigroupCLM A (-s)
          (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))) =
      k • semigroupCLM A ((t : ℝ) - T) (semigroupCLM B T β) +
        k • (∫ s in (0 : ℝ)..T, semigroupCLM A ((t : ℝ) - T) (semigroupCLM B (T - s)
          (g (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))))) -
        ∫ s in (0 : ℝ)..T, semigroupCLM A ((t : ℝ) - s)
          (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))) := fun t ↦ by
    have hgy_int : IntervalIntegrable (fun s ↦ semigroupCLM A (-T) (semigroupCLM B (T - s)
        (g (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))))) volume 0 T :=
      Continuous.intervalIntegrable (by fun_prop) 0 T
    have hfx_int : IntervalIntegrable (fun s ↦ semigroupCLM A (-s)
        (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))) volume 0 T :=
      Continuous.intervalIntegrable (by fun_prop) 0 T
    rw [map_sub, map_add, map_smul, map_smul,
      ← semigroupCLM_sub_apply A (t : ℝ) T,
      ← (semigroupCLM A (t : ℝ)).intervalIntegral_comp_comm hgy_int,
      ← (semigroupCLM A (t : ℝ)).intervalIntegral_comp_comm hfx_int]
    have hg_congr : (∫ s in (0 : ℝ)..T, semigroupCLM A (t : ℝ) (semigroupCLM A (-T)
        (semigroupCLM B (T - s) (g (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))))) =
        ∫ s in (0 : ℝ)..T, semigroupCLM A ((t : ℝ) - T) (semigroupCLM B (T - s)
          (g (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))) :=
      intervalIntegral.integral_congr fun s _ ↦ (semigroupCLM_sub_apply A (t : ℝ) T _).symm
    have hf_congr : (∫ s in (0 : ℝ)..T, semigroupCLM A (t : ℝ) (semigroupCLM A (-s)
        (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))))) =
        ∫ s in (0 : ℝ)..T, semigroupCLM A ((t : ℝ) - s)
          (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))) :=
      intervalIntegral.integral_congr fun s _ ↦ (semigroupCLM_sub_apply A (t : ℝ) s _).symm
    rw [hg_congr, hf_congr]
  have hf_split : ∀ (t : Icc (0 : ℝ) T),
      (∫ s in (0 : ℝ)..(t : ℝ), semigroupCLM A ((t : ℝ) - s)
        (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))) +
      (∫ s in (t : ℝ)..T, semigroupCLM A ((t : ℝ) - s)
        (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))) =
      ∫ s in (0 : ℝ)..T, semigroupCLM A ((t : ℝ) - s)
        (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))) := fun t ↦ by
    have hint_f : IntervalIntegrable (fun s ↦ semigroupCLM A ((t : ℝ) - s)
        (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))) volume 0 T :=
      Continuous.intervalIntegrable (by fun_prop) 0 T
    have h0t : IntervalIntegrable (fun s ↦ semigroupCLM A ((t : ℝ) - s)
        (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))) volume 0 (t : ℝ) :=
      hint_f.mono_set (by
        rw [uIcc_of_le hT.le, uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2)
    have htT : IntervalIntegrable (fun s ↦ semigroupCLM A ((t : ℝ) - s)
        (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s)))) volume (t : ℝ) T :=
      hint_f.mono_set (by
        rw [uIcc_of_le hT.le, uIcc_of_le t.2.2]; exact Icc_subset_Icc_left t.2.1)
    exact intervalIntegral.integral_add_adjacent_intervals h0t htT
  constructor
  · rintro ⟨_, hx_mild, hy_mild, hx0⟩
    refine ⟨?_, by ext1 t; exact hy_mild t⟩
    ext1 t
    rw [hx_mild t, opN₁_apply, opN₁Value_def, hx0, hx_semigroup t, ← hf_split t]
    abel
  · rintro ⟨hx_fp, hy_fp⟩
    have hy0 : y ∈ controlPathSet T hT.le β := by
      rw [hy_fp]; exact opN₂_mem_controlPathSet B hg T hT.le β x y
    have hy_mild : ∀ t : Icc (0 : ℝ) T, y t = semigroupCLM B (t : ℝ) β +
        ∫ s in (0 : ℝ)..(t : ℝ), semigroupCLM B ((t : ℝ) - s)
          (g (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))) := fun t ↦ by
      conv_lhs => rw [hy_fp]
      rfl
    have hx0 : x ⟨0, le_rfl, hT.le⟩ =
        k • semigroupCLM A (-T) (semigroupCLM B T β) +
        k • (∫ s in (0 : ℝ)..T, semigroupCLM A (-T) (semigroupCLM B (T - s)
          (g (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))))) -
        ∫ s in (0 : ℝ)..T, semigroupCLM A (-s)
          (f (x (projIcc 0 T hT.le s), y (projIcc 0 T hT.le s))) := by
      conv_lhs => rw [hx_fp]
      simp [opN₁_apply, opN₁Value_def]
    refine ⟨hy0, fun t ↦ ?_, hy_mild, hx0⟩
    have hxt : x t = opN₁ A B hf hg T k hT.le β (x, y) t := by rw [← hx_fp]
    rw [hxt, opN₁_apply, opN₁Value_def, hx0, hx_semigroup t, ← hf_split t]
    abel

/-- Combined three-way equivalence between classical $C^1$ ODE solutions and fixed points of
`(N₁, N₂)`. -/
theorem isMutualControlDiffSol_iff_fixedPoint {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) (T k : ℝ) (hT : 0 < T)
    (β : EuclideanSpace ℝ (Fin n)) (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    IsMutualControlDiffSol A B f g T k hT β x y ↔
      x = opN₁ A B hf hg T k hT.le β (x, y) ∧ y = opN₂ B hg T hT.le β (x, y) :=
  (isMutualControlDiffSol_iff_isMutualControlMildSol A B hf hg T k hT β x y).trans
    (isMutualControlMildSol_iff_fixedPoint A B hf hg T k hT β x y)

/-- Type of $C^1$ curves `[0, T] → ℝⁿ` (`DifferentiableOn` on `[0, T]`). -/
abbrev DiffPath (n : ℕ) (T : ℝ) (hT : 0 ≤ T) : Type :=
  {x : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) //
    DifferentiableOn ℝ (fun s ↦ x (projIcc 0 T hT s)) (Icc 0 T)}

/-- First differential residual operator `E₁(x, y) = (x' + A x - f(x, y), 0)` for the
differential mutual control system. -/
noncomputable def mutualControlResidual₁ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (hT : 0 ≤ T) (x y : DiffPath n T hT) :
    (Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) :=
  (fun t ↦ derivWithin (fun s ↦ x.1 (projIcc 0 T hT s)) (Icc 0 T) (t : ℝ) +
    Matrix.toEuclideanCLM (𝕜 := ℝ) A (x.1 t) - f (x.1 t, y.1 t), 0)

/-- Definitional equation for `Papers.«arxiv-2407.21131».mutualControlResidual₁`. -/
lemma mutualControlResidual₁_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (hT : 0 ≤ T) (x y : DiffPath n T hT) :
    mutualControlResidual₁ A f T hT x y =
      (fun t : Icc (0 : ℝ) T ↦
        derivWithin (fun s ↦ x.1 (projIcc 0 T hT s)) (Icc 0 T) (t : ℝ) +
          Matrix.toEuclideanCLM (𝕜 := ℝ) A (x.1 t) - f (x.1 t, y.1 t), 0) := rfl

/-- Evaluation of `Papers.«arxiv-2407.21131».mutualControlResidual₁`. -/
@[simp, grind =] lemma mutualControlResidual₁_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (hT : 0 ≤ T) (x y : DiffPath n T hT) :
    mutualControlResidual₁ A f T hT x y =
      (fun t : Icc (0 : ℝ) T ↦
        derivWithin (fun s ↦ x.1 (projIcc 0 T hT s)) (Icc 0 T) (t : ℝ) +
          Matrix.toEuclideanCLM (𝕜 := ℝ) A (x.1 t) - f (x.1 t, y.1 t), 0) := rfl

/-- Second differential residual operator `E₂(x, y) = (y' + B y - g(x, y), y(0) - β)` for the
differential mutual control system. -/
noncomputable def mutualControlResidual₂ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n)) (x y : DiffPath n T hT) :
    (Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) :=
  (fun t ↦ derivWithin (fun s ↦ y.1 (projIcc 0 T hT s)) (Icc 0 T) (t : ℝ) +
    Matrix.toEuclideanCLM (𝕜 := ℝ) B (y.1 t) - g (x.1 t, y.1 t),
    y.1 ⟨0, le_rfl, hT⟩ - β)

/-- Definitional equation for `Papers.«arxiv-2407.21131».mutualControlResidual₂`. -/
lemma mutualControlResidual₂_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n)) (x y : DiffPath n T hT) :
    mutualControlResidual₂ B g T hT β x y =
      (fun t : Icc (0 : ℝ) T ↦
        derivWithin (fun s ↦ y.1 (projIcc 0 T hT s)) (Icc 0 T) (t : ℝ) +
          Matrix.toEuclideanCLM (𝕜 := ℝ) B (y.1 t) - g (x.1 t, y.1 t),
        y.1 ⟨0, le_rfl, hT⟩ - β) := rfl

/-- Evaluation of `Papers.«arxiv-2407.21131».mutualControlResidual₂`. -/
@[simp, grind =] lemma mutualControlResidual₂_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n)) (x y : DiffPath n T hT) :
    mutualControlResidual₂ B g T hT β x y =
      (fun t : Icc (0 : ℝ) T ↦
        derivWithin (fun s ↦ y.1 (projIcc 0 T hT s)) (Icc 0 T) (t : ℝ) +
          Matrix.toEuclideanCLM (𝕜 := ℝ) B (y.1 t) - g (x.1 t, y.1 t),
        y.1 ⟨0, le_rfl, hT⟩ - β) := rfl

/-- First controllability domain `C₁ = { (x, y) | x(T) = k • y(T) }`. -/
def mutualControlConstraint₁ (n : ℕ) (T k : ℝ) (hT : 0 ≤ T) :
    Set (DiffPath n T hT × DiffPath n T hT) :=
  {p | p.1.1 ⟨T, hT, le_rfl⟩ = k • p.2.1 ⟨T, hT, le_rfl⟩}

/-- Definitional equation for `Papers.«arxiv-2407.21131».mutualControlConstraint₁`. -/
lemma mutualControlConstraint₁_def (n : ℕ) (T k : ℝ) (hT : 0 ≤ T) :
    mutualControlConstraint₁ n T k hT =
      {p : DiffPath n T hT × DiffPath n T hT |
        p.1.1 ⟨T, hT, le_rfl⟩ = k • p.2.1 ⟨T, hT, le_rfl⟩} := rfl

/-- Membership characterization for `Papers.«arxiv-2407.21131».mutualControlConstraint₁`. -/
@[simp, grind =] lemma mem_mutualControlConstraint₁_iff (n : ℕ) (T k : ℝ) (hT : 0 ≤ T)
    (p : DiffPath n T hT × DiffPath n T hT) :
    p ∈ mutualControlConstraint₁ n T k hT ↔
      p.1.1 ⟨T, hT, le_rfl⟩ = k • p.2.1 ⟨T, hT, le_rfl⟩ := Iff.rfl

/-- Second controllability domain `C₂ = { (y, x) | y(T) = k⁻¹ • x(T) }`. -/
def mutualControlConstraint₂ (n : ℕ) (T k : ℝ) (hT : 0 ≤ T) :
    Set (DiffPath n T hT × DiffPath n T hT) :=
  {q | q.1.1 ⟨T, hT, le_rfl⟩ = k⁻¹ • q.2.1 ⟨T, hT, le_rfl⟩}

/-- Definitional equation for `Papers.«arxiv-2407.21131».mutualControlConstraint₂`. -/
lemma mutualControlConstraint₂_def (n : ℕ) (T k : ℝ) (hT : 0 ≤ T) :
    mutualControlConstraint₂ n T k hT =
      {q : DiffPath n T hT × DiffPath n T hT |
        q.1.1 ⟨T, hT, le_rfl⟩ = k⁻¹ • q.2.1 ⟨T, hT, le_rfl⟩} := rfl

/-- Membership characterization for `Papers.«arxiv-2407.21131».mutualControlConstraint₂`. -/
@[simp, grind =] lemma mem_mutualControlConstraint₂_iff (n : ℕ) (T k : ℝ) (hT : 0 ≤ T)
    (q : DiffPath n T hT × DiffPath n T hT) :
    q ∈ mutualControlConstraint₂ n T k hT ↔
      q.1.1 ⟨T, hT, le_rfl⟩ = k⁻¹ • q.2.1 ⟨T, hT, le_rfl⟩ := Iff.rfl

/-- Equivalence between `IsAbstractMutualControlSol` for the differential residual operators
and controllability domains and classical `C¹` solvability (`IsMutualControlDiffSol`). -/
theorem isAbstractMutualControlSol_iff_isMutualControlDiffSol {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T k : ℝ) (hT : 0 < T) (hk : k ≠ 0) (β : EuclideanSpace ℝ (Fin n))
    (x y : DiffPath n T hT.le) :
    IsAbstractMutualControlSol (mutualControlResidual₁ A f T hT.le)
        (mutualControlResidual₂ B g T hT.le β)
        (mutualControlConstraint₁ n T k hT.le) (mutualControlConstraint₂ n T k hT.le) (x, y) ↔
      IsMutualControlDiffSol A B f g T k hT β x.1 y.1 := by
  have huniq := uniqueDiffOn_Icc hT
  have hdiff₁ : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      derivWithin (fun s ↦ x.1 (projIcc 0 T hT.le s)) (Icc 0 T) t =
        -(Matrix.toEuclideanCLM (𝕜 := ℝ) A (x.1 ⟨t, ht⟩)) + f (x.1 ⟨t, ht⟩, y.1 ⟨t, ht⟩) ↔
      HasDerivWithinAt (fun s ↦ x.1 (projIcc 0 T hT.le s))
        (-(Matrix.toEuclideanCLM (𝕜 := ℝ) A (x.1 ⟨t, ht⟩)) + f (x.1 ⟨t, ht⟩, y.1 ⟨t, ht⟩))
        (Icc 0 T) t := fun t ht ↦
    ⟨fun heq ↦ heq ▸ (x.2 t ht).hasDerivWithinAt, fun hdw ↦ hdw.derivWithin (huniq t ht)⟩
  have hdiff₂ : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      derivWithin (fun s ↦ y.1 (projIcc 0 T hT.le s)) (Icc 0 T) t =
        -(Matrix.toEuclideanCLM (𝕜 := ℝ) B (y.1 ⟨t, ht⟩)) + g (x.1 ⟨t, ht⟩, y.1 ⟨t, ht⟩) ↔
      HasDerivWithinAt (fun s ↦ y.1 (projIcc 0 T hT.le s))
        (-(Matrix.toEuclideanCLM (𝕜 := ℝ) B (y.1 ⟨t, ht⟩)) + g (x.1 ⟨t, ht⟩, y.1 ⟨t, ht⟩))
        (Icc 0 T) t := fun t ht ↦
    ⟨fun heq ↦ heq ▸ (y.2 t ht).hasDerivWithinAt, fun hdw ↦ hdw.derivWithin (huniq t ht)⟩
  constructor
  · rintro ⟨he₁, he₂, hc₁, _⟩
    rw [mutualControlResidual₁_apply, Prod.mk_eq_zero] at he₁
    rw [mutualControlResidual₂_apply, Prod.mk_eq_zero] at he₂
    rw [mem_mutualControlConstraint₁_iff] at hc₁
    refine ⟨(mem_controlPathSet_iff T hT.le β y.1).mpr (sub_eq_zero.mp he₂.2), hc₁,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · refine (hdiff₁ t ht).mp ?_
      have h := congr_fun he₁.1 ⟨t, ht⟩
      rw [Pi.zero_apply] at h
      exact (eq_sub_of_add_eq (sub_eq_zero.mp h)).trans (sub_eq_neg_add _ _)
    · refine (hdiff₂ t ht).mp ?_
      have h := congr_fun he₂.1 ⟨t, ht⟩
      rw [Pi.zero_apply] at h
      exact (eq_sub_of_add_eq (sub_eq_zero.mp h)).trans (sub_eq_neg_add _ _)
  · rintro ⟨hy0, hcc, hdx, hdy⟩
    have hy_eq : y.1 ⟨0, le_rfl, hT.le⟩ = β :=
      (mem_controlPathSet_iff T hT.le β y.1).mp hy0
    refine ⟨?_, ?_, (mem_mutualControlConstraint₁_iff n T k hT.le (x, y)).mpr hcc, ?_⟩
    · rw [mutualControlResidual₁_apply, Prod.mk_eq_zero]
      refine ⟨funext fun ⟨t, ht⟩ ↦ ?_, rfl⟩
      dsimp only
      rw [(hdiff₁ t ht).mpr (hdx t ht), Pi.zero_apply]
      abel
    · rw [mutualControlResidual₂_apply, Prod.mk_eq_zero]
      refine ⟨funext fun ⟨t, ht⟩ ↦ ?_, sub_eq_zero.mpr hy_eq⟩
      dsimp only
      rw [(hdiff₂ t ht).mpr (hdy t ht), Pi.zero_apply]
      abel
    · rw [mem_mutualControlConstraint₂_iff]
      dsimp only
      rw [hcc, smul_smul, inv_mul_cancel₀ hk, one_smul]

end MutualControlFormulation

end Papers.arxiv_2407_21131
