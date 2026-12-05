module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Papers.arxiv_2404_13429.PeriodicOU
public import Papers.arxiv_2404_13429.QuasiperiodicAdjoint

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Quasiperiodic OU Expansion, Stochastic Process, and Covariance Recursion

This module formalizes the first part of Section 3.1.2 of Ahsan, Dankowicz, and Kuehn
(`arXiv:2404.13429v1`) under standard Lean axioms:

- **Proposition 3.7 (`\label{eq:OUprocesstorus}`)**: exact first-order Fréchet derivatives and
  quantitative drift-diffusion expansion of the local phase-time-transversal decomposition `(ψ, τ,
  x_tr)` near `γ(φ₀, t₀)`.
- **Quasiperiodic Brownian OU Process and Rescaled Covariance (`(906)–(930)`)**: `torusNoiseG`,
  variation-of-constants OU processes `torusOUProcessRaw` and `torusOUProcess` via `detMatrixIto`,
  equivalence up to indistinguishability, conserved adjoint projection `(919)`, deterministic
  covariance evolution `torusCovEvol` (`\label{eq:Ctr_integraltorus}`), rescaled OU covariance
  identity (`\label{eq:cov_deftorus}`), and conserved quadratic form `(930)`.
- **Lemma 3.8**: single-period noise Gramian `torusNoiseGram`, shifted Gramian identity `(950)`,
  and multi-period covariance recursion `(938–939)`.

## Source correspondence

- `arXiv:2404.13429v1`, Section 3.1.2 (lines 878–953 of `AhsanDankowiczKuehn.tex`):
  `\label{eq:sde}`, `\label{eq:OUprocesstorus}`, `(908)–(930)`, `\label{eq:cov_deftorus}`,
  `\label{eq:Ctr_integraltorus}`, and Lemma 3.8 (`(934)`, `(938–939)`, `(950)`).

## Formalization notes

None in Section 3.1.2 (`arXiv:2404.13429v1`).
-/

public section

open Filter Set MeasureTheory ProbabilityTheory intervalIntegral TauCeti TauCeti.Probability
open scoped Matrix Matrix.Norms.Operator RealInnerProductSpace Topology NNReal ENNReal ContDiff

namespace Papers.arxiv_2404_13429

section Helpers

private noncomputable def matrixPiCLE (a b : ℕ) :
    Matrix (Fin a) (Fin b) ℝ ≃L[ℝ] (Fin a → Fin b → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun M i j ↦ M i j, invFun := Matrix.of, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private noncomputable def matrixEntryCLM (a b : ℕ) (i : Fin a) (j : Fin b) :
    Matrix (Fin a) (Fin b) ℝ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a ↦ Fin b → ℝ) i)).comp
    (matrixPiCLE a b).toContinuousLinearMap

private noncomputable def toEuclideanCLE (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv

private noncomputable def rectMatToCLMCLE (a b : ℕ) :
    Matrix (Fin a) (Fin b) ℝ →L[ℝ] (EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin a)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 (M *ᵥ v.ofLp)
          map_add' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_add]
          map_smul' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul] }
      map_add' := fun _ _ ↦ by ext v i; simp [Matrix.add_mulVec]
      map_smul' := fun _ _ ↦ by ext v i; simp [Matrix.smul_mulVec] }

private theorem continuous_finsetSum {X ι E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_matrix_iff {X : Type*} [TopologicalSpace X] {a b : ℕ}
    {M : X → Matrix (Fin a) (Fin b) ℝ} :
    Continuous M ↔ ∀ i j, Continuous (fun x ↦ M x i j) :=
  ⟨fun hM i j ↦ (matrixEntryCLM a b i j).continuous.comp hM,
    fun h ↦ (matrixPiCLE a b).symm.continuous.comp (continuous_pi fun i ↦ continuous_pi (h i))⟩

private theorem continuous_matrix_mul {X : Type*} [TopologicalSpace X] {a b c : ℕ}
    {A : X → Matrix (Fin a) (Fin b) ℝ} {B : X → Matrix (Fin b) (Fin c) ℝ}
    (hA : Continuous A) (hB : Continuous B) : Continuous (fun x ↦ A x * B x) := by
  rw [continuous_matrix_iff]; intro i k; simp only [Matrix.mul_apply]
  have := fun j : Fin b ↦ (continuous_matrix_iff.mp hA i j).mul (continuous_matrix_iff.mp hB j k)
  fun_prop

private theorem continuous_matrix_transpose {X : Type*} [TopologicalSpace X] {a b : ℕ}
    {A : X → Matrix (Fin a) (Fin b) ℝ} (hA : Continuous A) : Continuous (fun x ↦ (A x)ᵀ) :=
  continuous_matrix_iff.mpr fun i j ↦ continuous_matrix_iff.mp hA j i

private theorem integral_matrix_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {a b : ℕ} {φ : Ω → Matrix (Fin a) (Fin b) ℝ}
    (hφ : ∀ i k, Integrable (fun varpi ↦ φ varpi i k) P) (i : Fin a) (k : Fin b) :
    (∫ varpi, φ varpi ∂P) i k = ∫ varpi, φ varpi i k ∂P :=
  have hpi := integrable_pi_iff.mpr fun r ↦ integrable_pi_iff.mpr (hφ r)
  ((matrixEntryCLM a b i k).integral_comp_comm
    ((matrixPiCLE a b).symm.integrable_comp_iff.mpr hpi)).symm

private theorem brownianIntegrable_of_continuous_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {f : ℝ → ℝ} (hf : Continuous f) :
    BrownianIntegrable ℱ P (fun (t : ℝ≥0) (_ : Ω) ↦ f t) := by
  refine ProbabilityTheory.brownianIntegrable_of_local_bound
    (StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hf.comp continuous_subtype_val)) fun T ↦ ?_
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨M, fun t ht _ ↦ by simpa [Real.norm_eq_abs] using hM t ⟨t.coe_nonneg, ht⟩⟩

private theorem integral_vecMulVec_toEuclideanCLM {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (U : Ω → EuclideanSpace ℝ (Fin n))
    (hU : ∀ r, MemLp (fun varpi ↦ (U varpi).ofLp r) 2 P) (i k : Fin n) :
    (∫ varpi, (Matrix.toEuclideanCLM (𝕜 := ℝ) M (U varpi)).ofLp i *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M (U varpi)).ofLp k ∂P) =
      (M * (∫ varpi, Matrix.vecMulVec (U varpi).ofLp (U varpi).ofLp ∂P) * Mᵀ) i k := by
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  have hint_lr (l r : Fin n) :
      Integrable (fun varpi ↦ M i l * (U varpi).ofLp l * (M k r * (U varpi).ofLp r)) P :=
    (((hU l).integrable_mul (hU r)).const_mul (M i l * M k r)).congr
      (.of_forall fun varpi ↦ by dsimp; ring)
  rw [integral_finsetSum Finset.univ fun r _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
    hint_lr l r]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun l _ ↦ hint_lr l r]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_matrix_apply (φ := fun varpi ↦ Matrix.vecMulVec (U varpi).ofLp (U varpi).ofLp)
      (fun a b ↦ (hU a).integrable_mul (hU b)),
    show (fun varpi ↦ M i l * (U varpi).ofLp l * (M k r * (U varpi).ofLp r)) =
      fun varpi ↦ (M i l * M k r) * ((U varpi).ofLp l * (U varpi).ofLp r) by ext varpi; ring,
    MeasureTheory.integral_const_mul]
  simp only [Matrix.vecMulVec_apply]; ring

end Helpers

/-! ### Part 1: Proposition 3.7 — First-Order Phase-Time-Transversal Expansion -/

namespace NormallyHyperbolicTorus

variable {n m p : ℕ} (o : NormallyHyperbolicTorus n m)

private noncomputable def adjTuple (idx : Fin (m + 1)) (φ : Fin m → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Fin.cases o.adjointTime o.adjointPhase idx φ t

private theorem contDiff_adjTuple (idx : Fin (m + 1)) :
    ContDiff ℝ 1 (Function.uncurry (o.adjTuple idx)) :=
  Fin.cases o.contDiff_adjointTime_uncurry o.contDiff_adjointPhase_uncurry idx

private theorem hasDerivAt_adjTuple (idx : Fin (m + 1)) (φ : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (o.adjTuple idx φ)
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t)ᵀ (o.adjTuple idx φ t))) t :=
  Fin.cases (o.hasDerivAt_adjointTime φ) (fun i ↦ o.hasDerivAt_adjointPhase i φ) idx t

private theorem inner_adjTuple_tangentVec (idx col : Fin (m + 1)) (φ : Fin m → ℝ) (t : ℝ) :
    ⟪o.adjTuple idx φ t, o.tangentVec φ t col⟫ = if idx = col then 1 else 0 := by
  refine Fin.cases ?_ ?_ idx <;> refine Fin.cases ?_ ?_ col <;>
    simp [adjTuple, Fin.succ_inj, eq_comm]

private noncomputable def adjDirVec {m : ℕ} (col : Fin (m + 1)) : (Fin m → ℝ) × ℝ :=
  Fin.cases (0, 1) (fun j ↦ (Pi.single j (1 : ℝ), 0)) col

private noncomputable def adjPartial (idx col : Fin (m + 1)) (φ : Fin m → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (Function.uncurry (o.adjTuple idx)) (φ, t) (adjDirVec col)

private theorem adjPartial_zero (idx : Fin (m + 1)) (φ : Fin m → ℝ) (t : ℝ) :
    o.adjPartial idx 0 φ t =
      -(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t)ᵀ (o.adjTuple idx φ t)) := by
  have hd :=
    ((o.contDiff_adjTuple idx).differentiable one_ne_zero (φ, t)).hasFDerivAt.comp_hasDerivAt
      t (HasDerivAt.prodMk (hasDerivAt_const t φ) (hasDerivAt_id t))
  exact hd.unique (o.hasDerivAt_adjTuple idx φ t)

private theorem continuous_adjPartial (idx col : Fin (m + 1)) :
    Continuous (Function.uncurry (o.adjPartial idx col)) :=
  ((o.contDiff_adjTuple idx).continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem local_decomp_linear_system {U : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hU : IsOpen U) (hx : x ∈ U)
    (hψ_diff : DifferentiableAt ℝ ψ x) (hτ_diff : DifferentiableAt ℝ τ x)
    (horth : ∀ y ∈ U,
      ⟪o.adjointTime (ψ y) (τ y), y - o.γ (ψ y) (τ y)⟫ = 0 ∧
        ∀ i : Fin m, ⟪o.adjointPhase i (ψ y) (τ y), y - o.γ (ψ y) (τ y)⟫ = 0)
    (v : EuclideanSpace ℝ (Fin n)) (idx : Fin (m + 1)) :
    let dvec : Fin (m + 1) → ℝ := Fin.cases (fderiv ℝ τ x v) (fderiv ℝ ψ x v)
    dvec idx - ∑ col : Fin (m + 1),
        ⟪o.adjPartial idx col (ψ x) (τ x), x - o.γ (ψ x) (τ x)⟫ * dvec col =
      ⟪o.adjTuple idx (ψ x) (τ x), v⟫ := by
  intro dvec
  let c : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x + s • v
  have hc0 : c 0 = x := by simp [c]
  have hc_d : HasDerivAt c v 0 := by
    simpa [c, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hψ_s : HasDerivAt (fun s ↦ ψ (c s)) (fderiv ℝ ψ x v) 0 := by
    have hd := hψ_diff; rw [← hc0] at hd
    simpa [Function.comp_def, hc0] using hd.hasFDerivAt.comp_hasDerivAt 0 hc_d
  have hτ_s : HasDerivAt (fun s ↦ τ (c s)) (fderiv ℝ τ x v) 0 := by
    have hd := hτ_diff; rw [← hc0] at hd
    simpa [Function.comp_def, hc0] using hd.hasFDerivAt.comp_hasDerivAt 0 hc_d
  have hp_s : HasDerivAt (fun s ↦ (ψ (c s), τ (c s))) (fderiv ℝ ψ x v, fderiv ℝ τ x v) 0 :=
    hψ_s.prodMk hτ_s
  have hdecomp : (fderiv ℝ ψ x v, fderiv ℝ τ x v) =
      ∑ col : Fin (m + 1), dvec col • adjDirVec col := by
    rw [Fin.sum_univ_succ]; refine Prod.ext ?_ ?_
    · ext j; dsimp [dvec, adjDirVec]; rw [Prod.fst_sum]; simp [Finset.sum_apply, Pi.single_apply]
    · dsimp [dvec, adjDirVec]; rw [Prod.snd_sum]; simp
  have hadj_s : HasDerivAt (fun s ↦ o.adjTuple idx (ψ (c s)) (τ (c s)))
      (∑ col : Fin (m + 1), dvec col • o.adjPartial idx col (ψ x) (τ x)) 0 := by
    have hd0 : HasFDerivAt (Function.uncurry (o.adjTuple idx))
        (fderiv ℝ (Function.uncurry (o.adjTuple idx)) (ψ (c 0), τ (c 0))) (ψ (c 0), τ (c 0)) :=
      ((o.contDiff_adjTuple idx).differentiable one_ne_zero _).hasFDerivAt
    refine (hd0.comp_hasDerivAt 0 hp_s).congr_deriv ?_
    rw [hc0, hdecomp, map_sum]
    exact Finset.sum_congr rfl fun col _ ↦ by rw [map_smul]; rfl
  have hγ_s : HasDerivAt (fun s ↦ o.γ (ψ (c s)) (τ (c s)))
      (∑ col : Fin (m + 1), dvec col • o.tangentVec (ψ x) (τ x) col) 0 := by
    have h20 : (2 : WithTop ℕ∞) ≠ 0 := by decide
    have hd0 : HasFDerivAt (Function.uncurry o.γ)
        (fderiv ℝ (Function.uncurry o.γ) (ψ (c 0), τ (c 0))) (ψ (c 0), τ (c 0)) :=
      (o.hγ_smooth.differentiable h20 _).hasFDerivAt
    refine (hd0.comp_hasDerivAt 0 hp_s).congr_deriv ?_
    rw [hc0, o.fderiv_γ_uncurry_apply, Fin.sum_univ_succ]; simp [dvec]
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ),
      ⟪o.adjTuple idx (ψ (c s)) (τ (c s)), c s - o.γ (ψ (c s)) (τ (c s))⟫ = 0 := by
    filter_upwards [hc_d.continuousAt.preimage_mem_nhds (hc0.symm ▸ hU.mem_nhds hx)] with s hs
    exact Fin.cases (horth (c s) hs).1 (fun i ↦ (horth (c s) hs).2 i) idx
  have htot := (HasDerivAt.inner ℝ hadj_s (hc_d.sub hγ_s)).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun _ h ↦ h))
  dsimp at htot
  rw [hc0, inner_sub_right, inner_sum, sum_inner] at htot
  have hdiag : (∑ col : Fin (m + 1), ⟪o.adjTuple idx (ψ x) (τ x),
      dvec col • o.tangentVec (ψ x) (τ x) col⟫) = dvec idx := by
    rw [Finset.sum_eq_single idx]
    · simp [inner_smul_right, o.inner_adjTuple_tangentVec]
    · intro col _ hne
      simp [inner_smul_right, o.inner_adjTuple_tangentVec, hne.symm]
    · intro h; exact absurd (Finset.mem_univ idx) h
  rw [hdiag] at htot
  have hsum_eq : (∑ col : Fin (m + 1),
      ⟪dvec col • o.adjPartial idx col (ψ x) (τ x), x - o.γ (ψ x) (τ x)⟫) =
      ∑ col : Fin (m + 1), ⟪o.adjPartial idx col (ψ x) (τ x), x - o.γ (ψ x) (τ x)⟫ * dvec col :=
    Finset.sum_congr rfl fun col _ ↦ by rw [inner_smul_left, RCLike.conj_to_real, mul_comm]
  rw [hsum_eq] at htot; linarith

/-- Exact Fréchet derivative of the local time coordinate `τ` at `γ(φ₀, t₀)`:
`Dτ(γ(φ₀, t₀)) v = ⟪λ_t(φ₀, t₀), v⟫`. -/
theorem fderiv_local_time_at_torus {U : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ₀ : Fin m → ℝ} {t₀ : ℝ} (hU : IsOpen U) (hγ : o.γ φ₀ t₀ ∈ U)
    (hψ_diff : DifferentiableAt ℝ ψ (o.γ φ₀ t₀)) (hτ_diff : DifferentiableAt ℝ τ (o.γ φ₀ t₀))
    (hψ0 : ψ (o.γ φ₀ t₀) = φ₀) (hτ0 : τ (o.γ φ₀ t₀) = t₀)
    (horth : ∀ y ∈ U,
      ⟪o.adjointTime (ψ y) (τ y), y - o.γ (ψ y) (τ y)⟫ = 0 ∧
        ∀ i : Fin m, ⟪o.adjointPhase i (ψ y) (τ y), y - o.γ (ψ y) (τ y)⟫ = 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ τ (o.γ φ₀ t₀) v = ⟪o.adjointTime φ₀ t₀, v⟫ := by
  have h := o.local_decomp_linear_system hU hγ hψ_diff hτ_diff horth v 0
  dsimp at h; rw [hψ0, hτ0, sub_self] at h; simpa [adjTuple] using h

/-- Zeroth-order time rate along the torus (`(897)–(899)`):
`Dτ(γ(φ₀, t₀)) (T • f(γ(φ₀, t₀))) = 1`. -/
theorem fderiv_local_time_at_torus_tangent {U : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ₀ : Fin m → ℝ} {t₀ : ℝ} (hU : IsOpen U) (hγ : o.γ φ₀ t₀ ∈ U)
    (hψ_diff : DifferentiableAt ℝ ψ (o.γ φ₀ t₀)) (hτ_diff : DifferentiableAt ℝ τ (o.γ φ₀ t₀))
    (hψ0 : ψ (o.γ φ₀ t₀) = φ₀) (hτ0 : τ (o.γ φ₀ t₀) = t₀)
    (horth : ∀ y ∈ U,
      ⟪o.adjointTime (ψ y) (τ y), y - o.γ (ψ y) (τ y)⟫ = 0 ∧
        ∀ i : Fin m, ⟪o.adjointPhase i (ψ y) (τ y), y - o.γ (ψ y) (τ y)⟫ = 0) :
    fderiv ℝ τ (o.γ φ₀ t₀) (o.T • o.f (o.γ φ₀ t₀)) = 1 := by
  rw [o.fderiv_local_time_at_torus hU hγ hψ_diff hτ_diff hψ0 hτ0 horth,
    ← o.derivTime_eq_smul_f, o.inner_adjointTime_derivTime]

/-- Exact Fréchet derivative of the local phase coordinate `ψ` at `γ(φ₀, t₀)`:
`Dψ(γ(φ₀, t₀)) v i = ⟪λ_{φ_i}(φ₀, t₀), v⟫`. -/
theorem fderiv_local_phase_at_torus {U : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ₀ : Fin m → ℝ} {t₀ : ℝ} (hU : IsOpen U) (hγ : o.γ φ₀ t₀ ∈ U)
    (hψ_diff : DifferentiableAt ℝ ψ (o.γ φ₀ t₀)) (hτ_diff : DifferentiableAt ℝ τ (o.γ φ₀ t₀))
    (hψ0 : ψ (o.γ φ₀ t₀) = φ₀) (hτ0 : τ (o.γ φ₀ t₀) = t₀)
    (horth : ∀ y ∈ U,
      ⟪o.adjointTime (ψ y) (τ y), y - o.γ (ψ y) (τ y)⟫ = 0 ∧
        ∀ i : Fin m, ⟪o.adjointPhase i (ψ y) (τ y), y - o.γ (ψ y) (τ y)⟫ = 0)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    fderiv ℝ ψ (o.γ φ₀ t₀) v i = ⟪o.adjointPhase i φ₀ t₀, v⟫ := by
  have h := o.local_decomp_linear_system hU hγ hψ_diff hτ_diff horth v i.succ
  dsimp at h; rw [hψ0, hτ0, sub_self] at h; simpa [adjTuple] using h

/-- Zeroth-order phase rate along the torus (`(897)–(899)`):
`Dψ(γ(φ₀, t₀)) (T • f(γ(φ₀, t₀))) = 0`. -/
theorem fderiv_local_phase_at_torus_tangent {U : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ₀ : Fin m → ℝ} {t₀ : ℝ} (hU : IsOpen U) (hγ : o.γ φ₀ t₀ ∈ U)
    (hψ_diff : DifferentiableAt ℝ ψ (o.γ φ₀ t₀)) (hτ_diff : DifferentiableAt ℝ τ (o.γ φ₀ t₀))
    (hψ0 : ψ (o.γ φ₀ t₀) = φ₀) (hτ0 : τ (o.γ φ₀ t₀) = t₀)
    (horth : ∀ y ∈ U,
      ⟪o.adjointTime (ψ y) (τ y), y - o.γ (ψ y) (τ y)⟫ = 0 ∧
        ∀ i : Fin m, ⟪o.adjointPhase i (ψ y) (τ y), y - o.γ (ψ y) (τ y)⟫ = 0) :
    fderiv ℝ ψ (o.γ φ₀ t₀) (o.T • o.f (o.γ φ₀ t₀)) = 0 := by
  ext i
  rw [o.fderiv_local_phase_at_torus hU hγ hψ_diff hτ_diff hψ0 hτ0 horth,
    ← o.derivTime_eq_smul_f, o.inner_adjointPhase_derivTime, Pi.zero_apply]

/-- Exact Fréchet derivative of `x_tr(y) = y - γ(ψ(y), τ(y))` at `γ(φ₀, t₀)` equals `Q(φ₀, t₀)`. -/
theorem fderiv_local_transversal_at_torus {U : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ₀ : Fin m → ℝ} {t₀ : ℝ} (hU : IsOpen U) (hγ : o.γ φ₀ t₀ ∈ U)
    (hψ_diff : DifferentiableAt ℝ ψ (o.γ φ₀ t₀)) (hτ_diff : DifferentiableAt ℝ τ (o.γ φ₀ t₀))
    (hψ0 : ψ (o.γ φ₀ t₀) = φ₀) (hτ0 : τ (o.γ φ₀ t₀) = t₀)
    (horth : ∀ y ∈ U,
      ⟪o.adjointTime (ψ y) (τ y), y - o.γ (ψ y) (τ y)⟫ = 0 ∧
        ∀ i : Fin m, ⟪o.adjointPhase i (ψ y) (τ y), y - o.γ (ψ y) (τ y)⟫ = 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ y - o.γ (ψ y) (τ y)) (o.γ φ₀ t₀) v =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj φ₀ t₀) v := by
  have h20 : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have hd0 : HasFDerivAt (Function.uncurry o.γ) (fderiv ℝ (Function.uncurry o.γ) (φ₀, t₀))
      (ψ (o.γ φ₀ t₀), τ (o.γ φ₀ t₀)) := by
    rw [hψ0, hτ0]; exact (o.hγ_smooth.differentiable h20 (φ₀, t₀)).hasFDerivAt
  have hγ_fd := hd0.comp (o.γ φ₀ t₀) (hψ_diff.hasFDerivAt.prodMk hτ_diff.hasFDerivAt)
  rw [Function.comp_def] at hγ_fd
  have hsub := (hasFDerivAt_id (o.γ φ₀ t₀)).sub hγ_fd
  change HasFDerivAt (fun y ↦ y - o.γ (ψ y) (τ y)) _ (o.γ φ₀ t₀) at hsub
  rw [hsub.fderiv, o.toEuclideanCLM_proj_apply]
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, o.fderiv_γ_uncurry_apply,
    o.fderiv_local_time_at_torus hU hγ hψ_diff hτ_diff hψ0 hτ0 horth v]
  simp_rw [o.fderiv_local_phase_at_torus hU hγ hψ_diff hτ_diff hψ0 hτ0 horth v]
  abel

private theorem exists_quad_remainder_bound_closedBall (φ₀ : Fin m → ℝ) (t₀ : ℝ) :
    ∃ L₂ : ℝ, 0 ≤ L₂ ∧ ∀ y ∈ Metric.closedBall (o.γ φ₀ t₀) 1,
      ∀ x ∈ Metric.closedBall (o.γ φ₀ t₀) 1,
        ‖o.f x - o.f y - fderiv ℝ o.f y (x - y)‖ ≤ L₂ * ‖x - y‖ ^ 2 := by
  let K := Metric.closedBall (o.γ φ₀ t₀) 1
  have h11 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by decide
  have h20 : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have hf1 : ContDiff ℝ 1 (fun x ↦ matrixPiCLE n n ((toEuclideanCLE n).symm (fderiv ℝ o.f x))) :=
    (matrixPiCLE n n).contDiff.comp
      ((toEuclideanCLE n).symm.contDiff.comp (o.hf.fderiv_right (m := 1) h11))
  obtain ⟨K₂, hK₂⟩ := hf1.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (o.γ φ₀ t₀) 1)
  let E_df := (toEuclideanCLE n).toContinuousLinearMap.comp
    (matrixPiCLE n n).symm.toContinuousLinearMap
  have hE_nn := ContinuousLinearMap.opNorm_nonneg E_df
  refine ⟨‖E_df‖ * (K₂ : ℝ), mul_nonneg hE_nn K₂.coe_nonneg, fun y hy x hx ↦ ?_⟩
  have hlip (u : EuclideanSpace ℝ (Fin n)) (hu : u ∈ K) :
      ‖fderiv ℝ o.f u - fderiv ℝ o.f y‖ ≤ (‖E_df‖ * (K₂ : ℝ)) * ‖u - y‖ := by
    rw [show fderiv ℝ o.f u - fderiv ℝ o.f y =
        E_df (matrixPiCLE n n ((toEuclideanCLE n).symm (fderiv ℝ o.f u)) -
          matrixPiCLE n n ((toEuclideanCLE n).symm (fderiv ℝ o.f y))) by simp [E_df, map_sub]]
    exact (E_df.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hK₂.norm_sub_le hu hy) hE_nn).trans_eq (by ring))
  let g (u : EuclideanSpace ℝ (Fin n)) := o.f u - fderiv ℝ o.f y u + fderiv ℝ o.f y y
  have hg_fd (u) : HasFDerivAt g (fderiv ℝ o.f u - fderiv ℝ o.f y) u :=
    (((o.hf.differentiable h20 u).hasFDerivAt).sub
      ((fderiv ℝ o.f y).hasFDerivAt (x := u))).add_const (fderiv ℝ o.f y y)
  have hseg : ∀ u ∈ segment ℝ y x, ‖fderiv ℝ g u‖ ≤ (‖E_df‖ * (K₂ : ℝ)) * ‖x - y‖ := fun u hu ↦ by
    rw [(hg_fd u).fderiv]
    refine (hlip u ((convex_closedBall (o.γ φ₀ t₀) 1).segment_subset hy hx hu)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases hu with ⟨a, b, _, hb, hab, rfl⟩
    rw [show a • y + b • x - y = b • (x - y) by
      calc a • y + b • x - y = a • y + b • x - (a + b) • y := by rw [hab, one_smul]
        _ = b • (x - y) := by rw [add_smul, smul_sub]; abel, norm_smul, Real.norm_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hmv := (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ ↦ (hg_fd u).differentiableAt) hseg (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  rw [show g x - g y = o.f x - o.f y - fderiv ℝ o.f y (x - y) by
    dsimp [g]; rw [map_sub]; abel] at hmv
  simpa [sq, mul_assoc] using hmv

private theorem exists_lip_rectMat_closedBall (φ₀ : Fin m → ℝ) (t₀ : ℝ)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : ContDiff ℝ 1 F) :
    ∃ L_F : ℝ, 0 ≤ L_F ∧ ∀ y ∈ Metric.closedBall (o.γ φ₀ t₀) 1,
      ∀ x ∈ Metric.closedBall (o.γ φ₀ t₀) 1,
        ‖rectMatToCLMCLE n p (F x) - rectMatToCLMCLE n p (F y)‖ ≤ L_F * ‖x - y‖ := by
  obtain ⟨K_F, hKF⟩ := ((matrixPiCLE n p).contDiff.comp
    hF).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (o.γ φ₀ t₀) 1)
  let E_F := (rectMatToCLMCLE n p).comp (matrixPiCLE n p).symm.toContinuousLinearMap
  have hE_nn := ContinuousLinearMap.opNorm_nonneg E_F
  refine ⟨‖E_F‖ * (K_F : ℝ), mul_nonneg hE_nn K_F.coe_nonneg, fun y hy x hx ↦ ?_⟩
  rw [show rectMatToCLMCLE n p (F x) - rectMatToCLMCLE n p (F y) =
      E_F (matrixPiCLE n p (F x) - matrixPiCLE n p (F y)) by simp [E_F, map_sub]]
  exact (E_F.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (hKF.norm_sub_le hx hy) hE_nn).trans_eq (by ring))

private noncomputable def torusOUConst (m : ℕ) (T B : ℝ) : ℝ :=
  1 + 2 * T * B ^ 2 +
    (2 * ((m : ℝ) + 1) * T * B ^ 3 + T * B) +
    √T * (B + ((m : ℝ) + 1) * B ^ 3 + 6 * ((m : ℝ) + 1) ^ 2 * B ^ 4)

private theorem firstOrder_torus_ou_bound_at {U : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} {B : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hB : 0 ≤ B) (hU : IsOpen U) (hxU : x ∈ U)
    (hψ_diff : DifferentiableAt ℝ ψ x) (hτ_diff : DifferentiableAt ℝ τ x)
    (horth : ∀ y ∈ U,
      ⟪o.adjointTime (ψ y) (τ y), y - o.γ (ψ y) (τ y)⟫ = 0 ∧
        ∀ i : Fin m, ⟪o.adjointPhase i (ψ y) (τ y), y - o.γ (ψ y) (τ y)⟫ = 0)
    (hz_le_two : ‖x - o.γ (ψ x) (τ x)‖ ≤ 2)
    (hE_small : ∀ idx : Fin (m + 1),
      (∑ col : Fin (m + 1), |⟪o.adjPartial idx col (ψ x) (τ x), x - o.γ (ψ x) (τ x)⟫|) ≤ 1 / 2)
    (hf_quad : ‖o.f x - o.f (o.γ (ψ x) (τ x)) -
        fderiv ℝ o.f (o.γ (ψ x) (τ x)) (x - o.γ (ψ x) (τ x))‖ ≤ B * ‖x - o.γ (ψ x) (τ x)‖ ^ 2)
    (hF_lip : ‖rectMatToCLMCLE n p (F x) - rectMatToCLMCLE n p (F (o.γ (ψ x) (τ x)))‖ ≤
        B * ‖x - o.γ (ψ x) (τ x)‖)
    (hnorm_adj : ∀ idx, ‖o.adjTuple idx (ψ x) (τ x)‖ ≤ B)
    (hnorm_Dadj : ∀ idx col, ‖o.adjPartial idx col (ψ x) (τ x)‖ ≤ B)
    (hnorm_tan : ∀ col, ‖o.tangentVec (ψ x) (τ x) col‖ ≤ B)
    (hnorm_Fg : ‖rectMatToCLMCLE n p (F (o.γ (ψ x) (τ x)))‖ ≤ B) :
    0 < torusOUConst m o.T B ∧
      |fderiv ℝ τ x (o.T • o.f x) - 1| ≤ torusOUConst m o.T B * ‖x - o.γ (ψ x) (τ x)‖ ^ 2 ∧
      ‖fderiv ℝ ψ x (o.T • o.f x)‖ ≤ torusOUConst m o.T B * ‖x - o.γ (ψ x) (τ x)‖ ^ 2 ∧
      ∀ (σ : ℝ) (u : EuclideanSpace ℝ (Fin p)),
        ‖fderiv ℝ (fun y ↦ y - o.γ (ψ y) (τ y)) x
            (o.T • o.f x + (σ * √o.T) • WithLp.toLp 2 (F x *ᵥ u.ofLp)) -
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff (ψ x) (τ x)) (x - o.γ (ψ x) (τ x)) +
            (σ * √o.T) • WithLp.toLp 2
              ((o.proj (ψ x) (τ x) * F (o.γ (ψ x) (τ x))) *ᵥ u.ofLp))‖ ≤
          torusOUConst m o.T B *
            (‖x - o.γ (ψ x) (τ x)‖ ^ 2 + |σ| * ‖x - o.γ (ψ x) (τ x)‖ * ‖u‖) := by
  have hT0 := o.hT.le; set ψₓ := ψ x; set τₓ := τ x; set z := x - o.γ ψₓ τₓ
  set C := torusOUConst m o.T B
  have hC_pos : 0 < C := by dsimp [C, torusOUConst]; positivity
  let E_mat : Fin (m + 1) → Fin (m + 1) → ℝ := fun idx col ↦ ⟪o.adjPartial idx col ψₓ τₓ, z⟫
  have hE_row : ∀ idx, (∑ col : Fin (m + 1), |E_mat idx col|) ≤ ((m : ℝ) + 1) * B * ‖z‖ :=
    fun idx ↦ (Finset.sum_le_sum fun col _ ↦ (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hnorm_Dadj idx col) (norm_nonneg z))).trans_eq
      (by simp [mul_assoc])
  have hinv_half : ∀ (w rhs : Fin (m + 1) → ℝ),
      (∀ idx, w idx - ∑ col : Fin (m + 1), E_mat idx col * w col = rhs idx) →
      ‖w‖ ≤ 2 * ‖rhs‖ := by
    intro w rhs hsys
    have hw_le : ‖w‖ ≤ ‖rhs‖ + (1 / 2) * ‖w‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun idx ↦ ?_
      have h2 : |∑ col : Fin (m + 1), E_mat idx col * w col| ≤ (1 / 2) * ‖w‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun col _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w col) (abs_nonneg _)).trans
            ((Finset.sum_mul _ _ _).symm.trans_le
              (mul_le_mul_of_nonneg_right (hE_small idx) (norm_nonneg w))))
      calc |w idx| = |rhs idx + ∑ col : Fin (m + 1), E_mat idx col * w col| := by
            congr 1; linarith [hsys idx]
        _ ≤ |rhs idx| + |∑ col : Fin (m + 1), E_mat idx col * w col| := abs_add_le _ _
        _ ≤ ‖rhs‖ + (1 / 2) * ‖w‖ := add_le_add (norm_le_pi_norm rhs idx) h2
    linarith
  let dvec : EuclideanSpace ℝ (Fin n) → (Fin (m + 1) → ℝ) :=
    fun v ↦ Fin.cases (fderiv ℝ τ x v) (fderiv ℝ ψ x v)
  let rvec : EuclideanSpace ℝ (Fin n) → (Fin (m + 1) → ℝ) :=
    fun v idx ↦ ⟪o.adjTuple idx ψₓ τₓ, v⟫
  have hsys_all : ∀ v idx, dvec v idx - ∑ col, E_mat idx col * dvec v col = rvec v idx :=
    fun v idx ↦ o.local_decomp_linear_system hU hxU hψ_diff hτ_diff horth v idx
  let e0 : Fin (m + 1) → ℝ := Fin.cases 1 0
  let Rf := o.T • (o.f x - o.f (o.γ ψₓ τₓ) - fderiv ℝ o.f (o.γ ψₓ τₓ) z)
  have hRf_eq : o.T • o.f x =
      o.derivTime ψₓ τₓ + Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff ψₓ τₓ) z + Rf := by
    rw [o.derivTime_eq_smul_f, o.toEuclideanCLM_varCoeff, smul_apply]
    dsimp only [Rf]; rw [smul_sub, smul_sub]; abel
  have hRf_norm : ‖Rf‖ ≤ (o.T * B) * ‖z‖ ^ 2 := by
    dsimp only [Rf]; rw [norm_smul, Real.norm_of_nonneg hT0, mul_assoc]
    exact mul_le_mul_of_nonneg_left hf_quad hT0
  have hd_f_sys : ∀ idx, (dvec (o.T • o.f x) - e0) idx -
      ∑ col, E_mat idx col * (dvec (o.T • o.f x) - e0) col = ⟪o.adjTuple idx ψₓ τₓ, Rf⟫ := by
    intro idx
    have he0_sum : (∑ col, E_mat idx col * e0 col) = E_mat idx 0 := by
      rw [Fin.sum_univ_succ]; simp [e0]
    have hE0 : E_mat idx 0 = -⟪o.adjTuple idx ψₓ τₓ,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff ψₓ τₓ) z⟫ := by
      dsimp only [E_mat]; rw [o.adjPartial_zero, inner_neg_left, inner_toEuclideanCLM_transpose]
    have htan : ⟪o.adjTuple idx ψₓ τₓ, o.derivTime ψₓ τₓ⟫ = e0 idx := by
      refine Fin.cases ?_ ?_ idx <;> simp [adjTuple, e0]
    have hr_f : rvec (o.T • o.f x) idx = e0 idx +
        ⟪o.adjTuple idx ψₓ τₓ, Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff ψₓ τₓ) z⟫ +
        ⟪o.adjTuple idx ψₓ τₓ, Rf⟫ := by
      dsimp only [rvec]; rw [hRf_eq, inner_add_right, inner_add_right, htan]
    simp only [Pi.sub_apply, mul_sub]
    rw [Finset.sum_sub_distrib, he0_sum, hE0]
    linarith [hsys_all (o.T • o.f x) idx, hr_f]
  have hr_norm : ‖fun idx ↦ ⟪o.adjTuple idx ψₓ τₓ, Rf⟫‖ ≤ B * (o.T * B * ‖z‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun idx ↦
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hnorm_adj idx) hRf_norm (norm_nonneg _) hB)
  have hd_f_norm : ‖dvec (o.T • o.f x) - e0‖ ≤ (2 * o.T * B ^ 2) * ‖z‖ ^ 2 :=
    (hinv_half _ _ hd_f_sys).trans ((mul_le_mul_of_nonneg_left hr_norm zero_le_two).trans_eq
      (by ring))
  have hdτ_bd : |fderiv ℝ τ x (o.T • o.f x) - 1| ≤ (2 * o.T * B ^ 2) * ‖z‖ ^ 2 := by
    simpa [dvec, e0, Real.norm_eq_abs] using
      (norm_le_pi_norm (dvec (o.T • o.f x) - e0) 0).trans hd_f_norm
  have hdψ_bd : ‖fderiv ℝ ψ x (o.T • o.f x)‖ ≤ (2 * o.T * B ^ 2) * ‖z‖ ^ 2 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      simpa [dvec, e0, Real.norm_eq_abs] using
        (norm_le_pi_norm (dvec (o.T • o.f x) - e0) i.succ).trans hd_f_norm
  have hC_ge1 : 2 * o.T * B ^ 2 ≤ C := by
    dsimp [C, torusOUConst]
    have h1 : 0 ≤ 2 * ((m : ℝ) + 1) * o.T * B ^ 3 + o.T * B := by positivity
    have h2 :
        0 ≤ √o.T * (B + ((m : ℝ) + 1) * B ^ 3 + 6 * ((m : ℝ) + 1) ^ 2 * B ^ 4) := by
      positivity
    linarith
  refine ⟨hC_pos, hdτ_bd.trans (mul_le_mul_of_nonneg_right hC_ge1 (sq_nonneg _)),
    hdψ_bd.trans (mul_le_mul_of_nonneg_right hC_ge1 (sq_nonneg _)), fun σ u ↦ ?_⟩
  have h20 : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have hxtr_fd : ∀ w : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fun y ↦ y - o.γ (ψ y) (τ y)) x w =
        w - ∑ col : Fin (m + 1), dvec w col • o.tangentVec ψₓ τₓ col := fun w ↦ by
    have hd0 : HasFDerivAt (Function.uncurry o.γ) (fderiv ℝ (Function.uncurry o.γ) (ψₓ, τₓ))
        (ψ x, τ x) := (o.hγ_smooth.differentiable h20 (ψₓ, τₓ)).hasFDerivAt
    have hγ_fd := hd0.comp x (hψ_diff.hasFDerivAt.prodMk hτ_diff.hasFDerivAt)
    rw [Function.comp_def] at hγ_fd
    have hsub := (hasFDerivAt_id x).sub hγ_fd
    change HasFDerivAt (fun y ↦ y - o.γ (ψ y) (τ y)) _ x at hsub
    rw [hsub.fderiv]
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, o.fderiv_γ_uncurry_apply, Fin.sum_univ_succ]
    simp [dvec]
  have hdr_bd : ‖fderiv ℝ (fun y ↦ y - o.γ (ψ y) (τ y)) x (o.T • o.f x) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff ψₓ τₓ) z‖ ≤
      (2 * ((m : ℝ) + 1) * o.T * B ^ 3 + o.T * B) * ‖z‖ ^ 2 := by
    rw [hxtr_fd]; nth_rw 1 [hRf_eq]
    have htan_e0 : o.derivTime ψₓ τₓ = ∑ col : Fin (m + 1), e0 col • o.tangentVec ψₓ τₓ col := by
      rw [Fin.sum_univ_succ]; simp [e0]
    rw [show o.derivTime ψₓ τₓ + Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff ψₓ τₓ) z + Rf -
        (∑ col, dvec (o.T • o.f x) col • o.tangentVec ψₓ τₓ col) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff ψₓ τₓ) z =
        Rf - ∑ col, (dvec (o.T • o.f x) - e0) col • o.tangentVec ψₓ τₓ col by
      rw [htan_e0]; simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; abel]
    have hsum_bd : ‖∑ col, (dvec (o.T • o.f x) - e0) col • o.tangentVec ψₓ τₓ col‖ ≤
        (2 * ((m : ℝ) + 1) * o.T * B ^ 3) * ‖z‖ ^ 2 := by
      have h1 : (∑ col : Fin (m + 1), ‖(dvec (o.T • o.f x) - e0) col • o.tangentVec ψₓ τₓ col‖) ≤
          ∑ _ : Fin (m + 1), (2 * o.T * B ^ 2 * ‖z‖ ^ 2) * B :=
        Finset.sum_le_sum fun col _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul ((norm_le_pi_norm _ col).trans hd_f_norm) (hnorm_tan col)
            (norm_nonneg _) (by positivity)
      refine (norm_sum_le _ _).trans (h1.trans_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    exact (norm_sub_le _ _).trans ((add_le_add hRf_norm hsum_bd).trans_eq (by ring))
  let w_x := rectMatToCLMCLE n p (F x) u; let w_0 := rectMatToCLMCLE n p (F (o.γ ψₓ τₓ)) u
  have hw_sub : ‖w_x - w_0‖ ≤ B * ‖z‖ * ‖u‖ :=
    ((rectMatToCLMCLE n p (F x) - rectMatToCLMCLE n p (F (o.γ ψₓ τₓ))).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hF_lip (norm_nonneg _))
  have hw_x_bd : ‖w_x‖ ≤ (3 * B) * ‖u‖ := (norm_le_norm_sub_add w_x w_0).trans
    ((add_le_add hw_sub (ContinuousLinearMap.le_opNorm _ _)).trans ((add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_le_two hB) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hnorm_Fg (norm_nonneg _))).trans_eq (by ring)))
  have hr_wx_bd : ‖rvec w_x‖ ≤ (3 * B ^ 2) * ‖u‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun idx ↦
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hnorm_adj idx) hw_x_bd
        (norm_nonneg _) hB).trans_eq (by ring))
  have hd_wx_bd : ‖dvec w_x‖ ≤ (6 * B ^ 2) * ‖u‖ :=
    (hinv_half _ _ (hsys_all w_x)).trans ((mul_le_mul_of_nonneg_left hr_wx_bd zero_le_two).trans_eq
      (by ring))
  have hd_wx_diff : ‖dvec w_x - rvec w_x‖ ≤ (6 * ((m : ℝ) + 1) * B ^ 3) * ‖z‖ * ‖u‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun idx ↦ by
      rw [Pi.sub_apply, show dvec w_x idx - rvec w_x idx = ∑ col, E_mat idx col * dvec w_x col by
        linarith [hsys_all w_x idx]]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun col _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ col).trans hd_wx_bd)
            (abs_nonneg _)).trans ((Finset.sum_mul _ _ _).symm.trans_le
          ((mul_le_mul_of_nonneg_right (hE_row idx) (by positivity)).trans_eq (by ring))))
  have hr_diff : ‖rvec w_x - rvec w_0‖ ≤ B ^ 2 * ‖z‖ * ‖u‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun idx ↦ by
      rw [Pi.sub_apply]; dsimp only [rvec]; rw [← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hnorm_adj idx) hw_sub
        (norm_nonneg _) hB).trans_eq (by ring))
  have hd_w0_diff : ‖dvec w_x - rvec w_0‖ ≤ (B ^ 2 + 6 * ((m : ℝ) + 1) * B ^ 3) * ‖z‖ * ‖u‖ := by
    rw [show dvec w_x - rvec w_0 = (dvec w_x - rvec w_x) + (rvec w_x - rvec w_0) by abel]
    exact (norm_add_le _ _).trans ((add_le_add hd_wx_diff hr_diff).trans_eq (by ring))
  have hQ_w0 : WithLp.toLp 2 ((o.proj ψₓ τₓ * F (o.γ ψₓ τₓ)) *ᵥ u.ofLp) =
      w_0 - ∑ col : Fin (m + 1), rvec w_0 col • o.tangentVec ψₓ τₓ col := by
    rw [show WithLp.toLp 2 ((o.proj ψₓ τₓ * F (o.γ ψₓ τₓ)) *ᵥ u.ofLp) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj ψₓ τₓ) w_0 by
      ext i; simp [w_0, rectMatToCLMCLE, Matrix.mulVec_mulVec],
      o.toEuclideanCLM_proj_apply, Fin.sum_univ_succ]
    simp [rvec, adjTuple]; abel
  have hdf_unit : ‖fderiv ℝ (fun y ↦ y - o.γ (ψ y) (τ y)) x w_x -
      WithLp.toLp 2 ((o.proj ψₓ τₓ * F (o.γ ψₓ τₓ)) *ᵥ u.ofLp)‖ ≤
      (B + ((m : ℝ) + 1) * B ^ 3 + 6 * ((m : ℝ) + 1) ^ 2 * B ^ 4) * ‖z‖ * ‖u‖ := by
    rw [hxtr_fd, hQ_w0, show w_x - (∑ col, dvec w_x col • o.tangentVec ψₓ τₓ col) -
        (w_0 - ∑ col, rvec w_0 col • o.tangentVec ψₓ τₓ col) =
        (w_x - w_0) - ∑ col, (dvec w_x - rvec w_0) col • o.tangentVec ψₓ τₓ col by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; abel]
    have hsum_bd : ‖∑ col : Fin (m + 1), (dvec w_x - rvec w_0) col • o.tangentVec ψₓ τₓ col‖ ≤
        (((m : ℝ) + 1) * (B ^ 2 + 6 * ((m : ℝ) + 1) * B ^ 3) * B) * ‖z‖ * ‖u‖ := by
      have h1 : (∑ col : Fin (m + 1), ‖(dvec w_x - rvec w_0) col • o.tangentVec ψₓ τₓ col‖) ≤
          ∑ _ : Fin (m + 1), ((B ^ 2 + 6 * ((m : ℝ) + 1) * B ^ 3) * ‖z‖ * ‖u‖) * B :=
        Finset.sum_le_sum fun col _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul ((norm_le_pi_norm _ col).trans hd_w0_diff) (hnorm_tan col)
            (norm_nonneg _) (by positivity)
      refine (norm_sum_le _ _).trans (h1.trans_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    exact (norm_sub_le _ _).trans ((add_le_add hw_sub hsum_bd).trans_eq (by ring))
  have hdf_sc : ‖fderiv ℝ (fun y ↦ y - o.γ (ψ y) (τ y)) x ((σ * √o.T) • w_x) -
      (σ * √o.T) • WithLp.toLp 2 ((o.proj ψₓ τₓ * F (o.γ ψₓ τₓ)) *ᵥ u.ofLp)‖ ≤
      (√o.T * (B + ((m : ℝ) + 1) * B ^ 3 + 6 * ((m : ℝ) + 1) ^ 2 * B ^ 4)) *
        (|σ| * ‖z‖ * ‖u‖) := by
    rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hdf_unit (by positivity)).trans_eq (by ring)
  have hwx_def : w_x = WithLp.toLp 2 (F x *ᵥ u.ofLp) := rfl
  have hCdr : 2 * ((m : ℝ) + 1) * o.T * B ^ 3 + o.T * B ≤ C := by
    dsimp [C, torusOUConst]
    have h1 : 0 ≤ 1 + 2 * o.T * B ^ 2 := by positivity
    have h2 :
        0 ≤ √o.T * (B + ((m : ℝ) + 1) * B ^ 3 + 6 * ((m : ℝ) + 1) ^ 2 * B ^ 4) := by
      positivity
    linarith
  have hCdf :
      √o.T * (B + ((m : ℝ) + 1) * B ^ 3 + 6 * ((m : ℝ) + 1) ^ 2 * B ^ 4) ≤ C := by
    dsimp [C, torusOUConst]
    have h1 : 0 ≤ 1 + 2 * o.T * B ^ 2 := by positivity
    have h2 : 0 ≤ 2 * ((m : ℝ) + 1) * o.T * B ^ 3 + o.T * B := by positivity
    linarith
  rw [← hwx_def, map_add, add_sub_add_comm]
  exact ((norm_add_le _ _).trans (add_le_add hdr_bd hdf_sc)).trans
    ((add_le_add (mul_le_mul_of_nonneg_right hCdr (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hCdf (by positivity))).trans_eq (by ring))

/-- **Proposition 3.7 (`\label{eq:OUprocesstorus}`)**: first-order phase-time rates and
transversal drift-diffusion expansion near `γ(φ₀, t₀)`. -/
theorem exists_firstOrder_torus_ou_expansion (φ₀ : Fin m → ℝ) (t₀ : ℝ)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : ContDiff ℝ 1 F) :
    ∃ (U₀ : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ))
      (τ : EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ),
      IsOpen U₀ ∧ o.γ φ₀ t₀ ∈ U₀ ∧ ContDiffOn ℝ 1 ψ U₀ ∧ ContDiffOn ℝ 1 τ U₀ ∧
        ψ (o.γ φ₀ t₀) = φ₀ ∧ τ (o.γ φ₀ t₀) = t₀ ∧ 0 < C ∧
        ∀ x ∈ U₀,
          ⟪o.adjointTime (ψ x) (τ x), x - o.γ (ψ x) (τ x)⟫ = 0 ∧
          (∀ i : Fin m, ⟪o.adjointPhase i (ψ x) (τ x), x - o.γ (ψ x) (τ x)⟫ = 0) ∧
          Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj (ψ x) (τ x)) (x - o.γ (ψ x) (τ x)) =
            x - o.γ (ψ x) (τ x) ∧
          |fderiv ℝ τ x (o.T • o.f x) - 1| ≤ C * ‖x - o.γ (ψ x) (τ x)‖ ^ 2 ∧
          ‖fderiv ℝ ψ x (o.T • o.f x)‖ ≤ C * ‖x - o.γ (ψ x) (τ x)‖ ^ 2 ∧
          ∀ (σ : ℝ) (u : EuclideanSpace ℝ (Fin p)),
            ‖fderiv ℝ (fun y ↦ y - o.γ (ψ y) (τ y)) x
                (o.T • o.f x + (σ * √o.T) • WithLp.toLp 2 (F x *ᵥ u.ofLp)) -
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff (ψ x) (τ x)) (x - o.γ (ψ x) (τ x)) +
                (σ * √o.T) • WithLp.toLp 2
                  ((o.proj (ψ x) (τ x) * F (o.γ (ψ x) (τ x))) *ᵥ u.ofLp))‖ ≤
              C * (‖x - o.γ (ψ x) (τ x)‖ ^ 2 + |σ| * ‖x - o.γ (ψ x) (τ x)‖ * ‖u‖) := by
  obtain ⟨U, _, ψ, τ, hU, hγU, _, _, hψ_cd, hτ_cd, hψ0, hτ0, hU_spec⟩ :=
    o.exists_local_decomposition φ₀ t₀
  let KV : Set ((Fin m → ℝ) × ℝ) := Metric.closedBall (φ₀, t₀) 1
  have hKV : IsCompact KV := isCompact_closedBall (φ₀, t₀) 1
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by decide
  obtain ⟨L₂, _, hf_quad⟩ := o.exists_quad_remainder_bound_closedBall φ₀ t₀
  obtain ⟨L_F, _, hF_lip⟩ := o.exists_lip_rectMat_closedBall φ₀ t₀ hF
  obtain ⟨M_adj, hM_adj⟩ := hKV.exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun idx _ ↦
      (o.contDiff_adjTuple idx).continuous.norm).continuousOn
  obtain ⟨M_Dadj, hM_Dadj⟩ := hKV.exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun idx _ ↦
      continuous_finsetSum Finset.univ fun col _ ↦
        (o.continuous_adjPartial idx col).norm).continuousOn
  have htan_c : ∀ col : Fin (m + 1),
      Continuous fun q : (Fin m → ℝ) × ℝ ↦ o.tangentVec q.1 q.2 col := by
    intro col; refine Fin.cases ?_ ?_ col
    · simp only [o.tangentVec_zero]; convert o.contDiff_derivTime_uncurry.continuous; rfl
    · intro i; simp only [o.tangentVec_succ]
      convert (o.contDiff_derivPhase_uncurry i).continuous; rfl
  obtain ⟨M_tan, hM_tan⟩ := hKV.exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun col _ ↦ (htan_c col).norm).continuousOn
  obtain ⟨M_Fg, hM_Fg⟩ := hKV.exists_bound_of_continuousOn
    ((rectMatToCLMCLE n p).continuous.comp
      (hF.continuous.comp (o.hγ_smooth.of_le h12).continuous)).continuousOn
  let B : ℝ := max 1 (max L₂ (max L_F (max M_adj (max M_Dadj (max M_tan M_Fg)))))
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  let rz : ℝ := 1 / (2 * (((m : ℝ) + 1) * B + 1))
  have hmB : 0 ≤ ((m : ℝ) + 1) * B := by positivity
  have hrz_pos : 0 < rz := div_pos zero_lt_one (by linarith)
  have hψτ_c : ContinuousOn (fun x ↦ (ψ x, τ x)) U := hψ_cd.continuousOn.prodMk hτ_cd.continuousOn
  have hγ_c : ContinuousOn (fun x ↦ o.γ (ψ x) (τ x)) U :=
    (o.hγ_smooth.of_le h12).continuous.comp_continuousOn hψτ_c
  let U₁ := U ∩ Metric.ball (o.γ φ₀ t₀) 1
  let U₂ := U₁ ∩ (fun x ↦ (ψ x, τ x)) ⁻¹' Metric.ball (φ₀, t₀) 1
  let U₃ := U₂ ∩ (fun x ↦ o.γ (ψ x) (τ x)) ⁻¹' Metric.ball (o.γ φ₀ t₀) 1
  let U₀ := U₃ ∩ (fun x ↦ x - o.γ (ψ x) (τ x)) ⁻¹' Metric.ball 0 rz
  have hU₁ : IsOpen U₁ := hU.inter Metric.isOpen_ball
  have hU₂ : IsOpen U₂ :=
    (hψτ_c.mono Set.inter_subset_left).isOpen_inter_preimage hU₁ Metric.isOpen_ball
  have hU₃ : IsOpen U₃ :=
    (hγ_c.mono (Set.inter_subset_left.trans Set.inter_subset_left)).isOpen_inter_preimage hU₂
      Metric.isOpen_ball
  have hU₀ : IsOpen U₀ :=
    ((continuousOn_id.sub hγ_c).mono (Set.inter_subset_left.trans
      (Set.inter_subset_left.trans Set.inter_subset_left))).isOpen_inter_preimage hU₃
      Metric.isOpen_ball
  have hU₀_sub : U₀ ⊆ U := fun _ hx ↦ hx.1.1.1.1
  have hT_pos := o.hT
  refine ⟨U₀, ψ, τ, torusOUConst m o.T B, hU₀,
    ⟨⟨⟨⟨hγU, Metric.mem_ball_self zero_lt_one⟩, by simp [hψ0, hτ0]⟩, by simp [hψ0, hτ0]⟩,
      by simp [hψ0, hτ0, hrz_pos]⟩,
    hψ_cd.mono hU₀_sub, hτ_cd.mono hU₀_sub, hψ0, hτ0,
    by dsimp [torusOUConst]; positivity, ?_⟩
  rintro x ⟨⟨⟨⟨hxU, hx_ball⟩, hq_ball⟩, hγx_ball⟩, hz_ball⟩
  have hq_mem : (ψ x, τ x) ∈ KV := Metric.ball_subset_closedBall hq_ball
  have horth_all : ∀ y ∈ U,
      ⟪o.adjointTime (ψ y) (τ y), y - o.γ (ψ y) (τ y)⟫ = 0 ∧
        ∀ i : Fin m, ⟪o.adjointPhase i (ψ y) (τ y), y - o.γ (ψ y) (τ y)⟫ = 0 :=
    fun y hy ↦ ⟨(hU_spec y hy).2.1, (hU_spec y hy).2.2.1⟩
  have hz_le_two : ‖x - o.γ (ψ x) (τ x)‖ ≤ 2 := by
    have h1 : ‖x - o.γ φ₀ t₀‖ < 1 := by simpa [dist_eq_norm] using hx_ball
    have h2 : ‖o.γ (ψ x) (τ x) - o.γ φ₀ t₀‖ < 1 := by simpa [dist_eq_norm] using hγx_ball
    rw [show x - o.γ (ψ x) (τ x) = (x - o.γ φ₀ t₀) - (o.γ (ψ x) (τ x) - o.γ φ₀ t₀) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hL₂_le : L₂ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hLF_le : L_F ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMadj_le : M_adj ≤ B := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hMDadj_le : M_Dadj ≤ B := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))))
  have hMtan_le : M_tan ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))))
  have hMFg_le : M_Fg ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))))
  have hnorm_Dadj : ∀ idx col, ‖o.adjPartial idx col (ψ x) (τ x)‖ ≤ B := fun idx col ↦ by
    have h1 : ‖o.adjPartial idx col (ψ x) (τ x)‖ ≤
        ∑ i, ∑ c, ‖o.adjPartial i c (ψ x) (τ x)‖ :=
      (Finset.single_le_sum (f := fun c ↦ ‖o.adjPartial idx c (ψ x) (τ x)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ col)).trans
        (Finset.single_le_sum (f := fun i ↦ ∑ c, ‖o.adjPartial i c (ψ x) (τ x)‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ idx))
    have h2 : ‖∑ i, ∑ c, ‖o.adjPartial i c (ψ x) (τ x)‖‖ ≤ M_Dadj := hM_Dadj (ψ x, τ x) hq_mem
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      at h2
    exact (h1.trans h2).trans hMDadj_le
  have hE_small : ∀ idx : Fin (m + 1),
      (∑ col : Fin (m + 1), |⟪o.adjPartial idx col (ψ x) (τ x), x - o.γ (ψ x) (τ x)⟫|) ≤ 1 / 2 := by
    intro idx
    have hz_lt : ‖x - o.γ (ψ x) (τ x)‖ < rz := by simpa [dist_eq_norm] using hz_ball
    refine (Finset.sum_le_sum fun col _ ↦ (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hnorm_Dadj idx col) (norm_nonneg _))).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
    have hden_pos : 0 < 2 * (((m : ℝ) + 1) * B + 1) := by linarith
    calc ((m : ℝ) + 1) * (B * ‖x - o.γ (ψ x) (τ x)‖)
        ≤ ((m : ℝ) + 1) * (B * rz) := by gcongr
      _ = (((m : ℝ) + 1) * B) / (2 * (((m : ℝ) + 1) * B + 1)) := by dsimp [rz]; ring
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hden_pos zero_lt_two]
          linarith
  have hnorm_adj : ∀ idx, ‖o.adjTuple idx (ψ x) (τ x)‖ ≤ B := fun idx ↦ by
    have h1 : ‖o.adjTuple idx (ψ x) (τ x)‖ ≤ ∑ i, ‖o.adjTuple i (ψ x) (τ x)‖ :=
      Finset.single_le_sum (f := fun i ↦ ‖o.adjTuple i (ψ x) (τ x)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ idx)
    have h2 : ‖∑ i, ‖o.adjTuple i (ψ x) (τ x)‖‖ ≤ M_adj := hM_adj (ψ x, τ x) hq_mem
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h2
    exact (h1.trans h2).trans hMadj_le
  have hnorm_tan : ∀ col, ‖o.tangentVec (ψ x) (τ x) col‖ ≤ B := fun col ↦ by
    have h1 : ‖o.tangentVec (ψ x) (τ x) col‖ ≤ ∑ c, ‖o.tangentVec (ψ x) (τ x) c‖ :=
      Finset.single_le_sum (f := fun c ↦ ‖o.tangentVec (ψ x) (τ x) c‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ col)
    have h2 : ‖∑ c, ‖o.tangentVec (ψ x) (τ x) c‖‖ ≤ M_tan := hM_tan (ψ x, τ x) hq_mem
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h2
    exact (h1.trans h2).trans hMtan_le
  have hbound := o.firstOrder_torus_ou_bound_at hB hU hxU
    ((hψ_cd.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
    ((hτ_cd.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
    horth_all hz_le_two hE_small
    ((hf_quad _ (Metric.ball_subset_closedBall hγx_ball) x
      (Metric.ball_subset_closedBall hx_ball)).trans
      (mul_le_mul_of_nonneg_right hL₂_le (sq_nonneg _)))
    ((hF_lip _ (Metric.ball_subset_closedBall hγx_ball) x
      (Metric.ball_subset_closedBall hx_ball)).trans
      (mul_le_mul_of_nonneg_right hLF_le (norm_nonneg _)))
    hnorm_adj hnorm_Dadj hnorm_tan
    ((hM_Fg (ψ x, τ x) hq_mem).trans hMFg_le)
  exact ⟨(hU_spec x hxU).2.1, (hU_spec x hxU).2.2.1, (hU_spec x hxU).2.2.2.1,
    hbound.2.1, hbound.2.2.1, hbound.2.2.2⟩

end NormallyHyperbolicTorus

/-! ### Part 2: Quasiperiodic Brownian OU Process and Rescaled Covariance (`(906)–(930)`) -/

namespace QuasiperiodicTorus

variable {n m p : ℕ} (o : QuasiperiodicTorus n m)

/-- Back-propagated diffusion matrix `G(ψ, s) = X^{-1}(ψ, s) F(γ(ψ, s))` along the torus. -/
noncomputable def torusNoiseG (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (ψ : Fin m → ℝ) (s : ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  o.fundMatInv ψ s * F (o.γ ψ s)

/-- Explicit definition of `QuasiperiodicTorus.torusNoiseG`. -/
theorem torusNoiseG_def (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (ψ : Fin m → ℝ) (s : ℝ) :
    o.torusNoiseG F ψ s = o.fundMatInv ψ s * F (o.γ ψ s) := by rfl

/-- Joint continuity of `Function.uncurry (o.torusNoiseG F)` when `F` is continuous. -/
theorem continuous_torusNoiseG_uncurry {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    (hF : Continuous F) : Continuous (Function.uncurry (o.torusNoiseG F)) :=
  continuous_matrix_mul o.contDiff_fundMatInv_uncurry.continuous
    (hF.comp o.hγ_smooth.continuous)

/-- Time continuity of `o.torusNoiseG F ψ` when `F` is continuous. -/
theorem continuous_torusNoiseG {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    (hF : Continuous F) (ψ : Fin m → ℝ) : Continuous (o.torusNoiseG F ψ) :=
  (o.continuous_torusNoiseG_uncurry hF).comp (continuous_const.prodMk continuous_id)

/-- `ℤ^m`-periodicity of `o.torusNoiseG F · s` in `ψ`. -/
theorem isZPeriodic_torusNoiseG (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (s : ℝ) : IsZPeriodic (fun ψ ↦ o.torusNoiseG F ψ s) := fun k ψ ↦ by
  simp only [torusNoiseG_def, o.isZPeriodic_fundMatInv s k ψ, o.hγ_per s k ψ]

/-- Multi-period shift identity `G(ψ, k + s) = X^{-1}(ψ, k) G(ψ + k • ρ, s)` (`k : ℕ`). -/
theorem torusNoiseG_natCast_add (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (ψ : Fin m → ℝ) (k : ℕ) (s : ℝ) :
    o.torusNoiseG F ψ ((k : ℝ) + s) =
      o.fundMatInv ψ k * o.torusNoiseG F (ψ + (k : ℝ) • o.ρ) s := by
  rw [torusNoiseG_def, o.fundMatInv_natCast_add, o.γ_natCast_add, Matrix.mul_assoc,
    ← torusNoiseG_def]

/-- Multi-period shift identity `G(ψ, s + k) = X^{-1}(ψ, k) G(ψ + k • ρ, s)` (`k : ℕ`). -/
theorem torusNoiseG_add_natCast (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (ψ : Fin m → ℝ) (s : ℝ) (k : ℕ) :
    o.torusNoiseG F ψ (s + (k : ℝ)) =
      o.fundMatInv ψ k * o.torusNoiseG F (ψ + (k : ℝ) • o.ρ) s := by
  rw [add_comm s (k : ℝ), o.torusNoiseG_natCast_add]

/-- Single-period shift identity `G(ψ, s + 1) = X^{-1}(ψ, 1) G(ψ + ρ, s)`. -/
theorem torusNoiseG_add_one (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (ψ : Fin m → ℝ) (s : ℝ) :
    o.torusNoiseG F ψ (s + 1) = o.fundMatInv ψ 1 * o.torusNoiseG F (ψ + o.ρ) s := by
  simpa using o.torusNoiseG_add_natCast F ψ s 1

end QuasiperiodicTorus

namespace NormallyHyperbolicTorus

variable {n m p : ℕ} (o : NormallyHyperbolicTorus n m)

section TorusOU

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : Fin p → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Raw variation-of-constants quasiperiodic Ornstein–Uhlenbeck process `(908)`. -/
noncomputable def torusOUProcessRaw (hW : IsFilteredIndepPreBrownian ℱ W P)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (σ : ℝ) (x₀ : (Fin m → ℝ) → Ω → EuclideanSpace ℝ (Fin n))
    (ψ : Fin m → ℝ) (τ : ℝ≥0) (varpi : Ω) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat ψ τ) (x₀ ψ varpi) +
    (σ * √o.T) • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat ψ τ)
      (detMatrixIto hW (fun s ↦ o.fundMatInv ψ s * o.proj ψ s * F (o.γ ψ s)) τ varpi)

/-- Explicit definition of `NormallyHyperbolicTorus.torusOUProcessRaw`. -/
theorem torusOUProcessRaw_def (hW : IsFilteredIndepPreBrownian ℱ W P)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (σ : ℝ) (x₀ : (Fin m → ℝ) → Ω → EuclideanSpace ℝ (Fin n))
    (ψ : Fin m → ℝ) (τ : ℝ≥0) (varpi : Ω) :
    o.torusOUProcessRaw hW F σ x₀ ψ τ varpi =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat ψ τ) (x₀ ψ varpi) +
        (σ * √o.T) • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat ψ τ)
          (detMatrixIto hW (fun s ↦ o.fundMatInv ψ s * o.proj ψ s * F (o.γ ψ s)) τ varpi) := by
  rfl

/-- Projected variation-of-constants quasiperiodic Ornstein–Uhlenbeck process `(909)`. -/
noncomputable def torusOUProcess (hW : IsFilteredIndepPreBrownian ℱ W P)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (σ : ℝ) (x₀ : (Fin m → ℝ) → Ω → EuclideanSpace ℝ (Fin n))
    (ψ : Fin m → ℝ) (τ : ℝ≥0) (varpi : Ω) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat ψ τ) (x₀ ψ varpi) +
    (σ * √o.T) • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj ψ τ * o.fundMat ψ τ)
      (detMatrixIto hW (o.torusNoiseG F ψ) τ varpi)

/-- Explicit definition of `NormallyHyperbolicTorus.torusOUProcess`. -/
theorem torusOUProcess_def (hW : IsFilteredIndepPreBrownian ℱ W P)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (σ : ℝ) (x₀ : (Fin m → ℝ) → Ω → EuclideanSpace ℝ (Fin n))
    (ψ : Fin m → ℝ) (τ : ℝ≥0) (varpi : Ω) :
    o.torusOUProcess hW F σ x₀ ψ τ varpi =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat ψ τ) (x₀ ψ varpi) +
        (σ * √o.T) • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj ψ τ * o.fundMat ψ τ)
          (detMatrixIto hW (o.torusNoiseG F ψ) τ varpi) := by rfl

/-- Equivalence of `(908)` and `(909)` up to indistinguishability. -/
theorem torusOUProcessRaw_indist (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ varpi ∂P, Continuous (fun t ↦ W j t varpi))
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : Continuous F)
    (σ : ℝ) (x₀ : (Fin m → ℝ) → Ω → EuclideanSpace ℝ (Fin n)) (ψ : Fin m → ℝ) :
    o.torusOUProcessRaw hW F σ x₀ ψ ≡ᵐ[P] o.torusOUProcess hW F σ x₀ ψ := by
  have hint_eq : (fun s ↦ o.fundMatInv ψ s * o.proj ψ s * F (o.γ ψ s)) =
      fun s ↦ o.projZero ψ * o.torusNoiseG F ψ s := by
    ext s i j; rw [o.fundMatInv_mul_proj ψ s, Matrix.mul_assoc, ← o.torusNoiseG_def]
  rw [show o.torusOUProcessRaw hW F σ x₀ ψ = fun (τ : ℝ≥0) varpi ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat ψ τ) (x₀ ψ varpi) +
        (σ * √o.T) • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat ψ τ)
          (detMatrixIto hW (fun s ↦ o.projZero ψ * o.torusNoiseG F ψ s) τ varpi) by
    ext τ varpi i; rw [torusOUProcessRaw_def, hint_eq]]
  filter_upwards
    [detMatrixIto_const_mul_indist hW hc (o.projZero ψ) (o.continuous_torusNoiseG hF ψ)]
    with varpi hvarpi τ
  rw [torusOUProcess_def, hvarpi τ, ← o.fundMat_mul_projZero ψ τ, map_mul, mul_apply_eq_comp]; rfl

/-- Adjoint matrix conservation `Λ(ψ, τ)ᵀ x_tr(ψ, τ) = Ω(ψ)ᵀ x_tr(ψ, 0)` (line 919). -/
theorem lambdaMat_transpose_mulVec_torusOUProcess (hW : IsFilteredIndepPreBrownian ℱ W P)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (σ : ℝ) (x₀ : (Fin m → ℝ) → Ω → EuclideanSpace ℝ (Fin n))
    (ψ : Fin m → ℝ) (τ : ℝ≥0) (varpi : Ω) :
    (o.lambdaMat ψ τ)ᵀ *ᵥ (o.torusOUProcess hW F σ x₀ ψ τ varpi).ofLp =
      (o.omegaMat ψ)ᵀ *ᵥ (x₀ ψ varpi).ofLp := by
  have h1 : (o.lambdaMat ψ τ)ᵀ * o.fundMat ψ τ = (o.omegaMat ψ)ᵀ := by
    rw [o.lambdaMat_def, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      o.inv_mul_fundMat, Matrix.mul_one]
  rw [torusOUProcess_def, WithLp.ofLp_add, Matrix.mulVec_add, WithLp.ofLp_smul,
    Matrix.mulVec_smul, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, h1,
    Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    o.lambdaMat_transpose_mul_proj, Matrix.zero_mul, Matrix.zero_mulVec, smul_zero, add_zero]

/-- Pointwise transversality equivalence `Λ(ψ, τ)ᵀ x_tr(ψ, τ) = 0 ↔ Ω(ψ)ᵀ x_tr(ψ, 0) = 0`
(line 919). -/
theorem lambdaMat_transpose_mulVec_torusOUProcess_eq_zero_iff
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (σ : ℝ) (x₀ : (Fin m → ℝ) → Ω → EuclideanSpace ℝ (Fin n))
    (ψ : Fin m → ℝ) (τ : ℝ≥0) (varpi : Ω) :
    (o.lambdaMat ψ τ)ᵀ *ᵥ (o.torusOUProcess hW F σ x₀ ψ τ varpi).ofLp = 0 ↔
      (o.omegaMat ψ)ᵀ *ᵥ (x₀ ψ varpi).ofLp = 0 := by
  rw [o.lambdaMat_transpose_mulVec_torusOUProcess]

end TorusOU

/-- Deterministic quasiperiodic covariance evolution operator `\label{eq:Ctr_integraltorus}`
(`(927)–(928)`). -/
noncomputable def torusCovEvol (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (C₀ : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ψ : Fin m → ℝ) (τ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  o.fundMat ψ τ * C₀ ψ * (o.fundMat ψ τ)ᵀ + o.T • (o.proj ψ τ * o.fundMat ψ τ *
    (∫ s in (0 : ℝ)..τ, o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ) *
    (o.fundMat ψ τ)ᵀ * (o.proj ψ τ)ᵀ)

/-- Explicit definition of `NormallyHyperbolicTorus.torusCovEvol`. -/
theorem torusCovEvol_def (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (C₀ : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ψ : Fin m → ℝ) (τ : ℝ) :
    o.torusCovEvol F C₀ ψ τ =
      o.fundMat ψ τ * C₀ ψ * (o.fundMat ψ τ)ᵀ + o.T • (o.proj ψ τ * o.fundMat ψ τ *
        (∫ s in (0 : ℝ)..τ, o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ) *
        (o.fundMat ψ τ)ᵀ * (o.proj ψ τ)ᵀ) := by rfl

/-- Initial value `C(ψ, 0) = C₀(ψ)`. -/
@[simp] theorem torusCovEvol_zero (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (C₀ : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ψ : Fin m → ℝ) :
    o.torusCovEvol F C₀ ψ 0 = C₀ ψ := by simp [torusCovEvol_def]

/-- Adjoint quadratic form conservation `Λ(ψ, τ)ᵀ C(ψ, τ) Λ(ψ, τ) = Ω(ψ)ᵀ C₀(ψ) Ω(ψ)`
(line 930). -/
theorem lambdaMat_transpose_mul_torusCovEvol_mul_lambdaMat
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (C₀ : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ψ : Fin m → ℝ) (τ : ℝ) :
    (o.lambdaMat ψ τ)ᵀ * o.torusCovEvol F C₀ ψ τ * o.lambdaMat ψ τ =
      (o.omegaMat ψ)ᵀ * C₀ ψ * o.omegaMat ψ := by
  have h1 : (o.lambdaMat ψ τ)ᵀ * o.fundMat ψ τ = (o.omegaMat ψ)ᵀ := by
    rw [o.lambdaMat_def, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      o.inv_mul_fundMat, Matrix.mul_one]
  have h2 : (o.fundMat ψ τ)ᵀ * o.lambdaMat ψ τ = o.omegaMat ψ := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h1
  have hQ : (o.lambdaMat ψ τ)ᵀ * o.proj ψ τ = 0 := o.lambdaMat_transpose_mul_proj ψ τ
  rw [torusCovEvol_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have ht1 : (o.lambdaMat ψ τ)ᵀ * (o.fundMat ψ τ * C₀ ψ * (o.fundMat ψ τ)ᵀ) * o.lambdaMat ψ τ =
      (o.omegaMat ψ)ᵀ * C₀ ψ * o.omegaMat ψ := by
    calc (o.lambdaMat ψ τ)ᵀ * (o.fundMat ψ τ * C₀ ψ * (o.fundMat ψ τ)ᵀ) * o.lambdaMat ψ τ
        = ((o.lambdaMat ψ τ)ᵀ * o.fundMat ψ τ) * C₀ ψ * ((o.fundMat ψ τ)ᵀ * o.lambdaMat ψ τ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, h2]
  have ht2 : (o.lambdaMat ψ τ)ᵀ * (o.proj ψ τ * o.fundMat ψ τ *
      (∫ s in (0 : ℝ)..τ, o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ) *
      (o.fundMat ψ τ)ᵀ * (o.proj ψ τ)ᵀ) * o.lambdaMat ψ τ = 0 := by
    calc (o.lambdaMat ψ τ)ᵀ * (o.proj ψ τ * o.fundMat ψ τ *
          (∫ s in (0 : ℝ)..τ, o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ) *
          (o.fundMat ψ τ)ᵀ * (o.proj ψ τ)ᵀ) * o.lambdaMat ψ τ
        = ((o.lambdaMat ψ τ)ᵀ * o.proj ψ τ) * (o.fundMat ψ τ *
          (∫ s in (0 : ℝ)..τ, o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ) *
          (o.fundMat ψ τ)ᵀ * (o.proj ψ τ)ᵀ * o.lambdaMat ψ τ) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQ, Matrix.zero_mul]
  rw [ht1, ht2, smul_zero, add_zero]

/-- Vanishing equivalence `Λ(ψ, τ)ᵀ C(ψ, τ) Λ(ψ, τ) = 0 ↔ Ω(ψ)ᵀ C₀(ψ) Ω(ψ) = 0` (line 930). -/
theorem lambdaMat_transpose_mul_torusCovEvol_mul_lambdaMat_eq_zero_iff
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (C₀ : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ψ : Fin m → ℝ) (τ : ℝ) :
    (o.lambdaMat ψ τ)ᵀ * o.torusCovEvol F C₀ ψ τ * o.lambdaMat ψ τ = 0 ↔
      (o.omegaMat ψ)ᵀ * C₀ ψ * o.omegaMat ψ = 0 := by
  rw [o.lambdaMat_transpose_mul_torusCovEvol_mul_lambdaMat]

/-- **Rescaled quasiperiodic OU covariance formula** (`\label{eq:cov_deftorus}` =
`\label{eq:Ctr_integraltorus}`). -/
theorem rescaledCov_torusOUProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin p → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ varpi ∂P, Continuous (fun t ↦ W j t varpi))
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : Continuous F)
    {σ : ℝ} (hσ : σ ≠ 0) {x₀ : (Fin m → ℝ) → Ω → EuclideanSpace ℝ (Fin n)} (ψ : Fin m → ℝ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] (x₀ ψ)) (hx₀_lp : MemLp (x₀ ψ) 2 P) (τ : ℝ≥0) :
    (1 / σ ^ 2) • (∫ varpi, Matrix.vecMulVec (o.torusOUProcess hW F σ x₀ ψ τ varpi).ofLp
        (o.torusOUProcess hW F σ x₀ ψ τ varpi).ofLp ∂P) =
      o.torusCovEvol F
        (fun φ ↦ (1 / σ ^ 2) • ∫ varpi, Matrix.vecMulVec (x₀ φ varpi).ofLp
          (x₀ φ varpi).ofLp ∂P) ψ τ := by
  have := hW.isProbabilityMeasure
  let A_w (varpi : Ω) := Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat ψ τ) (x₀ ψ varpi)
  let I_w (varpi : Ω) := detMatrixIto hW (o.torusNoiseG F ψ) τ varpi
  let B_w (varpi : Ω) :=
    (σ * √o.T) • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj ψ τ * o.fundMat ψ τ) (I_w varpi)
  have hx₀_c (r : Fin n) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) r).comp_memLp' hx₀_lp
  have hA_sm (i : Fin n) : StronglyMeasurable[ℱ 0] (fun varpi ↦ (A_w varpi).ofLp i) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat ψ τ))).continuous.comp_stronglyMeasurable hx₀_meas
  have hA_lp (i : Fin n) : MemLp (fun varpi ↦ (A_w varpi).ofLp i) 2 P :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat ψ τ))).comp_memLp' hx₀_lp
  have hI_c (r : Fin n) := memLp_detMatrixIto_coord hW hc (o.continuous_torusNoiseG hF ψ) τ r
  have hB_lp (i : Fin n) : MemLp (fun varpi ↦ (B_w varpi).ofLp i) 2 P := by
    have hI_lp : MemLp I_w 2 P := by
      rw [show I_w = fun varpi ↦ ∑ r : Fin n, ((I_w varpi).ofLp r) • EuclideanSpace.single r (1 : ℝ)
        by ext varpi r; simp [I_w, Finset.sum_apply, Pi.single_apply]]
      exact memLp_finsetSum Finset.univ fun r _ ↦ ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single r (1 : ℝ))).comp_memLp' (hI_c r)
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).comp ((σ * √o.T) •
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj ψ τ * o.fundMat ψ τ))).comp_memLp' hI_lp
  have hcross_ito (ξ : Ω → ℝ) (hξ_sm : StronglyMeasurable[ℱ 0] ξ) (hξ_lp : MemLp ξ 2 P)
      (r : Fin n) : ∫ varpi, ξ varpi * (I_w varpi).ofLp r ∂P = 0 := by
    simp only [I_w, detMatrixIto_def, WithLp.ofLp_toLp, Finset.mul_sum]
    have hbi (j) := brownianIntegrable_of_continuous_det (ℱ := ℱ) (P := P)
      (continuous_matrix_iff.mp (o.continuous_torusNoiseG hF ψ) r j)
    let J (j : Fin p) : Ω → ℝ :=
      (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s _ ↦ o.torusNoiseG F ψ s r j) τ
    have hterm (j) : Integrable (fun varpi ↦ ξ varpi * J j varpi) P :=
      hξ_lp.integrable_mul
        ((hW.coord_isFilteredPreBrownianReal j).memLp_itoIntegral (hc j) (hbi j) τ)
    rw [integral_finsetSum Finset.univ fun j _ ↦ hterm j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmart := (hW.coord_isFilteredPreBrownianReal j).martingale_itoIntegral (hc j) (hbi j)
    have hae0 : P[ξ * J j | ℱ 0] =ᵐ[P] 0 := by
      filter_upwards [MeasureTheory.condExp_mul_of_stronglyMeasurable_left (m := ℱ 0) hξ_sm
          (hterm j) (hmart.integrable τ), hmart.condExp_ae_eq (zero_le : (0 : ℝ≥0) ≤ τ),
        (hW.coord_isFilteredPreBrownianReal j).itoIntegral_zero_ae_eq (hc j) (hbi j)]
        with varpi h1 h2 h3
      have h3' : (hW.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s _ ↦ o.torusNoiseG F ψ (s : ℝ) r j) 0 varpi = 0 := h3
      rw [h1, Pi.mul_apply, h2, h3', mul_zero]; rfl
    change ∫ varpi, (ξ * J j) varpi ∂P = 0
    rw [← integral_condExp (ℱ.le 0), MeasureTheory.integral_congr_ae hae0]; simp
  have hcross_AB (i k : Fin n) : ∫ varpi, (A_w varpi).ofLp i * (B_w varpi).ofLp k ∂P = 0 := by
    let c_r (r : Fin n) := (σ * √o.T) * (o.proj ψ τ * o.fundMat ψ τ) k r
    let T_r (r : Fin n) (varpi : Ω) := c_r r * ((A_w varpi).ofLp i * (I_w varpi).ofLp r)
    have hsum_eq : (fun varpi ↦ (A_w varpi).ofLp i * (B_w varpi).ofLp k) =
        fun varpi ↦ ∑ r : Fin n, T_r r varpi := by
      ext varpi
      simp only [B_w, T_r, c_r, WithLp.ofLp_smul, Pi.smul_apply, Matrix.ofLp_toEuclideanCLM,
        Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum_eq, integral_finsetSum (s := Finset.univ) (f := T_r) fun r _ ↦
      ((hA_lp i).integrable_mul (hI_c r)).const_mul (c_r r)]
    exact Finset.sum_eq_zero fun r _ ↦ by
      change (∫ varpi, c_r r * ((A_w varpi).ofLp i * (I_w varpi).ofLp r) ∂P) = 0
      rw [MeasureTheory.integral_const_mul, hcross_ito _ (hA_sm i) (hA_lp i) r, mul_zero]
  have hsq : (σ * √o.T) * (σ * √o.T) = σ ^ 2 * o.T := by
    rw [show (σ * √o.T) * (σ * √o.T) = σ ^ 2 * (√o.T ^ 2) by ring, Real.sq_sqrt o.hT.le]
  have hterm_lp (r : Fin n) := (hA_lp r).add (hB_lp r)
  ext i k
  rw [Matrix.smul_apply, smul_eq_mul, integral_matrix_apply (φ := fun varpi ↦ Matrix.vecMulVec
      (o.torusOUProcess hW F σ x₀ ψ τ varpi).ofLp (o.torusOUProcess hW F σ x₀ ψ τ varpi).ofLp)
      (fun r l ↦ (hterm_lp r).integrable_mul (hterm_lp l))]
  have hsum4 : (∫ varpi, Matrix.vecMulVec (o.torusOUProcess hW F σ x₀ ψ τ varpi).ofLp
      (o.torusOUProcess hW F σ x₀ ψ τ varpi).ofLp i k ∂P) =
      (∫ varpi, (A_w varpi).ofLp i * (A_w varpi).ofLp k ∂P) +
        (∫ varpi, (B_w varpi).ofLp i * (B_w varpi).ofLp k ∂P) := by
    let fAA : Ω → ℝ := fun varpi ↦ (A_w varpi).ofLp i * (A_w varpi).ofLp k
    let fAB : Ω → ℝ := fun varpi ↦ (A_w varpi).ofLp i * (B_w varpi).ofLp k
    let fBA : Ω → ℝ := fun varpi ↦ (B_w varpi).ofLp i * (A_w varpi).ofLp k
    let fBB : Ω → ℝ := fun varpi ↦ (B_w varpi).ofLp i * (B_w varpi).ofLp k
    have hAA : Integrable fAA P := (hA_lp i).integrable_mul (hA_lp k)
    have hAB : Integrable fAB P := (hA_lp i).integrable_mul (hB_lp k)
    have hBA : Integrable fBA P := (hB_lp i).integrable_mul (hA_lp k)
    have hBB : Integrable fBB P := (hB_lp i).integrable_mul (hB_lp k)
    have hadd1 := integral_add (hAA.add hAB) (hBA.add hBB)
    have hadd2 : (∫ a, (fAA + fAB) a ∂P) = (∫ a, fAA a ∂P) + ∫ a, fAB a ∂P :=
      integral_add hAA hAB
    have hadd3 : (∫ a, (fBA + fBB) a ∂P) = (∫ a, fBA a ∂P) + ∫ a, fBB a ∂P :=
      integral_add hBA hBB
    have hsp : (∫ varpi, Matrix.vecMulVec (o.torusOUProcess hW F σ x₀ ψ τ varpi).ofLp
        (o.torusOUProcess hW F σ x₀ ψ τ varpi).ofLp i k ∂P) =
        ∫ varpi, (fAA + fAB) varpi + (fBA + fBB) varpi ∂P :=
      integral_congr_ae (.of_forall fun varpi ↦ by
        simp only [torusOUProcess_def, Matrix.vecMulVec_apply, WithLp.ofLp_add, Pi.add_apply,
          fAA, fAB, fBA, fBB]
        change ((A_w varpi).ofLp i + (B_w varpi).ofLp i) *
          ((A_w varpi).ofLp k + (B_w varpi).ofLp k) = _; ring)
    rw [hsp, hadd1, hadd2, hadd3]
    change (∫ varpi, fAA varpi ∂P) + (∫ varpi, fAB varpi ∂P) +
      ((∫ varpi, fBA varpi ∂P) + (∫ varpi, fBB varpi ∂P)) = _
    rw [show (∫ varpi, fAB varpi ∂P) = 0 from hcross_AB i k,
      show (∫ varpi, fBA varpi ∂P) = 0 by simpa [fBA, mul_comm] using hcross_AB k i,
      add_zero, zero_add]
  have hAA_ik := integral_vecMulVec_toEuclideanCLM (o.fundMat ψ τ) (x₀ ψ) hx₀_c i k
  have hBB_ik : (∫ varpi, (B_w varpi).ofLp i * (B_w varpi).ofLp k ∂P) =
      (σ ^ 2 * o.T) * (o.proj ψ τ * o.fundMat ψ τ *
        (∫ s in (0 : ℝ)..(τ : ℝ), o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ) *
        (o.fundMat ψ τ)ᵀ * (o.proj ψ τ)ᵀ) i k := by
    simp_rw [show ∀ varpi, (B_w varpi).ofLp i * (B_w varpi).ofLp k =
        (σ ^ 2 * o.T) * ((Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj ψ τ * o.fundMat ψ τ)
          (I_w varpi)).ofLp i * (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj ψ τ * o.fundMat ψ τ)
          (I_w varpi)).ofLp k) from fun varpi ↦ by
      simp only [B_w, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; rw [← hsq]; ring]
    rw [MeasureTheory.integral_const_mul,
      integral_vecMulVec_toEuclideanCLM (o.proj ψ τ * o.fundMat ψ τ) I_w hI_c i k,
      integral_vecMulVec_detMatrixIto hW hc (o.continuous_torusNoiseG hF ψ)
        (o.continuous_torusNoiseG hF ψ) τ]
    simp only [Matrix.transpose_mul, mul_assoc]
  rw [hsum4, hAA_ik, hBB_ik, torusCovEvol_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_add,
    ← mul_assoc (1 / σ ^ 2) (σ ^ 2 * o.T), show (1 / σ ^ 2) * (σ ^ 2 * o.T) = o.T by
      field_simp [hσ]]

end NormallyHyperbolicTorus

/-! ### Part 3: Lemma 3.8 — Shifted Noise Gramian and Multi-Period Covariance Recursion -/

namespace QuasiperiodicTorus

variable {n m p : ℕ} (o : QuasiperiodicTorus n m)

/-- Single-period noise Gramian `𝓘(ψ) = ∫_0^1 G(ψ, s) G(ψ, s)ᵀ ds` `(934)`. -/
noncomputable def torusNoiseGram (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (ψ : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∫ s in (0 : ℝ)..1, o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ

/-- Explicit definition of `QuasiperiodicTorus.torusNoiseGram`. -/
theorem torusNoiseGram_def (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (ψ : Fin m → ℝ) :
    o.torusNoiseGram F ψ = ∫ s in (0 : ℝ)..1, o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ := by
  rfl

/-- Continuity of `o.torusNoiseGram F` when `F` is continuous. -/
theorem continuous_torusNoiseGram {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    (hF : Continuous F) : Continuous (o.torusNoiseGram F) := by
  have hunc : Continuous
      (Function.uncurry fun ψ s ↦ o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ) :=
    continuous_matrix_mul (o.continuous_torusNoiseG_uncurry hF)
      (continuous_matrix_transpose (o.continuous_torusNoiseG_uncurry hF))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hunc continuous_const

/-- `ℤ^m`-periodicity of `o.torusNoiseGram F`. -/
theorem isZPeriodic_torusNoiseGram (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ) :
    IsZPeriodic (o.torusNoiseGram F) := fun k ψ ↦ by
  simp only [torusNoiseGram_def, o.isZPeriodic_torusNoiseG F _ k ψ]

/-- Multi-period shifted Gramian identity over an arbitrary interval `[a, b]`. -/
theorem fundMat_mul_integral_torusNoiseG_add
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    (hF : Continuous F) (ψ : Fin m → ℝ) (k : ℕ) (a b : ℝ) :
    o.fundMat ψ k * (∫ s in (a + k)..(b + k), o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ) *
        (o.fundMat ψ k)ᵀ =
      ∫ s in a..b, o.torusNoiseG F (ψ + (k : ℝ) • o.ρ) s *
        (o.torusNoiseG F (ψ + (k : ℝ) • o.ρ) s)ᵀ := by
  let g (s : ℝ) := o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ
  have hg : Continuous g := continuous_matrix_mul (o.continuous_torusNoiseG hF ψ)
    (continuous_matrix_transpose (o.continuous_torusNoiseG hF ψ))
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ o.fundMat ψ k * M * (o.fundMat ψ k)ᵀ
        map_add' := fun _ _ ↦ by simp [mul_add, add_mul],
        map_smul' := fun _ _ ↦ by dsimp; simp }
  change L (∫ s in (a + k)..(b + k), g s) = _
  have hcomm : L (∫ s in a..b, g (s + k)) = ∫ s in a..b, L (g (s + k)) :=
    (L.intervalIntegral_comp_comm
      ((hg.comp (continuous_id.add continuous_const)).intervalIntegrable a b)).symm
  rw [← intervalIntegral.integral_comp_add_right g (k : ℝ), hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change o.fundMat ψ k * (o.torusNoiseG F ψ (s + k) * (o.torusNoiseG F ψ (s + k))ᵀ) *
    (o.fundMat ψ k)ᵀ = _
  rw [o.torusNoiseG_add_natCast]
  calc o.fundMat ψ k * ((o.fundMatInv ψ k * o.torusNoiseG F (ψ + (k : ℝ) • o.ρ) s) *
          (o.fundMatInv ψ k * o.torusNoiseG F (ψ + (k : ℝ) • o.ρ) s)ᵀ) * (o.fundMat ψ k)ᵀ
      = (o.fundMat ψ k * o.fundMatInv ψ k) *
          (o.torusNoiseG F (ψ + (k : ℝ) • o.ρ) s * (o.torusNoiseG F (ψ + (k : ℝ) • o.ρ) s)ᵀ) *
          (o.fundMat ψ k * o.fundMatInv ψ k)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by simp [o.fundMat_mul_inv]

/-- Shifted Gramian identity `(950)`:
`X(ψ, k) (∫_k^{k+1} G(ψ, s) G(ψ, s)ᵀ ds) X(ψ, k)ᵀ = 𝓘(ψ + k • ρ)`. -/
theorem fundMat_mul_integral_torusNoiseG_succ
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    (hF : Continuous F) (ψ : Fin m → ℝ) (k : ℕ) :
    o.fundMat ψ k * (∫ s in (k : ℝ)..((k : ℝ) + 1), o.torusNoiseG F ψ s *
        (o.torusNoiseG F ψ s)ᵀ) * (o.fundMat ψ k)ᵀ =
      o.torusNoiseGram F (ψ + (k : ℝ) • o.ρ) := by
  rw [torusNoiseGram_def]
  simpa [zero_add, add_comm (1 : ℝ)] using o.fundMat_mul_integral_torusNoiseG_add hF ψ k 0 1

end QuasiperiodicTorus

namespace NormallyHyperbolicTorus

variable {n m p : ℕ} (o : NormallyHyperbolicTorus n m)

/-- Multi-period shift identity `C(ψ, τ + k) = C_{C(·, k)}(ψ + k • ρ, τ)` (`k : ℕ`). -/
theorem torusCovEvol_add_natCast {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    (hF : Continuous F) (C₀ : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ψ : Fin m → ℝ)
    (τ : ℝ) (k : ℕ) :
    o.torusCovEvol F C₀ ψ (τ + (k : ℝ)) =
      o.torusCovEvol F (fun _ ↦ o.torusCovEvol F C₀ ψ k) (ψ + (k : ℝ) • o.ρ) τ := by
  have hg_cont : Continuous (fun s ↦ o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ) :=
    continuous_matrix_mul (o.continuous_torusNoiseG hF ψ)
      (continuous_matrix_transpose (o.continuous_torusNoiseG hF ψ))
  have hadj : (∫ s in (0 : ℝ)..(τ + k), o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ) =
      (∫ s in (0 : ℝ)..(k : ℝ), o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ) +
        ∫ s in ((0 : ℝ) + k)..(τ + k), o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ := by
    simpa only [zero_add] using (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 k) (hg_cont.intervalIntegrable k (τ + k))).symm
  have hXτk : o.fundMat ψ (τ + (k : ℝ)) = o.fundMat (ψ + (k : ℝ) • o.ρ) τ * o.fundMat ψ k := by
    rw [add_comm τ (k : ℝ), o.fundMat_natCast_add]
  have hQτk : o.proj ψ (τ + (k : ℝ)) = o.proj (ψ + (k : ℝ) • o.ρ) τ := by
    rw [add_comm τ (k : ℝ), o.proj_natCast_add]
  have hQk0 : o.projZero (ψ + (k : ℝ) • o.ρ) = o.proj ψ k := by
    simpa using (o.proj_natCast_add ψ k 0).symm
  have hQX : o.proj (ψ + (k : ℝ) • o.ρ) τ * o.fundMat (ψ + (k : ℝ) • o.ρ) τ =
      o.fundMat (ψ + (k : ℝ) • o.ρ) τ * o.proj ψ k := by
    rw [← o.fundMat_mul_projZero, hQk0]
  have hQXt : (o.fundMat (ψ + (k : ℝ) • o.ρ) τ)ᵀ * (o.proj (ψ + (k : ℝ) • o.ρ) τ)ᵀ =
      (o.proj ψ k)ᵀ * (o.fundMat (ψ + (k : ℝ) • o.ρ) τ)ᵀ := by
    rw [← Matrix.transpose_mul, hQX, Matrix.transpose_mul]
  rw [torusCovEvol_def, hXτk, hQτk, hadj, torusCovEvol_def, torusCovEvol_def, mul_add, add_mul,
    add_mul, smul_add]
  set I0k := ∫ s in (0 : ℝ)..(k : ℝ), o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ
  set Ikτ := ∫ s in ((0 : ℝ) + k)..(τ + k), o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ
  have hp1 : o.proj (ψ + (k : ℝ) • o.ρ) τ * (o.fundMat (ψ + (k : ℝ) • o.ρ) τ * o.fundMat ψ k) *
      I0k * (o.fundMat (ψ + (k : ℝ) • o.ρ) τ * o.fundMat ψ k)ᵀ *
      (o.proj (ψ + (k : ℝ) • o.ρ) τ)ᵀ =
      o.fundMat (ψ + (k : ℝ) • o.ρ) τ * (o.proj ψ k * o.fundMat ψ k * I0k * (o.fundMat ψ k)ᵀ *
        (o.proj ψ k)ᵀ) * (o.fundMat (ψ + (k : ℝ) • o.ρ) τ)ᵀ := by
    calc o.proj (ψ + (k : ℝ) • o.ρ) τ * (o.fundMat (ψ + (k : ℝ) • o.ρ) τ * o.fundMat ψ k) *
            I0k * (o.fundMat (ψ + (k : ℝ) • o.ρ) τ * o.fundMat ψ k)ᵀ *
            (o.proj (ψ + (k : ℝ) • o.ρ) τ)ᵀ
        = (o.proj (ψ + (k : ℝ) • o.ρ) τ * o.fundMat (ψ + (k : ℝ) • o.ρ) τ) * o.fundMat ψ k *
            I0k * (o.fundMat ψ k)ᵀ *
            ((o.fundMat (ψ + (k : ℝ) • o.ρ) τ)ᵀ * (o.proj (ψ + (k : ℝ) • o.ρ) τ)ᵀ) := by
          simp only [Matrix.transpose_mul, mul_assoc]
      _ = _ := by rw [hQX, hQXt]; simp only [mul_assoc]
  have hp2 : o.proj (ψ + (k : ℝ) • o.ρ) τ * (o.fundMat (ψ + (k : ℝ) • o.ρ) τ * o.fundMat ψ k) *
      Ikτ * (o.fundMat (ψ + (k : ℝ) • o.ρ) τ * o.fundMat ψ k)ᵀ *
      (o.proj (ψ + (k : ℝ) • o.ρ) τ)ᵀ =
      o.proj (ψ + (k : ℝ) • o.ρ) τ * o.fundMat (ψ + (k : ℝ) • o.ρ) τ *
        (∫ s in (0 : ℝ)..τ, o.torusNoiseG F (ψ + (k : ℝ) • o.ρ) s *
          (o.torusNoiseG F (ψ + (k : ℝ) • o.ρ) s)ᵀ) *
        (o.fundMat (ψ + (k : ℝ) • o.ρ) τ)ᵀ * (o.proj (ψ + (k : ℝ) • o.ρ) τ)ᵀ := by
    calc o.proj (ψ + (k : ℝ) • o.ρ) τ * (o.fundMat (ψ + (k : ℝ) • o.ρ) τ * o.fundMat ψ k) *
            Ikτ * (o.fundMat (ψ + (k : ℝ) • o.ρ) τ * o.fundMat ψ k)ᵀ *
            (o.proj (ψ + (k : ℝ) • o.ρ) τ)ᵀ
        = o.proj (ψ + (k : ℝ) • o.ρ) τ * o.fundMat (ψ + (k : ℝ) • o.ρ) τ *
            (o.fundMat ψ k * Ikτ * (o.fundMat ψ k)ᵀ) *
            (o.fundMat (ψ + (k : ℝ) • o.ρ) τ)ᵀ * (o.proj (ψ + (k : ℝ) • o.ρ) τ)ᵀ := by
          simp only [Matrix.transpose_mul, mul_assoc]
      _ = _ := by rw [o.fundMat_mul_integral_torusNoiseG_add hF ψ k 0 τ]
  rw [hp1, hp2]
  simp only [Matrix.transpose_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  abel

/-- Continuous-time unit-period shift identity `C(ψ, τ + 1) = C_{C(·, 1)}(ψ + ρ, τ)`. -/
theorem torusCovEvol_add_one {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    (hF : Continuous F) (C₀ : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ψ : Fin m → ℝ) (τ : ℝ) :
    o.torusCovEvol F C₀ ψ (τ + 1) =
      o.torusCovEvol F (fun _ ↦ o.torusCovEvol F C₀ ψ 1) (ψ + o.ρ) τ := by
  simpa using o.torusCovEvol_add_natCast hF C₀ ψ τ 1

/-- **Lemma 3.8 (`(938)–(939)`)**: discrete-time covariance recursion
`C(ψ, k + 1) = X(ψ + k•ρ, 1) C(ψ, k) X(ψ + k•ρ, 1)ᵀ +`
`T Q(ψ + k•ρ, 1) X(ψ + k•ρ, 1) 𝓘(ψ + k•ρ) X(ψ + k•ρ, 1)ᵀ Q(ψ + k•ρ, 1)ᵀ`. -/
theorem torusCovEvol_natCast_succ {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    (hF : Continuous F) (C₀ : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ψ : Fin m → ℝ) (k : ℕ) :
    o.torusCovEvol F C₀ ψ ((k + 1 : ℕ) : ℝ) =
      o.fundMat (ψ + (k : ℝ) • o.ρ) 1 * o.torusCovEvol F C₀ ψ k *
          (o.fundMat (ψ + (k : ℝ) • o.ρ) 1)ᵀ +
        o.T • (o.proj (ψ + (k : ℝ) • o.ρ) 1 * o.fundMat (ψ + (k : ℝ) • o.ρ) 1 *
          o.torusNoiseGram F (ψ + (k : ℝ) • o.ρ) *
          (o.fundMat (ψ + (k : ℝ) • o.ρ) 1)ᵀ * (o.proj (ψ + (k : ℝ) • o.ρ) 1)ᵀ) := by
  rw [Nat.cast_succ, add_comm (k : ℝ) 1, o.torusCovEvol_add_natCast hF C₀ ψ 1 k, torusCovEvol_def,
    ← o.torusNoiseGram_def]

end NormallyHyperbolicTorus

end Papers.arxiv_2404_13429
