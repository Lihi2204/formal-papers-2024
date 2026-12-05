module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Christine M.
   Isborn, "Nonlinear Optimal Control of Electron Dynamics within Hartree-Fock Theory",
   arXiv:2412.03672, https://arxiv.org/abs/2412.03672v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_03672.AdjointCounterexample
public import Papers.arxiv_2412_03672.ContinuousTDHF
public import Papers.arxiv_2412_03672.DipoleControl
public import Papers.arxiv_2412_03672.MolecularBenchmarks
public import Papers.arxiv_2412_03672.RealRepresentation
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2412_03672.NeuralNetworkModels
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Global Existence, Uniqueness, and Conservation for Continuous TDHF and LvN Dynamics

Global existence and uniqueness on `[0, T]` for continuous-time nonlinear Time-Dependent
Hartree-Fock (TDHF) and linear Liouville-von Neumann (LvN) matrix ODEs (`arXiv:2412.03672`),
conservation laws, optimal control objective bounds, and concrete molecular witnesses.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03672

open scoped ComplexConjugate ContDiff Matrix Matrix.Norms.Frobenius NNReal

variable {n : Type*} [Fintype n]

/-! ### Frobenius Norm Bound and Conservation -/

/-- Submultiplicative Frobenius norm estimate `‖[A, B]‖ ≤ 2 * ‖A‖ * ‖B‖`. -/
theorem norm_commutator_le (A B : Matrix n n ℂ) : ‖commutator A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [commutator_def]
  have h1 := Matrix.frobenius_norm_mul A B; have h2 := Matrix.frobenius_norm_mul B A
  linarith [norm_sub_le (A * B) (B * A)]

private def traceCLM (m : Type*) [Fintype m] : Matrix m m ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.trace, map_add' := Matrix.trace_add, map_smul' := fun r A ↦ by simp }
    (Fintype.card m) fun A ↦ (norm_sum_le _ _).trans <| by
      simpa using Finset.sum_le_sum fun (i : m) (_ : i ∈ Finset.univ) ↦
        Matrix.norm_apply_le_frobenius_norm A i i

private lemma frobenius_norm_sq_eq_re_trace (M : Matrix n n ℂ) : ‖M‖ ^ 2 = (Mᴴ * M).trace.re := by
  have h : ((‖M‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [← h, Complex.ofReal_re]

private lemma eq_at_zero_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hT : 0 ≤ T) (hf : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt f 0 t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) : f t = f 0 :=
  sub_eq_zero.mp <| norm_le_zero_iff.mp <| by
    simpa using (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 0) (fun s hs ↦ (hf s hs).hasDerivWithinAt) (fun _ _ ↦ by simp) ⟨le_rfl, hT⟩ ht

private lemma im_trace_conj_mul_hermitian_mul {A B : Matrix n n ℂ} (hA : A.IsHermitian) :
    (Bᴴ * A * B).trace.im = 0 := by
  have hz : star (Bᴴ * A * B).trace = (Bᴴ * A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  have him := (Complex.ext_iff.mp hz).2
  simp only [Complex.star_def, Complex.conj_im] at him; linarith

private lemma norm_sq_eq_of_hasDerivAt_neg_I_smul_commutator
    {A Q : ℝ → Matrix n n ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) T, (A t).IsHermitian)
    (hQ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt Q (-Complex.I • commutator (A t) (Q t)) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ‖Q t‖ ^ 2 = ‖Q 0‖ ^ 2 := by
  classical
  refine fun t ht ↦ eq_at_zero_of_hasDerivAt_zero (f := fun u ↦ ‖Q u‖ ^ 2) hT (fun s hs ↦ ?_) ht
  set Q' := -Complex.I • commutator (A s) (Q s)
  have htr : HasDerivAt (fun u ↦ ((Q u)ᴴ * Q u).trace.re)
      (Q'ᴴ * Q s + (Q s)ᴴ * Q').trace.re s :=
    (Complex.reCLM.comp (traceCLM n)).hasFDerivAt.comp_hasDerivAt s ((hQ s hs).star.mul (hQ s hs))
  have hconj : (Q'ᴴ * Q s).trace.re = ((Q s)ᴴ * Q').trace.re := by
    simpa using congrArg Complex.re (show (Q'ᴴ * Q s).trace = star ((Q s)ᴴ * Q').trace by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose])
  have him1 : ((Q s)ᴴ * A s * Q s).trace.im = 0 := im_trace_conj_mul_hermitian_mul (hA s hs)
  have him2 : ((Q s)ᴴ * Q s * A s).trace.im = 0 := by
    rw [show ((Q s)ᴴ * Q s * A s).trace = (((Q s)ᴴ)ᴴ * A s * (Q s)ᴴ).trace by
      rw [Matrix.trace_mul_comm ((Q s)ᴴ * Q s) (A s), ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (A s * (Q s)ᴴ) (Q s), ← Matrix.mul_assoc]
      nth_rw 1 [← Matrix.conjTranspose_conjTranspose (Q s)]]
    exact im_trace_conj_mul_hermitian_mul (hA s hs)
  have hterm : ((Q s)ᴴ * Q').trace.re = 0 := by
    rw [show (Q s)ᴴ * Q' = -Complex.I • ((Q s)ᴴ * A s * Q s - (Q s)ᴴ * Q s * A s) by
      simp only [Q', commutator_def, mul_smul_comm, mul_sub, Matrix.mul_assoc]]
    rw [Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]; simp [him1, him2]
  rw [show (Q'ᴴ * Q s + (Q s)ᴴ * Q').trace.re = 0 by
    rw [Matrix.trace_add, Complex.add_re, hconj, hterm, add_zero]] at htr
  simpa only [frobenius_norm_sq_eq_re_trace] using htr

/-- Squared Frobenius norm is conserved along any continuous-time TDHF trajectory with Hermitian
Hamiltonian. -/
theorem continuousTDHF_norm_sq_eq {H : Matrix n n ℂ → ℝ → Matrix n n ℂ}
    {P : ℝ → Matrix n n ℂ} {T : ℝ} (hT : 0 ≤ T) (hsol : IsContinuousTDHFSolution H P T)
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) T, (H (P t) t).IsHermitian) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ‖P t‖ ^ 2 = ‖P 0‖ ^ 2 :=
  norm_sq_eq_of_hasDerivAt_neg_I_smul_commutator hT hH hsol

/-- Frobenius norm is conserved along any continuous-time TDHF trajectory with Hermitian
Hamiltonian. -/
theorem continuousTDHF_norm_eq {H : Matrix n n ℂ → ℝ → Matrix n n ℂ}
    {P : ℝ → Matrix n n ℂ} {T : ℝ} (hT : 0 ≤ T) (hsol : IsContinuousTDHFSolution H P T)
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) T, (H (P t) t).IsHermitian) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ‖P t‖ = ‖P 0‖ :=
  fun t ht ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (continuousTDHF_norm_sq_eq hT hsol hH t ht)

/-! ### Nonlinear TDHF Global Existence and Uniqueness -/

private lemma commutator_smul_right_real (c : ℝ) (A B : Matrix n n ℂ) :
    commutator A (c • B) = commutator (c • A) B := by
  rw [commutator_def, commutator_def, ← Complex.coe_smul c A, ← Complex.coe_smul c B,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]

omit [Fintype n] in
private lemma isHermitian_real_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).IsHermitian := by
  rw [← Complex.coe_smul]; exact hA.smul (Complex.conj_ofReal c)

private lemma exists_norm_bound_on_ball_Icc {H : Matrix n n ℂ → ℝ → Matrix n n ℂ} {r T : ℝ}
    (hH_cont : ContinuousOn (Function.uncurry H)
      (Metric.closedBall (0 : Matrix n n ℂ) r ×ˢ Set.Icc (0 : ℝ) T)) :
    ∃ M : ℝ≥0, ∀ Q ∈ Metric.closedBall (0 : Matrix n n ℂ) r,
      ∀ t ∈ Set.Icc (0 : ℝ) T, ‖H Q t‖ ≤ M := by
  have : FiniteDimensional ℝ (Matrix n n ℂ) :=
    inferInstanceAs (FiniteDimensional ℝ (n → n → ℂ))
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall (0 : Matrix n n ℂ) r).prod
    isCompact_Icc).exists_bound_of_continuousOn hH_cont
  exact ⟨⟨max M₀ 0, le_max_right _ _⟩,
    fun Q hQ t ht ↦ (hM₀ (Q, t) ⟨hQ, ht⟩).trans (le_max_left _ _)⟩

private lemma norm_commutator_sub_le (A₁ A₂ B₁ B₂ : Matrix n n ℂ) :
    ‖commutator A₁ B₁ - commutator A₂ B₂‖ ≤
      ‖A₁ - A₂‖ * ‖B₁‖ + ‖A₂‖ * ‖B₁ - B₂‖ + (‖B₁ - B₂‖ * ‖A₁‖ + ‖B₂‖ * ‖A₁ - A₂‖) := by
  rw [show commutator A₁ B₁ - commutator A₂ B₂ =
    (A₁ - A₂) * B₁ + A₂ * (B₁ - B₂) - ((B₁ - B₂) * A₁ + B₂ * (A₁ - A₂)) by
    simp only [commutator_def]; noncomm_ring]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul _ _)
      (Matrix.frobenius_norm_mul _ _)))
    ((norm_add_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul _ _)
      (Matrix.frobenius_norm_mul _ _))))

private lemma lipschitzWith_tdhfTruncatedField
    {H : Matrix n n ℂ → ℝ → Matrix n n ℂ} (P0 : Matrix n n ℂ) {T : ℝ} (hT : 0 ≤ T) {L M : ℝ≥0}
    (hH_lip : ∀ t ∈ Set.Icc (0 : ℝ) T,
      LipschitzOnWith L (fun Q ↦ H Q t) (Metric.closedBall (0 : Matrix n n ℂ) ‖P0‖))
    (hH_bound : ∀ Q ∈ Metric.closedBall (0 : Matrix n n ℂ) ‖P0‖,
      ∀ t ∈ Set.Icc (0 : ℝ) T, ‖H Q t‖ ≤ M) :
    ∀ t : ℝ, LipschitzWith (4 * (L * ‖P0‖₊ + M))
      (fun Q ↦ -Complex.I • commutator
        (H (TauCeti.radialRetraction ‖P0‖ Q) (Set.projIcc (0 : ℝ) T hT t : ℝ))
        (TauCeti.radialRetraction ‖P0‖ Q)) := by
  intro t; refine LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_
  set r : ℝ := ‖P0‖; set τ : ℝ := (Set.projIcc (0 : ℝ) T hT t : ℝ)
  set B₁ := TauCeti.radialRetraction r Q₁; set B₂ := TauCeti.radialRetraction r Q₂
  have hτ : τ ∈ Set.Icc (0 : ℝ) T := (Set.projIcc (0 : ℝ) T hT t).2
  have hB₁ : B₁ ∈ Metric.closedBall 0 r :=
    TauCeti.radialRetraction_mem_closedBall (norm_nonneg P0) Q₁
  have hB₂ : B₂ ∈ Metric.closedBall 0 r :=
    TauCeti.radialRetraction_mem_closedBall (norm_nonneg P0) Q₂
  have hB₁n : ‖B₁‖ ≤ ‖P0‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hB₁
  have hB₂n : ‖B₂‖ ≤ ‖P0‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hB₂
  have hBd : ‖B₁ - B₂‖ ≤ 2 * dist Q₁ Q₂ := by simpa [B₁, B₂, dist_eq_norm] using
    (TauCeti.lipschitzWith_radialRetraction (E := Matrix n n ℂ) (norm_nonneg P0)).dist_le_mul Q₁ Q₂
  have hAd : ‖H B₁ τ - H B₂ τ‖ ≤ L * (2 * dist Q₁ Q₂) := by
    have hL := (hH_lip τ hτ).dist_le_mul B₁ hB₁ B₂ hB₂
    rw [dist_eq_norm, dist_eq_norm] at hL; exact hL.trans (mul_le_mul_of_nonneg_left hBd L.2)
  have ht1 := mul_le_mul hAd hB₁n (norm_nonneg _) (by positivity)
  have ht2 := mul_le_mul (hH_bound B₂ hB₂ τ hτ) hBd (norm_nonneg _) M.2
  have ht3 := mul_le_mul hBd (hH_bound B₁ hB₁ τ hτ) (norm_nonneg _) (by positivity)
  have ht4 := mul_le_mul hB₂n hAd (norm_nonneg _) (by positivity)
  rw [dist_eq_norm, ← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hcs := norm_commutator_sub_le (H B₁ τ) (H B₂ τ) B₁ B₂; push_cast; linarith

private lemma nonautonomousFlow_Icc_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℝ → E → E} (hv_cont : Continuous (Function.uncurry v)) {K : ℝ≥0}
    (hv_lip : ∀ t : ℝ, LipschitzWith K (v t)) (hv_bound : ∃ C : ℝ, ∀ t : ℝ, ‖v t 0‖ ≤ C)
    (P0 : E) (T : ℝ) :
    let P : ℝ → E := fun t ↦ ODE.nonautonomousFlow v hv_cont hv_lip hv_bound 0 t P0
    P 0 = P0 ∧ (∀ t : ℝ, HasDerivAt P (v t (P t)) t) ∧
      ∀ Q : ℝ → E, Q 0 = P0 → (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt Q (v t (Q t)) t) →
        ∀ t ∈ Set.Icc (0 : ℝ) T, Q t = P t := by
  intro P
  exact ⟨ODE.nonautonomousFlow_self v hv_cont hv_lip hv_bound 0 P0,
    fun t ↦ ODE.hasDerivAt_nonautonomousFlow v hv_cont hv_lip hv_bound 0 t P0,
    fun Q hQ0 hQ ↦ ODE_solution_unique hv_lip
      (fun t ht ↦ (hQ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hQ t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (ODE.continuous_nonautonomousFlow_right v hv_cont hv_lip hv_bound 0 P0).continuousOn
      (fun t _ ↦ (ODE.hasDerivAt_nonautonomousFlow
        v hv_cont hv_lip hv_bound 0 t P0).hasDerivWithinAt)
      (hQ0.trans (ODE.nonautonomousFlow_self v hv_cont hv_lip hv_bound 0 P0).symm)⟩

/-- Global existence and uniqueness on `[0, T]` for continuous-time nonlinear TDHF. -/
theorem exists_unique_continuousTDHF
    {H : Matrix n n ℂ → ℝ → Matrix n n ℂ} {P0 : Matrix n n ℂ} {T : ℝ} (hT : 0 ≤ T) {L : ℝ≥0}
    (hH_cont : ContinuousOn (Function.uncurry H)
      (Metric.closedBall (0 : Matrix n n ℂ) ‖P0‖ ×ˢ Set.Icc (0 : ℝ) T))
    (hH_lip : ∀ t ∈ Set.Icc (0 : ℝ) T,
      LipschitzOnWith L (fun Q ↦ H Q t) (Metric.closedBall (0 : Matrix n n ℂ) ‖P0‖))
    (hH_herm : ∀ Q ∈ Metric.closedBall (0 : Matrix n n ℂ) ‖P0‖,
      ∀ t ∈ Set.Icc (0 : ℝ) T, (H Q t).IsHermitian) :
    ∃ P : ℝ → Matrix n n ℂ, P 0 = P0 ∧ IsContinuousTDHFSolution H P T ∧
      ∀ Q : ℝ → Matrix n n ℂ, Q 0 = P0 → IsContinuousTDHFSolution H Q T →
        (∀ t ∈ Set.Icc (0 : ℝ) T, (H (Q t) t).IsHermitian) →
        ∀ t ∈ Set.Icc (0 : ℝ) T, Q t = P t := by
  let _ := Classical.decEq n
  have : FiniteDimensional ℝ (Matrix n n ℂ) := inferInstanceAs (FiniteDimensional ℝ (n → n → ℂ))
  set r : ℝ := ‖P0‖; let τ : ℝ → ℝ := fun t ↦ (Set.projIcc (0 : ℝ) T hT t : ℝ)
  let π : Matrix n n ℂ → Matrix n n ℂ := TauCeti.radialRetraction r
  let v : ℝ → Matrix n n ℂ → Matrix n n ℂ :=
    fun t Q ↦ -Complex.I • commutator (H (π Q) (τ t)) (π Q)
  have hπ_cont : Continuous π :=
    Continuous.radialRetraction continuous_const (fun _ ↦ norm_nonneg P0) continuous_id
  have hv_cont : Continuous (Function.uncurry v) := by
    have hg : Continuous (fun p : ℝ × Matrix n n ℂ ↦ (π p.2, τ p.1)) :=
      (hπ_cont.comp continuous_snd).prodMk
        ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst)
    have hH_comp := hH_cont.comp_continuous hg fun p ↦
      ⟨TauCeti.radialRetraction_mem_closedBall (norm_nonneg P0) p.2,
        (Set.projIcc (0 : ℝ) T hT p.1).2⟩
    exact Continuous.const_smul ((hH_comp.mul (hπ_cont.comp continuous_snd)).sub
      ((hπ_cont.comp continuous_snd).mul hH_comp)) (-Complex.I)
  obtain ⟨M, hM⟩ := exists_norm_bound_on_ball_Icc hH_cont
  have hv_lip := lipschitzWith_tdhfTruncatedField P0 hT hH_lip hM
  have hv_bound : ∃ C : ℝ, ∀ t : ℝ, ‖v t 0‖ ≤ C := ⟨0, fun t ↦ by
    have hπ0 : π 0 = 0 := TauCeti.radialRetraction_of_norm_eq_zero (norm_zero (E := Matrix n n ℂ))
    simp [v, hπ0, commutator_def]⟩
  obtain ⟨hP0, hP_deriv, hflow_uniq⟩ := nonautonomousFlow_Icc_spec hv_cont hv_lip hv_bound P0 T
  set P : ℝ → Matrix n n ℂ := fun t ↦ ODE.nonautonomousFlow v hv_cont hv_lip hv_bound 0 t P0
  have hv_on : ∀ X : Matrix n n ℂ, ‖X‖ = r → ∀ t ∈ Set.Icc (0 : ℝ) T,
      v t X = -Complex.I • commutator (H X t) X := fun X hX t ht ↦ by
    have hτt : τ t = t := congrArg Subtype.val (Set.projIcc_of_mem hT ht)
    have hπX : π X = X := TauCeti.radialRetraction_of_norm_le hX.le; simp only [v, hτt, hπX]
  have hP_norm : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖P t‖ = r := fun t ht ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg P0)).mp <|
      (norm_sq_eq_of_hasDerivAt_neg_I_smul_commutator hT
        (fun s hs ↦ isHermitian_real_smul (hH_herm (π (P s))
          (TauCeti.radialRetraction_mem_closedBall (norm_nonneg P0) (P s)) s hs) _)
        (fun s hs ↦ (by
          have hτs : τ s = s := congrArg Subtype.val (Set.projIcc_of_mem hT hs)
          dsimp only [v, π]; rw [hτs, TauCeti.radialRetraction_def r (P s),
            commutator_smul_right_real] :
          v s (P s) = -Complex.I •
            commutator (min 1 (r / ‖P s‖) • H (π (P s)) s) (P s)) ▸ hP_deriv s)
        t ht).trans (by rw [hP0])
  refine ⟨P, hP0, fun t ht ↦ (hv_on (P t) (hP_norm t ht) t ht) ▸ hP_deriv t,
    fun Q hQ0 hQ_sol hQ_herm ↦ hflow_uniq Q hQ0 fun t ht ↦
      (hv_on (Q t) (by simpa [r, hQ0] using continuousTDHF_norm_eq hT hQ_sol hQ_herm t ht) t ht) ▸
        hQ_sol t ht⟩

/-- Global existence and uniqueness on `[0, T]` for continuous-time nonlinear TDHF when
`H Q t` is Hermitian for all `Q` and `t ∈ [0, T]`. -/
theorem exists_unique_continuousTDHF_of_isHermitian
    {H : Matrix n n ℂ → ℝ → Matrix n n ℂ} {P0 : Matrix n n ℂ} {T : ℝ} (hT : 0 ≤ T) {L : ℝ≥0}
    (hH_cont : ContinuousOn (Function.uncurry H)
      (Metric.closedBall (0 : Matrix n n ℂ) ‖P0‖ ×ˢ Set.Icc (0 : ℝ) T))
    (hH_lip : ∀ t ∈ Set.Icc (0 : ℝ) T,
      LipschitzOnWith L (fun Q ↦ H Q t) (Metric.closedBall (0 : Matrix n n ℂ) ‖P0‖))
    (hH_herm : ∀ Q, ∀ t ∈ Set.Icc (0 : ℝ) T, (H Q t).IsHermitian) :
    ∃ P : ℝ → Matrix n n ℂ, P 0 = P0 ∧ IsContinuousTDHFSolution H P T ∧
      ∀ Q, Q 0 = P0 → IsContinuousTDHFSolution H Q T → ∀ t ∈ Set.Icc (0 : ℝ) T, Q t = P t := by
  obtain ⟨P, hP0, hP_sol, huniq⟩ :=
    exists_unique_continuousTDHF hT hH_cont hH_lip (fun Q _ t ht ↦ hH_herm Q t ht)
  exact ⟨P, hP0, hP_sol, fun Q hQ0 hQ_sol ↦ huniq Q hQ0 hQ_sol (fun t ht ↦ hH_herm (Q t) t ht)⟩

/-- Global existence and uniqueness on `[0, T]` for autonomous `C¹` Hermitian TDHF
Hamiltonians. -/
theorem exists_unique_continuousTDHF_of_contDiff
    {H : Matrix n n ℂ → Matrix n n ℂ} {P0 : Matrix n n ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hH_diff : ContDiff ℝ 1 H) (hH_herm : ∀ Q, (H Q).IsHermitian) :
    ∃ P : ℝ → Matrix n n ℂ, P 0 = P0 ∧ IsContinuousTDHFSolution (fun Q _ ↦ H Q) P T ∧
      ∀ Q, Q 0 = P0 → IsContinuousTDHFSolution (fun Q _ ↦ H Q) Q T →
        ∀ t ∈ Set.Icc (0 : ℝ) T, Q t = P t := by
  have : FiniteDimensional ℝ (Matrix n n ℂ) := inferInstanceAs (FiniteDimensional ℝ (n → n → ℂ))
  obtain ⟨L, hL⟩ := hH_diff.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 ‖P0‖) (isCompact_closedBall 0 ‖P0‖)
  exact exists_unique_continuousTDHF_of_isHermitian hT
    (hH_diff.continuous.comp (continuous_fst (Y := ℝ))).continuousOn (fun _ _ ↦ hL) fun Q _ _ ↦
      hH_herm Q

/-! ### Linear Liouville-von Neumann Global Existence and Uniqueness -/

/-- Global existence and uniqueness on `[0, T]` for the linear Liouville-von Neumann equation
for any time-continuous Hamiltonian `H`. -/
theorem exists_unique_continuousLvN
    {H : ℝ → Matrix n n ℂ} {P0 : Matrix n n ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) T)) :
    ∃ P : ℝ → Matrix n n ℂ, P 0 = P0 ∧ IsContinuousLvNSolution H P T ∧
      ∀ Q, Q 0 = P0 → IsContinuousLvNSolution H Q T → ∀ t ∈ Set.Icc (0 : ℝ) T, Q t = P t := by
  let _ := Classical.decEq n
  have : FiniteDimensional ℝ (Matrix n n ℂ) := inferInstanceAs (FiniteDimensional ℝ (n → n → ℂ))
  let τ : ℝ → ℝ := fun t ↦ (Set.projIcc (0 : ℝ) T hT t : ℝ)
  let v : ℝ → Matrix n n ℂ → Matrix n n ℂ := fun t Q ↦ -Complex.I • commutator (H (τ t)) Q
  have hH_comp : Continuous (fun t ↦ H (τ t)) := hH_cont.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun t ↦ (Set.projIcc (0 : ℝ) T hT t).2)
  have hv_cont : Continuous (Function.uncurry v) := Continuous.const_smul
    (((hH_comp.comp continuous_fst).mul continuous_snd).sub
      (continuous_snd.mul (hH_comp.comp continuous_fst))) (-Complex.I)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hH_cont
  let M : ℝ≥0 := ⟨max M₀ 0, le_max_right _ _⟩
  have hv_lip : ∀ t : ℝ, LipschitzWith (2 * M) (v t) := fun t ↦
    LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ by
      have hdiff : v t Q₁ - v t Q₂ = -Complex.I • commutator (H (τ t)) (Q₁ - Q₂) := by
        simp only [v, commutator_def, ← smul_sub]; congr 1; noncomm_ring
      rw [dist_eq_norm, hdiff, norm_smul, norm_neg, Complex.norm_I, one_mul]
      have hMt : ‖H (τ t)‖ ≤ M := (hM₀ (τ t) (Set.projIcc (0 : ℝ) T hT t).2).trans (le_max_left _ _)
      have hcomm := norm_commutator_le (H (τ t)) (Q₁ - Q₂)
      rw [← dist_eq_norm] at hcomm; push_cast; nlinarith [dist_nonneg (x := Q₁) (y := Q₂)]
  have hv_bound : ∃ C : ℝ, ∀ t : ℝ, ‖v t 0‖ ≤ C := ⟨0, fun t ↦ by simp [v, commutator_def]⟩
  obtain ⟨hP0, hP_deriv, hflow_uniq⟩ := nonautonomousFlow_Icc_spec hv_cont hv_lip hv_bound P0 T
  have hv_on : ∀ Q t, t ∈ Set.Icc (0 : ℝ) T → v t Q = -Complex.I • commutator (H t) Q :=
    fun Q t ht ↦ by
      have hτt : τ t = t := congrArg Subtype.val (Set.projIcc_of_mem hT ht); simp only [v, hτt]
  exact ⟨_, hP0, fun t ht ↦ hv_on _ t ht ▸ hP_deriv t,
    fun Q hQ0 hQ_sol ↦ hflow_uniq Q hQ0 fun t ht ↦ hv_on (Q t) t ht ▸ hQ_sol t ht⟩

private lemma conservation_laws_of_isContinuousTDHFSolution
    {H : Matrix n n ℂ → ℝ → Matrix n n ℂ} {P : ℝ → Matrix n n ℂ} {P0 PT : Matrix n n ℂ} {T : ℝ}
    (Ne : ℕ) (hT : 0 ≤ T) (hP0 : P 0 = P0) (hP_sol : IsContinuousTDHFSolution H P T)
    (hH_herm : ∀ t ∈ Set.Icc (0 : ℝ) T, (H (P t) t).IsHermitian) (hP0_herm : P0.IsHermitian)
    (hP0_idem : P0 * P0 = P0) (hP0_tr : P0.trace.re = (Ne : ℝ) / 2)
    (hPT_herm : PT.IsHermitian) (hPT_idem : PT * PT = PT) :
    (∀ t ∈ Set.Icc 0 T, (P t).trace = P0.trace) ∧ (∀ t ∈ Set.Icc 0 T, (P t).IsHermitian) ∧
      (∀ t ∈ Set.Icc 0 T, P t * P t = P t) ∧ (∀ t ∈ Set.Icc 0 T, ‖P t‖ = ‖P0‖) ∧
      (0 ≤ fidelity (P T) PT ∧ fidelity (P T) PT ≤ (Ne : ℝ) / 2) :=
  ⟨fun t ht ↦ by simpa [hP0] using continuousTDHF_trace_eq hT hP_sol t ht,
   continuousTDHF_isHermitian hT hP_sol hH_herm (hP0 ▸ hP0_herm),
   continuousTDHF_idempotent hT hP_sol hH_herm (hP0 ▸ hP0_idem),
   fun t ht ↦ by simpa [hP0] using continuousTDHF_norm_eq hT hP_sol hH_herm t ht,
   continuousTDHF_fidelity_bounds Ne hT hP_sol hH_herm
     (hP0 ▸ hP0_herm) (hP0 ▸ hP0_idem) (by simpa [hP0] using hP0_tr) hPT_herm hPT_idem⟩

/-- Global existence, uniqueness, and conservation laws on `[0, T]` for the linear
Liouville-von Neumann equation. -/
theorem exists_unique_continuousLvN_conservation
    {H : ℝ → Matrix n n ℂ} {P0 PT : Matrix n n ℂ} {T : ℝ} (Ne : ℕ) (hT : 0 ≤ T)
    (hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) T))
    (hH_herm : ∀ t ∈ Set.Icc (0 : ℝ) T, (H t).IsHermitian) (hP0_herm : P0.IsHermitian)
    (hP0_idem : P0 * P0 = P0) (hP0_tr : P0.trace.re = (Ne : ℝ) / 2)
    (hPT_herm : PT.IsHermitian) (hPT_idem : PT * PT = PT) :
    ∃ P : ℝ → Matrix n n ℂ, P 0 = P0 ∧ IsContinuousLvNSolution H P T ∧
      (∀ t ∈ Set.Icc 0 T, (P t).trace = P0.trace) ∧ (∀ t ∈ Set.Icc 0 T, (P t).IsHermitian) ∧
      (∀ t ∈ Set.Icc 0 T, P t * P t = P t) ∧ (∀ t ∈ Set.Icc 0 T, ‖P t‖ = ‖P0‖) ∧
      (0 ≤ fidelity (P T) PT ∧ fidelity (P T) PT ≤ (Ne : ℝ) / 2) ∧
      ∀ Q, Q 0 = P0 → IsContinuousLvNSolution H Q T → ∀ t ∈ Set.Icc 0 T, Q t = P t := by
  obtain ⟨P, hP0, hP_sol, huniq⟩ := exists_unique_continuousLvN hT hH_cont
  obtain ⟨h1, h2, h3, h4, h5⟩ := conservation_laws_of_isContinuousTDHFSolution Ne hT hP0 hP_sol
    hH_herm hP0_herm hP0_idem hP0_tr hPT_herm hPT_idem
  exact ⟨P, hP0, hP_sol, h1, h2, h3, h4, h5, huniq⟩

/-! ### Unconditional Conservation and Continuous Optimal Control Bounds -/

/-- Global existence, uniqueness, and unconditional conservation of trace, Hermiticity,
idempotency, Frobenius norm, and `[0, Ne / 2]` fidelity bounds for continuous-time TDHF. -/
theorem exists_unique_continuousTDHF_conservation
    {H : Matrix n n ℂ → ℝ → Matrix n n ℂ} {P0 PT : Matrix n n ℂ} {T : ℝ} (Ne : ℕ) (hT : 0 ≤ T)
    {L : ℝ≥0} (hH_cont : ContinuousOn (Function.uncurry H)
      (Metric.closedBall (0 : Matrix n n ℂ) ‖P0‖ ×ˢ Set.Icc (0 : ℝ) T))
    (hH_lip : ∀ t ∈ Set.Icc (0 : ℝ) T,
      LipschitzOnWith L (fun Q ↦ H Q t) (Metric.closedBall (0 : Matrix n n ℂ) ‖P0‖))
    (hH_herm : ∀ Q, ∀ t ∈ Set.Icc (0 : ℝ) T, (H Q t).IsHermitian) (hP0_herm : P0.IsHermitian)
    (hP0_idem : P0 * P0 = P0) (hP0_tr : P0.trace.re = (Ne : ℝ) / 2)
    (hPT_herm : PT.IsHermitian) (hPT_idem : PT * PT = PT) :
    ∃ P : ℝ → Matrix n n ℂ, P 0 = P0 ∧ IsContinuousTDHFSolution H P T ∧
      (∀ t ∈ Set.Icc 0 T, (P t).trace = P0.trace) ∧ (∀ t ∈ Set.Icc 0 T, (P t).IsHermitian) ∧
      (∀ t ∈ Set.Icc 0 T, P t * P t = P t) ∧ (∀ t ∈ Set.Icc 0 T, ‖P t‖ = ‖P0‖) ∧
      (0 ≤ fidelity (P T) PT ∧ fidelity (P T) PT ≤ (Ne : ℝ) / 2) ∧
      ∀ Q, Q 0 = P0 → IsContinuousTDHFSolution H Q T → ∀ t ∈ Set.Icc 0 T, Q t = P t := by
  obtain ⟨P, hP0, hP_sol, huniq⟩ :=
    exists_unique_continuousTDHF_of_isHermitian hT hH_cont hH_lip hH_herm
  obtain ⟨h1, h2, h3, h4, h5⟩ := conservation_laws_of_isContinuousTDHFSolution Ne hT hP0 hP_sol
    (fun t ht ↦ hH_herm (P t) t ht) hP0_herm hP0_idem hP0_tr hPT_herm hPT_idem
  exact ⟨P, hP0, hP_sol, h1, h2, h3, h4, h5, huniq⟩

/-- Unconditional global well-posedness, conservation laws, running control integrability, and
lower bound `-(ρ / 2) * (Ne / 2)^2 ≤ continuousObjective Vext P PT T ρ` for `C¹` Hermitian
Hamiltonians `H0 + Vext`. -/
theorem exists_unique_continuousTDHF_control_objective_bound
    {H0 Vext : Matrix n n ℂ → Matrix n n ℂ} {P0 PT : Matrix n n ℂ} {T ρ : ℝ}
    (Ne : ℕ) (hT : 0 ≤ T) (hρ : 0 ≤ ρ) (hH0_diff : ContDiff ℝ 1 H0)
    (hH0_herm : ∀ Q, (H0 Q).IsHermitian) (hVext_diff : ContDiff ℝ 1 Vext)
    (hVext_herm : ∀ Q, (Vext Q).IsHermitian) (hP0_herm : P0.IsHermitian)
    (hP0_idem : P0 * P0 = P0) (hP0_tr : P0.trace.re = (Ne : ℝ) / 2)
    (hPT_herm : PT.IsHermitian) (hPT_idem : PT * PT = PT) :
    ∃ P : ℝ → Matrix n n ℂ, P 0 = P0 ∧ IsContinuousTDHFSolution (fun Q _ ↦ H0 Q + Vext Q) P T ∧
      (∀ t ∈ Set.Icc 0 T, (P t).trace = P0.trace) ∧ (∀ t ∈ Set.Icc 0 T, (P t).IsHermitian) ∧
      (∀ t ∈ Set.Icc 0 T, P t * P t = P t) ∧ (∀ t ∈ Set.Icc 0 T, ‖P t‖ = ‖P0‖) ∧
      IntervalIntegrable (fun t ↦ ‖Vext (P t)‖ ^ 2) MeasureTheory.volume 0 T ∧
      (0 ≤ fidelity (P T) PT ∧ fidelity (P T) PT ≤ (Ne : ℝ) / 2) ∧
      -(ρ / 2) * ((Ne : ℝ) / 2) ^ 2 ≤ continuousObjective Vext P PT T ρ ∧
      ∀ Q, Q 0 = P0 → IsContinuousTDHFSolution (fun Q _ ↦ H0 Q + Vext Q) Q T →
        ∀ t ∈ Set.Icc 0 T, Q t = P t := by
  have : FiniteDimensional ℝ (Matrix n n ℂ) := inferInstanceAs (FiniteDimensional ℝ (n → n → ℂ))
  have hsum_diff : ContDiff ℝ 1 (fun Q ↦ H0 Q + Vext Q) := hH0_diff.add hVext_diff
  obtain ⟨L, hL⟩ := hsum_diff.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 ‖P0‖) (isCompact_closedBall 0 ‖P0‖)
  obtain ⟨P, hP0, hP_sol, hP_tr, hP_herm, hP_idem, hP_norm, hP_fid, huniq⟩ :=
    exists_unique_continuousTDHF_conservation (H := fun Q _ ↦ H0 Q + Vext Q) Ne hT
      (hsum_diff.continuous.comp (continuous_fst (Y := ℝ))).continuousOn (fun _ _ ↦ hL)
      (fun Q _ _ ↦ (hH0_herm Q).add (hVext_herm Q)) hP0_herm hP0_idem hP0_tr hPT_herm hPT_idem
  have hint : IntervalIntegrable (fun t ↦ ‖Vext (P t)‖ ^ 2) MeasureTheory.volume 0 T :=
    (((hVext_diff.continuous.comp_continuousOn
      (fun t ht ↦ (hP_sol t ht).continuousAt.continuousWithinAt)).norm).pow
      2).intervalIntegrable_of_Icc hT
  exact ⟨P, hP0, hP_sol, hP_tr, hP_herm, hP_idem, hP_norm, hint, hP_fid,
    continuousObjective_ge_neg_bound Ne hT hρ hint (hP_herm T ⟨hT, le_rfl⟩)
      (hP_idem T ⟨hT, le_rfl⟩) (by rw [hP_tr T ⟨hT, le_rfl⟩, hP0_tr]) hPT_herm hPT_idem, huniq⟩

private def unvecCLM (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] EuclideanSpace ℝ (Fin (N * N)) :=
  let L : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin (N * N)) :=
    { toFun := unvecEuclidean
      map_add' := fun P Q ↦ by ext m; simp [unvecEuclidean_apply, unvecMatrix_add]
      map_smul' := fun c P ↦ by
        ext m; rw [unvecEuclidean_apply, ← Complex.coe_smul c P, unvecMatrix_smul_real]
        simp [unvecEuclidean_apply] }
  { toLinearMap := L, cont := by
      have : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) ℂ) :=
        inferInstanceAs (FiniteDimensional ℝ (Fin N → Fin N → ℂ))
      exact LinearMap.continuous_of_finiteDimensional L }

private lemma contDiff_externalPotential {N M : ℕ} (model : DipoleControlModel N M)
    (θ : EuclideanSpace ℝ (Fin M)) (hctrl : ContDiff ℝ 1 (fun p ↦ model.control p θ)) :
    ContDiff ℝ 1 (fun Q ↦ externalPotential model Q θ) := by
  have hle : (1 : WithTop ℕ∞) ≤ ∞ := by decide
  have hcomp := hctrl.comp ((unvecCLM N).contDiff.of_le hle)
  rw [show (fun Q ↦ externalPotential model Q θ) = fun Q ↦ ∑ j ∈ model.active,
    Complex.ofRealCLM (model.control (unvecEuclidean Q) θ j) •
      (model.dipole j : Matrix (Fin N) (Fin N) ℂ) by
    ext Q; simp only [externalPotential_def, Complex.ofRealCLM_apply]]
  exact ContDiff.sum fun j _ ↦ ((Complex.ofRealCLM.contDiff.of_le hle).comp
    ((contDiff_apply ℝ _ j).comp hcomp)).smul contDiff_const

/-- Global existence, uniqueness, conservation laws, and continuous optimal control lower bound
specialized to any dipole feedback control model `externalPotential model · θ`. -/
theorem exists_unique_continuousTDHF_dipoleControl
    {N M : ℕ} {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    {model : DipoleControlModel N M} {θ : EuclideanSpace ℝ (Fin M)}
    {P0 PT : Matrix (Fin N) (Fin N) ℂ} {T ρ : ℝ} (Ne : ℕ) (hT : 0 ≤ T) (hρ : 0 ≤ ρ)
    (hH0_diff : ContDiff ℝ 1 H0) (hH0_herm : ∀ Q, (H0 Q).IsHermitian)
    (hctrl_diff : ContDiff ℝ 1 (fun p ↦ model.control p θ)) (hP0_herm : P0.IsHermitian)
    (hP0_idem : P0 * P0 = P0) (hP0_tr : P0.trace.re = (Ne : ℝ) / 2)
    (hPT_herm : PT.IsHermitian) (hPT_idem : PT * PT = PT) :
    ∃ P : ℝ → Matrix (Fin N) (Fin N) ℂ,
      P 0 = P0 ∧ IsContinuousTDHFSolution (fun Q _ ↦ H0 Q + externalPotential model Q θ) P T ∧
      (∀ t ∈ Set.Icc 0 T, (P t).trace = P0.trace) ∧ (∀ t ∈ Set.Icc 0 T, (P t).IsHermitian) ∧
      (∀ t ∈ Set.Icc 0 T, P t * P t = P t) ∧ (∀ t ∈ Set.Icc 0 T, ‖P t‖ = ‖P0‖) ∧
      IntervalIntegrable (fun t ↦ ‖externalPotential model (P t) θ‖ ^ 2) MeasureTheory.volume 0 T ∧
      (0 ≤ fidelity (P T) PT ∧ fidelity (P T) PT ≤ (Ne : ℝ) / 2) ∧ -(ρ / 2) * ((Ne : ℝ) / 2) ^ 2 ≤
        continuousObjective (fun Q ↦ externalPotential model Q θ) P PT T ρ ∧
      ∀ Q, Q 0 = P0 → IsContinuousTDHFSolution (fun Q _ ↦ H0 Q + externalPotential model Q θ) Q T →
        ∀ t ∈ Set.Icc 0 T, Q t = P t :=
  exists_unique_continuousTDHF_control_objective_bound Ne hT hρ hH0_diff hH0_herm
    (contDiff_externalPotential model θ hctrl_diff)
    (fun Q ↦ isHermitian_externalPotential model Q θ) hP0_herm hP0_idem hP0_tr hPT_herm hPT_idem

/-! ### Concrete Analytic Transfer and Molecular Benchmark Witnesses -/

/-- Exact analytic solution `P(t) = exp(-i t σ_x) diag(0, 1) exp(i t σ_x)` of the continuous
Liouville-von Neumann equation with Pauli-`X` Hamiltonian `hermitianBasisMatrix 2 1`. -/
def pauliXLvNSolution (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![((Real.sin t ^ 2 : ℝ) : ℂ), -Complex.I * ((Real.sin t * Real.cos t : ℝ) : ℂ)],
    ![Complex.I * ((Real.sin t * Real.cos t : ℝ) : ℂ), ((Real.cos t ^ 2 : ℝ) : ℂ)]]

/-- Unfolding lemma for `pauliXLvNSolution`. -/
theorem pauliXLvNSolution_def (t : ℝ) :
    pauliXLvNSolution t =
      Matrix.of ![![((Real.sin t ^ 2 : ℝ) : ℂ), -Complex.I * ((Real.sin t * Real.cos t : ℝ) : ℂ)],
        ![Complex.I * ((Real.sin t * Real.cos t : ℝ) : ℂ), ((Real.cos t ^ 2 : ℝ) : ℂ)]] := by
  unfold pauliXLvNSolution; rfl

/-- At `t = 0`, `pauliXLvNSolution 0` equals `h2InitialState`. -/
theorem pauliXLvNSolution_zero : pauliXLvNSolution 0 = h2InitialState := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXLvNSolution_def, h2InitialState_def]

/-- At `t = π / 2`, `pauliXLvNSolution (π / 2)` equals `h2TargetState`. -/
theorem pauliXLvNSolution_pi_div_two : pauliXLvNSolution (Real.pi / 2) = h2TargetState := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXLvNSolution_def, h2TargetState_def]

/-- `pauliXLvNSolution` solves the continuous Liouville-von Neumann equation with Pauli-`X`
Hamiltonian `hermitianBasisMatrix 2 1` on `[0, T]` for every `T : ℝ`. -/
theorem isContinuousLvNSolution_pauliXLvNSolution (T : ℝ) :
    IsContinuousLvNSolution (fun _ ↦ hermitianBasisMatrix 2 1) pauliXLvNSolution T := by
  intro t _
  have hsin2 : HasDerivAt (fun s ↦ Real.sin s ^ 2) (2 * Real.sin t * Real.cos t) t := by
    convert (Real.hasDerivAt_sin t).pow 2 using 1; ring
  have hsincos : HasDerivAt (fun s ↦ Real.sin s * Real.cos s)
      (Real.cos t ^ 2 - Real.sin t ^ 2) t := by
    convert (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t) using 1; ring
  have hcos2 : HasDerivAt (fun s ↦ Real.cos s ^ 2) (-2 * Real.cos t * Real.sin t) t := by
    convert (Real.hasDerivAt_cos t).pow 2 using 1; ring
  let E (a b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single a b 1
  have hcomb : pauliXLvNSolution = fun s ↦ Real.sin s ^ 2 • E 0 0 +
      (Real.sin s * Real.cos s) • (-Complex.I • E 0 1) +
      (Real.sin s * Real.cos s) • (Complex.I • E 1 0) + Real.cos s ^ 2 • E 1 1 := by
    funext s; ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliXLvNSolution_def, E, Complex.real_smul, mul_comm]
  have hderiv : HasDerivAt pauliXLvNSolution
      ((2 * Real.sin t * Real.cos t) • E 0 0 +
        (Real.cos t ^ 2 - Real.sin t ^ 2) • (-Complex.I • E 0 1) +
        (Real.cos t ^ 2 - Real.sin t ^ 2) • (Complex.I • E 1 0) +
        (-2 * Real.cos t * Real.sin t) • E 1 1) t := by
    rw [hcomb]
    exact (((hsin2.smul_const (E 0 0)).add (hsincos.smul_const (-Complex.I • E 0 1))).add
      (hsincos.smul_const (Complex.I • E 1 0))).add (hcos2.smul_const (E 1 1))
  refine hderiv.congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [commutator_def, hermitianBasisMatrix_fin_two_one, pauliXLvNSolution_def, E] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- `pauliXLvNSolution` achieves exact unit state-transfer fidelity `1` to `h2TargetState` at
`t = π / 2` and is non-constant (`pauliXLvNSolution (π / 2) ≠ pauliXLvNSolution 0`). -/
theorem pauliXLvNSolution_exact_transfer :
    fidelity (pauliXLvNSolution (Real.pi / 2)) h2TargetState = 1 ∧
      pauliXLvNSolution (Real.pi / 2) ≠ pauliXLvNSolution 0 := by
  refine ⟨by rw [pauliXLvNSolution_pi_div_two, fidelity_h2TargetState_self], fun h ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0)
    (pauliXLvNSolution_pi_div_two.symm.trans (h.trans pauliXLvNSolution_zero))
  rw [h2TargetState_def, h2InitialState_def] at h00; simp at h00

private lemma contDiff_diagDiffFock (N : ℕ) (a b : Fin N) (M : Matrix (Fin N) (Fin N) ℂ) :
    ContDiff ℝ 1 (fun Q : Matrix (Fin N) (Fin N) ℂ ↦ ((Q a a).re - (Q b b).re : ℝ) • M) := by
  let f : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
    (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) a)).comp
      (ContinuousLinearMap.proj (R := ℝ) a) -
    (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) b)).comp
      (ContinuousLinearMap.proj (R := ℝ) b)
  rw [show (fun Q : Matrix (Fin N) (Fin N) ℂ ↦ ((Q a a).re - (Q b b).re : ℝ) • M) =
    ⇑(f.smulRight M) from rfl]
  exact (f.smulRight M).contDiff.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)

private lemma exists_ne_Icc_zero_one_of_hasDerivAt_ne_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ℝ → E} {P' : E}
    (hderiv : HasDerivAt P P' 0) (hne : P' ≠ 0) : ∃ t ∈ Set.Icc (0 : ℝ) 1, P t ≠ P 0 := by
  by_contra hconst; push Not at hconst
  exact hne ((uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt ⟨le_rfl, zero_le_one⟩).eq_deriv _
    hderiv.hasDerivWithinAt
    ((hasDerivWithinAt_const 0 (Set.Icc (0 : ℝ) 1) (P 0)).congr (fun t ht ↦ hconst t ht) rfl))

/-- Unconditional global existence, uniqueness, conservation laws, and optimal control lower
bound for the STO-3G $\mathrm{H}_2$ / $\mathrm{HeH}^+$ benchmark with `errataHartreeFockH0`. -/
theorem exists_unique_continuousTDHF_h2HeH
    (Mz : HermitianMatrix 2) (θ : EuclideanSpace ℝ (Fin 45)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ P : ℝ → Matrix (Fin 2) (Fin 2) ℂ, P 0 = h2InitialState ∧ IsContinuousTDHFSolution
        (fun Q _ ↦ errataHartreeFockH0 Q + externalPotential (h2HeHDipoleModel Mz) Q θ) P T ∧
      (∀ t ∈ Set.Icc 0 T, (P t).trace = h2InitialState.trace) ∧
      (∀ t ∈ Set.Icc 0 T, (P t).IsHermitian) ∧ (∀ t ∈ Set.Icc 0 T, P t * P t = P t) ∧
      (∀ t ∈ Set.Icc 0 T, ‖P t‖ = ‖h2InitialState‖) ∧ IntervalIntegrable
        (fun t ↦ ‖externalPotential (h2HeHDipoleModel Mz) (P t) θ‖ ^ 2) MeasureTheory.volume 0 T ∧
      (0 ≤ fidelity (P T) h2TargetState ∧ fidelity (P T) h2TargetState ≤ (2 : ℝ) / 2) ∧
      -(h2HeHRho / 2) * ((2 : ℝ) / 2) ^ 2 ≤ continuousObjective
        (fun Q ↦ externalPotential (h2HeHDipoleModel Mz) Q θ) P h2TargetState T h2HeHRho ∧
      ∀ Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ, Q 0 = h2InitialState → IsContinuousTDHFSolution
          (fun Q _ ↦ errataHartreeFockH0 Q + externalPotential (h2HeHDipoleModel Mz) Q θ) Q T →
        ∀ t ∈ Set.Icc 0 T, Q t = P t :=
  exists_unique_continuousTDHF_dipoleControl (H0 := errataHartreeFockH0) 2 hT h2HeHRho_pos.le
    (by convert contDiff_diagDiffFock 2 0 1 (hermitianBasisMatrix 2 1) using 1
        ext Q i j; rw [errataHartreeFockH0_def]) isHermitian_errataHartreeFockH0
    (((contDiff_h2HeHDipoleModel_control Mz).comp (contDiff_id.prodMk contDiff_const)).of_le
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)) isHermitian_h2InitialState h2InitialState_mul_self
    (by rw [trace_h2InitialState]; norm_num) isHermitian_h2TargetState h2TargetState_mul_self

private lemma twoHiddenNetEval_h2HeH_bias_two (x : EuclideanSpace ℝ (Fin 4)) :
    twoHiddenNetEval 4 4 4 1 x (WithLp.toLp 2 (Pi.single 44 (2 : ℝ))) 0 = 2 := by
  set θ : EuclideanSpace ℝ (Fin 45) := WithLp.toLp 2 (Pi.single 44 (2 : ℝ))
  rw [twoHiddenNetEval_def, unpackTwoHiddenChain_def, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply]
  let h3 : ((4 * 4 + 4) + (4 * 4 + 4)) + (1 * 4 + 1) ≤ twoHiddenParamCount 4 4 4 1 := by decide
  have hW3 : (unpackAffineLayer ((4 * 4 + 4) + (4 * 4 + 4)) 4 1 h3 θ).weight = 0 := by
    ext i j; have := i.isLt; have := j.isLt
    rw [unpackAffineLayer_weight_apply _ _ _ _ _ i j (by rw [twoHiddenParamCount_def]; omega)]
    exact Pi.single_eq_of_ne (M := fun _ : Fin 45 ↦ ℝ) (Fin.ext_iff.ne.mpr (by dsimp; omega)) 2
  have hb3 : (unpackAffineLayer ((4 * 4 + 4) + (4 * 4 + 4)) 4 1 h3 θ).bias 0 = 2 := by
    rw [unpackAffineLayer_bias_apply _ _ _ _ _ 0 (by rw [twoHiddenParamCount_def]; omega)]
    exact Pi.single_eq_same (M := fun _ : Fin 45 ↦ ℝ) 44 2
  simp [hW3, hb3]

/-- Zero-hypothesis non-constant trajectory witness for the nonlinear STO-3G
$\mathrm{H}_2$ / $\mathrm{HeH}^+$ TDHF system on `[0, 1]`. -/
theorem exists_nonconstant_continuousTDHF_h2HeH :
    let Mz : HermitianMatrix 2 := hermitianMatrixMk (isHermitian_hermitianBasisMatrix 2 1)
    let θ : EuclideanSpace ℝ (Fin 45) := WithLp.toLp 2 (Pi.single 44 (2 : ℝ))
    ∃ P : ℝ → Matrix (Fin 2) (Fin 2) ℂ, P 0 = h2InitialState ∧ IsContinuousTDHFSolution
        (fun Q _ ↦ errataHartreeFockH0 Q + externalPotential (h2HeHDipoleModel Mz) Q θ) P 1 ∧
      (∃ t ∈ Set.Icc (0 : ℝ) 1, P t ≠ P 0) := by
  intro Mz θ; obtain ⟨P, hP0, hP_sol, -⟩ := exists_unique_continuousTDHF_h2HeH Mz θ zero_le_one
  refine ⟨P, hP0, hP_sol, exists_ne_Icc_zero_one_of_hasDerivAt_ne_zero
    (hP_sol 0 ⟨le_rfl, zero_le_one⟩) ?_⟩
  have hH0_val : errataHartreeFockH0 h2InitialState = -hermitianBasisMatrix 2 1 := by
    rw [errataHartreeFockH0_def, h2InitialState_def]; simp [neg_smul]
  have hV_val : externalPotential (h2HeHDipoleModel Mz) h2InitialState θ =
      (2 : ℂ) • hermitianBasisMatrix 2 1 := by
    rw [externalPotential_def, h2HeHDipoleModel_active, Finset.sum_singleton,
      h2HeHDipoleModel_dipole, h2HeHDipoleModel_control]
    change ((![0, 0, twoHiddenNetEval 4 4 4 1 (unvecEuclidean h2InitialState) θ 0] :
      Fin 3 → ℝ) 2 : ℂ) • (Mz : Matrix (Fin 2) (Fin 2) ℂ) = _
    have hnet : twoHiddenNetEval 4 4 4 1 (unvecEuclidean h2InitialState) θ 0 = 2 :=
      twoHiddenNetEval_h2HeH_bias_two (unvecEuclidean h2InitialState)
    simp [Mz, coe_hermitianMatrixMk, hnet]
  intro hzero; dsimp only at hzero; rw [hP0, hH0_val, hV_val] at hzero
  rw [show (-hermitianBasisMatrix 2 1 + (2 : ℂ) • hermitianBasisMatrix 2 1) =
    hermitianBasisMatrix 2 1 by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring] at hzero
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hzero
  simp [commutator_def, hermitianBasisMatrix_fin_two_one, h2InitialState_def,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h01

/-- Concrete density-dependent `6 × 6` field-free Fock Hamiltonian for $\mathrm{LiH}$. -/
def lihHartreeFockH0 (Q : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  ((Q 0 0).re - (Q 5 5).re : ℝ) • (Matrix.single 0 5 1 + Matrix.single 5 0 1)

/-- Unfolding lemma for `lihHartreeFockH0`. -/
theorem lihHartreeFockH0_def (Q : Matrix (Fin 6) (Fin 6) ℂ) :
    lihHartreeFockH0 Q =
      ((Q 0 0).re - (Q 5 5).re : ℝ) • (Matrix.single 0 5 1 + Matrix.single 5 0 1) := by
  unfold lihHartreeFockH0; rfl

/-- `lihHartreeFockH0 Q` is Hermitian for every `6 × 6` complex matrix `Q`. -/
theorem isHermitian_lihHartreeFockH0 (Q : Matrix (Fin 6) (Fin 6) ℂ) :
    (lihHartreeFockH0 Q).IsHermitian := by
  rw [lihHartreeFockH0_def]; refine isHermitian_real_smul ?_ _
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
    Matrix.conjTranspose_single, star_one, add_comm]

/-- `lihHartreeFockH0` is `C¹` smooth. -/
theorem contDiff_lihHartreeFockH0 : ContDiff ℝ 1 lihHartreeFockH0 := by
  convert contDiff_diagDiffFock 6 0 5 (Matrix.single 0 5 1 + Matrix.single 5 0 1) using 1
  ext Q i j; rw [lihHartreeFockH0_def]

/-- Unconditional global existence, uniqueness, conservation laws, and optimal control lower
bound for the STO-3G $\mathrm{LiH}$ benchmark with any `C¹` Hermitian field-free Hamiltonian. -/
theorem exists_unique_continuousTDHF_lih
    (H0 : Matrix (Fin 6) (Fin 6) ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (hH0_diff : ContDiff ℝ 1 H0) (hH0_herm : ∀ Q, (H0 Q).IsHermitian)
    (Mx My Mz : HermitianMatrix 6) (θ : EuclideanSpace ℝ (Fin 203)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ P : ℝ → Matrix (Fin 6) (Fin 6) ℂ, P 0 = lihInitialState ∧ IsContinuousTDHFSolution
        (fun Q _ ↦ H0 Q + externalPotential (lihDipoleModel Mx My Mz) Q θ) P T ∧
      (∀ t ∈ Set.Icc 0 T, (P t).trace = lihInitialState.trace) ∧
      (∀ t ∈ Set.Icc 0 T, (P t).IsHermitian) ∧ (∀ t ∈ Set.Icc 0 T, P t * P t = P t) ∧
      (∀ t ∈ Set.Icc 0 T, ‖P t‖ = ‖lihInitialState‖) ∧ IntervalIntegrable
        (fun t ↦ ‖externalPotential (lihDipoleModel Mx My Mz) (P t) θ‖ ^ 2)
        MeasureTheory.volume 0 T ∧
      (0 ≤ fidelity (P T) lihTargetState ∧ fidelity (P T) lihTargetState ≤ (4 : ℝ) / 2) ∧
      -(lihRho / 2) * ((4 : ℝ) / 2) ^ 2 ≤ continuousObjective
        (fun Q ↦ externalPotential (lihDipoleModel Mx My Mz) Q θ) P lihTargetState T lihRho ∧
      ∀ Q : ℝ → Matrix (Fin 6) (Fin 6) ℂ, Q 0 = lihInitialState → IsContinuousTDHFSolution
          (fun Q _ ↦ H0 Q + externalPotential (lihDipoleModel Mx My Mz) Q θ) Q T →
        ∀ t ∈ Set.Icc 0 T, Q t = P t :=
  exists_unique_continuousTDHF_dipoleControl (H0 := H0) 4 hT lihRho_pos.le hH0_diff hH0_herm
    (((contDiff_lihDipoleModel_control Mx My Mz).comp (contDiff_id.prodMk contDiff_const)).of_le
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)) isHermitian_lihInitialState lihInitialState_mul_self
    (by rw [trace_lihInitialState]; norm_num) isHermitian_lihTargetState lihTargetState_mul_self

/-- Zero-hypothesis non-constant trajectory witness for the nonlinear STO-3G $\mathrm{LiH}$ TDHF
system driven by `lihHartreeFockH0` on `[0, 1]`. -/
theorem exists_nonconstant_continuousTDHF_lih :
    ∃ P : ℝ → Matrix (Fin 6) (Fin 6) ℂ, P 0 = lihInitialState ∧ IsContinuousTDHFSolution
        (fun Q _ ↦ lihHartreeFockH0 Q + externalPotential (lihDipoleModel 0 0 0) Q 0) P 1 ∧
      (∃ t ∈ Set.Icc (0 : ℝ) 1, P t ≠ P 0) := by
  obtain ⟨P, hP0, hP_sol, -⟩ := exists_unique_continuousTDHF_lih
    lihHartreeFockH0 contDiff_lihHartreeFockH0 isHermitian_lihHartreeFockH0 0 0 0 0 zero_le_one
  refine ⟨P, hP0, hP_sol, exists_ne_Icc_zero_one_of_hasDerivAt_ne_zero
    (hP_sol 0 ⟨le_rfl, zero_le_one⟩) ?_⟩
  have hV_zero : externalPotential (lihDipoleModel 0 0 0) (P 0) 0 = 0 := by
    rw [externalPotential_def, lihDipoleModel_dipole]; simp
  have hH0_val : lihHartreeFockH0 lihInitialState = Matrix.single 0 5 1 + Matrix.single 5 0 1 := by
    rw [lihHartreeFockH0_def, lihInitialState_def]; simp
  intro hzero; dsimp only at hzero; rw [hV_zero, add_zero, hP0, hH0_val] at hzero
  have h05 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ ↦ M 0 5) hzero
  simp [commutator_def, lihInitialState_def, Matrix.mul_apply, Matrix.single_apply] at h05

end Papers.arxiv_2412_03672
