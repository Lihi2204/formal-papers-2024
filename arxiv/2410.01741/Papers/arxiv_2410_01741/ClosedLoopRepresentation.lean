module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwei Wu, Xun Li, Qingxin Meng,
   "Discrete-Time LQ Stochastic Two-Person Nonzero-Sum Difference Games with Random
   Coefficients: Open-Loop Nash Equilibrium", arXiv:2410.01741,
   https://arxiv.org/abs/2410.01741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_01741/README.md.
-/

public import Papers.arxiv_2410_01741.HamiltonianSystem

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Closed-Loop Representation of Open-Loop Nash Equilibria

This module formalizes the closed-loop representation theory of Section 4.2 in Yiwei Wu, Xun Li,
and Qingxin Meng, *Discrete-Time LQ Stochastic Two-Person Non-zero-Sum Difference Games with Random
Coefficients: Open-Loop Nash Equilibrium* (`arXiv:2410.01741`, compiled source
`Manuscript-Modified-Version20250620.tex`, lines 1015–1211):

- `\label{eq:4000}`, `\label{defn1}`: admissible closed-loop strategy space
  `IsAdmissibleClosedLoopStrategy`, closed-loop state trajectory `closedLoopState`, feedback
  controls `closedLoopControl`, `closedLoopU`, `closedLoopV`, fundamental transition matrix
  `closedLoopTransition`, affine dependence `closedLoopState_eq_transition_add_zero`, and the
  fixed-initial-time-`0` closed-loop representation predicate `IsClosedLoopRepresentation`.
- `\label{eq:5.15}`, `\label{eq:4.48}`: backward linear Lyapunov-type equations
  `IsLyapunovProcess` and `IsLyapunovOffsetProcess`, explicit backward-recursive solutions
  `lyapunovProcess` and `lyapunovOffsetProcess`, existence, almost-sure uniqueness, and the
  universal affine adjoint and stationarity-residual identities.
- `\label{thm:4.6}`, `\label{eq:5.19}`: sufficiency
  `isClosedLoopRepresentation_of_lyapunov`, exact fixed-initial-time-`0` characterization
  `isClosedLoopRepresentation_iff_projected_stationarity`, and sharp necessity equivalences under
  almost-surely invertible transition matrices
  (`isClosedLoopRepresentation_iff_lyapunov_of_isUnit_transition`) and under sub-horizon
  time-consistency (`isSubhorizonClosedLoopRepresentation_iff_lyapunov`).

## Formalization Notes

In `\label{thm:4.6}` (`\label{eq:5.15}`–`\label{eq:5.19}`):
1. The feedback gain and offset at stage `k` are printed with index `k + 1` ($\Pi_{k+1}$,
   $\Sigma_{k+1}$), whereas the proof (lines 1147–1151, 1165–1167, 1185–1192, 1202–1207) substitutes
   $\pi_k = \Pi_k x_k + \Sigma_k$; `IsLyapunovProcess`, `IsLyapunovOffsetProcess`, and the
   stationarity conditions use `K k` and `sig k`.
2. The carriers in `\label{thm:4.6}` are printed as $\mathcal{S}_+^n$ for $T$ and $\mathbb{R}^n$ on
   $\mathcal{T}$ for $\phi^1$, whereas $T_N = G \in \mathbb{R}^{2n \times n}$ and
   $\phi_N = g \in \mathbb{R}^{2n}$ on $\overline{\mathcal{T}}$ as in
   `\label{eq:4.26}`–`\label{eq:4.28}`.
3. In the necessity proof (line 1209), vanishing of
   $(\Gamma(T_{k+1}) + \Upsilon(T_{k+1}) \Pi_k) x_k + \Phi(T_{k+1}, \phi_{k+1}) +
   \Upsilon(T_{k+1}) \Sigma_k$ for trajectories starting only at time `0` characterizes vanishing on
   the range of the closed-loop transition matrix $\Psi_k$
   (`isClosedLoopRepresentation_iff_projected_stationarity`); full unprojected vanishing holds
   whenever $\Psi_k$ is almost surely invertible
   (`isClosedLoopRepresentation_iff_lyapunov_of_isUnit_transition`) or when the closed-loop law
   represents open-loop Nash equilibria from every intermediate initial time `t`
   (`isSubhorizonClosedLoopRepresentation_iff_lyapunov`).
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2410_01741

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m l : ℕ}

/-! ### Section 1: Admissible closed-loop strategies, state trajectory, and transition matrix -/

section ClosedLoopDynamics

/-- Admissible closed-loop strategy profile `(K, sig) ∈ S(T)`: `K` is an adapted essentially bounded
feedback gain matrix process and `sig` is an adapted square-integrable offset process. -/
def IsAdmissibleClosedLoopStrategy (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) : Prop :=
  IsBoundedFeedbackGain G.filtration μ K ∧ IsAdmissibleProcess G.filtration μ sig

/-- Definitional unfolding of `IsAdmissibleClosedLoopStrategy`. -/
theorem isAdmissibleClosedLoopStrategy_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) :
    IsAdmissibleClosedLoopStrategy G μ K sig ↔
      IsBoundedFeedbackGain G.filtration μ K ∧ IsAdmissibleProcess G.filtration μ sig :=
  Iff.rfl

@[simp]
theorem isAdmissibleClosedLoopStrategy_iff {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)} :
    IsAdmissibleClosedLoopStrategy G μ K sig ↔
      IsBoundedFeedbackGain G.filtration μ K ∧ IsAdmissibleProcess G.filtration μ sig :=
  Iff.rfl

/-- Closed-loop state trajectory governed by feedback gain `K`, offset `sig`, and initial state `ξ`
at time `0`. -/
def closedLoopState (G : LinearQuadraticGame Ω mΩ N n m l)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) (ξ : Fin n → ℝ) :
    Fin (N + 1) → Ω → (Fin n → ℝ) :=
  Fin.induction (fun _ ↦ ξ) fun k prev ω ↦
    (G.A k ω + lambda2 G k ω * K k ω) *ᵥ prev ω + lambda2 G k ω *ᵥ sig k ω + G.b k ω +
      G.noise k ω •
        ((G.D k ω + lambda4 G k ω * K k ω) *ᵥ prev ω + lambda4 G k ω *ᵥ sig k ω + G.σ k ω)

@[simp]
theorem closedLoopState_zero (G : LinearQuadraticGame Ω mΩ N n m l)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) (ξ : Fin n → ℝ) (ω : Ω) :
    closedLoopState G K sig ξ 0 ω = ξ := by rfl

@[simp]
theorem closedLoopState_succ (G : LinearQuadraticGame Ω mΩ N n m l)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) (ξ : Fin n → ℝ) (k : Fin N) (ω : Ω) :
    closedLoopState G K sig ξ k.succ ω =
      (G.A k ω + lambda2 G k ω * K k ω) *ᵥ closedLoopState G K sig ξ k.castSucc ω +
        lambda2 G k ω *ᵥ sig k ω + G.b k ω +
        G.noise k ω •
          ((G.D k ω + lambda4 G k ω * K k ω) *ᵥ closedLoopState G K sig ξ k.castSucc ω +
            lambda4 G k ω *ᵥ sig k ω + G.σ k ω) := by rfl

/-- Stacked closed-loop control process `π_k = K_k x_k + sig_k`. -/
def closedLoopControl (G : LinearQuadraticGame Ω mΩ N n m l)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) (ξ : Fin n → ℝ)
    (k : Fin N) (ω : Ω) : Fin m ⊕ Fin l → ℝ :=
  K k ω *ᵥ closedLoopState G K sig ξ k.castSucc ω + sig k ω

/-- Definitional unfolding of `closedLoopControl`. -/
theorem closedLoopControl_def (G : LinearQuadraticGame Ω mΩ N n m l)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) (ξ : Fin n → ℝ) (k : Fin N) (ω : Ω) :
    closedLoopControl G K sig ξ k ω =
      K k ω *ᵥ closedLoopState G K sig ξ k.castSucc ω + sig k ω := by rfl

/-- Player 1 component of `closedLoopControl`. -/
def closedLoopU (G : LinearQuadraticGame Ω mΩ N n m l)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) (ξ : Fin n → ℝ)
    (k : Fin N) (ω : Ω) : Fin m → ℝ :=
  closedLoopControl G K sig ξ k ω ∘ Sum.inl

/-- Definitional unfolding of `closedLoopU`. -/
theorem closedLoopU_def (G : LinearQuadraticGame Ω mΩ N n m l)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) (ξ : Fin n → ℝ) (k : Fin N) (ω : Ω) :
    closedLoopU G K sig ξ k ω = closedLoopControl G K sig ξ k ω ∘ Sum.inl := by rfl

/-- Player 2 component of `closedLoopControl`. -/
def closedLoopV (G : LinearQuadraticGame Ω mΩ N n m l)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) (ξ : Fin n → ℝ)
    (k : Fin N) (ω : Ω) : Fin l → ℝ :=
  closedLoopControl G K sig ξ k ω ∘ Sum.inr

/-- Definitional unfolding of `closedLoopV`. -/
theorem closedLoopV_def (G : LinearQuadraticGame Ω mΩ N n m l)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) (ξ : Fin n → ℝ) (k : Fin N) (ω : Ω) :
    closedLoopV G K sig ξ k ω = closedLoopControl G K sig ξ k ω ∘ Sum.inr := by rfl

@[simp]
theorem sumElim_closedLoopU_closedLoopV (G : LinearQuadraticGame Ω mΩ N n m l)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) (ξ : Fin n → ℝ) (k : Fin N) (ω : Ω) :
    Sum.elim (closedLoopU G K sig ξ k ω) (closedLoopV G K sig ξ k ω) =
      closedLoopControl G K sig ξ k ω := by
  ext idx; cases idx <;> rfl

/-- The closed-loop state trajectory coincides with the forward controlled state trajectory driven
by `(closedLoopU, closedLoopV)`. -/
theorem closedLoopState_eq_stateProcess (G : LinearQuadraticGame Ω mΩ N n m l)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) (ξ : Fin n → ℝ) :
    closedLoopState G K sig ξ =
      stateProcess G ξ (closedLoopU G K sig ξ) (closedLoopV G K sig ξ) := by
  refine stateProcess_unique G ξ (closedLoopU G K sig ξ) (closedLoopV G K sig ξ)
    (closedLoopState G K sig ξ) (fun _ ↦ rfl) fun k ω ↦ ?_
  rw [closedLoopState_succ, stateStep_eq_compact, sumElim_closedLoopU_closedLoopV,
    closedLoopControl_def]
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, smul_add]
  abel

private theorem stronglyMeasurable_transpose {ι κ : Type*} [Finite ι] [Finite κ]
    {m0 : MeasurableSpace Ω} {A : Ω → Matrix ι κ ℝ} (hA : StronglyMeasurable[m0] A) :
    StronglyMeasurable[m0] (fun ω ↦ (A ω)ᵀ) :=
  stronglyMeasurable_matrix_iff.mpr fun j i ↦ (stronglyMeasurable_matrix_iff.mp hA) i j

private theorem stronglyMeasurable_matrixMul {ι κ ρ : Type*} [Finite ι] [Fintype κ] [Finite ρ]
    {m0 : MeasurableSpace Ω} {A : Ω → Matrix ι κ ℝ} {B : Ω → Matrix κ ρ ℝ}
    (hA : StronglyMeasurable[m0] A) (hB : StronglyMeasurable[m0] B) :
    StronglyMeasurable[m0] (fun ω ↦ A ω * B ω) := by
  rw [stronglyMeasurable_matrix_iff]
  intro i r
  have heq : (fun ω ↦ (A ω * B ω) i r) = fun ω ↦ ∑ j : κ, A ω i j * B ω j r := by
    ext ω; simp [Matrix.mul_apply]
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    ((stronglyMeasurable_matrix_iff.mp hA) i j).mul ((stronglyMeasurable_matrix_iff.mp hB) j r)

private theorem stronglyMeasurable_mulVec {ι κ : Type*} [Finite ι] [Fintype κ]
    {m0 : MeasurableSpace Ω} {A : Ω → Matrix ι κ ℝ} {z : Ω → κ → ℝ}
    (hA : StronglyMeasurable[m0] A) (hz : StronglyMeasurable[m0] z) :
    StronglyMeasurable[m0] (fun ω ↦ A ω *ᵥ z ω) := by
  rw [stronglyMeasurable_pi_iff]
  intro i
  have heq : (fun ω ↦ (A ω *ᵥ z ω) i) = fun ω ↦ ∑ j : κ, A ω i j * z ω j := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    ((stronglyMeasurable_matrix_iff.mp hA) i j).mul ((stronglyMeasurable_pi_iff.mp hz) j)

/-- Under unit conditional variance noise, admissible state coefficients, and an admissible
closed-loop strategy, `closedLoopState` is an admissible state process. -/
theorem closedLoopState_admissible {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    (hKs : IsAdmissibleClosedLoopStrategy G μ K sig) (ξ : Fin n → ℝ) :
    IsAdmissibleState G.filtration μ (closedLoopState G K sig ξ) := by
  have ⟨hK, hsig⟩ := isAdmissibleClosedLoopStrategy_iff.mp hKs
  have hK' := isBoundedFeedbackGain_iff.mp hK
  have hsig' := isAdmissibleProcess_iff.mp hsig
  refine isAdmissibleState_iff.mpr fun k ↦ Fin.induction ?_ ?_ k
  · exact ⟨stronglyMeasurable_const, memLp_const ξ⟩
  · intro j ih
    have ⟨hA, hD, _, _, _, _, hb, hσ⟩ := admissibleStateCoeffs_iff.mp h21 j
    let mk := G.filtration j.castSucc
    have hL2m := stronglyMeasurable_lambda2 h21 j
    have hL4m := stronglyMeasurable_lambda4 h21 j
    have hL2b := memLp_top_lambda2 h21 j
    have hL4b := memLp_top_lambda4 h21 j
    let drift : Ω → Fin n → ℝ := fun ω ↦
      (G.A j ω + lambda2 G j ω * K j ω) *ᵥ closedLoopState G K sig ξ j.castSucc ω +
        lambda2 G j ω *ᵥ sig j ω + G.b j ω
    let diff : Ω → Fin n → ℝ := fun ω ↦
      (G.D j ω + lambda4 G j ω * K j ω) *ᵥ closedLoopState G K sig ξ j.castSucc ω +
        lambda4 G j ω *ᵥ sig j ω + G.σ j ω
    have hdm : StronglyMeasurable[mk] drift :=
      ((stronglyMeasurable_mulVec (hA.1.add (stronglyMeasurable_matrixMul hL2m (hK' j).1)) ih.1).add
        (stronglyMeasurable_mulVec hL2m (hsig' j).1)).add hb.1
    have hfm : StronglyMeasurable[mk] diff :=
      ((stronglyMeasurable_mulVec (hD.1.add (stronglyMeasurable_matrixMul hL4m (hK' j).1)) ih.1).add
        (stronglyMeasurable_mulVec hL4m (hsig' j).1)).add hσ.1
    have hdlp : MemLp drift 2 μ :=
      (((hA.2.add (hL2b.matrixMul_of_memLp_top (hK' j).2)).mulVec_of_memLp_top_memLp_two ih.2).add
        (hL2b.mulVec_of_memLp_top_memLp_two (hsig' j).2)).add hb.2
    have hflp : MemLp diff 2 μ :=
      (((hD.2.add (hL4b.matrixMul_of_memLp_top (hK' j).2)).mulVec_of_memLp_top_memLp_two ih.2).add
        (hL4b.mulVec_of_memLp_top_memLp_two (hsig' j).2)).add hσ.2
    have hmono := G.filtration.mono j.castSucc_le_succ
    change StronglyMeasurable[G.filtration j.succ] (fun ω ↦ drift ω + G.noise j ω • diff ω) ∧
      MemLp (fun ω ↦ drift ω + G.noise j ω • diff ω) 2 μ
    exact ⟨(hdm.mono hmono).add ((hw.stronglyMeasurable j).smul (hfm.mono hmono)),
      hdlp.add ((hw.hasUnitCondVar j).memLp_two_smul (G.filtration.le j.castSucc) hfm hflp)⟩

/-- Admissibility of the stacked closed-loop control `closedLoopControl`. -/
theorem closedLoopControl_admissible {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    (hKs : IsAdmissibleClosedLoopStrategy G μ K sig) (ξ : Fin n → ℝ) :
    IsAdmissibleProcess G.filtration μ (closedLoopControl G K sig ξ) := by
  have hx := isAdmissibleState_iff.mp (closedLoopState_admissible hw h21 hKs ξ)
  have ⟨hK, hsig⟩ := isAdmissibleClosedLoopStrategy_iff.mp hKs
  have hK' := isBoundedFeedbackGain_iff.mp hK
  have hsig' := isAdmissibleProcess_iff.mp hsig
  refine isAdmissibleProcess_iff.mpr fun k ↦ ?_
  rw [funext (closedLoopControl_def G K sig ξ k)]
  exact ⟨(stronglyMeasurable_mulVec (hK' k).1 (hx k.castSucc).1).add (hsig' k).1,
    ((hK' k).2.mulVec_of_memLp_top_memLp_two (hx k.castSucc).2).add (hsig' k).2⟩

/-- Admissibility of Player 1's closed-loop control `closedLoopU`. -/
theorem closedLoopU_admissible {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    (hKs : IsAdmissibleClosedLoopStrategy G μ K sig) (ξ : Fin n → ℝ) :
    IsAdmissibleU G μ (closedLoopU G K sig ξ) := by
  have hπ := isAdmissibleProcess_iff.mp (closedLoopControl_admissible hw h21 hKs ξ)
  refine isAdmissibleU_iff.mpr fun k ↦ ?_
  have hk := hπ k
  rw [← funext (sumElim_closedLoopU_closedLoopV G K sig ξ k),
    stronglyMeasurable_sumElim_iff, memLp_two_sumElim_iff] at hk
  exact ⟨hk.1.1, hk.2.1⟩

/-- Admissibility of Player 2's closed-loop control `closedLoopV`. -/
theorem closedLoopV_admissible {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    (hKs : IsAdmissibleClosedLoopStrategy G μ K sig) (ξ : Fin n → ℝ) :
    IsAdmissibleV G μ (closedLoopV G K sig ξ) := by
  have hπ := isAdmissibleProcess_iff.mp (closedLoopControl_admissible hw h21 hKs ξ)
  refine isAdmissibleV_iff.mpr fun k ↦ ?_
  have hk := hπ k
  rw [← funext (sumElim_closedLoopU_closedLoopV G K sig ξ k),
    stronglyMeasurable_sumElim_iff, memLp_two_sumElim_iff] at hk
  exact ⟨hk.1.2, hk.2.2⟩

/-- Fundamental closed-loop state transition matrix `Ψ_k`. -/
def closedLoopTransition (G : LinearQuadraticGame Ω mΩ N n m l)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ) :
    Fin (N + 1) → Ω → Matrix (Fin n) (Fin n) ℝ :=
  Fin.induction (fun _ ↦ 1) fun k prev ω ↦
    (G.A k ω + lambda2 G k ω * K k ω +
      G.noise k ω • (G.D k ω + lambda4 G k ω * K k ω)) * prev ω

@[simp]
theorem closedLoopTransition_zero (G : LinearQuadraticGame Ω mΩ N n m l)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ) (ω : Ω) :
    closedLoopTransition G K 0 ω = 1 := by rfl

@[simp]
theorem closedLoopTransition_succ (G : LinearQuadraticGame Ω mΩ N n m l)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ) (k : Fin N) (ω : Ω) :
    closedLoopTransition G K k.succ ω =
      (G.A k ω + lambda2 G k ω * K k ω +
        G.noise k ω • (G.D k ω + lambda4 G k ω * K k ω)) *
        closedLoopTransition G K k.castSucc ω := by rfl

/-- Affine decomposition of `closedLoopState` into its linear part in `ξ` via `closedLoopTransition`
plus the zero-initial-state trajectory. -/
theorem closedLoopState_eq_transition_add_zero (G : LinearQuadraticGame Ω mΩ N n m l)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) (ξ : Fin n → ℝ)
    (k : Fin (N + 1)) (ω : Ω) :
    closedLoopState G K sig ξ k ω =
      closedLoopTransition G K k ω *ᵥ ξ + closedLoopState G K sig 0 k ω := by
  refine Fin.induction ?_ ?_ k
  · simp [closedLoopState_zero, closedLoopTransition_zero]
  · intro j ih
    rw [closedLoopState_succ, closedLoopState_succ, closedLoopTransition_succ, ih,
      ← Matrix.mulVec_mulVec]
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.smul_mulVec, smul_add]
    abel_nf

/-- Closed-loop representation of open-loop Nash equilibria at initial time `0`: `(K, sig)` is an
admissible closed-loop strategy such that for every initial state `ξ ∈ ℝⁿ`, the induced closed-loop
controls `(closedLoopU, closedLoopV)` form an open-loop Nash equilibrium for `(0, ξ)`. -/
def IsClosedLoopRepresentation (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) : Prop :=
  IsAdmissibleClosedLoopStrategy G μ K sig ∧
  ∀ ξ : Fin n → ℝ,
    IsOpenLoopNashEquilibrium G μ ξ (closedLoopU G K sig ξ) (closedLoopV G K sig ξ)

/-- Definitional unfolding of `IsClosedLoopRepresentation`. -/
theorem isClosedLoopRepresentation_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) :
    IsClosedLoopRepresentation G μ K sig ↔
      IsAdmissibleClosedLoopStrategy G μ K sig ∧
      ∀ ξ : Fin n → ℝ,
        IsOpenLoopNashEquilibrium G μ ξ (closedLoopU G K sig ξ) (closedLoopV G K sig ξ) :=
  Iff.rfl

@[simp]
theorem isClosedLoopRepresentation_iff {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)} :
    IsClosedLoopRepresentation G μ K sig ↔
      IsAdmissibleClosedLoopStrategy G μ K sig ∧
      ∀ ξ : Fin n → ℝ,
        IsOpenLoopNashEquilibrium G μ ξ (closedLoopU G K sig ξ) (closedLoopV G K sig ξ) :=
  Iff.rfl

end ClosedLoopDynamics

/-! ### Section 2: Backward linear Lyapunov equations and universal affine adjoint identity -/

section LyapunovEquations

/-- Solution predicate for the backward linear Lyapunov matrix equation associated with feedback
gain `K`. -/
def IsLyapunovProcess (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) : Prop :=
  IsBoundedStateMatrix G.filtration μ T ∧
  T (Fin.last N) =ᵐ[μ] termWeightMat G ∧
  ∀ k : Fin N,
    T k.castSucc =ᵐ[μ] fun ω ↦ riccatiDelta G μ T k ω + (riccatiScriptL G μ T k ω)ᵀ * K k ω

/-- Definitional unfolding of `IsLyapunovProcess`. -/
theorem isLyapunovProcess_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) :
    IsLyapunovProcess G μ K T ↔
      IsBoundedStateMatrix G.filtration μ T ∧
      T (Fin.last N) =ᵐ[μ] termWeightMat G ∧
      ∀ k : Fin N,
        T k.castSucc =ᵐ[μ] fun ω ↦ riccatiDelta G μ T k ω + (riccatiScriptL G μ T k ω)ᵀ * K k ω :=
  Iff.rfl

@[simp]
theorem isLyapunovProcess_iff {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ} :
    IsLyapunovProcess G μ K T ↔
      IsBoundedStateMatrix G.filtration μ T ∧
      T (Fin.last N) =ᵐ[μ] termWeightMat G ∧
      ∀ k : Fin N,
        T k.castSucc =ᵐ[μ] fun ω ↦ riccatiDelta G μ T k ω + (riccatiScriptL G μ T k ω)ᵀ * K k ω :=
  Iff.rfl

/-- Solution predicate for the backward linear Lyapunov offset vector equation associated with
`(sig, T)`. -/
def IsLyapunovOffsetProcess (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ))
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) : Prop :=
  IsAdmissibleState G.filtration μ φ ∧
  φ (Fin.last N) =ᵐ[μ] termWeightVec G ∧
  ∀ k : Fin N,
    φ k.castSucc =ᵐ[μ] fun ω ↦ riccatiTheta G μ T φ k ω + (riccatiScriptL G μ T k ω)ᵀ *ᵥ sig k ω

/-- Definitional unfolding of `IsLyapunovOffsetProcess`. -/
theorem isLyapunovOffsetProcess_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ))
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) :
    IsLyapunovOffsetProcess G μ sig T φ ↔
      IsAdmissibleState G.filtration μ φ ∧
      φ (Fin.last N) =ᵐ[μ] termWeightVec G ∧
      ∀ k : Fin N, φ k.castSucc =ᵐ[μ]
        fun ω ↦ riccatiTheta G μ T φ k ω + (riccatiScriptL G μ T k ω)ᵀ *ᵥ sig k ω :=
  Iff.rfl

@[simp]
theorem isLyapunovOffsetProcess_iff {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)} :
    IsLyapunovOffsetProcess G μ sig T φ ↔
      IsAdmissibleState G.filtration μ φ ∧
      φ (Fin.last N) =ᵐ[μ] termWeightVec G ∧
      ∀ k : Fin N, φ k.castSucc =ᵐ[μ]
        fun ω ↦ riccatiTheta G μ T φ k ω + (riccatiScriptL G μ T k ω)ᵀ *ᵥ sig k ω :=
  Iff.rfl

private noncomputable def deltaStep (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (k : Fin N) (Tnext : Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (ω : Ω) :
    Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  let mk := G.filtration k.castSucc
  lambda5 G k ω +
    (tildeA G k ω)ᵀ * μ[Tnext | mk] ω * G.A k ω +
    (tildeA G k ω)ᵀ * μ[fun ω' ↦ G.noise k ω' • Tnext ω' | mk] ω * G.D k ω +
    (tildeD G k ω)ᵀ * μ[fun ω' ↦ G.noise k ω' • Tnext ω' | mk] ω * G.A k ω +
    (tildeD G k ω)ᵀ * μ[fun ω' ↦ (G.noise k ω') ^ 2 • Tnext ω' | mk] ω * G.D k ω

private noncomputable def scriptLStep (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (k : Fin N) (Tnext : Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (ω : Ω) :
    Matrix (Fin m ⊕ Fin l) (Fin n ⊕ Fin n) ℝ :=
  let mk := G.filtration k.castSucc
  lambda6 G k ω +
    (lambda2 G k ω)ᵀ * (μ[Tnext | mk] ω)ᵀ * tildeA G k ω +
    (lambda4 G k ω)ᵀ * (μ[fun ω' ↦ G.noise k ω' • Tnext ω' | mk] ω)ᵀ * tildeA G k ω +
    (lambda2 G k ω)ᵀ * (μ[fun ω' ↦ G.noise k ω' • Tnext ω' | mk] ω)ᵀ * tildeD G k ω +
    (lambda4 G k ω)ᵀ * (μ[fun ω' ↦ (G.noise k ω') ^ 2 • Tnext ω' | mk] ω)ᵀ * tildeD G k ω

private noncomputable def thetaStep (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (k : Fin N) (φnext : Ω → (Fin n ⊕ Fin n → ℝ)) (ω : Ω) : Fin n ⊕ Fin n → ℝ :=
  let mk := G.filtration k.castSucc
  vecLambda1 G k ω +
    (tildeA G k ω)ᵀ *ᵥ
      (μ[T k.succ | mk] ω *ᵥ G.b k ω +
        μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω *ᵥ G.σ k ω + μ[φnext | mk] ω) +
    (tildeD G k ω)ᵀ *ᵥ
      (μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω *ᵥ G.b k ω +
        μ[fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω' | mk] ω *ᵥ G.σ k ω +
        μ[fun ω' ↦ G.noise k ω' • φnext ω' | mk] ω)

/-- Explicit backward-recursive solution to the Lyapunov matrix equation for feedback gain `K`. -/
noncomputable def lyapunovProcess (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ) :
    Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  Fin.reverseInduction (termWeightMat G) fun k next ω ↦
    deltaStep G μ k next ω + (scriptLStep G μ k next ω)ᵀ * K k ω

@[simp]
theorem lyapunovProcess_last (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ) (ω : Ω) :
    lyapunovProcess G μ K (Fin.last N) ω = termWeightMat G ω := by
  simp [lyapunovProcess]

@[simp]
theorem lyapunovProcess_castSucc (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ) (k : Fin N) (ω : Ω) :
    lyapunovProcess G μ K k.castSucc ω =
      riccatiDelta G μ (lyapunovProcess G μ K) k ω +
        (riccatiScriptL G μ (lyapunovProcess G μ K) k ω)ᵀ * K k ω := by
  simp [lyapunovProcess, deltaStep, scriptLStep, riccatiDelta_def, riccatiScriptL_def]

/-- Explicit backward-recursive solution to the Lyapunov offset equation for `(sig, T)`. -/
noncomputable def lyapunovOffsetProcess (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ))
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) :
    Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ) :=
  Fin.reverseInduction (termWeightVec G) fun k next ω ↦
    thetaStep G μ T k next ω + (riccatiScriptL G μ T k ω)ᵀ *ᵥ sig k ω

@[simp]
theorem lyapunovOffsetProcess_last (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ))
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (ω : Ω) :
    lyapunovOffsetProcess G μ sig T (Fin.last N) ω = termWeightVec G ω := by
  simp [lyapunovOffsetProcess]

@[simp]
theorem lyapunovOffsetProcess_castSucc (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ))
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) (ω : Ω) :
    lyapunovOffsetProcess G μ sig T k.castSucc ω =
      riccatiTheta G μ T (lyapunovOffsetProcess G μ sig T) k ω +
        (riccatiScriptL G μ T k ω)ᵀ *ᵥ sig k ω := by
  simp [lyapunovOffsetProcess, thetaStep, riccatiTheta_def]

private theorem singleStepBoundedMatrix {μ : Measure Ω}
    {G : LinearQuadraticGame Ω mΩ N n m l}
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ} (k : Fin N)
    (hT : StronglyMeasurable[G.filtration k.succ] (T k.succ) ∧ MemLp (T k.succ) ∞ μ) :
    let Taux : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
      fun i ↦ if i = k.succ then T k.succ else 0
    IsBoundedStateMatrix G.filtration μ Taux := by
  intro Taux
  refine isBoundedStateMatrix_iff.mpr fun i ↦ ?_
  by_cases hi : i = k.succ
  · subst hi; simpa [Taux] using hT
  · have h0 : Taux i = 0 := ite_eq_right_iff.mpr fun h ↦ (hi h).elim
    rw [h0]
    exact ⟨stronglyMeasurable_const, MemLp.zero⟩

private theorem singleStepAdmissibleState {μ : Measure Ω}
    {G : LinearQuadraticGame Ω mΩ N n m l}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)} (k : Fin N)
    (hφ : StronglyMeasurable[G.filtration k.succ] (φ k.succ) ∧ MemLp (φ k.succ) 2 μ) :
    let φaux : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ) :=
      fun i ↦ if i = k.succ then φ k.succ else 0
    IsAdmissibleState G.filtration μ φaux := by
  intro φaux
  refine isAdmissibleState_iff.mpr fun i ↦ ?_
  by_cases hi : i = k.succ
  · subst hi; simpa [φaux] using hφ
  · have h0 : φaux i = 0 := ite_eq_right_iff.mpr fun h ↦ (hi h).elim
    rw [h0]
    exact ⟨stronglyMeasurable_const, MemLp.zero⟩

/-- Existence and `L∞`-adaptedness of `lyapunovProcess`. -/
theorem lyapunovProcess_isLyapunovProcess {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    (hK : IsBoundedFeedbackGain G.filtration μ K) :
    IsLyapunovProcess G μ K (lyapunovProcess G μ K) := by
  have hK' := isBoundedFeedbackGain_iff.mp hK
  refine isLyapunovProcess_iff.mpr
    ⟨?_, Filter.EventuallyEq.of_eq (funext (lyapunovProcess_last G μ K)),
      fun k ↦ Filter.EventuallyEq.of_eq (funext (lyapunovProcess_castSucc G μ K k))⟩
  refine isBoundedStateMatrix_iff.mpr fun k ↦ Fin.reverseInduction ?_ ?_ k
  · rw [funext (lyapunovProcess_last G μ K)]
    exact ⟨stronglyMeasurable_termWeightMat h22, memLp_top_termWeightMat h22⟩
  · intro j ih
    let T := lyapunovProcess G μ K
    let Taux : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
      fun i ↦ if i = j.succ then T j.succ else 0
    have hTaux := singleStepBoundedMatrix j ih
    have hD_eq : riccatiDelta G μ T j = riccatiDelta G μ Taux j := by
      funext ω; simp [riccatiDelta_def, Taux]
    have hL_eq : riccatiScriptL G μ T j = riccatiScriptL G μ Taux j := by
      funext ω; simp [riccatiScriptL_def, Taux]
    rw [funext (lyapunovProcess_castSucc G μ K j), hD_eq, hL_eq]
    exact ⟨(stronglyMeasurable_riccatiDelta h21 h22 Taux j).add
        (stronglyMeasurable_matrixMul
          (stronglyMeasurable_transpose (stronglyMeasurable_riccatiScriptL h21 h22 Taux j))
          (hK' j).1),
      (memLp_top_riccatiDelta hw h21 h22 hTaux j).add
        ((memLp_top_riccatiScriptL hw h21 h22 hTaux j).transpose_matrix.matrixMul_of_memLp_top
          (hK' j).2)⟩

/-- Existence and `L²`-adaptedness of `lyapunovOffsetProcess`. -/
theorem lyapunovOffsetProcess_isLyapunovOffsetProcess {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)} (hsig : IsAdmissibleProcess G.filtration μ sig)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    (hT : IsBoundedStateMatrix G.filtration μ T) :
    IsLyapunovOffsetProcess G μ sig T (lyapunovOffsetProcess G μ sig T) := by
  have hsig' := isAdmissibleProcess_iff.mp hsig
  refine isLyapunovOffsetProcess_iff.mpr
    ⟨?_, Filter.EventuallyEq.of_eq (funext (lyapunovOffsetProcess_last G μ sig T)),
      fun k ↦ Filter.EventuallyEq.of_eq (funext (lyapunovOffsetProcess_castSucc G μ sig T k))⟩
  refine isAdmissibleState_iff.mpr fun k ↦ Fin.reverseInduction ?_ ?_ k
  · rw [funext (lyapunovOffsetProcess_last G μ sig T)]
    exact ⟨stronglyMeasurable_termWeightVec h22, memLp_two_termWeightVec h22⟩
  · intro j ih
    let φ := lyapunovOffsetProcess G μ sig T
    let φaux : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ) :=
      fun i ↦ if i = j.succ then φ j.succ else 0
    have hφaux := singleStepAdmissibleState j ih
    have hTh_eq : riccatiTheta G μ T φ j = riccatiTheta G μ T φaux j := by
      funext ω; simp [riccatiTheta_def, φaux]
    rw [funext (lyapunovOffsetProcess_castSucc G μ sig T j), hTh_eq]
    exact ⟨(stronglyMeasurable_riccatiTheta h21 h22 T φaux j).add
        (stronglyMeasurable_mulVec
          (stronglyMeasurable_transpose (stronglyMeasurable_riccatiScriptL h21 h22 T j))
          (hsig' j).1),
      (memLp_two_riccatiTheta hw h21 h22 hT hφaux j).add
        ((memLp_top_riccatiScriptL hw h21 h22 hT j).transpose_matrix.mulVec_of_memLp_top_memLp_two
          (hsig' j).2)⟩

/-- Almost-sure uniqueness of solutions to `IsLyapunovProcess`. -/
theorem isLyapunovProcess_unique_ae {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l}
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {T T' : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    (hT : IsLyapunovProcess G μ K T) (hT' : IsLyapunovProcess G μ K T') :
    ∀ k : Fin (N + 1), T k =ᵐ[μ] T' k := by
  have ⟨_, hlast1, hstep1⟩ := isLyapunovProcess_iff.mp hT
  have ⟨_, hlast2, hstep2⟩ := isLyapunovProcess_iff.mp hT'
  intro k
  refine Fin.reverseInduction (hlast1.trans hlast2.symm) (fun j ih ↦ ?_) k
  have h0 := condExp_congr_ae (m := G.filtration j.castSucc) ih
  have h1 := condExp_congr_ae (m := G.filtration j.castSucc)
    (ih.mono fun ω hω ↦ congrArg (G.noise j ω • ·) hω)
  have h2 := condExp_congr_ae (m := G.filtration j.castSucc)
    (ih.mono fun ω hω ↦ congrArg ((G.noise j ω) ^ 2 • ·) hω)
  have hrhs : (fun ω ↦ riccatiDelta G μ T j ω + (riccatiScriptL G μ T j ω)ᵀ * K j ω) =ᵐ[μ]
      fun ω ↦ riccatiDelta G μ T' j ω + (riccatiScriptL G μ T' j ω)ᵀ * K j ω := by
    filter_upwards [h0, h1, h2] with ω hc0 hc1 hc2
    simp only [riccatiDelta_def, riccatiScriptL_def, hc0, hc1, hc2]
  exact (hstep1 j).trans (hrhs.trans (hstep2 j).symm)

/-- Almost-sure uniqueness of solutions to `IsLyapunovOffsetProcess` for a given `T`. -/
theorem isLyapunovOffsetProcess_unique_ae {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ φ' : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hφ : IsLyapunovOffsetProcess G μ sig T φ) (hφ' : IsLyapunovOffsetProcess G μ sig T φ') :
    ∀ k : Fin (N + 1), φ k =ᵐ[μ] φ' k := by
  have ⟨_, hlast1, hstep1⟩ := isLyapunovOffsetProcess_iff.mp hφ
  have ⟨_, hlast2, hstep2⟩ := isLyapunovOffsetProcess_iff.mp hφ'
  intro k
  refine Fin.reverseInduction (hlast1.trans hlast2.symm) (fun j ih ↦ ?_) k
  have h0 := condExp_congr_ae (m := G.filtration j.castSucc) ih
  have h1 := condExp_congr_ae (m := G.filtration j.castSucc)
    (ih.mono fun ω hω ↦ congrArg (G.noise j ω • ·) hω)
  have hrhs : (fun ω ↦ riccatiTheta G μ T φ j ω + (riccatiScriptL G μ T j ω)ᵀ *ᵥ sig j ω) =ᵐ[μ]
      fun ω ↦ riccatiTheta G μ T φ' j ω + (riccatiScriptL G μ T j ω)ᵀ *ᵥ sig j ω := by
    filter_upwards [h0, h1] with ω hc0 hc1
    simp only [riccatiTheta_def, hc0, hc1]
  exact (hstep1 j).trans (hrhs.trans (hstep2 j).symm)

/-- Stacked adjoint process associated with the closed-loop trajectory for initial state `ξ`. -/
noncomputable def closedLoopAdjoint (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) (ξ : Fin n → ℝ)
    (k : Fin (N + 1)) (ω : Ω) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (adjointProcess1 G μ (closedLoopState G K sig ξ) (closedLoopU G K sig ξ) k ω)
    (adjointProcess2 G μ (closedLoopState G K sig ξ) (closedLoopV G K sig ξ) k ω)

/-- Definitional unfolding of `closedLoopAdjoint`. -/
theorem closedLoopAdjoint_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) (ξ : Fin n → ℝ) (k : Fin (N + 1)) (ω : Ω) :
    closedLoopAdjoint G μ K sig ξ k ω =
      Sum.elim (adjointProcess1 G μ (closedLoopState G K sig ξ) (closedLoopU G K sig ξ) k ω)
        (adjointProcess2 G μ (closedLoopState G K sig ξ) (closedLoopV G K sig ξ) k ω) := by rfl

private theorem closedLoopState_succ_compact (G : LinearQuadraticGame Ω mΩ N n m l)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) (ξ : Fin n → ℝ) (k : Fin N) (ω : Ω) :
    closedLoopState G K sig ξ k.succ ω =
      G.A k ω *ᵥ closedLoopState G K sig ξ k.castSucc ω +
        lambda2 G k ω *ᵥ closedLoopControl G K sig ξ k ω + G.b k ω +
        G.noise k ω •
          (G.D k ω *ᵥ closedLoopState G K sig ξ k.castSucc ω +
            lambda4 G k ω *ᵥ closedLoopControl G K sig ξ k ω + G.σ k ω) := by
  conv_lhs => rw [closedLoopState_eq_stateProcess G K sig ξ]
  rw [stateProcess_succ, ← stateStep_def, stateStep_eq_compact,
    sumElim_closedLoopU_closedLoopV, ← closedLoopState_eq_stateProcess G K sig ξ]

private theorem closedLoopAdjoint_condExp_ae {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    (hKs : IsAdmissibleClosedLoopStrategy G μ K sig) (ξ : Fin n → ℝ) (k : Fin N) :
    (μ[closedLoopAdjoint G μ K sig ξ k.succ | G.filtration k.castSucc] =ᵐ[μ] fun ω ↦
      Sum.elim
        (μ[adjointProcess1 G μ (closedLoopState G K sig ξ) (closedLoopU G K sig ξ) k.succ |
          G.filtration k.castSucc] ω)
        (μ[adjointProcess2 G μ (closedLoopState G K sig ξ) (closedLoopV G K sig ξ) k.succ |
          G.filtration k.castSucc] ω)) ∧
    (μ[fun ω' ↦ G.noise k ω' • closedLoopAdjoint G μ K sig ξ k.succ ω' |
        G.filtration k.castSucc] =ᵐ[μ] fun ω ↦
      Sum.elim
        (μ[fun ω' ↦ G.noise k ω' •
          adjointProcess1 G μ (closedLoopState G K sig ξ) (closedLoopU G K sig ξ) k.succ ω' |
          G.filtration k.castSucc] ω)
        (μ[fun ω' ↦ G.noise k ω' •
          adjointProcess2 G μ (closedLoopState G K sig ξ) (closedLoopV G K sig ξ) k.succ ω' |
          G.filtration k.castSucc] ω)) := by
  have hx := closedLoopState_admissible hw h21 hKs ξ
  have hu := closedLoopU_admissible hw h21 hKs ξ
  have hv := closedLoopV_admissible hw h21 hKs ξ
  have hy1k := (isAdmissibleState_iff.mp
    (isAdjoint1Solution_iff.mp (adjointProcess1_isAdjoint1Solution hw h21 h22 hx hu)).1 k.succ).2
  have hy2k := (isAdmissibleState_iff.mp
    (isAdjoint2Solution_iff.mp (adjointProcess2_isAdjoint2Solution hw h21 h22 hx hv)).1 k.succ).2
  have hsmul : (fun ω' ↦ G.noise k ω' • closedLoopAdjoint G μ K sig ξ k.succ ω') =
      fun ω' ↦ Sum.elim
        (G.noise k ω' •
          adjointProcess1 G μ (closedLoopState G K sig ξ) (closedLoopU G K sig ξ) k.succ ω')
        (G.noise k ω' •
          adjointProcess2 G μ (closedLoopState G K sig ξ) (closedLoopV G K sig ξ) k.succ ω') := by
    funext ω' idx; cases idx <;> rfl
  refine ⟨condExp_sumElim_ae_eq (hy1k.integrable one_le_two) (hy2k.integrable one_le_two), ?_⟩
  rw [hsmul]
  exact condExp_sumElim_ae_eq
    ((hw.hasUnitCondVar k).integrable_smul_of_memLp_two hy1k)
    ((hw.hasUnitCondVar k).integrable_smul_of_memLp_two hy2k)

/-- Universal affine adjoint identity: for any initial state `ξ`, if `T` solves
`IsLyapunovProcess` and `φ` solves `IsLyapunovOffsetProcess`, then the stacked adjoint process of
`(closedLoopState G K sig ξ, closedLoopU, closedLoopV)` equals `T_k x_k + φ_k` almost surely at
every time step `k`. -/
theorem closedLoopAdjoint_ae_eq_affine {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    (hKs : IsAdmissibleClosedLoopStrategy G μ K sig)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hT : IsLyapunovProcess G μ K T) (hφ : IsLyapunovOffsetProcess G μ sig T φ)
    (ξ : Fin n → ℝ) :
    ∀ k : Fin (N + 1),
      closedLoopAdjoint G μ K sig ξ k =ᵐ[μ]
        fun ω ↦ T k ω *ᵥ closedLoopState G K sig ξ k ω + φ k ω := by
  have hx := closedLoopState_admissible hw h21 hKs ξ
  have hπ := closedLoopControl_admissible hw h21 hKs ξ
  have ⟨hT_bdd, hT_last, hT_step⟩ := isLyapunovProcess_iff.mp hT
  have ⟨hφ_adm, hφ_last, hφ_step⟩ := isLyapunovOffsetProcess_iff.mp hφ
  intro k
  refine Fin.reverseInduction ?_ (fun j ih ↦ ?_) k
  · filter_upwards [hT_last, hφ_last] with ω hTω hφω
    rw [closedLoopAdjoint_def, adjointProcess1_last, adjointProcess2_last, hTω, hφω,
      termWeightMat_mulVec, termWeightVec_def]
    ext idx; cases idx <;> rfl
  · have ⟨hce1, hce2⟩ := closedLoopAdjoint_condExp_ae hw h21 h22 hKs ξ j
    have hback_compact : closedLoopAdjoint G μ K sig ξ j.castSucc =ᵐ[μ] fun ω ↦
        (tildeA G j ω)ᵀ *ᵥ μ[closedLoopAdjoint G μ K sig ξ j.succ | G.filtration j.castSucc] ω +
          (tildeD G j ω)ᵀ *ᵥ
            μ[fun ω' ↦ G.noise j ω' • closedLoopAdjoint G μ K sig ξ j.succ ω' |
              G.filtration j.castSucc] ω +
          lambda5 G j ω *ᵥ closedLoopState G K sig ξ j.castSucc ω +
          (lambda6 G j ω)ᵀ *ᵥ closedLoopControl G K sig ξ j ω + vecLambda1 G j ω := by
      filter_upwards [hce1, hce2] with ω hc1 hc2
      rw [hc1, hc2, ← sumElim_closedLoopU_closedLoopV G K sig ξ j ω,
        tildeA_transpose_mulVec_elim, tildeD_transpose_mulVec_elim, lambda5_mulVec,
        lambda6_transpose_mulVec_elim, vecLambda1_def, closedLoopAdjoint_def,
        adjointProcess1_castSucc, adjointProcess2_castSucc, dHamiltonian1Dx_def,
        dHamiltonian2Dx_def]
      ext idx; cases idx <;> simp
    have hih_next : closedLoopAdjoint G μ K sig ξ j.succ =ᵐ[μ] fun ω ↦
        T j.succ ω *ᵥ
          (G.A j ω *ᵥ closedLoopState G K sig ξ j.castSucc ω +
            lambda2 G j ω *ᵥ closedLoopControl G K sig ξ j ω + G.b j ω +
            G.noise j ω •
              (G.D j ω *ᵥ closedLoopState G K sig ξ j.castSucc ω +
                lambda4 G j ω *ᵥ closedLoopControl G K sig ξ j ω + G.σ j ω)) +
          φ j.succ ω :=
      ih.mono fun ω hω ↦ by
        dsimp only at hω ⊢
        rw [hω, closedLoopState_succ_compact]
    have hce_ih0 := condExp_congr_ae (m := G.filtration j.castSucc) hih_next
    have hce_ih1 := condExp_congr_ae (m := G.filtration j.castSucc)
      (hih_next.mono fun ω hω ↦ congrArg (G.noise j ω • ·) hω)
    have hxk := isAdmissibleState_iff.mp hx j.castSucc
    have hπk := isAdmissibleProcess_iff.mp hπ j
    have hdec := adjoint_rhs_affine_ansatz_ae hw h21 hT_bdd hφ_adm j hxk.1 hxk.2 hπk.1 hπk.2
    filter_upwards [hback_compact, hce_ih0, hce_ih1, hdec, hT_step j, hφ_step j] with
      ω hb hc0 hc1 hd hTω hφω
    refine hb.trans ?_
    rw [hc0, hc1]
    refine hd.trans ?_
    have hTω' : T j.castSucc ω = riccatiDelta G μ T j ω + (riccatiScriptL G μ T j ω)ᵀ * K j ω :=
      hTω
    have hφω' : φ j.castSucc ω =
        riccatiTheta G μ T φ j ω + (riccatiScriptL G μ T j ω)ᵀ *ᵥ sig j ω := hφω
    change _ = T j.castSucc ω *ᵥ closedLoopState G K sig ξ j.castSucc ω + φ j.castSucc ω
    rw [closedLoopControl_def, hTω', hφω']
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    abel

/-- Universal stationarity-residual identity: under `IsLyapunovProcess` and
`IsLyapunovOffsetProcess`, the stacked Hamiltonian control gradient evaluated along the closed-loop
trajectory and `closedLoopAdjoint` equals
`(Γ(T_{k+1}) + Υ(T_{k+1}) K_k) x_k + (Φ(T_{k+1}, φ_{k+1}) + Υ(T_{k+1}) sig_k)` almost surely. -/
theorem closedLoopStationarity_ae_eq_affine {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    (hKs : IsAdmissibleClosedLoopStrategy G μ K sig)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hT : IsLyapunovProcess G μ K T) (hφ : IsLyapunovOffsetProcess G μ sig T φ)
    (ξ : Fin n → ℝ) (k : Fin N) :
    (fun ω ↦ Sum.elim
      (dHamiltonian1Du G μ k (closedLoopState G K sig ξ) (closedLoopU G K sig ξ)
        (adjointProcess1 G μ (closedLoopState G K sig ξ) (closedLoopU G K sig ξ)) ω)
      (dHamiltonian2Dv G μ k (closedLoopState G K sig ξ) (closedLoopV G K sig ξ)
        (adjointProcess2 G μ (closedLoopState G K sig ξ) (closedLoopV G K sig ξ)) ω)) =ᵐ[μ]
      fun ω ↦
        (riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) *ᵥ
          closedLoopState G K sig ξ k.castSucc ω +
        (riccatiPhi G μ T φ k ω + riccatiUpsilon G μ T k ω *ᵥ sig k ω) := by
  have hx := closedLoopState_admissible hw h21 hKs ξ
  have hπ := closedLoopControl_admissible hw h21 hKs ξ
  have ⟨hce1, hce2⟩ := closedLoopAdjoint_condExp_ae hw h21 h22 hKs ξ k
  have hstat_compact :
      (fun ω ↦ Sum.elim
        (dHamiltonian1Du G μ k (closedLoopState G K sig ξ) (closedLoopU G K sig ξ)
          (adjointProcess1 G μ (closedLoopState G K sig ξ) (closedLoopU G K sig ξ)) ω)
        (dHamiltonian2Dv G μ k (closedLoopState G K sig ξ) (closedLoopV G K sig ξ)
          (adjointProcess2 G μ (closedLoopState G K sig ξ) (closedLoopV G K sig ξ)) ω)) =ᵐ[μ]
      fun ω ↦
        (lambda1 G k ω)ᵀ *ᵥ μ[closedLoopAdjoint G μ K sig ξ k.succ | G.filtration k.castSucc] ω +
          (lambda3 G k ω)ᵀ *ᵥ
            μ[fun ω' ↦ G.noise k ω' • closedLoopAdjoint G μ K sig ξ k.succ ω' |
              G.filtration k.castSucc] ω +
          (lambda6 G k ω * stackId n) *ᵥ closedLoopState G K sig ξ k.castSucc ω +
          lambda7 G k ω *ᵥ closedLoopControl G K sig ξ k ω + vecLambda2 G k ω := by
    filter_upwards [hce1, hce2] with ω hc1 hc2
    rw [hc1, hc2, ← sumElim_closedLoopU_closedLoopV G K sig ξ k ω,
      lambda1_transpose_mulVec_elim, lambda3_transpose_mulVec_elim, lambda6_mul_stackId_mulVec,
      lambda7_mulVec_elim, vecLambda2_def, dHamiltonian1Du_def, dHamiltonian2Dv_def]
    ext idx; cases idx <;> simp
  have hadj_next : closedLoopAdjoint G μ K sig ξ k.succ =ᵐ[μ] fun ω ↦
      T k.succ ω *ᵥ
        (G.A k ω *ᵥ closedLoopState G K sig ξ k.castSucc ω +
          lambda2 G k ω *ᵥ closedLoopControl G K sig ξ k ω + G.b k ω +
          G.noise k ω •
            (G.D k ω *ᵥ closedLoopState G K sig ξ k.castSucc ω +
              lambda4 G k ω *ᵥ closedLoopControl G K sig ξ k ω + G.σ k ω)) +
        φ k.succ ω :=
    (closedLoopAdjoint_ae_eq_affine hw h21 h22 hKs hT hφ ξ k.succ).mono fun ω hω ↦ by
      dsimp only at hω ⊢
      rw [hω, closedLoopState_succ_compact]
  have hce_adj0 := condExp_congr_ae (m := G.filtration k.castSucc) hadj_next
  have hce_adj1 := condExp_congr_ae (m := G.filtration k.castSucc)
    (hadj_next.mono fun ω hω ↦ congrArg (G.noise k ω • ·) hω)
  have hxk := isAdmissibleState_iff.mp hx k.castSucc
  have hπk := isAdmissibleProcess_iff.mp hπ k
  have hdec := stationarity_lhs_affine_ansatz_ae hw h21 (isLyapunovProcess_iff.mp hT).1
    (isLyapunovOffsetProcess_iff.mp hφ).1 k hxk.1 hxk.2 hπk.1 hπk.2
  filter_upwards [hstat_compact, hce_adj0, hce_adj1, hdec] with ω hs hc0 hc1 hd
  refine hs.trans ?_
  rw [hc0, hc1]
  refine hd.trans ?_
  rw [closedLoopControl_def]
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  abel

end LyapunovEquations

/-! ### Section 3: Theorem 4.6 — sufficiency, projected iff, and invertible-transition necessity -/

section Theorem46

private theorem sumElim_ae_eq_zero_iff {α β : Type*} {μ : Measure Ω}
    {f : Ω → α → ℝ} {g : Ω → β → ℝ} :
    (fun ω ↦ Sum.elim (f ω) (g ω)) =ᵐ[μ] 0 ↔ f =ᵐ[μ] 0 ∧ g =ᵐ[μ] 0 := by
  constructor
  · intro h
    exact ⟨h.mono fun ω hω ↦ funext fun i ↦ congr_fun hω (Sum.inl i),
      h.mono fun ω hω ↦ funext fun j ↦ congr_fun hω (Sum.inr j)⟩
  · rintro ⟨hf, hg⟩
    filter_upwards [hf, hg] with ω h1 h2
    ext idx; cases idx
    · exact congr_fun h1 _
    · exact congr_fun h2 _

private theorem nash_iff_stationarity_residual_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G) (h23 : UniformConvexity G)
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    (hKs : IsAdmissibleClosedLoopStrategy G μ K sig)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hT : IsLyapunovProcess G μ K T) (hφ : IsLyapunovOffsetProcess G μ sig T φ)
    (ξ : Fin n → ℝ) :
    IsOpenLoopNashEquilibrium G μ ξ (closedLoopU G K sig ξ) (closedLoopV G K sig ξ) ↔
      ∀ k : Fin N,
        (fun ω ↦
          (riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) *ᵥ
            closedLoopState G K sig ξ k.castSucc ω +
          (riccatiPhi G μ T φ k ω + riccatiUpsilon G μ T k ω *ᵥ sig k ω)) =ᵐ[μ] 0 := by
  have hu := closedLoopU_admissible hw h21 hKs ξ
  have hv := closedLoopV_admissible hw h21 hKs ξ
  rw [isOpenLoopNashEquilibrium_iff_stationarity_adjointProcess hw h21 h22 h23 ξ hu hv,
    ← closedLoopState_eq_stateProcess G K sig ξ]
  have hcombine :
      ((∀ k : Fin N, dHamiltonian1Du G μ k (closedLoopState G K sig ξ) (closedLoopU G K sig ξ)
          (adjointProcess1 G μ (closedLoopState G K sig ξ) (closedLoopU G K sig ξ)) =ᵐ[μ] 0) ∧
        (∀ k : Fin N, dHamiltonian2Dv G μ k (closedLoopState G K sig ξ) (closedLoopV G K sig ξ)
          (adjointProcess2 G μ (closedLoopState G K sig ξ) (closedLoopV G K sig ξ)) =ᵐ[μ] 0)) ↔
      ∀ k : Fin N,
        (fun ω ↦ Sum.elim
          (dHamiltonian1Du G μ k (closedLoopState G K sig ξ) (closedLoopU G K sig ξ)
            (adjointProcess1 G μ (closedLoopState G K sig ξ) (closedLoopU G K sig ξ)) ω)
          (dHamiltonian2Dv G μ k (closedLoopState G K sig ξ) (closedLoopV G K sig ξ)
            (adjointProcess2 G μ (closedLoopState G K sig ξ) (closedLoopV G K sig ξ)) ω)) =ᵐ[μ]
          0 := by
    simp_rw [sumElim_ae_eq_zero_iff, forall_and]
  rw [hcombine]
  refine forall_congr' fun k ↦ ?_
  have hres := closedLoopStationarity_ae_eq_affine hw h21 h22 hKs hT hφ ξ k
  exact ⟨fun h ↦ hres.symm.trans h, fun h ↦ hres.trans h⟩

/-- Sufficiency of the backward Lyapunov and stationarity conditions: if `T` solves
`IsLyapunovProcess` with `Γ(T_{k+1}) + Υ(T_{k+1}) K_k = 0` a.s. and `φ` solves
`IsLyapunovOffsetProcess` with `Φ(T_{k+1}, φ_{k+1}) + Υ(T_{k+1}) sig_k = 0` a.s., then `(K, sig)`
is a closed-loop representation of open-loop Nash equilibria. -/
theorem isClosedLoopRepresentation_of_lyapunov {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G) (h23 : UniformConvexity G)
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    (hKs : IsAdmissibleClosedLoopStrategy G μ K sig)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hT : IsLyapunovProcess G μ K T) (hφ : IsLyapunovOffsetProcess G μ sig T φ)
    (hstatK : ∀ k : Fin N,
      (fun ω ↦ riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) =ᵐ[μ] 0)
    (hstatsig : ∀ k : Fin N,
      (fun ω ↦ riccatiPhi G μ T φ k ω + riccatiUpsilon G μ T k ω *ᵥ sig k ω) =ᵐ[μ] 0) :
    IsClosedLoopRepresentation G μ K sig := by
  refine isClosedLoopRepresentation_iff.mpr ⟨hKs, fun ξ ↦ ?_⟩
  rw [nash_iff_stationarity_residual_zero hw h21 h22 h23 hKs hT hφ ξ]
  intro k
  filter_upwards [hstatK k, hstatsig k] with ω h1 h2
  change (riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) *ᵥ
      closedLoopState G K sig ξ k.castSucc ω +
    (riccatiPhi G μ T φ k ω + riccatiUpsilon G μ T k ω *ᵥ sig k ω) = 0
  rw [h1, h2]
  simp

/-- Exact fixed-initial-time-`0` characterization of `IsClosedLoopRepresentation`: `(K, sig)` is a
closed-loop representation at initial time `0` if and only if the backward Lyapunov equations admit
solutions `(T, φ)` whose gain residual vanishes on the range of `closedLoopTransition` and whose
offset residual cancels the zero-initial-state contribution. -/
theorem isClosedLoopRepresentation_iff_projected_stationarity {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G) (h23 : UniformConvexity G)
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    (hKs : IsAdmissibleClosedLoopStrategy G μ K sig) :
    IsClosedLoopRepresentation G μ K sig ↔
      ∃ T φ,
        IsLyapunovProcess G μ K T ∧
        IsLyapunovOffsetProcess G μ sig T φ ∧
        (∀ k : Fin N,
          (fun ω ↦ (riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) *
            closedLoopTransition G K k.castSucc ω) =ᵐ[μ] 0) ∧
        (∀ k : Fin N,
          (fun ω ↦ (riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) *ᵥ
            closedLoopState G K sig 0 k.castSucc ω +
            (riccatiPhi G μ T φ k ω + riccatiUpsilon G μ T k ω *ᵥ sig k ω)) =ᵐ[μ] 0) := by
  constructor
  · intro hrep
    have ⟨hK, hsig⟩ := isAdmissibleClosedLoopStrategy_iff.mp hKs
    let T := lyapunovProcess G μ K
    have hT := lyapunovProcess_isLyapunovProcess hw h21 h22 hK
    let φ := lyapunovOffsetProcess G μ sig T
    have hφ := lyapunovOffsetProcess_isLyapunovOffsetProcess hw h21 h22 hsig
      (isLyapunovProcess_iff.mp hT).1
    have hxi : ∀ (ξ : Fin n → ℝ) (k : Fin N),
        (fun ω ↦
          (riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) *ᵥ
            closedLoopState G K sig ξ k.castSucc ω +
          (riccatiPhi G μ T φ k ω + riccatiUpsilon G μ T k ω *ᵥ sig k ω)) =ᵐ[μ] 0 :=
      fun ξ ↦ (nash_iff_stationarity_residual_zero hw h21 h22 h23 hKs hT hφ ξ).mp
        ((isClosedLoopRepresentation_iff.mp hrep).2 ξ)
    refine ⟨T, φ, hT, hφ, fun k ↦ ?_, fun k ↦ hxi 0 k⟩
    have hcol : ∀ j : Fin n,
        (fun ω ↦ ((riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) *
          closedLoopTransition G K k.castSucc ω) *ᵥ Pi.single j (1 : ℝ)) =ᵐ[μ] 0 := by
      intro j
      filter_upwards [hxi (Pi.single j 1) k, hxi 0 k] with ω hj h0
      have hj' : (riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) *ᵥ
          closedLoopState G K sig (Pi.single j 1) k.castSucc ω +
          (riccatiPhi G μ T φ k ω + riccatiUpsilon G μ T k ω *ᵥ sig k ω) = 0 := hj
      have h0' : (riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) *ᵥ
          closedLoopState G K sig 0 k.castSucc ω +
          (riccatiPhi G μ T φ k ω + riccatiUpsilon G μ T k ω *ᵥ sig k ω) = 0 := h0
      rw [closedLoopState_eq_transition_add_zero, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        add_assoc] at hj'
      exact add_right_cancel (hj'.trans (zero_add _).symm |>.trans (congrArg (0 + ·) h0'.symm))
    filter_upwards [Filter.eventually_all.mpr hcol] with ω hω
    ext i j
    have hij := congr_fun (hω j) i
    simpa [Matrix.mulVec_single, mul_one] using hij
  · rintro ⟨T, φ, hT, hφ, hproj, h0⟩
    refine isClosedLoopRepresentation_iff.mpr ⟨hKs, fun ξ ↦ ?_⟩
    rw [nash_iff_stationarity_residual_zero hw h21 h22 h23 hKs hT hφ ξ]
    intro k
    filter_upwards [hproj k, h0 k] with ω hp h0ω
    have hp' : (riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) *
        closedLoopTransition G K k.castSucc ω = 0 := hp
    change (riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) *ᵥ
        closedLoopState G K sig ξ k.castSucc ω +
      (riccatiPhi G μ T φ k ω + riccatiUpsilon G μ T k ω *ᵥ sig k ω) = 0
    rw [closedLoopState_eq_transition_add_zero, Matrix.mulVec_add, Matrix.mulVec_mulVec, hp',
      Matrix.zero_mulVec, zero_add]
    exact h0ω

/-- Lyapunov characterization of `IsClosedLoopRepresentation` under almost-sure invertibility of the
closed-loop transition matrix `closedLoopTransition G K k.castSucc`. -/
theorem isClosedLoopRepresentation_iff_lyapunov_of_isUnit_transition {μ : Measure Ω}
    [IsFiniteMeasure μ] {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G) (h23 : UniformConvexity G)
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    (hKs : IsAdmissibleClosedLoopStrategy G μ K sig)
    (htrans : ∀ k : Fin N, ∀ᵐ ω ∂μ, IsUnit (closedLoopTransition G K k.castSucc ω).det) :
    IsClosedLoopRepresentation G μ K sig ↔
      ∃ T φ,
        IsLyapunovProcess G μ K T ∧
        IsLyapunovOffsetProcess G μ sig T φ ∧
        (∀ k : Fin N,
          (fun ω ↦ riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) =ᵐ[μ] 0) ∧
        (∀ k : Fin N,
          (fun ω ↦ riccatiPhi G μ T φ k ω + riccatiUpsilon G μ T k ω *ᵥ sig k ω) =ᵐ[μ] 0) := by
  constructor
  · intro hrep
    rcases (isClosedLoopRepresentation_iff_projected_stationarity hw h21 h22 h23 hKs).mp hrep with
      ⟨T, φ, hT, hφ, hproj, h0⟩
    have hstatK : ∀ k : Fin N,
        (fun ω ↦ riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) =ᵐ[μ] 0 := by
      intro k
      filter_upwards [hproj k, htrans k] with ω hp hu_det
      let M := riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω
      let Ψ := closedLoopTransition G K k.castSucc ω
      have hp' : M * Ψ = 0 := hp
      change M = 0
      calc
        M = M * (Ψ * Ψ⁻¹) := by rw [Matrix.mul_nonsing_inv Ψ hu_det, Matrix.mul_one]
        _ = (M * Ψ) * Ψ⁻¹ := (Matrix.mul_assoc M Ψ Ψ⁻¹).symm
        _ = 0 := by rw [hp', Matrix.zero_mul]
    refine ⟨T, φ, hT, hφ, hstatK, fun k ↦ ?_⟩
    filter_upwards [hstatK k, h0 k] with ω hk h0ω
    have hk' : riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω = 0 := hk
    have h0ω' : (riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) *ᵥ
        closedLoopState G K sig 0 k.castSucc ω +
        (riccatiPhi G μ T φ k ω + riccatiUpsilon G μ T k ω *ᵥ sig k ω) = 0 := h0ω
    rwa [hk', Matrix.zero_mulVec, zero_add] at h0ω'
  · rintro ⟨T, φ, hT, hφ, hstatK, hstatsig⟩
    exact isClosedLoopRepresentation_of_lyapunov hw h21 h22 h23 hKs hT hφ hstatK hstatsig

end Theorem46

/-! ### Section 4: Sub-horizon time-consistent closed-loop representation and full equivalence -/

section SubhorizonRepresentation

/-- Sub-horizon restriction of `G` starting at stage `t : Fin (N + 1)`, forming a
`LinearQuadraticGame` of horizon `N - t.val`. -/
def subhorizonGame (G : LinearQuadraticGame Ω mΩ N n m l) (t : Fin (N + 1)) :
    LinearQuadraticGame Ω mΩ (N - t.val) n m l where
  filtration :=
    { seq := fun j ↦ G.filtration ⟨t.val + j.val, by omega⟩
      mono' := fun _ _ hij ↦ G.filtration.mono (Fin.mk_le_mk.mpr (Nat.add_le_add_left hij t.val))
      le' := fun j ↦ G.filtration.le ⟨t.val + j.val, by omega⟩ }
  noise j := G.noise ⟨t.val + j.val, by omega⟩
  A j := G.A ⟨t.val + j.val, by omega⟩
  B j := G.B ⟨t.val + j.val, by omega⟩
  C j := G.C ⟨t.val + j.val, by omega⟩
  D j := G.D ⟨t.val + j.val, by omega⟩
  E j := G.E ⟨t.val + j.val, by omega⟩
  F j := G.F ⟨t.val + j.val, by omega⟩
  b j := G.b ⟨t.val + j.val, by omega⟩
  σ j := G.σ ⟨t.val + j.val, by omega⟩
  Q j := G.Q ⟨t.val + j.val, by omega⟩
  L j := G.L ⟨t.val + j.val, by omega⟩
  R j := G.R ⟨t.val + j.val, by omega⟩
  G_N := G.G_N
  g_N := G.g_N
  q j := G.q ⟨t.val + j.val, by omega⟩
  ρ j := G.ρ ⟨t.val + j.val, by omega⟩
  P j := G.P ⟨t.val + j.val, by omega⟩
  M j := G.M ⟨t.val + j.val, by omega⟩
  S j := G.S ⟨t.val + j.val, by omega⟩
  H_N := G.H_N
  h_N := G.h_N
  p j := G.p ⟨t.val + j.val, by omega⟩
  θ j := G.θ ⟨t.val + j.val, by omega⟩

/-- Sub-horizon restriction of a stage-indexed process from stage `t : Fin (N + 1)`. -/
def shiftProcess {E : Type*} (t : Fin (N + 1)) (f : Fin N → Ω → E)
    (j : Fin (N - t.val)) : Ω → E :=
  f ⟨t.val + j.val, by omega⟩

/-- Definitional unfolding of `shiftProcess`. -/
theorem shiftProcess_def {E : Type*} (t : Fin (N + 1)) (f : Fin N → Ω → E)
    (j : Fin (N - t.val)) :
    shiftProcess t f j = f ⟨t.val + j.val, by omega⟩ := by rfl

/-- Sub-horizon restriction of a state-indexed process from stage `t : Fin (N + 1)`. -/
def shiftState {E : Type*} (t : Fin (N + 1)) (x : Fin (N + 1) → Ω → E)
    (j : Fin (N - t.val + 1)) : Ω → E :=
  x ⟨t.val + j.val, by omega⟩

/-- Definitional unfolding of `shiftState`. -/
theorem shiftState_def {E : Type*} (t : Fin (N + 1)) (x : Fin (N + 1) → Ω → E)
    (j : Fin (N - t.val + 1)) :
    shiftState t x j = x ⟨t.val + j.val, by omega⟩ := by rfl

/-- Sub-horizon closed-loop representation: `(K, sig)` is an admissible closed-loop strategy such
that from every intermediate initial time `t : Fin (N + 1)` and every initial state `ξ ∈ ℝⁿ`, the
restricted closed-loop controls form an open-loop Nash equilibrium of `subhorizonGame G t`. -/
def IsSubhorizonClosedLoopRepresentation (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) : Prop :=
  IsAdmissibleClosedLoopStrategy G μ K sig ∧
  ∀ (t : Fin (N + 1)) (ξ : Fin n → ℝ),
    IsOpenLoopNashEquilibrium (subhorizonGame G t) μ ξ
      (closedLoopU (subhorizonGame G t) (shiftProcess t K) (shiftProcess t sig) ξ)
      (closedLoopV (subhorizonGame G t) (shiftProcess t K) (shiftProcess t sig) ξ)

/-- Definitional unfolding of `IsSubhorizonClosedLoopRepresentation`. -/
theorem isSubhorizonClosedLoopRepresentation_def (G : LinearQuadraticGame Ω mΩ N n m l)
    (μ : Measure Ω) (K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ)
    (sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)) :
    IsSubhorizonClosedLoopRepresentation G μ K sig ↔
      IsAdmissibleClosedLoopStrategy G μ K sig ∧
      ∀ (t : Fin (N + 1)) (ξ : Fin n → ℝ),
        IsOpenLoopNashEquilibrium (subhorizonGame G t) μ ξ
          (closedLoopU (subhorizonGame G t) (shiftProcess t K) (shiftProcess t sig) ξ)
          (closedLoopV (subhorizonGame G t) (shiftProcess t K) (shiftProcess t sig) ξ) :=
  Iff.rfl

@[simp]
theorem isSubhorizonClosedLoopRepresentation_iff {G : LinearQuadraticGame Ω mΩ N n m l}
    {μ : Measure Ω} {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)} :
    IsSubhorizonClosedLoopRepresentation G μ K sig ↔
      IsAdmissibleClosedLoopStrategy G μ K sig ∧
      ∀ (t : Fin (N + 1)) (ξ : Fin n → ℝ),
        IsOpenLoopNashEquilibrium (subhorizonGame G t) μ ξ
          (closedLoopU (subhorizonGame G t) (shiftProcess t K) (shiftProcess t sig) ξ)
          (closedLoopV (subhorizonGame G t) (shiftProcess t K) (shiftProcess t sig) ξ) :=
  Iff.rfl

private theorem unitCondVarNoise_subhorizonGame {μ : Measure Ω}
    {G : LinearQuadraticGame Ω mΩ N n m l} (hw : UnitCondVarNoise μ G) (t : Fin (N + 1)) :
    UnitCondVarNoise μ (subhorizonGame G t) := by
  refine unitCondVarNoise_iff.mpr fun j ↦ ?_
  let idx : Fin N := ⟨t.val + j.val, by omega⟩
  have hk := unitCondVarNoise_iff.mp hw idx
  have hsucc : (⟨t.val + j.succ.val, by omega⟩ : Fin (N + 1)) = idx.succ :=
    Fin.ext (by simp [idx]; omega)
  have hcast : (⟨t.val + j.castSucc.val, by omega⟩ : Fin (N + 1)) = idx.castSucc := Fin.ext rfl
  change StronglyMeasurable[G.filtration ⟨t.val + j.succ.val, _⟩] (G.noise idx) ∧
    HasUnitCondVar μ (G.filtration ⟨t.val + j.castSucc.val, _⟩) (G.noise idx)
  rw [hsucc, hcast]
  exact hk

private theorem admissibleStateCoeffs_subhorizonGame {μ : Measure Ω}
    {G : LinearQuadraticGame Ω mΩ N n m l} (h21 : AdmissibleStateCoeffs μ G) (t : Fin (N + 1)) :
    AdmissibleStateCoeffs μ (subhorizonGame G t) :=
  admissibleStateCoeffs_iff.mpr fun j ↦ admissibleStateCoeffs_iff.mp h21 ⟨t.val + j.val, by omega⟩

private theorem admissibleCostCoeffs_subhorizonGame {μ : Measure Ω}
    {G : LinearQuadraticGame Ω mΩ N n m l} (h22 : AdmissibleCostCoeffs μ G) (t : Fin (N + 1)) :
    AdmissibleCostCoeffs μ (subhorizonGame G t) := by
  have ⟨hGN, hHN, hgN, hhN, hrun⟩ := admissibleCostCoeffs_iff.mp h22
  have hlast : (⟨t.val + (Fin.last (N - t.val)).val, by omega⟩ : Fin (N + 1)) = Fin.last N :=
    Fin.ext (by simp; omega)
  refine admissibleCostCoeffs_iff.mpr ⟨?_, ?_, ?_, ?_, fun j ↦ hrun ⟨t.val + j.val, by omega⟩⟩
  · change StronglyMeasurable[G.filtration ⟨t.val + (Fin.last (N - t.val)).val, _⟩] G.G_N ∧ _
    rwa [hlast]
  · change StronglyMeasurable[G.filtration ⟨t.val + (Fin.last (N - t.val)).val, _⟩] G.H_N ∧ _
    rwa [hlast]
  · change StronglyMeasurable[G.filtration ⟨t.val + (Fin.last (N - t.val)).val, _⟩] G.g_N ∧ _
    rwa [hlast]
  · change StronglyMeasurable[G.filtration ⟨t.val + (Fin.last (N - t.val)).val, _⟩] G.h_N ∧ _
    rwa [hlast]

private theorem uniformConvexity_subhorizonGame {G : LinearQuadraticGame Ω mΩ N n m l}
    (h23 : UniformConvexity G) (t : Fin (N + 1)) :
    UniformConvexity (subhorizonGame G t) := by
  rcases uniformConvexity_iff.mp h23 with ⟨δ, hδ, hterm, hrun⟩
  exact uniformConvexity_iff.mpr ⟨δ, hδ, hterm, fun j ω ↦ hrun ⟨t.val + j.val, by omega⟩ ω⟩

private theorem isAdmissibleClosedLoopStrategy_subhorizonGame {μ : Measure Ω}
    {G : LinearQuadraticGame Ω mΩ N n m l}
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    (hKs : IsAdmissibleClosedLoopStrategy G μ K sig) (t : Fin (N + 1)) :
    IsAdmissibleClosedLoopStrategy (subhorizonGame G t) μ
      (shiftProcess t K) (shiftProcess t sig) := by
  have ⟨hK, hsig⟩ := isAdmissibleClosedLoopStrategy_iff.mp hKs
  exact isAdmissibleClosedLoopStrategy_iff.mpr
    ⟨isBoundedFeedbackGain_iff.mpr fun j ↦
      isBoundedFeedbackGain_iff.mp hK ⟨t.val + j.val, by omega⟩,
     isAdmissibleProcess_iff.mpr fun j ↦
      isAdmissibleProcess_iff.mp hsig ⟨t.val + j.val, by omega⟩⟩

private theorem riccati_subhorizon_eq (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (t : Fin (N + 1)) (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (j : Fin (N - t.val)) (ω : Ω) :
    let idx : Fin N := ⟨t.val + j.val, by omega⟩
    riccatiDelta (subhorizonGame G t) μ (shiftState t T) j ω = riccatiDelta G μ T idx ω ∧
    riccatiScriptL (subhorizonGame G t) μ (shiftState t T) j ω = riccatiScriptL G μ T idx ω ∧
    riccatiGamma (subhorizonGame G t) μ (shiftState t T) j ω = riccatiGamma G μ T idx ω ∧
    riccatiUpsilon (subhorizonGame G t) μ (shiftState t T) j ω = riccatiUpsilon G μ T idx ω ∧
    riccatiTheta (subhorizonGame G t) μ (shiftState t T) (shiftState t φ) j ω =
      riccatiTheta G μ T φ idx ω ∧
    riccatiPhi (subhorizonGame G t) μ (shiftState t T) (shiftState t φ) j ω =
      riccatiPhi G μ T φ idx ω := by
  intro idx
  have hsucc : shiftState t T j.succ = T idx.succ := by
    rw [shiftState_def]; exact congrArg T (Fin.ext (by simp [idx]; omega))
  have hφsucc : shiftState t φ j.succ = φ idx.succ := by
    rw [shiftState_def]; exact congrArg φ (Fin.ext (by simp [idx]; omega))
  have hmk : (subhorizonGame G t).filtration j.castSucc = G.filtration idx.castSucc := rfl
  have hnoise : (subhorizonGame G t).noise j = G.noise idx := rfl
  have hl1 : lambda1 (subhorizonGame G t) j ω = lambda1 G idx ω := by
    rw [lambda1_def, lambda1_def]; rfl
  have hl2 : lambda2 (subhorizonGame G t) j ω = lambda2 G idx ω := by
    rw [lambda2_def, lambda2_def]; rfl
  have hl3 : lambda3 (subhorizonGame G t) j ω = lambda3 G idx ω := by
    rw [lambda3_def, lambda3_def]; rfl
  have hl4 : lambda4 (subhorizonGame G t) j ω = lambda4 G idx ω := by
    rw [lambda4_def, lambda4_def]; rfl
  have hl5 : lambda5 (subhorizonGame G t) j ω = lambda5 G idx ω := by
    rw [lambda5_def, lambda5_def]; rfl
  have hl6 : lambda6 (subhorizonGame G t) j ω = lambda6 G idx ω := by
    rw [lambda6_def, lambda6_def]; rfl
  have hl7 : lambda7 (subhorizonGame G t) j ω = lambda7 G idx ω := by
    rw [lambda7_def, lambda7_def]; rfl
  have htA : tildeA (subhorizonGame G t) j ω = tildeA G idx ω := by
    rw [tildeA_def, tildeA_def]; rfl
  have htD : tildeD (subhorizonGame G t) j ω = tildeD G idx ω := by
    rw [tildeD_def, tildeD_def]; rfl
  have hv1 : vecLambda1 (subhorizonGame G t) j ω = vecLambda1 G idx ω := by
    rw [vecLambda1_def, vecLambda1_def]; rfl
  have hv2 : vecLambda2 (subhorizonGame G t) j ω = vecLambda2 G idx ω := by
    rw [vecLambda2_def, vecLambda2_def]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [riccatiDelta_def, hsucc, hmk, hnoise, hl5, htA, htD]; rfl
  · simp only [riccatiScriptL_def, hsucc, hmk, hnoise, hl6, hl2, hl4, htA, htD]
  · simp only [riccatiGamma_def, hsucc, hmk, hnoise, hl6, hl1, hl3]; rfl
  · simp only [riccatiUpsilon_def, hsucc, hmk, hnoise, hl7, hl1, hl2, hl3, hl4]
  · simp only [riccatiTheta_def, hsucc, hφsucc, hmk, hnoise, hv1, htA, htD]; rfl
  · simp only [riccatiPhi_def, hsucc, hφsucc, hmk, hnoise, hv2, hl1, hl3]; rfl

private theorem isLyapunovProcess_shiftState {μ : Measure Ω}
    {G : LinearQuadraticGame Ω mΩ N n m l}
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    (hT : IsLyapunovProcess G μ K T) (t : Fin (N + 1)) :
    IsLyapunovProcess (subhorizonGame G t) μ (shiftProcess t K) (shiftState t T) := by
  have ⟨hT_bdd, hT_last, hT_step⟩ := isLyapunovProcess_iff.mp hT
  refine isLyapunovProcess_iff.mpr ⟨?_, ?_, fun j ↦ ?_⟩
  · exact isBoundedStateMatrix_iff.mpr fun j ↦
      isBoundedStateMatrix_iff.mp hT_bdd ⟨t.val + j.val, by omega⟩
  · have hlast : shiftState t T (Fin.last (N - t.val)) = T (Fin.last N) := by
      rw [shiftState_def]; exact congrArg T (Fin.ext (by simp; omega))
    have htw : termWeightMat (subhorizonGame G t) = termWeightMat G := by
      funext ω; rw [termWeightMat_def, termWeightMat_def]; rfl
    rw [hlast, htw]; exact hT_last
  · let idx : Fin N := ⟨t.val + j.val, by omega⟩
    have hcast : shiftState t T j.castSucc = T idx.castSucc := rfl
    rw [hcast]
    refine (hT_step idx).mono fun ω hω ↦ ?_
    have hric := riccati_subhorizon_eq G μ t T 0 j ω
    dsimp only at hω ⊢
    rw [hric.1, hric.2.1, shiftProcess_def]
    exact hω

private theorem isLyapunovOffsetProcess_shiftState {μ : Measure Ω}
    {G : LinearQuadraticGame Ω mΩ N n m l}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hφ : IsLyapunovOffsetProcess G μ sig T φ) (t : Fin (N + 1)) :
    IsLyapunovOffsetProcess (subhorizonGame G t) μ (shiftProcess t sig)
      (shiftState t T) (shiftState t φ) := by
  have ⟨hφ_adm, hφ_last, hφ_step⟩ := isLyapunovOffsetProcess_iff.mp hφ
  refine isLyapunovOffsetProcess_iff.mpr ⟨?_, ?_, fun j ↦ ?_⟩
  · exact isAdmissibleState_iff.mpr fun j ↦
      isAdmissibleState_iff.mp hφ_adm ⟨t.val + j.val, by omega⟩
  · have hlast : shiftState t φ (Fin.last (N - t.val)) = φ (Fin.last N) := by
      rw [shiftState_def]; exact congrArg φ (Fin.ext (by simp; omega))
    have htw : termWeightVec (subhorizonGame G t) = termWeightVec G := by
      funext ω; rw [termWeightVec_def, termWeightVec_def]; rfl
    rw [hlast, htw]; exact hφ_last
  · let idx : Fin N := ⟨t.val + j.val, by omega⟩
    have hcast : shiftState t φ j.castSucc = φ idx.castSucc := rfl
    rw [hcast]
    refine (hφ_step idx).mono fun ω hω ↦ ?_
    have hric := riccati_subhorizon_eq G μ t T φ j ω
    dsimp only at hω ⊢
    rw [hric.2.2.2.2.1, hric.2.1, shiftProcess_def]
    exact hω

/-- Lyapunov characterization of sub-horizon time-consistent closed-loop representations:
`IsSubhorizonClosedLoopRepresentation G μ K sig` holds if and only if the backward Lyapunov
equations admit solutions `(T, φ)` satisfying the unprojected stationarity conditions
`Γ(T_{k+1}) + Υ(T_{k+1}) K_k = 0` and `Φ(T_{k+1}, φ_{k+1}) + Υ(T_{k+1}) sig_k = 0` almost surely
for every `k : Fin N`. -/
theorem isSubhorizonClosedLoopRepresentation_iff_lyapunov {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G) (h23 : UniformConvexity G)
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    (hKs : IsAdmissibleClosedLoopStrategy G μ K sig) :
    IsSubhorizonClosedLoopRepresentation G μ K sig ↔
      ∃ T φ,
        IsLyapunovProcess G μ K T ∧
        IsLyapunovOffsetProcess G μ sig T φ ∧
        (∀ k : Fin N,
          (fun ω ↦ riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) =ᵐ[μ] 0) ∧
        (∀ k : Fin N,
          (fun ω ↦ riccatiPhi G μ T φ k ω + riccatiUpsilon G μ T k ω *ᵥ sig k ω) =ᵐ[μ] 0) := by
  constructor
  · intro hsub
    have ⟨hK, hsig⟩ := isAdmissibleClosedLoopStrategy_iff.mp hKs
    let T := lyapunovProcess G μ K
    have hT := lyapunovProcess_isLyapunovProcess hw h21 h22 hK
    let φ := lyapunovOffsetProcess G μ sig T
    have hφ := lyapunovOffsetProcess_isLyapunovOffsetProcess hw h21 h22 hsig
      (isLyapunovProcess_iff.mp hT).1
    have hboth : ∀ k : Fin N,
        ((fun ω ↦ riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) =ᵐ[μ] 0) ∧
        ((fun ω ↦ riccatiPhi G μ T φ k ω + riccatiUpsilon G μ T k ω *ᵥ sig k ω) =ᵐ[μ] 0) := by
      intro k
      let t : Fin (N + 1) := k.castSucc
      let j0 : Fin (N - t.val) := ⟨0, Nat.sub_pos_of_lt k.isLt⟩
      have hidx : (⟨t.val + j0.val, by omega⟩ : Fin N) = k := Fin.ext (by simp [t, j0])
      have hrep_t : IsClosedLoopRepresentation (subhorizonGame G t) μ
          (shiftProcess t K) (shiftProcess t sig) :=
        isClosedLoopRepresentation_iff.mpr
          ⟨isAdmissibleClosedLoopStrategy_subhorizonGame hKs t,
            (isSubhorizonClosedLoopRepresentation_iff.mp hsub).2 t⟩
      rcases (isClosedLoopRepresentation_iff_projected_stationarity
          (unitCondVarNoise_subhorizonGame hw t) (admissibleStateCoeffs_subhorizonGame h21 t)
          (admissibleCostCoeffs_subhorizonGame h22 t) (uniformConvexity_subhorizonGame h23 t)
          (isAdmissibleClosedLoopStrategy_subhorizonGame hKs t)).mp hrep_t with
        ⟨Tt, φt, hTt, hφt, hproj_t, h0_t⟩
      have hT_eq : ∀ r, Tt r =ᵐ[μ] shiftState t T r :=
        isLyapunovProcess_unique_ae hTt (isLyapunovProcess_shiftState hT t)
      have hTt_succ := hT_eq j0.succ
      have hφt_shift : IsLyapunovOffsetProcess (subhorizonGame G t) μ
          (shiftProcess t sig) (shiftState t T) φt := by
        have ⟨hadm, hlast, hstep⟩ := isLyapunovOffsetProcess_iff.mp hφt
        refine isLyapunovOffsetProcess_iff.mpr ⟨hadm, hlast, fun j ↦ ?_⟩
        have heq_j := hT_eq j.succ
        have hc0 := condExp_congr_ae (m := (subhorizonGame G t).filtration j.castSucc) heq_j
        have hc1 : μ[fun ω' ↦ (subhorizonGame G t).noise j ω' • Tt j.succ ω' |
            (subhorizonGame G t).filtration j.castSucc] =ᵐ[μ]
            μ[fun ω' ↦ (subhorizonGame G t).noise j ω' • shiftState t T j.succ ω' |
              (subhorizonGame G t).filtration j.castSucc] :=
          condExp_congr_ae (heq_j.mono fun ω hω ↦ by dsimp only; rw [hω])
        have hc2 : μ[fun ω' ↦ ((subhorizonGame G t).noise j ω') ^ 2 • Tt j.succ ω' |
            (subhorizonGame G t).filtration j.castSucc] =ᵐ[μ]
            μ[fun ω' ↦ ((subhorizonGame G t).noise j ω') ^ 2 • shiftState t T j.succ ω' |
              (subhorizonGame G t).filtration j.castSucc] :=
          condExp_congr_ae (heq_j.mono fun ω hω ↦ by dsimp only; rw [hω])
        filter_upwards [hstep j, hc0, hc1, hc2] with ω hs h0c h1c h2c
        exact hs.trans (by simp only [riccatiTheta_def, riccatiScriptL_def, h0c, h1c, h2c])
      have hφ_eq := isLyapunovOffsetProcess_unique_ae hφt_shift
        (isLyapunovOffsetProcess_shiftState hφ t) j0.succ
      have htc0 := condExp_congr_ae (m := (subhorizonGame G t).filtration j0.castSucc) hTt_succ
      have htc1 : μ[fun ω' ↦ (subhorizonGame G t).noise j0 ω' • Tt j0.succ ω' |
          (subhorizonGame G t).filtration j0.castSucc] =ᵐ[μ]
          μ[fun ω' ↦ (subhorizonGame G t).noise j0 ω' • shiftState t T j0.succ ω' |
            (subhorizonGame G t).filtration j0.castSucc] :=
        condExp_congr_ae (hTt_succ.mono fun ω hω ↦ by dsimp only; rw [hω])
      have htc2 : μ[fun ω' ↦ ((subhorizonGame G t).noise j0 ω') ^ 2 • Tt j0.succ ω' |
          (subhorizonGame G t).filtration j0.castSucc] =ᵐ[μ]
          μ[fun ω' ↦ ((subhorizonGame G t).noise j0 ω') ^ 2 • shiftState t T j0.succ ω' |
            (subhorizonGame G t).filtration j0.castSucc] :=
        condExp_congr_ae (hTt_succ.mono fun ω hω ↦ by dsimp only; rw [hω])
      have hφc0 := condExp_congr_ae (m := (subhorizonGame G t).filtration j0.castSucc) hφ_eq
      have hφc1 : μ[fun ω' ↦ (subhorizonGame G t).noise j0 ω' • φt j0.succ ω' |
          (subhorizonGame G t).filtration j0.castSucc] =ᵐ[μ]
          μ[fun ω' ↦ (subhorizonGame G t).noise j0 ω' • shiftState t φ j0.succ ω' |
            (subhorizonGame G t).filtration j0.castSucc] :=
        condExp_congr_ae (hφ_eq.mono fun ω hω ↦ by dsimp only; rw [hω])
      have hcast0 : j0.castSucc = 0 := Fin.ext rfl
      have hstatK_k :
          (fun ω ↦ riccatiGamma G μ T k ω + riccatiUpsilon G μ T k ω * K k ω) =ᵐ[μ] 0 := by
        filter_upwards [hproj_t j0, htc0, htc1, htc2] with ω hp h0c h1c h2c
        have hp' : (riccatiGamma (subhorizonGame G t) μ Tt j0 ω +
            riccatiUpsilon (subhorizonGame G t) μ Tt j0 ω * shiftProcess t K j0 ω) *
            closedLoopTransition (subhorizonGame G t) (shiftProcess t K) j0.castSucc ω = 0 := hp
        rw [hcast0, closedLoopTransition_zero, Matrix.mul_one,
          riccatiGamma_def, riccatiUpsilon_def, h0c, h1c, h2c,
          ← riccatiGamma_def, ← riccatiUpsilon_def] at hp'
        have hric := riccati_subhorizon_eq G μ t T φ j0 ω
        rwa [hric.2.2.1, hric.2.2.2.1, shiftProcess_def, hidx] at hp'
      refine ⟨hstatK_k, ?_⟩
      filter_upwards [h0_t j0, htc0, htc1, htc2, hφc0, hφc1] with ω h0ω h0c h1c h2c hp0 hp1
      have h0ω' : (riccatiGamma (subhorizonGame G t) μ Tt j0 ω +
          riccatiUpsilon (subhorizonGame G t) μ Tt j0 ω * shiftProcess t K j0 ω) *ᵥ
          closedLoopState (subhorizonGame G t) (shiftProcess t K) (shiftProcess t sig) 0
            j0.castSucc ω +
          (riccatiPhi (subhorizonGame G t) μ Tt φt j0 ω +
            riccatiUpsilon (subhorizonGame G t) μ Tt j0 ω *ᵥ shiftProcess t sig j0 ω) = 0 := h0ω
      rw [hcast0, closedLoopState_zero, Matrix.mulVec_zero, zero_add,
        riccatiPhi_def, riccatiUpsilon_def, h0c, h1c, h2c, hp0, hp1,
        ← riccatiPhi_def, ← riccatiUpsilon_def] at h0ω'
      have hric := riccati_subhorizon_eq G μ t T φ j0 ω
      rwa [hric.2.2.2.2.2, hric.2.2.2.1, shiftProcess_def, hidx] at h0ω'
    exact ⟨T, φ, hT, hφ, fun k ↦ (hboth k).1, fun k ↦ (hboth k).2⟩
  · rintro ⟨T, φ, hT, hφ, hstatK, hstatsig⟩
    refine isSubhorizonClosedLoopRepresentation_iff.mpr ⟨hKs, fun t ξ ↦ ?_⟩
    have hrep_t := isClosedLoopRepresentation_of_lyapunov
      (unitCondVarNoise_subhorizonGame hw t) (admissibleStateCoeffs_subhorizonGame h21 t)
      (admissibleCostCoeffs_subhorizonGame h22 t) (uniformConvexity_subhorizonGame h23 t)
      (isAdmissibleClosedLoopStrategy_subhorizonGame hKs t)
      (isLyapunovProcess_shiftState hT t) (isLyapunovOffsetProcess_shiftState hφ t)
      (fun j ↦ (hstatK ⟨t.val + j.val, by omega⟩).mono fun ω hω ↦ by
        have hric := riccati_subhorizon_eq G μ t T φ j ω
        dsimp only at hω ⊢
        rw [hric.2.2.1, hric.2.2.2.1, shiftProcess_def]
        exact hω)
      (fun j ↦ (hstatsig ⟨t.val + j.val, by omega⟩).mono fun ω hω ↦ by
        have hric := riccati_subhorizon_eq G μ t T φ j ω
        dsimp only at hω ⊢
        rw [hric.2.2.2.2.2, hric.2.2.2.1, shiftProcess_def]
        exact hω)
    exact (isClosedLoopRepresentation_iff.mp hrep_t).2 ξ

/-- Every sub-horizon closed-loop representation is in particular a closed-loop representation at
initial time `0`. -/
theorem IsSubhorizonClosedLoopRepresentation.isClosedLoopRepresentation {μ : Measure Ω}
    [IsFiniteMeasure μ] {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G) (h23 : UniformConvexity G)
    {K : Fin N → Ω → Matrix (Fin m ⊕ Fin l) (Fin n) ℝ}
    {sig : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    (hsub : IsSubhorizonClosedLoopRepresentation G μ K sig) :
    IsClosedLoopRepresentation G μ K sig := by
  have hKs := (isSubhorizonClosedLoopRepresentation_iff.mp hsub).1
  rcases (isSubhorizonClosedLoopRepresentation_iff_lyapunov hw h21 h22 h23 hKs).mp hsub with
    ⟨T, φ, hT, hφ, hstatK, hstatsig⟩
  exact isClosedLoopRepresentation_of_lyapunov hw h21 h22 h23 hKs hT hφ hstatK hstatsig

end SubhorizonRepresentation

end Papers.arxiv_2410_01741
