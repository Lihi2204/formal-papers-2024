module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, Zhi-Quan Luo, "Prior-dependent
   analysis of posterior sampling reinforcement learning with function approximation",
   arXiv:2403.11175 (v1), https://arxiv.org/abs/2403.11175v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2403_11175.MDP
public import Papers.arxiv_2403_11175.PosteriorVariance

/-!
# Posterior Sampling RL Process, Value-Augmented Histories, and Process Specification

Formalization in Lean with standard axioms of the multi-episode Posterior Sampling Reinforcement
Learning (PSRL) interaction process, observational and value-augmented histories, value-targeted
features and responses, posterior covariance matrices, and Bayesian regret definitions from
Yingru Li and Zhi-Quan Luo, *"Prior-dependent analysis of posterior sampling reinforcement learning
with function approximation"* (`arXiv:2403.11175v1`).

## Main declarations

- `Papers.arxiv_2403_11175.obsHist`, `Papers.arxiv_2403_11175.algHist`,
  `Papers.arxiv_2403_11175.augHist`, `Papers.arxiv_2403_11175.stageHist`:
  observational history $\mathcal{H}^o_\ell$, algorithmic randomness history $\mathcal{H}^u_\ell$,
  value-augmented episode history $\mathcal{H}_\ell$, and stage history $\mathcal{H}_{\ell, h}$.
- `Papers.arxiv_2403_11175.virtualVal`, `Papers.arxiv_2403_11175.estErr`,
  `Papers.arxiv_2403_11175.valueCorFeatHist`, `Papers.arxiv_2403_11175.responseHist`,
  `Papers.arxiv_2403_11175.postCovObs`, `Papers.arxiv_2403_11175.postCov`,
  `Papers.arxiv_2403_11175.stageVar`, `Papers.arxiv_2403_11175.clippedStageStdSq`,
  `Papers.arxiv_2403_11175.optExpectedVal`, `Papers.arxiv_2403_11175.episodeRegret`,
  `Papers.arxiv_2403_11175.bayesianRegret`:
  virtual value functions $\hat{V}_{\ell, h}$, estimation error $\Delta_{\ell, h}$,
  value-correlated feature history $X_{\ell, h}$, response history $Y_{\ell, h+1}$, posterior
  covariance $\boldsymbol{\Gamma}_{\ell, h}$, conditional stage variance $\sigma_{\ell, h}^2$,
  clipped stage variance $\bar{\sigma}_{\ell, h}^2$, and Bayesian regret
  $\mathfrak{B}\Re(\mathrm{prior}, \mathrm{alg}, L)$.
- `Papers.arxiv_2403_11175.IsLinearMixturePSRL`: primitive mathematical specification of a
  multi-episode PSRL process on a time-inhomogeneous linear mixture MDP.

## Source correspondence

- `sections/pre.tex`:
  - Observational and algorithmic histories, Bayesian regret, and :
    `obsHist`, `algHist`, `postCovObs`, `bayesianRegret`, `IsLinearMixturePSRL`.
- `sections/analysis_perspective.tex`:
  - Value-augmented histories $\mathcal{H}_\ell, \mathcal{H}_{\ell, h}$: `augHist`, `stageHist`.
  -  & :
    `valueCorFeatHist`, `responseHist`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_11175

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace MatrixOrder

section PSRLDefinitions

/-- Episode-`ℓ` observational trajectory tuple $(s_\ell, a_\ell)$. -/
def obsEpMap {S A Ω : Type*} {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (ℓ : Fin L) (ω : Ω) : (Fin (H + 1) → S) × (Fin H → A) :=
  (fun j ↦ s ℓ j ω, fun h ↦ a ℓ h ω)

/-- Definitional unfolding of `obsEpMap`. -/
lemma obsEpMap_def {S A Ω : Type*} {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (ℓ : Fin L) (ω : Ω) :
    obsEpMap s a ℓ ω = (fun j ↦ s ℓ j ω, fun h ↦ a ℓ h ω) := rfl

/-- Observational history map $\mathcal{H}^o_k = (O_{0, H}, \ldots, O_{k-1, H})$ before episode
`k : Fin (L + 1)`. -/
def obsHistMap {S A Ω : Type*} {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (k : Fin (L + 1)) (ω : Ω) : (i : Fin k.1) → (Fin (H + 1) → S) × (Fin H → A) :=
  fun i ↦ obsEpMap s a ⟨i.1, lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp k.2)⟩ ω

/-- Definitional unfolding of `obsHistMap`. -/
lemma obsHistMap_def {S A Ω : Type*} {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (k : Fin (L + 1)) (ω : Ω) :
    obsHistMap s a k ω =
      fun i ↦ obsEpMap s a ⟨i.1, lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp k.2)⟩ ω := rfl

/-- Observational history $\sigma$-algebra $\sigma(\mathcal{H}^o_k)$ before episode `k`. -/
@[instance_reducible]
def obsHist {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (k : Fin (L + 1)) : MeasurableSpace Ω :=
  MeasurableSpace.comap (obsHistMap s a k) inferInstance

/-- Definitional unfolding of `obsHist`. -/
lemma obsHist_def {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (k : Fin (L + 1)) :
    obsHist s a k = MeasurableSpace.comap (obsHistMap s a k) inferInstance := rfl

/-- Algorithmic randomness history map $\mathcal{H}^u_k = (U_0, \ldots, U_{k-1})$ before episode
`k : Fin (L + 1)`. -/
def algHistMap {Ω 𝒰 : Type*} {L : ℕ}
    (U : Fin L → Ω → 𝒰) (k : Fin (L + 1)) (ω : Ω) : (i : Fin k.1) → 𝒰 :=
  fun i ↦ U ⟨i.1, lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp k.2)⟩ ω

/-- Definitional unfolding of `algHistMap`. -/
lemma algHistMap_def {Ω 𝒰 : Type*} {L : ℕ}
    (U : Fin L → Ω → 𝒰) (k : Fin (L + 1)) (ω : Ω) :
    algHistMap U k ω = fun i ↦ U ⟨i.1, lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp k.2)⟩ ω := rfl

/-- Algorithmic randomness history $\sigma$-algebra $\sigma(\mathcal{H}^u_k)$ before episode `k`.
-/
@[instance_reducible]
def algHist {Ω 𝒰 : Type*} [MeasurableSpace 𝒰] {L : ℕ}
    (U : Fin L → Ω → 𝒰) (k : Fin (L + 1)) : MeasurableSpace Ω :=
  MeasurableSpace.comap (algHistMap U k) inferInstance

/-- Definitional unfolding of `algHist`. -/
lemma algHist_def {Ω 𝒰 : Type*} [MeasurableSpace 𝒰] {L : ℕ}
    (U : Fin L → Ω → 𝒰) (k : Fin (L + 1)) :
    algHist U k = MeasurableSpace.comap (algHistMap U k) inferInstance := rfl

/-- Single-stage value-augmented tuple $(s_{\ell, j}, a_{\ell, j}, \hat{V}_{\ell, j+1})$ at stage
`j : Fin (H + 1)`, using `Sum.inl ()` for the terminal dummy action at $j = H$. -/
def stageStepMap {S A Ω 𝒱 : Type*} {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (j : Fin (H + 1)) (ω : Ω) : S × (Unit ⊕ A) × 𝒱 :=
  (s ℓ j ω,
    if hj : j.1 < H then Sum.inr (a ℓ ⟨j.1, hj⟩ ω) else Sum.inl (),
    Vhat ℓ j.succ ω)

/-- Definitional unfolding of `stageStepMap`. -/
lemma stageStepMap_def {S A Ω 𝒱 : Type*} {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (j : Fin (H + 1)) (ω : Ω) :
    stageStepMap s a Vhat ℓ j ω =
      (s ℓ j ω, if hj : j.1 < H then Sum.inr (a ℓ ⟨j.1, hj⟩ ω) else Sum.inl (),
        Vhat ℓ j.succ ω) := rfl

/-- Value-augmented observation map $\hat{O}_{\ell, h}$ up to stage `h : Fin (H + 1)` in episode
`ℓ`. -/
def stageObsMap {S A Ω 𝒱 : Type*} {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (h : Fin (H + 1)) (ω : Ω) : (j : Fin (h.1 + 1)) → S × (Unit ⊕ A) × 𝒱 :=
  fun j ↦ stageStepMap s a Vhat ℓ
    ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_succ (Nat.lt_succ_iff.mp h.2))⟩ ω

/-- Definitional unfolding of `stageObsMap`. -/
lemma stageObsMap_def {S A Ω 𝒱 : Type*} {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (h : Fin (H + 1)) (ω : Ω) :
    stageObsMap s a Vhat ℓ h ω =
      fun j ↦ stageStepMap s a Vhat ℓ
        ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_succ (Nat.lt_succ_iff.mp h.2))⟩ ω := rfl

/-- Value-augmented episode tuple $(\pi_\ell, \hat{O}_{\ell, H})$ for episode `ℓ`. -/
def augEpMap {S A Ω Pol 𝒱 : Type*} {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (ω : Ω) : Pol × ((j : Fin (H + 1)) → S × (Unit ⊕ A) × 𝒱) :=
  (π ℓ ω, stageObsMap s a Vhat ℓ (Fin.last H) ω)

/-- Definitional unfolding of `augEpMap`. -/
lemma augEpMap_def {S A Ω Pol 𝒱 : Type*} {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (ω : Ω) :
    augEpMap s a π Vhat ℓ ω = (π ℓ ω, stageObsMap s a Vhat ℓ (Fin.last H) ω) := rfl

/-- Value-augmented history map $\mathcal{H}_k = (\pi_0, \hat{O}_{0, H}, \ldots, \pi_{k-1},
\hat{O}_{k-1, H})$ before episode `k : Fin (L + 1)`. -/
def augHistMap {S A Ω Pol 𝒱 : Type*} {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (k : Fin (L + 1)) (ω : Ω) :
    (i : Fin k.1) → Pol × ((j : Fin (H + 1)) → S × (Unit ⊕ A) × 𝒱) :=
  fun i ↦ augEpMap s a π Vhat ⟨i.1, lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp k.2)⟩ ω

/-- Definitional unfolding of `augHistMap`. -/
lemma augHistMap_def {S A Ω Pol 𝒱 : Type*} {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (k : Fin (L + 1)) (ω : Ω) :
    augHistMap s a π Vhat k ω =
      fun i ↦ augEpMap s a π Vhat ⟨i.1, lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp k.2)⟩ ω := rfl

/-- Value-augmented history $\sigma$-algebra $\sigma(\mathcal{H}_k)$ before episode `k`. -/
@[instance_reducible]
def augHist {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (k : Fin (L + 1)) : MeasurableSpace Ω :=
  MeasurableSpace.comap (augHistMap s a π Vhat k) inferInstance

/-- Definitional unfolding of `augHist`. -/
lemma augHist_def {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (k : Fin (L + 1)) :
    augHist s a π Vhat k = MeasurableSpace.comap (augHistMap s a π Vhat k) inferInstance := rfl

/-- Stage-level value-augmented history map $\mathcal{H}_{\ell, h} = (\mathcal{H}_\ell, \pi_\ell,
\hat{O}_{\ell, h})$ up to stage `h : Fin (H + 1)` in episode `ℓ`. -/
def stageHistMap {S A Ω Pol 𝒱 : Type*} {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (h : Fin (H + 1)) (ω : Ω) :
    ((i : Fin ℓ.1) → Pol × ((j : Fin (H + 1)) → S × (Unit ⊕ A) × 𝒱)) ×
      Pol × ((j : Fin (h.1 + 1)) → S × (Unit ⊕ A) × 𝒱) :=
  (augHistMap s a π Vhat ℓ.castSucc ω, π ℓ ω, stageObsMap s a Vhat ℓ h ω)

/-- Definitional unfolding of `stageHistMap`. -/
lemma stageHistMap_def {S A Ω Pol 𝒱 : Type*} {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (h : Fin (H + 1)) (ω : Ω) :
    stageHistMap s a π Vhat ℓ h ω =
      (augHistMap s a π Vhat ℓ.castSucc ω, π ℓ ω, stageObsMap s a Vhat ℓ h ω) := rfl

/-- Stage-level value-augmented history $\sigma$-algebra $\sigma(\mathcal{H}_{\ell, h})$. -/
@[instance_reducible]
def stageHist {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (h : Fin (H + 1)) : MeasurableSpace Ω :=
  MeasurableSpace.comap (stageHistMap s a π Vhat ℓ h) inferInstance

/-- Definitional unfolding of `stageHist`. -/
lemma stageHist_def {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (h : Fin (H + 1)) :
    stageHist s a π Vhat ℓ h =
      MeasurableSpace.comap (stageHistMap s a π Vhat ℓ h) inferInstance := rfl

/-- Initial observational history $\mathcal{H}^o_0$ is trivial ($\bot$). -/
@[simp]
lemma obsHist_zero {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A) :
    obsHist s a 0 = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro _ ⟨U, _, rfl⟩
  have hempty : IsEmpty (Fin (0 : Fin (L + 1)).1) := Fin.isEmpty
  have hsub : Subsingleton ((i : Fin (0 : Fin (L + 1)).1) → (Fin (H + 1) → S) × (Fin H → A)) :=
    ⟨fun f g ↦ funext fun i ↦ hempty.elim i⟩
  rcases (Set.subsingleton_of_subsingleton (s := U)).eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · simp only [Set.preimage_empty]
    exact @MeasurableSet.empty Ω ⊥
  · have huniv : obsHistMap s a 0 ⁻¹' {x} = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact Subsingleton.elim (obsHistMap s a 0 ω) x
    rw [huniv]; exact MeasurableSet.univ

/-- Initial algorithmic history $\mathcal{H}^u_0$ is trivial ($\bot$). -/
@[simp]
lemma algHist_zero {Ω 𝒰 : Type*} [MeasurableSpace 𝒰] {L : ℕ} (U : Fin L → Ω → 𝒰) :
    algHist U 0 = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro _ ⟨S₀, _, rfl⟩
  have hempty : IsEmpty (Fin (0 : Fin (L + 1)).1) := Fin.isEmpty
  have hsub : Subsingleton ((i : Fin (0 : Fin (L + 1)).1) → 𝒰) :=
    ⟨fun f g ↦ funext fun i ↦ hempty.elim i⟩
  rcases (Set.subsingleton_of_subsingleton (s := S₀)).eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · simp only [Set.preimage_empty]
    exact @MeasurableSet.empty Ω ⊥
  · have huniv : algHistMap U 0 ⁻¹' {x} = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact Subsingleton.elim (algHistMap U 0 ω) x
    rw [huniv]; exact MeasurableSet.univ

/-- Initial value-augmented history $\mathcal{H}_0$ is trivial ($\bot$). -/
@[simp]
lemma augHist_zero {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱) :
    augHist s a π Vhat 0 = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro _ ⟨U, _, rfl⟩
  have hempty : IsEmpty (Fin (0 : Fin (L + 1)).1) := Fin.isEmpty
  have hsub : Subsingleton
      ((i : Fin (0 : Fin (L + 1)).1) → Pol × ((j : Fin (H + 1)) → S × (Unit ⊕ A) × 𝒱)) :=
    ⟨fun f g ↦ funext fun i ↦ hempty.elim i⟩
  rcases (Set.subsingleton_of_subsingleton (s := U)).eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · simp only [Set.preimage_empty]
    exact @MeasurableSet.empty Ω ⊥
  · have huniv : augHistMap s a π Vhat 0 ⁻¹' {x} = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact Subsingleton.elim (augHistMap s a π Vhat 0 ω) x
    rw [huniv]; exact MeasurableSet.univ

/-- Observational history $\mathcal{H}^o_k$ is a sub-$\sigma$-algebra of the ambient space. -/
lemma obsHist_le {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] {L H : ℕ}
    {s : Fin L → Fin (H + 1) → Ω → S} {a : Fin L → Fin H → Ω → A}
    (hs : ∀ ℓ j, Measurable (s ℓ j)) (ha : ∀ ℓ h, Measurable (a ℓ h))
    (k : Fin (L + 1)) : obsHist s a k ≤ m₀ := by
  refine Measurable.comap_le (Measurable.of_eval fun i ↦ ?_)
  exact (Measurable.of_eval fun j ↦ hs _ j).prodMk (Measurable.of_eval fun h ↦ ha _ h)

/-- Algorithmic history $\mathcal{H}^u_k$ is a sub-$\sigma$-algebra of the ambient space. -/
lemma algHist_le {Ω 𝒰 : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace 𝒰] {L : ℕ}
    {U : Fin L → Ω → 𝒰} (hU : ∀ ℓ, Measurable (U ℓ)) (k : Fin (L + 1)) :
    algHist U k ≤ m₀ :=
  Measurable.comap_le (Measurable.of_eval fun _ ↦ hU _)

/-- Value-augmented history $\mathcal{H}_k$ is a sub-$\sigma$-algebra of the ambient space. -/
lemma augHist_le {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    {s : Fin L → Fin (H + 1) → Ω → S} {a : Fin L → Fin H → Ω → A}
    {π : Fin L → Ω → Pol} {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    (hs : ∀ ℓ j, Measurable (s ℓ j)) (ha : ∀ ℓ h, Measurable (a ℓ h))
    (hπ : ∀ ℓ, Measurable (π ℓ)) (hVhat : ∀ ℓ j, Measurable (Vhat ℓ j))
    (k : Fin (L + 1)) : augHist s a π Vhat k ≤ m₀ := by
  refine Measurable.comap_le (Measurable.of_eval fun i ↦ ?_)
  refine (hπ _).prodMk (Measurable.of_eval fun j ↦ ?_)
  refine (hs _ _).prodMk (Measurable.prodMk ?_ (hVhat _ _))
  by_cases hj : j.1 < H
  · simp only [hj, ↓reduceDIte]
    exact measurable_inr.comp (ha _ _)
  · simp only [hj, ↓reduceDIte]
    exact measurable_const

/-- Stage history $\mathcal{H}_{\ell, h}$ is a sub-$\sigma$-algebra of the ambient space. -/
lemma stageHist_le {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    {s : Fin L → Fin (H + 1) → Ω → S} {a : Fin L → Fin H → Ω → A}
    {π : Fin L → Ω → Pol} {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    (hs : ∀ ℓ j, Measurable (s ℓ j)) (ha : ∀ ℓ h, Measurable (a ℓ h))
    (hπ : ∀ ℓ, Measurable (π ℓ)) (hVhat : ∀ ℓ j, Measurable (Vhat ℓ j))
    (ℓ : Fin L) (h : Fin (H + 1)) : stageHist s a π Vhat ℓ h ≤ m₀ := by
  refine Measurable.comap_le ?_
  have h1 : Measurable (augHistMap s a π Vhat ℓ.castSucc) :=
    (comap_measurable _).mono (augHist_le hs ha hπ hVhat ℓ.castSucc) le_rfl
  refine h1.prodMk ((hπ ℓ).prodMk (Measurable.of_eval fun j ↦ ?_))
  refine (hs _ _).prodMk (Measurable.prodMk ?_ (hVhat _ _))
  by_cases hj : j.1 < H
  · simp only [hj, ↓reduceDIte]
    exact measurable_inr.comp (ha _ _)
  · simp only [hj, ↓reduceDIte]
    exact measurable_const

/-- Monotonicity of observational histories $\mathcal{H}^o_{k_1} \le \mathcal{H}^o_{k_2}$ for
$k_1 \le k_2$. -/
lemma obsHist_mono {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    {k₁ k₂ : Fin (L + 1)} (hk : k₁ ≤ k₂) :
    obsHist s a k₁ ≤ obsHist s a k₂ := by
  let proj : ((i : Fin k₂.1) → (Fin (H + 1) → S) × (Fin H → A)) →
      ((i : Fin k₁.1) → (Fin (H + 1) → S) × (Fin H → A)) :=
    fun f i ↦ f ⟨i.1, lt_of_lt_of_le i.2 hk⟩
  have hproj : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have heq : obsHistMap s a k₁ = proj ∘ obsHistMap s a k₂ := rfl
  rw [obsHist, obsHist, heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hproj.comap_le

/-- Monotonicity of algorithmic histories $\mathcal{H}^u_{k_1} \le \mathcal{H}^u_{k_2}$ for
$k_1 \le k_2$. -/
lemma algHist_mono {Ω 𝒰 : Type*} [MeasurableSpace 𝒰] {L : ℕ}
    (U : Fin L → Ω → 𝒰) {k₁ k₂ : Fin (L + 1)} (hk : k₁ ≤ k₂) :
    algHist U k₁ ≤ algHist U k₂ := by
  let proj : ((i : Fin k₂.1) → 𝒰) → ((i : Fin k₁.1) → 𝒰) :=
    fun f i ↦ f ⟨i.1, lt_of_lt_of_le i.2 hk⟩
  have hproj : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have heq : algHistMap U k₁ = proj ∘ algHistMap U k₂ := rfl
  rw [algHist, algHist, heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hproj.comap_le

/-- Monotonicity of value-augmented histories $\mathcal{H}_{k_1} \le \mathcal{H}_{k_2}$ for
$k_1 \le k_2$. -/
lemma augHist_mono {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    {k₁ k₂ : Fin (L + 1)} (hk : k₁ ≤ k₂) :
    augHist s a π Vhat k₁ ≤ augHist s a π Vhat k₂ := by
  let proj : ((i : Fin k₂.1) → Pol × ((j : Fin (H + 1)) → S × (Unit ⊕ A) × 𝒱)) →
      ((i : Fin k₁.1) → Pol × ((j : Fin (H + 1)) → S × (Unit ⊕ A) × 𝒱)) :=
    fun f i ↦ f ⟨i.1, lt_of_lt_of_le i.2 hk⟩
  have hproj : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have heq : augHistMap s a π Vhat k₁ = proj ∘ augHistMap s a π Vhat k₂ := rfl
  rw [augHist, augHist, heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hproj.comap_le

/-- Episode history $\mathcal{H}_\ell$ is contained in stage history $\mathcal{H}_{\ell, h}$. -/
lemma augHist_le_stageHist {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (h : Fin (H + 1)) :
    augHist s a π Vhat ℓ.castSucc ≤ stageHist s a π Vhat ℓ h := by
  have heq : augHistMap s a π Vhat ℓ.castSucc = Prod.fst ∘ stageHistMap s a π Vhat ℓ h := rfl
  rw [augHist, stageHist, heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le

/-- Stage histories are monotone within an episode: $\mathcal{H}_{\ell, h_1} \le
\mathcal{H}_{\ell, h_2}$ for $h_1 \le h_2$. -/
lemma stageHist_mono {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) {h₁ h₂ : Fin (H + 1)} (hh : h₁ ≤ h₂) :
    stageHist s a π Vhat ℓ h₁ ≤ stageHist s a π Vhat ℓ h₂ := by
  let proj : (((i : Fin ℓ.1) → Pol × ((j : Fin (H + 1)) → S × (Unit ⊕ A) × 𝒱)) ×
      Pol × ((j : Fin (h₂.1 + 1)) → S × (Unit ⊕ A) × 𝒱)) →
      (((i : Fin ℓ.1) → Pol × ((j : Fin (H + 1)) → S × (Unit ⊕ A) × 𝒱)) ×
      Pol × ((j : Fin (h₁.1 + 1)) → S × (Unit ⊕ A) × 𝒱)) :=
    fun t ↦ (t.1, t.2.1, fun j ↦ t.2.2 ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_succ hh)⟩)
  have hproj : Measurable proj :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (Measurable.of_eval fun j ↦
        (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)))
  have heq : stageHistMap s a π Vhat ℓ h₁ = proj ∘ stageHistMap s a π Vhat ℓ h₂ := rfl
  rw [stageHist, stageHist, heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hproj.comap_le

/-- At the terminal stage $H$, $\mathcal{H}_{\ell, H} = \mathcal{H}_{\ell + 1}$. -/
lemma stageHist_last {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) :
    stageHist s a π Vhat ℓ (Fin.last H) = augHist s a π Vhat ℓ.succ := by
  let Ep := Pol × ((j : Fin (H + 1)) → S × (Unit ⊕ A) × 𝒱)
  let toSnoc : ((i : Fin ℓ.1) → Ep) × Ep → ((i : Fin ℓ.succ.1) → Ep) :=
    fun t i ↦ if hi : i.1 < ℓ.1 then t.1 ⟨i.1, hi⟩ else t.2
  let fromSnoc : ((i : Fin ℓ.succ.1) → Ep) → ((i : Fin ℓ.1) → Ep) × Ep :=
    fun f ↦ (fun i ↦ f ⟨i.1, Nat.lt_succ_of_lt i.2⟩, f ⟨ℓ.1, Nat.lt_succ_self ℓ.1⟩)
  have hto : Measurable toSnoc := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : i.1 < ℓ.1
    · simp only [toSnoc, dite_eq_left hi]
      exact (measurable_pi_apply (⟨i.1, hi⟩ : Fin ℓ.1)).comp measurable_fst
    · simp only [toSnoc, dite_eq_right hi]
      exact measurable_snd
  have hfrom : Measurable fromSnoc :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have h1 : augHistMap s a π Vhat ℓ.succ = toSnoc ∘ stageHistMap s a π Vhat ℓ (Fin.last H) := by
    funext ω i
    simp only [Function.comp_apply, augHistMap, augEpMap, stageHistMap, toSnoc]
    by_cases hi : i.1 < ℓ.1
    · rw [dite_eq_left hi]
    · rw [dite_eq_right hi]
      have hieq : i.1 = ℓ.1 := by have hi2 := i.2; change i.1 < ℓ.1 + 1 at hi2; omega
      have hfin : (⟨i.1, lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp ℓ.succ.2)⟩ : Fin L) = ℓ :=
        Fin.ext hieq
      rw [hfin]
  have h2 : stageHistMap s a π Vhat ℓ (Fin.last H) = fromSnoc ∘ augHistMap s a π Vhat ℓ.succ := by
    funext ω
    rfl
  refine le_antisymm ?_ ?_
  · rw [stageHist, augHist, h2, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hfrom.comap_le
  · rw [augHist, stageHist, h1, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hto.comap_le

/-- Observational history is a sub-$\sigma$-algebra of value-augmented history:
$\mathcal{H}^o_k \le \mathcal{H}_k$. -/
lemma obsHist_le_augHist {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (k : Fin (L + 1)) :
    obsHist s a k ≤ augHist s a π Vhat k := by
  by_cases hk0 : k.1 = 0
  · have hk_eq : k = 0 := Fin.ext hk0
    rw [hk_eq, obsHist_zero]
    exact bot_le
  by_cases hH : 0 < H
  · by_cases hA : Nonempty A
    · rcases hA with ⟨a₀⟩
      let projEp : Pol × ((j : Fin (H + 1)) → S × (Unit ⊕ A) × 𝒱) →
          (Fin (H + 1) → S) × (Fin H → A) :=
        fun ep ↦ (fun j ↦ (ep.2 j).1,
          fun h ↦ Sum.elim (fun _ ↦ a₀) id (ep.2 h.castSucc).2.1)
      have hprojEp : Measurable projEp :=
        (Measurable.of_eval fun j ↦
          measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)).prodMk
          (Measurable.of_eval fun h ↦
            (measurable_const.sumElim measurable_id).comp
              ((measurable_fst.comp measurable_snd).comp
                ((measurable_pi_apply h.castSucc).comp measurable_snd)))
      let proj : ((i : Fin k.1) → Pol × ((j : Fin (H + 1)) → S × (Unit ⊕ A) × 𝒱)) →
          ((i : Fin k.1) → (Fin (H + 1) → S) × (Fin H → A)) :=
        fun f i ↦ projEp (f i)
      have hproj : Measurable proj :=
        Measurable.of_eval fun i ↦ hprojEp.comp (measurable_pi_apply i)
      have heq : obsHistMap s a k = proj ∘ augHistMap s a π Vhat k := by
        funext ω i
        refine Prod.ext rfl (funext fun h ↦ ?_)
        simp [proj, projEp, augHistMap, augEpMap, stageObsMap, stageStepMap,
          obsHistMap, obsEpMap, Fin.val_castSucc]
      rw [obsHist, augHist, heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hproj.comap_le
    · rintro _ ⟨U, _, rfl⟩
      have hemp : obsHistMap s a k ⁻¹' U = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro _
        exact hA ⟨a ⟨0, by omega⟩ ⟨0, hH⟩ ω⟩
      rw [hemp]
      exact @MeasurableSet.empty Ω (augHist s a π Vhat k)
  · have hH0 : H = 0 := by omega
    subst hH0
    let projEp : Pol × ((j : Fin 1) → S × (Unit ⊕ A) × 𝒱) →
        (Fin 1 → S) × (Fin 0 → A) :=
      fun ep ↦ (fun j ↦ (ep.2 j).1, fun h ↦ Fin.elim0 h)
    have hprojEp : Measurable projEp :=
      (Measurable.of_eval fun j ↦
        measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)).prodMk
        (Measurable.of_eval fun h ↦ Fin.elim0 h)
    let proj : ((i : Fin k.1) → Pol × ((j : Fin 1) → S × (Unit ⊕ A) × 𝒱)) →
        ((i : Fin k.1) → (Fin 1 → S) × (Fin 0 → A)) :=
      fun f i ↦ projEp (f i)
    have hproj : Measurable proj :=
      Measurable.of_eval fun i ↦ hprojEp.comp (measurable_pi_apply i)
    have heq : obsHistMap s a k = proj ∘ augHistMap s a π Vhat k := by
      funext ω i
      refine Prod.ext rfl (funext fun h ↦ Fin.elim0 h)
    rw [obsHist, augHist, heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hproj.comap_le

/-- Value-augmented history is contained in the join of observational and algorithmic histories:
$\mathcal{H}_k \le \mathcal{H}^o_k \sqcup \mathcal{H}^u_k$. -/
lemma augHist_le_obsHist_sup_algHist {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (U : Fin L → Ω → 𝒰) (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (hπ : ∀ ℓ, Measurable[obsHist s a ℓ.castSucc ⊔ algHist U ℓ.castSucc ⊔
      MeasurableSpace.comap (U ℓ) inferInstance] (π ℓ))
    (hVhat : ∀ ℓ j, Measurable[obsHist s a ℓ.castSucc ⊔ algHist U ℓ.castSucc ⊔
      MeasurableSpace.comap (U ℓ) inferInstance] (Vhat ℓ j)) :
    ∀ k : Fin (L + 1), augHist s a π Vhat k ≤ obsHist s a k ⊔ algHist U k := by
  intro k
  refine Fin.induction ?_ ?_ k
  · simp
  · intro ℓ ih
    rw [← stageHist_last]
    have h_alg_le : algHist U ℓ.castSucc ⊔ MeasurableSpace.comap (U ℓ) inferInstance ≤
        algHist U ℓ.succ := by
      refine sup_le (algHist_mono U (Nat.le_succ ℓ.1)) ?_
      have heq : U ℓ = (fun f : (i : Fin ℓ.succ.1) → 𝒰 ↦ f ⟨ℓ.1, Nat.lt_succ_self ℓ.1⟩) ∘
          algHistMap U ℓ.succ := rfl
      rw [algHist, heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
    have h_base : obsHist s a ℓ.castSucc ⊔ algHist U ℓ.castSucc ⊔
        MeasurableSpace.comap (U ℓ) inferInstance ≤ obsHist s a ℓ.succ ⊔ algHist U ℓ.succ := by
      rw [sup_assoc]
      exact sup_le_sup (obsHist_mono s a (Nat.le_succ ℓ.1)) h_alg_le
    have h1 : Measurable[obsHist s a ℓ.succ ⊔ algHist U ℓ.succ]
        (augHistMap s a π Vhat ℓ.castSucc) :=
      (comap_measurable _).mono (ih.trans (sup_le_sup
        (obsHist_mono s a (Nat.le_succ ℓ.1)) (algHist_mono U (Nat.le_succ ℓ.1)))) le_rfl
    have h2 : Measurable[obsHist s a ℓ.succ ⊔ algHist U ℓ.succ] (π ℓ) :=
      (hπ ℓ).mono h_base le_rfl
    have h3 : Measurable[obsHist s a ℓ.succ ⊔ algHist U ℓ.succ]
        (stageObsMap s a Vhat ℓ (Fin.last H)) := by
      refine (@measurable_pi_iff _ _ _ (obsHist s a ℓ.succ ⊔ algHist U ℓ.succ) _ _).mpr
        fun j ↦ ?_
      have hsj_obs : Measurable[obsHist s a ℓ.succ]
          (s ℓ ⟨j.1, lt_of_lt_of_le j.2
            (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Fin.last H).2))⟩) := by
        let idx : Fin (H + 1) :=
          ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Fin.last H).2))⟩
        have heq : s ℓ idx =
            (fun f : (i : Fin ℓ.succ.1) → (Fin (H + 1) → S) × (Fin H → A) ↦
              (f ⟨ℓ.1, Nat.lt_succ_self ℓ.1⟩).1 idx) ∘ obsHistMap s a ℓ.succ := rfl
        rw [heq]
        exact ((measurable_pi_apply idx).comp
          (measurable_fst.comp (measurable_pi_apply _))).comp (comap_measurable _)
      have hsj : Measurable[obsHist s a ℓ.succ ⊔ algHist U ℓ.succ]
          (s ℓ ⟨j.1, lt_of_lt_of_le j.2
            (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Fin.last H).2))⟩) :=
        hsj_obs.mono le_sup_left le_rfl
      have hVj : Measurable[obsHist s a ℓ.succ ⊔ algHist U ℓ.succ]
          (Vhat ℓ (⟨j.1, lt_of_lt_of_le j.2
            (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Fin.last H).2))⟩ : Fin (H + 1)).succ) :=
        (hVhat ℓ _).mono h_base le_rfl
      have haj : Measurable[obsHist s a ℓ.succ ⊔ algHist U ℓ.succ]
          (fun ω ↦ if hj : j.1 < H then
            Sum.inr (a ℓ ⟨j.1, hj⟩ ω) else (Sum.inl () : Unit ⊕ A)) := by
        by_cases hj : j.1 < H
        · simp only [dite_eq_left hj]
          have ha_obs : Measurable[obsHist s a ℓ.succ] (a ℓ ⟨j.1, hj⟩) := by
            have heq : a ℓ ⟨j.1, hj⟩ =
                (fun f : (i : Fin ℓ.succ.1) → (Fin (H + 1) → S) × (Fin H → A) ↦
                  (f ⟨ℓ.1, Nat.lt_succ_self ℓ.1⟩).2 ⟨j.1, hj⟩) ∘ obsHistMap s a ℓ.succ := rfl
            rw [heq]
            exact ((measurable_pi_apply _).comp
              (measurable_snd.comp (measurable_pi_apply _))).comp (comap_measurable _)
          exact measurable_inr.comp (ha_obs.mono le_sup_left le_rfl)
        · simp only [dite_eq_right hj]
          exact measurable_const
      exact hsj.prodMk (haj.prodMk hVj)
    have hmap : Measurable[obsHist s a ℓ.succ ⊔ algHist U ℓ.succ]
        (stageHistMap s a π Vhat ℓ (Fin.last H)) :=
      h1.prodMk (h2.prodMk h3)
    exact @Measurable.comap_le _ _ (obsHist s a ℓ.succ ⊔ algHist U ℓ.succ) _ _ hmap

/-- Policy $\pi_\ell$ is measurable with respect to $\mathcal{H}_{\ell, h}$. -/
lemma measurable_pi_stageHist {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (h : Fin (H + 1)) :
    Measurable[stageHist s a π Vhat ℓ h] (π ℓ) :=
  (measurable_fst.comp measurable_snd).comp (comap_measurable _)

/-- State $s_{\ell, j}$ is measurable with respect to $\mathcal{H}_{\ell, h}$ for $j \le h$. -/
lemma measurable_s_stageHist {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) {j h : Fin (H + 1)} (hjh : j ≤ h) :
    Measurable[stageHist s a π Vhat ℓ h] (s ℓ j) := by
  let j' : Fin (h.1 + 1) := ⟨j.1, lt_of_le_of_lt hjh (Nat.lt_succ_self h.1)⟩
  have heq : s ℓ j =
      (fun t : ((i : Fin ℓ.1) → Pol × ((k : Fin (H + 1)) → S × (Unit ⊕ A) × 𝒱)) ×
        Pol × ((k : Fin (h.1 + 1)) → S × (Unit ⊕ A) × 𝒱) ↦ (t.2.2 j').1) ∘
        stageHistMap s a π Vhat ℓ h := by
    ext ω; rfl
  rw [heq]
  exact (measurable_fst.comp ((measurable_pi_apply j').comp
    (measurable_snd.comp measurable_snd))).comp (comap_measurable _)

/-- Action $a_{\ell, h}$ is measurable with respect to $\mathcal{H}_{\ell, h}$. -/
lemma measurable_a_stageHist_castSucc {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (h : Fin H) :
    Measurable[stageHist s a π Vhat ℓ h.castSucc] (a ℓ h) := by
  rintro u hu
  let j' : Fin (h.castSucc.1 + 1) := ⟨h.1, Nat.lt_succ_self h.1⟩
  let S_target := { t : ((i : Fin ℓ.1) → Pol × ((k : Fin (H + 1)) → S × (Unit ⊕ A) × 𝒱)) ×
    Pol × ((k : Fin (h.castSucc.1 + 1)) → S × (Unit ⊕ A) × 𝒱) | (t.2.2 j').2.1 ∈ Sum.inr '' u }
  have hS : MeasurableSet S_target :=
    (measurable_fst.comp measurable_snd).comp
      ((measurable_pi_apply j').comp (measurable_snd.comp measurable_snd))
      (MeasurableSet.inr_image hu)
  refine ⟨S_target, hS, ?_⟩
  ext ω
  simp only [S_target, Set.mem_preimage, Set.mem_ofPred_eq, stageHistMap, stageObsMap,
    stageStepMap, j', Fin.val_castSucc, dite_eq_left h.2, Sum.inr_injective.mem_set_image]

/-- Virtual value $\hat{V}_{\ell, j+1}$ is measurable with respect to $\mathcal{H}_{\ell, h}$ for
$j \le h$. -/
lemma measurable_Vhat_stageHist {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) {j h : Fin (H + 1)} (hjh : j ≤ h) :
    Measurable[stageHist s a π Vhat ℓ h] (Vhat ℓ j.succ) := by
  let j' : Fin (h.1 + 1) := ⟨j.1, lt_of_le_of_lt hjh (Nat.lt_succ_self h.1)⟩
  have heq : Vhat ℓ j.succ =
      (fun t : ((i : Fin ℓ.1) → Pol × ((k : Fin (H + 1)) → S × (Unit ⊕ A) × 𝒱)) ×
        Pol × ((k : Fin (h.1 + 1)) → S × (Unit ⊕ A) × 𝒱) ↦ (t.2.2 j').2.2) ∘
        stageHistMap s a π Vhat ℓ h := by
    ext ω; rfl
  rw [heq]
  exact ((measurable_snd.comp measurable_snd).comp ((measurable_pi_apply j').comp
    (measurable_snd.comp measurable_snd))).comp (comap_measurable _)

/-- Virtual state value function $\hat{V}_{\ell, j}(s') = V^{\hat{M}_\ell}_{\pi_\ell, j}(s')$. -/
def virtualVal {S A Ω Pol : Type*} [MeasurableSpace S] [MeasurableSpace A] {L H d : ℕ}
    (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
    (evalPol : Pol → DetPolicy S A H)
    (θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (π : Fin L → Ω → Pol) (ℓ : Fin L) (j : ℕ) (ω : Ω) (s' : S) : ℝ :=
  valFun (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) j s'

/-- Definitional unfolding of `virtualVal`. -/
lemma virtualVal_def {S A Ω Pol : Type*} [MeasurableSpace S] [MeasurableSpace A] {L H d : ℕ}
    (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
    (evalPol : Pol → DetPolicy S A H)
    (θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (π : Fin L → Ω → Pol) (ℓ : Fin L) (j : ℕ) (ω : Ω) (s' : S) :
    virtualVal M_lin evalPol θHat π ℓ j ω s' =
      valFun (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) j s' := rfl

/-- Stage-$j$ value estimation error $\Delta_{\ell, j}(s') = V^{\hat{M}_\ell}_{\pi_\ell, j}(s') -
V^M_{\pi_\ell, j}(s')$ in episode `ℓ`. -/
def estErr {S A Ω Pol : Type*} [MeasurableSpace S] [MeasurableSpace A] {L H d : ℕ}
    (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
    (evalPol : Pol → DetPolicy S A H)
    (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (π : Fin L → Ω → Pol) (ℓ : Fin L) (j : ℕ) (ω : Ω) (s' : S) : ℝ :=
  virtualVal M_lin evalPol θHat π ℓ j ω s' -
    valFun (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω)) j s'

/-- Definitional unfolding of `estErr`. -/
lemma estErr_def {S A Ω Pol : Type*} [MeasurableSpace S] [MeasurableSpace A] {L H d : ℕ}
    (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
    (evalPol : Pol → DetPolicy S A H)
    (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (π : Fin L → Ω → Pol) (ℓ : Fin L) (j : ℕ) (ω : Ω) (s' : S) :
    estErr M_lin evalPol θStar θHat π ℓ j ω s' =
      virtualVal M_lin evalPol θHat π ℓ j ω s' -
        valFun (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω)) j s' := rfl

/-- Value-correlated feature vector along the trajectory:
$X_{\ell, h} := \phi_{\hat{V}_{\ell, h+1}}(h, s_{\ell, h}, a_{\ell, h})$. -/
def valueCorFeatHist {S A Ω 𝒱 : Type*} [MeasurableSpace S]
    {L H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (evalVal : 𝒱 → S → ℝ) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (ℓ : Fin L) (h : Fin H) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  valueCorFeat ν φ (evalVal (Vhat ℓ h.castSucc.succ ω)) h (s ℓ h.castSucc ω) (a ℓ h ω)

/-- Definitional unfolding of `valueCorFeatHist`. -/
lemma valueCorFeatHist_def {S A Ω 𝒱 : Type*} [MeasurableSpace S]
    {L H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (evalVal : 𝒱 → S → ℝ) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (ℓ : Fin L) (h : Fin H) (ω : Ω) :
    valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω =
      valueCorFeat ν φ (evalVal (Vhat ℓ h.castSucc.succ ω)) h (s ℓ h.castSucc ω) (a ℓ h ω) := rfl

/-- Value-targeted response $Y_{\ell, h+1} := \hat{V}_{\ell, h+1}(s_{\ell, h+1})$. -/
def responseHist {S Ω 𝒱 : Type*} {L H : ℕ}
    (evalVal : 𝒱 → S → ℝ) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (s : Fin L → Fin (H + 1) → Ω → S)
    (ℓ : Fin L) (h : Fin H) (ω : Ω) : ℝ :=
  evalVal (Vhat ℓ h.castSucc.succ ω) (s ℓ h.succ ω)

/-- Definitional unfolding of `responseHist`. -/
lemma responseHist_def {S Ω 𝒱 : Type*} {L H : ℕ}
    (evalVal : 𝒱 → S → ℝ) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (s : Fin L → Fin (H + 1) → Ω → S)
    (ℓ : Fin L) (h : Fin H) (ω : Ω) :
    responseHist evalVal Vhat s ℓ h ω =
      evalVal (Vhat ℓ h.castSucc.succ ω) (s ℓ h.succ ω) := rfl

/-- Posterior covariance matrix $\boldsymbol{\Gamma}_{\ell, h} := \mathrm{Var}(\theta^*_h \mid
\mathcal{H}^o_\ell)$ conditioned on observational history $\mathcal{H}^o_\ell$. -/
def postCovObs {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] {L H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (ℓ : Fin (L + 1)) (h : Fin H) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ProbabilityTheory.condCovMatrix P (obsHist s a ℓ) (θStar h) (θStar h) ω

/-- Definitional unfolding of `postCovObs`. -/
lemma postCovObs_def {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] {L H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (ℓ : Fin (L + 1)) (h : Fin H) (ω : Ω) :
    postCovObs P θStar s a ℓ h ω =
      ProbabilityTheory.condCovMatrix P (obsHist s a ℓ) (θStar h) (θStar h) ω := rfl

/-- Posterior covariance matrix $\mathrm{Var}(\theta^*_h \mid \mathcal{H}_\ell)$ conditioned on
value-augmented episode history $\mathcal{H}_\ell$. -/
def postCov {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin (L + 1)) (h : Fin H) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ProbabilityTheory.condCovMatrix P (augHist s a π Vhat ℓ) (θStar h) (θStar h) ω

/-- Definitional unfolding of `postCov`. -/
lemma postCov_def {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin (L + 1)) (h : Fin H) (ω : Ω) :
    postCov P θStar s a π Vhat ℓ h ω =
      ProbabilityTheory.condCovMatrix P (augHist s a π Vhat ℓ) (θStar h) (θStar h) ω := rfl

/-- Conditional stage variance $\sigma_{\ell, h}^2 := \mathrm{Var}(Y_{\ell, h+1} \mid \Theta^*,
\mathcal{H}_{\ell, h})$. -/
def stageVar {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (evalVal : 𝒱 → S → ℝ) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (π : Fin L → Ω → Pol) (s : Fin L → Fin (H + 1) → Ω → S)
    (a : Fin L → Fin H → Ω → A) (ℓ : Fin L) (h : Fin H) (ω : Ω) : ℝ :=
  Var[responseHist evalVal Vhat s ℓ h; P |
    MeasurableSpace.comap (fun ω' j ↦ θStar j ω') inferInstance ⊔
      stageHist s a π Vhat ℓ h.castSucc] ω

/-- Definitional unfolding of `stageVar`. -/
lemma stageVar_def {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (evalVal : 𝒱 → S → ℝ) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (π : Fin L → Ω → Pol) (s : Fin L → Fin (H + 1) → Ω → S)
    (a : Fin L → Fin H → Ω → A) (ℓ : Fin L) (h : Fin H) (ω : Ω) :
    stageVar P θStar evalVal Vhat π s a ℓ h ω =
      Var[responseHist evalVal Vhat s ℓ h; P |
        MeasurableSpace.comap (fun ω' j ↦ θStar j ω') inferInstance ⊔
          stageHist s a π Vhat ℓ h.castSucc] ω := rfl

/-- Clipped conditional stage variance $\bar{\sigma}_{\ell, h}^2 :=
\mathbb{E}_{\ell, h}[\sigma_{\ell, h}^2] \vee \sigma_{\min}^2$. -/
def clippedStageStdSq {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (evalVal : 𝒱 → S → ℝ) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (π : Fin L → Ω → Pol) (s : Fin L → Fin (H + 1) → Ω → S)
    (a : Fin L → Fin H → Ω → A) (σMin : ℝ)
    (ℓ : Fin L) (h : Fin H) (ω : Ω) : ℝ :=
  max (P[stageVar P θStar evalVal Vhat π s a ℓ h | stageHist s a π Vhat ℓ h.castSucc] ω)
    (σMin ^ 2)

/-- Definitional unfolding of `clippedStageStdSq`. -/
lemma clippedStageStdSq_def {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (evalVal : 𝒱 → S → ℝ) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (π : Fin L → Ω → Pol) (s : Fin L → Fin (H + 1) → Ω → S)
    (a : Fin L → Fin H → Ω → A) (σMin : ℝ)
    (ℓ : Fin L) (h : Fin H) (ω : Ω) :
    clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω =
      max (P[stageVar P θStar evalVal Vhat π s a ℓ h | stageHist s a π Vhat ℓ h.castSucc] ω)
        (σMin ^ 2) := rfl

/-- Clipped stage standard deviation $\bar{\sigma}_{\ell, h} = \sqrt{\bar{\sigma}_{\ell, h}^2}$. -/
def clippedStageStd {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (evalVal : 𝒱 → S → ℝ) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (π : Fin L → Ω → Pol) (s : Fin L → Fin (H + 1) → Ω → S)
    (a : Fin L → Fin H → Ω → A) (σMin : ℝ)
    (ℓ : Fin L) (h : Fin H) (ω : Ω) : ℝ :=
  Real.sqrt (clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω)

/-- Definitional unfolding of `clippedStageStd`. -/
lemma clippedStageStd_def {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (evalVal : 𝒱 → S → ℝ) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (π : Fin L → Ω → Pol) (s : Fin L → Fin (H + 1) → Ω → S)
    (a : Fin L → Fin H → Ω → A) (σMin : ℝ)
    (ℓ : Fin L) (h : Fin H) (ω : Ω) :
    clippedStageStd P θStar evalVal Vhat π s a σMin ℓ h ω =
      Real.sqrt (clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω) := rfl

/-- Optimal expected value $\sup_\pi \bar{V}^M_\pi$ of an MDP `M`. -/
def optExpectedVal {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) : ℝ :=
  sSup (Set.range (fun π : DetPolicy S A H ↦ expectedVal M π))

/-- Definitional unfolding of `optExpectedVal`. -/
lemma optExpectedVal_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) :
    optExpectedVal M = sSup (Set.range (fun π : DetPolicy S A H ↦ expectedVal M π)) := rfl

/-- Single-episode regret $\bar{V}^M_{\pi^*} - \bar{V}^M_\pi$ under true parameter $\Theta^*$. -/
def episodeRegret {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H d : ℕ} (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
    (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (π : Ω → DetPolicy S A H) (ω : Ω) : ℝ :=
  optExpectedVal (M_lin (fun h ↦ θStar h ω)) -
    expectedVal (M_lin (fun h ↦ θStar h ω)) (π ω)

/-- Definitional unfolding of `episodeRegret`. -/
lemma episodeRegret_def {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H d : ℕ} (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
    (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (π : Ω → DetPolicy S A H) (ω : Ω) :
    episodeRegret M_lin θStar π ω =
      optExpectedVal (M_lin (fun h ↦ θStar h ω)) -
        expectedVal (M_lin (fun h ↦ θStar h ω)) (π ω) := rfl

/-- Cumulative Bayesian regret $\mathfrak{B}\Re(\mathrm{prior}, \mathrm{alg}, L) =
\mathbb{E}[\sum_{\ell=0}^{L-1} (\bar{V}^M_{\pi^*} - \bar{V}^M_{\pi_\ell})]$ over `L` episodes. -/
def bayesianRegret {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Ω] {L H d : ℕ}
    (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
    (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (π : Fin L → Ω → DetPolicy S A H) (P : Measure Ω) : ℝ :=
  ∫ ω, ∑ ℓ : Fin L, episodeRegret M_lin θStar (π ℓ) ω ∂P

/-- Definitional unfolding of `bayesianRegret`. -/
lemma bayesianRegret_def {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Ω] {L H d : ℕ}
    (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
    (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (π : Fin L → Ω → DetPolicy S A H) (P : Measure Ω) :
    bayesianRegret M_lin θStar π P =
      ∫ ω, ∑ ℓ : Fin L, episodeRegret M_lin θStar (π ℓ) ω ∂P := rfl

/-- When `πStar` is optimal for `M`, `optExpectedVal M = expectedVal M πStar`. -/
lemma optExpectedVal_eq_of_isOptimalPolicy {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M : FiniteHorizonMDP S A H) {πStar : DetPolicy S A H}
    (hopt : IsOptimalPolicy M πStar) :
    optExpectedVal M = expectedVal M πStar := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨expectedVal M πStar, ⟨πStar, rfl⟩⟩ ?_
    rintro _ ⟨π', rfl⟩
    exact expectedVal_le_of_isOptimalPolicy M hopt π'
  · refine le_csSup ?_ ⟨πStar, rfl⟩
    refine ⟨(H : ℝ), ?_⟩
    rintro _ ⟨π', rfl⟩
    exact (expectedVal_mem_Icc M π').2

/-- Primitive mathematical specification of a multi-episode Posterior Sampling Reinforcement
Learning (PSRL) process interacting with a time-inhomogeneous linear mixture MDP. -/
def IsLinearMixturePSRL {S A Ω 𝒰 Pol 𝒱 : Type*}
    [MeasurableSpace S] [MeasurableSpace A] [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒰] [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
    (evalPol : Pol → DetPolicy S A H) (evalVal : 𝒱 → S → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (U : Fin L → Ω → 𝒰)
    (θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (π : Fin L → Ω → Pol)
    (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (s : Fin L → Fin (H + 1) → Ω → S)
    (a : Fin L → Fin H → Ω → A) : Prop :=
  (∀ h, Measurable (fun q : S × A × S ↦ φ h q.1 q.2.1 q.2.2)) ∧
  (∀ h, Measurable (fun q : Pol × S ↦ (evalPol q.1).act h q.2)) ∧
  Measurable (fun q : 𝒱 × S ↦ evalVal q.1 q.2) ∧
  (∀ h, Measurable (θStar h)) ∧
  (∀ ℓ, Measurable (U ℓ)) ∧
  (∀ ℓ h, Measurable (θHat ℓ h)) ∧
  (∀ ℓ, Measurable (π ℓ)) ∧
  (∀ ℓ j, Measurable (Vhat ℓ j)) ∧
  (∀ ℓ j, Measurable (s ℓ j)) ∧
  (∀ ℓ h, Measurable (a ℓ h)) ∧
  (∀ θ₁ θ₂ : Fin H → EuclideanSpace ℝ (Fin d),
    (M_lin θ₁).reward = (M_lin θ₂).reward ∧ (M_lin θ₁).initDist = (M_lin θ₂).initDist) ∧
  (∀ ω, IsLinearMixtureKernel ν φ (M_lin (fun h ↦ θStar h ω)) (fun h ↦ θStar h ω)) ∧
  (∀ ℓ ω, IsLinearMixtureKernel ν φ (M_lin (fun h ↦ θHat ℓ h ω)) (fun h ↦ θHat ℓ h ω)) ∧
  (∃ optPol : (Fin H → EuclideanSpace ℝ (Fin d)) → Pol,
    (∀ θ, IsOptimalPolicy (M_lin θ) (evalPol (optPol θ))) ∧ Measurable optPol) ∧
  (∀ ℓ ω, IsOptimalPolicy (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω))) ∧
  (∀ ℓ j ω s', evalVal (Vhat ℓ j ω) s' =
    valFun (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) j.1 s') ∧
  (∀ ℓ h ω, a ℓ h ω = (evalPol (π ℓ ω)).act h (s ℓ h.castSucc ω)) ∧
  (∀ ℓ : Fin L, IndepFun (U ℓ)
    (fun ω ↦ (fun h ↦ θStar h ω, obsHistMap s a ℓ.castSucc ω, algHistMap U ℓ.castSucc ω)) P) ∧
  (∀ ℓ h, Measurable[obsHist s a ℓ.castSucc ⊔ MeasurableSpace.comap (U ℓ) inferInstance]
    (θHat ℓ h)) ∧
  (∀ ℓ, Measurable[obsHist s a ℓ.castSucc ⊔ algHist U ℓ.castSucc ⊔
    MeasurableSpace.comap (U ℓ) inferInstance] (π ℓ)) ∧
  (∀ ℓ j, Measurable[obsHist s a ℓ.castSucc ⊔ algHist U ℓ.castSucc ⊔
    MeasurableSpace.comap (U ℓ) inferInstance] (Vhat ℓ j)) ∧
  (∀ ℓ : Fin L,
    condDistrib (fun ω h ↦ θHat ℓ h ω) (obsHistMap s a ℓ.castSucc) P =ᵐ[
      P.map (obsHistMap s a ℓ.castSucc)]
      condDistrib (fun ω h ↦ θStar h ω) (obsHistMap s a ℓ.castSucc) P) ∧
  (∀ ℓ : Fin L, IndepFun (s ℓ 0)
    (fun ω ↦ (fun h ↦ θStar h ω, obsHistMap s a ℓ.castSucc ω,
      algHistMap U ℓ.castSucc ω, U ℓ ω)) P) ∧
  (∀ (ℓ : Fin L) (θ : Fin H → EuclideanSpace ℝ (Fin d)), P.map (s ℓ 0) = (M_lin θ).initDist) ∧
  (∀ (ℓ : Fin L) (h : Fin H)
    (hm : MeasurableSpace.comap (fun ω ↦ (θStar h ω, s ℓ h.castSucc ω, a ℓ h ω)) inferInstance ≤
      m₀),
    CondIndep
      (MeasurableSpace.comap (fun ω ↦ (θStar h ω, s ℓ h.castSucc ω, a ℓ h ω)) inferInstance)
      (MeasurableSpace.comap (s ℓ h.succ) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (fun j ↦ θStar j ω, obsHistMap s a ℓ.castSucc ω,
        algHistMap U ℓ.castSucc ω, U ℓ ω, stageObsMap s a Vhat ℓ h.castSucc ω)) inferInstance)
      hm P) ∧
  (∀ (ℓ : Fin L) (h : Fin H) (g : S → ℝ),
    Measurable g → (∃ C : ℝ, ∀ s', |g s'| ≤ C) →
    P[fun ω ↦ g (s ℓ h.succ ω) |
      MeasurableSpace.comap (fun ω ↦ (fun j ↦ θStar j ω, obsHistMap s a ℓ.castSucc ω,
        algHistMap U ℓ.castSucc ω, U ℓ ω, stageObsMap s a Vhat ℓ h.castSucc ω)) inferInstance] =ᵐ[P]
      fun ω ↦ ∫ s', g s' ∂((M_lin (fun j ↦ θStar j ω)).transition h (s ℓ h.castSucc ω) (a ℓ h ω)))

/-- Definitional unfolding of `IsLinearMixturePSRL`. -/
lemma isLinearMixturePSRL_def {S A Ω 𝒰 Pol 𝒱 : Type*}
    [MeasurableSpace S] [MeasurableSpace A] [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒰] [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
    (evalPol : Pol → DetPolicy S A H) (evalVal : 𝒱 → S → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (U : Fin L → Ω → 𝒰)
    (θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (π : Fin L → Ω → Pol)
    (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (s : Fin L → Fin (H + 1) → Ω → S)
    (a : Fin L → Fin H → Ω → A) :
    IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a =
      ((∀ h, Measurable (fun q : S × A × S ↦ φ h q.1 q.2.1 q.2.2)) ∧
      (∀ h, Measurable (fun q : Pol × S ↦ (evalPol q.1).act h q.2)) ∧
      Measurable (fun q : 𝒱 × S ↦ evalVal q.1 q.2) ∧
      (∀ h, Measurable (θStar h)) ∧
      (∀ ℓ, Measurable (U ℓ)) ∧
      (∀ ℓ h, Measurable (θHat ℓ h)) ∧
      (∀ ℓ, Measurable (π ℓ)) ∧
      (∀ ℓ j, Measurable (Vhat ℓ j)) ∧
      (∀ ℓ j, Measurable (s ℓ j)) ∧
      (∀ ℓ h, Measurable (a ℓ h)) ∧
      (∀ θ₁ θ₂ : Fin H → EuclideanSpace ℝ (Fin d),
        (M_lin θ₁).reward = (M_lin θ₂).reward ∧ (M_lin θ₁).initDist = (M_lin θ₂).initDist) ∧
      (∀ ω, IsLinearMixtureKernel ν φ (M_lin (fun h ↦ θStar h ω)) (fun h ↦ θStar h ω)) ∧
      (∀ ℓ ω, IsLinearMixtureKernel ν φ (M_lin (fun h ↦ θHat ℓ h ω)) (fun h ↦ θHat ℓ h ω)) ∧
      (∃ optPol : (Fin H → EuclideanSpace ℝ (Fin d)) → Pol,
        (∀ θ, IsOptimalPolicy (M_lin θ) (evalPol (optPol θ))) ∧ Measurable optPol) ∧
      (∀ ℓ ω, IsOptimalPolicy (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω))) ∧
      (∀ ℓ j ω s', evalVal (Vhat ℓ j ω) s' =
        valFun (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) j.1 s') ∧
      (∀ ℓ h ω, a ℓ h ω = (evalPol (π ℓ ω)).act h (s ℓ h.castSucc ω)) ∧
      (∀ ℓ : Fin L, IndepFun (U ℓ)
        (fun ω ↦ (fun h ↦ θStar h ω, obsHistMap s a ℓ.castSucc ω, algHistMap U ℓ.castSucc ω)) P) ∧
      (∀ ℓ h, Measurable[obsHist s a ℓ.castSucc ⊔ MeasurableSpace.comap (U ℓ) inferInstance]
        (θHat ℓ h)) ∧
      (∀ ℓ, Measurable[obsHist s a ℓ.castSucc ⊔ algHist U ℓ.castSucc ⊔
        MeasurableSpace.comap (U ℓ) inferInstance] (π ℓ)) ∧
      (∀ ℓ j, Measurable[obsHist s a ℓ.castSucc ⊔ algHist U ℓ.castSucc ⊔
        MeasurableSpace.comap (U ℓ) inferInstance] (Vhat ℓ j)) ∧
      (∀ ℓ : Fin L,
        condDistrib (fun ω h ↦ θHat ℓ h ω) (obsHistMap s a ℓ.castSucc) P =ᵐ[
          P.map (obsHistMap s a ℓ.castSucc)]
          condDistrib (fun ω h ↦ θStar h ω) (obsHistMap s a ℓ.castSucc) P) ∧
      (∀ ℓ : Fin L, IndepFun (s ℓ 0)
        (fun ω ↦ (fun h ↦ θStar h ω, obsHistMap s a ℓ.castSucc ω,
          algHistMap U ℓ.castSucc ω, U ℓ ω)) P) ∧
      (∀ (ℓ : Fin L) (θ : Fin H → EuclideanSpace ℝ (Fin d)), P.map (s ℓ 0) = (M_lin θ).initDist) ∧
      (∀ (ℓ : Fin L) (h : Fin H)
        (hm : MeasurableSpace.comap (fun ω ↦ (θStar h ω, s ℓ h.castSucc ω, a ℓ h ω)) inferInstance ≤
          m₀),
        CondIndep
          (MeasurableSpace.comap (fun ω ↦ (θStar h ω, s ℓ h.castSucc ω, a ℓ h ω)) inferInstance)
          (MeasurableSpace.comap (s ℓ h.succ) inferInstance)
          (MeasurableSpace.comap (fun ω ↦ (fun j ↦ θStar j ω, obsHistMap s a ℓ.castSucc ω,
            algHistMap U ℓ.castSucc ω, U ℓ ω, stageObsMap s a Vhat ℓ h.castSucc ω)) inferInstance)
          hm P) ∧
      (∀ (ℓ : Fin L) (h : Fin H) (g : S → ℝ),
        Measurable g → (∃ C : ℝ, ∀ s', |g s'| ≤ C) →
        P[fun ω ↦ g (s ℓ h.succ ω) |
          MeasurableSpace.comap (fun ω ↦ (fun j ↦ θStar j ω, obsHistMap s a ℓ.castSucc ω,
            algHistMap U ℓ.castSucc ω, U ℓ ω, stageObsMap s a Vhat ℓ h.castSucc ω))
            inferInstance] =ᵐ[P]
          fun ω ↦ ∫ s', g s' ∂((M_lin (fun j ↦ θStar j ω)).transition h
            (s ℓ h.castSucc ω) (a ℓ h ω)))) := rfl

/-- Characterization of `IsLinearMixturePSRL`. -/
@[simp, grind =]
lemma isLinearMixturePSRL_iff {S A Ω 𝒰 Pol 𝒱 : Type*}
    [MeasurableSpace S] [MeasurableSpace A] [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒰] [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
    (evalPol : Pol → DetPolicy S A H) (evalVal : 𝒱 → S → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (U : Fin L → Ω → 𝒰)
    (θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (π : Fin L → Ω → Pol)
    (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (s : Fin L → Fin (H + 1) → Ω → S)
    (a : Fin L → Fin H → Ω → A) :
    IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a ↔
      (∀ h, Measurable (fun q : S × A × S ↦ φ h q.1 q.2.1 q.2.2)) ∧
      (∀ h, Measurable (fun q : Pol × S ↦ (evalPol q.1).act h q.2)) ∧
      Measurable (fun q : 𝒱 × S ↦ evalVal q.1 q.2) ∧
      (∀ h, Measurable (θStar h)) ∧
      (∀ ℓ, Measurable (U ℓ)) ∧
      (∀ ℓ h, Measurable (θHat ℓ h)) ∧
      (∀ ℓ, Measurable (π ℓ)) ∧
      (∀ ℓ j, Measurable (Vhat ℓ j)) ∧
      (∀ ℓ j, Measurable (s ℓ j)) ∧
      (∀ ℓ h, Measurable (a ℓ h)) ∧
      (∀ θ₁ θ₂ : Fin H → EuclideanSpace ℝ (Fin d),
        (M_lin θ₁).reward = (M_lin θ₂).reward ∧ (M_lin θ₁).initDist = (M_lin θ₂).initDist) ∧
      (∀ ω, IsLinearMixtureKernel ν φ (M_lin (fun h ↦ θStar h ω)) (fun h ↦ θStar h ω)) ∧
      (∀ ℓ ω, IsLinearMixtureKernel ν φ (M_lin (fun h ↦ θHat ℓ h ω)) (fun h ↦ θHat ℓ h ω)) ∧
      (∃ optPol : (Fin H → EuclideanSpace ℝ (Fin d)) → Pol,
        (∀ θ, IsOptimalPolicy (M_lin θ) (evalPol (optPol θ))) ∧ Measurable optPol) ∧
      (∀ ℓ ω, IsOptimalPolicy (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω))) ∧
      (∀ ℓ j ω s', evalVal (Vhat ℓ j ω) s' =
        valFun (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) j.1 s') ∧
      (∀ ℓ h ω, a ℓ h ω = (evalPol (π ℓ ω)).act h (s ℓ h.castSucc ω)) ∧
      (∀ ℓ : Fin L, IndepFun (U ℓ)
        (fun ω ↦ (fun h ↦ θStar h ω, obsHistMap s a ℓ.castSucc ω, algHistMap U ℓ.castSucc ω)) P) ∧
      (∀ ℓ h, Measurable[obsHist s a ℓ.castSucc ⊔ MeasurableSpace.comap (U ℓ) inferInstance]
        (θHat ℓ h)) ∧
      (∀ ℓ, Measurable[obsHist s a ℓ.castSucc ⊔ algHist U ℓ.castSucc ⊔
        MeasurableSpace.comap (U ℓ) inferInstance] (π ℓ)) ∧
      (∀ ℓ j, Measurable[obsHist s a ℓ.castSucc ⊔ algHist U ℓ.castSucc ⊔
        MeasurableSpace.comap (U ℓ) inferInstance] (Vhat ℓ j)) ∧
      (∀ ℓ : Fin L,
        condDistrib (fun ω h ↦ θHat ℓ h ω) (obsHistMap s a ℓ.castSucc) P =ᵐ[
          P.map (obsHistMap s a ℓ.castSucc)]
          condDistrib (fun ω h ↦ θStar h ω) (obsHistMap s a ℓ.castSucc) P) ∧
      (∀ ℓ : Fin L, IndepFun (s ℓ 0)
        (fun ω ↦ (fun h ↦ θStar h ω, obsHistMap s a ℓ.castSucc ω,
          algHistMap U ℓ.castSucc ω, U ℓ ω)) P) ∧
      (∀ (ℓ : Fin L) (θ : Fin H → EuclideanSpace ℝ (Fin d)), P.map (s ℓ 0) = (M_lin θ).initDist) ∧
      (∀ (ℓ : Fin L) (h : Fin H)
        (hm : MeasurableSpace.comap (fun ω ↦ (θStar h ω, s ℓ h.castSucc ω, a ℓ h ω)) inferInstance ≤
          m₀),
        CondIndep
          (MeasurableSpace.comap (fun ω ↦ (θStar h ω, s ℓ h.castSucc ω, a ℓ h ω)) inferInstance)
          (MeasurableSpace.comap (s ℓ h.succ) inferInstance)
          (MeasurableSpace.comap (fun ω ↦ (fun j ↦ θStar j ω, obsHistMap s a ℓ.castSucc ω,
            algHistMap U ℓ.castSucc ω, U ℓ ω, stageObsMap s a Vhat ℓ h.castSucc ω)) inferInstance)
          hm P) ∧
      (∀ (ℓ : Fin L) (h : Fin H) (g : S → ℝ),
        Measurable g → (∃ C : ℝ, ∀ s', |g s'| ≤ C) →
        P[fun ω ↦ g (s ℓ h.succ ω) |
          MeasurableSpace.comap (fun ω ↦ (fun j ↦ θStar j ω, obsHistMap s a ℓ.castSucc ω,
            algHistMap U ℓ.castSucc ω, U ℓ ω, stageObsMap s a Vhat ℓ h.castSucc ω))
            inferInstance] =ᵐ[P]
          fun ω ↦ ∫ s', g s' ∂((M_lin (fun j ↦ θStar j ω)).transition h
            (s ℓ h.castSucc ω) (a ℓ h ω))) := Iff.rfl

section Projections

variable {S A Ω 𝒰 Pol 𝒱 : Type*}
  [MeasurableSpace S] [MeasurableSpace A] [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MeasurableSpace 𝒰] [MeasurableSpace Pol] [MeasurableSpace 𝒱]
  {L H d : ℕ}
  {ν : Measure S} {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
  {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
  {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
  {U : Fin L → Ω → 𝒰}
  {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)}
  {π : Fin L → Ω → Pol}
  {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
  {s : Fin L → Fin (H + 1) → Ω → S}
  {a : Fin L → Fin H → Ω → A}

/-- Feature map measurability extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.measurable_φ
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a) (j : Fin H) :
    Measurable (fun q : S × A × S ↦ φ j q.1 q.2.1 q.2.2) :=
  h.1 j

/-- Policy evaluation measurability extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.measurable_evalPol
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a) (j : Fin H) :
    Measurable (fun q : Pol × S ↦ (evalPol q.1).act j q.2) :=
  h.2.1 j

/-- Value function evaluation measurability extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.measurable_evalVal
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a) :
    Measurable (fun q : 𝒱 × S ↦ evalVal q.1 q.2) :=
  h.2.2.1

/-- True parameter measurability extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.measurable_θStar
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a) (j : Fin H) :
    Measurable (θStar j) :=
  h.2.2.2.1 j

/-- Algorithmic randomness measurability extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.measurable_U
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a) (ℓ : Fin L) :
    Measurable (U ℓ) :=
  h.2.2.2.2.1 ℓ

/-- Sampled parameter measurability extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.measurable_θHat
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin H) :
    Measurable (θHat ℓ j) :=
  h.2.2.2.2.2.1 ℓ j

/-- Episode policy measurability extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.measurable_π
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a) (ℓ : Fin L) :
    Measurable (π ℓ) :=
  h.2.2.2.2.2.2.1 ℓ

/-- Virtual value function measurability extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.measurable_Vhat
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin (H + 2)) :
    Measurable (Vhat ℓ j) :=
  h.2.2.2.2.2.2.2.1 ℓ j

/-- State trajectory measurability extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.measurable_s
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin (H + 1)) :
    Measurable (s ℓ j) :=
  h.2.2.2.2.2.2.2.2.1 ℓ j

/-- Action trajectory measurability extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.measurable_a
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin H) :
    Measurable (a ℓ j) :=
  h.2.2.2.2.2.2.2.2.2.1 ℓ j

/-- Shared reward function across parameterized MDPs extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.reward_eq
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (θ₁ θ₂ : Fin H → EuclideanSpace ℝ (Fin d)) :
    (M_lin θ₁).reward = (M_lin θ₂).reward :=
  (h.2.2.2.2.2.2.2.2.2.2.1 θ₁ θ₂).1

/-- Shared initial distribution across parameterized MDPs extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.initDist_eq
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (θ₁ θ₂ : Fin H → EuclideanSpace ℝ (Fin d)) :
    (M_lin θ₁).initDist = (M_lin θ₂).initDist :=
  (h.2.2.2.2.2.2.2.2.2.2.1 θ₁ θ₂).2

/-- True MDP linear mixture property extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.isLinearMixtureKernel_θStar
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a) (ω : Ω) :
    IsLinearMixtureKernel ν φ (M_lin (fun j ↦ θStar j ω)) (fun j ↦ θStar j ω) :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 ω

/-- Virtual MDP linear mixture property extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.isLinearMixtureKernel_θHat
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (ω : Ω) :
    IsLinearMixtureKernel ν φ (M_lin (fun j ↦ θHat ℓ j ω)) (fun j ↦ θHat ℓ j ω) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ ω

/-- Measurable optimal policy selector extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.exists_optPol
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a) :
    ∃ optPol : (Fin H → EuclideanSpace ℝ (Fin d)) → Pol,
      (∀ θ, IsOptimalPolicy (M_lin θ) (evalPol (optPol θ))) ∧ Measurable optPol :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Optimality of `π ℓ` under `M_lin (θHat ℓ)` extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.isOptimalPolicy_π
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (ω : Ω) :
    IsOptimalPolicy (M_lin (fun j ↦ θHat ℓ j ω)) (evalPol (π ℓ ω)) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ ω

/-- Virtual value consistency extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.evalVal_Vhat_eq
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin (H + 2)) (ω : Ω) (s' : S) :
    evalVal (Vhat ℓ j ω) s' =
      valFun (M_lin (fun k ↦ θHat ℓ k ω)) (evalPol (π ℓ ω)) j.1 s' :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ j ω s'

/-- On-policy action execution identity extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.a_eq
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin H) (ω : Ω) :
    a ℓ j ω = (evalPol (π ℓ ω)).act j (s ℓ j.castSucc ω) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ j ω

/-- Independence of episode algorithmic randomness `U ℓ` extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.indepFun_U
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a) (ℓ : Fin L) :
    IndepFun (U ℓ)
      (fun ω ↦ (fun j ↦ θStar j ω, obsHistMap s a ℓ.castSucc ω, algHistMap U ℓ.castSucc ω)) P :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ

/-- Measurability of `θHat ℓ j` given observational history and `U ℓ` extracted from
`IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.measurable_θHat_obs_U
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin H) :
    Measurable[obsHist s a ℓ.castSucc ⊔ MeasurableSpace.comap (U ℓ) inferInstance] (θHat ℓ j) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ j

/-- Measurability of `π ℓ` given histories and `U ℓ` extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.measurable_π_hist_U
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a) (ℓ : Fin L) :
    Measurable[obsHist s a ℓ.castSucc ⊔ algHist U ℓ.castSucc ⊔
      MeasurableSpace.comap (U ℓ) inferInstance] (π ℓ) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ

/-- Measurability of `Vhat ℓ j` given histories and `U ℓ` extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.measurable_Vhat_hist_U
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin (H + 2)) :
    Measurable[obsHist s a ℓ.castSucc ⊔ algHist U ℓ.castSucc ⊔
      MeasurableSpace.comap (U ℓ) inferInstance] (Vhat ℓ j) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ j

/-- Posterior sampling distribution identity extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.condDistrib_θHat_eq
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a) (ℓ : Fin L) :
    condDistrib (fun ω j ↦ θHat ℓ j ω) (obsHistMap s a ℓ.castSucc) P =ᵐ[
      P.map (obsHistMap s a ℓ.castSucc)]
      condDistrib (fun ω j ↦ θStar j ω) (obsHistMap s a ℓ.castSucc) P :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ

/-- Initial state independence extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.indepFun_s_zero
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a) (ℓ : Fin L) :
    IndepFun (s ℓ 0)
      (fun ω ↦ (fun j ↦ θStar j ω, obsHistMap s a ℓ.castSucc ω,
        algHistMap U ℓ.castSucc ω, U ℓ ω)) P :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ

/-- Initial state marginal distribution extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.map_s_zero
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (θ : Fin H → EuclideanSpace ℝ (Fin d)) :
    P.map (s ℓ 0) = (M_lin θ).initDist :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ θ

/-- Markov conditional independence of next state `s ℓ j.succ` extracted from
`IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.condIndep_s_succ
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin H)
    (hm : MeasurableSpace.comap (fun ω ↦ (θStar j ω, s ℓ j.castSucc ω, a ℓ j ω)) inferInstance ≤
      m₀) :
    CondIndep
      (MeasurableSpace.comap (fun ω ↦ (θStar j ω, s ℓ j.castSucc ω, a ℓ j ω)) inferInstance)
      (MeasurableSpace.comap (s ℓ j.succ) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (fun k ↦ θStar k ω, obsHistMap s a ℓ.castSucc ω,
        algHistMap U ℓ.castSucc ω, U ℓ ω, stageObsMap s a Vhat ℓ j.castSucc ω)) inferInstance)
      hm P :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ j hm

/-- Conditional transition expectation identity extracted from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.condExp_s_succ
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin H) (g : S → ℝ)
    (hg : Measurable g) (hbdd : ∃ C : ℝ, ∀ s', |g s'| ≤ C) :
    P[fun ω ↦ g (s ℓ j.succ ω) |
      MeasurableSpace.comap (fun ω ↦ (fun k ↦ θStar k ω, obsHistMap s a ℓ.castSucc ω,
        algHistMap U ℓ.castSucc ω, U ℓ ω, stageObsMap s a Vhat ℓ j.castSucc ω)) inferInstance] =ᵐ[P]
      fun ω ↦ ∫ s', g s' ∂((M_lin (fun k ↦ θStar k ω)).transition j (s ℓ j.castSucc ω) (a ℓ j ω)) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ℓ j g hg hbdd

/-- Observational history sub-$\sigma$-algebra bound from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.obsHist_le
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (k : Fin (L + 1)) : obsHist s a k ≤ m₀ :=
  Papers.arxiv_2403_11175.obsHist_le h.measurable_s h.measurable_a k

/-- Algorithmic history sub-$\sigma$-algebra bound from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.algHist_le
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (k : Fin (L + 1)) : algHist U k ≤ m₀ :=
  Papers.arxiv_2403_11175.algHist_le h.measurable_U k

/-- Value-augmented history sub-$\sigma$-algebra bound from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.augHist_le
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (k : Fin (L + 1)) : augHist s a π Vhat k ≤ m₀ :=
  Papers.arxiv_2403_11175.augHist_le h.measurable_s h.measurable_a
    h.measurable_π h.measurable_Vhat k

/-- Stage history sub-$\sigma$-algebra bound from `IsLinearMixturePSRL`. -/
lemma IsLinearMixturePSRL.stageHist_le
    (h : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin (H + 1)) : stageHist s a π Vhat ℓ j ≤ m₀ :=
  Papers.arxiv_2403_11175.stageHist_le h.measurable_s h.measurable_a h.measurable_π
    h.measurable_Vhat ℓ j

end Projections

end PSRLDefinitions

end Papers.arxiv_2403_11175

end
