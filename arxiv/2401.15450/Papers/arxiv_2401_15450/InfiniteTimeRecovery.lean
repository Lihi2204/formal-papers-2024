module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Aldroubi, Rocio Diaz Martin, Le Gong,
   Javad Mashreghi, Ivan Medri, "Characterization of frames for source recovery from dynamical
   samples", arXiv:2401.15450, https://arxiv.org/abs/2401.15450. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15450.FiniteTimeRecovery

import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Infinite-Time Source Recovery in Generalized and Affine Dynamical Systems

Operator-theoretic formalization of infinite-time source recovery on closed subspaces
$W \subseteq \mathcal{H}$ of a complex Hilbert space $\mathcal{H}$ for general history-dependent
recursive dynamical systems $x_{n+1} = \mathcal{F}_n(x_0, \dots, x_n, w)$ converging to a bounded
linear stationary mapping operator $\mathcal{S} : W \to \mathcal{H}$, and for contractive affine
systems $x_{n+1} = A x_n + w$ with spectral radius $\rho(A) < 1$, from spatial Bessel measurements
$\mathcal{D}(x_0, w) = [\langle x_n, g_j \rangle]_{n \ge 0, \, j \ge 1}$ in
$\mathcal{B}^s(\ell^2, \ell^\infty)$.

## Main declarations

- Generalized systems (`Papers.arxiv_2401_15450`): `genOrbit`, `affineStep`, `nonautoLinearStep`,
  `isLinearMap_stationary_of_unique`, `IsStationaryConvergent`,
  `IsStationaryConvergent.of_stationary_tendsto`.
- Infinite-time measurement matrix (`Papers.arxiv_2401_15450`):
  `norm_analysisCLM_genOrbit_sub_sq_le`, `existsUnique_genInfiniteDataOp`,
  `mem_strongRowSubspace_of_l2LinftyMatrixEntry_genOrbit`, `genInfiniteData`,
  `norm_genInfiniteData_stationary`, `genInfiniteDataLM`.
- Subspace recovery (`Papers.arxiv_2401_15450`): `IsStablyRecoverableInfiniteGen`,
  `subspaceInfiniteReconCLM`, `norm_subspaceInfiniteReconCLM`,
  `tendsto_dualSynthesis_genInfiniteData`, `isStablyRecoverableInfiniteGen_iff_isHilbertFrame`,
  `isStablyRecoverableInfiniteLinear_iff_isHilbertFrame`,
  `tendsto_affineOrbit_inverse_one_sub`, `isStationaryConvergent_affineStep`, `infiniteDataCLM`,
  `IsStablyRecoverableInfinite`, `strongRowTruncFiniteCLM`,
  `IsStablyRecoverableFinite.isStablyRecoverableInfinite`,
  `isStablyRecoverableInfinite_iff_isHilbertFrame_projectedResolvent`,
  `exists_infiniteDim_stablyRecoverableInfinite_subspace_witness`.

## Source correspondence

From `main.tex`:

- Lines 248–278 (`\label{model-2}`, Definition 2.4 `\label{genmod}`):
  `Papers.arxiv_2401_15450.genOrbit`, `Papers.arxiv_2401_15450.affineStep`,
  `Papers.arxiv_2401_15450.nonautoLinearStep`,
  `Papers.arxiv_2401_15450.isLinearMap_stationary_of_unique`,
  `Papers.arxiv_2401_15450.IsStationaryConvergent`.
- Lines 292–298 (Section 2.3(ii)): `Papers.arxiv_2401_15450.IsStablyRecoverableInfiniteGen`,
  `Papers.arxiv_2401_15450.IsStablyRecoverableInfinite`.
- Lines 367–370 (`\label{thmforsubspace-general}`) and 946–1004 (`\label{boundofS2}`):
  `Papers.arxiv_2401_15450.subspaceInfiniteReconCLM`,
  `Papers.arxiv_2401_15450.norm_subspaceInfiniteReconCLM`,
  `Papers.arxiv_2401_15450.isStablyRecoverableInfiniteGen_iff_isHilbertFrame`,
  `Papers.arxiv_2401_15450.isStablyRecoverableInfiniteLinear_iff_isHilbertFrame`.
- Lines 375–377 (`\label{thmforsubspace}`) and 1008–1035 (`\label{rewritemodel}`,
  `\label{E:estim-xn-x}`): `Papers.arxiv_2401_15450.tendsto_affineOrbit_inverse_one_sub`,
  `Papers.arxiv_2401_15450.isStationaryConvergent_affineStep`,
  `Papers.arxiv_2401_15450.infiniteDataCLM`,
  `Papers.arxiv_2401_15450.isStablyRecoverableInfinite_iff_isHilbertFrame_projectedResolvent`.
- Lines 917–943 (Lemma 6.1 `\label{lemma: D in B}`, `\label{E:estim-xn-x2}`,
  `\label{E:estim-xi-x2}`): `Papers.arxiv_2401_15450.norm_analysisCLM_genOrbit_sub_sq_le`,
  `Papers.arxiv_2401_15450.existsUnique_genInfiniteDataOp`,
  `Papers.arxiv_2401_15450.mem_strongRowSubspace_of_l2LinftyMatrixEntry_genOrbit`,
  `Papers.arxiv_2401_15450.genInfiniteData`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2401_15450

/-! ### 1. Generalized recursive dynamical orbits and stationarity -/

section GenOrbit

private def genOrbitPrefix {α β : Type*} (F : ∀ n : ℕ, (Fin (n + 1) → α) × β → α)
    (x₀ : α) (w : β) : ∀ n : ℕ, Fin (n + 1) → α :=
  Nat.rec (fun _ ↦ x₀) (fun n prev ↦ Fin.snoc (α := fun _ ↦ α) prev (F n (prev, w)))
private lemma genOrbitPrefix_castSucc {α β : Type*} (F : ∀ n : ℕ, (Fin (n + 1) → α) × β → α)
    (x₀ : α) (w : β) (n : ℕ) (k : Fin (n + 1)) :
    genOrbitPrefix F x₀ w (n + 1) k.castSucc = genOrbitPrefix F x₀ w n k := by
  change Fin.snoc (α := fun _ ↦ α) (genOrbitPrefix F x₀ w n)
      (F n (genOrbitPrefix F x₀ w n, w)) k.castSucc = _
  exact Fin.snoc_castSucc _ _ k

/-- State trajectory `n ↦ x_n` of `x_0 = x₀`, `x_{n+1} = F n ((x_0, …, x_n), w)`. -/
def genOrbit {α β : Type*} (F : ∀ n : ℕ, (Fin (n + 1) → α) × β → α) (x₀ : α) (w : β) (n : ℕ) : α :=
  (Nat.rec (motive := fun m ↦ Fin (m + 1) → α) (fun _ ↦ x₀)
    (fun m prev ↦ Fin.snoc (α := fun _ ↦ α) prev (F m (prev, w))) n) (Fin.last n)
/-- Definitional equation for `InnerProductSpace.genOrbit`. -/
theorem genOrbit_def {α β : Type*} (F : ∀ n : ℕ, (Fin (n + 1) → α) × β → α)
    (x₀ : α) (w : β) (n : ℕ) :
    genOrbit F x₀ w n = (Nat.rec (motive := fun m ↦ Fin (m + 1) → α) (fun _ ↦ x₀)
      (fun m prev ↦ Fin.snoc (α := fun _ ↦ α) prev (F m (prev, w))) n) (Fin.last n) := by rfl

private lemma genOrbitPrefix_eq_genOrbit {α β : Type*} (F : ∀ n : ℕ, (Fin (n + 1) → α) × β → α)
    (x₀ : α) (w : β) : ∀ (n : ℕ) (k : Fin (n + 1)), genOrbitPrefix F x₀ w n k = genOrbit F x₀ w k
  | 0, k => by have hk : k = 0 := Fin.eq_zero k; subst hk; rfl
  | n + 1, k => Fin.lastCases rfl (fun j ↦ by
      rw [genOrbitPrefix_castSucc, genOrbitPrefix_eq_genOrbit F x₀ w n j, Fin.val_castSucc]) k

/-- Initial-state evaluation `genOrbit F x₀ w 0 = x₀`. -/
@[simp, grind =] theorem genOrbit_zero {α β : Type*} (F : ∀ n : ℕ, (Fin (n + 1) → α) × β → α)
    (x₀ : α) (w : β) : genOrbit F x₀ w 0 = x₀ := by rfl
/-- Recursive step equation `genOrbit F x₀ w (n + 1) = F n (fun k ↦ genOrbit F x₀ w k, w)`. -/
@[simp, grind =] theorem genOrbit_succ {α β : Type*} (F : ∀ n : ℕ, (Fin (n + 1) → α) × β → α)
    (x₀ : α) (w : β) (n : ℕ) :
    genOrbit F x₀ w (n + 1) = F n (fun k : Fin (n + 1) ↦ genOrbit F x₀ w k, w) := by
  change Fin.snoc (α := fun _ ↦ α) (genOrbitPrefix F x₀ w n)
      (F n (genOrbitPrefix F x₀ w n, w)) (Fin.last (n + 1)) = _
  rw [Fin.snoc_last]
  exact congrArg (F n) (Prod.ext (funext fun k ↦ genOrbitPrefix_eq_genOrbit F x₀ w n k) rfl)

/-- Constant trajectory when `x₀` is fixed by every step map `F n` at constant history. -/
theorem genOrbit_eq_const_of_fixed {α β : Type*} {F : ∀ n : ℕ, (Fin (n + 1) → α) × β → α}
    {x₀ : α} {w : β} (h : ∀ n : ℕ, F n (fun _ ↦ x₀, w) = x₀) (n : ℕ) :
    genOrbit F x₀ w n = x₀ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      have hprev : (fun k : Fin (m + 1) ↦ genOrbit F x₀ w k) = fun _ ↦ x₀ :=
        funext fun k ↦ ih k k.isLt
      rw [genOrbit_succ, hprev, h m]

end GenOrbit

section GenOrbitLinear

variable {H : Type*} [AddCommMonoid H] [Module ℂ H] {W : Submodule ℂ H}

/-- Joint additivity of `(x₀, w) ↦ genOrbit (fun m ↦ ⇑(L m)) x₀ w n` for linear step maps `L`. -/
theorem genOrbit_linear_add (L : ∀ n : ℕ, ((Fin (n + 1) → H) × W) →ₗ[ℂ] H)
    (x₁ x₂ : H) (w₁ w₂ : W) (n : ℕ) : genOrbit (fun m ↦ ⇑(L m)) (x₁ + x₂) (w₁ + w₂) n =
      genOrbit (fun m ↦ ⇑(L m)) x₁ w₁ n + genOrbit (fun m ↦ ⇑(L m)) x₂ w₂ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have harg : ((fun k : Fin (m + 1) ↦ genOrbit (fun i ↦ ⇑(L i)) (x₁ + x₂) (w₁ + w₂) k),
          w₁ + w₂) = ((fun k : Fin (m + 1) ↦ genOrbit (fun i ↦ ⇑(L i)) x₁ w₁ k), w₁) +
            ((fun k : Fin (m + 1) ↦ genOrbit (fun i ↦ ⇑(L i)) x₂ w₂ k), w₂) :=
        Prod.ext (funext fun k ↦ ih k k.isLt) rfl
      rw [genOrbit_succ, genOrbit_succ, genOrbit_succ, harg, map_add]

/-- Joint `ℂ`-homogeneity of `(x₀, w) ↦ genOrbit (fun m ↦ ⇑(L m)) x₀ w n` for linear `L`. -/
theorem genOrbit_linear_smul (L : ∀ n : ℕ, ((Fin (n + 1) → H) × W) →ₗ[ℂ] H)
    (c : ℂ) (x₀ : H) (w : W) (n : ℕ) :
    genOrbit (fun m ↦ ⇑(L m)) (c • x₀) (c • w) n = c • genOrbit (fun m ↦ ⇑(L m)) x₀ w n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have harg : ((fun k : Fin (m + 1) ↦ genOrbit (fun i ↦ ⇑(L i)) (c • x₀) (c • w) k), c • w) =
          c • ((fun k : Fin (m + 1) ↦ genOrbit (fun i ↦ ⇑(L i)) x₀ w k), w) :=
        Prod.ext (funext fun k ↦ ih k k.isLt) rfl
      rw [genOrbit_succ, genOrbit_succ, harg, map_smul]

/-- If every step map `L n` is `ℂ`-linear and each source `w : W` admits a unique stationary
initial state `S₀ w`, then `S₀ : W → H` is automatically `ℂ`-linear. -/
theorem isLinearMap_stationary_of_unique (L : ∀ n : ℕ, ((Fin (n + 1) → H) × W) →ₗ[ℂ] H)
    {S₀ : W → H} (hstat : ∀ (w : W) (n : ℕ), genOrbit (fun m ↦ ⇑(L m)) (S₀ w) w (n + 1) = S₀ w)
    (huniq : ∀ (w : W) (x₀ : H),
      (∀ n : ℕ, genOrbit (fun m ↦ ⇑(L m)) x₀ w (n + 1) = x₀) → x₀ = S₀ w) : IsLinearMap ℂ S₀ where
  map_add w₁ w₂ := (huniq (w₁ + w₂) (S₀ w₁ + S₀ w₂) fun n ↦ by
    rw [genOrbit_linear_add, hstat w₁ n, hstat w₂ n]).symm
  map_smul c w := (huniq (c • w) (c • S₀ w) fun n ↦ by rw [genOrbit_linear_smul, hstat w n]).symm

end GenOrbitLinear

section ConcreteSteps

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Bounded linear step map `((x_0, …, x_n), w) ↦ A x_n + w` for `w ∈ W`. -/
def affineStep (A : H →L[ℂ] H) (W : Submodule ℂ H) (n : ℕ) : ((Fin (n + 1) → H) × W) →L[ℂ] H :=
  A.comp ((ContinuousLinearMap.proj (Fin.last n)).comp
      (ContinuousLinearMap.fst ℂ (Fin (n + 1) → H) W)) +
    W.subtypeL.comp (ContinuousLinearMap.snd ℂ (Fin (n + 1) → H) W)
/-- Definitional equation for `InnerProductSpace.affineStep`. -/
theorem affineStep_def (A : H →L[ℂ] H) (W : Submodule ℂ H) (n : ℕ) :
    affineStep A W n = A.comp ((ContinuousLinearMap.proj (Fin.last n)).comp
        (ContinuousLinearMap.fst ℂ (Fin (n + 1) → H) W)) +
      W.subtypeL.comp (ContinuousLinearMap.snd ℂ (Fin (n + 1) → H) W) := by rfl
/-- Evaluation of `affineStep A W n` at `p`. -/
@[simp, grind =] theorem affineStep_apply (A : H →L[ℂ] H) (W : Submodule ℂ H) (n : ℕ)
    (p : (Fin (n + 1) → H) × W) : affineStep A W n p = A (p.1 (Fin.last n)) + (p.2 : H) := by rfl
/-- Specializing `genOrbit` to `affineStep A W` recovers `affineOrbit A x₀ (w : H)`. -/
@[simp] theorem genOrbit_affineStep (A : H →L[ℂ] H) (W : Submodule ℂ H) (x₀ : H) (w : W) (n : ℕ) :
    genOrbit (fun m ↦ ⇑(affineStep A W m)) x₀ w n = affineOrbit A x₀ (w : H) n := by
  induction n with
  | zero => rw [genOrbit_zero, affineOrbit_zero]
  | succ m ih =>
    rw [genOrbit_succ, affineStep_apply]; dsimp only; rw [Fin.val_last, ih, affineOrbit_succ]

/-- Bounded linear step map `((x_0, …, x_n), w) ↦ ∑ k, A n k (x_k) + B n w` for non-autonomous
full-history linear recursions. -/
def nonautoLinearStep {W : Submodule ℂ H} (A : ∀ n : ℕ, Fin (n + 1) → (H →L[ℂ] H))
    (B : ℕ → (W →L[ℂ] H)) (n : ℕ) : ((Fin (n + 1) → H) × W) →L[ℂ] H :=
  (∑ k : Fin (n + 1), (A n k).comp ((ContinuousLinearMap.proj k).comp
      (ContinuousLinearMap.fst ℂ (Fin (n + 1) → H) W))) +
    (B n).comp (ContinuousLinearMap.snd ℂ (Fin (n + 1) → H) W)
/-- Definitional equation for `InnerProductSpace.nonautoLinearStep`. -/
theorem nonautoLinearStep_def {W : Submodule ℂ H} (A : ∀ n : ℕ, Fin (n + 1) → (H →L[ℂ] H))
    (B : ℕ → (W →L[ℂ] H)) (n : ℕ) :
    nonautoLinearStep A B n = (∑ k : Fin (n + 1), (A n k).comp ((ContinuousLinearMap.proj k).comp
        (ContinuousLinearMap.fst ℂ (Fin (n + 1) → H) W))) +
      (B n).comp (ContinuousLinearMap.snd ℂ (Fin (n + 1) → H) W) := by rfl
/-- Evaluation of `nonautoLinearStep A B n` at `p`. -/
@[simp, grind =] theorem nonautoLinearStep_apply {W : Submodule ℂ H}
    (A : ∀ n : ℕ, Fin (n + 1) → (H →L[ℂ] H)) (B : ℕ → (W →L[ℂ] H)) (n : ℕ)
    (p : (Fin (n + 1) → H) × W) :
    nonautoLinearStep A B n p = ∑ k : Fin (n + 1), A n k (p.1 k) + B n p.2 := by
  simp [nonautoLinearStep_def]
/-- One-step recursion formula for `genOrbit` driven by `nonautoLinearStep A B`. -/
theorem genOrbit_nonautoLinearStep_succ {W : Submodule ℂ H}
    (A : ∀ n : ℕ, Fin (n + 1) → (H →L[ℂ] H)) (B : ℕ → (W →L[ℂ] H)) (x₀ : H) (w : W) (n : ℕ) :
    genOrbit (fun m ↦ ⇑(nonautoLinearStep A B m)) x₀ w (n + 1) =
      (∑ k : Fin (n + 1), A n k (genOrbit (fun m ↦ ⇑(nonautoLinearStep A B m)) x₀ w k)) +
        B n w := by simp

end ConcreteSteps

section StationaryConvergent

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {W : Submodule ℂ H}

/-- Stationarity and global norm convergence of a recursive dynamical system `F` on `(H, W)` with
bounded linear stationary mapping operator `S : W →L[ℂ] H`: `S w` is the unique stationary initial
state for `w`, and `genOrbit F x₀ w n → S w` in norm as `n → ∞` for all `x₀ : H` and `w : W`. -/
def IsStationaryConvergent (F : ∀ n : ℕ, (Fin (n + 1) → H) × W → H) (S : W →L[ℂ] H) : Prop :=
  (∀ (w : W) (n : ℕ), genOrbit F (S w) w (n + 1) = S w) ∧
    (∀ (w : W) (x₀ : H), (∀ n : ℕ, genOrbit F x₀ w (n + 1) = x₀) → x₀ = S w) ∧
    (∀ (x₀ : H) (w : W), Tendsto (genOrbit F x₀ w) atTop (𝓝 (S w)))
/-- Definitional equation for `InnerProductSpace.IsStationaryConvergent`. -/
theorem isStationaryConvergent_def (F : ∀ n : ℕ, (Fin (n + 1) → H) × W → H) (S : W →L[ℂ] H) :
    IsStationaryConvergent F S = ((∀ (w : W) (n : ℕ), genOrbit F (S w) w (n + 1) = S w) ∧
      (∀ (w : W) (x₀ : H), (∀ n : ℕ, genOrbit F x₀ w (n + 1) = x₀) → x₀ = S w) ∧
      (∀ (x₀ : H) (w : W), Tendsto (genOrbit F x₀ w) atTop (𝓝 (S w)))) := by rfl
/-- Equivalence unfolding `IsStationaryConvergent F S`. -/
@[simp, grind =] theorem isStationaryConvergent_iff
    {F : ∀ n : ℕ, (Fin (n + 1) → H) × W → H} {S : W →L[ℂ] H} : IsStationaryConvergent F S ↔
      (∀ (w : W) (n : ℕ), genOrbit F (S w) w (n + 1) = S w) ∧
        (∀ (w : W) (x₀ : H), (∀ n : ℕ, genOrbit F x₀ w (n + 1) = x₀) → x₀ = S w) ∧
        (∀ (x₀ : H) (w : W), Tendsto (genOrbit F x₀ w) atTop (𝓝 (S w))) := by rfl
/-- Stationarity at `n + 1` starting from `S w`. -/
theorem IsStationaryConvergent.stationary {F : ∀ n : ℕ, (Fin (n + 1) → H) × W → H}
    {S : W →L[ℂ] H} (hFS : IsStationaryConvergent F S) (w : W) (n : ℕ) :
    genOrbit F (S w) w (n + 1) = S w := hFS.1 w n
/-- Uniqueness of the stationary initial state `S w`. -/
theorem IsStationaryConvergent.unique_stationary {F : ∀ n : ℕ, (Fin (n + 1) → H) × W → H}
    {S : W →L[ℂ] H} (hFS : IsStationaryConvergent F S) {w : W} {x₀ : H}
    (hx₀ : ∀ n : ℕ, genOrbit F x₀ w (n + 1) = x₀) : x₀ = S w := hFS.2.1 w x₀ hx₀
/-- Convergence `genOrbit F x₀ w n → S w` in `H` as `n → ∞`. -/
theorem IsStationaryConvergent.tendsto_stationary {F : ∀ n : ℕ, (Fin (n + 1) → H) × W → H}
    {S : W →L[ℂ] H} (hFS : IsStationaryConvergent F S) (x₀ : H) (w : W) :
    Tendsto (genOrbit F x₀ w) atTop (𝓝 (S w)) := hFS.2.2 x₀ w
/-- Stationarity `genOrbit F (S w) w n = S w` for all `n : ℕ` (including `n = 0`). -/
theorem IsStationaryConvergent.genOrbit_stationary
    {F : ∀ n : ℕ, (Fin (n + 1) → H) × W → H} {S : W →L[ℂ] H}
    (hFS : IsStationaryConvergent F S) (w : W) (n : ℕ) : genOrbit F (S w) w n = S w := by
  cases n with | zero => rfl | succ m => exact hFS.stationary w m
/-- Constructor for `IsStationaryConvergent` deriving uniqueness of stationary states from
stationarity and global norm convergence in `H`. -/
theorem IsStationaryConvergent.of_stationary_tendsto {F : ∀ n : ℕ, (Fin (n + 1) → H) × W → H}
    {S : W →L[ℂ] H} (hstat : ∀ (w : W) (n : ℕ), genOrbit F (S w) w (n + 1) = S w)
    (htend : ∀ (x₀ : H) (w : W), Tendsto (genOrbit F x₀ w) atTop (𝓝 (S w))) :
    IsStationaryConvergent F S :=
  ⟨hstat, fun w _ hx₀ ↦ tendsto_nhds_unique ((funext hx₀).symm ▸ tendsto_const_nhds)
    ((tendsto_add_atTop_iff_nat 1).mpr (htend _ w)), htend⟩

end StationaryConvergent

/-! ### 2. Infinite-time measurement matrix in `strongRowSubspace` -/

section GenInfiniteOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma apply_single_eq_l2LinftyMatrixEntry_mul
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) (n j : ℕ) (a : ℂ) :
    D (lp.single 2 j a) n = l2LinftyMatrixEntry D n j * a := by
  have hsingle : lp.single 2 j a = a • (lp.single 2 j (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) := by
    ext k; simp [lp.single_apply, Pi.single_apply]
  rw [hsingle, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
    l2LinftyMatrixEntry_apply]

section FixedSystem

variable {W : Submodule ℂ H} {F : ∀ n : ℕ, (Fin (n + 1) → H) × W → H} {S : W →L[ℂ] H}

/-- Optimal-Bessel `ℓ²` row-deviation bound
`‖T_g(x_n) - T_g(S w)‖ ^ 2 ≤ optimalBesselBound g * ‖x_n - S w‖ ^ 2`. -/
theorem norm_analysisCLM_genOrbit_sub_sq_le (F : ∀ n : ℕ, (Fin (n + 1) → H) × W → H)
    (S : W →L[ℂ] H) {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) (x₀ : H) (w : W) (n : ℕ) :
    ‖hg.analysisCLM (genOrbit F x₀ w n) - hg.analysisCLM (S w)‖ ^ 2 ≤
      optimalBesselBound g * ‖genOrbit F x₀ w n - S w‖ ^ 2 := by
  rw [← map_sub, hg.norm_analysisCLM_apply_sq]
  exact (isBesselFamily_optimalBesselBound hg).tsum_le (genOrbit F x₀ w n - S w)

/-- Convergence of spatial Bessel measurement rows `n ↦ hg.analysisCLM (genOrbit F x₀ w n)` to
`hg.analysisCLM (S w)` in `ℓ²(ℕ, ℂ)`. -/
theorem tendsto_analysisCLM_genOrbit (hFS : IsStationaryConvergent F S) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (x₀ : H) (w : W) :
    Tendsto (fun n ↦ hg.analysisCLM (genOrbit F x₀ w n)) atTop (𝓝 (hg.analysisCLM (S w))) :=
  (hg.analysisCLM.continuous.tendsto (S w)).comp (hFS.tendsto_stationary x₀ w)

/-- Existence and uniqueness of `D : ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)` with canonical matrix entries
`⟪g j, genOrbit F x₀ w n⟫_ℂ` for a stationary-convergent system `(F, S)` and Bessel sequence `g`. -/
theorem existsUnique_genInfiniteDataOp (hFS : IsStationaryConvergent F S) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (x₀ : H) (w : W) :
    ∃! D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤,
      ∀ n j : ℕ, l2LinftyMatrixEntry D n j = ⟪g j, genOrbit F x₀ w n⟫_ℂ := by
  let r : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ hg.analysisCLM (genOrbit F x₀ w n)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto r (tendsto_analysisCLM_genOrbit hFS hg x₀ w))
  have hr : ∀ n : ℕ, ‖r n‖ ≤ C := fun n ↦ hC (r n) ⟨n, rfl⟩
  exact ⟨ofBoundedL2Rows r C hr, fun n j ↦ by simp [r],
    fun D hD ↦ eq_of_l2LinftyMatrixEntry_eq fun n j ↦ (hD n j).trans (by simp [r])⟩

/-- Every operator `D : ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)` with matrix entries `⟪g j, genOrbit F x₀ w n⟫_ℂ`
for a stationary-convergent system `(F, S)` belongs to `strongRowSubspace`. -/
theorem mem_strongRowSubspace_of_l2LinftyMatrixEntry_genOrbit (hFS : IsStationaryConvergent F S)
    {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) {x₀ : H} {w : W}
    {D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤}
    (hD : ∀ n j : ℕ, l2LinftyMatrixEntry D n j = ⟪g j, genOrbit F x₀ w n⟫_ℂ) :
    D ∈ strongRowSubspace := by
  rw [mem_strongRowSubspace_iff]
  have hrow : l2LinftyRow D = fun n ↦ hg.analysisCLM (genOrbit F x₀ w n) := by
    ext n j; rw [l2LinftyRow_apply, hD n j, hg.analysisCLM_apply]
  exact ⟨hg.analysisCLM (S w), hrow ▸ tendsto_analysisCLM_genOrbit hFS hg x₀ w⟩

/-- Infinite-time measurement operator `𝒟(x₀, w) ∈ strongRowSubspace` with `(n, j)` matrix entry
`⟪g j, genOrbit F x₀ w n⟫_ℂ`. -/
def genInfiniteData (hFS : IsStationaryConvergent F S) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (x₀ : H) (w : W) : strongRowSubspace :=
  ⟨(existsUnique_genInfiniteDataOp hFS hg x₀ w).choose,
    mem_strongRowSubspace_of_l2LinftyMatrixEntry_genOrbit hFS hg
      (existsUnique_genInfiniteDataOp hFS hg x₀ w).choose_spec.1⟩
/-- Definitional equation for `InnerProductSpace.genInfiniteData`. -/
theorem genInfiniteData_def (hFS : IsStationaryConvergent F S) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (x₀ : H) (w : W) :
    genInfiniteData hFS hg x₀ w = ⟨(existsUnique_genInfiniteDataOp hFS hg x₀ w).choose,
      mem_strongRowSubspace_of_l2LinftyMatrixEntry_genOrbit hFS hg
        (existsUnique_genInfiniteDataOp hFS hg x₀ w).choose_spec.1⟩ := by rfl
/-- Canonical `(n, j)` matrix entry of `genInfiniteData hFS hg x₀ w`. -/
theorem l2LinftyMatrixEntry_genInfiniteData (hFS : IsStationaryConvergent F S) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (x₀ : H) (w : W) (n j : ℕ) :
    l2LinftyMatrixEntry (genInfiniteData hFS hg x₀ w).1 n j = ⟪g j, genOrbit F x₀ w n⟫_ℂ :=
  (existsUnique_genInfiniteDataOp hFS hg x₀ w).choose_spec.1 n j
/-- Action of `genInfiniteData hFS hg x₀ w` on a basis vector `lp.single 2 j a`. -/
@[simp, grind =] theorem genInfiniteData_single_apply (hFS : IsStationaryConvergent F S)
    {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) (x₀ : H) (w : W) (j : ℕ) (a : ℂ) (n : ℕ) :
    (genInfiniteData hFS hg x₀ w).1 (lp.single 2 j a) n = ⟪g j, genOrbit F x₀ w n⟫_ℂ * a := by
  rw [apply_single_eq_l2LinftyMatrixEntry_mul, l2LinftyMatrixEntry_genInfiniteData]
/-- The `n`-th `ℓ²` row of `genInfiniteData hFS hg x₀ w` is `hg.analysisCLM (genOrbit F x₀ w n)`. -/
@[simp, grind =] theorem l2LinftyRow_genInfiniteData (hFS : IsStationaryConvergent F S)
    {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) (x₀ : H) (w : W) (n : ℕ) :
    l2LinftyRow (genInfiniteData hFS hg x₀ w).1 n = hg.analysisCLM (genOrbit F x₀ w n) := by
  ext j; simp
/-- Row limit `strongRowLimit (genInfiniteData hFS hg x₀ w) = hg.analysisCLM (S w)`. -/
@[simp, grind =] theorem strongRowLimit_genInfiniteData (hFS : IsStationaryConvergent F S)
    {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) (x₀ : H) (w : W) :
    strongRowLimit (genInfiniteData hFS hg x₀ w) = hg.analysisCLM (S w) :=
  strongRowLimit_eq_of_tendsto <| (funext (l2LinftyRow_genInfiniteData hFS hg x₀ w)).symm ▸
    tendsto_analysisCLM_genOrbit hFS hg x₀ w
/-- At the stationary state `x₀ = S w`, `genInfiniteData` equals `constRowCLM (T_g (S w))`. -/
@[simp, grind =] theorem coe_genInfiniteData_stationary (hFS : IsStationaryConvergent F S)
    {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) (w : W) :
    ((genInfiniteData hFS hg (S w) w : strongRowSubspace) :
      lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) = constRowCLM (hg.analysisCLM (S w)) :=
  eq_of_l2LinftyMatrixEntry_eq fun n j ↦ by
    rw [l2LinftyMatrixEntry_genInfiniteData, hFS.genOrbit_stationary,
      ← l2LinftyRow_apply, l2LinftyRow_constRowCLM, hg.analysisCLM_apply]
/-- At `x₀ = S w`, `‖genInfiniteData hFS hg (S w) w‖ = ‖hg.analysisCLM (S w)‖`. -/
theorem norm_genInfiniteData_stationary (hFS : IsStationaryConvergent F S) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (w : W) :
    ‖genInfiniteData hFS hg (S w) w‖ = ‖hg.analysisCLM (S w)‖ := by
  change ‖((genInfiniteData hFS hg (S w) w : strongRowSubspace) :
      lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤)‖ = _
  rw [coe_genInfiniteData_stationary, norm_constRowCLM]
/-- Independence of `genInfiniteData` from the chosen Bessel bound `B`. -/
theorem genInfiniteData_eq_of_isBesselFamily (hFS : IsStationaryConvergent F S) {g : ℕ → H}
    {B₁ B₂ : ℝ} (hg₁ : IsBesselFamily ℂ g B₁) (hg₂ : IsBesselFamily ℂ g B₂) (x₀ : H) (w : W) :
    genInfiniteData hFS hg₁ x₀ w = genInfiniteData hFS hg₂ x₀ w :=
  Subtype.ext (eq_of_l2LinftyMatrixEntry_eq fun n j ↦ by simp)

/-- Stable infinite-time recovery of sources `w ∈ W` for a stationary-convergent system `(F, S)`
via a bounded linear reconstruction operator `R : strongRowSubspace →L[ℂ] H`. -/
def IsStablyRecoverableInfiniteGen (hFS : IsStationaryConvergent F S) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) : Prop :=
  ∃ R : strongRowSubspace →L[ℂ] H, ∀ (x₀ : H) (w : W), R (genInfiniteData hFS hg x₀ w) = (w : H)
/-- Definitional equation for `InnerProductSpace.IsStablyRecoverableInfiniteGen`. -/
theorem isStablyRecoverableInfiniteGen_def (hFS : IsStationaryConvergent F S) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) :
    IsStablyRecoverableInfiniteGen hFS hg = (∃ R : strongRowSubspace →L[ℂ] H,
      ∀ (x₀ : H) (w : W), R (genInfiniteData hFS hg x₀ w) = (w : H)) := by rfl
/-- Equivalence unfolding `IsStablyRecoverableInfiniteGen hFS hg`. -/
@[simp, grind =] theorem isStablyRecoverableInfiniteGen_iff {hFS : IsStationaryConvergent F S}
    {g : ℕ → H} {B : ℝ} {hg : IsBesselFamily ℂ g B} :
    IsStablyRecoverableInfiniteGen hFS hg ↔ ∃ R : strongRowSubspace →L[ℂ] H,
      ∀ (x₀ : H) (w : W), R (genInfiniteData hFS hg x₀ w) = (w : H) := by rfl
/-- Independence of `IsStablyRecoverableInfiniteGen` from the chosen Bessel bound `B`. -/
theorem isStablyRecoverableInfiniteGen_iff_of_isBesselFamily (hFS : IsStationaryConvergent F S)
    {g : ℕ → H} {B₁ B₂ : ℝ} (hg₁ : IsBesselFamily ℂ g B₁) (hg₂ : IsBesselFamily ℂ g B₂) :
    IsStablyRecoverableInfiniteGen hFS hg₁ ↔ IsStablyRecoverableInfiniteGen hFS hg₂ := by
  simp only [isStablyRecoverableInfiniteGen_iff, genInfiniteData_eq_of_isBesselFamily hFS hg₁ hg₂]

end FixedSystem

/-- `ℂ`-linear infinite-time measurement map `(H × W) →ₗ[ℂ] strongRowSubspace` for linear `L`. -/
def genInfiniteDataLM {W : Submodule ℂ H} {L : ∀ n : ℕ, ((Fin (n + 1) → H) × W) →ₗ[ℂ] H}
    {S : W →L[ℂ] H} (hLS : IsStationaryConvergent (fun n ↦ ⇑(L n)) S) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) : (H × W) →ₗ[ℂ] strongRowSubspace where
  toFun p := genInfiniteData hLS hg p.1 p.2
  map_add' p q := Subtype.ext <| eq_of_l2LinftyMatrixEntry_eq fun n j ↦ by
    simp [genOrbit_linear_add, inner_add_right]
  map_smul' c p := Subtype.ext <| eq_of_l2LinftyMatrixEntry_eq fun n j ↦ by
    simp [genOrbit_linear_smul, inner_smul_right]
/-- Definitional equation for `InnerProductSpace.genInfiniteDataLM`. -/
theorem genInfiniteDataLM_def {W : Submodule ℂ H} {L : ∀ n : ℕ, ((Fin (n + 1) → H) × W) →ₗ[ℂ] H}
    {S : W →L[ℂ] H} (hLS : IsStationaryConvergent (fun n ↦ ⇑(L n)) S) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) : (genInfiniteDataLM hLS hg : H × W → strongRowSubspace) =
      fun p ↦ genInfiniteData hLS hg p.1 p.2 := by rfl
/-- Evaluation of `genInfiniteDataLM hLS hg` at `p : H × W`. -/
@[simp, grind =] theorem genInfiniteDataLM_apply {W : Submodule ℂ H}
    {L : ∀ n : ℕ, ((Fin (n + 1) → H) × W) →ₗ[ℂ] H} {S : W →L[ℂ] H}
    (hLS : IsStationaryConvergent (fun n ↦ ⇑(L n)) S) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (p : H × W) :
    genInfiniteDataLM hLS hg p = genInfiniteData hLS hg p.1 p.2 := by rfl

end GenInfiniteOperator

/-! ### 3. Stable infinite-time subspace recovery for generalized systems -/

section GenInfiniteRecovery

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Canonical bounded linear subspace reconstruction operator `strongRowSubspace →L[ℂ] H` built
from the canonical dual frame of `{S^* g_j}` in `W` composed with `strongRowReconCLM` and
`W.subtypeL`. -/
def subspaceInfiniteReconCLM (W : Submodule ℂ H) [CompleteSpace W] {S : W →L[ℂ] H} {g : ℕ → H}
    {c C : ℝ} (hf : IsHilbertFrame ℂ (fun j ↦ S.adjoint (g j)) c C) : strongRowSubspace →L[ℂ] H :=
  W.subtypeL.comp (strongRowReconCLM hf.isHilbertFrame_dualFamily.isBesselFamily)
/-- Definitional equation for `InnerProductSpace.subspaceInfiniteReconCLM`. -/
theorem subspaceInfiniteReconCLM_def (W : Submodule ℂ H) [CompleteSpace W] {S : W →L[ℂ] H}
    {g : ℕ → H} {c C : ℝ} (hf : IsHilbertFrame ℂ (fun j ↦ S.adjoint (g j)) c C) :
    subspaceInfiniteReconCLM W hf =
      W.subtypeL.comp (strongRowReconCLM hf.isHilbertFrame_dualFamily.isBesselFamily) := by rfl
/-- Evaluation of `subspaceInfiniteReconCLM W hf` at `D : strongRowSubspace`. -/
@[simp, grind =] theorem subspaceInfiniteReconCLM_apply (W : Submodule ℂ H) [CompleteSpace W]
    {S : W →L[ℂ] H} {g : ℕ → H} {c C : ℝ}
    (hf : IsHilbertFrame ℂ (fun j ↦ S.adjoint (g j)) c C) (D : strongRowSubspace) :
    subspaceInfiniteReconCLM W hf D =
      (strongRowReconCLM hf.isHilbertFrame_dualFamily.isBesselFamily D : H) := by rfl

/-- Exact source recovery `subspaceInfiniteReconCLM W hf (genInfiniteData hFS hg x₀ w) = (w : H)`
whenever `{S^* g_j}` is a Hilbert frame for the closed subspace `W`. -/
theorem subspaceInfiniteReconCLM_genInfiniteData (W : Submodule ℂ H) [CompleteSpace W]
    {F : ∀ n : ℕ, (Fin (n + 1) → H) × W → H} {S : W →L[ℂ] H}
    (hFS : IsStationaryConvergent F S) {g : ℕ → H} {B c C : ℝ} (hg : IsBesselFamily ℂ g B)
    (hf : IsHilbertFrame ℂ (fun j ↦ S.adjoint (g j)) c C) (x₀ : H) (w : W) :
    subspaceInfiniteReconCLM W hf (genInfiniteData hFS hg x₀ w) = (w : H) := by
  have han : hg.analysisCLM (S w) = hf.isBesselFamily.analysisCLM w := by
    ext j; simp [ContinuousLinearMap.adjoint_inner_left]
  simp [han]

/-- Exact operator norm `‖subspaceInfiniteReconCLM W hf‖ = √(optimalBesselBound hf.dualFamily)`. -/
theorem norm_subspaceInfiniteReconCLM (W : Submodule ℂ H) [CompleteSpace W] {S : W →L[ℂ] H}
    {g : ℕ → H} {c C : ℝ} (hf : IsHilbertFrame ℂ (fun j ↦ S.adjoint (g j)) c C) :
    ‖subspaceInfiniteReconCLM W hf‖ = Real.sqrt (optimalBesselBound hf.dualFamily) := by
  let R₀ := strongRowReconCLM hf.isHilbertFrame_dualFamily.isBesselFamily
  rw [← norm_strongRowReconCLM hf.isHilbertFrame_dualFamily.isBesselFamily]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R₀) fun D ↦ ?_
    simpa [subspaceInfiniteReconCLM_apply, R₀] using R₀.le_opNorm D
  · refine R₀.opNorm_le_bound (norm_nonneg (subspaceInfiniteReconCLM W hf)) fun D ↦ ?_
    simpa [subspaceInfiniteReconCLM_apply, R₀] using (subspaceInfiniteReconCLM W hf).le_opNorm D

/-- Row-wise dual-frame synthesis `n ↦ (T_{\tilde{g}}^* r_n : H)` of `genInfiniteData hFS hg x₀ w`
converges in `H` to `(w : H)` as `n → ∞`. -/
theorem tendsto_dualSynthesis_genInfiniteData (W : Submodule ℂ H) [CompleteSpace W]
    {F : ∀ n : ℕ, (Fin (n + 1) → H) × W → H} {S : W →L[ℂ] H}
    (hFS : IsStationaryConvergent F S) {g : ℕ → H} {B c C : ℝ} (hg : IsBesselFamily ℂ g B)
    (hf : IsHilbertFrame ℂ (fun j ↦ S.adjoint (g j)) c C) (x₀ : H) (w : W) :
    Tendsto (fun n ↦ (hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM
      (l2LinftyRow (genInfiniteData hFS hg x₀ w).1 n) : H)) atTop (𝓝 (w : H)) := by
  have hconv := (W.subtypeL.continuous.tendsto _).comp
    (tendsto_rowSynthesis_strongRowReconCLM hf.isHilbertFrame_dualFamily.isBesselFamily
      (genInfiniteData hFS hg x₀ w))
  have hlim : W.subtypeL (strongRowReconCLM hf.isHilbertFrame_dualFamily.isBesselFamily
      (genInfiniteData hFS hg x₀ w)) = (w : H) :=
    subspaceInfiniteReconCLM_genInfiniteData W hFS hg hf x₀ w
  simpa only [Function.comp_def, Submodule.subtypeL_apply, hlim] using hconv

/-- **Generalized infinite-time subspace source recovery characterization**: for any closed
subspace `W` of a complete Hilbert space `H`, any stationary-convergent recursive system `(F, S)`
(linear or nonlinear), and any Bessel sequence `g : ℕ → H`, sources `w ∈ W` are stably
recoverable from `genInfiniteData hFS hg` if and only if `j ↦ S.adjoint (g j)` is a Hilbert frame
for `W`. -/
theorem isStablyRecoverableInfiniteGen_iff_isHilbertFrame (W : Submodule ℂ H) [CompleteSpace W]
    {F : ∀ n : ℕ, (Fin (n + 1) → H) × W → H} {S : W →L[ℂ] H}
    (hFS : IsStationaryConvergent F S) {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) :
    IsStablyRecoverableInfiniteGen hFS hg ↔
      ∃ c C : ℝ, IsHilbertFrame ℂ (fun j ↦ S.adjoint (g j)) c C := by
  refine ⟨?_, fun ⟨c, C, hf⟩ ↦
    ⟨subspaceInfiniteReconCLM W hf, subspaceInfiniteReconCLM_genInfiniteData W hFS hg hf⟩⟩
  rintro ⟨R, hR⟩; set K := max ‖R‖ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set c := (K ^ 2)⁻¹; have hc_pos : 0 < c := inv_pos.mpr (sq_pos_of_pos hK_pos)
  set C := max c (optimalBesselBound g * ‖S‖ ^ 2)
  refine ⟨c, C, isHilbertFrame_iff.mpr ⟨hc_pos, le_max_left _ _, fun w ↦ ?_⟩⟩
  have hinner : ∀ j : ℕ, ⟪S.adjoint (g j), w⟫_ℂ = ⟪g j, S w⟫_ℂ :=
    fun j ↦ S.adjoint_inner_left w (g j)
  simp_rw [hinner]; refine ⟨hg.summable (S w), ?_, ?_⟩
  · have hnorm_w : ‖w‖ ≤ K * ‖hg.analysisCLM (S w)‖ := by
      let D := genInfiniteData hFS hg (S w) w
      calc ‖w‖ = ‖R D‖ := by rw [← Submodule.norm_coe, ← hR (S w) w]
        _ ≤ ‖R‖ * ‖D‖ := R.le_opNorm D
        _ ≤ K * ‖D‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg D)
        _ = K * ‖hg.analysisCLM (S w)‖ := by rw [norm_genInfiniteData_stationary]
    have hsq : ‖w‖ ^ 2 ≤ K ^ 2 * (∑' j : ℕ, ‖⟪g j, S w⟫_ℂ‖ ^ 2) := by
      rw [← hg.norm_analysisCLM_apply_sq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_w 2
    exact (inv_mul_le_iff₀ (sq_pos_of_pos hK_pos)).mpr hsq
  · calc (∑' j : ℕ, ‖⟪g j, S w⟫_ℂ‖ ^ 2)
        ≤ optimalBesselBound g * ‖S w‖ ^ 2 := (isBesselFamily_optimalBesselBound hg).tsum_le (S w)
      _ ≤ optimalBesselBound g * (‖S‖ * ‖w‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm w) 2)
            (optimalBesselBound_nonneg g)
      _ = (optimalBesselBound g * ‖S‖ ^ 2) * ‖w‖ ^ 2 := by ring
      _ ≤ C * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- **Linear generalized infinite-time subspace source recovery characterization**: for a closed
subspace `W` of a complete Hilbert space `H`, `ℂ`-linear recursive step maps `L`, bounded linear
stationary operator `S : W →L[ℂ] H` with `IsStationaryConvergent (fun n ↦ ⇑(L n)) S`, and Bessel
sequence `g : ℕ → H`, sources `w ∈ W` are stably recoverable if and only if `j ↦ S.adjoint (g j)`
is a Hilbert frame for `W`. -/
theorem isStablyRecoverableInfiniteLinear_iff_isHilbertFrame (W : Submodule ℂ H) [CompleteSpace W]
    {L : ∀ n : ℕ, ((Fin (n + 1) → H) × W) →ₗ[ℂ] H} {S : W →L[ℂ] H}
    (hLS : IsStationaryConvergent (fun n ↦ ⇑(L n)) S) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) : IsStablyRecoverableInfiniteGen hLS hg ↔
      ∃ c C : ℝ, IsHilbertFrame ℂ (fun j ↦ S.adjoint (g j)) c C :=
  isStablyRecoverableInfiniteGen_iff_isHilbertFrame W hLS hg

end GenInfiniteRecovery

/-! ### 4. Contractive affine dynamics and subspace frame characterization -/

section SpectralContraction

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- If `spectralRadius ℂ A < 1`, then `1` does not belong to `spectrum ℂ A`. -/
theorem one_notMem_spectrum_of_spectralRadius_lt_one {A : H →L[ℂ] H}
    (hρ : spectralRadius ℂ A < 1) : (1 : ℂ) ∉ spectrum ℂ A :=
  spectrum.notMem_iff.mpr <| spectrum.mem_resolventSet_iff.mp <|
    spectrum.mem_resolventSet_of_spectralRadius_lt (a := A) (k := (1 : ℂ)) (by simpa using hρ)

end SpectralContraction

section SpectralContractionComplete

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- Geometric power-norm decay `‖A ^ n‖ ≤ C * r ^ n` with `C > 0` and `r ∈ [0, 1)` when
`spectralRadius ℂ A < 1` on a complete complex normed space `H`. -/
theorem exists_norm_pow_le_geom_of_spectralRadius_lt_one {A : H →L[ℂ] H}
    (hρ : spectralRadius ℂ A < 1) :
    ∃ C > 0, ∃ r ∈ Set.Ico (0 : ℝ) 1, ∀ n : ℕ, ‖A ^ n‖ ≤ C * r ^ n := by
  have hg_lt : gelfandRadius A < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp
    (by simpa [← spectrum.spectralRadius_eq_gelfandRadius] using hρ)
  have hg_nn : 0 ≤ gelfandRadius A := gelfandRadius_nonneg A
  let r : ℝ := (gelfandRadius A + 1) / 2
  obtain ⟨C, hC_pos, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A (r := r)
    (by dsimp [r]; linarith)
  exact ⟨C, hC_pos, r, ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩, hpow⟩

/-- Operator-norm convergence `‖A ^ n‖ → 0` as `n → ∞` when `spectralRadius ℂ A < 1`. -/
theorem tendsto_norm_pow_of_spectralRadius_lt_one {A : H →L[ℂ] H}
    (hρ : spectralRadius ℂ A < 1) : Tendsto (fun n : ℕ ↦ ‖A ^ n‖) atTop (𝓝 0) := by
  obtain ⟨C, _, r, ⟨hr0, hr1⟩, hpow⟩ := exists_norm_pow_le_geom_of_spectralRadius_lt_one hρ
  exact squeeze_zero (fun n ↦ norm_nonneg (A ^ n)) hpow
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C)

/-- Norm convergence `affineOrbit A x₀ w n → Ring.inverse (1 - A) w` as `n → ∞` when
`spectralRadius ℂ A < 1`. -/
theorem tendsto_affineOrbit_inverse_one_sub {A : H →L[ℂ] H}
    (hρ : spectralRadius ℂ A < 1) (x₀ w : H) :
    Tendsto (affineOrbit A x₀ w) atTop (𝓝 (Ring.inverse (1 - A) w)) := by
  have hspec := one_notMem_spectrum_of_spectralRadius_lt_one hρ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using
      (tendsto_norm_pow_of_spectralRadius_lt_one hρ).mul_const ‖x₀ - Ring.inverse (1 - A) w‖)
  rw [affineOrbit_sub_inverse_one_sub hspec]; exact (A ^ n).le_opNorm _

/-- When `spectralRadius ℂ A < 1`, the affine dynamical system restricted to `W : Submodule ℂ H`
satisfies `IsStationaryConvergent` with `(Ring.inverse (1 - A)).comp W.subtypeL`. -/
theorem isStationaryConvergent_affineStep {A : H →L[ℂ] H}
    (hρ : spectralRadius ℂ A < 1) (W : Submodule ℂ H) :
    IsStationaryConvergent (fun n ↦ ⇑(affineStep A W n))
      ((Ring.inverse (1 - A)).comp W.subtypeL) := by
  have hspec := one_notMem_spectrum_of_spectralRadius_lt_one hρ
  refine IsStationaryConvergent.of_stationary_tendsto (fun w n ↦ ?_) (fun x₀ w ↦ ?_)
  · rw [genOrbit_affineStep, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      affineOrbit_inverse_one_sub hspec]
  · simpa [funext (genOrbit_affineStep A W x₀ w)] using
      tendsto_affineOrbit_inverse_one_sub hρ x₀ (w : H)

end SpectralContractionComplete

section AffineInfiniteOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_norm_genInfiniteData_affine_le (A : H →L[ℂ] H)
    (hρ : spectralRadius ℂ A < 1) {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : H × H,
      ‖genInfiniteData (isStationaryConvergent_affineStep hρ (⊤ : Submodule ℂ H)) hg
        p.1 ⟨p.2, Submodule.mem_top⟩‖ ≤ K * ‖p‖ := by
  have hspec := one_notMem_spectrum_of_spectralRadius_lt_one hρ
  obtain ⟨C, hC_pos, r, ⟨hr0, hr1⟩, hpow⟩ := exists_norm_pow_le_geom_of_spectralRadius_lt_one hρ
  let S₀ := Ring.inverse (1 - A); let M : ℝ := C + (C + 1) * ‖S₀‖; let K : ℝ := ‖hg.analysisCLM‖ * M
  refine ⟨K, by positivity, fun p ↦ ?_⟩
  let D := genInfiniteData (isStationaryConvergent_affineStep hρ (⊤ : Submodule ℂ H)) hg
    p.1 ⟨p.2, Submodule.mem_top⟩
  change ‖D.1‖ ≤ K * ‖p‖; rw [norm_l2_to_linfty_eq_iSup_norm_row]; refine ciSup_le fun n ↦ ?_
  have hpow_le : ‖A ^ n‖ ≤ C :=
    (hpow n).trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1.le) hC_pos.le).trans_eq
      (mul_one C))
  have horb_eq : affineOrbit A p.1 p.2 n = (A ^ n) (p.1 - S₀ p.2) + S₀ p.2 := by
    rw [← affineOrbit_sub_inverse_one_sub hspec p.1 p.2 n, sub_add_cancel]
  have horb_le : ‖affineOrbit A p.1 p.2 n‖ ≤ M * ‖p‖ := by
    have hp1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
    have hS2 : ‖S₀ p.2‖ ≤ ‖S₀‖ * ‖p‖ :=
      (S₀.le_opNorm p.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg S₀))
    calc ‖affineOrbit A p.1 p.2 n‖ = ‖(A ^ n) (p.1 - S₀ p.2) + S₀ p.2‖ := by rw [horb_eq]
      _ ≤ ‖A ^ n‖ * ‖p.1 - S₀ p.2‖ + ‖S₀ p.2‖ :=
          (norm_add_le _ _).trans (add_le_add_left ((A ^ n).le_opNorm _) _)
      _ ≤ C * (‖p.1‖ + ‖S₀ p.2‖) + ‖S₀ p.2‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ C * (‖p‖ + ‖S₀‖ * ‖p‖) + ‖S₀‖ * ‖p‖ := by gcongr
      _ = M * ‖p‖ := by dsimp [M]; ring
  calc ‖l2LinftyRow D.1 n‖ = ‖hg.analysisCLM (affineOrbit A p.1 p.2 n)‖ := by simp [D]
    _ ≤ ‖hg.analysisCLM‖ * ‖affineOrbit A p.1 p.2 n‖ := hg.analysisCLM.le_opNorm _
    _ ≤ ‖hg.analysisCLM‖ * (M * ‖p‖) := mul_le_mul_of_nonneg_left horb_le (norm_nonneg _)
    _ = K * ‖p‖ := by dsimp [K]; ring

/-- Bounded linear infinite-time measurement operator `H × H →L[ℂ] strongRowSubspace` sending
`(x₀, w)` to `[⟪g j, affineOrbit A x₀ w n⟫_ℂ]_{n, j ∈ ℕ}` when `spectralRadius ℂ A < 1`. -/
def infiniteDataCLM (A : H →L[ℂ] H) (hρ : spectralRadius ℂ A < 1)
    {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) : H × H →L[ℂ] strongRowSubspace :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ genInfiniteData (isStationaryConvergent_affineStep hρ (⊤ : Submodule ℂ H))
        hg p.1 ⟨p.2, Submodule.mem_top⟩
      map_add' := fun p q ↦ Subtype.ext <| eq_of_l2LinftyMatrixEntry_eq fun n j ↦ by
        have horb : affineOrbit A (p.1 + q.1) (p.2 + q.2) n =
            affineOrbit A p.1 p.2 n + affineOrbit A q.1 q.2 n := by
          simpa only [affineOrbitCLM_apply, Prod.fst_add, Prod.snd_add] using
            (affineOrbitCLM A n).map_add p q
        simp [horb, inner_add_right]
      map_smul' := fun c p ↦ Subtype.ext <| eq_of_l2LinftyMatrixEntry_eq fun n j ↦ by
        have horb : affineOrbit A (c • p.1) (c • p.2) n = c • affineOrbit A p.1 p.2 n := by
          simpa only [affineOrbitCLM_apply, Prod.smul_fst, Prod.smul_snd] using
            (affineOrbitCLM A n).map_smul c p
        simp [horb, inner_smul_right] }
    (exists_norm_genInfiniteData_affine_le A hρ hg).choose
    (exists_norm_genInfiniteData_affine_le A hρ hg).choose_spec.2
/-- Pointwise equation for `InnerProductSpace.infiniteDataCLM`. -/
theorem infiniteDataCLM_def (A : H →L[ℂ] H) (hρ : spectralRadius ℂ A < 1) {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (p : H × H) : infiniteDataCLM A hρ hg p =
      genInfiniteData (isStationaryConvergent_affineStep hρ (⊤ : Submodule ℂ H)) hg
        p.1 ⟨p.2, Submodule.mem_top⟩ := by rfl
/-- Action of `infiniteDataCLM A hρ hg p` on a basis vector `lp.single 2 j a`. -/
@[simp, grind =] theorem infiniteDataCLM_single_apply (A : H →L[ℂ] H)
    (hρ : spectralRadius ℂ A < 1) {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B)
    (p : H × H) (j : ℕ) (a : ℂ) (n : ℕ) : (infiniteDataCLM A hρ hg p).1 (lp.single 2 j a) n =
      ⟪g j, affineOrbit A p.1 p.2 n⟫_ℂ * a := by simp [infiniteDataCLM_def]
/-- Canonical `(n, j)` matrix entry of `infiniteDataCLM A hρ hg p`. -/
theorem l2LinftyMatrixEntry_infiniteDataCLM (A : H →L[ℂ] H) (hρ : spectralRadius ℂ A < 1)
    {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) (p : H × H) (n j : ℕ) :
    l2LinftyMatrixEntry (infiniteDataCLM A hρ hg p).1 n j =
      ⟪g j, affineOrbit A p.1 p.2 n⟫_ℂ := by simp
/-- The `n`-th `ℓ²` row of `infiniteDataCLM A hρ hg p`. -/
@[simp, grind =] theorem l2LinftyRow_infiniteDataCLM (A : H →L[ℂ] H)
    (hρ : spectralRadius ℂ A < 1) {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B)
    (p : H × H) (n : ℕ) : l2LinftyRow (infiniteDataCLM A hρ hg p).1 n =
      hg.analysisCLM (affineOrbit A p.1 p.2 n) := by ext j; simp
/-- Row limit of `infiniteDataCLM A hρ hg p`. -/
@[simp, grind =] theorem strongRowLimit_infiniteDataCLM (A : H →L[ℂ] H)
    (hρ : spectralRadius ℂ A < 1) {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) (p : H × H) :
    strongRowLimit (infiniteDataCLM A hρ hg p) =
      hg.analysisCLM (Ring.inverse (1 - A) p.2) := by simp [infiniteDataCLM_def]
/-- Compatibility between `infiniteDataCLM` and `genInfiniteData` on any subspace `W`. -/
theorem infiniteDataCLM_eq_genInfiniteData (A : H →L[ℂ] H) (hρ : spectralRadius ℂ A < 1)
    (W : Submodule ℂ H) {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) (x₀ : H) (w : W) :
    infiniteDataCLM A hρ hg (x₀, (w : H)) =
      genInfiniteData (isStationaryConvergent_affineStep hρ W) hg x₀ w :=
  Subtype.ext (eq_of_l2LinftyMatrixEntry_eq fun n j ↦ by simp)
/-- Independence of `infiniteDataCLM` from the chosen Bessel bound `B`. -/
theorem infiniteDataCLM_eq_of_isBesselFamily (A : H →L[ℂ] H) (hρ : spectralRadius ℂ A < 1)
    {g : ℕ → H} {B₁ B₂ : ℝ} (hg₁ : IsBesselFamily ℂ g B₁) (hg₂ : IsBesselFamily ℂ g B₂) :
    infiniteDataCLM A hρ hg₁ = infiniteDataCLM A hρ hg₂ :=
  ContinuousLinearMap.ext fun p ↦ Subtype.ext (eq_of_l2LinftyMatrixEntry_eq fun n j ↦ by simp)

end AffineInfiniteOperator

section AffineInfiniteRecovery

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Stable infinite-time recovery of sources `w ∈ W` for `x_{n+1} = A x_n + w`
(`spectralRadius ℂ A < 1`) via `R : strongRowSubspace →L[ℂ] H`. -/
def IsStablyRecoverableInfinite (A : H →L[ℂ] H) (hρ : spectralRadius ℂ A < 1)
    {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) (W : Submodule ℂ H) : Prop :=
  ∃ R : strongRowSubspace →L[ℂ] H, ∀ x₀ : H, ∀ w ∈ W, R (infiniteDataCLM A hρ hg (x₀, w)) = w
/-- Definitional equation for `InnerProductSpace.IsStablyRecoverableInfinite`. -/
theorem isStablyRecoverableInfinite_def (A : H →L[ℂ] H) (hρ : spectralRadius ℂ A < 1)
    {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) (W : Submodule ℂ H) :
    IsStablyRecoverableInfinite A hρ hg W = (∃ R : strongRowSubspace →L[ℂ] H,
      ∀ x₀ : H, ∀ w ∈ W, R (infiniteDataCLM A hρ hg (x₀, w)) = w) := by rfl
/-- Equivalence unfolding `IsStablyRecoverableInfinite A hρ hg W`. -/
@[simp, grind =] theorem isStablyRecoverableInfinite_iff {A : H →L[ℂ] H}
    {hρ : spectralRadius ℂ A < 1} {g : ℕ → H} {B : ℝ} {hg : IsBesselFamily ℂ g B}
    {W : Submodule ℂ H} : IsStablyRecoverableInfinite A hρ hg W ↔ ∃ R : strongRowSubspace →L[ℂ] H,
      ∀ x₀ : H, ∀ w ∈ W, R (infiniteDataCLM A hρ hg (x₀, w)) = w := by rfl
/-- Independence of `IsStablyRecoverableInfinite` from the chosen Bessel bound `B`. -/
theorem isStablyRecoverableInfinite_iff_of_isBesselFamily (A : H →L[ℂ] H)
    (hρ : spectralRadius ℂ A < 1) {g : ℕ → H} {B₁ B₂ : ℝ}
    (hg₁ : IsBesselFamily ℂ g B₁) (hg₂ : IsBesselFamily ℂ g B₂) (W : Submodule ℂ H) :
    IsStablyRecoverableInfinite A hρ hg₁ W ↔ IsStablyRecoverableInfinite A hρ hg₂ W := by
  simp only [isStablyRecoverableInfinite_iff, infiniteDataCLM_eq_of_isBesselFamily A hρ hg₁ hg₂]
/-- Antitonicity of `IsStablyRecoverableInfinite` under source-subspace inclusion `W₁ ≤ W₂`. -/
theorem IsStablyRecoverableInfinite.mono_subspace {A : H →L[ℂ] H}
    {hρ : spectralRadius ℂ A < 1} {g : ℕ → H} {B : ℝ} {hg : IsBesselFamily ℂ g B}
    {W₁ W₂ : Submodule ℂ H} (hrec : IsStablyRecoverableInfinite A hρ hg W₂) (hW : W₁ ≤ W₂) :
    IsStablyRecoverableInfinite A hρ hg W₁ := by
  obtain ⟨R, hR⟩ := hrec; exact ⟨R, fun x₀ w hw ↦ hR x₀ w (hW hw)⟩
/-- Equivalence between `IsStablyRecoverableInfinite` and `IsStablyRecoverableInfiniteGen`. -/
theorem isStablyRecoverableInfinite_iff_gen (A : H →L[ℂ] H) (hρ : spectralRadius ℂ A < 1)
    (W : Submodule ℂ H) {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) :
    IsStablyRecoverableInfinite A hρ hg W ↔
      IsStablyRecoverableInfiniteGen (isStationaryConvergent_affineStep hρ W) hg := by
  refine ⟨fun ⟨R, hR⟩ ↦ ⟨R, fun x₀ w ↦ ?_⟩, fun ⟨R, hR⟩ ↦ ⟨R, fun x₀ w hw ↦ ?_⟩⟩
  · rw [← infiniteDataCLM_eq_genInfiniteData]; exact hR x₀ (w : H) w.2
  · simpa [infiniteDataCLM_eq_genInfiniteData A hρ W hg x₀ ⟨w, hw⟩] using hR x₀ ⟨w, hw⟩

/-- Bounded linear row-truncation operator restricting `D : strongRowSubspace` to its first `N`
rows in `ℓ²(ℕ, ℂ) →L[ℂ] EuclideanSpace ℂ (Fin N)`. -/
def strongRowTruncFiniteCLM (N : ℕ) :
    strongRowSubspace →L[ℂ] (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) :=
  (finiteRowEquiv N).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun n : Fin N ↦
    (l2LinftyRowCLM (n : ℕ)).comp strongRowSubspace.subtypeL)
/-- Definitional equation for `InnerProductSpace.strongRowTruncFiniteCLM`. -/
theorem strongRowTruncFiniteCLM_def (N : ℕ) :
    strongRowTruncFiniteCLM N = (finiteRowEquiv N).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun n : Fin N ↦
        (l2LinftyRowCLM (n : ℕ)).comp strongRowSubspace.subtypeL) := by rfl
/-- The `n`-th row of `strongRowTruncFiniteCLM N D` equals `l2LinftyRow D.1 n`. -/
@[simp, grind =] theorem finiteMatrixRow_strongRowTruncFiniteCLM (N : ℕ) (D : strongRowSubspace)
    (n : Fin N) : finiteMatrixRow (strongRowTruncFiniteCLM N D) n = l2LinftyRow D.1 n := by
  simp [strongRowTruncFiniteCLM_def]
/-- Canonical `(n, j)` matrix entry of `strongRowTruncFiniteCLM N D`. -/
theorem finiteMatrixEntry_strongRowTruncFiniteCLM (N : ℕ) (D : strongRowSubspace)
    (n : Fin N) (j : ℕ) :
    finiteMatrixEntry (strongRowTruncFiniteCLM N D) n j = l2LinftyMatrixEntry D.1 n j := by
  rw [← finiteMatrixRow_apply, finiteMatrixRow_strongRowTruncFiniteCLM, l2LinftyRow_apply]
/-- Truncating `infiniteDataCLM A hρ hg p` to `N` rows yields `finiteDataCLM A hg N p`. -/
@[simp] theorem strongRowTruncFiniteCLM_infiniteDataCLM (A : H →L[ℂ] H)
    (hρ : spectralRadius ℂ A < 1) {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B)
    (N : ℕ) (p : H × H) :
    strongRowTruncFiniteCLM N (infiniteDataCLM A hρ hg p) = finiteDataCLM A hg N p :=
  eq_of_finiteMatrixEntry_eq fun n j ↦ by
    rw [finiteMatrixEntry_strongRowTruncFiniteCLM, l2LinftyMatrixEntry_infiniteDataCLM,
      finiteMatrixEntry_finiteDataCLM_apply]

/-- Finite-time stable source recovery in `N` steps implies infinite-time stable source recovery
when `spectralRadius ℂ A < 1`. -/
theorem IsStablyRecoverableFinite.isStablyRecoverableInfinite {A : H →L[ℂ] H}
    (hρ : spectralRadius ℂ A < 1) {g : ℕ → H} {B : ℝ} {hg : IsBesselFamily ℂ g B}
    {W : Submodule ℂ H} {N : ℕ} (hfin : IsStablyRecoverableFinite A hg W N) :
    IsStablyRecoverableInfinite A hρ hg W := by
  obtain ⟨R, hR⟩ := isStablyRecoverableFinite_iff.mp hfin
  exact ⟨R.comp (strongRowTruncFiniteCLM N), fun x₀ w hw ↦ by simp [hR x₀ w hw]⟩
/-- **Contractive affine infinite-time subspace source recovery characterization**: for a closed
subspace `W` of a complete Hilbert space `H`, bounded operator `A : H →L[ℂ] H` with
`spectralRadius ℂ A < 1`, and Bessel sequence `g : ℕ → H`, sources `w ∈ W` are stably recoverable
from `infiniteDataCLM A hρ hg` if and only if
`j ↦ W.orthogonalProjectionOnto (Ring.inverse (1 - A.adjoint) (g j))` is a Hilbert frame for `W`. -/
theorem isStablyRecoverableInfinite_iff_isHilbertFrame_projectedResolvent
    (A : H →L[ℂ] H) (hρ : spectralRadius ℂ A < 1) (W : Submodule ℂ H) [CompleteSpace W]
    {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) : IsStablyRecoverableInfinite A hρ hg W ↔
      ∃ c C : ℝ, IsHilbertFrame ℂ
        (fun j ↦ W.orthogonalProjectionOnto (Ring.inverse (1 - A.adjoint) (g j))) c C := by
  rw [isStablyRecoverableInfinite_iff_gen,
    isStablyRecoverableInfiniteGen_iff_isHilbertFrame W (isStationaryConvergent_affineStep hρ W) hg,
    ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
    adjoint_inverse_one_sub (one_notMem_spectrum_of_spectralRadius_lt_one hρ)]
  rfl

end AffineInfiniteRecovery

/-! ### 5. Intended-domain infinite-dimensional subspace non-vacuity witness -/

section InfiniteDimensionalSubspaceWitness

private def witnessOp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0).smulRight (((2 : ℂ)⁻¹) • lp.single 2 0 1)
private lemma witnessOp_apply_coord (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    witnessOp x j = if j = 0 then (2 : ℂ)⁻¹ * x 0 else 0 := by
  change ((x 0) • (((2 : ℂ)⁻¹) • (lp.single 2 0 (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2))) j = _
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
  split_ifs <;> ring
private lemma spectralRadius_witnessOp_lt_one : spectralRadius ℂ witnessOp < 1 := by
  have he₀ : ‖(lp.single 2 0 (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)‖ = 1 := by simp [lp.norm_single]
  have hnorm : ‖witnessOp‖ ≤ (2 : ℝ)⁻¹ := by
    refine witnessOp.opNorm_le_bound (by positivity) fun x ↦ ?_
    change ‖(x 0) • (((2 : ℂ)⁻¹) • (lp.single 2 0 (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2))‖ ≤ _
    rw [norm_smul, norm_smul, norm_inv, RCLike.norm_ofNat, he₀, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x 0) (by positivity)
  rw [spectrum.spectralRadius_eq_gelfandRadius]
  exact ENNReal.ofReal_lt_one.mpr ((gelfandRadius_le_norm witnessOp).trans_lt
    (hnorm.trans_lt (by norm_num)))
private lemma witnessOp_ne_smul_one (c : ℂ) : witnessOp ≠ c • 1 := fun hc ↦ by
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
  let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 1
  have h1 := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦ T e₁ 1) hc
  have hc0 : c = 0 := by rw [witnessOp_apply_coord] at h1; simpa [e₁, lp.single_apply] using h1.symm
  have h0 := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦ T e₀ 0) hc
  rw [witnessOp_apply_coord, hc0, zero_smul] at h0; norm_num [e₀, lp.single_apply] at h0

private def witnessResolvent : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  1 + (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0).smulRight (lp.single 2 0 1)
private lemma witnessResolvent_apply_coord (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    witnessResolvent x j = if j = 0 then 2 * x 0 else x j := by
  change (x + (x 0) • (lp.single 2 0 (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)) j = _
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    lp.single_apply, Pi.single_apply]; split_ifs with hj
  · subst hj; ring
  · ring
private lemma inverse_one_sub_witnessOp_eq : Ring.inverse (1 - witnessOp) = witnessResolvent := by
  have hmul : (1 - witnessOp) * witnessResolvent = 1 := by
    ext x j; change witnessResolvent x j - witnessOp (witnessResolvent x) j = x j
    rw [witnessOp_apply_coord, witnessResolvent_apply_coord, witnessResolvent_apply_coord]
    by_cases hj : j = 0
    · subst hj; simp; ring
    · simp [hj]
  have hu := isUnit_one_sub_of_one_notMem_spectrum
    (one_notMem_spectrum_of_spectralRadius_lt_one spectralRadius_witnessOp_lt_one)
  calc Ring.inverse (1 - witnessOp)
      = Ring.inverse (1 - witnessOp) * ((1 - witnessOp) * witnessResolvent) := by rw [hmul, mul_one]
    _ = (Ring.inverse (1 - witnessOp) * (1 - witnessOp)) * witnessResolvent :=
          (mul_assoc _ _ _).symm
    _ = witnessResolvent := by rw [Ring.inverse_mul_cancel _ hu, one_mul]

private def evenSubspace : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  ⨅ k : ℕ, LinearMap.ker (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 (2 * k + 1)).toLinearMap
private lemma mem_evenSubspace_iff (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    x ∈ evenSubspace ↔ ∀ k : ℕ, x (2 * k + 1) = 0 := by
  rw [evenSubspace, Submodule.mem_iInf]; exact forall_congr' fun _ ↦ Iff.rfl
private instance instCompleteSpaceEvenSubspace : CompleteSpace evenSubspace := by
  have hclosed : IsClosed (evenSubspace : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    have hset : (evenSubspace : Set (lp (fun _ : ℕ ↦ ℂ) 2)) =
        ⋂ k : ℕ, (LinearMap.ker (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 (2 * k + 1)).toLinearMap :
          Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
      ext x; simp only [SetLike.mem_coe, mem_evenSubspace_iff, Set.mem_iInter, LinearMap.mem_ker]
      exact Iff.rfl
    rw [hset]; exact isClosed_iInter fun k ↦
      ContinuousLinearMap.isClosed_ker (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 (2 * k + 1))
  exact hclosed.completeSpace_coe

private def evenBasisSeq (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 (2 * k) 1
private lemma evenBasisSeq_mem_evenSubspace (k : ℕ) : evenBasisSeq k ∈ evenSubspace :=
  (mem_evenSubspace_iff _).mpr fun m ↦ by
    have hne : 2 * k ≠ 2 * m + 1 := by omega
    simp [evenBasisSeq, lp.single_apply, hne.symm]
private lemma orthonormal_evenBasisSeq : Orthonormal ℂ evenBasisSeq := by
  refine ⟨fun k ↦ by simp [evenBasisSeq, lp.norm_single], fun i j hij ↦ ?_⟩
  have hne : 2 * i ≠ 2 * j := by omega
  dsimp [evenBasisSeq]; rw [lp.inner_single_left]; simp [lp.single_apply, hne.symm]

private lemma even_tsum_norm_sq_eq (x : lp (fun _ : ℕ ↦ ℂ) 2) (hx : ∀ k : ℕ, x (2 * k + 1) = 0) :
    Summable (fun k : ℕ ↦ ‖x (2 * k)‖ ^ 2) ∧ (∑' k : ℕ, ‖x (2 * k)‖ ^ 2) = ‖x‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  let f : ℕ → ℝ := fun n ↦ ‖x n‖ ^ 2
  have hf_sum : Summable f := by
    simpa [f, h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  have hf_even : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hf_sum.comp_injective (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))
  have hf_odd : Summable (fun k : ℕ ↦ f (2 * k + 1)) := by simp [f, hx]
  have htot : (∑' n : ℕ, f n) = ‖x‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
    rw [h2] at h; simpa [f, Real.rpow_two] using h.symm
  have heo := tsum_even_add_odd (f := f) hf_even hf_odd
  have hodd0 : (∑' k : ℕ, f (2 * k + 1)) = 0 := by simp [f, hx]
  rw [hodd0, add_zero] at heo; exact ⟨hf_even, heo.trans htot⟩

private lemma isHilbertFrame_projectedResolvent_evenBasisSeq :
    IsHilbertFrame ℂ (fun j ↦ evenSubspace.orthogonalProjectionOnto
      (Ring.inverse (1 - witnessOp.adjoint) (evenBasisSeq j))) 1 4 := by
  refine isHilbertFrame_iff.mpr ⟨zero_lt_one, by norm_num, fun w ↦ ?_⟩
  have hspec := one_notMem_spectrum_of_spectralRadius_lt_one spectralRadius_witnessOp_lt_one
  have hinner : ∀ k : ℕ, ⟪evenSubspace.orthogonalProjectionOnto
      (Ring.inverse (1 - witnessOp.adjoint) (evenBasisSeq k)), w⟫_ℂ =
        witnessResolvent w.1 (2 * k) := fun k ↦ by
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, ← adjoint_inverse_one_sub hspec,
      ContinuousLinearMap.adjoint_inner_left, inverse_one_sub_witnessOp_eq]
    dsimp [evenBasisSeq]; rw [lp.inner_single_left]; simp
  simp_rw [hinner]
  obtain ⟨hx_even, hx_norm_sq⟩ := even_tsum_norm_sq_eq w.1 ((mem_evenSubspace_iff w.1).mp w.2)
  rw [Submodule.norm_coe] at hx_norm_sq
  have h0 : ‖witnessResolvent w.1 0‖ ^ 2 = 4 * ‖w.1 0‖ ^ 2 := by
    simp only [witnessResolvent_apply_coord, ↓reduceIte, norm_mul, RCLike.norm_ofNat, mul_pow]; ring
  have hsucc : ∀ k : ℕ, ‖witnessResolvent w.1 (2 * (k + 1))‖ ^ 2 = ‖w.1 (2 * (k + 1))‖ ^ 2 :=
    fun k ↦ by
      have hne : 2 * (k + 1) ≠ 0 := by omega
      simp [witnessResolvent_apply_coord, hne]
  have htail : Summable (fun k : ℕ ↦ ‖witnessResolvent w.1 (2 * (k + 1))‖ ^ 2) := by
    simp_rw [hsucc]; exact (summable_nat_add_iff 1).mpr hx_even
  have hB_sum : Summable (fun k : ℕ ↦ ‖witnessResolvent w.1 (2 * k)‖ ^ 2) :=
    (summable_nat_add_iff 1).mp htail
  have htsum_eq : (∑' k : ℕ, ‖witnessResolvent w.1 (2 * k)‖ ^ 2) =
      4 * ‖w.1 0‖ ^ 2 + ∑' k : ℕ, ‖w.1 (2 * (k + 1))‖ ^ 2 := by
    have hs := hB_sum.tsum_eq_zero_add; simp_rw [Nat.mul_zero, h0, hsucc] at hs; exact hs
  have hw_split : ‖w‖ ^ 2 = ‖w.1 0‖ ^ 2 + ∑' k : ℕ, ‖w.1 (2 * (k + 1))‖ ^ 2 := by
    have hs := hx_even.tsum_eq_zero_add; simp_rw [Nat.mul_zero] at hs
    exact hx_norm_sq.symm.trans hs
  have ha_nn : 0 ≤ ‖w.1 0‖ ^ 2 := sq_nonneg _
  have hb_nn : 0 ≤ ∑' k : ℕ, ‖w.1 (2 * (k + 1))‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  exact ⟨hB_sum, by linarith, by linarith⟩

/-- Non-degenerate infinite-dimensional witness on `H = ℓ²(ℕ, ℂ)` exhibiting a non-scalar
contractive operator `A` (`∀ c : ℂ, A ≠ c • 1`, `spectralRadius ℂ A < 1`), a closed proper
infinite-dimensional subspace `W` (`⊥ < W`, `W < ⊤`, `CompleteSpace W`,
`¬ FiniteDimensional ℂ W`), and a `1`-Bessel sequence `g` that is not a frame on `H`
(`∀ c C, ¬ IsHilbertFrame ℂ g c C`), such that `{P_W (1 - A^*)⁻¹ g_j}` is a non-tight `(1, 4)`
Hilbert frame for `W`, `IsStablyRecoverableInfinite A hρ hg W` holds, and full-space recovery
`IsStablyRecoverableInfinite A hρ hg ⊤` fails. -/
theorem exists_infiniteDim_stablyRecoverableInfinite_subspace_witness :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ∃ (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
        (hρ : spectralRadius ℂ A < 1) (W : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
        (_ : CompleteSpace W) (g : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (hg : IsBesselFamily ℂ g 1),
        (∀ c : ℂ, A ≠ c • 1) ∧ ⊥ < W ∧ W < ⊤ ∧ ¬ FiniteDimensional ℂ W ∧
        (∀ c C : ℝ, ¬ IsHilbertFrame ℂ g c C) ∧
        IsHilbertFrame ℂ
          (fun j ↦ W.orthogonalProjectionOnto (Ring.inverse (1 - A.adjoint) (g j))) 1 4 ∧
        IsStablyRecoverableInfinite A hρ hg W ∧ ¬ IsStablyRecoverableInfinite A hρ hg ⊤ := by
  refine ⟨not_finiteDimensional_lp_nat_two, witnessOp, spectralRadius_witnessOp_lt_one,
    evenSubspace, inferInstance, evenBasisSeq, orthonormal_evenBasisSeq.isBesselFamily,
    witnessOp_ne_smul_one, ?_, ?_, ?_, ?_, isHilbertFrame_projectedResolvent_evenBasisSeq, ?_, ?_⟩
  · rw [bot_lt_iff_ne_bot]; intro hbot
    have h0 := evenBasisSeq_mem_evenSubspace 0; rw [hbot, Submodule.mem_bot] at h0
    have hval := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) h0
    simp [evenBasisSeq, lp.single_apply] at hval
  · rw [lt_top_iff_ne_top]; intro htop
    let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 1
    have h1 := (mem_evenSubspace_iff e₁).mp (htop ▸ Submodule.mem_top) 0
    simp [e₁, lp.single_apply] at h1
  · intro hfin
    let u : ℕ → evenSubspace := fun k ↦ ⟨evenBasisSeq k, evenBasisSeq_mem_evenSubspace k⟩
    have horth_u : Orthonormal ℂ u :=
      ⟨fun k ↦ orthonormal_evenBasisSeq.1 k, fun i j hij ↦ orthonormal_evenBasisSeq.2 hij⟩
    exact Infinite.not_finite horth_u.isRieszSequence.linearIndependent.finite
  · intro c C hf
    let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 1
    have he₁0 : e₁ = 0 := hf.eq_zero_of_forall_inner_eq_zero fun k ↦ by
      dsimp [evenBasisSeq, e₁]; rw [lp.inner_single_left]; simp [lp.single_apply]
    have hval := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 1) he₁0
    simp [e₁, lp.single_apply] at hval
  · exact (isStablyRecoverableInfinite_iff_isHilbertFrame_projectedResolvent witnessOp
      spectralRadius_witnessOp_lt_one evenSubspace orthonormal_evenBasisSeq.isBesselFamily).mpr
      ⟨1, 4, isHilbertFrame_projectedResolvent_evenBasisSeq⟩
  · rintro ⟨R, hR⟩
    let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 1
    have he₁_fixed : witnessOp e₁ + e₁ = e₁ := by
      have hz : witnessOp e₁ = 0 := by ext j; rw [witnessOp_apply_coord]; simp [e₁, lp.single_apply]
      rw [hz, zero_add]
    have hzero : infiniteDataCLM witnessOp spectralRadius_witnessOp_lt_one
        orthonormal_evenBasisSeq.isBesselFamily (e₁, e₁) = 0 :=
      Subtype.ext <| eq_of_l2LinftyMatrixEntry_eq fun n j ↦ by
        rw [l2LinftyMatrixEntry_infiniteDataCLM, affineOrbit_eq_const_of_fixed he₁_fixed]
        dsimp [evenBasisSeq, e₁]; rw [lp.inner_single_left]; simp [lp.single_apply]
    have he₁0 : e₁ = 0 := by
      have h := hR e₁ e₁ Submodule.mem_top; rw [hzero, map_zero] at h; exact h.symm
    have hval := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 1) he₁0
    simp [e₁, lp.single_apply] at hval

end InfiniteDimensionalSubspaceWitness

end Papers.arxiv_2401_15450
end
