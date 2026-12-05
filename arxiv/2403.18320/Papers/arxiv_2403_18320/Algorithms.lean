/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenting Luan, Defeng Sun, Haoning Wang,
   Liping Zhang, "Efficient Online Prediction for High-Dimensional Time Series via Joint Tensor
   Tucker Decomposition", arXiv:2403.18320, https://arxiv.org/abs/2403.18320. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18320.Subproblems
public import Papers.arxiv_2403_18320.CoreUpdates

/-!
# TOPA Algorithms 1 & 2, Descent, Tucker Rank, and Complexity Counts (`arXiv:2403.18320`)

This module formalizes Algorithms 1 and 2,
the one-step sufficient-decrease inequality `(32)`, online core initialization optimality,
multilinear Tucker rank, and the Table 1 computational complexity counts
from Sections 2.1 and 3.1–3.3 of Zhenting Luan, Defeng Sun, Haoning Wang, and Liping Zhang,
*Efficient Online Prediction for High-Dimensional Time Series via Joint Tensor Tucker
Decomposition* (`arXiv:2403.18320`):

* **Stage I sweep & descent**: cyclic mode-factor sweep `sweepFactorPrefix`, core tensor sweep
  `sweepCoreUpdates`, full Stage I iteration `stageOneStep`, and the sufficient-decrease
  inequality `stageOneStep_descent` (eq. `(32)`).
* **Stage II online initialization & prediction**: `onlineNewCoreInit` (Algorithm 2 line 4), its
  exact global quadratic optimality `onlineNewCoreInit_isGlobalMin`, and `stageTwoStep`
  (Algorithm 2 lines 4–17).
* **Tucker rank & Table 1 operation counts**: multilinear Tucker rank `tuckerRank` and exact
  algebraic identities for Table 1 (`tableOneUOps_add_tableOneGOps`, `tableOne_all_rows_sum`).
-/

open scoped Matrix.Norms.Frobenius ComplexConjugate
open Matrix

public section

namespace Papers.arxiv_2403_18320

/-! ### 1. Stage I / Stage II Step Packaging, Descent, and Online Core Initialization -/

/-- Exact mode-$m$ proximal Stiefel update choosing a global minimizer of
`updateUSubproblemObj` on `semiUnitarySet (Fin (I m)) (Fin (R m))`. -/
noncomputable def exactModeFactorUpdate {T₀ M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (U_next U_curr : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (m : Fin M) (hRI : R m ≤ I m) : Matrix (Fin (I m)) (Fin (R m)) ℂ :=
  Classical.choose (exists_exact_update_u_minimizer phi lam X G U_next U_curr m (U_curr m) hRI)

private lemma exactModeFactorUpdate_spec {T₀ M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (U_next U_curr : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (m : Fin M) (hRI : R m ≤ I m) :
    exactModeFactorUpdate phi lam X G U_next U_curr m hRI ∈
      semiUnitarySet (Fin (I m)) (Fin (R m)) ∧
    ∀ U ∈ semiUnitarySet (Fin (I m)) (Fin (R m)),
      updateUSubproblemObj phi lam X G U_next U_curr m (U_curr m)
        (exactModeFactorUpdate phi lam X G U_next U_curr m hRI) ≤
      updateUSubproblemObj phi lam X G U_next U_curr m (U_curr m) U :=
  Classical.choose_spec (exists_exact_update_u_minimizer phi lam X G U_next U_curr m (U_curr m) hRI)

/-- Prefix sweep updating modes $0, \dots, k - 1$ sequentially. -/
noncomputable def sweepFactorPrefix {T₀ M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (U_curr : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (hRI : ∀ m : Fin M, R m ≤ I m) :
    (k : ℕ) → (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ
  | 0 => U_curr
  | k + 1 =>
    let prev := sweepFactorPrefix phi lam X G U_curr hRI k
    if hk : k < M then
      Function.update prev ⟨k, hk⟩
        (exactModeFactorUpdate phi lam X G prev U_curr ⟨k, hk⟩ (hRI ⟨k, hk⟩))
    else prev

private lemma sweepFactorPrefix_agree_of_ge {T₀ M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (U_curr : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (hRI : ∀ m : Fin M, R m ≤ I m) (k : ℕ) (j : Fin M) (hjk : k ≤ j.1) :
    sweepFactorPrefix phi lam X G U_curr hRI k j = U_curr j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < M
    · have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by
        have hval : j.1 = k := congrArg Fin.val h; exact absurd hval (by omega)
      simp only [sweepFactorPrefix, hk, ↓reduceDIte, Function.update_of_ne hne]; exact ih (by omega)
    · simp only [sweepFactorPrefix, hk, ↓reduceDIte]; exact ih (by omega)

private lemma sweepFactorPrefix_isStiefel {T₀ M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (U_curr : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (hU : ∀ m : Fin M, U_curr m ∈ semiUnitarySet (Fin (I m)) (Fin (R m)))
    (hRI : ∀ m : Fin M, R m ≤ I m) (k : ℕ) :
    ∀ m : Fin M, sweepFactorPrefix phi lam X G U_curr hRI k m ∈
      semiUnitarySet (Fin (I m)) (Fin (R m)) := by
  induction k with
  | zero => exact hU
  | succ k ih =>
    intro j; by_cases hk : k < M
    · simp only [sweepFactorPrefix, hk, ↓reduceDIte]
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk; rw [Function.update_self]
        exact (exactModeFactorUpdate_spec phi lam X G _ U_curr _ _).1
      · rw [Function.update_of_ne hjk]; exact ih j
    · simp only [sweepFactorPrefix, hk, ↓reduceDIte]; exact ih j

/-- Sequential sweep updating the core tensors $\mathcal{G}_0, \dots, \mathcal{G}_{k - 1}$ via
`exactCoreTensorUpdate`. -/
noncomputable def sweepCoreUpdates {T₀ p M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I) (G_curr : TensorSeries T₀ M R)
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    (k : ℕ) → TensorSeries T₀ M R
  | 0 => G_curr
  | k + 1 =>
    let prev := sweepCoreUpdates phi lam X G_curr alpha U k
    if hk : k < T₀ then
      Function.update prev ⟨k, hk⟩ (exactCoreTensorUpdate phi lam X prev G_curr alpha U ⟨k, hk⟩)
    else prev

private lemma sweepCoreUpdates_agree_of_ge {T₀ p M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I) (G_curr : TensorSeries T₀ M R)
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (k : ℕ) (t : Fin T₀) (htk : k ≤ t.1) :
    sweepCoreUpdates phi lam X G_curr alpha U k t = G_curr t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < T₀
    · have hne : t ≠ ⟨k, hk⟩ := fun h ↦ by
        have hval : t.1 = k := congrArg Fin.val h; exact absurd hval (by omega)
      simp only [sweepCoreUpdates, hk, ↓reduceDIte, Function.update_of_ne hne]; exact ih (by omega)
    · simp only [sweepCoreUpdates, hk, ↓reduceDIte]; exact ih (by omega)

private lemma sum_filter_lt_succ_update {n k : ℕ} (hk : k < n) {β : Fin n → Type*}
    (prev base : (j : Fin n) → β j) (v : β ⟨k, hk⟩) (f : ∀ j : Fin n, β j → β j → ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k + 1),
      f j (Function.update prev ⟨k, hk⟩ v j) (base j)) =
    f ⟨k, hk⟩ v (base ⟨k, hk⟩) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), f j (prev j) (base j) := by
  let m : Fin n := ⟨k, hk⟩
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 < k + 1) =
      insert m (Finset.univ.filter (fun j : Fin n ↦ j.1 < k)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ if hjk : j.1 = k then Or.inl (Fin.ext hjk) else Or.inr (by omega),
      fun h ↦ h.elim (fun he ↦ by subst he; exact Nat.lt_succ_self k) Nat.lt_succ_of_lt⟩
  have hm_not : m ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 < k) := by simp [m]
  rw [hfilt, Finset.sum_insert hm_not, Function.update_self]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (fun h ↦ hm_not (by dsimp [m]; rw [← h]; exact hj))]

/-- One full proximal alternating minimization iteration of TOPA Stage I (Algorithm 1 lines 2–12):
updates $\bm{\alpha}_{k+1}$, then sweeps $U_{m,k+1}$ for $m \in \mathrm{Fin}\,M$, then sweeps
$\mathcal{G}_{t,k+1}$ for $t \in \mathrm{Fin}\,T_0$. -/
noncomputable def stageOneStep {T₀ p M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I)
    (state : TensorSeries T₀ M R × (Fin p → ℂ) ×
      ((m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ))
    (hRI : ∀ m : Fin M, R m ≤ I m) :
    TensorSeries T₀ M R × (Fin p → ℂ) ×
      ((m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :=
  let G_k := state.1; let alpha_k := state.2.1; let U_k := state.2.2
  let alpha_next := arSubproblemUpdate G_k lam alpha_k
  let U_next := sweepFactorPrefix phi lam X G_k U_k hRI M
  let G_next := sweepCoreUpdates phi lam X G_k alpha_next U_next T₀
  (G_next, alpha_next, U_next)

/-- Sufficient decrease inequality (eq. `(32)` / `\label{proof_inequality}`) for one iteration
of `stageOneStep`:
$$F_{T_0}(\mathcal{W}_k) \ge F_{T_0}(\mathcal{W}_{k+1}) +
\frac{\lambda}{2}\|\mathcal{W}_{k+1} - \mathcal{W}_k\|_F^2.$$ -/
theorem stageOneStep_descent {T₀ p M : ℕ} {I R : Fin M → ℕ}
    {phi lam : ℝ} (hphi : 0 < phi) (hlam : 0 < lam)
    (X : TensorSeries T₀ M I)
    (state : TensorSeries T₀ M R × (Fin p → ℂ) ×
      ((m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ))
    (hU : ∀ m : Fin M, state.2.2 m ∈ semiUnitarySet (Fin (I m)) (Fin (R m)))
    (hRI : ∀ m : Fin M, R m ≤ I m) :
    let next := stageOneStep phi lam X state hRI
    (∀ m : Fin M, next.2.2 m ∈ semiUnitarySet (Fin (I m)) (Fin (R m))) ∧
    stageOneObj phi X next.1 next.2.1 next.2.2 +
      (lam / 2) * ((∑ t : Fin T₀, tensorNormSq (next.1 t - state.1 t)) +
        (∑ m : Fin M, ‖next.2.2 m - state.2.2 m‖ ^ 2) +
        (∑ i : Fin p, Complex.normSq (next.2.1 i - state.2.1 i))) ≤
    stageOneObj phi X state.1 state.2.1 state.2.2 := by
  intro next
  let G_k := state.1; let alpha_k := state.2.1; let U_k := state.2.2
  let alpha_next := arSubproblemUpdate G_k lam alpha_k
  let U_next := sweepFactorPrefix phi lam X G_k U_k hRI M
  let G_next := sweepCoreUpdates phi lam X G_k alpha_next U_next T₀
  have hU_next := sweepFactorPrefix_isStiefel phi lam X G_k U_k hU hRI M
  have halpha_dec : stageOneObj phi X G_k alpha_next U_k +
      (lam / 2) * ∑ i : Fin p, Complex.normSq (alpha_next i - alpha_k i) ≤
      stageOneObj phi X G_k alpha_k U_k := by
    have hmin := (arSubproblemUpdate_isGlobalMin phi hlam X G_k alpha_k U_k).1 alpha_k
    simpa [sub_self, Complex.normSq_zero, Finset.sum_const_zero, mul_zero, add_zero] using hmin
  have hU_prefix_dec : ∀ k : ℕ, k ≤ M →
      stageOneObj phi X G_k alpha_next (sweepFactorPrefix phi lam X G_k U_k hRI k) +
        (lam / 2) * ∑ m ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k),
          ‖sweepFactorPrefix phi lam X G_k U_k hRI k m - U_k m‖ ^ 2 ≤
      stageOneObj phi X G_k alpha_next U_k := by
    intro k hk; induction k with
    | zero => simp [sweepFactorPrefix]
    | succ k ih =>
      have hkM : k < M := Nat.lt_of_succ_le hk
      let prev := sweepFactorPrefix phi lam X G_k U_k hRI k
      let m : Fin M := ⟨k, hkM⟩
      let u_star := exactModeFactorUpdate phi lam X G_k prev U_k m (hRI m)
      have hstep_eq : sweepFactorPrefix phi lam X G_k U_k hRI (k + 1) =
          Function.update prev m u_star := by
        dsimp [prev, m, u_star]; simp only [sweepFactorPrefix, hkM, ↓reduceDIte]
      have hprev_eq : prev = Function.update (stageFactorsAtMode prev U_k m) m (U_k m) := by
        funext j; dsimp [prev]
        by_cases hjm : j = m
        · subst hjm; rw [Function.update_self,
            sweepFactorPrefix_agree_of_ge phi lam X G_k U_k hRI k m le_rfl]
        · rw [Function.update_of_ne hjm, stageFactorsAtMode_def]
          by_cases hjk : j.1 < m.1
          · simp [hjk]
          · simp [hjk, sweepFactorPrefix_agree_of_ge phi lam X G_k U_k hRI k j (le_of_not_gt hjk)]
      have hnext_eq : Function.update prev m u_star =
          Function.update (stageFactorsAtMode prev U_k m) m u_star := by
        conv_lhs => rw [hprev_eq]; rw [Function.update_idem]
      have hmin_u := (exactModeFactorUpdate_spec phi lam X G_k prev U_k m (hRI m)).2
        (U_k m) (hU m)
      have hobj_rel : stageOneObj phi X G_k alpha_next (Function.update prev m u_star) +
          (lam / 2) * ‖u_star - U_k m‖ ^ 2 ≤ stageOneObj phi X G_k alpha_next prev := by
        have h1 : stageOneObj phi X G_k alpha_next (Function.update prev m u_star) -
            stageOneObj phi X G_k alpha_next prev =
            updateUSubproblemObj phi lam X G_k prev U_k m (U_k m) u_star -
            updateUSubproblemObj phi lam X G_k prev U_k m (U_k m) (U_k m) -
            (lam / 2) * ‖u_star - U_k m‖ ^ 2 := by
          rw [updateUSubproblemObj_def, updateUSubproblemObj_def, stageOneObj_def, stageOneObj_def]
          have htc1 : ∀ t, tuckerContract (fun j ↦ (Function.update prev m u_star j)ᴴ) (X t) =
              modeProdCast m (fun _ hne ↦ Function.update_of_ne hne (I m) R)
                (u_starᴴ.submatrix id (Fin.cast (by simp)))
                (leaveOneOutStepTensor prev U_k m (X t)) := fun t ↦ by
            rw [hnext_eq, tuckerContract_update_eq_modeProdCast_leaveOneOut]
          have htc2 : ∀ t, tuckerContract (fun j ↦ (prev j)ᴴ) (X t) =
              modeProdCast m (fun _ hne ↦ Function.update_of_ne hne (I m) R)
                ((U_k m)ᴴ.submatrix id (Fin.cast (by simp)))
                (leaveOneOutStepTensor prev U_k m (X t)) := fun t ↦ by
            conv_lhs => rw [hprev_eq]
            rw [tuckerContract_update_eq_modeProdCast_leaveOneOut]
          simp only [htc1, htc2, sub_self, norm_zero]; ring
        linarith
      rw [hstep_eq, sum_filter_lt_succ_update hkM prev U_k u_star (fun _ A B ↦ ‖A - B‖ ^ 2)]
      linarith [ih (le_of_lt hkM)]
  have hU_dec : stageOneObj phi X G_k alpha_next U_next +
      (lam / 2) * ∑ m : Fin M, ‖U_next m - U_k m‖ ^ 2 ≤
      stageOneObj phi X G_k alpha_next U_k := by
    have h := hU_prefix_dec M le_rfl
    have hfilt_all : Finset.univ.filter (fun j : Fin M ↦ j.1 < M) = Finset.univ := by ext j; simp
    rwa [hfilt_all] at h
  have hG_prefix_dec : ∀ k : ℕ, k ≤ T₀ →
      stageOneObj phi X (sweepCoreUpdates phi lam X G_k alpha_next U_next k) alpha_next U_next +
        (lam / 2) * ∑ t ∈ Finset.univ.filter (fun s : Fin T₀ ↦ s.1 < k),
          tensorNormSq (sweepCoreUpdates phi lam X G_k alpha_next U_next k t - G_k t) ≤
      stageOneObj phi X G_k alpha_next U_next := by
    intro k hk; induction k with
    | zero => simp [sweepCoreUpdates]
    | succ k ih =>
      have hkT : k < T₀ := Nat.lt_of_succ_le hk
      let prev := sweepCoreUpdates phi lam X G_k alpha_next U_next k
      let t : Fin T₀ := ⟨k, hkT⟩
      let g_star := exactCoreTensorUpdate phi lam X prev G_k alpha_next U_next t
      have hstep_eq : sweepCoreUpdates phi lam X G_k alpha_next U_next (k + 1) =
          Function.update prev t g_star := by
        dsimp [prev, t, g_star]; simp only [sweepCoreUpdates, hkT, ↓reduceDIte]
      have hprev_eq : prev = Function.update (stageCoresAtStep prev G_k t) t (G_k t) := by
        funext s; dsimp [prev]
        by_cases hst : s = t
        · subst hst; rw [Function.update_self,
            sweepCoreUpdates_agree_of_ge phi lam X G_k alpha_next U_next k t le_rfl]
        · rw [Function.update_of_ne hst, stageCoresAtStep_def]
          by_cases hsk : s.1 < t.1
          · simp [hsk]
          · simp [hsk, sweepCoreUpdates_agree_of_ge phi lam X G_k alpha_next U_next k s
              (le_of_not_gt hsk)]
      have hnext_eq : Function.update prev t g_star =
          Function.update (stageCoresAtStep prev G_k t) t g_star := by
        conv_lhs => rw [hprev_eq]; rw [Function.update_idem]
      have hmin_g := (exactCoreTensorUpdate_isGlobalMin hphi hlam X prev G_k alpha_next U_next t).1
        (G_k t)
      have hobj_rel : stageOneObj phi X (Function.update prev t g_star) alpha_next U_next +
          (lam / 2) * tensorNormSq (g_star - G_k t) ≤
          stageOneObj phi X prev alpha_next U_next := by
        have h1 : updateGSubproblemObj phi lam X prev G_k alpha_next U_next t g_star =
            stageOneObj phi X (Function.update prev t g_star) alpha_next U_next +
            (lam / 2) * tensorNormSq (g_star - G_k t) := by
          rw [updateGSubproblemObj_def, hnext_eq]
        have h2 : updateGSubproblemObj phi lam X prev G_k alpha_next U_next t (G_k t) =
            stageOneObj phi X prev alpha_next U_next := by
          rw [updateGSubproblemObj_def, ← hprev_eq]; simp
        linarith
      rw [hstep_eq,
        sum_filter_lt_succ_update hkT prev G_k g_star (fun _ A B ↦ tensorNormSq (A - B))]
      linarith [ih (le_of_lt hkT)]
  have hG_dec : stageOneObj phi X G_next alpha_next U_next +
      (lam / 2) * ∑ t : Fin T₀, tensorNormSq (G_next t - G_k t) ≤
      stageOneObj phi X G_k alpha_next U_next := by
    have h := hG_prefix_dec T₀ le_rfl
    have hfilt_all : Finset.univ.filter (fun s : Fin T₀ ↦ s.1 < T₀) = Finset.univ := by ext s; simp
    rwa [hfilt_all] at h
  refine ⟨hU_next, ?_⟩; dsimp [next, stageOneStep]; linarith

/-- Online initialization of the newly arriving core tensor $\mathcal{G}_{T+1}^{(T)}$
(Algorithm 2 line 4). -/
noncomputable def onlineNewCoreInit {T p M : ℕ} {I R : Fin M → ℕ}
    (phi : ℝ) (X_new : Tensor M I) (G_prev : TensorSeries T M R)
    (alpha_prev : Fin p → ℂ) (U_prev : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    Tensor M R :=
  ((1 + phi : ℝ)⁻¹ : ℂ) •
    (arPredict alpha_prev (extendSeries G_prev) T +
      (phi : ℂ) • tuckerContract (fun m ↦ (U_prev m)ᴴ) X_new)

/-- Global quadratic optimality of `onlineNewCoreInit` (Algorithm 2 line 4): for any
$\varphi \ge 0$, $\mathcal{G}_{T+1}^{(T)}$ is the unique global minimizer of
$\mathcal{G} \mapsto \|\mathcal{G} - f_{\bm{\alpha}^{(T)}}(\mathscr{G}_{[T]})\|_F^2 +
\varphi \|\mathcal{G} - \mathcal{X}_{T+1} \prod_{m=1}^M \times_m (U_m^{(T)})^H\|_F^2$. -/
theorem onlineNewCoreInit_isGlobalMin {T p M : ℕ} {I R : Fin M → ℕ}
    {phi : ℝ} (hphi : 0 ≤ phi) (X_new : Tensor M I) (G_prev : TensorSeries T M R)
    (alpha_prev : Fin p → ℂ) (U_prev : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    let G_star := onlineNewCoreInit phi X_new G_prev alpha_prev U_prev
    let obj : Tensor M R → ℝ := fun G ↦
      tensorNormSq (G - arPredict alpha_prev (extendSeries G_prev) T) +
        phi * tensorNormSq (G - tuckerContract (fun m ↦ (U_prev m)ᴴ) X_new)
    (∀ G : Tensor M R, obj G_star ≤ obj G) ∧
    (∀ G : Tensor M R, G ≠ G_star → obj G_star < obj G) := by
  intro G_star obj
  let A := arPredict alpha_prev (extendSeries G_prev) T
  let B := tuckerContract (fun m ↦ (U_prev m)ᴴ) X_new
  let c : ℝ := 1 + phi
  have hc_pos : 0 < c := by linarith
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hcG : (c : ℂ) • G_star = A + (phi : ℂ) • B := by
    change (c : ℂ) • ((c : ℂ)⁻¹ • (A + (phi : ℂ) • B)) = A + (phi : ℂ) • B
    rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
  have hdiff : ∀ G : Tensor M R, obj G - obj G_star = c * tensorNormSq (G - G_star) := by
    intro G
    dsimp [obj]
    have hsub1 : tensorNormSq (G - A) - tensorNormSq (G_star - A) =
        tensorNormSq G - tensorNormSq G_star -
          2 * RCLike.re (tensorInner (G - G_star) A) := by
      rw [tensorNormSq_sub, tensorNormSq_sub]
      have hin : tensorInner (G - G_star) A = tensorInner G A - tensorInner G_star A := by
        simp only [sub_eq_add_neg, tensorInner_add_left]
        simp only [tensorInner_def, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
      rw [hin, map_sub]; ring
    have hsub2 : tensorNormSq (G - B) - tensorNormSq (G_star - B) =
        tensorNormSq G - tensorNormSq G_star -
          2 * RCLike.re (tensorInner (G - G_star) B) := by
      rw [tensorNormSq_sub, tensorNormSq_sub]
      have hin : tensorInner (G - G_star) B = tensorInner G B - tensorInner G_star B := by
        simp only [sub_eq_add_neg, tensorInner_add_left]
        simp only [tensorInner_def, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
      rw [hin, map_sub]; ring
    have hcombine : (tensorNormSq (G - A) + phi * tensorNormSq (G - B)) -
        (tensorNormSq (G_star - A) + phi * tensorNormSq (G_star - B)) =
        (tensorNormSq (G - A) - tensorNormSq (G_star - A)) +
          phi * (tensorNormSq (G - B) - tensorNormSq (G_star - B)) := by ring
    rw [hcombine, hsub1, hsub2]
    have hin_cG : RCLike.re (tensorInner (G - G_star) ((c : ℂ) • G_star)) =
        RCLike.re (tensorInner (G - G_star) A) +
          phi * RCLike.re (tensorInner (G - G_star) B) := by
      rw [hcG, tensorInner_add_right, tensorInner_smul_right, map_add]
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    rw [tensorInner_smul_right] at hin_cG
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at hin_cG
    have hin_expand : RCLike.re (tensorInner (G - G_star) G_star) =
        RCLike.re (tensorInner G G_star) - tensorNormSq G_star := by
      have hin : tensorInner (G - G_star) G_star =
          tensorInner G G_star - tensorInner G_star G_star := by
        simp only [sub_eq_add_neg, tensorInner_add_left]
        simp only [tensorInner_def, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
      rw [hin, map_sub, re_tensorInner_self_eq_tensorNormSq]
    simp only [RCLike.re_to_complex] at hin_expand
    have hre_comb : (tensorInner (G - G_star) A).re +
        phi * (tensorInner (G - G_star) B).re =
        (1 + phi) * ((tensorInner G G_star).re - tensorNormSq G_star) := by
      dsimp [c] at hin_cG
      rw [← hin_cG, hin_expand]
    rw [tensorNormSq_sub]
    dsimp [c]
    calc tensorNormSq G - tensorNormSq G_star - 2 * (tensorInner (G - G_star) A).re +
          phi * (tensorNormSq G - tensorNormSq G_star - 2 * (tensorInner (G - G_star) B).re)
        = (1 + phi) * (tensorNormSq G - tensorNormSq G_star) -
          2 * ((tensorInner (G - G_star) A).re + phi * (tensorInner (G - G_star) B).re) := by
          ring
      _ = (1 + phi) * (tensorNormSq G - tensorNormSq G_star) -
          2 * ((1 + phi) * ((tensorInner G G_star).re - tensorNormSq G_star)) := by
          rw [hre_comb]
      _ = (1 + phi) * (tensorNormSq G - 2 * (tensorInner G G_star).re + tensorNormSq G_star) := by
          ring
  refine ⟨fun G ↦ ?_, fun G hne ↦ ?_⟩
  · have h := hdiff G
    nlinarith [tensorNormSq_nonneg (G - G_star)]
  · have h := hdiff G
    have hnorm_pos : 0 < tensorNormSq (G - G_star) := lt_of_le_of_ne (tensorNormSq_nonneg _)
      (fun h0 ↦ hne (sub_eq_zero.mp (tensorNormSq_eq_zero_iff.mp h0.symm)))
    nlinarith

/-- Stage II online updating and prediction step (Algorithm 2 lines 4–17): initializes
$\mathcal{G}_{T+1}$ via `onlineNewCoreInit`, runs $K$ iterations of `stageOneStep` at horizon
$T + 1$, and returns the updated state together with $\hat{\mathcal{X}}_{T+2}$ (eq. `(22)`). -/
noncomputable def stageTwoStep {T p M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (K : ℕ) (X : TensorSeries (T + 1) M I)
    (G_prev : TensorSeries T M R) (alpha_prev : Fin p → ℂ)
    (U_prev : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (hRI : ∀ m : Fin M, R m ≤ I m) :
    (TensorSeries (T + 1) M R × (Fin p → ℂ) ×
      ((m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)) × Tensor M I :=
  let g_new := onlineNewCoreInit phi (X (Fin.last T)) G_prev alpha_prev U_prev
  let G_init : TensorSeries (T + 1) M R := Fin.snoc G_prev g_new
  let finalState := Nat.iterate (fun st ↦ stageOneStep phi lam X st hRI) K
    (G_init, alpha_prev, U_prev)
  (finalState, predictTensor finalState.2.1 finalState.2.2 (extendSeries finalState.1) (T + 1))

/-! ### 2. Tucker Rank and Table 1 Computational Complexity Counts -/

/-- Tucker rank (multilinear rank) $\mathcal{R}(\mathcal{X}) =
(\mathrm{rank}(\mathcal{X}_{(1)}), \dots, \mathrm{rank}(\mathcal{X}_{(M)}))$ (Section 2.1). -/
noncomputable def tuckerRank {M : ℕ} {I : Fin M → ℕ} (X : Tensor M I) : Fin M → ℕ :=
  fun m ↦ (modeUnfold m X).rank

/-- Definitional expansion of `tuckerRank`. -/
theorem tuckerRank_def {M : ℕ} {I : Fin M → ℕ} (X : Tensor M I) :
    tuckerRank X = fun m ↦ (modeUnfold m X).rank := by
  unfold tuckerRank; rfl

/-- Mode-$m$ component of `tuckerRank`. -/
@[simp]
theorem tuckerRank_apply {M : ℕ} {I : Fin M → ℕ} (X : Tensor M I) (m : Fin M) :
    tuckerRank X m = (modeUnfold m X).rank := by
  rw [tuckerRank_def]

/-- Table 1 Row 1: Operation count $M \bar{I}^M \bar{R}$ for Line 4 of TOPA-Stage II. -/
def tableOneLine4Ops (M Ibar Rbar : ℕ) : ℕ := M * Ibar ^ M * Rbar

/-- Table 1 Row 2: Operation count $p^3 \bar{R}^M$ for computing $\mathcal{P}_{k+1}^{(T+1)}$. -/
def tableOneArOps (M p Rbar : ℕ) : ℕ := p ^ 3 * Rbar ^ M

/-- Table 1 Row 3: Operation count $MT((M - 1)\bar{I}^M \bar{R} + \bar{R}^M \bar{I})$ for
updating all $M$ projection matrices via eq. `(12)` / `\eqref{update_u_result}`. -/
def tableOneUOps (M T Ibar Rbar : ℕ) : ℕ :=
  M * T * ((M - 1) * Ibar ^ M * Rbar + Rbar ^ M * Ibar)

/-- Table 1 Row 4: Operation count $T(M \bar{I}^M \bar{R} + p \bar{R}^M)$ for updating all
$T$ core tensors via eq. `(14)` / `\eqref{update_g}`. -/
def tableOneGOps (M T p Ibar Rbar : ℕ) : ℕ :=
  T * (M * Ibar ^ M * Rbar + p * Rbar ^ M)

/-- Table 1 Total Row: Dominant per-iteration complexity
$M^2 T \bar{I}^M \bar{R} + M T \bar{R}^M \bar{I}$ (`tableOneTotalOps`). -/
def tableOneTotalOps (M T Ibar Rbar : ℕ) : ℕ :=
  M ^ 2 * T * Ibar ^ M * Rbar + M * T * Rbar ^ M * Ibar

/-- Body-text per-iteration complexity expression
$2 M T \bar{I}^M \bar{R} + M(M - 1) T \bar{R}^M \bar{I}$ (Section 3.2, line 559). -/
def tableOneBodyTextOps (M T Ibar Rbar : ℕ) : ℕ :=
  2 * M * T * Ibar ^ M * Rbar + M * (M - 1) * T * Rbar ^ M * Ibar

/-- Exact algebraic sum of the $U_m$-update and $\mathcal{G}_t$-update rows of Table 1 for
$M \ge 1$: `tableOneUOps M T Ibar Rbar + tableOneGOps M T p Ibar Rbar =
tableOneTotalOps M T Ibar Rbar + T * p * Rbar ^ M`. -/
theorem tableOneUOps_add_tableOneGOps {M : ℕ} (hM : 1 ≤ M) (T p Ibar Rbar : ℕ) :
    tableOneUOps M T Ibar Rbar + tableOneGOps M T p Ibar Rbar =
      tableOneTotalOps M T Ibar Rbar + T * p * Rbar ^ M := by
  unfold tableOneUOps tableOneGOps tableOneTotalOps
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  simp only [Nat.add_sub_cancel_left]; ring

/-- Exact sum of all four rows of Table 1 (`Line 4 + AR + U + G`) for $M \ge 1$. -/
theorem tableOne_all_rows_sum {M : ℕ} (hM : 1 ≤ M) (T p Ibar Rbar : ℕ) :
    tableOneLine4Ops M Ibar Rbar + tableOneArOps M p Rbar +
      tableOneUOps M T Ibar Rbar + tableOneGOps M T p Ibar Rbar =
      tableOneTotalOps M T Ibar Rbar +
        (M * Ibar ^ M * Rbar + p ^ 3 * Rbar ^ M + T * p * Rbar ^ M) := by
  have h := tableOneUOps_add_tableOneGOps hM T p Ibar Rbar
  unfold tableOneLine4Ops tableOneArOps; linarith

end Papers.arxiv_2403_18320
