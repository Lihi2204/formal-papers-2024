/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Trang H. Tran, Lam M.
   Nguyen, "Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization",
   arXiv:2410.22297, https://arxiv.org/abs/2410.22297. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22297.EnvelopesAndKKT
public import PaperLib.Optimization.FirstOrder.StrongSmooth

import Mathlib.Tactic.Positivity

/-!
# Algorithm 2 Schemes and Trajectories (NC Setting)

Formalizes the Algorithm 2 (`alg:SGM2`) schemes—lower-level gradient ascent (`eq:GD4lower_prob`),
lower-level shuffling gradient ascent (`eq:SGM4lower_prob`, `eq:SGM3_SGM4lower_prob`),
upper-level shuffling gradient descent (`eq:SGM4upper_prob`), gradient/drift estimators, and
multi-epoch semi-shuffling / full-shuffling trajectories—of Tran-Dinh, Tran, and Nguyen,
*"Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization"* (`arXiv:2410.22297`,
NeurIPS 2024, CC BY 4.0).

## Main declarations

- **NC strong concavity vs smoothness**: `AssumptionA3_NC.muH_le_Lu_of_pos`.
- **Lower-level schemes**: `MinimaxProblem.alg2LowerGDStep`, `MinimaxProblem.alg2LowerGD`,
  `MinimaxProblem.alg2LowerShufflingInner`, `MinimaxProblem.alg2LowerShufflingEpoch`,
  `MinimaxProblem.alg2LowerShuffling`.
- **Upper-level schemes**: `MinimaxProblem.alg2UpperShufflingInner`,
  `MinimaxProblem.alg2UpperShufflingEpoch`, `MinimaxProblem.alg2GradWEst`,
  `MinimaxProblem.alg2UpperDrift`.
- **Multi-epoch trajectories**: `MinimaxProblem.alg2SemiTrajectory`,
  `MinimaxProblem.alg2FullTrajectory`.

## Source correspondence

- `sections/SGM_main_paper_alg2.tex`: `Algorithm~\ref{alg:SGM2}`, `\eqref{eq:approx_grad_phi}`,
  `\eqref{eq:GD4lower_prob}`, `\eqref{eq:SGM4lower_prob}`, `\eqref{eq:SGM4upper_prob}`.
- `suppdocs/SGM_supp_docs_part3.tex`: `\eqref{eq:SGM2_gt_quantity}`,
  `\eqref{eq:SGM2_w_update_upto_i}`.
- `suppdocs/SGM_supp_docs_part5.tex`: `\eqref{eq:SGM3_SGM4lower_prob}`.
-/

public section

noncomputable section

open Filter Metric Set Topology VariationalAnalysis
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22297

section NCParameterBound

/-- When $q > 0$, `Euc q` is nontrivial, so $\mu_H \le L_u$ follows from $\mu_H$-strong
concavity of $\mathcal{H}(\cdot, \cdot)$ in $u$ and $L_u$-Lipschitzness of $\nabla_u \mathcal{H}$.
-/
theorem AssumptionA3_NC.muH_le_Lu_of_pos {p q n : ℕ} {P : MinimaxProblem p q n}
    {gradW : Fin n → Euc p → Euc q → Euc p} {gradU : Fin n → Euc p → Euc q → Euc q}
    {μH Lw Lu Θw σw Θu σu : ℝ} (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu) (hq : 0 < q) :
    μH ≤ Lu := by
  let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hsc : StrongConvexOn univ μH (fun u ↦ -P.HAvg 0 u) :=
    UniformConcaveOn.neg (hNC.strongConcave_HAvg_u 0)
  exact hsc.le_of_hasLipschitzGrad (hNC.hasLipschitzGrad_neg_HAvg_u hA0 0)

end NCParameterBound

private lemma sum_ite_lt_succ {n k : ℕ} {α : Type*} [AddCommMonoid α] (hk : k < n)
    (f : Fin n → α) :
    (∑ j : Fin n, if (j : ℕ) < k + 1 then f j else 0) =
      (∑ j : Fin n, if (j : ℕ) < k then f j else 0) + f ⟨k, hk⟩ := by
  let fk : Fin n := ⟨k, hk⟩
  have hterm : ∀ j : Fin n, (if (j : ℕ) < k + 1 then f j else 0) =
      (if (j : ℕ) < k then f j else 0) + (if j = fk then f j else 0) := fun j ↦ by
    by_cases hj : j = fk
    · subst hj; simp [fk]
    · have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
      have hiff : (j : ℕ) < k + 1 ↔ (j : ℕ) < k := by omega
      simp [hj, hiff]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

namespace MinimaxProblem

variable {p q n : ℕ} (P : MinimaxProblem p q n)

/-! ### Algorithm 2 schemes (`alg:SGM2`) -/

/-- One step of the lower-level proximal gradient ascent scheme `\eqref{eq:GD4lower_prob}`:
$\widehat{u}_{s} := \mathrm{prox}_{\hat{\eta} h}(\widehat{u}_{s-1} +
\hat{\eta} \nabla_u \mathcal{H}(w, \widehat{u}_{s-1}))$. -/
def alg2LowerGDStep (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) (u : Euc q) : Euc q :=
  proximalOp P.h ηHat (u + (ηHat : ℝ) • gradUAvg gradU w u)

@[grind =]
theorem alg2LowerGDStep_apply (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) (u : Euc q) :
    P.alg2LowerGDStep gradU ηHat w u =
      proximalOp P.h ηHat (u + (ηHat : ℝ) • gradUAvg gradU w u) := by rfl

/-- $S$-step lower-level proximal gradient ascent `\eqref{eq:GD4lower_prob}` starting at `uStart`.
-/
def alg2LowerGD (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) (S : ℕ) (uStart : Euc q) : Euc q :=
  (P.alg2LowerGDStep gradU ηHat w)^[S] uStart

@[grind =]
theorem alg2LowerGD_apply (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) (S : ℕ) (uStart : Euc q) :
    P.alg2LowerGD gradU ηHat w S uStart = (P.alg2LowerGDStep gradU ηHat w)^[S] uStart := by rfl

@[simp, grind =]
theorem alg2LowerGD_zero (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) (uStart : Euc q) :
    P.alg2LowerGD gradU ηHat w 0 uStart = uStart := by
  rw [alg2LowerGD_apply, Function.iterate_zero, id]

@[simp, grind =]
theorem alg2LowerGD_succ (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) (S : ℕ) (uStart : Euc q) :
    P.alg2LowerGD gradU ηHat w (S + 1) uStart =
      P.alg2LowerGDStep gradU ηHat w (P.alg2LowerGD gradU ηHat w S uStart) := by
  rw [alg2LowerGD_apply, alg2LowerGD_apply, Function.iterate_succ_apply']

/-- Inner shuffling ascent iterates $u_0^{(s,t)}, \dots, u_n^{(s,t)}$ (`\eqref{eq:SGM4lower_prob}`):
$u_{i+1} := u_i + \frac{\hat{\eta}}{n} \nabla_u \mathcal{H}_{\pi(i)}(w, u_i)$. -/
def alg2LowerShufflingInner (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) (π : Equiv.Perm (Fin n)) (uStart : Euc q) : Fin (n + 1) → Euc q :=
  Fin.induction (motive := fun _ ↦ Euc q) uStart
    fun i prev ↦ prev + ((ηHat : ℝ) / n) • gradU (π i) w prev

@[grind =]
theorem alg2LowerShufflingInner_apply (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) (π : Equiv.Perm (Fin n)) (uStart : Euc q) (k : Fin (n + 1)) :
    alg2LowerShufflingInner gradU ηHat w π uStart k =
      Fin.induction (motive := fun _ ↦ Euc q) uStart
        (fun i prev ↦ prev + ((ηHat : ℝ) / n) • gradU (π i) w prev) k := by rfl

@[simp, grind =]
theorem alg2LowerShufflingInner_zero (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) (π : Equiv.Perm (Fin n)) (uStart : Euc q) :
    alg2LowerShufflingInner gradU ηHat w π uStart 0 = uStart := by
  rfl

@[simp, grind =]
theorem alg2LowerShufflingInner_succ (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) (π : Equiv.Perm (Fin n)) (uStart : Euc q) (i : Fin n) :
    alg2LowerShufflingInner gradU ηHat w π uStart i.succ =
      alg2LowerShufflingInner gradU ηHat w π uStart i.castSucc +
        ((ηHat : ℝ) / n) • gradU (π i) w
          (alg2LowerShufflingInner gradU ηHat w π uStart i.castSucc) := by
  rw [alg2LowerShufflingInner_apply, alg2LowerShufflingInner_apply, Fin.induction_succ]

theorem alg2LowerShufflingInner_eq_add_sum (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) (π : Equiv.Perm (Fin n)) (uStart : Euc q) (k : ℕ) (hk : k ≤ n) :
    alg2LowerShufflingInner gradU ηHat w π uStart ⟨k, Nat.lt_succ_of_le hk⟩ =
      uStart + ((ηHat : ℝ) / n) • ∑ j : Fin n, if (j : ℕ) < k then
        gradU (π j) w (alg2LowerShufflingInner gradU ηHat w π uStart j.castSucc) else 0 := by
  induction k with
  | zero =>
    have h0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, alg2LowerShufflingInner_zero]; simp
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    let fk : Fin n := ⟨k, hk⟩
    have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = fk.succ := rfl
    have hcast : fk.castSucc = ⟨k, Nat.lt_succ_of_le hk_le⟩ := rfl
    have hprev : alg2LowerShufflingInner gradU ηHat w π uStart fk.castSucc =
        uStart + ((ηHat : ℝ) / n) • ∑ j : Fin n, if (j : ℕ) < k then
          gradU (π j) w (alg2LowerShufflingInner gradU ηHat w π uStart j.castSucc) else 0 := by
      rw [hcast]; exact ih hk_le
    rw [hsucc, alg2LowerShufflingInner_succ, sum_ite_lt_succ hk fun j ↦
      gradU (π j) w (alg2LowerShufflingInner gradU ηHat w π uStart j.castSucc), smul_add]
    conv_lhs => enter [1]; rw [hprev]
    dsimp only [fk]; abel

/-- One epoch of the lower-level shuffling ascent scheme (`\eqref{eq:SGM4lower_prob}`,
`\eqref{eq:SGM3_SGM4lower_prob}`): $\widehat{u}_s := \mathrm{prox}_{\hat{\eta} h}(u_n)$. -/
def alg2LowerShufflingEpoch (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) (π : Equiv.Perm (Fin n)) (uStart : Euc q) : Euc q :=
  proximalOp P.h ηHat (alg2LowerShufflingInner gradU ηHat w π uStart ⟨n, Nat.lt_succ_self n⟩)

@[grind =]
theorem alg2LowerShufflingEpoch_apply (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) (π : Equiv.Perm (Fin n)) (uStart : Euc q) :
    P.alg2LowerShufflingEpoch gradU ηHat w π uStart =
      proximalOp P.h ηHat
        (alg2LowerShufflingInner gradU ηHat w π uStart ⟨n, Nat.lt_succ_self n⟩) := by rfl

/-- $S$-epoch lower-level shuffling gradient ascent (`\eqref{eq:SGM4lower_prob}`) driven by
permutations `πs : Fin S → Equiv.Perm (Fin n)` starting from `uStart`. -/
def alg2LowerShuffling (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) : ∀ {S : ℕ}, (Fin S → Equiv.Perm (Fin n)) → Euc q → Euc q
  | 0, _, uStart => uStart
  | _ + 1, πs, uStart =>
      P.alg2LowerShufflingEpoch gradU ηHat w (πs (Fin.last _))
        (alg2LowerShuffling gradU ηHat w (fun j ↦ πs j.castSucc) uStart)

@[simp, grind =]
theorem alg2LowerShuffling_zero (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) (πs : Fin 0 → Equiv.Perm (Fin n)) (uStart : Euc q) :
    P.alg2LowerShuffling gradU ηHat w πs uStart = uStart := by rfl

@[simp, grind =]
theorem alg2LowerShuffling_succ (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) {S : ℕ} (πs : Fin (S + 1) → Equiv.Perm (Fin n)) (uStart : Euc q) :
    P.alg2LowerShuffling gradU ηHat w πs uStart =
      P.alg2LowerShufflingEpoch gradU ηHat w (πs (Fin.last S))
        (P.alg2LowerShuffling gradU ηHat w (fun j ↦ πs j.castSucc) uStart) := by rfl

@[grind =]
theorem alg2LowerShuffling_one (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (w : Euc p) (πs : Fin 1 → Equiv.Perm (Fin n)) (uStart : Euc q) :
    P.alg2LowerShuffling gradU ηHat w πs uStart =
      P.alg2LowerShufflingEpoch gradU ηHat w (πs 0) uStart := by
  rw [alg2LowerShuffling_succ, alg2LowerShuffling_zero]; rfl

/-- Inner shuffling descent iterates $w_0^{(t)}, \dots, w_n^{(t)}$ (`\eqref{eq:SGM4upper_prob}`):
$w_{i+1} := w_i - \frac{\eta}{n} \nabla_w \mathcal{H}_{\hat{\pi}(i)}(w_i, \widetilde{u}_t)$. -/
def alg2UpperShufflingInner (gradW : Fin n → Euc p → Euc q → Euc p) (η : ℝ≥0)
    (uNext : Euc q) (πHat : Equiv.Perm (Fin n)) (wStart : Euc p) : Fin (n + 1) → Euc p :=
  Fin.induction (motive := fun _ ↦ Euc p) wStart
    fun i prev ↦ prev - ((η : ℝ) / n) • gradW (πHat i) prev uNext

@[grind =]
theorem alg2UpperShufflingInner_apply (gradW : Fin n → Euc p → Euc q → Euc p) (η : ℝ≥0)
    (uNext : Euc q) (πHat : Equiv.Perm (Fin n)) (wStart : Euc p) (k : Fin (n + 1)) :
    alg2UpperShufflingInner gradW η uNext πHat wStart k =
      Fin.induction (motive := fun _ ↦ Euc p) wStart
        (fun i prev ↦ prev - ((η : ℝ) / n) • gradW (πHat i) prev uNext) k := by rfl

@[simp, grind =]
theorem alg2UpperShufflingInner_zero (gradW : Fin n → Euc p → Euc q → Euc p) (η : ℝ≥0)
    (uNext : Euc q) (πHat : Equiv.Perm (Fin n)) (wStart : Euc p) :
    alg2UpperShufflingInner gradW η uNext πHat wStart 0 = wStart := by
  rfl

@[simp, grind =]
theorem alg2UpperShufflingInner_succ (gradW : Fin n → Euc p → Euc q → Euc p) (η : ℝ≥0)
    (uNext : Euc q) (πHat : Equiv.Perm (Fin n)) (wStart : Euc p) (i : Fin n) :
    alg2UpperShufflingInner gradW η uNext πHat wStart i.succ =
      alg2UpperShufflingInner gradW η uNext πHat wStart i.castSucc -
        ((η : ℝ) / n) • gradW (πHat i)
          (alg2UpperShufflingInner gradW η uNext πHat wStart i.castSucc) uNext := by
  rw [alg2UpperShufflingInner_apply, alg2UpperShufflingInner_apply, Fin.induction_succ]

theorem alg2UpperShufflingInner_eq_sub_sum (gradW : Fin n → Euc p → Euc q → Euc p) (η : ℝ≥0)
    (uNext : Euc q) (πHat : Equiv.Perm (Fin n)) (wStart : Euc p) (k : ℕ) (hk : k ≤ n) :
    alg2UpperShufflingInner gradW η uNext πHat wStart ⟨k, Nat.lt_succ_of_le hk⟩ =
      wStart - ((η : ℝ) / n) • ∑ j : Fin n, if (j : ℕ) < k then
        gradW (πHat j) (alg2UpperShufflingInner gradW η uNext πHat wStart j.castSucc) uNext
      else 0 := by
  induction k with
  | zero =>
    have h0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, alg2UpperShufflingInner_zero]; simp
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    let fk : Fin n := ⟨k, hk⟩
    have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = fk.succ := rfl
    have hcast : fk.castSucc = ⟨k, Nat.lt_succ_of_le hk_le⟩ := rfl
    have hprev : alg2UpperShufflingInner gradW η uNext πHat wStart fk.castSucc =
        wStart - ((η : ℝ) / n) • ∑ j : Fin n, if (j : ℕ) < k then
          gradW (πHat j) (alg2UpperShufflingInner gradW η uNext πHat wStart j.castSucc) uNext
        else 0 := by
      rw [hcast]; exact ih hk_le
    rw [hsucc, alg2UpperShufflingInner_succ, sum_ite_lt_succ hk fun j ↦
      gradW (πHat j) (alg2UpperShufflingInner gradW η uNext πHat wStart j.castSucc) uNext,
      smul_add]
    conv_lhs => enter [1]; rw [hprev]
    dsimp only [fk]; abel

/-- One epoch of the upper-level shuffling descent scheme (`\eqref{eq:SGM4upper_prob}`):
$\widetilde{w}_t := \mathrm{prox}_{\eta f}(w_n^{(t)})$. -/
def alg2UpperShufflingEpoch (gradW : Fin n → Euc p → Euc q → Euc p) (η : ℝ≥0)
    (uNext : Euc q) (πHat : Equiv.Perm (Fin n)) (wStart : Euc p) : Euc p :=
  proximalOp P.f η (alg2UpperShufflingInner gradW η uNext πHat wStart ⟨n, Nat.lt_succ_self n⟩)

@[grind =]
theorem alg2UpperShufflingEpoch_apply (gradW : Fin n → Euc p → Euc q → Euc p) (η : ℝ≥0)
    (uNext : Euc q) (πHat : Equiv.Perm (Fin n)) (wStart : Euc p) :
    P.alg2UpperShufflingEpoch gradW η uNext πHat wStart =
      proximalOp P.f η
        (alg2UpperShufflingInner gradW η uNext πHat wStart ⟨n, Nat.lt_succ_self n⟩) := by rfl

/-- Shuffling gradient estimator `\eqref{eq:SGM2_gt_quantity}` for the upper-level update:
$g_t := \frac{1}{n} \sum_{i=1}^n \nabla_w \mathcal{H}_{\hat{\pi}(i)}(w_{i-1}^{(t)},
\widetilde{u}_t)$. -/
def alg2GradWEst (gradW : Fin n → Euc p → Euc q → Euc p) (η : ℝ≥0)
    (uNext : Euc q) (πHat : Equiv.Perm (Fin n)) (wStart : Euc p) : Euc p :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n,
    gradW (πHat i) (alg2UpperShufflingInner gradW η uNext πHat wStart i.castSucc) uNext

@[grind =]
theorem alg2GradWEst_apply (gradW : Fin n → Euc p → Euc q → Euc p) (η : ℝ≥0)
    (uNext : Euc q) (πHat : Equiv.Perm (Fin n)) (wStart : Euc p) :
    alg2GradWEst gradW η uNext πHat wStart =
      ((n : ℝ)⁻¹) • ∑ i : Fin n,
        gradW (πHat i)
          (alg2UpperShufflingInner gradW η uNext πHat wStart i.castSucc) uNext := by rfl

theorem alg2UpperShufflingInner_last_eq_sub_gradWEst
    (gradW : Fin n → Euc p → Euc q → Euc p) (η : ℝ≥0)
    (uNext : Euc q) (πHat : Equiv.Perm (Fin n)) (wStart : Euc p) :
    alg2UpperShufflingInner gradW η uNext πHat wStart ⟨n, Nat.lt_succ_self n⟩ =
      wStart - (η : ℝ) • alg2GradWEst gradW η uNext πHat wStart := by
  rw [alg2UpperShufflingInner_eq_sub_sum gradW η uNext πHat wStart n le_rfl, alg2GradWEst_apply]
  have hsum : (∑ j : Fin n, if (j : ℕ) < n then
        gradW (πHat j) (alg2UpperShufflingInner gradW η uNext πHat wStart j.castSucc) uNext
      else 0) =
      ∑ j : Fin n,
        gradW (πHat j) (alg2UpperShufflingInner gradW η uNext πHat wStart j.castSucc) uNext :=
    Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  rw [hsum, div_eq_mul_inv, mul_smul]

/-- Upper-level inner drift quantity (`\eqref{eq:SGM2_key_bounds_for_wt_2}`):
$\Delta_t := \frac{1}{n} \sum_{i=0}^{n-1} \|w_i^{(t)} - w_0^{(t)}\|^2$. -/
def alg2UpperDrift (gradW : Fin n → Euc p → Euc q → Euc p) (η : ℝ≥0)
    (uNext : Euc q) (πHat : Equiv.Perm (Fin n)) (wStart : Euc p) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n,
    ‖alg2UpperShufflingInner gradW η uNext πHat wStart i.castSucc - wStart‖ ^ 2

@[grind =]
theorem alg2UpperDrift_apply (gradW : Fin n → Euc p → Euc q → Euc p) (η : ℝ≥0)
    (uNext : Euc q) (πHat : Equiv.Perm (Fin n)) (wStart : Euc p) :
    alg2UpperDrift gradW η uNext πHat wStart =
      ((n : ℝ)⁻¹) * ∑ i : Fin n,
        ‖alg2UpperShufflingInner gradW η uNext πHat wStart i.castSucc - wStart‖ ^ 2 := by rfl

/-- Multi-epoch trajectory of the **semi-shuffling variant** of Algorithm 2 (`alg:SGM2`),
combining lower-level proximal gradient ascent (`alg2LowerGD`) with upper-level shuffling descent
(`alg2UpperShufflingEpoch`). -/
def alg2SemiTrajectory (gradW : Fin n → Euc p → Euc q → Euc p)
    (gradU : Fin n → Euc p → Euc q → Euc q) (η ηHat : ℝ≥0) (S : ℕ)
    (init : Euc p × Euc q) (πHats : ℕ → Equiv.Perm (Fin n)) :
    ∀ T : ℕ, Fin (T + 1) → Euc p × Euc q
  | 0, _ => init
  | T + 1, k =>
      Fin.lastCases
        (let prev := alg2SemiTrajectory gradW gradU η ηHat S init πHats T (Fin.last T)
         let uNext := P.alg2LowerGD gradU ηHat prev.1 S prev.2
         let wNext := P.alg2UpperShufflingEpoch gradW η uNext (πHats T) prev.1
         (wNext, uNext))
        (alg2SemiTrajectory gradW gradU η ηHat S init πHats T)
        k

@[simp, grind =]
theorem alg2SemiTrajectory_zero_step (gradW : Fin n → Euc p → Euc q → Euc p)
    (gradU : Fin n → Euc p → Euc q → Euc q) (η ηHat : ℝ≥0) (S : ℕ)
    (init : Euc p × Euc q) (πHats : ℕ → Equiv.Perm (Fin n)) (k : Fin 1) :
    P.alg2SemiTrajectory gradW gradU η ηHat S init πHats 0 k = init := by rfl

@[simp, grind =]
theorem alg2SemiTrajectory_last_succ (gradW : Fin n → Euc p → Euc q → Euc p)
    (gradU : Fin n → Euc p → Euc q → Euc q) (η ηHat : ℝ≥0) (S : ℕ)
    (init : Euc p × Euc q) (πHats : ℕ → Equiv.Perm (Fin n)) (T : ℕ) :
    P.alg2SemiTrajectory gradW gradU η ηHat S init πHats (T + 1) (Fin.last (T + 1)) =
      (let prev := P.alg2SemiTrajectory gradW gradU η ηHat S init πHats T (Fin.last T)
       let uNext := P.alg2LowerGD gradU ηHat prev.1 S prev.2
       let wNext := P.alg2UpperShufflingEpoch gradW η uNext (πHats T) prev.1
       (wNext, uNext)) := by
  dsimp only [alg2SemiTrajectory]
  rw [Fin.lastCases_last]

@[simp, grind =]
theorem alg2SemiTrajectory_castSucc (gradW : Fin n → Euc p → Euc q → Euc p)
    (gradU : Fin n → Euc p → Euc q → Euc q) (η ηHat : ℝ≥0) (S : ℕ)
    (init : Euc p × Euc q) (πHats : ℕ → Equiv.Perm (Fin n)) (T : ℕ) (k : Fin (T + 1)) :
    P.alg2SemiTrajectory gradW gradU η ηHat S init πHats (T + 1) k.castSucc =
      P.alg2SemiTrajectory gradW gradU η ηHat S init πHats T k := by
  dsimp only [alg2SemiTrajectory]
  rw [Fin.lastCases_castSucc]

@[simp, grind =]
theorem alg2SemiTrajectory_zero (gradW : Fin n → Euc p → Euc q → Euc p)
    (gradU : Fin n → Euc p → Euc q → Euc q) (η ηHat : ℝ≥0) (S : ℕ)
    (init : Euc p × Euc q) (πHats : ℕ → Equiv.Perm (Fin n)) (T : ℕ) :
    P.alg2SemiTrajectory gradW gradU η ηHat S init πHats T 0 = init := by
  induction T with
  | zero => exact P.alg2SemiTrajectory_zero_step gradW gradU η ηHat S init πHats 0
  | succ T ih =>
    change P.alg2SemiTrajectory gradW gradU η ηHat S init πHats (T + 1)
      (0 : Fin (T + 1)).castSucc = init
    rw [alg2SemiTrajectory_castSucc]; exact ih

/-- Multi-epoch trajectory of the **full-shuffling variant** of Algorithm 2 (`alg:SGM2`),
combining lower-level shuffling ascent (`alg2LowerShuffling`) with upper-level shuffling descent
(`alg2UpperShufflingEpoch`). -/
def alg2FullTrajectory (gradW : Fin n → Euc p → Euc q → Euc p)
    (gradU : Fin n → Euc p → Euc q → Euc q) (η ηHat : ℝ≥0) (S : ℕ)
    (init : Euc p × Euc q) (πLow : ℕ → Fin S → Equiv.Perm (Fin n))
    (πHats : ℕ → Equiv.Perm (Fin n)) :
    ∀ T : ℕ, Fin (T + 1) → Euc p × Euc q
  | 0, _ => init
  | T + 1, k =>
      Fin.lastCases
        (let prev := alg2FullTrajectory gradW gradU η ηHat S init πLow πHats T (Fin.last T)
         let uNext := P.alg2LowerShuffling gradU ηHat prev.1 (πLow T) prev.2
         let wNext := P.alg2UpperShufflingEpoch gradW η uNext (πHats T) prev.1
         (wNext, uNext))
        (alg2FullTrajectory gradW gradU η ηHat S init πLow πHats T)
        k

@[simp, grind =]
theorem alg2FullTrajectory_zero_step (gradW : Fin n → Euc p → Euc q → Euc p)
    (gradU : Fin n → Euc p → Euc q → Euc q) (η ηHat : ℝ≥0) (S : ℕ)
    (init : Euc p × Euc q) (πLow : ℕ → Fin S → Equiv.Perm (Fin n))
    (πHats : ℕ → Equiv.Perm (Fin n)) (k : Fin 1) :
    P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats 0 k = init := by rfl

@[simp, grind =]
theorem alg2FullTrajectory_last_succ (gradW : Fin n → Euc p → Euc q → Euc p)
    (gradU : Fin n → Euc p → Euc q → Euc q) (η ηHat : ℝ≥0) (S : ℕ)
    (init : Euc p × Euc q) (πLow : ℕ → Fin S → Equiv.Perm (Fin n))
    (πHats : ℕ → Equiv.Perm (Fin n)) (T : ℕ) :
    P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats (T + 1) (Fin.last (T + 1)) =
      (let prev := P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats T (Fin.last T)
       let uNext := P.alg2LowerShuffling gradU ηHat prev.1 (πLow T) prev.2
       let wNext := P.alg2UpperShufflingEpoch gradW η uNext (πHats T) prev.1
       (wNext, uNext)) := by
  dsimp only [alg2FullTrajectory]
  rw [Fin.lastCases_last]

@[simp, grind =]
theorem alg2FullTrajectory_castSucc (gradW : Fin n → Euc p → Euc q → Euc p)
    (gradU : Fin n → Euc p → Euc q → Euc q) (η ηHat : ℝ≥0) (S : ℕ)
    (init : Euc p × Euc q) (πLow : ℕ → Fin S → Equiv.Perm (Fin n))
    (πHats : ℕ → Equiv.Perm (Fin n)) (T : ℕ) (k : Fin (T + 1)) :
    P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats (T + 1) k.castSucc =
      P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats T k := by
  dsimp only [alg2FullTrajectory]
  rw [Fin.lastCases_castSucc]

@[simp, grind =]
theorem alg2FullTrajectory_zero (gradW : Fin n → Euc p → Euc q → Euc p)
    (gradU : Fin n → Euc p → Euc q → Euc q) (η ηHat : ℝ≥0) (S : ℕ)
    (init : Euc p × Euc q) (πLow : ℕ → Fin S → Equiv.Perm (Fin n))
    (πHats : ℕ → Equiv.Perm (Fin n)) (T : ℕ) :
    P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats T 0 = init := by
  induction T with
  | zero => exact P.alg2FullTrajectory_zero_step gradW gradU η ηHat S init πLow πHats 0
  | succ T ih =>
    change P.alg2FullTrajectory gradW gradU η ηHat S init πLow πHats (T + 1)
      (0 : Fin (T + 1)).castSucc = init
    rw [alg2FullTrajectory_castSucc]; exact ih

end MinimaxProblem

end Papers.arxiv_2410_22297
