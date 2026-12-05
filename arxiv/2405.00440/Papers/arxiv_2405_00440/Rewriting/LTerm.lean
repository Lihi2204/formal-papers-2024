module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fairouz Kamareddine, Joe Wells,
   "Intersection Types via Finite-Set Declarations", arXiv:2405.00440 (v1),
   https://arxiv.org/abs/2405.00440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00440.Substitution.LTerm
public import PaperLib.Logic.ProofTheory.Rewriting

import Mathlib.Data.Nat.Notation

/-!
# $\beta$-Rewriting and Confluence on Pure $\lambda$-Terms (`LTerm`)

This module defines the compatible one-step $\underline{\beta}$-reduction relation
`LTerm.BetaStep` ($\to_{\underline{\beta}}$), multi-step reduction
$\rrightarrow_{\underline{\beta}}$, and conversion $=_{\underline{\beta}}$ on `LTerm`, together
with Takahashi parallel reduction `LParStep`, complete development diamond, and confluence
(`confluent_betaStep`).

## Main declarations

- `Papers.arxiv_2405_00440.LTerm.BetaStep`: compatible $\underline{\beta}$-reduction on `LTerm`.
- `Papers.arxiv_2405_00440.LTerm.MultiBeta`, `Papers.arxiv_2405_00440.LTerm.BetaConv`:
  reflexive-transitive and equivalence closures of `BetaStep`.
- `Papers.arxiv_2405_00440.LTerm.LParStep`, `Papers.arxiv_2405_00440.LTerm.diamond_lParStep`:
  parallel $\underline{\beta}$-reduction and its diamond property.
- `Papers.arxiv_2405_00440.LTerm.confluent_betaStep`: confluence (`Relation.IsConfluent BetaStep`)
  for $\to_{\underline{\beta}}$ on `LTerm`.

## Source correspondence

Corresponds to `main.tex` (`\label{def:rewriting}`,
`\label{thm:confluence}` for $\underline{\beta}$ on $\mathrm{LTerm}$).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

namespace LTerm

private lemma exists_fresh_in_finset (s : Finset ℕ) : ∃ z : ℕ, z ∉ s := by
  classical
  obtain ⟨l, hl⟩ := Quot.exists_rep s.1
  refine ⟨freshNat l, fun hm ↦ ?_⟩
  have hm' : freshNat l ∈ s.1 := hm
  have hl' : (l : Multiset ℕ) = s.1 := hl
  rw [← hl', Multiset.mem_coe] at hm'
  exact freshNat_not_mem l hm'

lemma subst_swapVar_fresh {x z : ℕ} (M N : LTerm) (hz : z ∉ M.freeVars) :
    (swapVar x z M).subst z N = M.subst x N := by
  induction M using recOn_fresh (insert x (insert z N.freeVars)) with
  | hvar v =>
    by_cases hvx : v = x
    · subst hvx
      rw [swapVar_var, Equiv.swap_apply_left, subst_var_self, subst_var_self]
    · have hvz : v ≠ z := fun h ↦ hz (by simp [h])
      rw [swapVar_var, Equiv.swap_apply_of_ne_of_ne hvx hvz, subst_var_ne hvz, subst_var_ne hvx]
  | happ A B ihA ihB =>
    have hzA : z ∉ A.freeVars := fun h ↦ hz (by simp [h])
    have hzB : z ∉ B.freeVars := fun h ↦ hz (by simp [h])
    simp [ihA hzA, ihB hzB]
  | hlam y B hy ihB =>
    have hyx : y ≠ x := fun h ↦ hy (by simp [h])
    have hyz : y ≠ z := fun h ↦ hy (by simp [h])
    have hyN : y ∉ N.freeVars := fun h ↦ hy (by simp [h])
    have hzB : z ∉ B.freeVars := fun h ↦ hz (by simp [freeVars_lam, h, hyz.symm])
    rw [swapVar_lam, Equiv.swap_apply_of_ne_of_ne hyx hyz,
      subst_lam hyz hyN, subst_lam hyx hyN, ihB hzB]

private lemma lAlphaEq_size_eq {M N : RawLTerm} (h : LAlphaEq M N) : M.size = N.size := by
  induction h with
  | var _ => rfl
  | app _ _ ihM ihN => simp [ihM, ihN]
  | lam L _ ih =>
    obtain ⟨z, hz⟩ := exists_fresh_nat L
    have hs := ih z hz
    simp only [RawLTerm.size_lam, RawLTerm.size_swapVar] at hs ⊢
    omega

/-- Structural size of an $\alpha$-equivalence class of `LTerm`. -/
def size : LTerm → ℕ :=
  Quotient.lift RawLTerm.size fun _ _ h ↦ lAlphaEq_size_eq h

@[simp]
lemma size_var (x : ℕ) : (var x).size = 1 := by
  dsimp only [size]
  rw [var_mk, Quotient.lift_mk, RawLTerm.size_var]

@[simp]
lemma size_lam (x : ℕ) (M : LTerm) : (lam x M).size = 1 + M.size := by
  induction M using Quotient.inductionOn with
  | h r =>
    dsimp only [size]
    rw [lam_mk, Quotient.lift_mk, Quotient.lift_mk, RawLTerm.size_lam]

@[simp]
lemma size_app (M N : LTerm) : (app M N).size = 1 + M.size + N.size := by
  induction M using Quotient.inductionOn with | h rM =>
  induction N using Quotient.inductionOn with | h rN =>
    dsimp only [size]
    rw [app_mk, Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk, RawLTerm.size_app]

@[simp]
lemma size_perm (π : Equiv.Perm ℕ) (M : LTerm) : (M.perm π).size = M.size := by
  induction M using Quotient.inductionOn with
  | h r =>
    dsimp only [size]
    rw [perm_mk, Quotient.lift_mk, Quotient.lift_mk, RawLTerm.size_perm]

@[simp]
lemma size_swapVar (u v : ℕ) (M : LTerm) : (swapVar u v M).size = M.size := by
  rw [swapVar_def]
  exact size_perm _ M

/-- Compatible one-step $\underline{\beta}$-reduction $\dot{M} \to_{\underline{\beta}} \dot{N}$
on pure type-free $\lambda$-terms (`LTerm`). -/
inductive BetaStep : LTerm → LTerm → Prop
  /-- Root $\underline{\beta}$-contraction
  $(\lambda x.\,\dot{M})\,\dot{N} \to \dot{M}[x := \dot{N}]$. -/
  | beta (x : ℕ) (M N : LTerm) : BetaStep (app (lam x M) N) (M.subst x N)
  /-- Left application congruence. -/
  | appL {M M' : LTerm} (N : LTerm) : BetaStep M M' → BetaStep (app M N) (app M' N)
  /-- Right application congruence. -/
  | appR (M : LTerm) {N N' : LTerm} : BetaStep N N' → BetaStep (app M N) (app M N')
  /-- Lambda abstraction congruence. -/
  | lam (x : ℕ) {M M' : LTerm} : BetaStep M M' → BetaStep (lam x M) (lam x M')

/-- Multi-step $\underline{\beta}$-reduction $\dot{M} \rrightarrow_{\underline{\beta}} \dot{N}$. -/
abbrev MultiBeta : LTerm → LTerm → Prop := Relation.ReflTransGen BetaStep

/-- $\underline{\beta}$-conversion $\dot{M} =_{\underline{\beta}} \dot{N}$. -/
abbrev BetaConv : LTerm → LTerm → Prop := Relation.EqvGen BetaStep

lemma multiBeta_appL {M M' : LTerm} (N : LTerm) (h : MultiBeta M M') :
    MultiBeta (app M N) (app M' N) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.appL N hstep)

lemma multiBeta_appR (M : LTerm) {N N' : LTerm} (h : MultiBeta N N') :
    MultiBeta (app M N) (app M N') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.appR M hstep)

lemma multiBeta_app {M M' N N' : LTerm} (hM : MultiBeta M M') (hN : MultiBeta N N') :
    MultiBeta (app M N) (app M' N') :=
  (multiBeta_appL N hM).trans (multiBeta_appR M' hN)

lemma multiBeta_lam (x : ℕ) {M M' : LTerm} (h : MultiBeta M M') :
    MultiBeta (lam x M) (lam x M') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.lam x hstep)

lemma betaStep_perm (π : Equiv.Perm ℕ) {M N : LTerm} (h : BetaStep M N) :
    BetaStep (M.perm π) (N.perm π) := by
  induction h with
  | beta x M N =>
    simp only [perm_app, perm_lam, perm_subst]
    exact .beta (π x) (M.perm π) (N.perm π)
  | appL N _ ih => simpa using BetaStep.appL (N.perm π) ih
  | appR M _ ih => simpa using BetaStep.appR (M.perm π) ih
  | lam x _ ih => simpa using BetaStep.lam (π x) ih

lemma betaStep_swapVar (u v : ℕ) {M N : LTerm} (h : BetaStep M N) :
    BetaStep (swapVar u v M) (swapVar u v N) := by
  rw [swapVar_def, swapVar_def]
  exact betaStep_perm (Equiv.swap u v) h

/-- Parallel $\underline{\beta}$-reduction on `LTerm` for Takahashi's confluence proof. -/
inductive LParStep : LTerm → LTerm → Prop
  /-- Reflexive variable step. -/
  | var (x : ℕ) : LParStep (var x) (var x)
  /-- Parallel application step. -/
  | app {M M' N N' : LTerm} : LParStep M M' → LParStep N N' → LParStep (app M N) (app M' N')
  /-- Parallel lambda abstraction step. -/
  | lam (x : ℕ) {M M' : LTerm} : LParStep M M' → LParStep (lam x M) (lam x M')
  /-- Parallel $\underline{\beta}$-contraction inside redex subterms. -/
  | beta (x : ℕ) {M M' N N' : LTerm} :
      LParStep M M' → LParStep N N' → LParStep (app (lam x M) N) (M'.subst x N')

@[simp]
lemma lParStep_refl (M : LTerm) : LParStep M M := by
  induction M using LTerm.recOn with
  | hvar x => exact .var x
  | hlam x M ih => exact .lam x ih
  | happ M N ihM ihN => exact .app ihM ihN

lemma lParStep_of_betaStep {M N : LTerm} (h : BetaStep M N) : LParStep M N := by
  induction h with
  | beta x M N => exact .beta x (lParStep_refl M) (lParStep_refl N)
  | appL N _ ih => exact .app ih (lParStep_refl N)
  | appR M _ ih => exact .app (lParStep_refl M) ih
  | lam x _ ih => exact .lam x ih

lemma lParStep_to_multiBeta {M N : LTerm} (h : LParStep M N) : MultiBeta M N := by
  induction h with
  | var _ => exact .refl
  | app _ _ ihM ihN => exact multiBeta_app ihM ihN
  | lam x _ ih => exact multiBeta_lam x ih
  | @beta x M M' N N' _ _ ihM ihN =>
    exact (multiBeta_app (multiBeta_lam x ihM) ihN).tail (.beta x M' N')

lemma lParStep_perm (π : Equiv.Perm ℕ) {M N : LTerm} (h : LParStep M N) :
    LParStep (M.perm π) (N.perm π) := by
  induction h with
  | var x => simp
  | app _ _ ihM ihN => simp only [perm_app]; exact .app ihM ihN
  | lam x _ ih => simp only [perm_lam]; exact .lam (π x) ih
  | beta x _ _ ihM ihN =>
    simp only [perm_app, perm_lam, perm_subst]
    exact .beta (π x) ihM ihN

lemma lParStep_swapVar (u v : ℕ) {M N : LTerm} (h : LParStep M N) :
    LParStep (swapVar u v M) (swapVar u v N) := by
  rw [swapVar_def, swapVar_def]
  exact lParStep_perm (Equiv.swap u v) h

private lemma lParStep_subst_aux : ∀ n : ℕ, ∀ M M' : LTerm, M.size ≤ n →
    ∀ (x : ℕ) {N N' : LTerm}, LParStep M M' → LParStep N N' →
    LParStep (M.subst x N) (M'.subst x N') := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M M' hsz x N N' hM hN
    cases hM with
    | var v =>
      rw [subst_var, subst_var]
      split_ifs with h
      · exact hN
      · exact .var v
    | @app A A' B B' hA hB =>
      simp only [size_app] at hsz
      rw [subst_app, subst_app]
      exact .app (ih A.size (by omega) A A' (Nat.le_refl _) x hA hN)
        (ih B.size (by omega) B B' (Nat.le_refl _) x hB hN)
    | @lam y A A' hA =>
      simp only [size_lam] at hsz
      obtain ⟨z, hz⟩ := exists_fresh_in_finset
        ({x, y} ∪ A.freeVars ∪ A'.freeVars ∪ N.freeVars ∪ N'.freeVars)
      have hzx : z ≠ x := fun h ↦ hz (by simp [h])
      have hzA : z ∉ A.freeVars := fun h ↦ hz (by simp [h])
      have hzA' : z ∉ A'.freeVars := fun h ↦ hz (by simp [h])
      have hzN : z ∉ N.freeVars := fun h ↦ hz (by simp [h])
      have hzN' : z ∉ N'.freeVars := fun h ↦ hz (by simp [h])
      rw [lam_alpha y z A (Or.inr hzA), lam_alpha y z A' (Or.inr hzA'),
        subst_lam hzx hzN, subst_lam hzx hzN']
      refine .lam z (ih (swapVar y z A).size (by simp; omega) _ _ (Nat.le_refl _) x
        (lParStep_swapVar y z hA) hN)
    | @beta y A A' B B' hA hB =>
      simp only [size_app, size_lam] at hsz
      obtain ⟨z, hz⟩ := exists_fresh_in_finset
        ({x, y} ∪ A.freeVars ∪ A'.freeVars ∪ N.freeVars ∪ N'.freeVars)
      have hzx : z ≠ x := fun h ↦ hz (by simp [h])
      have hzA : z ∉ A.freeVars := fun h ↦ hz (by simp [h])
      have hzA' : z ∉ A'.freeVars := fun h ↦ hz (by simp [h])
      have hzN : z ∉ N.freeVars := fun h ↦ hz (by simp [h])
      have hzN' : z ∉ N'.freeVars := fun h ↦ hz (by simp [h])
      rw [subst_app, lam_alpha y z A (Or.inr hzA), subst_lam hzx hzN,
        ← subst_swapVar_fresh A' B' hzA', subst_comm (swapVar y z A') B' N' hzx hzN']
      have h1 := ih (swapVar y z A).size (by simp; omega) _ _ (Nat.le_refl _) x
        (lParStep_swapVar y z hA) hN
      have h2 := ih B.size (by omega) B B' (Nat.le_refl _) x hB hN
      exact .beta z h1 h2

lemma lParStep_subst {M M' N N' : LTerm} (x : ℕ) (hM : LParStep M M') (hN : LParStep N N') :
    LParStep (M.subst x N) (M'.subst x N') :=
  lParStep_subst_aux M.size M M' (Nat.le_refl _) x hM hN

private lemma betaStep_subst_left_aux : ∀ n : ℕ, ∀ M M' : LTerm, M.size ≤ n →
    ∀ (x : ℕ) (N : LTerm), BetaStep M M' → BetaStep (M.subst x N) (M'.subst x N) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M M' hsz x N h
    cases h with
    | beta y A B =>
      obtain ⟨z, hz⟩ := exists_fresh_in_finset ({x, y} ∪ A.freeVars ∪ N.freeVars)
      have hzx : z ≠ x := fun hm ↦ hz (by simp [hm])
      have hzA : z ∉ A.freeVars := fun hm ↦ hz (by simp [hm])
      have hzN : z ∉ N.freeVars := fun hm ↦ hz (by simp [hm])
      rw [lam_alpha y z A (Or.inr hzA), subst_app, subst_lam hzx hzN,
        ← subst_swapVar_fresh A B hzA, subst_comm (swapVar y z A) B N hzx hzN]
      exact .beta z ((swapVar y z A).subst x N) (B.subst x N)
    | @appL A A' B hA =>
      simp only [size_app] at hsz
      rw [subst_app, subst_app]
      exact .appL (B.subst x N) (ih A.size (by omega) A A' (Nat.le_refl _) x N hA)
    | @appR A B B' hB =>
      simp only [size_app] at hsz
      rw [subst_app, subst_app]
      exact .appR (A.subst x N) (ih B.size (by omega) B B' (Nat.le_refl _) x N hB)
    | @lam y A A' hA =>
      simp only [size_lam] at hsz
      obtain ⟨z, hz⟩ := exists_fresh_in_finset ({x, y} ∪ A.freeVars ∪ A'.freeVars ∪ N.freeVars)
      have hzx : z ≠ x := fun hm ↦ hz (by simp [hm])
      have hzA : z ∉ A.freeVars := fun hm ↦ hz (by simp [hm])
      have hzA' : z ∉ A'.freeVars := fun hm ↦ hz (by simp [hm])
      have hzN : z ∉ N.freeVars := fun hm ↦ hz (by simp [hm])
      rw [lam_alpha y z A (Or.inr hzA), lam_alpha y z A' (Or.inr hzA'),
        subst_lam hzx hzN, subst_lam hzx hzN]
      exact .lam z (ih (swapVar y z A).size (by simp; omega) _ _ (Nat.le_refl _) x N
        (betaStep_swapVar y z hA))

lemma betaStep_subst_left {M M' : LTerm} (x : ℕ) (N : LTerm) (h : BetaStep M M') :
    BetaStep (M.subst x N) (M'.subst x N) :=
  betaStep_subst_left_aux M.size M M' (Nat.le_refl _) x N h

lemma multiBeta_subst_right (M : LTerm) (x : ℕ) {N N' : LTerm} (h : MultiBeta N N') :
    MultiBeta (M.subst x N) (M.subst x N') := by
  induction M using recOn_fresh (insert x (N.freeVars ∪ N'.freeVars)) with
  | hvar v =>
    rw [subst_var, subst_var]
    split_ifs
    · exact h
    · exact .refl
  | happ A B ihA ihB =>
    rw [subst_app, subst_app]
    exact multiBeta_app ihA ihB
  | hlam y B hy ihB =>
    have hyx : y ≠ x := fun hm ↦ hy (by simp [hm])
    have hyN : y ∉ N.freeVars := fun hm ↦ hy (by simp [hm])
    have hyN' : y ∉ N'.freeVars := fun hm ↦ hy (by simp [hm])
    rw [subst_lam hyx hyN, subst_lam hyx hyN']
    exact multiBeta_lam y ihB

lemma multiBeta_subst {M M' N N' : LTerm} (x : ℕ) (hM : MultiBeta M M') (hN : MultiBeta N N') :
    MultiBeta (M.subst x N) (M'.subst x N') := by
  have h1 : MultiBeta (M.subst x N) (M'.subst x N) := by
    induction hM with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (betaStep_subst_left x N hstep)
  exact h1.trans (multiBeta_subst_right M' x hN)

private lemma lParStep_var_inv {x : ℕ} {N : LTerm} (h : LParStep (var x) N) : N = var x := by
  have aux : ∀ M N : LTerm, LParStep M N → M = var x → N = var x := by
    intro M N h hM
    cases h with
    | var _ => exact hM
    | app _ _ => exact absurd hM (var_ne_app _ _ _).symm
    | lam _ _ => exact absurd hM (var_ne_lam _ _ _).symm
    | beta _ _ _ => exact absurd hM (var_ne_app _ _ _).symm
  exact aux (var x) N h rfl

private lemma lParStep_lam_inv {x : ℕ} {A N : LTerm} (h : LParStep (lam x A) N) :
    ∃ x₀ A₀ A₀', lam x A = lam x₀ A₀ ∧ N = lam x₀ A₀' ∧ LParStep A₀ A₀' := by
  have aux : ∀ M N : LTerm, LParStep M N → M = lam x A →
      ∃ x₀ A₀ A₀', lam x A = lam x₀ A₀ ∧ N = lam x₀ A₀' ∧ LParStep A₀ A₀' := by
    intro M N h hM
    cases h with
    | var _ => exact absurd hM (var_ne_lam _ _ _)
    | app _ _ => exact absurd hM (lam_ne_app _ _ _ _).symm
    | @lam x₀ A₀ A₀' hA => exact ⟨x₀, A₀, A₀', hM.symm, rfl, hA⟩
    | beta _ _ _ => exact absurd hM (lam_ne_app _ _ _ _).symm
  exact aux (lam x A) N h rfl

private lemma lParStep_app_inv {A B N : LTerm} (h : LParStep (app A B) N) :
    (∃ A' B', N = app A' B' ∧ LParStep A A' ∧ LParStep B B') ∨
    (∃ x C C' B', A = lam x C ∧ N = C'.subst x B' ∧ LParStep C C' ∧ LParStep B B') := by
  generalize hM : app A B = M at h
  cases h with
  | var _ => exact absurd hM.symm (var_ne_app _ _ _)
  | lam _ _ => exact absurd hM.symm (lam_ne_app _ _ _ _)
  | app hA hB =>
    obtain ⟨rfl, rfl⟩ := app_inj.mp hM
    exact Or.inl ⟨_, _, rfl, hA, hB⟩
  | beta x hC hB =>
    obtain ⟨hAeq, rfl⟩ := app_inj.mp hM
    exact Or.inr ⟨x, _, _, _, hAeq, rfl, hC, hB⟩

private lemma exists_complete_dev_lParStep : ∀ n : ℕ, ∀ M : LTerm, M.size ≤ n →
    ∃ Mstar : LTerm, ∀ N : LTerm, LParStep M N → LParStep N Mstar := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M hsz
    induction M using LTerm.recOn with
    | hvar x =>
      refine ⟨var x, fun N h ↦ ?_⟩
      rw [lParStep_var_inv h]
      exact .var x
    | hlam x A _ =>
      simp only [size_lam] at hsz
      obtain ⟨Astar, hAstar⟩ := ih A.size (by omega) A (Nat.le_refl _)
      refine ⟨lam x Astar, fun N h ↦ ?_⟩
      obtain ⟨x₀, A₀, N₀, heq, rfl, hstep⟩ := lParStep_lam_inv h
      obtain ⟨z, hz⟩ := exists_fresh_in_finset
        ({x, x₀} ∪ A.freeVars ∪ A₀.freeVars ∪ N₀.freeVars ∪ Astar.freeVars)
      have hzA : z ∉ A.freeVars := fun hm ↦ hz (by simp [hm])
      have hzA₀ : z ∉ A₀.freeVars := fun hm ↦ hz (by simp [hm])
      have hzN₀ : z ∉ N₀.freeVars := fun hm ↦ hz (by simp [hm])
      have hzAs : z ∉ Astar.freeVars := fun hm ↦ hz (by simp [hm])
      have hAeq : swapVar x z A = swapVar x₀ z A₀ :=
        lam_inj_of_fresh heq (Or.inr hzA) (Or.inr hzA₀)
      have hstep' : LParStep A (swapVar x z (swapVar x₀ z N₀)) := by
        have hs1 := lParStep_swapVar x₀ z hstep
        rw [← hAeq] at hs1
        simpa using lParStep_swapVar x z hs1
      have hto : LParStep (swapVar x₀ z N₀) (swapVar x z Astar) := by
        simpa using lParStep_swapVar x z (hAstar _ hstep')
      rw [lam_alpha x₀ z N₀ (Or.inr hzN₀), lam_alpha x z Astar (Or.inr hzAs)]
      exact .lam z hto
    | happ A B _ _ =>
      simp only [size_app] at hsz
      obtain ⟨Bstar, hBstar⟩ := ih B.size (by omega) B (Nat.le_refl _)
      by_cases hlam : ∃ x C : _, A = lam x C
      · rcases hlam with ⟨x, C, rfl⟩
        simp only [size_lam] at hsz
        obtain ⟨Cstar, hCstar⟩ := ih C.size (by omega) C (Nat.le_refl _)
        refine ⟨Cstar.subst x Bstar, fun N h ↦ ?_⟩
        rcases lParStep_app_inv h with
          ⟨A', B', rfl, hA, hB⟩ | ⟨x₀, C₀, C₀', B', heq, rfl, hC, hB⟩
        · obtain ⟨x₀, C₀, C₀', heq, rfl, hC⟩ := lParStep_lam_inv hA
          obtain ⟨z, hz⟩ := exists_fresh_in_finset
            ({x, x₀} ∪ C.freeVars ∪ C₀.freeVars ∪ C₀'.freeVars ∪ Cstar.freeVars)
          have hzC : z ∉ C.freeVars := fun hm ↦ hz (by simp [hm])
          have hzC₀ : z ∉ C₀.freeVars := fun hm ↦ hz (by simp [hm])
          have hzC₀' : z ∉ C₀'.freeVars := fun hm ↦ hz (by simp [hm])
          have hzCs : z ∉ Cstar.freeVars := fun hm ↦ hz (by simp [hm])
          have hCeq : swapVar x z C = swapVar x₀ z C₀ :=
            lam_inj_of_fresh heq (Or.inr hzC) (Or.inr hzC₀)
          have hC' : LParStep C (swapVar x z (swapVar x₀ z C₀')) := by
            have hs1 := lParStep_swapVar x₀ z hC
            rw [← hCeq] at hs1
            simpa using lParStep_swapVar x z hs1
          have hCto : LParStep (swapVar x₀ z C₀') (swapVar x z Cstar) := by
            simpa using lParStep_swapVar x z (hCstar _ hC')
          rw [lam_alpha x₀ z C₀' (Or.inr hzC₀'), ← subst_swapVar_fresh Cstar Bstar hzCs]
          exact .beta z hCto (hBstar B' hB)
        · obtain ⟨z, hz⟩ := exists_fresh_in_finset
            ({x, x₀} ∪ C.freeVars ∪ C₀.freeVars ∪ C₀'.freeVars ∪ Cstar.freeVars)
          have hzC : z ∉ C.freeVars := fun hm ↦ hz (by simp [hm])
          have hzC₀ : z ∉ C₀.freeVars := fun hm ↦ hz (by simp [hm])
          have hzC₀' : z ∉ C₀'.freeVars := fun hm ↦ hz (by simp [hm])
          have hzCs : z ∉ Cstar.freeVars := fun hm ↦ hz (by simp [hm])
          have hCeq : swapVar x z C = swapVar x₀ z C₀ :=
            lam_inj_of_fresh heq (Or.inr hzC) (Or.inr hzC₀)
          have hC' : LParStep C (swapVar x z (swapVar x₀ z C₀')) := by
            have hs1 := lParStep_swapVar x₀ z hC
            rw [← hCeq] at hs1
            simpa using lParStep_swapVar x z hs1
          have hCto : LParStep (swapVar x₀ z C₀') (swapVar x z Cstar) := by
            simpa using lParStep_swapVar x z (hCstar _ hC')
          rw [← subst_swapVar_fresh C₀' B' hzC₀', ← subst_swapVar_fresh Cstar Bstar hzCs]
          exact lParStep_subst z hCto (hBstar B' hB)
      · obtain ⟨Astar, hAstar⟩ := ih A.size (by omega) A (Nat.le_refl _)
        refine ⟨app Astar Bstar, fun N h ↦ ?_⟩
        rcases lParStep_app_inv h with
          ⟨A', B', rfl, hA, hB⟩ | ⟨x, C, _, _, heq, _⟩
        · exact .app (hAstar _ hA) (hBstar _ hB)
        · exact absurd ⟨x, C, heq⟩ hlam

/-- Diamond property for parallel $\underline{\beta}$-reduction on `LTerm`. -/
theorem diamond_lParStep {M N₁ N₂ : LTerm} (h₁ : LParStep M N₁) (h₂ : LParStep M N₂) :
    ∃ M' : LTerm, LParStep N₁ M' ∧ LParStep N₂ M' := by
  obtain ⟨Mstar, hMstar⟩ := exists_complete_dev_lParStep M.size M (Nat.le_refl _)
  exact ⟨Mstar, hMstar N₁ h₁, hMstar N₂ h₂⟩

/-- Confluence (Church–Rosser) for $\to_{\underline{\beta}}$ on `LTerm`. -/
theorem confluent_betaStep : Relation.IsConfluent BetaStep := by
  have hParConf : Relation.IsConfluent LParStep := by
    refine Relation.strip_lemma ?_
    intro a b c hab hac
    induction hac using Relation.ReflTransGen.head_induction_on generalizing b with
    | refl => exact ⟨b, .refl, .single hab⟩
    | head haa₁ _ ih =>
      obtain ⟨d, hbd, ha₁d⟩ := diamond_lParStep hab haa₁
      obtain ⟨e, hde, hce⟩ := ih d ha₁d
      exact ⟨e, Relation.ReflTransGen.head hbd hde, hce⟩
  intro M N₁ N₂ h₁ h₂
  have h₁' : Relation.ReflTransGen LParStep M N₁ :=
    Relation.ReflTransGen.mono (fun _ _ h ↦ lParStep_of_betaStep h) _ _ h₁
  have h₂' : Relation.ReflTransGen LParStep M N₂ :=
    Relation.ReflTransGen.mono (fun _ _ h ↦ lParStep_of_betaStep h) _ _ h₂
  obtain ⟨K, hK₁, hK₂⟩ := hParConf M N₁ N₂ h₁' h₂'
  have toMB : ∀ {A B : LTerm}, Relation.ReflTransGen LParStep A B → MultiBeta A B := by
    intro A B h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.trans (lParStep_to_multiBeta hstep)
  exact ⟨K, toMB hK₁, toMB hK₂⟩

end LTerm

end

end Papers.arxiv_2405_00440
