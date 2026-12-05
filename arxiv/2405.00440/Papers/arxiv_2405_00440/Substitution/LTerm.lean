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

public import Papers.arxiv_2405_00440.Syntax.LTerm

import Mathlib.Data.Nat.Notation

/-!
# Capture-Avoiding Substitution on Pure $\lambda$-Terms (`LTerm.subst`)

This module defines capture-avoiding substitution $M[x := N]$ on `LTerm`, together with
permutation equivariance, free-variable behavior, non-free/identity simplifications, and
Barendregt's substitution commutation lemma.

## Main declarations

- `Papers.arxiv_2405_00440.LTerm.subst`: capture-avoiding substitution `M.subst x N`
  representing $M[x := N]$.
- `Papers.arxiv_2405_00440.LTerm.subst_var_self`, `Papers.arxiv_2405_00440.LTerm.subst_var_ne`,
  `Papers.arxiv_2405_00440.LTerm.subst_app`, `Papers.arxiv_2405_00440.LTerm.subst_lam`,
  `Papers.arxiv_2405_00440.LTerm.subst_lam_self`: defining equations on `LTerm`.
- `Papers.arxiv_2405_00440.LTerm.perm_subst`, `Papers.arxiv_2405_00440.LTerm.swapVar_subst`,
  `Papers.arxiv_2405_00440.LTerm.subst_comm`,
  `Papers.arxiv_2405_00440.LTerm.freeVars_subst_subset`: algebraic substitution laws.

## Source correspondence

Corresponds to `main.tex`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

namespace LTerm

private def rawSubst (x : ℕ) (N : RawLTerm) : RawLTerm → RawLTerm
  | .var y => if y = x then N else .var y
  | .app A B => .app (rawSubst x N A) (rawSubst x N B)
  | .lam y A =>
    let z := freshNat (y :: x :: A.freeVars ++ N.freeVars)
    .lam z (rawSubst x N (RawLTerm.swapVar y z A))
termination_by M => M.size
decreasing_by
  all_goals simp only [RawLTerm.size_app, RawLTerm.size_lam, RawLTerm.size_swapVar]; omega

private lemma rawSubst_var (x : ℕ) (N : RawLTerm) (y : ℕ) :
    rawSubst x N (.var y) = if y = x then N else .var y := by rw [rawSubst]

private lemma rawSubst_app (x : ℕ) (N A B : RawLTerm) :
    rawSubst x N (.app A B) = .app (rawSubst x N A) (rawSubst x N B) := by rw [rawSubst]

private lemma rawSubst_lam (x : ℕ) (N : RawLTerm) (y : ℕ) (A : RawLTerm) :
    rawSubst x N (.lam y A) =
      let z := freshNat (y :: x :: A.freeVars ++ N.freeVars)
      .lam z (rawSubst x N (RawLTerm.swapVar y z A)) := by rw [rawSubst]

private lemma swapVar_eq_self_of_notMem {a b : ℕ} {M : RawLTerm}
    (ha : a ∉ M.freeVars) (hb : b ∉ M.freeVars) :
    LAlphaEq (RawLTerm.swapVar a b M) M := by
  rw [RawLTerm.swapVar_def]
  conv_rhs => rw [← RawLTerm.perm_one M]
  refine LAlphaEq.perm_of_eqOn_freeVars fun u hu ↦ ?_
  have hua : u ≠ a := fun h ↦ ha (h ▸ hu)
  have hub : u ≠ b := fun h ↦ hb (h ▸ hu)
  simpa using Equiv.swap_apply_of_ne_of_ne hua hub

private lemma swapVar_swapVar_fresh_raw (y : ℕ) {z w : ℕ} {A : RawLTerm}
    (hz : z ∉ A.freeVars) (hw : w ∉ A.freeVars) :
    LAlphaEq (RawLTerm.swapVar z w (RawLTerm.swapVar y z A)) (RawLTerm.swapVar y w A) := by
  simp only [RawLTerm.swapVar_def, ← RawLTerm.perm_mul]
  refine LAlphaEq.perm_of_eqOn_freeVars fun u hu ↦ ?_
  have huz : u ≠ z := fun h ↦ hz (h ▸ hu)
  have huw : u ≠ w := fun h ↦ hw (h ▸ hu)
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  by_cases huy : u = y
  · subst huy; simp
  · simp [huy, huz, huw]

private theorem rawSubst_perm_and_congr (n : ℕ) :
    (∀ M : RawLTerm, M.size ≤ n → ∀ (π : Equiv.Perm ℕ) (x : ℕ) (N : RawLTerm),
      LAlphaEq ((rawSubst x N M).perm π) (rawSubst (π x) (N.perm π) (M.perm π))) ∧
    (∀ M₁ M₂ : RawLTerm, max M₁.size M₂.size ≤ n → ∀ (x : ℕ) (N₁ N₂ : RawLTerm),
      LAlphaEq M₁ M₂ → LAlphaEq N₁ N₂ → LAlphaEq (rawSubst x N₁ M₁) (rawSubst x N₂ M₂)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    refine ⟨?_, ?_⟩
    · intro M hsz π x N
      cases M with
      | var v =>
        rw [rawSubst_var, RawLTerm.perm_var, rawSubst_var]
        by_cases hv : v = x
        · subst hv; simp [LAlphaEq.refl]
        · simp [hv, π.injective.ne hv, LAlphaEq.refl]
      | app A B =>
        simp only [RawLTerm.size_app] at hsz
        rw [rawSubst_app, RawLTerm.perm_app, RawLTerm.perm_app, rawSubst_app]
        exact .app ((ih A.size (by omega)).1 A (Nat.le_refl _) π x N)
          ((ih B.size (by omega)).1 B (Nat.le_refl _) π x N)
      | lam y A =>
        simp only [RawLTerm.size_lam] at hsz
        rw [rawSubst_lam, RawLTerm.perm_lam, RawLTerm.perm_lam, rawSubst_lam]
        let z₁ := freshNat (y :: x :: A.freeVars ++ N.freeVars)
        let z₂ := freshNat (π y :: π x :: (A.perm π).freeVars ++ (N.perm π).freeVars)
        have hz₁ : z₁ ∉ y :: x :: A.freeVars ++ N.freeVars := freshNat_not_mem _
        have hz₂ : z₂ ∉ π y :: π x :: (A.perm π).freeVars ++ (N.perm π).freeVars :=
          freshNat_not_mem _
        have hz₁x : z₁ ≠ x := fun h ↦ hz₁ (by simp [h])
        have hz₁A : z₁ ∉ A.freeVars := fun h ↦ hz₁ (by simp [h])
        have hz₁N : z₁ ∉ N.freeVars := fun h ↦ hz₁ (by simp [h])
        have hz₂x : z₂ ≠ π x := fun h ↦ hz₂ (by simp [h])
        have hz₂A : z₂ ∉ (A.perm π).freeVars := fun h ↦ hz₂ (by simp [h])
        have hz₂N : z₂ ∉ (N.perm π).freeVars := fun h ↦ hz₂ (by simp [h])
        refine .lam (π z₁ :: z₂ :: π x :: π y ::
            ((A.perm π).freeVars ++ (N.perm π).freeVars)) fun w hw ↦ ?_
        have hwx : w ≠ π x := fun h ↦ hw (by simp [h])
        have hwA : w ∉ (A.perm π).freeVars := fun h ↦ hw (by simp [h])
        have hwN : w ∉ (N.perm π).freeVars := fun h ↦ hw (by simp [h])
        have hpz₁x : π z₁ ≠ π x := π.injective.ne hz₁x
        have hpz₁A : π z₁ ∉ (A.perm π).freeVars := by simp [hz₁A]
        have hpz₁N : π z₁ ∉ (N.perm π).freeVars := by simp [hz₁N]
        have ih_perm1 := (ih A.size (by omega)).1 (RawLTerm.swapVar y z₁ A)
          (by simp) π x N
        have ih_permL := (ih A.size (by omega)).1 ((RawLTerm.swapVar y z₁ A).perm π)
          (by simp) (Equiv.swap (π z₁) w) (π x) (N.perm π)
        have hL1 := LAlphaEq.swapVar_congr (π z₁) w ih_perm1
        have hEx1 : Equiv.swap (π z₁) w (π x) = π x :=
          Equiv.swap_apply_of_ne_of_ne hpz₁x.symm hwx.symm
        have hL2 : LAlphaEq
            (RawLTerm.swapVar (π z₁) w
              (rawSubst (π x) (N.perm π) ((RawLTerm.swapVar y z₁ A).perm π)))
            (rawSubst (π x) (RawLTerm.swapVar (π z₁) w (N.perm π))
              (RawLTerm.swapVar (π z₁) w ((RawLTerm.swapVar y z₁ A).perm π))) := by
          simpa [RawLTerm.swapVar_def, hEx1] using ih_permL
        have hN1 := swapVar_eq_self_of_notMem hpz₁N hwN
        have hA1 : LAlphaEq (RawLTerm.swapVar (π z₁) w ((RawLTerm.swapVar y z₁ A).perm π))
            (RawLTerm.swapVar (π y) w (A.perm π)) := by
          rw [RawLTerm.perm_swapVar]
          exact swapVar_swapVar_fresh_raw (π y) hpz₁A hwA
        have hL3 := (ih A.size (by omega)).2 _ _ (by simp) (π x) _ _ hA1 hN1
        have hL := (hL1.trans hL2).trans hL3
        have ih_permR := (ih A.size (by omega)).1 (RawLTerm.swapVar (π y) z₂ (A.perm π))
          (by simp) (Equiv.swap z₂ w) (π x) (N.perm π)
        have hEx2 : Equiv.swap z₂ w (π x) = π x :=
          Equiv.swap_apply_of_ne_of_ne hz₂x.symm hwx.symm
        have hR1 : LAlphaEq
            (RawLTerm.swapVar z₂ w
              (rawSubst (π x) (N.perm π) (RawLTerm.swapVar (π y) z₂ (A.perm π))))
            (rawSubst (π x) (RawLTerm.swapVar z₂ w (N.perm π))
              (RawLTerm.swapVar z₂ w (RawLTerm.swapVar (π y) z₂ (A.perm π)))) := by
          simpa [RawLTerm.swapVar_def, hEx2] using ih_permR
        have hN2 := swapVar_eq_self_of_notMem hz₂N hwN
        have hA2 := swapVar_swapVar_fresh_raw (π y) hz₂A hwA
        have hR2 := (ih A.size (by omega)).2 _ _ (by simp) (π x) _ _ hA2 hN2
        exact hL.trans (hR1.trans hR2).symm
    · intro M₁ M₂ hsz x N₁ N₂ hM hN
      cases hM with
      | var v =>
        rw [rawSubst_var, rawSubst_var]
        by_cases hv : v = x
        · simp [hv, hN]
        · simp [hv, LAlphaEq.refl]
      | @app A₁ A₂ B₁ B₂ hA hB =>
        simp only [RawLTerm.size_app] at hsz
        rw [rawSubst_app, rawSubst_app]
        exact .app ((ih (max A₁.size A₂.size) (by omega)).2 A₁ A₂ (Nat.le_refl _) x N₁ N₂ hA hN)
          ((ih (max B₁.size B₂.size) (by omega)).2 B₁ B₂ (Nat.le_refl _) x N₁ N₂ hB hN)
      | @lam x₁ x₂ A₁ A₂ L hB =>
        simp only [RawLTerm.size_lam] at hsz
        rw [rawSubst_lam, rawSubst_lam]
        let z₁ := freshNat (x₁ :: x :: A₁.freeVars ++ N₁.freeVars)
        let z₂ := freshNat (x₂ :: x :: A₂.freeVars ++ N₂.freeVars)
        have hz₁ : z₁ ∉ x₁ :: x :: A₁.freeVars ++ N₁.freeVars := freshNat_not_mem _
        have hz₂ : z₂ ∉ x₂ :: x :: A₂.freeVars ++ N₂.freeVars := freshNat_not_mem _
        have hz₁x : z₁ ≠ x := fun h ↦ hz₁ (by simp [h])
        have hz₁A : z₁ ∉ A₁.freeVars := fun h ↦ hz₁ (by simp [h])
        have hz₁N : z₁ ∉ N₁.freeVars := fun h ↦ hz₁ (by simp [h])
        have hz₂x : z₂ ≠ x := fun h ↦ hz₂ (by simp [h])
        have hz₂A : z₂ ∉ A₂.freeVars := fun h ↦ hz₂ (by simp [h])
        have hz₂N : z₂ ∉ N₂.freeVars := fun h ↦ hz₂ (by simp [h])
        refine .lam (z₁ :: z₂ :: x :: L ++ A₁.freeVars ++ A₂.freeVars ++
            N₁.freeVars ++ N₂.freeVars) fun w hw ↦ ?_
        have hwx : w ≠ x := fun h ↦ hw (by simp [h])
        have hwL : w ∉ L := fun h ↦ hw (by simp [h])
        have hwA₁ : w ∉ A₁.freeVars := fun h ↦ hw (by simp [h])
        have hwA₂ : w ∉ A₂.freeVars := fun h ↦ hw (by simp [h])
        have hwN₁ : w ∉ N₁.freeVars := fun h ↦ hw (by simp [h])
        have hwN₂ : w ∉ N₂.freeVars := fun h ↦ hw (by simp [h])
        have ih_permL := (ih A₁.size (by omega)).1 (RawLTerm.swapVar x₁ z₁ A₁)
          (by simp) (Equiv.swap z₁ w) x N₁
        have hEx1 : Equiv.swap z₁ w x = x := Equiv.swap_apply_of_ne_of_ne hz₁x.symm hwx.symm
        have hL1 : LAlphaEq (RawLTerm.swapVar z₁ w (rawSubst x N₁ (RawLTerm.swapVar x₁ z₁ A₁)))
            (rawSubst x (RawLTerm.swapVar z₁ w N₁)
              (RawLTerm.swapVar z₁ w (RawLTerm.swapVar x₁ z₁ A₁))) := by
          simpa [RawLTerm.swapVar_def, hEx1] using ih_permL
        have hN₁ := swapVar_eq_self_of_notMem hz₁N hwN₁
        have hA₁ := swapVar_swapVar_fresh_raw x₁ hz₁A hwA₁
        have hL2 := (ih A₁.size (by omega)).2 _ _ (by simp) x _ _ hA₁ hN₁
        have ih_permR := (ih A₂.size (by omega)).1 (RawLTerm.swapVar x₂ z₂ A₂)
          (by simp) (Equiv.swap z₂ w) x N₂
        have hEx2 : Equiv.swap z₂ w x = x := Equiv.swap_apply_of_ne_of_ne hz₂x.symm hwx.symm
        have hR1 : LAlphaEq (RawLTerm.swapVar z₂ w (rawSubst x N₂ (RawLTerm.swapVar x₂ z₂ A₂)))
            (rawSubst x (RawLTerm.swapVar z₂ w N₂)
              (RawLTerm.swapVar z₂ w (RawLTerm.swapVar x₂ z₂ A₂))) := by
          simpa [RawLTerm.swapVar_def, hEx2] using ih_permR
        have hN₂ := swapVar_eq_self_of_notMem hz₂N hwN₂
        have hA₂ := swapVar_swapVar_fresh_raw x₂ hz₂A hwA₂
        have hR2 := (ih A₂.size (by omega)).2 _ _ (by simp) x _ _ hA₂ hN₂
        have hMid := (ih (max A₁.size A₂.size) (by omega)).2
          (RawLTerm.swapVar x₁ w A₁) (RawLTerm.swapVar x₂ w A₂) (by simp) x N₁ N₂ (hB w hwL) hN
        exact ((hL1.trans hL2).trans hMid).trans (hR1.trans hR2).symm

/-- Capture-avoiding substitution $M[x := N]$ on `LTerm`. -/
def subst (M : LTerm) (x : ℕ) (N : LTerm) : LTerm :=
  Quotient.lift₂ (fun rM rN ↦ Quotient.mk LAlphaEq.setoid (rawSubst x rN rM))
    (fun rM₁ rN₁ rM₂ rN₂ hM hN ↦ Quotient.sound
      ((rawSubst_perm_and_congr (max rM₁.size rM₂.size)).2 rM₁ rM₂ (Nat.le_refl _)
        x rN₁ rN₂ hM hN))
    M N

@[simp]
lemma subst_var_self (x : ℕ) (N : LTerm) : (var x).subst x N = N := by
  induction N using Quotient.inductionOn with
  | h rN =>
    dsimp only [subst]
    rw [var_mk, Quotient.lift₂_mk, rawSubst_var]
    simp

@[simp]
lemma subst_var_ne {y x : ℕ} (hyx : y ≠ x) (N : LTerm) : (var y).subst x N = var y := by
  induction N using Quotient.inductionOn with
  | h rN =>
    dsimp only [subst]
    rw [var_mk, Quotient.lift₂_mk, rawSubst_var]
    simp [hyx]

lemma subst_var (y x : ℕ) (N : LTerm) :
    (var y).subst x N = if y = x then N else var y := by
  by_cases h : y = x
  · subst h; simp
  · simp [h]

@[simp]
lemma subst_app (A B : LTerm) (x : ℕ) (N : LTerm) :
    (app A B).subst x N = app (A.subst x N) (B.subst x N) := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
  induction N using Quotient.inductionOn with | h rN =>
    dsimp only [subst]
    rw [app_mk, Quotient.lift₂_mk, Quotient.lift₂_mk, Quotient.lift₂_mk,
      rawSubst_app, app_mk]

/-- Permutation equivariance of `LTerm.subst`. -/
theorem perm_subst (π : Equiv.Perm ℕ) (M : LTerm) (x : ℕ) (N : LTerm) :
    (M.subst x N).perm π = (M.perm π).subst (π x) (N.perm π) := by
  induction M using Quotient.inductionOn with | h rM =>
  induction N using Quotient.inductionOn with | h rN =>
    dsimp only [subst]
    rw [Quotient.lift₂_mk, perm_mk, perm_mk, perm_mk, Quotient.lift₂_mk]
    exact Quotient.sound ((rawSubst_perm_and_congr rM.size).1 rM (Nat.le_refl _) π x rN)

/-- Swapping equivariance of `LTerm.subst`. -/
lemma swapVar_subst (u v : ℕ) (M : LTerm) (x : ℕ) (N : LTerm) :
    swapVar u v (M.subst x N) =
      (swapVar u v M).subst (Equiv.swap u v x) (swapVar u v N) := by
  rw [swapVar_def, swapVar_def, swapVar_def, perm_subst]

@[simp]
lemma subst_lam {y x : ℕ} {M N : LTerm} (hyx : y ≠ x) (hyN : y ∉ N.freeVars) :
    (lam y M).subst x N = lam y (M.subst x N) := by
  induction M using Quotient.inductionOn with | h rM =>
  induction N using Quotient.inductionOn with | h rN =>
    dsimp only [subst]
    rw [lam_mk, Quotient.lift₂_mk, Quotient.lift₂_mk, lam_mk, rawSubst_lam]
    let z := freshNat (y :: x :: rM.freeVars ++ rN.freeVars)
    have hz : z ∉ y :: x :: rM.freeVars ++ rN.freeVars := freshNat_not_mem _
    have hzx : z ≠ x := fun h ↦ hz (by simp [h])
    have hzM : z ∉ rM.freeVars := fun h ↦ hz (by simp [h])
    have hzN : z ∉ rN.freeVars := fun h ↦ hz (by simp [h])
    apply Quotient.sound
    refine .lam (z :: y :: x :: rM.freeVars ++ rN.freeVars) fun w hw ↦ ?_
    have hwx : w ≠ x := fun h ↦ hw (by simp [h])
    have hwM : w ∉ rM.freeVars := fun h ↦ hw (by simp [h])
    have hwN : w ∉ rN.freeVars := fun h ↦ hw (by simp [h])
    have hyN' : y ∉ rN.freeVars :=
      fun hmem ↦ hyN ((mem_freeVars_mk rN y).mpr hmem)
    have h1 := (rawSubst_perm_and_congr rM.size).1 (RawLTerm.swapVar y z rM)
      (by simp) (Equiv.swap z w) x rN
    have hEx1 : Equiv.swap z w x = x := Equiv.swap_apply_of_ne_of_ne hzx.symm hwx.symm
    have hN1 := swapVar_eq_self_of_notMem hzN hwN
    have hA1 := swapVar_swapVar_fresh_raw y hzM hwM
    have hL : LAlphaEq (RawLTerm.swapVar z w (rawSubst x rN (RawLTerm.swapVar y z rM)))
        (rawSubst x rN (RawLTerm.swapVar y w rM)) := by
      have h1' : LAlphaEq (RawLTerm.swapVar z w (rawSubst x rN (RawLTerm.swapVar y z rM)))
          (rawSubst x (RawLTerm.swapVar z w rN)
            (RawLTerm.swapVar z w (RawLTerm.swapVar y z rM))) := by
        simpa [RawLTerm.swapVar_def, hEx1] using h1
      exact h1'.trans ((rawSubst_perm_and_congr rM.size).2 _ _ (by simp) x _ _ hA1 hN1)
    have h2 := (rawSubst_perm_and_congr rM.size).1 rM (Nat.le_refl _) (Equiv.swap y w) x rN
    have hEx2 : Equiv.swap y w x = x := Equiv.swap_apply_of_ne_of_ne hyx.symm hwx.symm
    have hN2 := swapVar_eq_self_of_notMem hyN' hwN
    have hR : LAlphaEq (RawLTerm.swapVar y w (rawSubst x rN rM))
        (rawSubst x rN (RawLTerm.swapVar y w rM)) := by
      have h2' : LAlphaEq (RawLTerm.swapVar y w (rawSubst x rN rM))
          (rawSubst x (RawLTerm.swapVar y w rN) (RawLTerm.swapVar y w rM)) := by
        simpa [RawLTerm.swapVar_def, hEx2] using h2
      exact h2'.trans ((rawSubst_perm_and_congr rM.size).2 _ _ (by simp) x _ _
        (LAlphaEq.refl _) hN2)
    exact hL.trans hR.symm

lemma subst_lam_self (x : ℕ) (M N : LTerm) : (lam x M).subst x N = lam x M := by
  classical
  let avoid := ({x} : Finset ℕ) ∪ M.freeVars ∪ N.freeVars
  obtain ⟨l, hl⟩ := Quot.exists_rep avoid.1
  let z := freshNat l
  have hz_not : z ∉ avoid := by
    intro hmem
    have hmem' : z ∈ avoid.1 := hmem
    have hl' : (l : Multiset ℕ) = avoid.1 := hl
    rw [← hl', Multiset.mem_coe] at hmem'
    exact freshNat_not_mem l hmem'
  have hzx : z ≠ x := fun h ↦ hz_not (by simp [avoid, h])
  have hzM : z ∉ M.freeVars := fun h ↦ hz_not (by simp [avoid, h])
  have hzN : z ∉ N.freeVars := fun h ↦ hz_not (by simp [avoid, h])
  rw [lam_alpha x z M (Or.inr hzM), subst_lam hzx hzN]
  have hswap : ∀ K : LTerm, z ∉ K.freeVars → (swapVar x z K).subst x N = swapVar x z K := by
    intro K hzK
    induction K using recOn_fresh (insert x (insert z N.freeVars)) with
    | hvar v =>
      by_cases hvx : v = x
      · subst hvx
        rw [swapVar_var, Equiv.swap_apply_left, subst_var_ne hzx]
      · by_cases hvz : v = z
        · subst hvz; exfalso; apply hzK; simp
        · rw [swapVar_var, Equiv.swap_apply_of_ne_of_ne hvx hvz, subst_var_ne hvx]
    | happ A B ihA ihB =>
      have hzA : z ∉ A.freeVars := fun h ↦ hzK (by simp [h])
      have hzB : z ∉ B.freeVars := fun h ↦ hzK (by simp [h])
      simp only [swapVar_app, subst_app, ihA hzA, ihB hzB]
    | hlam w B hw ihB =>
      have hwx : w ≠ x := fun h ↦ hw (by simp [h])
      have hwz : w ≠ z := fun h ↦ hw (by simp [h])
      have hwN : w ∉ N.freeVars := fun h ↦ hw (by simp [h])
      have hzB : z ∉ B.freeVars := by
        intro h
        apply hzK
        simp [freeVars_lam, h, hwz.symm]
      rw [swapVar_lam, Equiv.swap_apply_of_ne_of_ne hwx hwz, subst_lam hwx hwN, ihB hzB]
  rw [hswap M hzM, ← lam_alpha x z M (Or.inr hzM)]

@[simp]
lemma subst_of_notMem_freeVars {M : LTerm} {x : ℕ} (hx : x ∉ M.freeVars) (N : LTerm) :
    M.subst x N = M := by
  induction M using recOn_fresh (insert x N.freeVars) with
  | hvar v =>
    have hvx : v ≠ x := fun h ↦ hx (by simp [h])
    simp [hvx]
  | happ A B ihA ihB =>
    have hxA : x ∉ A.freeVars := fun h ↦ hx (by simp [h])
    have hxB : x ∉ B.freeVars := fun h ↦ hx (by simp [h])
    simp [ihA hxA, ihB hxB]
  | hlam y B hy ihB =>
    have hyx : y ≠ x := fun h ↦ hy (by simp [h])
    have hyN : y ∉ N.freeVars := fun h ↦ hy (by simp [h])
    have hxB : x ∉ B.freeVars := by
      intro h; apply hx; simp [freeVars_lam, h, hyx.symm]
    rw [subst_lam hyx hyN, ihB hxB]

@[simp]
lemma subst_id (M : LTerm) (x : ℕ) : M.subst x (var x) = M := by
  induction M using recOn_fresh {x} with
  | hvar v => rw [subst_var]; split_ifs with h <;> simp [h]
  | happ A B ihA ihB => simp [ihA, ihB]
  | hlam y B hy ihB =>
    have hyx : y ≠ x := fun h ↦ hy (by simp [h])
    rw [subst_lam hyx (by simp [hyx]), ihB]

lemma freeVars_subst_subset (M : LTerm) (x : ℕ) (N : LTerm) :
    (M.subst x N).freeVars ⊆ M.freeVars.erase x ∪ N.freeVars := by
  induction M using recOn_fresh (insert x N.freeVars) with
  | hvar v =>
    rw [subst_var]
    split_ifs with h
    · subst h; exact Finset.subset_union_right
    · intro u hu
      simp only [freeVars_var, Finset.mem_singleton] at hu
      subst hu
      simp [Finset.mem_union, Finset.mem_erase, h]
  | happ A B ihA ihB =>
    intro u hu
    simp only [subst_app, freeVars_app, Finset.mem_union] at hu
    rcases hu with huA | huB
    · have := ihA huA
      simp only [Finset.mem_union, Finset.mem_erase, freeVars_app] at this ⊢
      rcases this with ⟨hux, huA'⟩ | huN
      · exact Or.inl ⟨hux, Or.inl huA'⟩
      · exact Or.inr huN
    · have := ihB huB
      simp only [Finset.mem_union, Finset.mem_erase, freeVars_app] at this ⊢
      rcases this with ⟨hux, huB'⟩ | huN
      · exact Or.inl ⟨hux, Or.inr huB'⟩
      · exact Or.inr huN
  | hlam y B hy ihB =>
    have hyx : y ≠ x := fun h ↦ hy (by simp [h])
    have hyN : y ∉ N.freeVars := fun h ↦ hy (by simp [h])
    rw [subst_lam hyx hyN]
    intro u hu
    simp only [freeVars_lam, Finset.mem_erase] at hu
    have hu' := ihB hu.2
    simp only [Finset.mem_union, Finset.mem_erase, freeVars_lam] at hu' ⊢
    rcases hu' with ⟨hux, huB⟩ | huN
    · exact Or.inl ⟨hux, hu.1, huB⟩
    · exact Or.inr huN

/-- Barendregt's substitution commutation lemma on `LTerm`. -/
theorem subst_comm (M N L : LTerm) {x y : ℕ} (hxy : x ≠ y) (hxL : x ∉ L.freeVars) :
    (M.subst x N).subst y L = (M.subst y L).subst x (N.subst y L) := by
  induction M using recOn_fresh ({x, y} ∪ N.freeVars ∪ L.freeVars) with
  | hvar v =>
    by_cases hvx : v = x
    · subst hvx
      rw [subst_var_self, subst_var_ne hxy, subst_var_self]
    · by_cases hvy : v = y
      · subst hvy
        rw [subst_var_ne hvx, subst_var_self, subst_of_notMem_freeVars hxL]
      · rw [subst_var_ne hvx, subst_var_ne hvy, subst_var_ne hvx]
  | happ A B ihA ihB =>
    simp [ihA, ihB]
  | hlam z B hz ihB =>
    have hzx : z ≠ x := fun h ↦ hz (by simp [h])
    have hzy : z ≠ y := fun h ↦ hz (by simp [h])
    have hzN : z ∉ N.freeVars := fun h ↦ hz (by simp [h])
    have hzL : z ∉ L.freeVars := fun h ↦ hz (by simp [h])
    have hzNL : z ∉ (N.subst y L).freeVars := fun h ↦ by
      have := freeVars_subst_subset N y L h
      simp only [Finset.mem_union, Finset.mem_erase] at this
      rcases this with ⟨_, h1⟩ | h2
      · exact hzN h1
      · exact hzL h2
    rw [subst_lam hzx hzN, subst_lam hzy hzL, subst_lam hzy hzL, subst_lam hzx hzNL, ihB]

end LTerm

end

end Papers.arxiv_2405_00440
