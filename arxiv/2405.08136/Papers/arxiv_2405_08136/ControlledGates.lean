module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew N. Glaudell, Neil J. Ross, John van
   de Wetering, Lia Yeh, "Exact Synthesis of Multiqutrit Clifford-Cyclotomic Circuits",
   arXiv:2405.08136, https://arxiv.org/abs/2405.08136, DOI: https://doi.org/10.4204/EPTCS.406.2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08136.BasisMovers

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Controlled Single-Qutrit Gates and Single-Qutrit Identities (arXiv:2405.08136)

This module provides the matrix infrastructure and single-qutrit algebraic identities underlying
Appendix A.2 (`main.tex:1382-1585`):

* `ctrlMat`, `phase1LevelMat`: `|2…2⟩`-controlled single-qutrit matrices and 1-level phase
  matrices, with compositional lemmas (`ctrlMat_mul`, `placeQutrit_last_mul_ctrlMat_mul_last`,
  `ctrlMat_interleave_three`, `ctrlMat_smul_one`, `ctrlMat_gateX`, `ctrlMat_gateS`).
* `permGate_conj_phase1LevelMat`, `permGate_conj_ctrlMat_P12`, `permGate_conj_ctrlMat_H`:
  basis-state permutation conjugation linking controlled primitives to `genNegOne`, `genOmega`,
  `genSwap`, and `genHadamard`.
* Exact single-qutrit identities (`gateH_mul_gateX_sq_mul_gateH_cube`,
  `gateZ_sq_mul_X_sq_mul_Z_mul_X`, `gateS_mul_H_mul_S_mul_H_mul_S_mul_H_sq`,
  `gateS_mul_X_mul_H_cube`) and the 2-qutrit circuit `gateS_two_qutrit_G1` for `S ⊗ I_3` over `G_1`.
-/

namespace Papers.arxiv_2405_08136

open scoped Matrix

public section

private theorem ite_of_true' {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private theorem ite_of_false' {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-! ### Controlled Single-Qutrit Matrices and 1-Level Phase Matrices -/

/-- `|2…2⟩`-controlled single-qutrit matrix `C^m_{|2…2⟩}(U)` acting on `m + 1` qutrits: applies `U`
to wire `m` (`Fin.last m`) when all `m` control wires equal `2`, and acts as the identity
otherwise. -/
noncomputable def ctrlMat (m : ℕ) (U : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) :
    Matrix (Fin (m + 1) → ZMod 3) (Fin (m + 1) → ZMod 3) ℂ :=
  Matrix.of fun x y ↦
    if ∀ j : Fin m, x (Fin.castSucc j) = y (Fin.castSucc j) then
      if ∀ j : Fin m, x (Fin.castSucc j) = 2 then
        U (fun _ ↦ x (Fin.last m)) (fun _ ↦ y (Fin.last m))
      else if x (Fin.last m) = y (Fin.last m) then 1 else 0
    else 0

/-- 1-level diagonal phase matrix `(c)_{[2…2]}` on `n` qutrits multiplying `|2…2⟩` by `c` and
fixing all other computational basis states. -/
noncomputable def phase1LevelMat (n : ℕ) (c : ℂ) :
    Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ :=
  Matrix.of fun x y ↦
    if x = y then if x = topState2 n then c else 1 else 0

private def snocZ {m : ℕ} (u : Fin m → ZMod 3) (a : ZMod 3) : Fin (m + 1) → ZMod 3 :=
  Fin.snoc (α := fun _ ↦ ZMod 3) u a

private theorem snocZ_castSucc {m : ℕ} (u : Fin m → ZMod 3) (a : ZMod 3) (j : Fin m) :
    snocZ u a (Fin.castSucc j) = u j :=
  Fin.snoc_castSucc (α := fun _ ↦ ZMod 3) a u j

private theorem snocZ_last {m : ℕ} (u : Fin m → ZMod 3) (a : ZMod 3) :
    snocZ u a (Fin.last m) = a :=
  Fin.snoc_last (α := fun _ ↦ ZMod 3) a u

theorem ctrlMat_apply (m : ℕ) (U : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)
    (x y : Fin (m + 1) → ZMod 3) :
    ctrlMat m U x y =
      if ∀ j : Fin m, x (Fin.castSucc j) = y (Fin.castSucc j) then
        if ∀ j : Fin m, x (Fin.castSucc j) = 2 then
          U (fun _ ↦ x (Fin.last m)) (fun _ ↦ y (Fin.last m))
        else if x (Fin.last m) = y (Fin.last m) then 1 else 0
      else 0 := by
  rw [ctrlMat]; rfl

theorem phase1LevelMat_apply (n : ℕ) (c : ℂ) (x y : Fin n → ZMod 3) :
    phase1LevelMat n c x y = if x = y then if x = topState2 n then c else 1 else 0 := by
  rw [phase1LevelMat]; rfl

theorem ctrlMat_one (m : ℕ) :
    ctrlMat m (1 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) = 1 := by
  ext x y
  rw [ctrlMat_apply]
  conv_rhs => rw [Matrix.one_apply]
  by_cases hpref : ∀ j : Fin m, x (Fin.castSucc j) = y (Fin.castSucc j)
  · rw [ite_of_true' hpref]
    have hxy : (x = y) ↔ x (Fin.last m) = y (Fin.last m) :=
      ⟨fun h ↦ congrFun h (Fin.last m), fun hlast ↦ funext fun i ↦
        Fin.lastCases hlast hpref i⟩
    have hfun : ((fun _ : Fin 1 ↦ x (Fin.last m)) = (fun _ : Fin 1 ↦ y (Fin.last m))) ↔
        x (Fin.last m) = y (Fin.last m) :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
    by_cases hc : ∀ j : Fin m, x (Fin.castSucc j) = 2
    · rw [ite_of_true' hc, Matrix.one_apply]; simp only [hxy, hfun]
    · rw [ite_of_false' hc]; simp only [hxy]
  · rw [ite_of_false' hpref]
    have hne : x ≠ y := fun h ↦ hpref (fun j ↦ congrFun h (Fin.castSucc j))
    rw [ite_of_false' hne]

/-- Helper evaluating a sum over `z : Fin (m + 1) → ZMod 3` matching `x` on the first `m` wires. -/
private theorem sum_fixed_prefix (m : ℕ) (x : Fin (m + 1) → ZMod 3)
    (f : (Fin (m + 1) → ZMod 3) → ℂ)
    (hf : ∀ z, (¬ ∀ j : Fin m, x (Fin.castSucc j) = z (Fin.castSucc j)) → f z = 0) :
    ∑ z : Fin (m + 1) → ZMod 3, f z =
      ∑ t : Fin 1 → ZMod 3, f (snocZ (fun j : Fin m ↦ x (Fin.castSucc j)) (t 0)) := by
  let emb : (Fin 1 → ZMod 3) → (Fin (m + 1) → ZMod 3) :=
    fun t ↦ snocZ (fun j : Fin m ↦ x (Fin.castSucc j)) (t 0)
  have hinj : Function.Injective emb := fun t₁ t₂ h ↦ funext fun i ↦ by
    fin_cases i
    have hlast := congrFun h (Fin.last m)
    simpa [emb, snocZ_last] using hlast
  have hsub : ∑ z : Fin (m + 1) → ZMod 3, f z = ∑ z ∈ Finset.univ.image emb, f z := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ hf z fun hpref ↦ hz ?_
    refine Finset.mem_image.mpr ⟨fun _ ↦ z (Fin.last m), Finset.mem_univ _, ?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [emb, snocZ_last]
    · simp [emb, snocZ_castSucc, hpref j]
  rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]

theorem ctrlMat_mul (m : ℕ) (U V : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) :
    ctrlMat m (U * V) = ctrlMat m U * ctrlMat m V := by
  ext x y
  rw [Matrix.mul_apply, sum_fixed_prefix m x]
  · rw [ctrlMat_apply]
    by_cases hpref : ∀ j : Fin m, x (Fin.castSucc j) = y (Fin.castSucc j)
    · rw [ite_of_true' hpref]
      have hsnoc_pref : ∀ (t : Fin 1 → ZMod 3) (j : Fin m),
          snocZ (fun r : Fin m ↦ x (Fin.castSucc r)) (t 0) (Fin.castSucc j) =
            x (Fin.castSucc j) := fun t j ↦ snocZ_castSucc _ _ j
      by_cases hc : ∀ j : Fin m, x (Fin.castSucc j) = 2
      · rw [ite_of_true' hc, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have h1 : ∀ j : Fin m, x (Fin.castSucc j) =
            snocZ (fun r : Fin m ↦ x (Fin.castSucc r)) (t 0) (Fin.castSucc j) :=
          fun j ↦ (hsnoc_pref t j).symm
        have h2 : ∀ j : Fin m,
            snocZ (fun r : Fin m ↦ x (Fin.castSucc r)) (t 0) (Fin.castSucc j) =
              y (Fin.castSucc j) := fun j ↦ (hsnoc_pref t j).trans (hpref j)
        have h3 : ∀ j : Fin m,
            snocZ (fun r : Fin m ↦ x (Fin.castSucc r)) (t 0) (Fin.castSucc j) = 2 :=
          fun j ↦ (hsnoc_pref t j).trans (hc j)
        rw [ctrlMat_apply, ctrlMat_apply, ite_of_true' h1, ite_of_true' hc, ite_of_true' h2,
          ite_of_true' h3, snocZ_last]
        have ht : (fun _ : Fin 1 ↦ t 0) = t := funext fun i ↦ by fin_cases i; rfl
        rw [ht]
      · rw [ite_of_false' hc]
        have hterm : ∀ t : Fin 1 → ZMod 3,
            ctrlMat m U x (snocZ (fun r : Fin m ↦ x (Fin.castSucc r)) (t 0)) *
              ctrlMat m V (snocZ (fun r : Fin m ↦ x (Fin.castSucc r)) (t 0)) y =
            if t = (fun _ ↦ x (Fin.last m)) then
              if x (Fin.last m) = y (Fin.last m) then 1 else 0
            else 0 := fun t ↦ by
          have h1 : ∀ j : Fin m, x (Fin.castSucc j) =
              snocZ (fun r : Fin m ↦ x (Fin.castSucc r)) (t 0) (Fin.castSucc j) :=
            fun j ↦ (hsnoc_pref t j).symm
          have h2 : ∀ j : Fin m,
              snocZ (fun r : Fin m ↦ x (Fin.castSucc r)) (t 0) (Fin.castSucc j) =
                y (Fin.castSucc j) := fun j ↦ (hsnoc_pref t j).trans (hpref j)
          have h3 : ¬ ∀ j : Fin m,
              snocZ (fun r : Fin m ↦ x (Fin.castSucc r)) (t 0) (Fin.castSucc j) = 2 :=
            fun h ↦ hc fun j ↦ (hsnoc_pref t j).symm.trans (h j)
          rw [ctrlMat_apply, ctrlMat_apply, ite_of_true' h1, ite_of_false' hc, ite_of_true' h2,
            ite_of_false' h3, snocZ_last]
          by_cases htx : t = (fun _ ↦ x (Fin.last m))
          · subst htx; simp
          · have hne : x (Fin.last m) ≠ t 0 := fun heq ↦
              htx (funext fun i ↦ by fin_cases i; exact heq.symm)
            simp [htx, hne]
        simp_rw [hterm]
        simp
    · rw [ite_of_false' hpref]
      symm
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have h2 : ¬ ∀ j : Fin m,
          snocZ (fun r : Fin m ↦ x (Fin.castSucc r)) (t 0) (Fin.castSucc j) =
            y (Fin.castSucc j) := fun h ↦ hpref fun j ↦ by
        have := h j; rwa [snocZ_castSucc] at this
      rw [ctrlMat_apply _ V, ite_of_false' h2, mul_zero]
  · intro z hz
    rw [ctrlMat_apply, ite_of_false' hz, zero_mul]

theorem ctrlMat_pow (m : ℕ) (U : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (r : ℕ) :
    ctrlMat m (U ^ r) = (ctrlMat m U) ^ r := by
  induction r with
  | zero => exact ctrlMat_one m
  | succ r ih => rw [pow_succ, pow_succ, ctrlMat_mul, ih]

/-- Product of an uncontrolled gate `A` on wire `Fin.last m` and `ctrlMat m U` when `A * B = 1`. -/
theorem placeQutrit_last_mul_ctrlMat_mul_last (m : ℕ)
    (A U B : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (hAB : A * B = 1) :
    placeQutrit A (wire1 (Fin.last m)) * ctrlMat m U * placeQutrit B (wire1 (Fin.last m)) =
      ctrlMat m (A * U * B) := by
  have hplace_mul : ∀ (W : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)
      (V : Matrix (Fin (m + 1) → ZMod 3) (Fin (m + 1) → ZMod 3) ℂ) (x y),
      (placeQutrit W (wire1 (Fin.last m)) * V) x y =
        ∑ t : Fin 1 → ZMod 3,
          W (fun _ ↦ x (Fin.last m)) t *
            V (snocZ (fun j : Fin m ↦ x (Fin.castSucc j)) (t 0)) y := fun W V x y ↦ by
    rw [Matrix.mul_apply, sum_fixed_prefix m x]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hcond : ∀ i : Fin (m + 1), (∀ a : Fin 1, wire1 (Fin.last m) a ≠ i) →
          x i = snocZ (fun j : Fin m ↦ x (Fin.castSucc j)) (t 0) i := fun i ↦ by
        refine Fin.lastCases (fun hi ↦ absurd rfl (hi 0)) (fun j _ ↦ ?_) i
        simp [snocZ_castSucc]
      rw [placeQutrit_apply, ite_of_true' hcond]
      have h1 : x ∘ wire1 (Fin.last m) = fun _ ↦ x (Fin.last m) := rfl
      have h2 : snocZ (fun j : Fin m ↦ x (Fin.castSucc j)) (t 0) ∘ wire1 (Fin.last m) = t :=
        funext fun a ↦ by
          fin_cases a
          exact snocZ_last (fun j : Fin m ↦ x (Fin.castSucc j)) (t 0)
      rw [h1, h2]
    · intro z hz
      have hnot : ¬ ∀ i : Fin (m + 1), (∀ a : Fin 1, wire1 (Fin.last m) a ≠ i) → x i = z i := by
        intro h; apply hz; intro j
        exact h (Fin.castSucc j) fun a ha ↦ Fin.castSucc_ne_last j (ha.symm.trans rfl)
      rw [placeQutrit_apply, ite_of_false' hnot, zero_mul]
  have hmul_place : ∀ (V : Matrix (Fin (m + 1) → ZMod 3) (Fin (m + 1) → ZMod 3) ℂ)
      (W : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (x y),
      (V * placeQutrit W (wire1 (Fin.last m))) x y =
        ∑ t : Fin 1 → ZMod 3,
          V x (snocZ (fun j : Fin m ↦ y (Fin.castSucc j)) (t 0)) *
            W t (fun _ ↦ y (Fin.last m)) := fun V W x y ↦ by
    rw [Matrix.mul_apply]
    have hsum : ∑ z : Fin (m + 1) → ZMod 3, V x z * placeQutrit W (wire1 (Fin.last m)) z y =
        ∑ t : Fin 1 → ZMod 3,
          V x (snocZ (fun j : Fin m ↦ y (Fin.castSucc j)) (t 0)) *
            placeQutrit W (wire1 (Fin.last m))
              (snocZ (fun j : Fin m ↦ y (Fin.castSucc j)) (t 0)) y := by
      refine sum_fixed_prefix m y _ fun z hz ↦ ?_
      have hnot : ¬ ∀ i : Fin (m + 1), (∀ a : Fin 1, wire1 (Fin.last m) a ≠ i) → z i = y i := by
        intro h; apply hz; intro j
        exact (h (Fin.castSucc j) fun a ha ↦ Fin.castSucc_ne_last j (ha.symm.trans rfl)).symm
      rw [placeQutrit_apply, ite_of_false' hnot, mul_zero]
    rw [hsum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcond : ∀ i : Fin (m + 1), (∀ a : Fin 1, wire1 (Fin.last m) a ≠ i) →
        snocZ (fun j : Fin m ↦ y (Fin.castSucc j)) (t 0) i = y i := fun i ↦ by
      refine Fin.lastCases (fun hi ↦ absurd rfl (hi 0)) (fun j _ ↦ ?_) i
      simp [snocZ_castSucc]
    rw [placeQutrit_apply, ite_of_true' hcond]
    have h1 : snocZ (fun j : Fin m ↦ y (Fin.castSucc j)) (t 0) ∘ wire1 (Fin.last m) = t :=
      funext fun a ↦ by
        fin_cases a
        exact snocZ_last (fun j : Fin m ↦ y (Fin.castSucc j)) (t 0)
    have h2 : y ∘ wire1 (Fin.last m) = fun _ ↦ y (Fin.last m) := rfl
    rw [h1, h2]
  ext x y
  rw [hmul_place]
  simp_rw [hplace_mul]
  rw [ctrlMat_apply]
  by_cases hpref : ∀ j : Fin m, x (Fin.castSucc j) = y (Fin.castSucc j)
  · rw [ite_of_true' hpref]
    have hsnoc_eq : ∀ (s t : Fin 1 → ZMod 3) (j : Fin m),
        snocZ (fun r : Fin m ↦ x (Fin.castSucc r)) (s 0) (Fin.castSucc j) =
          snocZ (fun r : Fin m ↦ y (Fin.castSucc r)) (t 0) (Fin.castSucc j) := fun s t j ↦ by
      simp [snocZ_castSucc, hpref j]
    by_cases hc : ∀ j : Fin m, x (Fin.castSucc j) = 2
    · rw [ite_of_true' hc]
      have hc' : ∀ (s : Fin 1 → ZMod 3) (j : Fin m),
          snocZ (fun r : Fin m ↦ x (Fin.castSucc r)) (s 0) (Fin.castSucc j) = 2 := fun s j ↦ by
        simp [snocZ_castSucc, hc j]
      simp_rw [ctrlMat_apply, ite_of_true' (hsnoc_eq _ _), ite_of_true' (hc' _), snocZ_last]
      have ht : ∀ t : Fin 1 → ZMod 3, (fun _ : Fin 1 ↦ t 0) = t := fun t ↦
        funext fun i ↦ by fin_cases i; rfl
      simp_rw [ht, Matrix.mul_apply]
    · rw [ite_of_false' hc]
      have hc' : ∀ s : Fin 1 → ZMod 3, ¬ ∀ j : Fin m,
          snocZ (fun r : Fin m ↦ x (Fin.castSucc r)) (s 0) (Fin.castSucc j) = 2 := fun s h ↦
        hc fun j ↦ by have := h j; rwa [snocZ_castSucc] at this
      have hinner : ∀ t : Fin 1 → ZMod 3,
          (∑ s : Fin 1 → ZMod 3, A (fun _ ↦ x (Fin.last m)) s *
            ctrlMat m U (snocZ (fun r : Fin m ↦ x (Fin.castSucc r)) (s 0))
              (snocZ (fun r : Fin m ↦ y (Fin.castSucc r)) (t 0))) =
            A (fun _ ↦ x (Fin.last m)) t := fun t ↦ by
        rw [Finset.sum_eq_single t]
        · rw [ctrlMat_apply, ite_of_true' (hsnoc_eq t t), ite_of_false' (hc' t),
            snocZ_last, snocZ_last, ite_of_true' rfl, mul_one]
        · intro s _ hst
          have hne : s 0 ≠ t 0 := fun h ↦ hst (funext fun i ↦ by fin_cases i; exact h)
          rw [ctrlMat_apply, ite_of_true' (hsnoc_eq s t), ite_of_false' (hc' s),
            snocZ_last, snocZ_last, ite_of_false' hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ t) h
      simp_rw [hinner]
      have hAB' := congrFun (congrFun hAB (fun _ ↦ x (Fin.last m))) (fun _ ↦ y (Fin.last m))
      rw [Matrix.mul_apply, Matrix.one_apply] at hAB'
      rw [hAB']
      have hfun : ((fun _ : Fin 1 ↦ x (Fin.last m)) = (fun _ : Fin 1 ↦ y (Fin.last m))) ↔
          x (Fin.last m) = y (Fin.last m) :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
      simp only [hfun]
  · rw [ite_of_false' hpref]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [Finset.sum_eq_zero, zero_mul]
    intro s _
    have hnot : ¬ ∀ j : Fin m,
        snocZ (fun r : Fin m ↦ x (Fin.castSucc r)) (s 0) (Fin.castSucc j) =
          snocZ (fun r : Fin m ↦ y (Fin.castSucc r)) (t 0) (Fin.castSucc j) := fun h ↦
      hpref fun j ↦ by have := h j; simpa [snocZ_castSucc] using this
    rw [ctrlMat_apply, ite_of_false' hnot, mul_zero]

/-- Three-step interleaving identity for `lem:TCHmw` and `G_2` controlled-`(-H)`:
`C(V) · A_m · C(V) · A_m · C(V) · B_m = C(V A V A V B)` whenever `A * A * B = 1`,
`A * B * A = 1`, and `B * (A * A) = 1`. -/
theorem ctrlMat_interleave_three (m : ℕ)
    (V A B : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (hAAB : A * A * B = 1)
    (hABA : (A * B) * A = 1) (hB_left : B * (A * A) = 1) :
    ctrlMat m V * placeQutrit A (wire1 (Fin.last m)) * ctrlMat m V *
      placeQutrit A (wire1 (Fin.last m)) * ctrlMat m V *
      placeQutrit B (wire1 (Fin.last m)) =
      ctrlMat m (V * A * V * A * V * B) := by
  have h1 : placeQutrit A (wire1 (Fin.last m)) * ctrlMat m V *
      placeQutrit (A * B) (wire1 (Fin.last m)) = ctrlMat m (A * V * (A * B)) :=
    placeQutrit_last_mul_ctrlMat_mul_last m A V (A * B) (by rw [← Matrix.mul_assoc, hAAB])
  have h2 : placeQutrit (A * A) (wire1 (Fin.last m)) * ctrlMat m V *
      placeQutrit B (wire1 (Fin.last m)) = ctrlMat m ((A * A) * V * B) :=
    placeQutrit_last_mul_ctrlMat_mul_last m (A * A) V B hAAB
  have hmid : placeQutrit (A * B) (wire1 (Fin.last m)) *
      placeQutrit (A * A) (wire1 (Fin.last m)) = placeQutrit A (wire1 (Fin.last m)) := by
    rw [← placeQutrit_mul]
    congr 1
    calc (A * B) * (A * A) = ((A * B) * A) * A := by simp only [Matrix.mul_assoc]
      _ = 1 * A := by rw [hABA]
      _ = A := Matrix.one_mul A
  calc ctrlMat m V * placeQutrit A (wire1 (Fin.last m)) * ctrlMat m V *
        placeQutrit A (wire1 (Fin.last m)) * ctrlMat m V *
        placeQutrit B (wire1 (Fin.last m))
      = ctrlMat m V * (placeQutrit A (wire1 (Fin.last m)) * ctrlMat m V *
          placeQutrit (A * B) (wire1 (Fin.last m))) *
          (placeQutrit (A * A) (wire1 (Fin.last m)) * ctrlMat m V *
          placeQutrit B (wire1 (Fin.last m))) := by
        simp only [Matrix.mul_assoc]
        congr 1; congr 1; congr 1
        rw [← Matrix.mul_assoc (placeQutrit (A * B) _), hmid]
    _ = ctrlMat m V * ctrlMat m (A * V * (A * B)) * ctrlMat m ((A * A) * V * B) := by
        rw [h1, h2]
    _ = ctrlMat m (V * (A * V * (A * B)) * ((A * A) * V * B)) := by
        rw [← ctrlMat_mul, ← ctrlMat_mul]
    _ = ctrlMat m (V * A * V * A * V * B) := by
        congr 1
        calc V * (A * V * (A * B)) * ((A * A) * V * B)
            = V * A * V * A * (B * (A * A)) * V * B := by simp only [Matrix.mul_assoc]
          _ = V * A * V * A * 1 * V * B := by rw [hB_left]
          _ = V * A * V * A * V * B := by rw [Matrix.mul_one]

/-- Controlled scalar `C^m_{|2…2⟩}(c · I_3)` equals `phase1LevelMat m c ⊗ I_3`. -/
theorem ctrlMat_smul_one (m : ℕ) (c : ℂ) :
    ctrlMat m (c • (1 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)) =
      placeQutrit (phase1LevelMat m c) (Fin.castAddEmb 1) := by
  ext x y
  rw [ctrlMat_apply, placeQutrit_apply, phase1LevelMat_apply]
  have hlast_iff : (∀ i : Fin (m + 1), (∀ a : Fin m, Fin.castAddEmb 1 a ≠ i) → x i = y i) ↔
      x (Fin.last m) = y (Fin.last m) := by
    constructor
    · intro h; exact h (Fin.last m) fun a ha ↦ Fin.castSucc_ne_last a ha
    · intro h i
      refine Fin.lastCases (fun _ ↦ h) (fun j hi ↦ absurd rfl (hi j)) i
  have hcomp_eq : (x ∘ Fin.castAddEmb 1 = y ∘ Fin.castAddEmb 1) ↔
      ∀ j : Fin m, x (Fin.castSucc j) = y (Fin.castSucc j) :=
    ⟨fun h j ↦ congrFun h j, fun h ↦ funext h⟩
  have hcomp_top : (x ∘ Fin.castAddEmb 1 = topState2 m) ↔
      ∀ j : Fin m, x (Fin.castSucc j) = 2 :=
    ⟨fun h j ↦ congrFun h j, fun h ↦ funext h⟩
  by_cases hpref : ∀ j : Fin m, x (Fin.castSucc j) = y (Fin.castSucc j)
  · rw [ite_of_true' hpref]
    by_cases hlast : x (Fin.last m) = y (Fin.last m)
    · rw [ite_of_true' (hlast_iff.mpr hlast), ite_of_true' (hcomp_eq.mpr hpref)]
      by_cases hc : ∀ j : Fin m, x (Fin.castSucc j) = 2
      · rw [ite_of_true' hc, ite_of_true' (hcomp_top.mpr hc)]
        have hfun : (fun _ : Fin 1 ↦ x (Fin.last m)) = (fun _ : Fin 1 ↦ y (Fin.last m)) :=
          funext fun _ ↦ hlast
        simp [Matrix.smul_apply, hfun]
      · rw [ite_of_false' hc, ite_of_false' (fun h ↦ hc (hcomp_top.mp h)), ite_of_true' hlast]
    · rw [ite_of_false' (fun h ↦ hlast (hlast_iff.mp h))]
      by_cases hc : ∀ j : Fin m, x (Fin.castSucc j) = 2
      · rw [ite_of_true' hc]
        have hfun : (fun _ : Fin 1 ↦ x (Fin.last m)) ≠ (fun _ : Fin 1 ↦ y (Fin.last m)) :=
          fun h ↦ hlast (congrFun h 0)
        simp [Matrix.smul_apply, hfun]
      · rw [ite_of_false' hc, ite_of_false' hlast]
  · rw [ite_of_false' hpref]
    by_cases hlast : x (Fin.last m) = y (Fin.last m)
    · rw [ite_of_true' (hlast_iff.mpr hlast), ite_of_false' (fun h ↦ hpref (hcomp_eq.mp h))]
    · rw [ite_of_false' (fun h ↦ hlast (hlast_iff.mp h))]

/-- `ctrlMat m gateX = gateMultiCtrlX m`. -/
theorem ctrlMat_gateX (m : ℕ) :
    ctrlMat m (gateX : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
      (gateMultiCtrlX m : Matrix (Fin (m + 1) → ZMod 3) (Fin (m + 1) → ZMod 3) ℂ) := by
  ext x y
  rw [ctrlMat_apply, gateMultiCtrlX, permGate_apply]
  by_cases hpref : ∀ j : Fin m, x (Fin.castSucc j) = y (Fin.castSucc j)
  · rw [ite_of_true' hpref]
    have hxy : (x = permMultiCtrlX m y) ↔
        x (Fin.last m) =
          y (Fin.last m) + if ∀ j : Fin m, y (Fin.castSucc j) = 2 then 1 else 0 := by
      constructor
      · intro h; simpa [permMultiCtrlX_apply] using congrFun h (Fin.last m)
      · intro hlast; funext i
        refine Fin.lastCases (by simpa [permMultiCtrlX_apply] using hlast) (fun j ↦ ?_) i
        have hne : Fin.castSucc j ≠ Fin.last m := Fin.castSucc_ne_last j
        simp [permMultiCtrlX_apply, hne, hpref j]
    have hy_iff : (∀ j : Fin m, y (Fin.castSucc j) = 2) ↔ ∀ j : Fin m, x (Fin.castSucc j) = 2 :=
      forall_congr' fun j ↦ by rw [hpref j]
    by_cases hc : ∀ j : Fin m, x (Fin.castSucc j) = 2
    · rw [ite_of_true' hc, gateX, permGate_apply]
      have hfun : ((fun _ : Fin 1 ↦ x (Fin.last m)) = permX (fun _ : Fin 1 ↦ y (Fin.last m))) ↔
          x (Fin.last m) = y (Fin.last m) + 1 :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
      simp only [hxy, ite_of_true' (hy_iff.mpr hc), hfun]
    · rw [ite_of_false' hc]
      simp only [hxy, ite_of_false' (fun h ↦ hc (hy_iff.mp h)), add_zero]
  · rw [ite_of_false' hpref]
    have hne : x ≠ permMultiCtrlX m y := fun h ↦ hpref fun j ↦ by
      have := congrFun h (Fin.castSucc j)
      simpa [permMultiCtrlX_apply, Fin.castSucc_ne_last j] using this
    rw [ite_of_false' hne]

/-- `ctrlMat m gateS = phase1LevelMat (m + 1) (omega 1)`. -/
theorem ctrlMat_gateS (m : ℕ) :
    ctrlMat m (gateS : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
      phase1LevelMat (m + 1) (omega 1) := by
  ext x y
  rw [ctrlMat_apply, phase1LevelMat_apply]
  by_cases hpref : ∀ j : Fin m, x (Fin.castSucc j) = y (Fin.castSucc j)
  · rw [ite_of_true' hpref]
    have hxy : (x = y) ↔ x (Fin.last m) = y (Fin.last m) :=
      ⟨fun h ↦ congrFun h (Fin.last m), fun hl ↦ funext fun i ↦ Fin.lastCases hl hpref i⟩
    have htop : (x = topState2 (m + 1)) ↔
        (∀ j : Fin m, x (Fin.castSucc j) = 2) ∧ x (Fin.last m) = 2 :=
      ⟨fun h ↦ ⟨fun j ↦ congrFun h (Fin.castSucc j), congrFun h (Fin.last m)⟩,
        fun ⟨hp, hl⟩ ↦ funext fun i ↦ Fin.lastCases hl hp i⟩
    by_cases hlast : x (Fin.last m) = y (Fin.last m)
    · rw [ite_of_true' (hxy.mpr hlast)]
      by_cases hc : ∀ j : Fin m, x (Fin.castSucc j) = 2
      · rw [ite_of_true' hc, gateS, diagGate_apply]
        have hfun : (fun _ : Fin 1 ↦ x (Fin.last m)) = (fun _ : Fin 1 ↦ y (Fin.last m)) :=
          funext fun _ ↦ hlast
        rw [ite_of_true' hfun]
        by_cases h2 : x (Fin.last m) = 2
        · rw [ite_of_true' h2, ite_of_true' (htop.mpr ⟨hc, h2⟩)]
        · rw [ite_of_false' h2, ite_of_false' (fun h ↦ h2 (htop.mp h).2)]
      · rw [ite_of_false' hc, ite_of_true' hlast, ite_of_false' (fun h ↦ hc (htop.mp h).1)]
    · rw [ite_of_false' (fun h ↦ hlast (hxy.mp h))]
      by_cases hc : ∀ j : Fin m, x (Fin.castSucc j) = 2
      · rw [ite_of_true' hc, gateS, diagGate_apply]
        have hfun : (fun _ : Fin 1 ↦ x (Fin.last m)) ≠ (fun _ : Fin 1 ↦ y (Fin.last m)) :=
          fun h ↦ hlast (congrFun h 0)
        rw [ite_of_false' hfun]
      · rw [ite_of_false' hc, ite_of_false' hlast]
  · rw [ite_of_false' hpref]
    have hne : x ≠ y := fun h ↦ hpref fun j ↦ congrFun h (Fin.castSucc j)
    rw [ite_of_false' hne]

/-! ### Linking `phase1LevelMat` and `ctrlMat` to Generator Matrices -/

/-- General conjugation by `permGate σ`: `(permGate σ⁻¹ * M * permGate σ) x y = M (σ x) (σ y)`. -/
theorem permGate_conj_apply {n : ℕ} (σ : Equiv.Perm (Fin n → ZMod 3))
    (M : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) (x y : Fin n → ZMod 3) :
    ((permGate σ⁻¹ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) * M *
      (permGate σ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ)) x y = M (σ x) (σ y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ y)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (σ x)]
    · simp only [permGate_apply, perm_inv_apply_self, ↓reduceIte, one_mul, mul_one]
    · intro z _ hz
      have hne : x ≠ σ⁻¹ z := fun h ↦ hz (by rw [h, perm_apply_inv_self])
      simp only [permGate_apply, ite_of_false' hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz; simp [permGate_apply, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `toTritMatrix` of a 1-level phase matrix `levelMatrix (c • 1) (emb1 i)` conjugated by a mover
sending `tritEquiv.symm i` to `topState2 n` equals `phase1LevelMat n c`. -/
theorem permGate_conj_phase1LevelMat {n : ℕ} (c : ℂ) (i : Fin (3 ^ n))
    (σ : Equiv.Perm (Fin n → ZMod 3)) (hσ : σ ((tritEquiv n).symm i) = topState2 n) :
    (permGate σ⁻¹ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) * phase1LevelMat n c *
        (permGate σ : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) =
      toTritMatrix (levelMatrix (Matrix.of fun (_ _ : Fin 1) ↦ c) (emb1 i)) := by
  ext x y
  rw [permGate_conj_apply, phase1LevelMat_apply, toTritMatrix_apply]
  have hemb1 : ∀ a : Fin 1, emb1 i a = i := fun _ ↦ rfl
  by_cases hxy : x = y
  · subst hxy
    rw [ite_of_true' rfl]
    by_cases hxi : tritEquiv n x = i
    · have hσx : σ x = topState2 n := by rw [← hσ, ← hxi, Equiv.symm_apply_apply]
      rw [ite_of_true' hσx, hxi]
      have h := levelMatrix_apply_range (Matrix.of fun (_ _ : Fin 1) ↦ c) (emb1 i) 0 0
      exact h.symm
    · have hσx : σ x ≠ topState2 n := fun heq ↦ hxi (by
        have : x = (tritEquiv n).symm i := σ.injective (heq.trans hσ.symm)
        rw [this, Equiv.apply_symm_apply])
      rw [ite_of_false' hσx]
      have hnot : tritEquiv n x ∉ Set.range (emb1 i) := fun ⟨a, ha⟩ ↦
        hxi ((hemb1 a).symm.trans ha).symm
      rw [levelMatrix_apply_of_not_mem_left _ _ hnot, ite_of_true' rfl]
  · have hne : σ x ≠ σ y := fun h ↦ hxy (σ.injective h)
    rw [ite_of_false' hne]
    by_cases hxi : tritEquiv n x = i
    · have hnot : tritEquiv n y ∉ Set.range (emb1 i) := fun ⟨a, ha⟩ ↦
        hxy ((tritEquiv n).injective (hxi.trans ((hemb1 a).symm.trans ha)))
      rw [levelMatrix_apply_of_not_mem_right _ _ _ hnot,
        ite_of_false' (fun h ↦ hxy ((tritEquiv n).injective h))]
    · have hnot : tritEquiv n x ∉ Set.range (emb1 i) := fun ⟨a, ha⟩ ↦
        hxi ((hemb1 a).symm.trans ha).symm
      rw [levelMatrix_apply_of_not_mem_left _ _ hnot,
        ite_of_false' (fun h ↦ hxy ((tritEquiv n).injective h))]

/-- Conjugating `ctrlMat m gateP12` by a mover sending `{x₁, x₂}` to `{topState1, topState2}` gives
`toTritMatrix (genSwap i₁ i₂ h12)`. -/
theorem permGate_conj_ctrlMat_P12 {m : ℕ} (i₁ i₂ : Fin (3 ^ (m + 1))) (h12 : i₁ < i₂)
    (σ : Equiv.Perm (Fin (m + 1) → ZMod 3))
    (hσ : (σ ((tritEquiv (m + 1)).symm i₁) = topState1 (m + 1) ∧
            σ ((tritEquiv (m + 1)).symm i₂) = topState2 (m + 1)) ∨
          (σ ((tritEquiv (m + 1)).symm i₁) = topState2 (m + 1) ∧
            σ ((tritEquiv (m + 1)).symm i₂) = topState1 (m + 1))) :
    (permGate σ⁻¹ : Matrix (Fin (m + 1) → ZMod 3) (Fin (m + 1) → ZMod 3) ℂ) *
        ctrlMat m (gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
        (permGate σ : Matrix (Fin (m + 1) → ZMod 3) (Fin (m + 1) → ZMod 3) ℂ) =
      toTritMatrix (genSwap i₁ i₂ h12) := by
  have htop_pair : ∀ (u v : Fin (m + 1) → ZMod 3),
      ctrlMat m (gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) u v =
        if u = topState1 (m + 1) ∧ v = topState2 (m + 1) ∨
           u = topState2 (m + 1) ∧ v = topState1 (m + 1) then 1
        else if u ≠ topState1 (m + 1) ∧ u ≠ topState2 (m + 1) ∧ u = v then 1 else 0 := by
    intro u v
    rw [ctrlMat_apply]
    have h1 : ∀ j : Fin m, topState1 (m + 1) (Fin.castSucc j) = 2 := fun j ↦ by
      simp [topState1_apply, show j.1 ≠ m by omega]
    have h1l : topState1 (m + 1) (Fin.last m) = 1 := by simp [topState1_apply]
    have h2 : ∀ j : Fin m, topState2 (m + 1) (Fin.castSucc j) = 2 := fun _ ↦ rfl
    have h2l : topState2 (m + 1) (Fin.last m) = 2 := rfl
    have heq1 : u = topState1 (m + 1) ↔
        (∀ j : Fin m, u (Fin.castSucc j) = 2) ∧ u (Fin.last m) = 1 :=
      ⟨fun h ↦ ⟨fun j ↦ h ▸ h1 j, h ▸ h1l⟩, fun ⟨hp, hl⟩ ↦
        funext fun i ↦ Fin.lastCases (hl.trans h1l.symm) (fun j ↦ (hp j).trans (h1 j).symm) i⟩
    have heq2 : u = topState2 (m + 1) ↔
        (∀ j : Fin m, u (Fin.castSucc j) = 2) ∧ u (Fin.last m) = 2 :=
      ⟨fun h ↦ ⟨fun j ↦ h ▸ h2 j, h ▸ h2l⟩, fun ⟨hp, hl⟩ ↦
        funext fun i ↦ Fin.lastCases (hl.trans h2l.symm) (fun j ↦ (hp j).trans (h2 j).symm) i⟩
    have hveq1 : v = topState1 (m + 1) ↔
        (∀ j : Fin m, v (Fin.castSucc j) = 2) ∧ v (Fin.last m) = 1 :=
      ⟨fun h ↦ ⟨fun j ↦ h ▸ h1 j, h ▸ h1l⟩, fun ⟨hp, hl⟩ ↦
        funext fun i ↦ Fin.lastCases (hl.trans h1l.symm) (fun j ↦ (hp j).trans (h1 j).symm) i⟩
    have hveq2 : v = topState2 (m + 1) ↔
        (∀ j : Fin m, v (Fin.castSucc j) = 2) ∧ v (Fin.last m) = 2 :=
      ⟨fun h ↦ ⟨fun j ↦ h ▸ h2 j, h ▸ h2l⟩, fun ⟨hp, hl⟩ ↦
        funext fun i ↦ Fin.lastCases (hl.trans h2l.symm) (fun j ↦ (hp j).trans (h2 j).symm) i⟩
    by_cases hpref : ∀ j : Fin m, u (Fin.castSucc j) = v (Fin.castSucc j)
    · rw [ite_of_true' hpref]
      by_cases hc : ∀ j : Fin m, u (Fin.castSucc j) = 2
      · rw [ite_of_true' hc, gateP12, permGate_apply]
        have hvc : ∀ j : Fin m, v (Fin.castSucc j) = 2 := fun j ↦ (hpref j).symm.trans (hc j)
        have hpf : ((fun _ : Fin 1 ↦ u (Fin.last m)) = permP12 (fun _ : Fin 1 ↦ v (Fin.last m))) ↔
            u (Fin.last m) = -(v (Fin.last m)) :=
          ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
        have huv : u = v ↔ u (Fin.last m) = v (Fin.last m) :=
          ⟨fun h ↦ congrFun h (Fin.last m), fun hl ↦ funext fun i ↦ Fin.lastCases hl hpref i⟩
        simp only [hpf, Ne, heq1, heq2, hveq1, hveq2, hc, hvc, huv, implies_true, true_and]
        rcases zmod3_cases (u (Fin.last m)) with hu | hu | hu <;>
          rcases zmod3_cases (v (Fin.last m)) with hv | hv | hv <;>
          simp only [hu, hv,
            show -(0 : ZMod 3) = 0 by decide, show -(1 : ZMod 3) = 2 by decide,
            show -(2 : ZMod 3) = 1 by decide,
            show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
            show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide,
            show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide,
            ↓reduceIte, and_false, or_false, false_or, and_true,
            not_false_eq_true, not_true_eq_false]
      · rw [ite_of_false' hc]
        have hne1 : u ≠ topState1 (m + 1) := fun h ↦ hc (heq1.mp h).1
        have hne2 : u ≠ topState2 (m + 1) := fun h ↦ hc (heq2.mp h).1
        have huv : u = v ↔ u (Fin.last m) = v (Fin.last m) :=
          ⟨fun h ↦ congrFun h (Fin.last m), fun hl ↦ funext fun i ↦ Fin.lastCases hl hpref i⟩
        simp [hne1, hne2, huv]
    · rw [ite_of_false' hpref]
      have hne : u ≠ v := fun h ↦ hpref fun j ↦ congrFun h (Fin.castSucc j)
      have hnp : ¬ (u = topState1 (m + 1) ∧ v = topState2 (m + 1) ∨
          u = topState2 (m + 1) ∧ v = topState1 (m + 1)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hpref fun j ↦ (h1 j).trans (h2 j).symm
        · exact hpref fun j ↦ (h2 j).trans (h1 j).symm
      simp [hne, hnp]
  ext x y
  rw [permGate_conj_apply, htop_pair, toTritMatrix_apply, genSwap_eq_levelMatrix]
  have hx1 : σ x = topState1 (m + 1) ↔
      (tritEquiv (m + 1) x = i₁ ∧ σ ((tritEquiv (m + 1)).symm i₁) = topState1 (m + 1)) ∨
      (tritEquiv (m + 1) x = i₂ ∧ σ ((tritEquiv (m + 1)).symm i₂) = topState1 (m + 1)) := by
    rcases hσ with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · constructor
      · intro h; left; refine ⟨?_, ha⟩
        have : x = (tritEquiv (m + 1)).symm i₁ := σ.injective (h.trans ha.symm)
        rw [this, Equiv.apply_symm_apply]
      · rintro (⟨h, _⟩ | ⟨_, h2⟩)
        · rw [← ha, ← h, Equiv.symm_apply_apply]
        · rw [hb] at h2; have := congrFun h2 (Fin.last m)
          simp only [topState1_apply, topState2_apply, Fin.val_last, Nat.add_sub_cancel,
            ↓reduceIte] at this
          exact absurd this (by decide)
    · constructor
      · intro h; right; refine ⟨?_, hb⟩
        have : x = (tritEquiv (m + 1)).symm i₂ := σ.injective (h.trans hb.symm)
        rw [this, Equiv.apply_symm_apply]
      · rintro (⟨_, h1⟩ | ⟨h, _⟩)
        · rw [ha] at h1; have := congrFun h1 (Fin.last m)
          simp only [topState1_apply, topState2_apply, Fin.val_last, Nat.add_sub_cancel,
            ↓reduceIte] at this
          exact absurd this (by decide)
        · rw [← hb, ← h, Equiv.symm_apply_apply]
  -- Simplify by case-splitting on membership of tritEquiv x and tritEquiv y in {i₁, i₂}
  have hr1 : emb2 i₁ i₂ h12 0 = i₁ := rfl
  have hr2 : emb2 i₁ i₂ h12 1 = i₂ := rfl
  have hpair_iff : (σ x = topState1 (m + 1) ∧ σ y = topState2 (m + 1) ∨
        σ x = topState2 (m + 1) ∧ σ y = topState1 (m + 1)) ↔
      (tritEquiv (m + 1) x = i₁ ∧ tritEquiv (m + 1) y = i₂) ∨
      (tritEquiv (m + 1) x = i₂ ∧ tritEquiv (m + 1) y = i₁) := by
    rcases hσ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left
        refine ⟨?_, ?_⟩
        · rw [← Equiv.apply_symm_apply (tritEquiv (m + 1)) i₁]
          exact congrArg _ (σ.injective (h1.trans ha.symm))
        · rw [← Equiv.apply_symm_apply (tritEquiv (m + 1)) i₂]
          exact congrArg _ (σ.injective (h2.trans hb.symm))
      · right
        refine ⟨?_, ?_⟩
        · rw [← Equiv.apply_symm_apply (tritEquiv (m + 1)) i₂]
          exact congrArg _ (σ.injective (h1.trans hb.symm))
        · rw [← Equiv.apply_symm_apply (tritEquiv (m + 1)) i₁]
          exact congrArg _ (σ.injective (h2.trans ha.symm))
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · left
        exact ⟨by rw [← ha, ← hx, Equiv.symm_apply_apply],
          by rw [← hb, ← hy, Equiv.symm_apply_apply]⟩
      · right
        exact ⟨by rw [← hb, ← hx, Equiv.symm_apply_apply],
          by rw [← ha, ← hy, Equiv.symm_apply_apply]⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · right
        refine ⟨?_, ?_⟩
        · rw [← Equiv.apply_symm_apply (tritEquiv (m + 1)) i₂]
          exact congrArg _ (σ.injective (h1.trans hb.symm))
        · rw [← Equiv.apply_symm_apply (tritEquiv (m + 1)) i₁]
          exact congrArg _ (σ.injective (h2.trans ha.symm))
      · left
        refine ⟨?_, ?_⟩
        · rw [← Equiv.apply_symm_apply (tritEquiv (m + 1)) i₁]
          exact congrArg _ (σ.injective (h1.trans ha.symm))
        · rw [← Equiv.apply_symm_apply (tritEquiv (m + 1)) i₂]
          exact congrArg _ (σ.injective (h2.trans hb.symm))
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · right
        exact ⟨by rw [← ha, ← hx, Equiv.symm_apply_apply],
          by rw [← hb, ← hy, Equiv.symm_apply_apply]⟩
      · left
        exact ⟨by rw [← hb, ← hx, Equiv.symm_apply_apply],
          by rw [← ha, ← hy, Equiv.symm_apply_apply]⟩
  have hnot_top : (σ x ≠ topState1 (m + 1) ∧ σ x ≠ topState2 (m + 1)) ↔
      (tritEquiv (m + 1) x ≠ i₁ ∧ tritEquiv (m + 1) x ≠ i₂) := by
    rcases hσ with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · have : σ x = topState1 (m + 1) := by rw [← ha, ← hx, Equiv.symm_apply_apply]
          exact h1 this
        · have : σ x = topState2 (m + 1) := by rw [← hb, ← hx, Equiv.symm_apply_apply]
          exact h2 this
      · rintro ⟨h1, h2⟩
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have := σ.injective (h.trans ha.symm)
          exact h1 (by rw [this, Equiv.apply_symm_apply])
        · have := σ.injective (h.trans hb.symm)
          exact h2 (by rw [this, Equiv.apply_symm_apply])
    · constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · have : σ x = topState2 (m + 1) := by rw [← ha, ← hx, Equiv.symm_apply_apply]
          exact h2 this
        · have : σ x = topState1 (m + 1) := by rw [← hb, ← hx, Equiv.symm_apply_apply]
          exact h1 this
      · rintro ⟨h1, h2⟩
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have := σ.injective (h.trans hb.symm)
          exact h2 (by rw [this, Equiv.apply_symm_apply])
        · have := σ.injective (h.trans ha.symm)
          exact h1 (by rw [this, Equiv.apply_symm_apply])
  have h12ne : i₁ ≠ i₂ := ne_of_lt h12
  by_cases hx1' : tritEquiv (m + 1) x = i₁
  · by_cases hy1' : tritEquiv (m + 1) y = i₁
    · have hne_p : ¬ ((tritEquiv (m + 1) x = i₁ ∧ tritEquiv (m + 1) y = i₂) ∨
          (tritEquiv (m + 1) x = i₂ ∧ tritEquiv (m + 1) y = i₁)) := by
        simp [hx1', hy1', h12ne]
      rw [ite_of_false' (fun h ↦ hne_p (hpair_iff.mp h)),
        ite_of_false' (fun h ↦ (hnot_top.mp ⟨h.1, h.2.1⟩).1 hx1'), hx1', hy1']
      exact (levelMatrix_apply_range matSwap (emb2 i₁ i₂ h12) 0 0).symm
    · by_cases hy2' : tritEquiv (m + 1) y = i₂
      · rw [ite_of_true' (hpair_iff.mpr (Or.inl ⟨hx1', hy2'⟩)), hx1', hy2']
        exact (levelMatrix_apply_range matSwap (emb2 i₁ i₂ h12) 0 1).symm
      · have hne_p : ¬ ((tritEquiv (m + 1) x = i₁ ∧ tritEquiv (m + 1) y = i₂) ∨
            (tritEquiv (m + 1) x = i₂ ∧ tritEquiv (m + 1) y = i₁)) := by
          simp [hx1', hy1', hy2', h12ne]
        rw [ite_of_false' (fun h ↦ hne_p (hpair_iff.mp h)),
          ite_of_false' (fun h ↦ (hnot_top.mp ⟨h.1, h.2.1⟩).1 hx1')]
        have hnot : tritEquiv (m + 1) y ∉ Set.range (emb2 i₁ i₂ h12) := by
          rintro ⟨a, ha⟩; fin_cases a
          · exact hy1' (ha.symm.trans hr1)
          · exact hy2' (ha.symm.trans hr2)
        rw [levelMatrix_apply_of_not_mem_right _ _ _ hnot,
          ite_of_false' (by rw [hx1']; exact Ne.symm hy1')]
  · by_cases hx2' : tritEquiv (m + 1) x = i₂
    · by_cases hy1' : tritEquiv (m + 1) y = i₁
      · rw [ite_of_true' (hpair_iff.mpr (Or.inr ⟨hx2', hy1'⟩)), hx2', hy1']
        exact (levelMatrix_apply_range matSwap (emb2 i₁ i₂ h12) 1 0).symm
      · by_cases hy2' : tritEquiv (m + 1) y = i₂
        · have hne_p : ¬ ((tritEquiv (m + 1) x = i₁ ∧ tritEquiv (m + 1) y = i₂) ∨
              (tritEquiv (m + 1) x = i₂ ∧ tritEquiv (m + 1) y = i₁)) := by
            simp [hx2', hy2', h12ne.symm]
          rw [ite_of_false' (fun h ↦ hne_p (hpair_iff.mp h)),
            ite_of_false' (fun h ↦ (hnot_top.mp ⟨h.1, h.2.1⟩).2 hx2'), hx2', hy2']
          exact (levelMatrix_apply_range matSwap (emb2 i₁ i₂ h12) 1 1).symm
        · have hne_p : ¬ ((tritEquiv (m + 1) x = i₁ ∧ tritEquiv (m + 1) y = i₂) ∨
              (tritEquiv (m + 1) x = i₂ ∧ tritEquiv (m + 1) y = i₁)) := by
            simp [hx2', hy1', hy2', h12ne.symm]
          rw [ite_of_false' (fun h ↦ hne_p (hpair_iff.mp h)),
            ite_of_false' (fun h ↦ (hnot_top.mp ⟨h.1, h.2.1⟩).2 hx2')]
          have hnot : tritEquiv (m + 1) y ∉ Set.range (emb2 i₁ i₂ h12) := by
            rintro ⟨a, ha⟩; fin_cases a
            · exact hy1' (ha.symm.trans hr1)
            · exact hy2' (ha.symm.trans hr2)
          rw [levelMatrix_apply_of_not_mem_right _ _ _ hnot,
            ite_of_false' (by rw [hx2']; exact Ne.symm hy2')]
    · have hne_p : ¬ ((tritEquiv (m + 1) x = i₁ ∧ tritEquiv (m + 1) y = i₂) ∨
          (tritEquiv (m + 1) x = i₂ ∧ tritEquiv (m + 1) y = i₁)) := by
        simp [hx1', hx2']
      rw [ite_of_false' (fun h ↦ hne_p (hpair_iff.mp h))]
      have hnt := hnot_top.mpr ⟨hx1', hx2'⟩
      have hnot : tritEquiv (m + 1) x ∉ Set.range (emb2 i₁ i₂ h12) := by
        rintro ⟨a, ha⟩; fin_cases a
        · exact hx1' (ha.symm.trans hr1)
        · exact hx2' (ha.symm.trans hr2)
      rw [levelMatrix_apply_of_not_mem_left _ _ hnot]
      by_cases hxy : x = y
      · subst hxy; simp [hnt]
      · simp [hnt, hxy, σ.injective.eq_iff, (tritEquiv (m + 1)).injective.eq_iff]

/-- Conjugating `ctrlMat m gateH` by a mover sending `x₁ ↦ topState0` and `{x₂, x₃} ↦ {topState1,
topState2}` gives `toTritMatrix (genHadamard i₁ i₂ i₃ h12 h23)` (using `1 ↔ 2` symmetry of
`matHadamard`). -/
theorem permGate_conj_ctrlMat_H {m : ℕ} (i₁ i₂ i₃ : Fin (3 ^ (m + 1))) (h12 : i₁ < i₂)
    (h23 : i₂ < i₃) (σ : Equiv.Perm (Fin (m + 1) → ZMod 3))
    (hσ1 : σ ((tritEquiv (m + 1)).symm i₁) = topState0 (m + 1))
    (hσ23 : (σ ((tritEquiv (m + 1)).symm i₂) = topState1 (m + 1) ∧
              σ ((tritEquiv (m + 1)).symm i₃) = topState2 (m + 1)) ∨
            (σ ((tritEquiv (m + 1)).symm i₂) = topState2 (m + 1) ∧
              σ ((tritEquiv (m + 1)).symm i₃) = topState1 (m + 1))) :
    (permGate σ⁻¹ : Matrix (Fin (m + 1) → ZMod 3) (Fin (m + 1) → ZMod 3) ℂ) *
        ctrlMat m (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
        (permGate σ : Matrix (Fin (m + 1) → ZMod 3) (Fin (m + 1) → ZMod 3) ℂ) =
      toTritMatrix (genHadamard i₁ i₂ i₃ h12 h23) := by
  -- Note: `matHadamard a b` is invariant under swapping 1 ↔ 2 on both `a` and `b`!
  have hH_sym : ∀ a b : Fin 3,
      matHadamard (if a = 0 then 0 else if a = 1 then 2 else 1)
                  (if b = 0 then 0 else if b = 1 then 2 else 1) = matHadamard a b := by
    intro a b; fin_cases a <;> fin_cases b <;>
      simp only [matHadamard_apply, Fin.isValue]
    all_goals
      first
      | rfl
      | (congr 1; norm_num;
         rw [show omega 1 ^ 4 = omega 1 ^ 3 * omega 1 by ring, omega_one_pow_three, one_mul])
  -- Map `Fin 3` to the 3 top states: `0 ↦ topState0`, and `(1, 2) ↦ (top1, top2)` or swapped
  let s : Fin 3 → Fin 3 := fun a ↦
    if σ ((tritEquiv (m + 1)).symm i₂) = topState1 (m + 1) then a
    else if a = 0 then 0 else if a = 1 then 2 else 1
  have hs_val : ∀ a : Fin 3,
      σ ((tritEquiv (m + 1)).symm (emb3 i₁ i₂ i₃ h12 h23 a)) =
        fun k : Fin (m + 1) ↦ if k.1 = m then ((s a).1 : ZMod 3) else 2 := by
    intro a
    rcases hσ23 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · fin_cases a <;> dsimp only <;> ext k
      · change σ ((tritEquiv (m + 1)).symm i₁) k = _; rw [hσ1]
        simp [topState0_apply, s, ha]
      · change σ ((tritEquiv (m + 1)).symm i₂) k = _; rw [ha]
        simp [topState1_apply, s, ha]
      · change σ ((tritEquiv (m + 1)).symm i₃) k = _; rw [hb]
        simp [topState2_apply, s, ha]
    · have hne : σ ((tritEquiv (m + 1)).symm i₂) ≠ topState1 (m + 1) := by
        rw [ha]; intro h; have := congrFun h (Fin.last m)
        simp only [topState1_apply, topState2_apply, Fin.val_last, Nat.add_sub_cancel,
            ↓reduceIte] at this
        exact absurd this (by decide)
      fin_cases a <;> dsimp only <;> ext k
      · change σ ((tritEquiv (m + 1)).symm i₁) k = _; rw [hσ1]
        simp [topState0_apply, s, hne]
      · change σ ((tritEquiv (m + 1)).symm i₂) k = _; rw [ha]
        simp [topState2_apply, s, hne]
      · change σ ((tritEquiv (m + 1)).symm i₃) k = _; rw [hb]
        simp [topState1_apply, s, hne]
  have hs_H : ∀ a b : Fin 3, matHadamard (s a) (s b) = matHadamard a b := fun a b ↦ by
    dsimp only [s]
    by_cases h : σ ((tritEquiv (m + 1)).symm i₂) = topState1 (m + 1)
    · rw [ite_of_true' h, ite_of_true' h]
    · rw [ite_of_false' h, ite_of_false' h]; exact hH_sym a b
  have htop_iff : ∀ u : Fin (m + 1) → ZMod 3,
      (∀ j : Fin m, u (Fin.castSucc j) = 2) ↔
        ∃ a : Fin 3, u = σ ((tritEquiv (m + 1)).symm (emb3 i₁ i₂ i₃ h12 h23 a)) := by
    intro u; constructor
    · intro hu
      have hsurj : ∃ a : Fin 3, ((s a).1 : ZMod 3) = u (Fin.last m) := by
        rcases hσ23 with ⟨ha, _⟩ | ⟨ha, _⟩
        · refine ⟨⟨(u (Fin.last m)).val, (u (Fin.last m)).val_lt⟩, ?_⟩
          simp [s, ha]
        · have hne : σ ((tritEquiv (m + 1)).symm i₂) ≠ topState1 (m + 1) := by
            rw [ha]; intro h; have := congrFun h (Fin.last m)
            simp only [topState1_apply, topState2_apply, Fin.val_last, Nat.add_sub_cancel,
            ↓reduceIte] at this
            exact absurd this (by decide)
          rcases zmod3_cases (u (Fin.last m)) with h0 | h1 | h2
          · exact ⟨0, by simp [s, hne, h0]⟩
          · exact ⟨2, by simp [s, hne, h1]⟩
          · exact ⟨1, by simp [s, hne, h2]⟩
      obtain ⟨a, ha⟩ := hsurj
      refine ⟨a, funext fun k ↦ ?_⟩
      rw [hs_val a]
      refine Fin.lastCases (by simp [ha]) (fun j ↦ by simp [show j.1 ≠ m by omega, hu j]) k
    · rintro ⟨a, rfl⟩ j
      rw [hs_val a]; simp [show j.1 ≠ m by omega]
  ext x y
  rw [permGate_conj_apply, ctrlMat_apply, toTritMatrix_apply, genHadamard_eq_levelMatrix]
  by_cases hx : tritEquiv (m + 1) x ∈ Set.range (emb3 i₁ i₂ i₃ h12 h23)
  · obtain ⟨a, ha⟩ := hx
    have hx_eq : σ x = σ ((tritEquiv (m + 1)).symm (emb3 i₁ i₂ i₃ h12 h23 a)) := by
      rw [ha, Equiv.symm_apply_apply]
    have hxc : ∀ j : Fin m, σ x (Fin.castSucc j) = 2 := (htop_iff (σ x)).mpr ⟨a, hx_eq⟩
    by_cases hy : tritEquiv (m + 1) y ∈ Set.range (emb3 i₁ i₂ i₃ h12 h23)
    · obtain ⟨b, hb⟩ := hy
      have hy_eq : σ y = σ ((tritEquiv (m + 1)).symm (emb3 i₁ i₂ i₃ h12 h23 b)) := by
        rw [hb, Equiv.symm_apply_apply]
      have hyc : ∀ j : Fin m, σ y (Fin.castSucc j) = 2 := (htop_iff (σ y)).mpr ⟨b, hy_eq⟩
      have hpref : ∀ j : Fin m, σ x (Fin.castSucc j) = σ y (Fin.castSucc j) :=
        fun j ↦ (hxc j).trans (hyc j).symm
      rw [ite_of_true' hpref, ite_of_true' hxc, ← ha, ← hb, levelMatrix_apply_range]
      have hH_val : (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)
            (fun _ ↦ σ x (Fin.last m)) (fun _ ↦ σ y (Fin.last m)) =
          matHadamard (tritEquiv 1 (fun _ ↦ σ x (Fin.last m)))
            (tritEquiv 1 (fun _ ↦ σ y (Fin.last m))) := by
        rw [gateH]; exact toTritMatrix_apply (n := 1) matHadamard _ _
      rw [hH_val, ← hs_H a b]
      congr 1
      · apply Fin.ext; rw [tritEquiv_one_val, hx_eq, hs_val a]
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt (s a).isLt]
      · apply Fin.ext; rw [tritEquiv_one_val, hy_eq, hs_val b]
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt (s b).isLt]
    · have hnotc : ¬ ∀ j : Fin m, σ y (Fin.castSucc j) = 2 := fun h ↦ by
        obtain ⟨b, hb⟩ := (htop_iff (σ y)).mp h
        have hyb : y = (tritEquiv (m + 1)).symm (emb3 i₁ i₂ i₃ h12 h23 b) := σ.injective hb
        exact hy ⟨b, by rw [hyb, Equiv.apply_symm_apply]⟩
      have hnp : ¬ ∀ j : Fin m, σ x (Fin.castSucc j) = σ y (Fin.castSucc j) :=
        fun h ↦ hnotc fun j ↦ (h j).symm.trans (hxc j)
      rw [ite_of_false' hnp, levelMatrix_apply_of_not_mem_right _ _ _ hy]
      have hne : tritEquiv (m + 1) x ≠ tritEquiv (m + 1) y := fun h ↦ hy (h ▸ ⟨a, ha⟩)
      rw [ite_of_false' hne]
  · have hnotc : ¬ ∀ j : Fin m, σ x (Fin.castSucc j) = 2 := fun h ↦ by
      obtain ⟨a, ha⟩ := (htop_iff (σ x)).mp h
      have hxa : x = (tritEquiv (m + 1)).symm (emb3 i₁ i₂ i₃ h12 h23 a) := σ.injective ha
      exact hx ⟨a, by rw [hxa, Equiv.apply_symm_apply]⟩
    rw [levelMatrix_apply_of_not_mem_left _ _ hx]
    by_cases hpref : ∀ j : Fin m, σ x (Fin.castSucc j) = σ y (Fin.castSucc j)
    · rw [ite_of_true' hpref, ite_of_false' hnotc]
      have hiff : σ x (Fin.last m) = σ y (Fin.last m) ↔
          tritEquiv (m + 1) x = tritEquiv (m + 1) y := by
        constructor
        · intro hl
          have hσxy : σ x = σ y := funext fun i ↦ Fin.lastCases hl hpref i
          rw [σ.injective hσxy]
        · intro h; rw [(tritEquiv (m + 1)).injective h]
      simp only [hiff]
    · rw [ite_of_false' hpref]
      have hne : tritEquiv (m + 1) x ≠ tritEquiv (m + 1) y := fun h ↦
        hpref fun j ↦ by rw [(tritEquiv (m + 1)).injective h]
      rw [ite_of_false' hne]

/-! ### Exact Single-Qutrit Algebraic Identities and 2-Qutrit `S ⊗ I_3` over `G_1` -/

/-- `H X^2 H^3 = Z^2`. -/
theorem gateH_mul_gateX_sq_mul_gateH_cube : gateH * gateX ^ 2 * gateH ^ 3 = gateZ ^ 2 := by
  have h1 := gateH_mul_gateX_mul_gateH_cube
  have h4 := gateH_pow_four
  calc gateH * gateX ^ 2 * gateH ^ 3
      = (gateH * gateX * gateH ^ 3) * (gateH * gateX * gateH ^ 3) := by
        simp only [sq, mul_assoc]
        have h31 : gateH ^ 3 * gateH = 1 := by simpa [pow_succ] using h4
        rw [← mul_assoc (gateH ^ 3) gateH, h31, one_mul]
    _ = gateZ * gateZ := by rw [h1]
    _ = gateZ ^ 2 := (sq gateZ).symm

/-- `Z^2 X^2 Z X = ω · I_3`. -/
theorem gateZ_sq_mul_X_sq_mul_Z_mul_X :
    ((gateZ ^ 2 * gateX ^ 2 * gateZ * gateX : QutritGate 1) :
        Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
      omega 1 • (1 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
  have h3 := omega_one_pow_three
  have hX2 : ((gateX ^ 2 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
      (permGate (permX ^ 2) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
    rw [gateX_eq_permGate, sq, sq, ← permGate_mul]
  have hZ2 : ((gateZ ^ 2 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
      Matrix.diagonal (fun x : Fin 1 → ZMod 3 ↦ omega 1 ^ (2 * (x 0).val)) := by
    rw [sq]
    ext x y
    change ((gateZ : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (gateZ : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)) x y = _
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp only [gateZ_apply, Matrix.diagonal_apply, ↓reduceIte]
      by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte, ← pow_add, two_mul]
      · simp [hxy]
    · intro z _ hz; simp [gateZ_apply, Ne.symm hz]
    · intro h; exact absurd (Finset.mem_univ x) h
  ext x y
  change (((gateZ ^ 2 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      ((gateX ^ 2 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (gateZ : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (gateX : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)) x y = _
  rw [hZ2, hX2, Matrix.mul_apply, Finset.sum_eq_single (permX y)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (permX y)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · simp only [Matrix.diagonal_apply, gateZ_apply, gateX_eq_permGate, permGate_apply,
          ↓reduceIte,
          mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        have hpx : permX ^ 2 * permX = 1 := by
          ext v i; fin_cases i
          change v 0 + 1 + 1 + 1 = v 0
          rw [show v 0 + 1 + 1 + 1 = v 0 + (3 : ZMod 3) by ring,
            show (3 : ZMod 3) = 0 by decide, add_zero]
        have hpx2 : (permX ^ 2) (permX y) = y := by
          have := congrFun (congrArg Equiv.toFun hpx) y; simpa [Equiv.Perm.mul_apply] using this
        rw [hpx2]
        by_cases hxy : x = y
        · subst hxy
          simp only [↓reduceIte, mul_one]
          have hmod : ∀ a : ZMod 3, omega 1 ^ (2 * a.val) * omega 1 ^ (a + 1).val = omega 1 := by
            intro a; rcases zmod3_cases a with rfl | rfl | rfl
            · simp [show (1 : ZMod 3).val = 1 from rfl]
            · calc omega 1 ^ (2 * 1) * omega 1 ^ 2 = omega 1 ^ 3 * omega 1 := by ring
                _ = omega 1 := by rw [h3, one_mul]
            · calc omega 1 ^ (2 * 2) * omega 1 ^ 0 = omega 1 ^ 3 * omega 1 := by ring
                _ = omega 1 := by rw [h3, one_mul]
          exact hmod (x 0)
        · simp [hxy]
      · intro z _ hz; simp [Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ x) h
    · intro z _ hz; simp [gateZ_apply, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz; simp [gateX_eq_permGate, permGate_apply, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Single-qutrit identity for `lem:TCHmw`: `S H S H S H^2 = (-ω) H`. -/
theorem gateS_mul_H_mul_S_mul_H_mul_S_mul_H_sq :
    (gateS : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (gateS : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (gateS : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      ((gateH ^ 2 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
      (-omega 1) • (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
  have h3 := omega_one_pow_three
  have h1 := one_add_omega_add_omega_sq
  have hω2 : omega 1 ^ 2 = -1 - omega 1 := by linear_combination h1
  have hpow : ∀ k : ℕ, omega 1 ^ k =
      if k % 3 = 0 then 1 else if k % 3 = 1 then omega 1 else -1 - omega 1 := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, h3, one_pow, one_mul]
    have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h01 | h2
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h01) with h0 | h1'
      · rw [show k % 3 = 0 by omega]; simp
      · rw [h1']; simp
    · rw [h2]; simp [hω2]
  have hH2 : ((gateH ^ 2 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
      -(gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
    simpa [SubmonoidClass.coe_pow] using gateH_sq
  rw [hH2]
  have hsum_vec : ∀ f : (Fin 1 → ZMod 3) → ℂ,
      ∑ z : Fin 1 → ZMod 3, f z = f (fun _ ↦ 0) + f (fun _ ↦ 1) + f (fun _ ↦ 2) := fun f ↦ by
    let e : ZMod 3 ≃ (Fin 1 → ZMod 3) :=
      { toFun := fun a _ ↦ a
        invFun := fun v ↦ v 0
        left_inv := fun _ ↦ rfl
        right_inv := fun v ↦ funext fun i ↦ by fin_cases i; rfl }
    rw [← Equiv.sum_comp e, show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp [e]; ring
  have hS_mul : ∀ (M : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (x y),
      ((gateS : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) * M) x y =
        (if x 0 = 2 then omega 1 else 1) * M x y := fun M x y ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [gateS, diagGate_apply]
    · intro z _ hz; simp [gateS_apply, Ne.symm hz]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hmul_S : ∀ (M : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (x y),
      (M * (gateS : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)) x y =
        M x y * (if y 0 = 2 then omega 1 else 1) := fun M x y ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp [gateS, diagGate_apply]
    · intro z _ hz; simp [gateS, diagGate_apply, hz]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hmul_negP12 : ∀ (M : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (x y),
      (M * -(gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)) x y =
        -M x (permP12 y) := fun M x y ↦ by
    rw [Matrix.mul_neg, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_eq_single (permP12 y)]
    · simp [gateP12_eq_permGate, permGate_apply]
    · intro z _ hz; simp [gateP12_eq_permGate, permGate_apply, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hH_entry : ∀ u v : Fin 1 → ZMod 3,
      (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) u v =
        (-omega 1 ^ 2 / lam) * omega 1 ^ ((u 0).val * (v 0).val) := fun u v ↦ by
    exact gateH_apply u v
  ext x y
  rw [hmul_negP12, hmul_S, Matrix.mul_apply, hsum_vec]
  simp only [hmul_S, hS_mul, Matrix.smul_apply, smul_eq_mul, hH_entry, permP12_apply]
  rcases zmod3_cases (x 0) with hx | hx | hx <;> rcases zmod3_cases (y 0) with hy | hy | hy
  all_goals
    simp only [hx, hy, show (0 : ZMod 3) ≠ 2 by decide, show (1 : ZMod 3) ≠ 2 by decide,
      show -(0 : ZMod 3) = 0 by decide, show -(1 : ZMod 3) = 2 by decide,
      show -(2 : ZMod 3) = 1 by decide, ↓reduceIte,
      show (0 : ZMod 3).val = 0 from rfl, show (1 : ZMod 3).val = 1 from rfl,
      show (2 : ZMod 3).val = 2 from rfl]
    field_simp [lam_ne_zero]
    rw [lam_eq_one_sub_omega]
    ring_nf
    simp only [hpow]
    norm_num
  all_goals ring

/-- Single-qutrit identity `(S X H)^3 = -I_3`. -/
theorem gateS_mul_X_mul_H_cube :
    ((gateS * gateX * gateH : QutritGate 1) :
        Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) ^ 3 =
      (-1 : ℂ) • (1 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
  have h3 := omega_one_pow_three
  have h1 := one_add_omega_add_omega_sq
  have hω2 : omega 1 ^ 2 = -1 - omega 1 := by linear_combination h1
  have hpow : ∀ k : ℕ, omega 1 ^ k =
      if k % 3 = 0 then 1 else if k % 3 = 1 then omega 1 else -1 - omega 1 := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, h3, one_pow, one_mul]
    have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h01 | h2
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h01) with h0 | h1'
      · rw [show k % 3 = 0 by omega]; simp
      · rw [h1']; simp
    · rw [h2]; simp [hω2]
  let A : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ := (gateS * gateX * gateH : QutritGate 1)
  have hA_unitary : Aᴴ * A = 1 := by
    simpa [A, Matrix.star_eq_conjTranspose] using (gateS * gateX * gateH : QutritGate 1).2.1
  have hH_entry : ∀ u v : Fin 1 → ZMod 3,
      (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) u v =
        (-omega 1 ^ 2 / lam) * omega 1 ^ ((u 0).val * (v 0).val) := fun u v ↦ by
    exact gateH_apply u v
  have hA_entry : ∀ x y : Fin 1 → ZMod 3,
      A x y = (if x 0 = 2 then omega 1 else 1) *
        (-omega 1 ^ 2 / lam * omega 1 ^ ((x 0 - 1).val * (y 0).val)) := fun x y ↦ by
    change (((gateS : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (gateX : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)) *
      (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)) x y = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (fun _ ↦ x 0 - 1)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · simp only [gateS_apply, gateX_eq_permGate, permGate_apply, ↓reduceIte, hH_entry]
        have heq : x = permX (fun _ ↦ x 0 - 1) := funext fun i ↦ by
          fin_cases i; rw [permX_apply]; change x 0 = x 0 - 1 + 1; ring
        rw [ite_of_true' heq, mul_one]
      · intro z _ hz; simp [gateS_apply, Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ x) h
    · intro z _ hz
      rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · have hne : x ≠ permX z := fun h ↦ hz (funext fun i ↦ by
          fin_cases i; have := congrFun h 0; rw [permX_apply] at this
          change z 0 = x 0 - 1; linear_combination -this)
        simp [gateX_eq_permGate, permGate_apply, hne]
      · intro w _ hw; simp [gateS_apply, Ne.symm hw]
      · intro h; exact absurd (Finset.mem_univ x) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_vec : ∀ f : (Fin 1 → ZMod 3) → ℂ,
      ∑ z : Fin 1 → ZMod 3, f z = f (fun _ ↦ 0) + f (fun _ ↦ 1) + f (fun _ ↦ 2) := fun f ↦ by
    let e : ZMod 3 ≃ (Fin 1 → ZMod 3) :=
      { toFun := fun a _ ↦ a
        invFun := fun v ↦ v 0
        left_inv := fun _ ↦ rfl
        right_inv := fun v ↦ funext fun i ↦ by fin_cases i; rfl }
    rw [← Equiv.sum_comp e, show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp [e]; ring
  have hsq : A * A = -Aᴴ := by
    ext x y
    rw [Matrix.mul_apply, hsum_vec, Matrix.neg_apply, Matrix.conjTranspose_apply]
    simp only [hA_entry, Complex.star_def, map_mul, map_div₀, map_neg, map_pow, conj_omega_one,
      apply_ite (starRingEnd ℂ), map_one]
    have hcl : starRingEnd ℂ lam = 1 - omega 1 ^ 2 := by
      rw [lam_eq_one_sub_omega, map_sub, map_one, conj_omega_one]
    rw [hcl]
    have hcl_ne : (1 - omega 1 ^ 2 : ℂ) ≠ 0 := by
      intro h; have := congrArg (starRingEnd ℂ) h
      simp only [map_sub, map_one, map_pow, conj_omega_one, map_zero] at this
      have h4 : (omega 1 ^ 2) ^ 2 = omega 1 := by linear_combination omega 1 * h3
      rw [h4] at this; exact lam_ne_zero (by rw [lam_eq_one_sub_omega]; exact this)
    have hcheck : ∀ a b : ZMod 3,
        (if a = 2 then omega 1 else 1) * (-omega 1 ^ 2 / lam * omega 1 ^ ((a - 1).val * 0)) *
          ((if (0 : ZMod 3) = 2 then omega 1 else 1) *
            (-omega 1 ^ 2 / lam * omega 1 ^ (((0 : ZMod 3) - 1).val * b.val))) +
        (if a = 2 then omega 1 else 1) * (-omega 1 ^ 2 / lam * omega 1 ^ ((a - 1).val * 1)) *
          ((if (1 : ZMod 3) = 2 then omega 1 else 1) *
            (-omega 1 ^ 2 / lam * omega 1 ^ (((1 : ZMod 3) - 1).val * b.val))) +
        (if a = 2 then omega 1 else 1) * (-omega 1 ^ 2 / lam * omega 1 ^ ((a - 1).val * 2)) *
          ((if (2 : ZMod 3) = 2 then omega 1 else 1) *
            (-omega 1 ^ 2 / lam * omega 1 ^ (((2 : ZMod 3) - 1).val * b.val))) =
        -((if b = 2 then omega 1 ^ 2 else 1) *
          (-((omega 1 ^ 2) ^ 2) / (1 - omega 1 ^ 2) *
            (omega 1 ^ 2) ^ ((b - 1).val * a.val))) := by
      intro a b
      rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl <;>
      · simp only [show (0 : ZMod 3) ≠ 2 by decide, show (1 : ZMod 3) ≠ 2 by decide,
          show (0 : ZMod 3) - 1 = 2 by decide, show (1 : ZMod 3) - 1 = 0 by decide,
          show (2 : ZMod 3) - 1 = 1 by decide, ↓reduceIte,
          show (0 : ZMod 3).val = 0 from rfl, show (1 : ZMod 3).val = 1 from rfl,
          show (2 : ZMod 3).val = 2 from rfl]
        field_simp [lam_ne_zero, hcl_ne]
        rw [lam_eq_one_sub_omega]
        ring_nf
        simp only [hpow]
        norm_num
        ring
    exact hcheck (x 0) (y 0)
  calc A ^ 3 = (A * A) * A := by rw [pow_succ, sq]
    _ = (-Aᴴ) * A := by rw [hsq]
    _ = -(Aᴴ * A) := Matrix.neg_mul _ _
    _ = (-1 : ℂ) • 1 := by rw [hA_unitary]; simp

/-- Explicit 2-qutrit circuit over `G_1 = {X, CX, CCX, H, Z}` implementing `S ⊗ I_3` (1 borrowed
ancilla for `n = 1` in `lem:w1lvl`): `(CZ_{01}^2 · CX_{01}^2 · CZ_{01} · CX_{01})^2 · Z_0`. -/
theorem gateS_two_qutrit_G1 :
    RepresentsBorrowed (cliffordCyclotomicGateSet 1) 1 1
      (ofTritMatrix (gateS : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)) := by
  let w0 : Fin 1 ↪ Fin 2 := wire1 (0 : Fin 2)
  let w1 : Fin 1 ↪ Fin 2 := wire1 (1 : Fin 2)
  let w01 : Fin 2 ↪ Fin 2 := wire2 (0 : Fin 2) 1 (by decide)
  let cH1 : PlacedQutritGate 2 := ⟨1, gateH, w1⟩
  let cCX : PlacedQutritGate 2 := ⟨2, gateCX, w01⟩
  let cZ0 : PlacedQutritGate 2 := ⟨1, gateT 1, w0⟩
  let cCZ : QutritCircuit 2 := [cH1, cCX, cH1, cH1, cH1]
  let cQuad : QutritCircuit 2 := cCZ ++ cCZ ++ [cCX, cCX] ++ cCZ ++ [cCX]
  let C : QutritCircuit 2 := cQuad ++ cQuad ++ [cZ0]
  have hcH1 : cH1.IsOver (cliffordCyclotomicGateSet 1) := by
    simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff, cH1]
  have hcCX : cCX.IsOver (cliffordCyclotomicGateSet 1) := by
    simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff, cCX]
  have hcZ0 : cZ0.IsOver (cliffordCyclotomicGateSet 1) := by
    simp [PlacedQutritGate.isOver_iff, mem_cliffordCyclotomicGateSet_iff, cZ0]
  have hcCZ : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) cCZ := by
    simp [cCZ, QutritCircuit.isOver_iff, hcH1, hcCX]
  have hcQuad : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) cQuad := by
    have h1 : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) [cCX, cCX] := by
      simp [QutritCircuit.isOver_iff, hcCX]
    have h2 : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) [cCX] := by
      simp [QutritCircuit.isOver_iff, hcCX]
    exact (((hcCZ.append hcCZ).append h1).append hcCZ).append h2
  have hOver : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) C :=
    (hcQuad.append hcQuad).append (by simp [QutritCircuit.isOver_iff, hcZ0])
  have hCX_mat : cCX.matrix = (permGate permCX : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) := by
    rw [PlacedQutritGate.matrix_eq]; dsimp [cCX]; rw [gateCX_eq_permGate, placeQutrit_permGate]
    congr 1; apply congrArg permGate; ext x i
    have hw : x ∘ w01 = x := funext fun j ↦ by fin_cases j <;> rfl
    have hc := congrFun (liftPerm_comp permCX w01 x) i
    rw [hw] at hc
    fin_cases i <;> exact hc
  have hCZ_mat : QutritCircuit.matrix cCZ =
      Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 1 ^ ((x 0).val * (x 1).val)) := by
    have hH3 : cH1.matrix * (cH1.matrix * cH1.matrix) =
        placeQutrit ((gateH ^ 3 : QutritGate 1) :
          Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) w1 := by
      simp only [cH1, PlacedQutritGate.matrix_eq, ← placeQutrit_mul]
      congr 1
      rw [show gateH ^ 3 = gateH * (gateH * gateH) by rw [pow_succ, sq, mul_assoc]]
      rfl
    simp only [cCZ, QutritCircuit.matrix_cons, QutritCircuit.matrix_nil, Matrix.mul_one]
    rw [← Matrix.mul_assoc cH1.matrix, hH3, hCX_mat]
    have hHa : ∀ a : ZMod 3,
        (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
          ((gateX ^ a.val : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
          ((gateH ^ 3 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
        ((gateZ ^ a.val : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := fun a ↦ by
      rcases zmod3_cases a with rfl | rfl | rfl
      · simp only [ZMod.val_zero, pow_zero, OneMemClass.coe_one, Matrix.mul_one]
        change ((gateH * gateH ^ 3 : QutritGate 1) :
          Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) = 1
        rw [← pow_succ', gateH_pow_four]; rfl
      · have h := congrArg Subtype.val gateH_mul_gateX_mul_gateH_cube
        simpa only [ZMod.val_one, pow_one, MulMemClass.coe_mul] using h
      · have h := congrArg Subtype.val gateH_mul_gateX_sq_mul_gateH_cube
        simpa only [show (2 : ZMod 3).val = 2 from rfl, MulMemClass.coe_mul] using h
    have hZ_pow : ∀ (k : ℕ) (u v : Fin 1 → ZMod 3),
        ((gateZ ^ k : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) u v =
          if u = v then omega 1 ^ (k * (u 0).val) else 0 := fun k ↦ by
      induction k with
      | zero => intro u v; simp [Matrix.one_apply]
      | succ k ih =>
        intro u v
        change (((gateZ ^ k : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
          (gateZ : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)) u v = _
        rw [Matrix.mul_apply, Finset.sum_eq_single v]
        · rw [ih, gateZ_apply, ite_of_true' rfl]
          by_cases huv : u = v
          · subst huv; simp only [↓reduceIte, ← pow_add, add_mul, one_mul]
          · simp [huv]
        · intro z _ hz; simp [gateZ_apply, hz]
        · intro h; exact absurd (Finset.mem_univ v) h
    ext x y
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rw [sum_fixed_prefix 1 x]
    · by_cases hx0 : x 0 = y 0
      · have hterm : ∀ t : Fin 1 → ZMod 3,
            cH1.matrix x (snocZ (fun j : Fin 1 ↦ x (Fin.castSucc j)) (t 0)) *
              ((permGate permCX : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) *
                placeQutrit ((gateH ^ 3 : QutritGate 1) :
                  Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) w1)
                (snocZ (fun j : Fin 1 ↦ x (Fin.castSucc j)) (t 0)) y =
            (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (fun _ ↦ x 1) t *
              (((gateX ^ (x 0).val : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
                ((gateH ^ 3 : QutritGate 1) :
                  Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)) t (fun _ ↦ y 1) := fun t ↦ by
          have hc1 : cH1.matrix x (snocZ (fun j : Fin 1 ↦ x (Fin.castSucc j)) (t 0)) =
              (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (fun _ ↦ x 1) t := by
            rw [PlacedQutritGate.matrix_eq]; dsimp [cH1]; rw [placeQutrit_apply]
            have hcond : ∀ i : Fin 2, (∀ a : Fin 1, w1 a ≠ i) →
                x i = snocZ (fun j : Fin 1 ↦ x (Fin.castSucc j)) (t 0) i := fun i hi ↦ by
              fin_cases i
              · exact (snocZ_castSucc (fun j : Fin 1 ↦ x (Fin.castSucc j)) (t 0) 0).symm
              · exact absurd rfl (hi 0)
            rw [ite_of_true' hcond]
            have h1 : x ∘ w1 = fun _ ↦ x 1 := rfl
            have h2 : snocZ (fun j : Fin 1 ↦ x (Fin.castSucc j)) (t 0) ∘ w1 = t :=
              funext fun a ↦ by
                fin_cases a
                exact snocZ_last (fun j : Fin 1 ↦ x (Fin.castSucc j)) (t 0)
            rw [h1, h2]
          rw [hc1]; congr 1
          rw [Matrix.mul_apply, Matrix.mul_apply]
          let st : Fin 2 → ZMod 3 := snocZ (fun j : Fin 1 ↦ x (Fin.castSucc j)) (t 0)
          rw [Finset.sum_eq_single (permCX⁻¹ st),
            Finset.sum_eq_single (fun _ : Fin 1 ↦ t 0 - x 0)]
          · have hst0 : st 0 = x 0 :=
              snocZ_castSucc (fun j : Fin 1 ↦ x (Fin.castSucc j)) (t 0) 0
            have hst1 : st 1 = t 0 :=
              snocZ_last (fun j : Fin 1 ↦ x (Fin.castSucc j)) (t 0)
            have hinv0 : permCX⁻¹ st 0 = x 0 := hst0
            have hinv1 : permCX⁻¹ st 1 = t 0 - x 0 := by
              change st 1 - st 0 = t 0 - x 0; rw [hst0, hst1]
            have hcond2 : ∀ i : Fin 2, (∀ a : Fin 1, w1 a ≠ i) →
                permCX⁻¹ st i = y i := fun i hi ↦ by
              fin_cases i
              · exact hinv0.trans hx0
              · exact absurd rfl (hi 0)
            rw [permGate_apply, ite_of_true' (perm_apply_inv_self permCX st).symm, one_mul,
              placeQutrit_apply, ite_of_true' hcond2]
            have hXp : ((gateX ^ (x 0).val : QutritGate 1) :
                Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) t (fun _ ↦ t 0 - x 0) = 1 := by
              rcases zmod3_cases (x 0) with h0 | h1 | h2
              · simp [h0, Matrix.one_apply, funext_iff]
              · simp only [h1, ZMod.val_one, pow_one, gateX_eq_permGate, permGate_apply]
                rw [ite_of_true' (funext fun i ↦ by
                  fin_cases i; rw [permX_apply]; change t 0 = t 0 - 1 + 1; ring)]
              · simp only [h2, show (2 : ZMod 3).val = 2 from rfl, sq, gateX_eq_permGate,
                  ← permGate_mul, permGate_apply]
                rw [ite_of_true' (funext fun i ↦ by
                  fin_cases i; simp [Equiv.Perm.mul_apply, permX_apply]; ring)]
            rw [hXp, one_mul]
            have ha1 : permCX⁻¹ st ∘ w1 = fun _ ↦ t 0 - x 0 :=
              funext fun a ↦ by fin_cases a; exact hinv1
            have ha2 : y ∘ w1 = fun _ ↦ y 1 := rfl
            rw [ha1, ha2]
          · intro u _ hu
            have hXp0 : ((gateX ^ (x 0).val : QutritGate 1) :
                Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) t u = 0 := by
              rcases zmod3_cases (x 0) with h0 | h1 | h2
              · have hne : t ≠ u := fun h ↦ hu (funext fun i ↦ by
                  fin_cases i; dsimp only; change u 0 = t 0 - x 0; rw [h, h0, sub_zero])
                simp [h0, hne]
              · have hne : t ≠ permX u := fun h ↦ hu (funext fun i ↦ by
                  fin_cases i; have := congrFun h 0
                  rw [permX_apply] at this; change u 0 = t 0 - x 0; rw [h1]
                  linear_combination -this)
                simp only [h1, ZMod.val_one, pow_one, gateX_eq_permGate, permGate_apply,
                  ite_of_false' hne]
              · have hne : t ≠ (permX * permX) u := fun h ↦ hu (funext fun i ↦ by
                  fin_cases i; have := congrFun h 0
                  simp [Equiv.Perm.mul_apply, permX_apply] at this
                  change u 0 = t 0 - x 0; rw [h2]; linear_combination -this)
                simp only [h2, show (2 : ZMod 3).val = 2 from rfl, sq, gateX_eq_permGate,
                  ← permGate_mul, permGate_apply, ite_of_false' hne]
            rw [hXp0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro z _ hz
            have hne : st ≠ permCX z := fun h ↦ hz (by rw [h, perm_inv_apply_self])
            rw [permGate_apply, ite_of_false' hne, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hterm]
        rw [← Matrix.mul_apply, ← Matrix.mul_assoc, hHa (x 0), hZ_pow, Matrix.diagonal_apply]
        have hxy : x = y ↔ (fun _ : Fin 1 ↦ x 1) = (fun _ : Fin 1 ↦ y 1) :=
          ⟨fun h ↦ funext fun _ ↦ congrFun h 1, fun h ↦ funext fun i ↦ by
            fin_cases i
            · exact hx0
            · exact congrFun h 0⟩
        simp only [hxy]
      · have hzero : ∀ t : Fin 1 → ZMod 3,
            ((permGate permCX : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) *
              placeQutrit ((gateH ^ 3 : QutritGate 1) :
                Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) w1)
              (snocZ (fun j : Fin 1 ↦ x (Fin.castSucc j)) (t 0)) y = 0 := fun t ↦ by
          rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hz : snocZ (fun j : Fin 1 ↦ x (Fin.castSucc j)) (t 0) = permCX z
          · have hz0 : z 0 = x 0 := by
              have h0 := congrFun hz 0
              have hs0 : snocZ (fun j : Fin 1 ↦ x (Fin.castSucc j)) (t 0) 0 = x 0 :=
                snocZ_castSucc (fun j : Fin 1 ↦ x (Fin.castSucc j)) (t 0) 0
              rw [hs0] at h0; exact h0.symm
            have hnot : ¬ ∀ i : Fin 2, (∀ a : Fin 1, w1 a ≠ i) → z i = y i := fun h ↦
              hx0 (hz0.symm.trans (h 0 fun a ha ↦ by
                fin_cases a; exact absurd (congrArg Fin.val ha) (by decide)))
            rw [placeQutrit_apply, ite_of_false' hnot, mul_zero]
          · rw [permGate_apply, ite_of_false' hz, zero_mul]
        simp_rw [hzero, mul_zero, Finset.sum_const_zero]
        have hne : x ≠ y := fun h ↦ hx0 (congrFun h 0)
        simp [hne]
    · intro z hz
      rw [PlacedQutritGate.matrix_eq]; dsimp [cH1]
      have hnot : ¬ ∀ i : Fin 2, (∀ a : Fin 1, w1 a ≠ i) → x i = z i := fun h ↦
        hz fun j ↦ by
          fin_cases j
          exact h 0 fun a ha ↦ by fin_cases a; exact absurd (congrArg Fin.val ha) (by decide)
      rw [placeQutrit_apply, ite_of_false' hnot, zero_mul]
  have hQuad_mat : QutritCircuit.matrix cQuad =
      Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 1 ^ ((x 0).val * (x 0).val)) := by
    have h3 := omega_one_pow_three
    have hpow : ∀ k : ℕ, omega 1 ^ k = omega 1 ^ (k % 3) := fun k ↦ by
      conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, h3, one_pow, one_mul]
    simp only [cQuad, QutritCircuit.matrix_append, QutritCircuit.matrix_cons,
      QutritCircuit.matrix_nil, Matrix.mul_one, hCZ_mat, hCX_mat]
    ext x y
    let D : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ :=
      Matrix.diagonal (fun v : Fin 2 → ZMod 3 ↦ omega 1 ^ ((v 0).val * (v 1).val))
    let P : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ := permGate permCX
    change (D * D * (P * P) * D * P) x y = _
    have hP3 : permCX * permCX * permCX = 1 := by
      ext v i; fin_cases i
      · simp [Equiv.Perm.mul_apply, permCX_apply]
      · simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, permCX_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        change v 1 + v 0 + v 0 + v 0 = v 1
        rw [show v 1 + v 0 + v 0 + v 0 = v 1 + v 0 * (3 : ZMod 3) by ring,
          show (3 : ZMod 3) = 0 by decide, mul_zero, add_zero]
    have hD_left : ∀ (M : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) u v, (D * M) u v =
        omega 1 ^ ((u 0).val * (u 1).val) * M u v := fun M u v ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single u]
      · simp [D]
      · intro z _ hz; simp [D, Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ u) h
    have hP_right : ∀ (M : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) u v,
        (M * P) u v = M u (permCX v) := fun M u v ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single (permCX v)]
      · simp [P, permGate_apply]
      · intro z _ hz; simp [P, permGate_apply, hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [show D * D * (P * P) * D * P = D * (D * (((P * P) * D) * P)) by
      simp only [Matrix.mul_assoc]]
    rw [hD_left, hD_left, hP_right, Matrix.mul_apply, Finset.sum_eq_single (permCX y)]
    · have hP2 : (P * P) x (permCX y) = if x = y then 1 else 0 := by
        rw [hP_right]; simp only [P, permGate_apply]
        have h3y : permCX (permCX (permCX y)) = y := by
          have := congrFun (congrArg Equiv.toFun hP3) y
          simpa [Equiv.Perm.mul_apply] using this
        rw [h3y]
      have hDval : D (permCX y) (permCX y) =
          omega 1 ^ (((permCX y) 0).val * ((permCX y) 1).val) := by
        simp [D]
      rw [hP2, hDval, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, one_mul, permCX_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have hmod : ∀ a b : ZMod 3,
            omega 1 ^ (a.val * b.val) * (omega 1 ^ (a.val * b.val) *
              omega 1 ^ (a.val * (b + a).val)) = omega 1 ^ (a.val * a.val) := by
          intro a b
          rw [← pow_add, ← pow_add, hpow, hpow (a.val * a.val)]
          congr 1; revert a b; decide
        exact hmod (x 0) (x 1)
      · simp [hxy]
    · intro z _ hz; simp [D, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine representsBorrowed_iff.mpr ⟨C, hOver, circuitRepresentsBorrowed_iff.mpr ?_⟩
  rw [toTritMatrix_ofTritMatrix]
  simp only [C, QutritCircuit.matrix_append, QutritCircuit.matrix_singleton, hQuad_mat]
  have hZ0_mat : cZ0.matrix =
      Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 1 ^ (x 0).val) := by
    ext x y
    rw [PlacedQutritGate.matrix_eq]; dsimp [cZ0]
    rw [placeQutrit_apply, Matrix.diagonal_apply]
    have hcond : (∀ i : Fin 2, (∀ a : Fin 1, w0 a ≠ i) → x i = y i) ↔ x 1 = y 1 := by
      constructor
      · intro h; exact h 1 fun a ha ↦ by
          fin_cases a; exact absurd (congrArg Fin.val ha) (by decide)
      · intro h i hi; fin_cases i
        · exact absurd rfl (hi 0)
        · exact h
    by_cases h1 : x 1 = y 1
    · rw [ite_of_true' (hcond.mpr h1), gateT_one_eq_gateZ, gateZ_apply]
      have hxy : x = y ↔ (x ∘ w0) = (y ∘ w0) :=
        ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by
          fin_cases i
          · exact congrFun h 0
          · exact h1⟩
      simp only [hxy, Function.comp_apply, w0, wire1_apply]
    · rw [ite_of_false' (fun h ↦ h1 (hcond.mp h)),
        ite_of_false' (fun h ↦ h1 (congrFun h 1))]
  rw [hZ0_mat]
  have h3 := omega_one_pow_three
  have hpow : ∀ k : ℕ, omega 1 ^ k = omega 1 ^ (k % 3) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, h3, one_pow, one_mul]
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single y, Matrix.mul_apply, Finset.sum_eq_single x]
  · simp only [Matrix.diagonal_apply, ↓reduceIte, placeQutrit_apply]
    have hcond : (∀ i : Fin 2, (∀ a : Fin 1, Fin.castAddEmb 1 a ≠ i) → x i = y i) ↔
        x 1 = y 1 := by
      constructor
      · intro h; exact h 1 fun a ha ↦ by
          fin_cases a; exact absurd (congrArg Fin.val ha) (by decide)
      · intro h i hi; fin_cases i
        · exact absurd rfl (hi 0)
        · exact h
    by_cases hxy : x = y
    · subst hxy
      rw [ite_of_true' rfl, ite_of_true' (hcond.mpr rfl), gateS, diagGate_apply, ite_of_true' rfl]
      change omega 1 ^ ((x 0).val * (x 0).val) * omega 1 ^ ((x 0).val * (x 0).val) *
          omega 1 ^ (x 0).val = if x 0 = 2 then omega 1 else 1
      rcases zmod3_cases (x 0) with h0 | h1 | h2
      · simp [h0, show (0 : ZMod 3) ≠ 2 by decide]
      · simp only [h1, show (1 : ZMod 3) ≠ 2 by decide, ↓reduceIte,
          show (1 : ZMod 3).val = 1 from rfl]
        simpa [pow_succ, sq] using h3
      · simp only [h2, ↓reduceIte, show (2 : ZMod 3).val = 2 from rfl]
        rw [← pow_add, ← pow_add, hpow]; norm_num
    · rw [ite_of_false' hxy, mul_zero, zero_mul]
      by_cases h1 : x 1 = y 1
      · rw [ite_of_true' (hcond.mpr h1), gateS, diagGate_apply]
        have hne0 : (x ∘ Fin.castAddEmb 1) ≠ (y ∘ Fin.castAddEmb 1) := fun h ↦
          hxy (funext fun i ↦ by
            fin_cases i
            · exact congrFun h 0
            · exact h1)
        rw [ite_of_false' hne0]
      · rw [ite_of_false' (fun h ↦ h1 (hcond.mp h))]
  · intro z _ hz; simp [Matrix.diagonal_apply, Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ x) h
  · intro z _ hz; simp [Matrix.diagonal_apply, hz]
  · intro h; exact absurd (Finset.mem_univ y) h


end

end Papers.arxiv_2405_08136
