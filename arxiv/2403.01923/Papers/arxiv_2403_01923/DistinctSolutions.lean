module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. G. Karthick Babu, Ranjan Bera, B. Sury,
   "Linear Congruences and a Conjecture of Bibak", arXiv:2403.01923,
   https://arxiv.org/abs/2403.01923. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01923.Preliminaries
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Distinct Solutions, Schönemann's Theorem, and Exponential Product Lemma

This module formalizes two results used in the ordered- and distinct-solution parts of the paper,
working entirely under standard Lean axioms:

1. The Bibak–Kapron–Srinivasan counting theorem (`distinctSolutionCount_of_subset_sum_coprime`)
   for distinct solutions of a linear congruence whose proper nonempty subset sums of coefficients
   are coprime to the modulus, together with Schönemann's 1839 prime-modulus specialization
   (`distinctSolutionCount_prime_zero`), proved via a permutation-stabilizer sign-sum identity.
2. The cyclotomic exponential product identity (`prod_one_sub_expChar_X`,
   `prod_range_one_sub_expChar_X`, and `prod_one_sub_mul_expChar`) factoring
   $\prod_{j=1}^n (1 - z e(jam/n)) = (1 - z^{n/d})^d$ where $d = \gcd(am, n)$.

## Main declarations

* `Papers.«arxiv-2403.01923».descFactorial_sub_one_eq_prod_Ico`: falling factorial as a product over
  `Finset.Ico 1 k`.
* `Papers.«arxiv-2403.01923».distinctSolutionCount_of_subset_sum_coprime`: Bibak–Kapron–Srinivasan
  formula for $D_n(b; a_1, \dots, a_k)$.
* `Papers.«arxiv-2403.01923».distinctSolutionCount_prime_zero`: Schönemann's theorem modulo a prime.
* `Papers.«arxiv-2403.01923».prod_one_sub_expChar_X`,
  `Papers.«arxiv-2403.01923».prod_range_one_sub_expChar_X`,
  `Papers.«arxiv-2403.01923».prod_one_sub_mul_expChar`: polynomial and scalar forms of the
  exponential root-of-unity product identity.
-/

public section

namespace Papers.arxiv_2403_01923

open Finset

/-! ### Falling Factorial Identity -/

/-- For $n > 0$ and $k \ge 1$, the integer cast of $(n - 1)^{\underline{k - 1}}$ equals the product
$\prod_{j = 1}^{k - 1} (n - j)$ in $\mathbb{Z}$ (including the vanishing case $n < k$). -/
theorem descFactorial_sub_one_eq_prod_Ico {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    (Nat.descFactorial (n - 1) (k - 1) : ℤ) = ∏ j ∈ Finset.Ico 1 k, ((n : ℤ) - j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 1 + (m + 1) - 1 = (1 + m - 1) + 1 by omega, Nat.descFactorial_succ,
      show 1 + (m + 1) = (1 + m) + 1 by omega,
      Finset.prod_Ico_succ_top (by omega : 1 ≤ 1 + m)]
    push_cast
    rw [ih, mul_comm]
    by_cases hle : m + 1 ≤ n
    · congr 1
      have hsub : ((n - 1 - (1 + m - 1) : ℕ) : ℤ) = (n : ℤ) - ((1 + m : ℕ) : ℤ) := by omega
      exact hsub
    · have hm : n < 1 + m := by omega
      have h0 : n - 1 - (1 + m - 1) = 0 := by omega
      have hmem : n ∈ Finset.Ico 1 (1 + m) := Finset.mem_Ico.mpr ⟨hn, hm⟩
      have hprod0 : (∏ j ∈ Finset.Ico 1 (1 + m), ((n : ℤ) - j)) = 0 :=
        Finset.prod_eq_zero hmem (by simp)
      rw [h0, Nat.cast_zero, hprod0, zero_mul, zero_mul]

/-! ### Cycle-Stabilizer Sign-Sum and Theorem 2.3 (BKS19) -/

private lemma sum_sign_stabilizer_eq_ite_injective {k n : ℕ} (x : Fin k → ZMod n) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ x ∘ σ = x),
        (Equiv.Perm.sign σ : ℤ) =
      if Function.Injective x then 1 else 0 := by
  classical
  by_cases hinj : Function.Injective x
  · rw [ite_eq_left hinj]
    have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ x ∘ σ = x) = {1} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ Equiv.ext fun i ↦ hinj (congrFun h i), fun h ↦ by subst h; rfl⟩
    rw [hfilt, Finset.sum_singleton, map_one, Units.val_one]
  · rw [ite_eq_right hinj]
    obtain ⟨i, j, hxij, hne⟩ : ∃ i j : Fin k, x i = x j ∧ i ≠ j := by
      by_contra! h
      exact hinj h
    let τ : Equiv.Perm (Fin k) := Equiv.swap i j
    have hxτ : x ∘ τ = x := by
      ext u
      dsimp only [Function.comp_apply, τ]
      by_cases hui : u = i
      · subst hui; rw [Equiv.swap_apply_left]; exact hxij.symm
      · by_cases huj : u = j
        · subst huj; rw [Equiv.swap_apply_right]; exact hxij
        · rw [Equiv.swap_apply_of_ne_of_ne hui huj]
    have hτsign : (Equiv.Perm.sign τ : ℤ) = -1 := by
      rw [Equiv.Perm.sign_swap hne]
      rfl
    have hτsq : τ * τ = 1 := Equiv.swap_mul_self i j
    let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ x ∘ σ = x)
    have hinv : ∑ σ ∈ S, (Equiv.Perm.sign σ : ℤ) = ∑ σ ∈ S, -(Equiv.Perm.sign σ : ℤ) := by
      refine Finset.sum_nbij' (fun σ ↦ σ * τ) (fun σ ↦ σ * τ) ?_ ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        calc x ∘ (σ * τ) = (x ∘ σ) ∘ τ := rfl
          _ = x ∘ τ := by rw [hσ]
          _ = x := hxτ
      · intro σ hσ
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        calc x ∘ (σ * τ) = (x ∘ σ) ∘ τ := rfl
          _ = x ∘ τ := by rw [hσ]
          _ = x := hxτ
      · intro σ _; rw [mul_assoc, hτsq, mul_one]
      · intro σ _; rw [mul_assoc, hτsq, mul_one]
      · intro σ _
        rw [map_mul, Units.val_mul, hτsign, mul_neg_one, neg_neg]
    rw [Finset.sum_neg_distrib] at hinv
    change ∑ σ ∈ S, (Equiv.Perm.sign σ : ℤ) = 0
    linarith

private lemma sum_sign_mul_card_fixed_eq {k n : ℕ} [NeZero n]
    (P : (Fin k → ZMod n) → Prop) [DecidablePred P] :
    (∑ x : Fin k → ZMod n, if P x ∧ Function.Injective x then (1 : ℤ) else 0) =
      ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℤ) * (#{x : Fin k → ZMod n | P x ∧ x ∘ σ = x} : ℤ) := by
  classical
  have hlhs : (∑ x : Fin k → ZMod n, if P x ∧ Function.Injective x then (1 : ℤ) else 0) =
      ∑ x : Fin k → ZMod n,
        ∑ σ : Equiv.Perm (Fin k),
          if P x ∧ x ∘ σ = x then (Equiv.Perm.sign σ : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hPx : P x
    · have hinner : (∑ σ : Equiv.Perm (Fin k),
          if P x ∧ x ∘ σ = x then (Equiv.Perm.sign σ : ℤ) else 0) =
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ x ∘ σ = x),
            (Equiv.Perm.sign σ : ℤ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp [hPx]
      rw [hinner, sum_sign_stabilizer_eq_ite_injective]
      simp [hPx]
    · simp [hPx]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp

private def permOrbitSetoid {k : ℕ} (σ : Equiv.Perm (Fin k)) : Setoid (Fin k) where
  r := σ.SameCycle
  iseqv := ⟨Equiv.Perm.SameCycle.refl σ, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

private noncomputable def orbitCount {k : ℕ} (σ : Equiv.Perm (Fin k)) : ℕ :=
  Nat.card (Quotient (permOrbitSetoid σ))

private noncomputable def orbitEquivFin {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Quotient (permOrbitSetoid σ) ≃ Fin (orbitCount σ) :=
  Finite.equivFinOfCardEq rfl

private noncomputable def orbitMap {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    Fin (orbitCount σ) :=
  orbitEquivFin σ (Quotient.mk (permOrbitSetoid σ) i)

private lemma orbitMap_surjective {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Function.Surjective (orbitMap σ) := fun o ↦ by
  obtain ⟨q, hq⟩ := (orbitEquivFin σ).surjective o
  refine Quotient.inductionOn q (fun i hi ↦ ⟨i, hi⟩) hq

private lemma orbitMap_eq_iff {k : ℕ} (σ : Equiv.Perm (Fin k)) (i j : Fin k) :
    orbitMap σ i = orbitMap σ j ↔ σ.SameCycle i j := by
  dsimp only [orbitMap]
  rw [(orbitEquivFin σ).apply_eq_iff_eq]
  exact Quotient.eq (r := permOrbitSetoid σ)

private lemma orbitMap_comp_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    orbitMap σ (σ i) = orbitMap σ i :=
  (orbitMap_eq_iff σ (σ i) i).mpr (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)

private lemma fixed_perm_zpow_apply {k n : ℕ} {σ : Equiv.Perm (Fin k)} {x : Fin k → ZMod n}
    (hx : x ∘ σ = x) (r : ℤ) (y : Fin k) :
    x ((σ ^ r) y) = x y := by
  induction r using Int.induction_on generalizing y with
  | zero => simp
  | succ r ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
    calc x ((σ ^ r) (σ y)) = x (σ y) := ih (σ y)
      _ = x y := congrFun hx y
  | pred r ih =>
    have h1 := ih (σ⁻¹ y)
    have hinv : x (σ⁻¹ y) = x y := by
      have := congrFun hx (σ⁻¹ y)
      simpa using this.symm
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    exact h1.trans hinv

private lemma orbitCount_pos {k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin k)) :
    0 < orbitCount σ := by
  have : Nonempty (Fin (orbitCount σ)) := ⟨orbitMap σ ⟨0, hk⟩⟩
  exact Fin.pos_iff_nonempty.mpr this

private lemma card_fixed_perm_eq_pow {k n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin k)) :
    #{x : Fin k → ZMod n | x ∘ σ = x} = n ^ orbitCount σ := by
  classical
  let e : (Fin (orbitCount σ) → ZMod n) ≃ {x : Fin k → ZMod n // x ∘ σ = x} :=
    { toFun := fun f ↦ ⟨fun i ↦ f (orbitMap σ i), by
        ext i
        dsimp only [Function.comp_apply]
        rw [orbitMap_comp_perm]⟩
      invFun := fun x o ↦
        let i := Classical.choose (orbitMap_surjective σ o)
        x.1 i
      left_inv := fun f ↦ funext fun o ↦ by
        dsimp only
        rw [Classical.choose_spec (orbitMap_surjective σ o)]
      right_inv := fun x ↦ Subtype.ext (funext fun i ↦ by
        dsimp only
        set j := Classical.choose (orbitMap_surjective σ (orbitMap σ i))
        have hj : orbitMap σ j = orbitMap σ i :=
          Classical.choose_spec (orbitMap_surjective σ (orbitMap σ i))
        obtain ⟨r, hr⟩ := (orbitMap_eq_iff σ j i).mp hj
        rw [← hr]
        exact (fixed_perm_zpow_apply x.2 r j).symm) }
  rw [← Fintype.card_subtype (fun x : Fin k → ZMod n ↦ x ∘ σ = x), ← Fintype.card_congr e,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma card_fixed_perm_sol_eq_linearCongruenceCount {k n : ℕ} [NeZero n]
    (a : Fin k → ℤ) (b : ℤ) (σ : Equiv.Perm (Fin k))
    [DecidablePred (IsLinearCongruenceSol (n := n) a b)] :
    #{x : Fin k → ZMod n | IsLinearCongruenceSol a b x ∧ x ∘ σ = x} =
      linearCongruenceCount n b (fun o : Fin (orbitCount σ) ↦
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ orbitMap σ i = o), a i) := by
  classical
  let m := orbitCount σ
  let aOrb : Fin m → ℤ := fun o ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ orbitMap σ i = o), a i
  rw [linearCongruenceCount_eq_card]
  let invVal : {x : Fin k → ZMod n // IsLinearCongruenceSol a b x ∧ x ∘ σ = x} →
      Fin m → ZMod n :=
    fun x o ↦ x.1 (Classical.choose (orbitMap_surjective σ o))
  have hinv_eq : ∀ (x : {x : Fin k → ZMod n // IsLinearCongruenceSol a b x ∧ x ∘ σ = x})
      (i : Fin k), invVal x (orbitMap σ i) = x.1 i := fun x i ↦ by
    dsimp only [invVal]
    set j := Classical.choose (orbitMap_surjective σ (orbitMap σ i))
    have hj : orbitMap σ j = orbitMap σ i :=
      Classical.choose_spec (orbitMap_surjective σ (orbitMap σ i))
    obtain ⟨r, hr⟩ := (orbitMap_eq_iff σ j i).mp hj
    rw [← hr]
    exact (fixed_perm_zpow_apply x.2.2 r j).symm
  let e : {y : Fin m → ZMod n // IsLinearCongruenceSol aOrb b y} ≃
      {x : Fin k → ZMod n // IsLinearCongruenceSol a b x ∧ x ∘ σ = x} :=
    { toFun := fun y ↦ ⟨fun i ↦ y.1 (orbitMap σ i), by
        have hxσ : (fun i ↦ y.1 (orbitMap σ i)) ∘ σ = fun i ↦ y.1 (orbitMap σ i) := by
          ext i; dsimp only [Function.comp_apply]; rw [orbitMap_comp_perm]
        refine ⟨?_, hxσ⟩
        rw [isLinearCongruenceSol_def]
        have hsum : (∑ i : Fin k, (a i : ZMod n) * y.1 (orbitMap σ i)) =
            ∑ o : Fin m, (aOrb o : ZMod n) * y.1 o := by
          calc ∑ i : Fin k, (a i : ZMod n) * y.1 (orbitMap σ i)
              = ∑ o : Fin m, ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ orbitMap σ i = o),
                  (a i : ZMod n) * y.1 (orbitMap σ i) := by
                symm
                exact Finset.sum_fiberwise Finset.univ (orbitMap σ)
                  (fun i ↦ (a i : ZMod n) * y.1 (orbitMap σ i))
            _ = ∑ o : Fin m, (aOrb o : ZMod n) * y.1 o := by
                refine Finset.sum_congr rfl fun o _ ↦ ?_
                have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ orbitMap σ i = o),
                      (a i : ZMod n) * y.1 (orbitMap σ i) =
                    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ orbitMap σ i = o),
                      (a i : ZMod n) * y.1 o := by
                  refine Finset.sum_congr rfl fun i hi ↦ ?_
                  rw [(Finset.mem_filter.mp hi).2]
                rw [hcongr, ← Finset.sum_mul, ← Int.cast_sum]
        exact hsum.trans y.2⟩
      invFun := fun x ↦ ⟨invVal x, by
        rw [isLinearCongruenceSol_def]
        have hback : ∑ o : Fin m, (aOrb o : ZMod n) * invVal x o =
            ∑ i : Fin k, (a i : ZMod n) * x.1 i := by
          symm
          calc ∑ i : Fin k, (a i : ZMod n) * x.1 i
              = ∑ o : Fin m, ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ orbitMap σ i = o),
                  (a i : ZMod n) * x.1 i := by
                symm
                exact Finset.sum_fiberwise Finset.univ (orbitMap σ)
                  (fun i ↦ (a i : ZMod n) * x.1 i)
            _ = ∑ o : Fin m, (aOrb o : ZMod n) * invVal x o := by
                refine Finset.sum_congr rfl fun o _ ↦ ?_
                have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ orbitMap σ i = o),
                      (a i : ZMod n) * x.1 i =
                    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ orbitMap σ i = o),
                      (a i : ZMod n) * invVal x o := by
                  refine Finset.sum_congr rfl fun i hi ↦ ?_
                  rw [← hinv_eq x i, (Finset.mem_filter.mp hi).2]
                rw [hcongr, ← Finset.sum_mul, ← Int.cast_sum]
        exact hback.trans x.2.1⟩
      left_inv := fun y ↦ Subtype.ext (funext fun o ↦ by
        dsimp only [invVal]
        rw [Classical.choose_spec (orbitMap_surjective σ o)])
      right_inv := fun x ↦ Subtype.ext (funext fun i ↦ hinv_eq x i) }
  rw [← Fintype.card_subtype (fun x : Fin k → ZMod n ↦ IsLinearCongruenceSol a b x ∧ x ∘ σ = x),
    ← Fintype.card_subtype (fun y : Fin m → ZMod n ↦ IsLinearCongruenceSol aOrb b y),
    ← Fintype.card_congr e]

private lemma sum_sign_orbit_pow_sub_one {k n : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℤ) * (n : ℤ) ^ (orbitCount σ - 1) =
      (Nat.descFactorial (n - 1) (k - 1) : ℤ) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have h1 := sum_sign_mul_card_fixed_eq (k := k) (n := n) (fun _ ↦ True)
  have hlhs : (∑ x : Fin k → ZMod n, if True ∧ Function.Injective x then (1 : ℤ) else 0) =
      (Nat.descFactorial n k : ℤ) := by
    have hcard : #{x : Fin k → ZMod n | Function.Injective x} = Nat.descFactorial n k := by
      have e : {x : Fin k → ZMod n // Function.Injective x} ≃ (Fin k ↪ ZMod n) :=
        ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Fintype.card_subtype (fun x : Fin k → ZMod n ↦ Function.Injective x),
        Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, ZMod.card]
    simp_rw [true_and, ← hcard, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  have hrhs : (∑ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : ℤ) * (#{x : Fin k → ZMod n | True ∧ x ∘ σ = x} : ℤ)) =
      (n : ℤ) * ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℤ) * (n : ℤ) ^ (orbitCount σ - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hfilt : #{x : Fin k → ZMod n | True ∧ x ∘ σ = x} =
        #{x : Fin k → ZMod n | x ∘ σ = x} := by
      simp only [true_and]
    rw [hfilt, card_fixed_perm_eq_pow, Nat.cast_pow]
    have hpos : 1 ≤ orbitCount σ := orbitCount_pos hk σ
    conv_lhs =>
      arg 2
      rw [← Nat.sub_add_cancel hpos, pow_succ']
    ring
  rw [hlhs, hrhs] at h1
  have hdesc : (Nat.descFactorial n k : ℤ) = (n : ℤ) * (Nat.descFactorial (n - 1) (k - 1) : ℤ) := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 1 + n' = n' + 1 by ring, show 1 + k' = k' + 1 by ring, Nat.add_sub_cancel,
      Nat.add_sub_cancel, Nat.succ_descFactorial_succ]
    push_cast
    ring
  rw [hdesc] at h1
  have hn0 : (n : ℤ) ≠ 0 := by positivity
  exact mul_left_cancel₀ hn0 h1.symm

private lemma orbitCount_eq_one_iff {k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin k)) :
    orbitCount σ = 1 ↔ if k = 1 then True else σ.cycleType = {k} := by
  classical
  have hsub : orbitCount σ = 1 ↔ Subsingleton (Fin (orbitCount σ)) := by
    rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_fin]
    have hpos : 1 ≤ orbitCount σ := orbitCount_pos hk σ
    exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h hpos⟩
  have hsame : Subsingleton (Fin (orbitCount σ)) ↔ ∀ x y : Fin k, σ.SameCycle x y := by
    constructor
    · intro h x y
      exact (orbitMap_eq_iff σ x y).mp (Subsingleton.elim (orbitMap σ x) (orbitMap σ y))
    · intro h
      refine ⟨fun o₁ o₂ ↦ ?_⟩
      obtain ⟨x, rfl⟩ := orbitMap_surjective σ o₁
      obtain ⟨y, rfl⟩ := orbitMap_surjective σ o₂
      exact (orbitMap_eq_iff σ x y).mpr (h x y)
  rw [hsub, hsame]
  split_ifs with hk1
  · subst hk1
    simp only [iff_true]
    intro x y
    exact ⟨0, Subsingleton.elim _ _⟩
  · have hk2 : 2 ≤ k := by omega
    constructor
    · intro h
      have hsupp : ∀ x : Fin k, σ x ≠ x := by
        intro x hfix
        obtain ⟨y, hy⟩ : ∃ y : Fin k, y ≠ x :=
          ⟨if x.1 = 0 then ⟨1, hk2⟩ else ⟨0, hk⟩, by
            intro heq
            by_cases hx0 : x.1 = 0
            · have := congrArg Fin.val heq; simp only [hx0, ↓reduceIte] at this; omega
            · have := congrArg Fin.val heq; simp only [hx0, ↓reduceIte] at this; omega⟩
        obtain ⟨m, hm⟩ := h x y
        have hfixm : ∀ t : ℤ, (σ ^ t) x = x := fun t ↦ by
          induction t using Int.induction_on with
          | zero => simp
          | succ t ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hfix, ih]
          | pred t ih =>
            have hinv : σ⁻¹ x = x := by
              conv_lhs => rw [← hfix]
              simp
            rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]
        exact hy (hm.symm.trans (hfixm m))
      have hcyc : σ.IsCycle := ⟨⟨0, hk⟩, hsupp ⟨0, hk⟩, fun y _ ↦ h ⟨0, hk⟩ y⟩
      have hsupp_univ : σ.support = Finset.univ := by
        ext x
        simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
        exact hsupp x
      rw [hcyc.cycleType, hsupp_univ, Finset.card_univ, Fintype.card_fin]
    · intro hcyc x y
      have hcard1 : σ.cycleType.card = 1 := by rw [hcyc, Multiset.card_singleton]
      have hcy : σ.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp hcard1
      have hsupp_card : σ.support.card = k := by
        rw [← Equiv.Perm.sum_cycleType, hcyc, Multiset.sum_singleton]
      have hsupp_univ : σ.support = Finset.univ :=
        Finset.eq_univ_of_card σ.support (by rwa [Fintype.card_fin])
      have hx : σ x ≠ x := Equiv.Perm.mem_support.mp (hsupp_univ ▸ Finset.mem_univ x)
      have hy : σ y ≠ y := Equiv.Perm.mem_support.mp (hsupp_univ ▸ Finset.mem_univ y)
      exact hcy.sameCycle hx hy

private lemma sign_of_orbitCount_eq_one {k : ℕ} (hk : 1 ≤ k) {σ : Equiv.Perm (Fin k)}
    (h1 : orbitCount σ = 1) :
    (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ (k - 1) := by
  rw [orbitCount_eq_one_iff hk] at h1
  split_ifs at h1 with hk1
  · subst hk1
    rw [Subsingleton.elim σ 1, map_one, Units.val_one, Nat.sub_self, pow_zero]
  · rw [Equiv.Perm.sign_of_cycleType, h1, Multiset.sum_singleton, Multiset.card_singleton]
    have hpow : (-1 : ℤˣ) ^ (k + 1) = (-1 : ℤˣ) ^ (k - 1) := by
      rw [show k + 1 = (k - 1) + 2 by omega, pow_add, neg_one_sq, mul_one]
    rw [hpow, Units.val_pow_eq_pow_val]
    rfl

private lemma card_orbitCount_eq_one {k : ℕ} (hk : 1 ≤ k) :
    #{σ : Equiv.Perm (Fin k) | orbitCount σ = 1} = (k - 1).factorial := by
  classical
  have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ orbitCount σ = 1) =
      if k = 1 then Finset.univ else
        Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ σ.cycleType = {k}) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, orbitCount_eq_one_iff hk]
    split_ifs <;> simp
  rw [hfilt]
  split_ifs with hk1
  · subst hk1; simp
  · have hk2 : 2 ≤ k := by omega
    rw [Equiv.Perm.card_of_cycleType_singleton hk2 (by simp), Fintype.card_fin,
      Nat.choose_self, mul_one]

/-- **Bibak–Kapron–Srinivasan distinct-solutions formula** (pairwise distinct linear
congruence count): for $n > 0$,
$k \ge 1$, and coefficients $a_1, \dots, a_k \in \mathbb{Z}$ such that every nonempty proper subset
sum $\sum_{i \in I} a_i$ ($\emptyset \ne I \subsetneq \{1, \dots, k\}$) is coprime to $n$,
$$D_n(b; a_1, \dots, a_k) = \begin{cases}
(-1)^k (k - 1)! + (n - 1)^{\underline{k - 1}}, & \text{if } (\sum_i a_i, n) \nmid b,\\
(-1)^{k - 1} (k - 1)! \bigl((\sum_i a_i, n) - 1\bigr) + (n - 1)^{\underline{k - 1}},
  & \text{if } (\sum_i a_i, n) \mid b.
\end{cases}$$ -/
theorem distinctSolutionCount_of_subset_sum_coprime {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (a : Fin k → ℤ) (b : ℤ)
    (hcop : ∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ →
      Nat.Coprime (∑ i ∈ I, a i).natAbs n) :
    (distinctSolutionCount n b a : ℤ) =
      if ¬ (Int.gcd (∑ i, a i) n : ℤ) ∣ b then
        (-1 : ℤ) ^ k * ((k - 1).factorial : ℤ) + (Nat.descFactorial (n - 1) (k - 1) : ℤ)
      else
        (-1 : ℤ) ^ (k - 1) * ((k - 1).factorial : ℤ) * ((Int.gcd (∑ i, a i) n : ℤ) - 1) +
          (Nat.descFactorial (n - 1) (k - 1) : ℤ) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hcount : (distinctSolutionCount n b a : ℤ) =
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
        (linearCongruenceCount n b (fun o : Fin (orbitCount σ) ↦
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ orbitMap σ i = o), a i) : ℤ) := by
    rw [distinctSolutionCount_eq_card, Finset.card_filter, Nat.cast_sum]
    have h0 := sum_sign_mul_card_fixed_eq (k := k) (n := n) (IsLinearCongruenceSol a b)
    have hswap : (∑ x : Fin k → ZMod n,
        if IsLinearCongruenceSol a b x ∧ Function.Injective x then (1 : ℤ) else 0) =
        ∑ x : Fin k → ZMod n,
          ((if Function.Injective x ∧ IsLinearCongruenceSol a b x then 1 else 0 : ℕ) : ℤ) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h1 : IsLinearCongruenceSol a b x <;> by_cases h2 : Function.Injective x <;>
        simp [h2]
    rw [← hswap, h0]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [card_fixed_perm_sol_eq_linearCongruenceCount (n := n) a b σ]
  set g := Int.gcd (∑ i, a i) n
  have horbit_multi : ∀ σ : Equiv.Perm (Fin k), 1 < orbitCount σ →
      linearCongruenceCount n b (fun o : Fin (orbitCount σ) ↦
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ orbitMap σ i = o), a i) =
        n ^ (orbitCount σ - 1) := by
    intro σ hm
    let m := orbitCount σ
    let aOrb : Fin m → ℤ := fun o ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ orbitMap σ i = o), a i
    let o0 : Fin m := ⟨0, by omega⟩
    let o1 : Fin m := ⟨1, hm⟩
    have ho_ne : o1 ≠ o0 := by simp [o0, o1, Fin.ext_iff]
    have hℓ : coeffModGcd n aOrb = 1 := by
      rw [← Nat.dvd_one]
      let I : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ orbitMap σ i = o0)
      have hI_ne : I.Nonempty := by
        obtain ⟨i, hi⟩ := orbitMap_surjective σ o0
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      have hI_nu : I ≠ Finset.univ := by
        intro hI
        obtain ⟨i, hi⟩ := orbitMap_surjective σ o1
        have him : i ∈ I := by rw [hI]; exact Finset.mem_univ i
        have hi0 : orbitMap σ i = o0 := (Finset.mem_filter.mp him).2
        exact ho_ne (hi.symm.trans hi0)
      have hcopI := hcop I hI_ne hI_nu
      have hdvd1 : coeffModGcd n aOrb ∣ (∑ i ∈ I, a i).natAbs :=
        Int.natCast_dvd.mp (coeffModGcd_dvd_coeff n aOrb o0)
      have hdvd2 : coeffModGcd n aOrb ∣ n := coeffModGcd_dvd_left n aOrb
      rw [← hcopI.gcd_eq_one]
      exact Nat.dvd_gcd hdvd1 hdvd2
    have hm1 : 1 ≤ m := by omega
    have hdvd1b : (coeffModGcd n aOrb : ℤ) ∣ b := by
      rw [hℓ, Nat.cast_one]
      exact one_dvd b
    rw [linearCongruenceCount_of_dvd hn hm1 hdvd1b, hℓ, one_mul]
  have horbit_one : ∀ σ : Equiv.Perm (Fin k), orbitCount σ = 1 →
      linearCongruenceCount n b (fun o : Fin (orbitCount σ) ↦
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ orbitMap σ i = o), a i) =
        if (g : ℤ) ∣ b then g else 0 := by
    intro σ hm
    let m := orbitCount σ
    let aOrb : Fin m → ℤ := fun o ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ orbitMap σ i = o), a i
    have hcoeff : ∀ o : Fin m, aOrb o = ∑ i, a i := by
      intro o
      have hsub : Subsingleton (Fin m) := by
        rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_fin]; exact hm.le
      have hfilt : Finset.univ.filter (fun i : Fin k ↦ orbitMap σ i = o) = Finset.univ :=
        Finset.filter_true_of_mem fun i _ ↦ Subsingleton.elim _ o
      dsimp [aOrb]
      rw [hfilt]
    have hℓ : coeffModGcd n aOrb = g := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd ?_ (coeffModGcd_dvd_left n aOrb)
        have hd0 := Int.natCast_dvd.mp (coeffModGcd_dvd_coeff n aOrb ⟨0, by omega⟩)
        rwa [hcoeff ⟨0, by omega⟩] at hd0
      · rw [dvd_coeffModGcd_iff]
        refine ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _), fun o ↦ ?_⟩
        rw [hcoeff o]
        exact Int.gcd_dvd_left _ _
    by_cases hgb : (g : ℤ) ∣ b
    · rw [ite_eq_left hgb, linearCongruenceCount_of_dvd hn (by omega) (hℓ ▸ hgb), hℓ, hm,
        Nat.sub_self, pow_zero, mul_one]
    · rw [ite_eq_right hgb, linearCongruenceCount_eq_zero_of_not_dvd (hℓ ▸ hgb)]
  have hsplit : (distinctSolutionCount n b a : ℤ) =
      (∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℤ) * (n : ℤ) ^ (orbitCount σ - 1)) +
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ orbitCount σ = 1),
        (Equiv.Perm.sign σ : ℤ) * ((if (g : ℤ) ∣ b then (g : ℤ) else 0) - 1) := by
    rw [hcount, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rcases Nat.lt_trichotomy (orbitCount σ) 1 with h0 | h1 | hgt
    · exact absurd h0 (not_lt_of_ge (orbitCount_pos hk σ))
    · rw [horbit_one σ h1, ite_eq_left h1, h1, Nat.sub_self, pow_zero]
      split_ifs <;> push_cast <;> ring
    · rw [horbit_multi σ hgt, ite_eq_right (ne_of_gt hgt), Nat.cast_pow, add_zero]
  rw [hsplit, sum_sign_orbit_pow_sub_one hn hk]
  have hsingle : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ orbitCount σ = 1),
      (Equiv.Perm.sign σ : ℤ) * ((if (g : ℤ) ∣ b then (g : ℤ) else 0) - 1)) =
      (-1 : ℤ) ^ (k - 1) * ((k - 1).factorial : ℤ) *
        ((if (g : ℤ) ∣ b then (g : ℤ) else 0) - 1) := by
    have hcongr : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ orbitCount σ = 1),
        (Equiv.Perm.sign σ : ℤ) * ((if (g : ℤ) ∣ b then (g : ℤ) else 0) - 1) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ orbitCount σ = 1),
        (-1 : ℤ) ^ (k - 1) * ((if (g : ℤ) ∣ b then (g : ℤ) else 0) - 1) := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [sign_of_orbitCount_eq_one hk (Finset.mem_filter.mp hσ).2]
    rw [hcongr, Finset.sum_const, card_orbitCount_eq_one hk, nsmul_eq_mul]
    ring
  rw [hsingle]
  by_cases hgb : (g : ℤ) ∣ b
  · rw [ite_eq_right (not_not.mpr hgb), ite_eq_left hgb]
    ring
  · rw [ite_eq_left hgb, ite_eq_right hgb]
    have hpow : (-1 : ℤ) ^ k = -((-1 : ℤ) ^ (k - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
      ring
    rw [hpow]
    ring

/-- **Schönemann's Theorem (1839)**: for a prime $p$, $k \ge 1$, and coefficients
$a_1, \dots, a_k \in \mathbb{Z}$ with $p \mid \sum_{i=1}^k a_i$ and $p \nmid \sum_{i \in I} a_i$
for every nonempty proper subset $\emptyset \ne I \subsetneq \{1, \dots, k\}$,
$$D_p(0; a_1, \dots, a_k) = (-1)^{k-1} (k-1)! (p - 1) + \prod_{j=1}^{k-1} (p - j).$$ -/
theorem distinctSolutionCount_prime_zero {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (a : Fin k → ℤ) (hsum : (p : ℤ) ∣ ∑ i, a i)
    (hproper : ∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ → ¬ (p : ℤ) ∣ ∑ i ∈ I, a i) :
    (distinctSolutionCount p 0 a : ℤ) =
      (-1 : ℤ) ^ (k - 1) * ((k - 1).factorial : ℤ) * ((p : ℤ) - 1) +
        ∏ j ∈ Finset.Ico 1 k, ((p : ℤ) - j) := by
  have hcop : ∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ →
      Nat.Coprime (∑ i ∈ I, a i).natAbs p := fun I hIne hInu ↦ by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hproper I hIne hInu (Int.ofNat_dvd_left.mpr hdvd)
  have hthm := distinctSolutionCount_of_subset_sum_coprime hp.pos hk a 0 hcop
  have hgcd : Int.gcd (∑ i, a i) p = p := by
    apply Nat.dvd_antisymm
    · exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
    · exact Int.dvd_gcd hsum (dvd_refl (p : ℤ))
  have hdvd0 : (Int.gcd (∑ i, a i) p : ℤ) ∣ 0 := dvd_zero _
  rw [ite_eq_right (not_not.mpr hdvd0), hgcd, descFactorial_sub_one_eq_prod_Ico hp.pos hk] at hthm
  exact hthm

/-! ### Exponential Product Identity (Lemma 8) -/

/-- **Exponential root-of-unity product identity** (`Finset.range` polynomial form): for $n > 0$,
$a, m \in \mathbb{Z}$, and $d = \gcd(am, n)$,
$$\prod_{j=0}^{n-1} \bigl(1 - e(jam/n) X\bigr) = (1 - X^{n/d})^d \in \mathbb{C}[X].$$ -/
theorem prod_range_one_sub_expChar_X {n : ℕ} (hn : 0 < n) (a m : ℤ) :
    ∏ j ∈ Finset.range n,
        (1 - Polynomial.C (expChar ((j * a * m : ℝ) / n)) * Polynomial.X) =
      (1 - Polynomial.X ^ (n / Int.gcd (a * m) n)) ^ Int.gcd (a * m) n := by
  set d := Int.gcd (a * m) n
  have hd_dvd_n : d ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_n hn
  set q := n / d
  have hdq : d * q = n := Nat.mul_div_cancel' hd_dvd_n
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hdq ▸ hn.ne'))
  set r : ℤ := (a * m) / (d : ℤ)
  have hr_eq : (d : ℤ) * r = a * m := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have hcop : IsCoprime r (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hmul : d * Int.gcd r q = d := by
      have hgm := Int.gcd_mul_left (d : ℤ) r (q : ℤ)
      rw [Int.natAbs_natCast] at hgm
      calc d * Int.gcd r q = Int.gcd ((d : ℤ) * r) ((d : ℤ) * (q : ℤ)) := hgm.symm
        _ = d := by rw [hr_eq, show (d : ℤ) * (q : ℤ) = (n : ℤ) by exact_mod_cast hdq]
    exact Nat.eq_of_mul_eq_mul_left hd_pos (hmul.trans (mul_one d).symm)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / q))
  have hζ_prim : IsPrimitiveRoot ζ q :=
    Complex.isPrimitiveRoot_exp_of_isCoprime r q hq_pos.ne' hcop
  have hexp_pow : ∀ j : ℕ, expChar ((j * a * m : ℝ) / n) = ζ ^ j := fun j ↦ by
    rw [expChar_def, ← Complex.exp_nat_mul]
    congr 1
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hndq : (n : ℂ) = (d : ℂ) * (q : ℂ) := by exact_mod_cast hdq.symm
    have ham : (a : ℂ) * (m : ℂ) = (d : ℂ) * (r : ℂ) := by exact_mod_cast hr_eq.symm
    push_cast
    rw [hndq, show (j : ℂ) * (a : ℂ) * (m : ℂ) = (j : ℂ) * ((a : ℂ) * (m : ℂ)) by ring, ham]
    field_simp
  simp_rw [hexp_pow]
  have hperiod : ∀ u v : ℕ, ζ ^ (u * q + v) = ζ ^ v := fun u v ↦ by
    rw [pow_add, pow_mul', hζ_prim.pow_eq_one, one_pow, one_mul]
  have hsplit : (∏ j ∈ Finset.range n, (1 - Polynomial.C (ζ ^ j) * Polynomial.X)) =
      (∏ v ∈ Finset.range q, (1 - Polynomial.C (ζ ^ v) * Polynomial.X)) ^ d := by
    have hbij : ∏ j ∈ Finset.range (d * q), (1 - Polynomial.C (ζ ^ j) * Polynomial.X) =
        ∏ p ∈ Finset.range d ×ˢ Finset.range q,
          (1 - Polynomial.C (ζ ^ (p.1 * q + p.2)) * Polynomial.X) := by
      refine Finset.prod_nbij' (fun j ↦ (j / q, j % q)) (fun p ↦ p.1 * q + p.2) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨Nat.div_lt_of_lt_mul (mul_comm d q ▸ hj), Nat.mod_lt j hq_pos⟩
      · intro p hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rw [Finset.mem_range]
        nlinarith
      · intro j _
        dsimp only
        rw [mul_comm (j / q) q, Nat.div_add_mod]
      · intro p hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        ext
        · dsimp only; rw [mul_comm p.1 q, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt hp.2, add_zero]
        · dsimp only; rw [mul_comm p.1 q, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2]
      · intro j _
        dsimp only
        rw [mul_comm (j / q) q, Nat.div_add_mod]
    rw [← hdq, hbij]
    have hcongr : ∏ p ∈ Finset.range d ×ˢ Finset.range q,
          (1 - Polynomial.C (ζ ^ (p.1 * q + p.2)) * Polynomial.X) =
        ∏ p ∈ Finset.range d ×ˢ Finset.range q,
          (1 - Polynomial.C (ζ ^ p.2) * Polynomial.X) := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [hperiod]
    rw [hcongr, Finset.prod_product]
    dsimp only
    rw [Finset.prod_const, Finset.card_range]
  rw [hsplit]
  congr 1
  have hroots :
      (Finset.range q).image (fun v : ℕ ↦ ζ ^ v) = Polynomial.nthRootsFinset q (1 : ℂ) := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      rw [Finset.mem_image] at hw
      rcases hw with ⟨v, _, rfl⟩
      rw [Polynomial.mem_nthRootsFinset hq_pos, ← pow_mul, mul_comm, pow_mul,
        hζ_prim.pow_eq_one, one_pow]
    · rw [Finset.card_image_of_injOn (fun u hu v hv huv ↦
        hζ_prim.pow_inj (Finset.mem_range.mp hu) (Finset.mem_range.mp hv) huv),
        Finset.card_range, hζ_prim.card_nthRootsFinset]
  have hXpow : (Polynomial.X ^ q - 1 : Polynomial ℂ) =
      ∏ v ∈ Finset.range q, (Polynomial.X - Polynomial.C (ζ ^ v)) := by
    rw [Polynomial.X_pow_sub_one_eq_prod hq_pos hζ_prim, ← hroots, Finset.prod_image]
    intro u hu v hv huv
    exact hζ_prim.pow_inj (Finset.mem_range.mp hu) (Finset.mem_range.mp hv) huv
  have hrev_lhs : (Polynomial.X ^ q - 1 : Polynomial ℂ).reverse = 1 - Polynomial.X ^ q := by
    simpa using Polynomial.reverse_X_pow_sub_C (R := ℂ) q 1
  have hrev_rhs : (∏ v ∈ Finset.range q, (Polynomial.X - Polynomial.C (ζ ^ v))).reverse =
      ∏ v ∈ Finset.range q, (1 - Polynomial.C (ζ ^ v) * Polynomial.X) := by
    have hmonic : ∀ p ∈ ((Finset.range q).val.map fun v ↦ Polynomial.X - Polynomial.C (ζ ^ v)),
        p.Monic := by
      intro p hp
      rcases Multiset.mem_map.mp hp with ⟨v, _, rfl⟩
      exact Polynomial.monic_X_sub_C _
    have hrm := Polynomial.reverse_multiset_prod_of_monic hmonic
    rw [Finset.prod, Finset.prod, hrm, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun v _ ↦ ?_)
    simpa using Polynomial.reverse_X_pow_sub_C (R := ℂ) 1 (ζ ^ v)
  rw [← hrev_rhs, ← hXpow, hrev_lhs]

/-- **Exponential root-of-unity product identity** (`Finset.Icc` polynomial form):
for $n > 0$, $a, m \in \mathbb{Z}$, and $d = \gcd(am, n)$,
$$\prod_{j=1}^n \bigl(1 - e(jam/n) X\bigr) = (1 - X^{n/d})^d \in \mathbb{C}[X].$$ -/
theorem prod_one_sub_expChar_X {n : ℕ} (hn : 0 < n) (a m : ℤ) :
    ∏ j ∈ Finset.Icc (1 : ℤ) n,
        (1 - Polynomial.C (expChar ((j * a * m : ℝ) / n)) * Polynomial.X) =
      (1 - Polynomial.X ^ (n / Int.gcd (a * m) n)) ^ Int.gcd (a * m) n := by
  have hbij : ∏ j ∈ Finset.Icc (1 : ℤ) n,
        (1 - Polynomial.C (expChar ((j * a * m : ℝ) / n)) * Polynomial.X) =
      ∏ j ∈ Finset.range n,
        (1 - Polynomial.C (expChar ((j * a * m : ℝ) / n)) * Polynomial.X) := by
    refine Finset.prod_nbij' (fun j : ℤ ↦ if j = n then 0 else j.toNat)
      (fun r : ℕ ↦ if r = 0 then (n : ℤ) else (r : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      split_ifs <;> omega
    · intro r hr
      rw [Finset.mem_range] at hr
      rw [Finset.mem_Icc]
      split_ifs <;> omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      split_ifs with hjn <;> omega
    · intro r hr
      rw [Finset.mem_range] at hr
      split_ifs with hr0 <;> omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      split_ifs with hjn
      · subst hjn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        have harg : ((n : ℤ) * a * m : ℝ) / n = ((a * m : ℤ) : ℝ) := by
          push_cast; field_simp
        rw [harg, expChar_intCast, show ((0 : ℕ) * a * m : ℝ) / n = 0 by simp, expChar_zero]
      · have hto : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hto]
  rw [hbij]
  exact prod_range_one_sub_expChar_X hn a m

/-- Scalar evaluation of the exponential root-of-unity product identity (`Finset.Icc` form):
for $n > 0$, $a, m \in \mathbb{Z}$, $z \in \mathbb{C}$, and $d = \gcd(am, n)$,
$$\prod_{j=1}^n \bigl(1 - z\,e(jam/n)\bigr) = (1 - z^{n/d})^d.$$ -/
theorem prod_one_sub_mul_expChar {n : ℕ} (hn : 0 < n) (a m : ℤ) (z : ℂ) :
    ∏ j ∈ Finset.Icc (1 : ℤ) n, (1 - z * expChar ((j * a * m : ℝ) / n)) =
      (1 - z ^ (n / Int.gcd (a * m) n)) ^ Int.gcd (a * m) n := by
  have hev := congrArg (Polynomial.eval z) (prod_one_sub_expChar_X hn a m)
  rw [Polynomial.eval_prod] at hev
  have hlhs : (∏ j ∈ Finset.Icc (1 : ℤ) n, (1 - z * expChar ((j * a * m : ℝ) / n))) =
      ∏ j ∈ Finset.Icc (1 : ℤ) n,
        Polynomial.eval z (1 - Polynomial.C (expChar ((j * a * m : ℝ) / n)) * Polynomial.X) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, mul_comm]
  rw [hlhs, hev, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X]

/-- Scalar evaluation of the exponential root-of-unity product identity (`Finset.range` form):
for $n > 0$, $a, m \in \mathbb{Z}$, $z \in \mathbb{C}$, and $d = \gcd(am, n)$,
$$\prod_{j=0}^{n-1} \bigl(1 - z\,e(jam/n)\bigr) = (1 - z^{n/d})^d.$$ -/
theorem prod_range_one_sub_mul_expChar {n : ℕ} (hn : 0 < n) (a m : ℤ) (z : ℂ) :
    ∏ j ∈ Finset.range n, (1 - z * expChar ((j * a * m : ℝ) / n)) =
      (1 - z ^ (n / Int.gcd (a * m) n)) ^ Int.gcd (a * m) n := by
  have hev := congrArg (Polynomial.eval z) (prod_range_one_sub_expChar_X hn a m)
  rw [Polynomial.eval_prod] at hev
  have hlhs : (∏ j ∈ Finset.range n, (1 - z * expChar ((j * a * m : ℝ) / n))) =
      ∏ j ∈ Finset.range n,
        Polynomial.eval z (1 - Polynomial.C (expChar ((j * a * m : ℝ) / n)) * Polynomial.X) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, mul_comm]
  rw [hlhs, hev, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X]

end Papers.arxiv_2403_01923
