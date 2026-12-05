module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Kornev, "$n$-valued Coset Groups
   and Dynamics", arXiv:2401.12718v1, https://arxiv.org/abs/2401.12718v1, DOI:
   https://doi.org/10.1134/S000143462407006X. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.NBonacci
public import PaperLib.GroupTheory.SpecificGroups.NValuedGroup.CosetGroup
public import Papers.arxiv_2401_12718.NValuedCompat
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2401_12718.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Growth of $n$-Valued Free-Product Coset Groups and $n$-Bonacci Asymptotics

This module formalizes the exact growth formulas, generalized Binet and Du--Dresden rounding
identities, asymptotic equivalences, and polynomial-versus-exponential growth dichotomies for
the $s$-valued Buchstaber coset groups $\mathbb{G}_\varphi((\mathbb{Z}/m\mathbb{Z})^{*s})$ under
cyclic generator permutation.

## Main declarations

* `Papers.arxiv_2401_12718.card_canonicalWord_two`: normal-form word count
  $|\mathrm{CanonicalWord}(2, s, \ell)| = (s - 1)^{\ell - 1}$ for $(\mathbb{Z}/2\mathbb{Z})^{*s}$.
* `Papers.arxiv_2401_12718.growth_triple_z2`,
  `Papers.arxiv_2401_12718.hasExponentialGrowth_triple_z2`,
  `Papers.arxiv_2401_12718.not_hasPolynomialGrowth_triple_z2`: exact growth $\xi_k = 2^k$ and
  exponential growth for $(\mathbb{Z}/2\mathbb{Z})^{*3}$.
* `Papers.arxiv_2401_12718.growth_z2_free_two`,
  `Papers.arxiv_2401_12718.growth_z2_free_ge_three`,
  `Papers.arxiv_2401_12718.growth_z2_free_ge_three_real`,
  `Papers.arxiv_2401_12718.hasPolynomialGrowth_z2_free_iff`,
  `Papers.arxiv_2401_12718.hasExponentialGrowth_z2_free_of_three_le`: exact growth and
  polynomial-growth characterization ($s = 2$) for $(\mathbb{Z}/2\mathbb{Z})^{*s}$.
* `Papers.arxiv_2401_12718.card_canonicalWord_two_factors`: normal-form word count
  $|\mathrm{CanonicalWord}(m, 2, \ell)| = F_{\ell + m - 2}^{(m - 1)}$ for
  $(\mathbb{Z}/m\mathbb{Z}) * (\mathbb{Z}/m\mathbb{Z})$.
* `Papers.arxiv_2401_12718.growth_z3z3`, `Papers.arxiv_2401_12718.growth_z3z3_binet`,
  `Papers.arxiv_2401_12718.growth_z3z3_asymptotic`,
  `Papers.arxiv_2401_12718.prop_z3z3_unrepaired_false`: exact Fibonacci growth
  $\xi_k = F_{k + 3} - 1$, Binet representation, golden-ratio asymptotic, and counterexample to
  the typographical omission of $- 1$ in the displayed middle equality.
* `Papers.arxiv_2401_12718.nBonacci_generalized_binet_of_injective`,
  `Papers.arxiv_2401_12718.nBonacci_generalized_binet_complex`,
  `Papers.arxiv_2401_12718.nBonacci_eq_round_dominant`: generalized Binet and Du--Dresden
  nearest-integer formulas for $n$-bonacci sequences ($n \ge 2$).
* `Papers.arxiv_2401_12718.growth_zm_zm_eq_sum`,
  `Papers.arxiv_2401_12718.card_canonicalWord_zm_zm_round`,
  `Papers.arxiv_2401_12718.growth_zm_zm_asymptotic`,
  `Papers.arxiv_2401_12718.hasExponentialGrowth_zm_zm_of_three_le`,
  `Papers.arxiv_2401_12718.hasPolynomialGrowth_zm_zm_iff`: exact sum, Du--Dresden word-count
  rounding, asymptotic $\xi_k \sim r^{k+1} / (mr - 2(m - 1))$, and polynomial-growth dichotomy
  ($m = 2$) for $(\mathbb{Z}/m\mathbb{Z}) * (\mathbb{Z}/m\mathbb{Z})$ (where in Proposition 5 the
  order of $\chi(\lambda) = \lambda^n - \lambda^{n-1} - \dots - 1$ is $n = m - 1$), proved under
  standard Lean axioms.

## Source correspondence

* Mikhail Kornev, *"$n$-valued Coset Groups and Dynamics"* (`arXiv:2401.12718v1`), Section 2:
  linear-growth example (`nval_eng.tex`, L291--293), Proposition 1
  (`\label{z3z3}`, L295--315), Proposition 2 (`\label{triple_z_two}`, L321--330), Proposition 3
  (L332--341), $n$-bonacci definition and Proposition 4 (`\label{Binet}`, L347--376), Theorem 2
  (`\label{formula}`, L380--382), and Proposition 5 (L386--400).

## Formalization Notes

* In Proposition 1 (`\label{z3z3}`, `nval_eng.tex`, L296), the displayed chain writes
  $\xi_k = F_{k+3} = \frac{1}{\sqrt{5}}(\varphi^{k+3} - \bar{\varphi}^{k+3}) - 1$, omitting
  $- 1$ after $F_{k+3}$ (whereas the proof at L313 derives $\xi_k = F_{k+3} - 1$). At $k = 0$,
  $\xi_0 = 1 \ne 2 = F_3$ (`prop_z3z3_unrepaired_false`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_12718

open PaperLib.Group LinearRecurrence Filter

/-! ### Free products of order-two cyclic groups -/

section OrderTwoFreeProduct

private theorem zmod_two_ne_one_iff (x : Multiplicative (ZMod 2)) :
    x ≠ 1 ↔ x = Multiplicative.ofAdd 1 := by
  constructor
  · intro hx
    set a : ZMod 2 := Multiplicative.toAdd x
    have ha0 : a ≠ 0 := by
      intro h0
      exact hx (by simpa [a] using congrArg Multiplicative.ofAdd h0)
    have hlt : a.val < 2 := ZMod.val_lt a
    have hne : a.val ≠ 0 := fun hv ↦ ha0 ((ZMod.val_eq_zero a).mp hv)
    have hval : a.val = 1 := by omega
    have ha1 : a = 1 := by
      have hcast := ZMod.natCast_zmod_val a
      rw [hval] at hcast
      simpa using hcast.symm
    simpa [a] using congrArg Multiplicative.ofAdd ha1
  · rintro rfl h1
    have h0 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h1
    exact one_ne_zero h0

private theorem zmod_two_val_of_ne_one {x : Multiplicative (ZMod 2)} (hx : x ≠ 1) :
    (Multiplicative.toAdd x).val = 1 := by
  rw [(zmod_two_ne_one_iff x).mp hx, toAdd_ofAdd]
  rfl

private theorem syllableListLength_eq_length_two {s : ℕ}
    (L : List (Σ _ : Fin s, Multiplicative (ZMod 2))) (hL : ∀ p ∈ L, p.2 ≠ 1) :
    syllableListLength L = L.length := by
  induction L with
  | nil => simp
  | cons p t ih =>
    rw [syllableListLength_cons, List.length_cons,
      zmod_two_val_of_ne_one (hL p List.mem_cons_self),
      ih (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))]
    omega

private abbrev AltHeadList (s n : ℕ) (i : Fin s) : Type :=
  { idx : List (Fin s) // idx.length = n + 1 ∧ idx.head? = some i ∧ idx.IsChain (· ≠ ·) }

private theorem altHeadList_finite (s n : ℕ) (i : Fin s) : Finite (AltHeadList s n i) := by
  let f : AltHeadList s n i → (Fin (n + 1) → Fin s) :=
    fun x j ↦ x.1[j.val]'(by omega)
  have hf : Function.Injective f := by
    intro x₁ x₂ h
    apply Subtype.ext
    apply List.ext_getElem (x₁.2.1.trans x₂.2.1.symm)
    intro j hj1 hj2
    exact congrFun h ⟨j, by omega⟩
  exact Finite.of_injective f hf

private theorem fstIdx_eq_head_map {m s : ℕ} (w : ReducedWord m s) :
    w.fstIdx = (w.toList.head?).map Sigma.fst := by
  cases h : w.toList <;> simp [Monoid.CoprodI.Word.fstIdx, h]

private def canonicalWordTwoEquiv (s : ℕ) [NeZero s] (n : ℕ) :
    CanonicalWord 2 s (n + 1) ≃ AltHeadList s n 0 where
  toFun w :=
    ⟨w.1.toList.map Sigma.fst, by
      refine ⟨?_, ?_, ?_⟩
      · rw [List.length_map, ← syllableListLength_eq_length_two w.1.toList w.1.ne_one]
        exact w.2.2
      · rw [List.head?_map, ← fstIdx_eq_head_map]
        exact w.2.1
      · rw [List.isChain_map]
        exact w.1.chain_ne⟩
  invFun idx :=
    ⟨{ toList := idx.1.map fun j ↦ ⟨j, Multiplicative.ofAdd 1⟩
       ne_one := by
         intro p hp
         rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
         exact (zmod_two_ne_one_iff _).mpr rfl
       chain_ne := by
         rw [List.isChain_map]
         exact idx.2.2.2 }, by
      refine ⟨?_, ?_⟩
      · rw [fstIdx_eq_head_map, List.head?_map]
        simpa [Option.map_map] using idx.2.2.1
      · have hne : ∀ p ∈ (idx.1.map fun j ↦
            (⟨j, Multiplicative.ofAdd 1⟩ : Σ _ : Fin s, Multiplicative (ZMod 2))), p.2 ≠ 1 := by
          intro p hp
          rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
          exact (zmod_two_ne_one_iff _).mpr rfl
        rw [syllableListLength_eq_length_two _ hne, List.length_map]
        exact idx.2.1⟩
  left_inv w := by
    apply Subtype.ext
    have hlist : ∀ (L : List (Σ _ : Fin s, Multiplicative (ZMod 2))),
        (∀ p ∈ L, p.2 ≠ 1) →
        (L.map Sigma.fst).map
          (fun j ↦ (⟨j, Multiplicative.ofAdd 1⟩ : Σ _ : Fin s, Multiplicative (ZMod 2))) = L := by
      intro L hL
      induction L with
      | nil => rfl
      | cons p t ih =>
        rcases p with ⟨j, x⟩
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨by simp [(zmod_two_ne_one_iff x).mp (hL _ List.mem_cons_self)],
          ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)⟩
    have heq := hlist w.1.toList w.1.ne_one
    cases hw : w.1
    simp only [hw] at heq ⊢
    congr
  right_inv idx := by
    apply Subtype.ext
    simp [List.map_map, Function.comp_def]

private def altHeadListZeroEquiv (s : ℕ) (i : Fin s) : AltHeadList s 0 i ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨[i], rfl, rfl, by simp⟩
  left_inv x := by
    rcases x with ⟨L, hlen, hhead, _⟩
    apply Subtype.ext
    cases L with
    | nil => simp at hlen
    | cons a t =>
      cases t with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp [hhead]
      | cons b r => simp at hlen
  right_inv u := by cases u; rfl

private def altHeadListStepEquiv (s n : ℕ) (i : Fin s) :
    AltHeadList s (n + 1) i ≃ Σ j : { j : Fin s // j ≠ i }, AltHeadList s n j.1 where
  toFun x :=
    match x with
    | ⟨[], hlen, _, _⟩ => absurd hlen (by simp)
    | ⟨[_], hlen, _, _⟩ => absurd hlen (by simp)
    | ⟨a :: b :: t, hlen, hhead, hchain⟩ =>
      ⟨⟨b, by
          have hai : a = i := Option.some.inj hhead
          have hab : a ≠ b := (List.isChain_cons_cons.mp hchain).1
          exact fun hbi ↦ hab (hai.trans hbi.symm)⟩,
        ⟨b :: t, by simp only [List.length_cons] at hlen ⊢; omega, rfl,
          (List.isChain_cons_cons.mp hchain).2⟩⟩
  invFun p :=
    match p with
    | ⟨⟨_, _⟩, ⟨[], hlen, _, _⟩⟩ => absurd hlen (by simp)
    | ⟨⟨j, hj⟩, ⟨d :: t, hlen, hhead, hchain⟩⟩ =>
      ⟨i :: d :: t, by simp only [List.length_cons] at hlen ⊢; omega, rfl, by
        have hdj : d = j := Option.some.inj hhead
        exact List.isChain_cons_cons.mpr ⟨fun hid ↦ hj (hdj ▸ hid.symm), hchain⟩⟩
  left_inv x := by
    rcases x with ⟨L, hlen, hhead, hchain⟩
    cases L with
    | nil => simp at hlen
    | cons a t =>
      cases t with
      | nil => simp at hlen
      | cons b r =>
        have hai : a = i := Option.some.inj hhead
        apply Subtype.ext
        simp [hai]
  right_inv p := by
    rcases p with ⟨⟨j, hj⟩, ⟨L, hlen, hhead, hchain⟩⟩
    cases L with
    | nil => simp at hlen
    | cons d t =>
      have hdj : d = j := Option.some.inj hhead
      subst hdj
      rfl

private theorem card_altHeadList (s n : ℕ) (i : Fin s) :
    Nat.card (AltHeadList s n i) = (s - 1) ^ n := by
  induction n generalizing i with
  | zero =>
    rw [Nat.card_congr (altHeadListZeroEquiv s i), Nat.card_unique, pow_zero]
  | succ n ih =>
    classical
    have : Finite (AltHeadList s (n + 1) i) := altHeadList_finite s (n + 1) i
    have : ∀ j : { j : Fin s // j ≠ i }, Finite (AltHeadList s n j.1) :=
      fun j ↦ altHeadList_finite s n j.1
    let _ : ∀ j : { j : Fin s // j ≠ i }, Fintype (AltHeadList s n j.1) :=
      fun j ↦ Fintype.ofFinite _
    rw [Nat.card_congr (altHeadListStepEquiv s n i), Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum : ∑ j : { j : Fin s // j ≠ i }, Fintype.card (AltHeadList s n j.1) =
        ∑ _j : { j : Fin s // j ≠ i }, (s - 1) ^ n := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Nat.card_eq_fintype_card, ih j.1]
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hsub : Fintype.card { j : Fin s // j ≠ i } = s - 1 := by
      have hcard := Fintype.card_subtype_compl (fun j : Fin s ↦ j = i)
      simp [Fintype.card_unique]
    rw [hsub, pow_succ']

/-- In $(\mathbb{Z}/2\mathbb{Z})^{* s}$, the number of canonical normal-form words of syllable
length `l ≥ 1` starting in the `0`-th factor is `(s - 1) ^ (l - 1)`. -/
theorem card_canonicalWord_two (s : ℕ) [NeZero s] (l : ℕ) (hl : 1 ≤ l) :
    Nat.card (CanonicalWord 2 s l) = (s - 1) ^ (l - 1) := by
  have hl_eq : l = (l - 1) + 1 := (Nat.sub_add_cancel hl).symm
  rw [hl_eq, Nat.card_congr (canonicalWordTwoEquiv s (l - 1)), card_altHeadList,
    Nat.add_sub_cancel]

private theorem leftMulGrowth_z2_free_eq_one_add_geom (s : ℕ) [NeZero s] (k : ℕ) :
    NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin s))) (cosetGen 2 s) k =
      1 + ∑ i ∈ Finset.range k, (s - 1) ^ i := by
  rw [leftMulGrowth_cosetGen_eq_one_add_sum 2 s k]
  congr 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih, Finset.sum_range_succ,
      card_canonicalWord_two s (k + 1) (by omega), Nat.add_sub_cancel]

/-- Exact growth function $\xi_k = 2^k$ of the $3$-valued coset group associated with
$\mathbb{Z}/2\mathbb{Z} * \mathbb{Z}/2\mathbb{Z} * \mathbb{Z}/2\mathbb{Z}$ under cyclic generator
permutation. -/
theorem growth_triple_z2 (k : ℕ) :
    NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 3))) (cosetGen 2 3) k =
      2 ^ k := by
  rw [leftMulGrowth_z2_free_eq_one_add_geom 3 k]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    change 2 ^ k + 2 ^ k = 2 ^ (k + 1)
    omega

/-- The $3$-valued coset group of $(\mathbb{Z}/2\mathbb{Z})^{* 3}$ has exponential growth. -/
theorem hasExponentialGrowth_triple_z2 :
    NValuedDynamics.HasExponentialGrowth
      (NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 3)))
        (cosetGen 2 3)) := by
  have hfun : NValuedGroup.leftMulGrowth
      (n := Fintype.card (Multiplicative (Fin 3))) (cosetGen 2 3) = fun k ↦ 2 ^ k :=
    funext growth_triple_z2
  rw [hfun]
  exact NValuedDynamics.hasExponentialGrowth_two_pow

/-- The $3$-valued coset group of $(\mathbb{Z}/2\mathbb{Z})^{* 3}$ does not have polynomial
growth. -/
theorem not_hasPolynomialGrowth_triple_z2 :
    ¬ NValuedDynamics.HasPolynomialGrowth
      (NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 3))) (cosetGen 2 3)) :=
  hasExponentialGrowth_triple_z2.not_hasPolynomialGrowth

/-- Exact linear growth $\xi_k = k + 1$ of the $2$-valued coset group associated with the infinite
dihedral free product $\mathbb{Z}/2\mathbb{Z} * \mathbb{Z}/2\mathbb{Z}$. -/
theorem growth_z2_free_two (k : ℕ) :
    NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2))) (cosetGen 2 2) k =
      k + 1 := by
  rw [leftMulGrowth_z2_free_eq_one_add_geom 2 k]
  simp [add_comm]

private theorem geom_sum_mul_pred_nat {s : ℕ} (hs : 3 ≤ s) (k : ℕ) :
    (∑ i ∈ Finset.range k, (s - 1) ^ i) * (s - 2) = (s - 1) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hpos : 1 ≤ (s - 1) ^ k := Nat.one_le_pow k (s - 1) (by omega)
    have hpow : (s - 1) ^ (k + 1) = (s - 1) ^ k + (s - 1) ^ k * (s - 2) := by
      calc
        (s - 1) ^ (k + 1) = (s - 1) ^ k * (1 + (s - 2)) := by
          rw [pow_succ]
          congr 1
          omega
        _ = (s - 1) ^ k + (s - 1) ^ k * (s - 2) := by ring
    omega

/-- Exact divisibility $(s - 2) \mid ((s - 1)^k - 1)$ for $s \ge 3$, ensuring that the natural
quotient in `growth_z2_free_ge_three` has zero remainder. -/
theorem z2_free_geom_dvd {s : ℕ} (hs : 3 ≤ s) (k : ℕ) :
    (s - 2) ∣ (s - 1) ^ k - 1 :=
  ⟨∑ i ∈ Finset.range k, (s - 1) ^ i, by
    rw [mul_comm]
    exact (geom_sum_mul_pred_nat hs k).symm⟩

/-- Exact growth function $\xi_k = \frac{(s - 1)^k - 1}{s - 2} + 1$ of the $s$-valued coset group
of $(\mathbb{Z}/2\mathbb{Z})^{* s}$ for $s \ge 3$. -/
theorem growth_z2_free_ge_three {s : ℕ} [NeZero s] (hs : 3 ≤ s) (k : ℕ) :
    NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin s))) (cosetGen 2 s) k =
      ((s - 1) ^ k - 1) / (s - 2) + 1 := by
  rw [leftMulGrowth_z2_free_eq_one_add_geom s k, ← geom_sum_mul_pred_nat hs k,
    Nat.mul_div_cancel _ (by omega : 0 < s - 2), add_comm]

/-- Real-valued exact growth formula $\xi_k = \frac{(s - 1)^k - 1}{s - 2} + 1$ for
$(\mathbb{Z}/2\mathbb{Z})^{* s}$ when $s \ge 3$, free of truncated natural subtraction or
division. -/
theorem growth_z2_free_ge_three_real {s : ℕ} [NeZero s] (hs : 3 ≤ s) (k : ℕ) :
    (NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin s)))
        (cosetGen 2 s) k : ℝ) =
      (((s - 1 : ℝ) ^ k - 1) / ((s : ℝ) - 2)) + 1 := by
  rw [leftMulGrowth_z2_free_eq_one_add_geom s k]
  push_cast
  have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  simp_rw [hs1]
  have hne : (s : ℝ) - 1 ≠ 1 := by
    have hs_ge : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  rw [geom_sum_eq hne]
  have hden : ((s : ℝ) - 1) - 1 = (s : ℝ) - 2 := by ring
  rw [hden, add_comm]

/-- Unified piecewise growth formula for $(\mathbb{Z}/2\mathbb{Z})^{* s}$ across all $s \ge 2$. -/
theorem growth_z2_free {s : ℕ} [NeZero s] (hs : 2 ≤ s) (k : ℕ) :
    NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin s))) (cosetGen 2 s) k =
      if s = 2 then k + 1 else ((s - 1) ^ k - 1) / (s - 2) + 1 := by
  split_ifs with hs2
  · subst hs2
    exact growth_z2_free_two k
  · exact growth_z2_free_ge_three (by omega) k

/-- For every $s \ge 3$, the $s$-valued coset group of $(\mathbb{Z}/2\mathbb{Z})^{* s}$ has
exponential growth. -/
theorem hasExponentialGrowth_z2_free_of_three_le {s : ℕ} [NeZero s] (hs : 3 ≤ s) :
    NValuedDynamics.HasExponentialGrowth
      (NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin s)))
        (cosetGen 2 s)) := by
  rw [NValuedDynamics.hasExponentialGrowth_iff]
  have hs_real : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hden : 0 < (s : ℝ) - 2 := by linarith
  refine ⟨(s : ℝ) - 1, by linarith, 1 / ((s : ℝ) - 2), one_div_pos.mpr hden, 0, fun k _ ↦ ?_⟩
  rw [growth_z2_free_ge_three_real hs k]
  rw [one_div, inv_mul_eq_div]
  have hnum : (s - 1 : ℝ) ^ k ≤ ((s - 1 : ℝ) ^ k - 1) + ((s : ℝ) - 2) := by linarith
  calc
    (s - 1 : ℝ) ^ k / ((s : ℝ) - 2)
        ≤ (((s - 1 : ℝ) ^ k - 1) + ((s : ℝ) - 2)) / ((s : ℝ) - 2) :=
          div_le_div_of_nonneg_right hnum hden.le
    _ = (((s - 1 : ℝ) ^ k - 1) / ((s : ℝ) - 2)) + 1 := by
          rw [add_div, div_self hden.ne']

/-- For $s \ge 2$, the $s$-valued coset group of $(\mathbb{Z}/2\mathbb{Z})^{* s}$ has polynomial
growth if and only if $s = 2$. -/
theorem hasPolynomialGrowth_z2_free_iff {s : ℕ} [NeZero s] (hs : 2 ≤ s) :
    NValuedDynamics.HasPolynomialGrowth
      (NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin s))) (cosetGen 2 s)) ↔
      s = 2 := by
  constructor
  · intro hpoly
    by_contra hs2
    exact (hasExponentialGrowth_z2_free_of_three_le (s := s) (by omega)).not_hasPolynomialGrowth
      hpoly
  · rintro rfl
    have hfun : NValuedGroup.leftMulGrowth
        (n := Fintype.card (Multiplicative (Fin 2))) (cosetGen 2 2) = fun k ↦ k + 1 :=
      funext growth_z2_free_two
    rw [hfun]
    exact NValuedDynamics.hasPolynomialGrowth_linear

end OrderTwoFreeProduct

/-! ### Two-factor free products $(\mathbb{Z}/m\mathbb{Z}) * (\mathbb{Z}/m\mathbb{Z})$ and
$n$-bonacci counting -/

section TwoFactorCounting

private abbrev BoundedComp (m l : ℕ) : Type :=
  { c : List ℕ // (∀ a ∈ c, 1 ≤ a ∧ a ≤ m - 1) ∧ c.sum = l }

private def compToSyllables (m : ℕ) :
    List ℕ → Fin 2 → List (Σ _ : Fin 2, Multiplicative (ZMod m))
  | [], _ => []
  | a :: t, i => ⟨i, Multiplicative.ofAdd (a : ZMod m)⟩ :: compToSyllables m t (i + 1)

private def syllablesToComp {m : ℕ}
    (L : List (Σ _ : Fin 2, Multiplicative (ZMod m))) : List ℕ :=
  L.map fun x ↦ (Multiplicative.toAdd x.2).val

private theorem syllablesToComp_compToSyllables {m : ℕ} [NeZero m] (c : List ℕ)
    (hc : ∀ a ∈ c, 1 ≤ a ∧ a ≤ m - 1) (i : Fin 2) :
    syllablesToComp (compToSyllables m c i) = c := by
  induction c generalizing i with
  | nil => rfl
  | cons a t ih =>
    simp only [compToSyllables, syllablesToComp, List.map_cons, toAdd_ofAdd]
    have ha : a < m := by
      have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      have := (hc a List.mem_cons_self).2
      omega
    rw [ZMod.val_natCast_of_lt ha]
    congr 1
    exact ih (fun b hb ↦ hc b (List.mem_cons_of_mem _ hb)) (i + 1)

private theorem compToSyllables_ne_one {m : ℕ} [NeZero m] (c : List ℕ)
    (hc : ∀ a ∈ c, 1 ≤ a ∧ a ≤ m - 1) (i : Fin 2) :
    ∀ p ∈ compToSyllables m c i, p.2 ≠ 1 := by
  induction c generalizing i with
  | nil => simp [compToSyllables]
  | cons a t ih =>
    intro p hp
    simp only [compToSyllables, List.mem_cons] at hp
    rcases hp with rfl | hpt
    · intro h1
      have h0 : (a : ZMod m) = 0 := congrArg Multiplicative.toAdd h1
      have ha_bounds := hc a List.mem_cons_self
      have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      have hval : ((a : ZMod m)).val = a := ZMod.val_natCast_of_lt (by omega)
      rw [h0, ZMod.val_zero] at hval
      omega
    · exact ih (fun b hb ↦ hc b (List.mem_cons_of_mem _ hb)) (i + 1) p hpt

private theorem compToSyllables_chain_ne (m : ℕ) (c : List ℕ) (i : Fin 2) :
    (compToSyllables m c i).IsChain fun a b ↦ a.1 ≠ b.1 := by
  induction c generalizing i with
  | nil => simp [compToSyllables]
  | cons a t ih =>
    cases t with
    | nil => simp [compToSyllables]
    | cons b r =>
      simp only [compToSyllables, List.isChain_cons_cons]
      refine ⟨?_, ih (i + 1)⟩
      fin_cases i <;> decide

private theorem fin_two_eq_add_one_of_ne {i j : Fin 2} (h : i ≠ j) : j = i + 1 := by
  fin_cases i <;> fin_cases j <;> simp_all

private theorem compToSyllables_syllablesToComp {m : ℕ} [NeZero m]
    (L : List (Σ _ : Fin 2, Multiplicative (ZMod m)))
    (hchain : L.IsChain fun a b ↦ a.1 ≠ b.1) (i : Fin 2)
    (hhead : ∀ x t, L = x :: t → x.1 = i) :
    compToSyllables m (syllablesToComp L) i = L := by
  induction L generalizing i with
  | nil => rfl
  | cons x t ih =>
    have hxi : x.1 = i := hhead x t rfl
    simp only [syllablesToComp, List.map_cons, compToSyllables]
    have hx2 : Multiplicative.ofAdd (((Multiplicative.toAdd x.2).val : ℕ) : ZMod m) = x.2 := by
      rw [ZMod.natCast_zmod_val, ofAdd_toAdd]
    have hhead_x : (⟨i, Multiplicative.ofAdd (((Multiplicative.toAdd x.2).val : ℕ) : ZMod m)⟩ :
        Σ _ : Fin 2, Multiplicative (ZMod m)) = x := by
      rcases x with ⟨j, y⟩
      simp only at hxi hx2
      subst hxi
      rw [hx2]
    rw [hhead_x]
    congr 1
    cases t with
    | nil => rfl
    | cons y r =>
      rw [List.isChain_cons_cons] at hchain
      exact ih hchain.2 (i + 1) fun z s hzs ↦ by
        injection hzs with hzy _
        rw [← hzy]
        exact fin_two_eq_add_one_of_ne (hxi ▸ hchain.1)

private def canonicalWordTwoFactorsEquiv (m : ℕ) [NeZero m] (l : ℕ) (hl : 1 ≤ l) :
    CanonicalWord m 2 l ≃ BoundedComp m l where
  toFun w :=
    ⟨syllablesToComp w.1.toList, by
      refine ⟨?_, ?_⟩
      · intro a ha
        rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
        have hp1 : p.2 ≠ 1 := w.1.ne_one p hp
        have hne0 : Multiplicative.toAdd p.2 ≠ 0 := fun h0 ↦
          hp1 (by simpa using congrArg Multiplicative.ofAdd h0)
        have hpos : 1 ≤ (Multiplicative.toAdd p.2).val :=
          Nat.pos_of_ne_zero fun hv ↦ hne0 ((ZMod.val_eq_zero _).mp hv)
        have hlt : (Multiplicative.toAdd p.2).val < m := ZMod.val_lt _
        omega
      · rw [syllablesToComp, ← syllableListLength_def]
        exact w.2.2⟩
  invFun c :=
    ⟨{ toList := compToSyllables m c.1 0
       ne_one := compToSyllables_ne_one c.1 c.2.1 0
       chain_ne := compToSyllables_chain_ne m c.1 0 }, by
      refine ⟨?_, ?_⟩
      · rw [fstIdx_eq_head_map]
        dsimp only
        cases h : c.1 with
        | nil =>
          have hsum := c.2.2
          simp [h] at hsum
          omega
        | cons a t => simp [compToSyllables]
      · rw [syllableListLength_def]
        change (syllablesToComp (compToSyllables m c.1 0)).sum = l
        rw [syllablesToComp_compToSyllables c.1 c.2.1 0]
        exact c.2.2⟩
  left_inv w := by
    apply Subtype.ext
    have hlist : compToSyllables m (syllablesToComp w.1.toList) 0 = w.1.toList := by
      refine compToSyllables_syllablesToComp w.1.toList w.1.chain_ne 0 ?_
      intro x t hxt
      have hfst := w.2.1
      rw [fstIdx_eq_head_map, hxt] at hfst
      exact Option.some.inj hfst
    cases hw : w.1
    simp only [hw] at hlist ⊢
    congr
  right_inv c := by
    apply Subtype.ext
    exact syllablesToComp_compToSyllables c.1 c.2.1 0

private def boundedCompZeroEquiv (m : ℕ) : BoundedComp m 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨[], by simp, rfl⟩
  left_inv c := by
    rcases c with ⟨L, hmem, hsum⟩
    apply Subtype.ext
    cases L with
    | nil => rfl
    | cons a t =>
      have ha : 1 ≤ a := (hmem a List.mem_cons_self).1
      simp only [List.sum_cons] at hsum
      omega
  right_inv u := by cases u; rfl

private theorem boundedComp_finite (m : ℕ) [NeZero m] (l : ℕ) :
    Finite (BoundedComp m l) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact Finite.of_equiv Unit (boundedCompZeroEquiv m).symm
  · exact Finite.of_equiv (CanonicalWord m 2 l) (canonicalWordTwoFactorsEquiv m l hl)

private def boundedCompStepEquiv (m : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    BoundedComp m l ≃ Σ j : Finset.Icc 1 (min l (m - 1)), BoundedComp m (l - j.1) where
  toFun c :=
    match c with
    | ⟨[], _, hsum⟩ => absurd hsum (by simp; omega)
    | ⟨a :: t, hmem, hsum⟩ =>
      ⟨⟨a, by
          have ha := hmem a List.mem_cons_self
          simp only [List.sum_cons] at hsum
          exact Finset.mem_Icc.mpr ⟨ha.1, le_min (by omega) ha.2⟩⟩,
        ⟨t, fun b hb ↦ hmem b (List.mem_cons_of_mem _ hb), by
          simp only [List.sum_cons] at hsum ⊢
          omega⟩⟩
  invFun p :=
    ⟨p.1.1 :: p.2.1, by
      refine ⟨?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hbt
        · have hj := Finset.mem_Icc.mp p.1.2
          exact ⟨hj.1, (le_min_iff.mp hj.2).2⟩
        · exact p.2.2.1 b hbt
      · have hj := (le_min_iff.mp (Finset.mem_Icc.mp p.1.2).2).1
        simp only [List.sum_cons, p.2.2.2]
        omega⟩
  left_inv c := by
    rcases c with ⟨L, hmem, hsum⟩
    cases L with
    | nil => simp at hsum; omega
    | cons a t => rfl
  right_inv p := by
    rcases p with ⟨⟨j, hj⟩, ⟨t, ht1, ht2⟩⟩
    rfl

private theorem nBonacci_step_sum {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) :
    nBonacci n (l + n - 1) = ∑ j ∈ Finset.Icc 1 (min l n), nBonacci n (l - j + n - 1) := by
  have hadd : l + n - 1 = (l - 1) + n := by omega
  rw [hadd, nBonacci_add hn (l - 1)]
  have hbij : ∑ i ∈ Finset.range n, nBonacci n (l - 1 + i) =
      ∑ j ∈ Finset.Icc 1 n, nBonacci n (l - 1 + (n - j)) := by
    refine Finset.sum_nbij' (fun i ↦ n - i) (fun j ↦ n - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      congr 1
      omega
  rw [hbij]
  symm
  calc
    ∑ j ∈ Finset.Icc 1 (min l n), nBonacci n (l - j + n - 1)
        = ∑ j ∈ Finset.Icc 1 (min l n), nBonacci n (l - 1 + (n - j)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          have hjl : j ≤ l := (le_min_iff.mp hj.2).1
          have hjn : j ≤ n := (le_min_iff.mp hj.2).2
          congr 1
          omega
    _ = ∑ j ∈ Finset.Icc 1 n, nBonacci n (l - 1 + (n - j)) := by
          refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
          · rw [Finset.mem_Icc] at hj ⊢
            exact ⟨hj.1, (le_min_iff.mp hj.2).2⟩
          · rw [Finset.mem_Icc] at hj hnot
            exact nBonacci_lt (by omega)

private theorem card_boundedComp_eq_nBonacci (m : ℕ) [NeZero m] (hm : 2 ≤ m) (l : ℕ) :
    Nat.card (BoundedComp m l) = nBonacci (m - 1) (l + m - 2) := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [Nat.card_congr (boundedCompZeroEquiv m), Nat.card_unique]
      have heq : 0 + m - 2 = (m - 1) - 1 := by omega
      rw [heq, nBonacci_pred (by omega : 1 ≤ m - 1)]
    · classical
      have : Finite (BoundedComp m l) := boundedComp_finite m l
      have : ∀ j : Finset.Icc 1 (min l (m - 1)), Finite (BoundedComp m (l - j.1)) :=
        fun j ↦ boundedComp_finite m (l - j.1)
      let _ : ∀ j : Finset.Icc 1 (min l (m - 1)), Fintype (BoundedComp m (l - j.1)) :=
        fun j ↦ Fintype.ofFinite _
      rw [Nat.card_congr (boundedCompStepEquiv m hl), Nat.card_eq_fintype_card,
        Fintype.card_sigma]
      have hsum : ∑ j : Finset.Icc 1 (min l (m - 1)), Fintype.card (BoundedComp m (l - j.1)) =
          ∑ j : Finset.Icc 1 (min l (m - 1)), nBonacci (m - 1) (l - j.1 + m - 2) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj1 : 1 ≤ j.1 := (Finset.mem_Icc.mp j.2).1
        rw [← Nat.card_eq_fintype_card, ih (l - j.1) (by omega)]
      rw [hsum, Finset.sum_coe_sort (Finset.Icc 1 (min l (m - 1)))
        (fun j ↦ nBonacci (m - 1) (l - j + m - 2))]
      have hidx : l + m - 2 = l + (m - 1) - 1 := by omega
      rw [hidx, nBonacci_step_sum (by omega : 1 ≤ m - 1) hl]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      omega

/-- In $(\mathbb{Z}/m\mathbb{Z}) * (\mathbb{Z}/m\mathbb{Z})$ ($m \ge 2$), the number of canonical
normal-form words of syllable length `l ≥ 1` starting in the `0`-th factor equals the shifted
$(m - 1)$-bonacci number `nBonacci (m - 1) (l + m - 2)`. -/
theorem card_canonicalWord_two_factors (m : ℕ) (hm : 2 ≤ m) (l : ℕ) (hl : 1 ≤ l) :
    Nat.card (CanonicalWord m 2 l) = nBonacci (m - 1) (l + m - 2) := by
  have : NeZero m := ⟨by omega⟩
  rw [Nat.card_congr (canonicalWordTwoFactorsEquiv m l hl),
    card_boundedComp_eq_nBonacci m hm l]

end TwoFactorCounting

/-! ### Growth of $\mathbb{Z}/3\mathbb{Z} * \mathbb{Z}/3\mathbb{Z}$ and Fibonacci formulas -/

section Z3FreeZ3

/-- In $\mathbb{Z}/3\mathbb{Z} * \mathbb{Z}/3\mathbb{Z}$, the number of canonical normal-form
words of syllable length `l ≥ 1` equals `Nat.fib (l + 1)`. -/
theorem card_canonicalWord_z3z3 (l : ℕ) (hl : 1 ≤ l) :
    Nat.card (CanonicalWord 3 2 l) = Nat.fib (l + 1) := by
  rw [card_canonicalWord_two_factors 3 (by omega) l hl]
  change nBonacci 2 (l + 1) = Nat.fib (l + 1)
  exact nBonacci_two_eq_fib (l + 1)

/-- Classical Fibonacci partial-sum identity $\sum_{i = 1}^k F_i = F_{k + 2} - 1$. -/
theorem sum_Icc_fib_eq (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, Nat.fib i = Nat.fib (k + 2) - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    have hpos : 1 ≤ Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
    have hrec : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 2) :=
      Nat.fib_add_two (n := k + 1)
    omega

/-- Shifted Fibonacci partial-sum identity $\sum_{i = 0}^k F_{i + 1} = F_{k + 3} - 1$. -/
theorem sum_fib_succ_eq (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), Nat.fib (i + 1) = Nat.fib (k + 3) - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ Nat.fib (k + 3) := Nat.fib_pos.mpr (by omega)
    have hrec : Nat.fib (k + 1 + 3) = Nat.fib (k + 1 + 1) + Nat.fib (k + 3) :=
      Nat.fib_add_two (n := k + 2)
    omega

/-- Exact growth function $\xi_k = F_{k + 3} - 1$ of the $2$-valued coset group associated with
$\mathbb{Z}/3\mathbb{Z} * \mathbb{Z}/3\mathbb{Z}$ under generator swap. -/
theorem growth_z3z3 (k : ℕ) :
    NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2))) (cosetGen 3 2) k =
      Nat.fib (k + 3) - 1 := by
  rw [leftMulGrowth_cosetGen_eq_one_add_sum 3 2 k, ← sum_fib_succ_eq k]
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ← add_assoc, ih,
      card_canonicalWord_z3z3 (k + 1) (by omega), ← Finset.sum_range_succ]

/-- Exact Binet representation
$\xi_k = \frac{1}{\sqrt{5}}(\varphi^{k + 3} - \bar{\varphi}^{k + 3}) - 1$ for the growth of the
$2$-valued coset group of $\mathbb{Z}/3\mathbb{Z} * \mathbb{Z}/3\mathbb{Z}$. -/
theorem growth_z3z3_binet (k : ℕ) :
    (NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2)))
        (cosetGen 3 2) k : ℝ) =
      (1 / Real.sqrt 5) * (Real.goldenRatio ^ (k + 3) - Real.goldenConj ^ (k + 3)) - 1 := by
  rw [growth_z3z3 k, Nat.cast_sub (Nat.fib_pos.mpr (by omega : 0 < k + 3)), Nat.cast_one,
    Real.coe_fib_eq]
  ring

private theorem tendsto_pow_zero_of_abs_lt_one {q : ℝ} (hq : |q| < 1) :
    Tendsto (fun n : ℕ ↦ q ^ n) atTop (nhds 0) := by
  have habs : Tendsto (fun n : ℕ ↦ |q| ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg q) hq
  have hneg : Tendsto (fun n : ℕ ↦ -(|q| ^ n)) atTop (nhds 0) := by
    simpa using habs.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg habs (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [← abs_pow]
    exact neg_abs_le (q ^ n)
  · rw [← abs_pow]
    exact le_abs_self (q ^ n)

private theorem binet_ratio_eq {a b s : ℝ} (ha : a ≠ 0) (hs : s ≠ 0) :
    ((1 / s) * (a - b) - 1) / (a / s) = 1 - b / a - s * (1 / a) := by
  field_simp

/-- Golden-ratio asymptotic equivalence $\xi_k \sim \frac{\varphi^{k + 3}}{\sqrt{5}}$ as
$k \to \infty$ for $\mathbb{Z}/3\mathbb{Z} * \mathbb{Z}/3\mathbb{Z}$. -/
theorem growth_z3z3_asymptotic :
    Tendsto
      (fun k : ℕ ↦
        (NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2)))
            (cosetGen 3 2) k : ℝ) /
          (Real.goldenRatio ^ (k + 3) / Real.sqrt 5))
      atTop (nhds 1) := by
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hphi_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hrew : (fun k : ℕ ↦
        (NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2)))
            (cosetGen 3 2) k : ℝ) /
          (Real.goldenRatio ^ (k + 3) / Real.sqrt 5)) =
      fun k : ℕ ↦ 1 - (Real.goldenConj / Real.goldenRatio) ^ (k + 3) -
        Real.sqrt 5 * (Real.goldenRatio⁻¹) ^ (k + 3) := by
    funext k
    rw [growth_z3z3_binet k, div_pow Real.goldenConj Real.goldenRatio (k + 3), inv_pow,
      ← one_div (Real.goldenRatio ^ (k + 3))]
    exact binet_ratio_eq (pow_pos hphi_pos _).ne' hsqrt5_pos.ne'
  rw [hrew]
  have habs_conj : |Real.goldenConj / Real.goldenRatio| < 1 := by
    rw [abs_div, abs_of_pos hphi_pos, div_lt_one hphi_pos]
    have hconj_neg : Real.goldenConj < 0 := Real.goldenConj_neg
    have hconj_gt : -1 < Real.goldenConj := by
      rw [Real.goldenConj]
      have h2 : (2 : ℝ) < Real.sqrt 5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h3 : Real.sqrt 5 < 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    rw [abs_of_neg hconj_neg]
    linarith
  have hinv_lt : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ hphi_gt
  have h1 : Tendsto (fun k : ℕ ↦ (Real.goldenConj / Real.goldenRatio) ^ (k + 3)) atTop (nhds 0) :=
    (tendsto_pow_zero_of_abs_lt_one habs_conj).comp (tendsto_add_atTop_nat 3)
  have h2 :
      Tendsto (fun k : ℕ ↦ Real.sqrt 5 * (Real.goldenRatio⁻¹) ^ (k + 3)) atTop (nhds 0) := by
    simpa [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hphi_pos.le) hinv_lt).comp
        (tendsto_add_atTop_nat 3)).const_mul (Real.sqrt 5)
  simpa using (tendsto_const_nhds.sub h1).sub h2

/-- Counterexample at $k = 0$ to the unrepaired middle expression $\xi_k = F_{k + 3}$:
$\xi_0 = 1$ whereas $F_3 = 2$. -/
theorem prop_z3z3_unrepaired_false :
    NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2))) (cosetGen 3 2) 0 ≠
      Nat.fib (0 + 3) := by
  rw [growth_z3z3 0]
  decide

/-- For every $k \in \mathbb{N}$, the growth value $\xi_k = F_{k + 3} - 1$ is strictly smaller
than $F_{k + 3}$ and hence never equals $F_{k + 3}$. -/
theorem prop_z3z3_unrepaired_forall_ne (k : ℕ) :
    NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2))) (cosetGen 3 2) k ≠
      Nat.fib (k + 3) := by
  rw [growth_z3z3 k]
  have hpos : 0 < Nat.fib (k + 3) := Nat.fib_pos.mpr (by omega)
  omega

end Z3FreeZ3

/-! ### Generalized Binet and Du--Dresden formulas, and general $\mathbb{Z}/m\mathbb{Z} *
\mathbb{Z}/m\mathbb{Z}$ growth -/

section NBonacciAndZmFreeZm

/-- Generalized Binet formula for the $n$-bonacci sequence ($n \ge 2$) over any
characteristic-zero field in which $\chi(\lambda) = \lambda^n - \lambda^{n-1} - \dots - 1$ splits
into $n$ distinct roots $\lambda_1, \dots, \lambda_n$:
$F_k^{(n)} = \sum_{i = 1}^n \frac{\lambda_i - 1}{(n + 1)\lambda_i - 2n} \lambda_i^{k - n + 1}$. -/
theorem nBonacci_generalized_binet_of_injective {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {lam : Fin n → K} (hinj : Function.Injective lam)
    (hroot : ∀ i, (nBonacciCharPoly K n).IsRoot (lam i)) (k : ℕ) :
    (nBonacci n k : K) =
      ∑ i : Fin n,
        ((lam i - 1) / (((n : K) + 1) * lam i - 2 * (n : K))) * lam i ^ ((k : ℤ) - n + 1) := by
  rw [nBonacci_eq_sum_binet_of_injective hn hinj hroot k]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nBonacciBinetCoeff_def]

/-- Canonical complex generalized Binet formula for the $n$-bonacci sequence ($n \ge 2$), summing
over the $n$-element complex root set of
$\chi(\lambda) = \lambda^n - \lambda^{n-1} - \dots - 1$. -/
theorem nBonacci_generalized_binet_complex {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (nBonacci n k : ℂ) =
      ∑ w ∈ (nBonacciCharPoly ℂ n).roots.toFinset,
        ((w - 1) / (((n : ℂ) + 1) * w - 2 * (n : ℂ))) * w ^ ((k : ℤ) - n + 1) := by
  rw [nBonacci_eq_sum_binet_complex hn k]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [nBonacciBinetCoeff_def]

/-- Du--Dresden nearest-integer formula for the $n$-bonacci sequence ($n \ge 2$):
$F_k^{(n)} = \mathrm{round}\!\left(\frac{r - 1}{(n + 1)r - 2n} r^{k - n + 1}\right)$, where
$r = \mathrm{nBonacciConstant}(n) \in (1, 2)$ is the unique positive root of
$\chi(\lambda) = \lambda^n - \lambda^{n-1} - \dots - 1$. -/
theorem nBonacci_eq_round_dominant {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (nBonacci n k : ℤ) =
      round (((nBonacciConstant n - 1) / (((n : ℝ) + 1) * nBonacciConstant n - 2 * (n : ℝ))) *
        (nBonacciConstant n) ^ ((k : ℤ) - n + 1)) := by
  rw [← nBonacci_eq_round hn k, nBonacciBinetCoeff_def]

/-- Exact sum representation of the growth function $\xi_k$ of
$(\mathbb{Z}/m\mathbb{Z}) * (\mathbb{Z}/m\mathbb{Z})$ ($m \ge 2$) as the partial sum of shifted
$(m - 1)$-bonacci numbers $\sum_{i = 0}^k F_{i + m - 2}^{(m - 1)}$. -/
theorem growth_zm_zm_eq_sum {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2))) (cosetGen m 2) k =
      ∑ i ∈ Finset.range (k + 1), nBonacci (m - 1) (i + m - 2) := by
  have : NeZero m := ⟨by omega⟩
  rw [leftMulGrowth_cosetGen_eq_one_add_sum m 2 k]
  induction k with
  | zero =>
    have hIcc : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by decide
    rw [hIcc, Finset.sum_empty, add_zero, Finset.range_one, Finset.sum_singleton]
    have heq : 0 + m - 2 = (m - 1) - 1 := by omega
    rw [heq, nBonacci_pred (by omega : 1 ≤ m - 1)]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ← add_assoc, ih,
      card_canonicalWord_two_factors m hm (k + 1) (by omega), ← Finset.sum_range_succ]

private theorem zm_zm_binetCoeff_eq {m : ℕ} (hm : 3 ≤ m) :
    nBonacciBinetCoeff (m - 1) (nBonacciConstant (m - 1)) =
      (nBonacciConstant (m - 1) - 1) /
        ((m : ℝ) * nBonacciConstant (m - 1) - 2 * ((m : ℝ) - 1)) := by
  rw [nBonacciBinetCoeff_def]
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hm1]
  ring_nf

private theorem zm_zm_denom_pos {m : ℕ} (hm : 3 ≤ m) :
    0 < (m : ℝ) * nBonacciConstant (m - 1) - 2 * ((m : ℝ) - 1) := by
  have hn : 2 ≤ m - 1 := by omega
  have hr_gt : 1 < nBonacciConstant (m - 1) := (nBonacciConstant_mem_Ioo hn).1
  have herr := abs_nBonacci_sub_binet_lt_half hn ((m - 1) - 1)
  rw [nBonacci_pred (by omega : 1 ≤ m - 1), Nat.cast_one,
    show (((m - 1) - 1 : ℕ) : ℤ) - ((m - 1 : ℕ) : ℤ) + 1 = 0 by omega,
    zpow_zero, mul_one, zm_zm_binetCoeff_eq hm] at herr
  have hc_pos : 0 < (nBonacciConstant (m - 1) - 1) /
      ((m : ℝ) * nBonacciConstant (m - 1) - 2 * ((m : ℝ) - 1)) := by
    rw [abs_sub_lt_iff] at herr
    linarith
  by_contra hle
  push Not at hle
  have hnonpos : (nBonacciConstant (m - 1) - 1) /
      ((m : ℝ) * nBonacciConstant (m - 1) - 2 * ((m : ℝ) - 1)) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (by linarith) hle
  linarith

/-- Du--Dresden nearest-integer formula for the number $S_k$ of canonical normal-form words of
length $k \ge 1$ in $(\mathbb{Z}/m\mathbb{Z}) * (\mathbb{Z}/m\mathbb{Z})$ ($m \ge 3$):
$S_k = \mathrm{round}\!\left(\frac{r - 1}{mr - 2(m - 1)} r^k\right)$. -/
theorem card_canonicalWord_zm_zm_round {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (hk : 1 ≤ k) :
    (Nat.card (CanonicalWord m 2 k) : ℤ) =
      round (((nBonacciConstant (m - 1) - 1) /
          ((m : ℝ) * nBonacciConstant (m - 1) - 2 * ((m : ℝ) - 1))) *
        (nBonacciConstant (m - 1)) ^ k) := by
  rw [card_canonicalWord_two_factors m (by omega) k hk,
    ← nBonacci_eq_round (by omega : 2 ≤ m - 1) (k + m - 2), zm_zm_binetCoeff_eq hm]
  have hexp : ((k + m - 2 : ℕ) : ℤ) - ((m - 1 : ℕ) : ℤ) + 1 = (k : ℤ) := by omega
  rw [hexp, zpow_natCast]

private theorem one_add_mul_le_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1x : 0 ≤ 1 + x := by linarith
    have hnx : 0 ≤ (n : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
    calc
      1 + ((n : ℝ) + 1) * x ≤ 1 + ((n : ℝ) + 1) * x + (n : ℝ) * x ^ 2 :=
        le_add_of_nonneg_right hnx
      _ = (1 + (n : ℝ) * x) * (1 + x) := by ring
      _ ≤ (1 + x) ^ n * (1 + x) := mul_le_mul_of_nonneg_right ih h1x

private theorem tendsto_natCast_div_pow_of_one_lt {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / r ^ n) atTop (nhds 0) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  set s : ℝ := Real.sqrt r
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
  have hs_gt : 1 < s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hr
  have hs1_pos : 0 < s - 1 := sub_pos.mpr hs_gt
  have hinv_lt : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs_gt
  have hupper : Tendsto (fun n : ℕ ↦ (1 / (s - 1)) * (s⁻¹) ^ n) atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hs_pos.le) hinv_lt).const_mul
        (1 / (s - 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun n ↦ ?_)
    (fun n ↦ ?_)
  · exact div_nonneg (Nat.cast_nonneg n) (pow_nonneg hr_pos.le n)
  · have hbern := one_add_mul_le_pow_nonneg hs1_pos.le n
    have h1s : 1 + (s - 1) = s := by ring
    rw [h1s] at hbern
    have hn_le : (n : ℝ) ≤ s ^ n / (s - 1) := by
      rw [le_div_iff₀ hs1_pos]
      linarith
    have hr_pow : r ^ n = s ^ n * s ^ n := by
      have hsq : s ^ 2 = r := Real.sq_sqrt hr_pos.le
      rw [← hsq]
      ring
    calc
      (n : ℝ) / r ^ n ≤ (s ^ n / (s - 1)) / (s ^ n * s ^ n) := by
        rw [hr_pow]
        exact div_le_div_of_nonneg_right hn_le
          (mul_nonneg (pow_nonneg hs_pos.le n) (pow_nonneg hs_pos.le n))
      _ = (1 / (s - 1)) * (s⁻¹) ^ n := by
        have hs_pow_ne : s ^ n ≠ 0 := (pow_pos hs_pos n).ne'
        have hs1_ne : s - 1 ≠ 0 := hs1_pos.ne'
        rw [inv_pow]
        field_simp

/-- Asymptotic equivalence $\xi_k \sim \frac{r^{k + 1}}{mr - 2(m - 1)}$ as $k \to \infty$ for the
growth of $(\mathbb{Z}/m\mathbb{Z}) * (\mathbb{Z}/m\mathbb{Z})$ ($m \ge 3$), where
$r = \mathrm{nBonacciConstant}(m - 1) > 1$ is the positive root of
$\chi(\lambda) = \lambda^{m - 1} - \lambda^{m - 2} - \dots - 1$. -/
theorem growth_zm_zm_asymptotic {m : ℕ} (hm : 3 ≤ m) :
    Tendsto
      (fun k : ℕ ↦
        (NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2)))
            (cosetGen m 2) k : ℝ) /
          ((nBonacciConstant (m - 1)) ^ (k + 1) /
            ((m : ℝ) * nBonacciConstant (m - 1) - 2 * ((m : ℝ) - 1))))
      atTop (nhds 1) := by
  set r : ℝ := nBonacciConstant (m - 1)
  set D : ℝ := (m : ℝ) * r - 2 * ((m : ℝ) - 1)
  have hn : 2 ≤ m - 1 := by omega
  have hr_gt : 1 < r := (nBonacciConstant_mem_Ioo hn).1
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  have hD_pos : 0 < D := zm_zm_denom_pos hm
  have hterm_err : ∀ i : ℕ,
      |(nBonacci (m - 1) (i + m - 2) : ℝ) - ((r - 1) / D) * r ^ i| ≤ 1 / 2 := by
    intro i
    have h := (abs_nBonacci_sub_binet_lt_half hn (i + m - 2)).le
    rw [zm_zm_binetCoeff_eq hm] at h
    have hexp : ((i + m - 2 : ℕ) : ℤ) - ((m - 1 : ℕ) : ℤ) + 1 = (i : ℤ) := by omega
    rwa [hexp, zpow_natCast] at h
  have hsum_err : ∀ k : ℕ,
      |(NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2)))
          (cosetGen m 2) k : ℝ) - (r ^ (k + 1) - 1) / D| ≤ ((k : ℝ) + 1) / 2 := by
    intro k
    rw [growth_zm_zm_eq_sum (by omega : 2 ≤ m) k, Nat.cast_sum]
    have hgeom : (r ^ (k + 1) - 1) / D = ∑ i ∈ Finset.range (k + 1), ((r - 1) / D) * r ^ i := by
      rw [← Finset.mul_sum, geom_sum_eq hr_gt.ne']
      have hr1_ne : r - 1 ≠ 0 := sub_ne_zero.mpr hr_gt.ne'
      field_simp
    rw [hgeom, ← Finset.sum_sub_distrib]
    calc
      |∑ i ∈ Finset.range (k + 1), ((nBonacci (m - 1) (i + m - 2) : ℝ) - ((r - 1) / D) * r ^ i)|
          ≤ ∑ i ∈ Finset.range (k + 1),
              |(nBonacci (m - 1) (i + m - 2) : ℝ) - ((r - 1) / D) * r ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (k + 1), (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hterm_err i
      _ = ((k : ℝ) + 1) / 2 := by
            simp [Finset.sum_const, Finset.card_range]
            ring
  let B : ℕ → ℝ := fun k ↦
    (D / 2) * (((k + 1 : ℕ) : ℝ) / r ^ (k + 1)) + (r⁻¹) ^ (k + 1)
  have hB_tendsto : Tendsto B atTop (nhds 0) := by
    have hlin : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / r ^ (k + 1)) atTop (nhds 0) :=
      (tendsto_natCast_div_pow_of_one_lt hr_gt).comp (tendsto_add_atTop_nat 1)
    have hconst : Tendsto (fun k : ℕ ↦ (r⁻¹) ^ (k + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hr_pos.le)
        (inv_lt_one_of_one_lt₀ hr_gt)).comp (tendsto_add_atTop_nat 1)
    simpa [B, mul_zero, add_zero] using (hlin.const_mul (D / 2)).add hconst
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hB_tendsto) ε hε] with k hkB
  rw [Real.dist_eq] at hkB ⊢
  rw [sub_zero] at hkB
  set ξ : ℝ := (NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2)))
    (cosetGen m 2) k : ℝ)
  have hpow_pos : 0 < r ^ (k + 1) := pow_pos hr_pos (k + 1)
  have hden_pos : 0 < r ^ (k + 1) / D := div_pos hpow_pos hD_pos
  have hdiff : ξ / (r ^ (k + 1) / D) - 1 = (ξ - r ^ (k + 1) / D) / (r ^ (k + 1) / D) := by
    rw [div_sub_one hden_pos.ne']
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  have hnum_bound : |ξ - r ^ (k + 1) / D| ≤ ((k : ℝ) + 1) / 2 + 1 / D := by
    have hsplit : ξ - r ^ (k + 1) / D = (ξ - (r ^ (k + 1) - 1) / D) - 1 / D := by ring
    rw [hsplit]
    calc
      |(ξ - (r ^ (k + 1) - 1) / D) - 1 / D|
          ≤ |ξ - (r ^ (k + 1) - 1) / D| + |1 / D| := abs_sub _ _
      _ ≤ ((k : ℝ) + 1) / 2 + 1 / D := by
            rw [abs_of_pos (one_div_pos.mpr hD_pos)]
            linarith [hsum_err k]
  have hle_B : (|ξ - r ^ (k + 1) / D|) / (r ^ (k + 1) / D) ≤ B k := by
    calc
      (|ξ - r ^ (k + 1) / D|) / (r ^ (k + 1) / D)
          ≤ (((k : ℝ) + 1) / 2 + 1 / D) / (r ^ (k + 1) / D) :=
            div_le_div_of_nonneg_right hnum_bound hden_pos.le
      _ = B k := by
            simp only [B, inv_pow, Nat.cast_add, Nat.cast_one]
            have hD_ne : D ≠ 0 := hD_pos.ne'
            have hr_ne : r ^ (k + 1) ≠ 0 := hpow_pos.ne'
            field_simp
  exact (hle_B.trans (le_abs_self (B k))).trans_lt hkB

/-- For every $m \ge 3$, the $2$-valued coset group of
$(\mathbb{Z}/m\mathbb{Z}) * (\mathbb{Z}/m\mathbb{Z})$ has exponential growth. -/
theorem hasExponentialGrowth_zm_zm_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    NValuedDynamics.HasExponentialGrowth
      (NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2)))
        (cosetGen m 2)) := by
  set r : ℝ := nBonacciConstant (m - 1)
  set D : ℝ := (m : ℝ) * r - 2 * ((m : ℝ) - 1)
  have hr_gt : 1 < r := (nBonacciConstant_mem_Ioo (by omega : 2 ≤ m - 1)).1
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  have hD_pos : 0 < D := zm_zm_denom_pos hm
  have hev :=
    (growth_zm_zm_asymptotic hm).eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  rw [NValuedDynamics.hasExponentialGrowth_iff]
  refine ⟨r, hr_gt, r / (2 * D), by positivity, N, fun k hk ↦ ?_⟩
  have hk_ge : 1 / 2 ≤
      (NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2)))
          (cosetGen m 2) k : ℝ) / (r ^ (k + 1) / D) := hN k hk
  have hden_pos : 0 < r ^ (k + 1) / D := div_pos (pow_pos hr_pos (k + 1)) hD_pos
  have hmul := (le_div_iff₀ hden_pos).mp hk_ge
  calc
    (r / (2 * D)) * r ^ k = (1 / 2) * (r ^ (k + 1) / D) := by
      rw [pow_succ']
      field_simp
    _ ≤ (NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2)))
          (cosetGen m 2) k : ℝ) := hmul

/-- The $2$-valued coset group of $\mathbb{Z}/3\mathbb{Z} * \mathbb{Z}/3\mathbb{Z}$ has
exponential growth. -/
theorem hasExponentialGrowth_z3z3 :
    NValuedDynamics.HasExponentialGrowth
      (NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2))) (cosetGen 3 2)) :=
  hasExponentialGrowth_zm_zm_of_three_le (m := 3) (by omega)

/-- The $2$-valued coset group of $\mathbb{Z}/3\mathbb{Z} * \mathbb{Z}/3\mathbb{Z}$ does not have
polynomial growth. -/
theorem not_hasPolynomialGrowth_z3z3 :
    ¬ NValuedDynamics.HasPolynomialGrowth
      (NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2))) (cosetGen 3 2)) :=
  hasExponentialGrowth_z3z3.not_hasPolynomialGrowth

/-- For $m \ge 2$, the $2$-valued coset group of
$(\mathbb{Z}/m\mathbb{Z}) * (\mathbb{Z}/m\mathbb{Z})$ has polynomial growth if and only if
$m = 2$. -/
theorem hasPolynomialGrowth_zm_zm_iff {m : ℕ} (hm : 2 ≤ m) :
    NValuedDynamics.HasPolynomialGrowth
      (NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2))) (cosetGen m 2)) ↔
      m = 2 := by
  constructor
  · intro hpoly
    by_contra hm2
    exact (hasExponentialGrowth_zm_zm_of_three_le (m := m) (by omega)).not_hasPolynomialGrowth
      hpoly
  · rintro rfl
    exact (hasPolynomialGrowth_z2_free_iff (s := 2) (by omega)).mpr rfl

end NBonacciAndZmFreeZm

end Papers.arxiv_2401_12718
