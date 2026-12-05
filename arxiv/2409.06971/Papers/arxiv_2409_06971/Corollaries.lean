module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Fernau, Carolina Haase, Stefan
   Hoffmann, Mikhail Volkov, "Winning Strategies for the Synchronization Game on Subclasses of
   Finite Automata", arXiv:2409.06971, https://arxiv.org/abs/2409.06971, DOI:
   https://doi.org/10.4204/EPTCS.407.6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06971.MainTheorem

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases

/-! # Corollaries: Definite, Commutative, and Weakly Acyclic Automata (Section 4.1)

This module formalizes Section 4.1 of Fernau, Haase, Hoffmann, and Volkov, *Winning Strategies for
the Synchronization Game on Subclasses of Finite Automata* (`arXiv:2409.06971`, DOI
`10.4204/EPTCS.407.6`), showing that definite, commutative, and weakly acyclic DFAs are all
DS-automata and hence that Theorem 1 (`thm:main`) subsumes the earlier winning strategies of
[FMV] and [FUN22].

## Main definitions

* `IsWeaklyKDefinite`, `IsKDefinite`, `IsDefinite` (Definition 3, `def:definite`): definite DFAs.
* `IsCommutativeAutomaton`: DFAs with commutative transition monoid.
* `Reachable`, `IsWeaklyAcyclic`: state reachability and weakly acyclic DFAs.

## Main results

* `isDefinite_iff_forall_aliceWinningStrategy`: a finite DFA over a nonempty finite alphabet is
  definite iff Alice wins by arbitrary choices of moves.
* `definite_transitionMonoid_not_nilpotentOverKernel_counterexample` and
  `transitionSemigroup_isNilpotentOverKernel_of_isWeaklyKDefinite`: counterexample and sharp
  repair for the Section 4.1 remark on transition monoids vs. transition semigroups of definite
  DFAs (see `README.md` under `## Formalization Notes`).
* `isDSAutomaton_of_isDefinite`, `isAAutomaton_of_isDefinite`: definite DFAs are DS-automata and
  hence A-automata.
* `isDSAutomaton_of_isCommutativeAutomaton`, `isAAutomaton_of_isCommutativeAutomaton`,
  `aliceWinningStrategy_oblivious_of_isCommutativeAutomaton`: commutative DFAs are DS-automata
  and synchronizing commutative DFAs are A-automata.
* `isRTrivial_transitionMonoid_of_isWeaklyAcyclic`, `isDSAutomaton_of_isWeaklyAcyclic`,
  `isAAutomaton_of_isWeaklyAcyclic`: weakly acyclic DFAs have $\mathfrak{R}$-trivial transition
  monoids, hence are DS-automata, and synchronizing weakly acyclic DFAs are A-automata.
-/

public section

namespace Papers.arxiv_2409_06971

universe u v

/-! ### Definite Automata (Definition 3 & Section 4.1) -/

section DefiniteAutomata

variable {Q : Type u} {α : Type v}

/-- **Definition 3 (`def:definite`)**: A DFA `A` is weakly `k`-definite if every word of length
at least `k` is a reset word. -/
def IsWeaklyKDefinite (A : Cslib.FLTS Q α) (k : ℕ) : Prop :=
  ∀ w : List α, k ≤ w.length → A.IsSyncTrace w

/-- Characterization of `IsWeaklyKDefinite`. -/
theorem isWeaklyKDefinite_iff (A : Cslib.FLTS Q α) (k : ℕ) :
    IsWeaklyKDefinite A k ↔ ∀ w : List α, k ≤ w.length → A.IsSyncTrace w := by rfl

/-- Weak `k`-definiteness is monotone in `k`. -/
theorem IsWeaklyKDefinite.mono {A : Cslib.FLTS Q α} {k₁ k₂ : ℕ}
    (h : IsWeaklyKDefinite A k₁) (hk : k₁ ≤ k₂) : IsWeaklyKDefinite A k₂ :=
  fun w hw ↦ h w (le_trans hk hw)

/-- **Definition 3 (`def:definite`)**: A DFA `A` is `k`-definite if it is weakly `k`-definite
and (when `k > 0`) not weakly `(k - 1)`-definite. -/
def IsKDefinite (A : Cslib.FLTS Q α) (k : ℕ) : Prop :=
  IsWeaklyKDefinite A k ∧ (0 < k → ¬ IsWeaklyKDefinite A (k - 1))

/-- Characterization of `IsKDefinite` as the minimal `k` for which `A` is weakly `k`-definite. -/
theorem isKDefinite_iff_forall_lt (A : Cslib.FLTS Q α) (k : ℕ) :
    IsKDefinite A k ↔ IsWeaklyKDefinite A k ∧ ∀ j < k, ¬ IsWeaklyKDefinite A j := by
  constructor
  · rintro ⟨hk, hmin⟩
    refine ⟨hk, fun j hj hwk ↦ hmin (by omega) (hwk.mono (by omega))⟩
  · rintro ⟨hk, hlt⟩
    exact ⟨hk, fun hpos ↦ hlt (k - 1) (by omega)⟩

/-- **Definition 3 (`def:definite`)**: A DFA is definite if it is `k`-definite for some `k : ℕ`. -/
def IsDefinite (A : Cslib.FLTS Q α) : Prop :=
  ∃ k : ℕ, IsKDefinite A k

/-- A DFA is definite iff it is weakly `k`-definite for some `k : ℕ`. -/
theorem isDefinite_iff_exists_weaklyKDefinite (A : Cslib.FLTS Q α) :
    IsDefinite A ↔ ∃ k : ℕ, IsWeaklyKDefinite A k := by
  classical
  constructor
  · rintro ⟨k, hk, _⟩
    exact ⟨k, hk⟩
  · intro h
    refine ⟨Nat.find h, Nat.find_spec h, fun hpos ↦ ?_⟩
    exact Nat.find_min h (by omega)

/-- Every definite DFA over a nonempty alphabet is synchronizing. -/
theorem hasSyncTrace_of_isDefinite [Nonempty α] {A : Cslib.FLTS Q α} (hdef : IsDefinite A) :
    A.HasSyncTrace := by
  obtain ⟨k, hk⟩ := (isDefinite_iff_exists_weaklyKDefinite A).mp hdef
  obtain ⟨a₀⟩ := ‹Nonempty α›
  exact ⟨List.replicate k a₀, hk _ (by simp)⟩

/-- On a definite DFA, Alice wins with any strategy whatsoever (choosing moves arbitrarily). -/
theorem aliceWinningStrategy_of_isDefinite {A : Cslib.FLTS Q α} (hdef : IsDefinite A)
    (σA : List α → α) : AliceWinningStrategy A σA := by
  obtain ⟨k, hk⟩ := (isDefinite_iff_exists_weaklyKDefinite A).mp hdef
  rw [aliceWinningStrategy_iff]
  intro σB
  exact ⟨k, hk (playWord σA σB k) (by simp)⟩

/-- Section 4.1 characterization: a DFA over a finite alphabet is definite if and only if every
strategy for Alice is a winning strategy (Alice wins by arbitrary move choices). -/
theorem isDefinite_iff_forall_aliceWinningStrategy [Finite α] (A : Cslib.FLTS Q α) :
    IsDefinite A ↔ ∀ σA : List α → α, AliceWinningStrategy A σA := by
  classical
  refine ⟨fun hdef σA ↦ aliceWinningStrategy_of_isDefinite hdef σA, fun hall ↦ ?_⟩
  by_contra hnot
  rw [isDefinite_iff_exists_weaklyKDefinite] at hnot
  simp only [isWeaklyKDefinite_iff] at hnot
  push Not at hnot
  let _ : Fintype α := Fintype.ofFinite α
  let Ext : List α → Prop := fun u ↦
    ∀ k : ℕ, ∃ v : List α, k ≤ v.length ∧ ¬ A.IsSyncTrace (u ++ v)
  have hExt_nil : Ext [] := by
    intro k
    obtain ⟨w, hwlen, hwnot⟩ := hnot k
    exact ⟨w, hwlen, by simpa using hwnot⟩
  have hExt_not_sync : ∀ {u : List α}, Ext u → ¬ A.IsSyncTrace u := by
    intro u hu hsync
    obtain ⟨v, _, hv⟩ := hu 0
    exact hv (isSyncTrace_append_right A hsync v)
  have hExt_step : ∀ {u : List α}, Ext u → ∃ a : α, Ext (u ++ [a]) := by
    intro u hu
    by_contra hno
    simp only [Ext] at hno
    push Not at hno
    choose bound hbound using hno
    let K : ℕ := Finset.univ.sup bound + 1
    obtain ⟨v, hvlen, hvnot⟩ := hu K
    have hv_ne : v ≠ [] := by
      intro hnil
      rw [hnil] at hvlen
      simp [K] at hvlen
    obtain ⟨a, v', rfl⟩ := List.exists_cons_of_ne_nil hv_ne
    have hle : bound a ≤ v'.length := by
      have hsup : bound a ≤ Finset.univ.sup bound := Finset.le_sup (Finset.mem_univ a)
      simp only [List.length_cons] at hvlen
      omega
    have hsync : A.IsSyncTrace ((u ++ [a]) ++ v') := hbound a v' hle
    exact hvnot (by simpa [List.append_assoc] using hsync)
  let seq : ℕ → {u : List α // Ext u} :=
    Nat.rec ⟨[], hExt_nil⟩ fun _ ih ↦
      ⟨ih.1 ++ [Classical.choose (hExt_step ih.2)], Classical.choose_spec (hExt_step ih.2)⟩
  let f : ℕ → α := fun n ↦ Classical.choose (hExt_step (seq n).2)
  have hseq_succ : ∀ n : ℕ, (seq (n + 1)).1 = (seq n).1 ++ [f n] := fun _ ↦ rfl
  let σ : List α → α := fun w ↦ f w.length
  have hplay : ∀ n : ℕ, playWord σ σ n = (seq n).1 := by
    intro n
    induction n with
    | zero => exact playWord_zero σ σ
    | succ n ih =>
      rw [playWord_succ, ih, hseq_succ]
      have hlen : (seq n).1.length = n := by
        rw [← ih, playWord_length]
      simp [σ, hlen]
  obtain ⟨n, hn⟩ := (aliceWinningStrategy_iff A σ).mp (hall σ) σ
  rw [hplay n] at hn
  exact hExt_not_sync (seq n).2 hn

private theorem isBijective_of_mul_eq_one_right_action [Finite Q]
    {u x v : (Function.End Q)ᵐᵒᵖ} (h : u * x * v = 1) :
    Function.Bijective x.unop := by
  have hcomp : v.unop ∘ (x.unop ∘ u.unop) = id := by
    funext q
    exact congrFun (congrArg MulOpposite.unop h) q
  have hxu_inj : Function.Injective (x.unop ∘ u.unop) :=
    Function.LeftInverse.injective (g := v.unop) (congrFun hcomp)
  have hxu_bij : Function.Bijective (x.unop ∘ u.unop) :=
    Finite.injective_iff_bijective.mp hxu_inj
  have hx_surj : Function.Surjective x.unop := hxu_bij.2.of_comp
  exact Finite.surjective_iff_bijective.mp hx_surj

/-- Every definite DFA with finite state set is a DS-automaton (Section 4.1). -/
theorem isDSAutomaton_of_isDefinite [Finite Q] (A : Cslib.FLTS Q α) (hdef : IsDefinite A) :
    IsDSAutomaton A := by
  obtain ⟨k, hk⟩ := (isDefinite_iff_exists_weaklyKDefinite A).mp hdef
  rw [isDSAutomaton_iff, isDS_iff]
  intro τ hτ x y hτx hτy
  by_cases hτ1 : τ = 1
  · subst hτ1
    have hfactor_eq_one : ∀ z : transitionMonoid A, GreenD (1 : transitionMonoid A) z → z = 1 := by
      intro z hz
      obtain ⟨u, v, huv⟩ := greenJLe_iff.mp (greenJ_iff_greenJLe.mp (greenJ_of_greenD hz)).1
      have h1 : (1 : transitionMonoid A) =
          (u.unoneD 1) * z * (v.unoneD 1) := by
        apply WithOne.coe_injective
        cases u using WithOne.cases_on with
        | one =>
          cases v using WithOne.cases_on with
          | one => simpa using huv
          | coe v' => simpa [WithOne.coe_mul] using huv
        | coe u' =>
          cases v using WithOne.cases_on with
          | one => simpa [WithOne.coe_mul] using huv
          | coe v' => simpa [WithOne.coe_mul] using huv
      have hz_bij : Function.Bijective z.1.unop :=
        isBijective_of_mul_eq_one_right_action (congrArg Subtype.val h1.symm)
      obtain ⟨w, hw⟩ := (mem_transitionMonoid_iff_exists_word A).mp z.2
      cases w with
      | nil =>
        exact Subtype.ext (by rw [← hw, wordTransformation_nil]; rfl)
      | cons a rest =>
        let wk : List α := (List.replicate k (a :: rest)).flatten
        have hwk_len : k ≤ wk.length := by
          have hlen : wk.length = k * (a :: rest).length := by
            simp [wk]
          rw [hlen]
          exact Nat.le_mul_of_pos_right k (Nat.succ_pos _)
        have hwk_const : IsConstTransformation (wordTransformation A wk) :=
          (isConstTransformation_wordTransformation_iff A wk).mpr (hk wk hwk_len)
        have hwk_eq_all : ∀ n : ℕ,
            wordTransformation A (List.replicate n (a :: rest)).flatten = z.1 ^ n := by
          intro n
          induction n with
          | zero => simp [wordTransformation_nil]
          | succ n ih =>
            simp only [List.replicate_succ, List.flatten_cons]
            rw [wordTransformation_append, hw, ih, pow_succ']
        have hwk_eq : wordTransformation A wk = z.1 ^ k := hwk_eq_all k
        have hpow_bij : ∀ n : ℕ, Function.Bijective (z.1 ^ n).unop := by
          intro n
          induction n with
          | zero => exact Function.bijective_id
          | succ n ih =>
            rw [pow_succ']
            exact ih.comp hz_bij
        have hsub : Subsingleton Q := by
          refine ⟨fun q₁ q₂ ↦ (hpow_bij k).1 ?_⟩
          rw [← hwk_eq]
          exact (isConstTransformation_iff.mp hwk_const) q₁ q₂
        apply Subtype.ext
        apply MulOpposite.unop_injective
        funext q
        exact Subsingleton.elim _ _
    have hx1 : x = 1 := hfactor_eq_one x hτx
    have hy1 : y = 1 := hfactor_eq_one y hτy
    rw [hx1, hy1, mul_one]
    exact greenD_refl 1
  · obtain ⟨w, hw⟩ := (mem_transitionMonoid_iff_exists_word A).mp τ.2
    have hw_ne : w ≠ [] := by
      intro hnil
      subst hnil
      exact hτ1 (Subtype.ext (by rw [← hw, wordTransformation_nil]; rfl))
    obtain ⟨σ, hσ⟩ := isRegularElem_iff.mp hτ
    obtain ⟨u, hu⟩ := (mem_transitionMonoid_iff_exists_word A).mp σ.2
    have hτ_iter : ∀ n : ℕ, τ = (τ * σ) ^ n * τ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_assoc, ← ih]
        exact hσ.symm
    have hpow_word : ∀ n : ℕ,
        ((τ * σ) ^ n * τ).1 = wordTransformation A ((List.replicate n (w ++ u)).flatten ++ w) := by
      intro n
      induction n with
      | zero => simpa using hw.symm
      | succ n ih =>
        rw [pow_succ', mul_assoc, Submonoid.coe_mul, Submonoid.coe_mul, ih, ← hw, ← hu,
          List.replicate_succ, List.flatten_cons, List.append_assoc]
        simp only [wordTransformation_append]
    have hτ_const : IsConstTransformation τ.1 := by
      have hlen : k ≤ ((List.replicate k (w ++ u)).flatten ++ w).length := by
        have hpos : 1 ≤ w.length := List.length_pos_iff.mpr hw_ne
        have h1 : ((List.replicate k (w ++ u)).flatten ++ w).length =
            k * (w.length + u.length) + w.length := by
          simp
        rw [h1]
        have h2 : k ≤ k * (w.length + u.length) := Nat.le_mul_of_pos_right k (by omega)
        omega
      rw [hτ_iter k, hpow_word k]
      exact (isConstTransformation_wordTransformation_iff A _).mpr (hk _ hlen)
    have hxy_const : IsConstTransformation (x * y).1 := by
      obtain ⟨p, q, hpq⟩ := greenJLe_iff.mp (greenJ_iff_greenJLe.mp (greenJ_of_greenD hτx)).2
      have hx_const : IsConstTransformation x.1 := by
        cases p using WithOne.cases_on with
        | one =>
          cases q using WithOne.cases_on with
          | one =>
            have hxeq : x = τ := WithOne.coe_injective (by simpa using hpq)
            rwa [hxeq]
          | coe q' =>
            have hxeq : x = τ * q' := WithOne.coe_injective (by simpa [WithOne.coe_mul] using hpq)
            rw [hxeq]
            exact hτ_const.mul_right q'.1
        | coe p' =>
          cases q using WithOne.cases_on with
          | one =>
            have hxeq : x = p' * τ := WithOne.coe_injective (by simpa [WithOne.coe_mul] using hpq)
            rw [hxeq, Submonoid.coe_mul, mul_const_eq hτ_const]
            exact hτ_const
          | coe q' =>
            have hxeq : x = p' * τ * q' :=
              WithOne.coe_injective (by simpa [WithOne.coe_mul] using hpq)
            rw [hxeq, Submonoid.coe_mul, Submonoid.coe_mul, mul_const_eq hτ_const]
            exact hτ_const.mul_right q'.1
      exact hx_const.mul_right y.1
    have hR : GreenR τ (x * y) := by
      rw [greenR_iff]
      right
      exact ⟨τ, x * y, Subtype.ext (mul_const_eq hτ_const).symm,
        Subtype.ext (mul_const_eq hxy_const).symm⟩
    exact greenD_of_greenR hR

/-- Corollary of Theorem 1: every definite DFA with finite state set and nonempty alphabet is an
A-automaton. -/
theorem isAAutomaton_of_isDefinite [Finite Q] [Nonempty α] (A : Cslib.FLTS Q α)
    (hdef : IsDefinite A) : IsAAutomaton A :=
  isAAutomaton_of_isDSAutomaton A (hasSyncTrace_of_isDefinite hdef)
    (isDSAutomaton_of_isDefinite A hdef)

/-- **Sharp repair for the Section 4.1 definiteness remark** ([Zalcstein 1972, Theorem 3]): for
any weakly `k`-definite DFA (`k ≥ 1`) over a nonempty alphabet, the *transition semigroup*
`transitionSemigroup A` (transformations of nonempty words) is `k`-nilpotent over its kernel. -/
theorem transitionSemigroup_isNilpotentOverKernel_of_isWeaklyKDefinite [Nonempty α]
    (A : Cslib.FLTS Q α) {k : ℕ} (hk : 0 < k) (hdef : IsWeaklyKDefinite A k) :
    IsNilpotentOverKernelAt (transitionSemigroup A) k := by
  let C : Set (transitionSemigroup A) := {ζ : transitionSemigroup A | IsConstTransformation ζ.1}
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let w₀ : List α := List.replicate k a₀
  have hw₀_ne : w₀ ≠ [] := by
    intro hnil
    have hlen : w₀.length = k := List.length_replicate
    rw [hnil] at hlen
    simp at hlen
    omega
  have hw₀_mem : wordTransformation A w₀ ∈ transitionSemigroup A :=
    wordTransformation_mem_transitionSemigroup A hw₀_ne
  have hw₀_const : IsConstTransformation (wordTransformation A w₀) :=
    (isConstTransformation_wordTransformation_iff A w₀).mpr (hdef w₀ (by simp [w₀]))
  have hC_ideal : IsSemigroupIdeal C := by
    refine ⟨⟨⟨wordTransformation A w₀, hw₀_mem⟩, hw₀_const⟩, ?_, ?_⟩
    · intro τ ζ hζ
      change IsConstTransformation (τ.1 * ζ.1)
      rw [mul_const_eq hζ]
      exact hζ
    · intro τ ζ hζ
      exact hζ.mul_right τ.1
  have hC_min : ∀ I : Set (transitionSemigroup A), IsSemigroupIdeal I → C ⊆ I := by
    intro I hI ζ hζ
    obtain ⟨x, hx⟩ := hI.nonempty
    have heq : x * ζ = ζ := Subtype.ext (mul_const_eq hζ)
    rw [← heq]
    exact hI.mul_mem_right ζ x hx
  have hKer : C = semigroupKernel (transitionSemigroup A) :=
    eq_semigroupKernel_of_isSemigroupIdeal hC_ideal hC_min
  rw [isNilpotentOverKernelAt_iff]
  refine ⟨hk, fun a l hlen ↦ ?_⟩
  rw [← hKer]
  have hprod_word : ∀ (x : transitionSemigroup A) (xs : List (transitionSemigroup A)),
      ∃ w : List α, xs.length + 1 ≤ w.length ∧ (semigroupProd x xs).1 = wordTransformation A w := by
    intro x xs
    induction xs generalizing x with
    | nil =>
      obtain ⟨w, hw_ne, hw_eq⟩ := (mem_transitionSemigroup_iff_exists_nonempty_word A).mp x.2
      exact ⟨w, List.length_pos_iff.mpr hw_ne, by rw [semigroupProd_nil, hw_eq]⟩
    | cons y xs ih =>
      obtain ⟨w₁, hw₁_ne, hw₁_eq⟩ := (mem_transitionSemigroup_iff_exists_nonempty_word A).mp x.2
      obtain ⟨w₂, hw₂_len, hw₂_eq⟩ := ih y
      refine ⟨w₁ ++ w₂, ?_, ?_⟩
      · have h1 : 1 ≤ w₁.length := List.length_pos_iff.mpr hw₁_ne
        simp only [List.length_append, List.length_cons]
        omega
      · rw [semigroupProd_cons, semigroupProd_mul_left]
        change x.1 * (semigroupProd y xs).1 = wordTransformation A (w₁ ++ w₂)
        rw [wordTransformation_append, hw₁_eq, hw₂_eq]
  obtain ⟨w, hwlen, hweq⟩ := hprod_word a l
  change IsConstTransformation (semigroupProd a l).1
  rw [hweq]
  exact (isConstTransformation_wordTransformation_iff A w).mpr (hdef w (by omega))

/-- Concrete 2-state, 1-letter 1-definite DFA witnessing that the *transition monoid* (including
the identity map) of a definite DFA need not be nilpotent over its kernel (Section 4.1
formalization note). -/
def definiteCounterexample : Cslib.FLTS (Fin 2) (Fin 1) where
  tr _ _ := 0

/-- `definiteCounterexample` is 1-definite (hence definite). -/
theorem isKDefinite_definiteCounterexample : IsKDefinite definiteCounterexample 1 := by
  refine ⟨fun w hw ↦ ?_, fun _ h0 ↦ ?_⟩
  · cases w with
    | nil => simp at hw
    | cons a rest =>
      intro q₁ q₂
      have hconst : ∀ q : Fin 2, definiteCounterexample.mtr q (a :: rest) =
          definiteCounterexample.mtr 0 rest := fun _ ↦ rfl
      rw [hconst q₁, hconst q₂]
  · have hnil : definiteCounterexample.IsSyncTrace [] := h0 [] (Nat.zero_le _)
    have h01 := hnil 0 1
    exact absurd h01 (by decide)

/-- The transition monoid of the 1-definite DFA `definiteCounterexample` is not nilpotent over
its kernel, because `1^m = 1 ∉ Ker T(A)` for every positive integer `m`. -/
theorem definite_transitionMonoid_not_nilpotentOverKernel_counterexample :
    IsDefinite definiteCounterexample ∧
      ¬ IsNilpotentOverKernel (transitionMonoid definiteCounterexample) := by
  refine ⟨⟨1, isKDefinite_definiteCounterexample⟩, fun hnil ↦ ?_⟩
  obtain ⟨m, hm⟩ := isNilpotentOverKernel_iff.mp hnil
  obtain ⟨hmpos, hnil_m⟩ := isNilpotentOverKernelAt_iff.mp hm
  have h1_prod : ∀ n : ℕ,
      semigroupProd (1 : transitionMonoid definiteCounterexample) (List.replicate n 1) = 1 := by
    intro n
    induction n with
    | zero => exact semigroupProd_nil 1
    | succ n ih =>
      rw [List.replicate_succ, semigroupProd_cons, mul_one, ih]
  have h1_ker : (1 : transitionMonoid definiteCounterexample) ∈
      semigroupKernel (transitionMonoid definiteCounterexample) := by
    have hlen : (List.replicate (m - 1) (1 : transitionMonoid definiteCounterexample)).length + 1 =
        m := by
      rw [List.length_replicate]
      omega
    have hmem := hnil_m 1 (List.replicate (m - 1) 1) hlen
    rwa [h1_prod (m - 1)] at hmem
  have hsync : definiteCounterexample.HasSyncTrace :=
    hasSyncTrace_of_isDefinite ⟨1, isKDefinite_definiteCounterexample⟩
  have hconst : IsConstTransformation (1 : transitionMonoid definiteCounterexample).1 :=
    (hasSyncTrace_iff_semigroupKernel_const definiteCounterexample).mp hsync 1 h1_ker
  have h01 : (0 : Fin 2) = 1 := (isConstTransformation_iff.mp hconst) 0 1
  exact absurd h01 (by decide)

end DefiniteAutomata

/-! ### Commutative Automata (Section 4.1) -/

section CommutativeAutomata

variable {Q : Type u} {α : Type v}

/-- A DFA is commutative if its transition monoid is commutative (`x * y = y * x`). -/
def IsCommutativeAutomaton (A : Cslib.FLTS Q α) : Prop :=
  ∀ x y : transitionMonoid A, x * y = y * x

/-- Characterization of `IsCommutativeAutomaton`. -/
theorem isCommutativeAutomaton_iff (A : Cslib.FLTS Q α) :
    IsCommutativeAutomaton A ↔ ∀ x y : transitionMonoid A, x * y = y * x := by rfl

/-- Every commutative DFA is a DS-automaton (Section 4.1). -/
theorem isDSAutomaton_of_isCommutativeAutomaton (A : Cslib.FLTS Q α)
    (hcomm : IsCommutativeAutomaton A) : IsDSAutomaton A := by
  let instComm : CommSemigroup (transitionMonoid A) :=
    { mul := (· * ·)
      mul_assoc := mul_assoc
      mul_comm := hcomm }
  exact (isDSAutomaton_iff A).mpr (@isDS_of_commSemigroup (transitionMonoid A) instComm)

/-- Corollary of Theorem 1: every synchronizing commutative DFA with finite state set is an
A-automaton. -/
theorem isAAutomaton_of_isCommutativeAutomaton [Finite Q] (A : Cslib.FLTS Q α)
    (hsync : A.HasSyncTrace) (hcomm : IsCommutativeAutomaton A) : IsAAutomaton A :=
  isAAutomaton_of_isDSAutomaton A hsync (isDSAutomaton_of_isCommutativeAutomaton A hcomm)

/-- Direct oblivious winning strategy for Alice on a synchronizing commutative DFA ([FUN22,
Theorem 5.2], mentioned in Section 4.1): Alice simply plays the letters of a fixed reset word `w`,
ignoring Bob's moves. -/
theorem aliceWinningStrategy_oblivious_of_isCommutativeAutomaton [Nonempty α]
    (A : Cslib.FLTS Q α) (hcomm : IsCommutativeAutomaton A) {w : List α} (hw : A.IsSyncTrace w) :
    AliceWinningStrategy A (fun hist ↦ w.getD (hist.length / 2) (Classical.arbitrary α)) := by
  let a₀ := Classical.arbitrary α
  let σA : List α → α := fun hist ↦ w.getD (hist.length / 2) a₀
  rw [aliceWinningStrategy_iff]
  intro σB
  have hcomm_word : ∀ u v : List α,
      wordTransformation A (u ++ v) = wordTransformation A (v ++ u) := by
    intro u v
    have h1 := hcomm
      ⟨wordTransformation A u, wordTransformation_mem_transitionMonoid A u⟩
      ⟨wordTransformation A v, wordTransformation_mem_transitionMonoid A v⟩
    have h2 := congrArg Subtype.val h1
    simpa [wordTransformation_append] using h2
  have hfactor : ∀ k : ℕ, k ≤ w.length →
      ∃ b : List α,
        wordTransformation A (playWord σA σB (2 * k)) =
          wordTransformation A (w.take k) * wordTransformation A b := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨[], ?_⟩
      simp [playWord_zero, wordTransformation_nil]
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih (by omega)
      have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2, playWord_two_mul_add_two]
      set p := playWord σA σB (2 * k)
      set a := σA p
      set c := σB (p ++ [a])
      have hk_lt : k < w.length := by omega
      have ha_eq : a = w[k]'hk_lt := by
        have hlen : p.length / 2 = k := by
          simp [p, playWord_length]
        simp [a, σA, hlen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
      refine ⟨b ++ [c], ?_⟩
      calc
        wordTransformation A (p ++ [a, c])
            = wordTransformation A p * wordTransformation A [a] * wordTransformation A [c] := by
              rw [wordTransformation_append, wordTransformation_cons,
                wordTransformation_singleton, wordTransformation_singleton, mul_assoc]
        _ = wordTransformation A (w.take k) * wordTransformation A b *
              wordTransformation A [a] * wordTransformation A [c] := by rw [hb]
        _ = wordTransformation A (w.take k) *
              (wordTransformation A b * wordTransformation A [a]) *
              wordTransformation A [c] := by simp only [mul_assoc]
        _ = wordTransformation A (w.take k) *
              (wordTransformation A [a] * wordTransformation A b) *
              wordTransformation A [c] := by
              rw [← wordTransformation_append, hcomm_word b [a], wordTransformation_append]
        _ = (wordTransformation A (w.take k) * wordTransformation A [a]) *
              (wordTransformation A b * wordTransformation A [c]) := by simp only [mul_assoc]
        _ = wordTransformation A (w.take (k + 1)) * wordTransformation A (b ++ [c]) := by
              rw [← wordTransformation_append, ← wordTransformation_append, ha_eq,
                List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
  obtain ⟨b, hb⟩ := hfactor w.length le_rfl
  rw [List.take_length] at hb
  refine ⟨2 * w.length, ?_⟩
  rw [← isConstTransformation_wordTransformation_iff, hb]
  exact ((isConstTransformation_wordTransformation_iff A w).mpr hw).mul_right _

end CommutativeAutomata

/-! ### Weakly Acyclic Automata (Section 4.1) -/

section WeaklyAcyclicAutomata

variable {Q : Type u} {α : Type v}

/-- State `q` is reachable from `p` in `A` if `p · w = q` for some word `w` (taking `w = []`
covers `p = q`). -/
def Reachable (A : Cslib.FLTS Q α) (p q : Q) : Prop :=
  ∃ w : List α, A.mtr p w = q

/-- Characterization of `Reachable`. -/
theorem reachable_iff (A : Cslib.FLTS Q α) (p q : Q) :
    Reachable A p q ↔ ∃ w : List α, A.mtr p w = q := by rfl

/-- Reachability is reflexive. -/
theorem reachable_refl (A : Cslib.FLTS Q α) (p : Q) : Reachable A p p :=
  ⟨[], rfl⟩

/-- Reachability is transitive. -/
theorem reachable_trans {A : Cslib.FLTS Q α} {p q r : Q}
    (h1 : Reachable A p q) (h2 : Reachable A q r) : Reachable A p r := by
  obtain ⟨u, rfl⟩ := h1
  obtain ⟨v, rfl⟩ := h2
  exact ⟨u ++ v, Cslib.FLTS.mtr_append_eq⟩

/-- A DFA is weakly acyclic if its reachability relation is antisymmetric (hence a partial
order). -/
def IsWeaklyAcyclic (A : Cslib.FLTS Q α) : Prop :=
  ∀ p q : Q, Reachable A p q → Reachable A q p → p = q

/-- Characterization of `IsWeaklyAcyclic`. -/
theorem isWeaklyAcyclic_iff (A : Cslib.FLTS Q α) :
    IsWeaklyAcyclic A ↔ ∀ p q : Q, Reachable A p q → Reachable A q p → p = q := by rfl

/-- Brzozowski–Fich [BF80, Proposition 6.2]: the transition monoid of every weakly acyclic DFA
is `R`-trivial. -/
theorem isRTrivial_transitionMonoid_of_isWeaklyAcyclic (A : Cslib.FLTS Q α)
    (hwa : IsWeaklyAcyclic A) : IsRTrivial (transitionMonoid A) := by
  rw [isRTrivial_iff]
  intro τ₁ τ₂ hR
  rcases greenR_iff.mp hR with rfl | ⟨s, t, h1, h2⟩
  · rfl
  · obtain ⟨ws, hws⟩ := (mem_transitionMonoid_iff_exists_word A).mp s.2
    obtain ⟨wt, hwt⟩ := (mem_transitionMonoid_iff_exists_word A).mp t.2
    apply Subtype.ext
    apply MulOpposite.unop_injective
    funext q
    have hreach1 : Reachable A (τ₂.1.unop q) (τ₁.1.unop q) := by
      refine ⟨ws, ?_⟩
      have heq := congrFun (congrArg (fun x : transitionMonoid A ↦ x.1.unop) h1) q
      rw [Submonoid.coe_mul, MulOpposite.unop_mul, ← hws] at heq
      change τ₁.1.unop q = (wordTransformation A ws).unop (τ₂.1.unop q) at heq
      simpa [wordTransformation_unop] using heq.symm
    have hreach2 : Reachable A (τ₁.1.unop q) (τ₂.1.unop q) := by
      refine ⟨wt, ?_⟩
      have heq := congrFun (congrArg (fun x : transitionMonoid A ↦ x.1.unop) h2) q
      rw [Submonoid.coe_mul, MulOpposite.unop_mul, ← hwt] at heq
      change τ₂.1.unop q = (wordTransformation A wt).unop (τ₁.1.unop q) at heq
      simpa [wordTransformation_unop] using heq.symm
    exact (isWeaklyAcyclic_iff A).mp hwa _ _ hreach2 hreach1

/-- Every weakly acyclic DFA is a DS-automaton (by `[BF80, Proposition 6.2]` and Lemma 3). -/
theorem isDSAutomaton_of_isWeaklyAcyclic (A : Cslib.FLTS Q α) (hwa : IsWeaklyAcyclic A) :
    IsDSAutomaton A :=
  (isDSAutomaton_iff A).mpr
    (isDS_of_isRTrivial (isRTrivial_transitionMonoid_of_isWeaklyAcyclic A hwa))

/-- Corollary of Theorem 1: every synchronizing weakly acyclic DFA with finite state set is an
A-automaton. -/
theorem isAAutomaton_of_isWeaklyAcyclic [Finite Q] (A : Cslib.FLTS Q α)
    (hsync : A.HasSyncTrace) (hwa : IsWeaklyAcyclic A) : IsAAutomaton A :=
  isAAutomaton_of_isDSAutomaton A hsync (isDSAutomaton_of_isWeaklyAcyclic A hwa)

end WeaklyAcyclicAutomata

end Papers.arxiv_2409_06971
