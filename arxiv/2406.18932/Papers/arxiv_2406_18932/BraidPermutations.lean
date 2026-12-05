module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Stump, "Chow and augmented Chow polynomials as evaluations of Poincaré-extended
ab-indices", arXiv:2406.18932 (2025-10-20 revision), https://arxiv.org/abs/2406.18932. Original
paper copyright (c) 2024-2025 Christian Stump, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Permutations of $\{2, \dots, n+1\}$ and Tailor-Made Inversion Sequences

This module formalizes Christian Stump's tailor-made inversion sequence bijection
$\sigma \mapsto \mathrm{Inv}(\sigma)$ between one-line permutations of $\{2, \dots, n+1\}$ and
bounded integer tuples $(a_1, \dots, a_n)$ with $a_i \in \{1, \dots, n + 1 - i\}$, together with
its prefix subtraction identity, the six-row $n = 3$ calculation table, and adjacent-descent
preservation.

## Main declarations

- `Papers.«arxiv-2406.18932».BraidPerm`, `Papers.«arxiv-2406.18932».card_braidPerm`,
  `Papers.«arxiv-2406.18932».BraidInvTuple`, `Papers.«arxiv-2406.18932».card_braidInvTuple`,
  `Papers.«arxiv-2406.18932».invSeq`: permutations of $\{2, \dots, n+1\}$ in one-line notation,
  bounded inversion tuples $(a_1, \dots, a_n)$ with $a_i \in \{1, \dots, n+1-i\}$, and the
  inversion sequence map $\mathrm{Inv}(\sigma)$.
- `Papers.«arxiv-2406.18932».card_le_le_apply`,
  `Papers.«arxiv-2406.18932».invSeq_apply_eq_sub_prefix`,
  `Papers.«arxiv-2406.18932».example_invSeq_three`,
  `Papers.«arxiv-2406.18932».invSeq_injective`, `Papers.«arxiv-2406.18932».invSeq_bijective`,
  `Papers.«arxiv-2406.18932».invSeqEquiv`, `Papers.«arxiv-2406.18932».invSeq_lt_iff`: the prefix
  formula for $\mathrm{Inv}(\sigma)_i$, the six-row $n = 3$ calculation, bijectivity of
  $\mathrm{Inv}$, and preservation of adjacent descents.

## Source correspondence

In `24-06_Stu.tex` (`\label{sec:typeA}`):

- Lines 624--633 and `\eqref{eq:partialinv}`: `BraidPerm`, `BraidInvTuple`, `invSeq`,
  `card_le_le_apply`, `invSeq_apply_eq_sub_prefix`.
- Lines 635--649 ($n = 3$ inversion-sequence table): `example_invSeq_three`.
- Line 650 (bijection $\sigma \mapsto \mathrm{Inv}(\sigma)$): `invSeq_injective`,
  `invSeq_bijective`, `invSeqEquiv`.
- Line 684 (descent equivalence $\sigma_i > \sigma_{i+1} \iff a_i > a_{i+1}$): `invSeq_lt_iff`.

-/

public section

open Finset

namespace Papers.arxiv_2406_18932

/-! ### 1. Permutations of $\{2, \dots, n+1\}$ and Tailor-Made Inversion Sequences -/

/-- One-line permutations $\sigma = [\sigma_1, \dots, \sigma_n]$ of $\{2, \dots, n + 1\}$,
represented as injective maps `Fin n → ℕ` taking values in `Finset.Icc 2 (n + 1)`. -/
@[expose] def BraidPerm (n : ℕ) : Type :=
  {σ : Fin n → ℕ // Function.Injective σ ∧ ∀ i : Fin n, σ i ∈ Icc 2 (n + 1)}

/-- Extensionality for `BraidPerm n`. -/
@[ext]
theorem BraidPerm.ext {n : ℕ} {σ τ : BraidPerm n} (h : ∀ i : Fin n, σ.1 i = τ.1 i) : σ = τ :=
  Subtype.ext (funext h)

/-- Decidable equality on `BraidPerm n`. -/
instance instDecidableEqBraidPerm (n : ℕ) : DecidableEq (BraidPerm n) :=
  inferInstanceAs
    (DecidableEq {σ : Fin n → ℕ // Function.Injective σ ∧ ∀ i : Fin n, σ i ∈ Icc 2 (n + 1)})

/-- Every entry of `σ : BraidPerm n` lies in `Finset.Icc 2 (n + 1)`. -/
theorem BraidPerm.apply_mem_Icc {n : ℕ} (σ : BraidPerm n) (i : Fin n) :
    σ.1 i ∈ Icc 2 (n + 1) :=
  σ.2.2 i

/-- Every entry of `σ : BraidPerm n` is at least `2`. -/
theorem BraidPerm.two_le_apply {n : ℕ} (σ : BraidPerm n) (i : Fin n) : 2 ≤ σ.1 i :=
  (mem_Icc.mp (σ.2.2 i)).1

/-- Every entry of `σ : BraidPerm n` is at most `n + 1`. -/
theorem BraidPerm.apply_le_succ {n : ℕ} (σ : BraidPerm n) (i : Fin n) : σ.1 i ≤ n + 1 :=
  (mem_Icc.mp (σ.2.2 i)).2

/-- The image of `Finset.univ` under `σ : BraidPerm n` is `Finset.Icc 2 (n + 1)`. -/
@[simp]
theorem BraidPerm.image_eq_Icc {n : ℕ} (σ : BraidPerm n) :
    univ.image σ.1 = Icc 2 (n + 1) :=
  eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ ↦ σ.2.2 i)
    (by rw [card_image_of_injective _ σ.2.1, card_univ, Fintype.card_fin, Nat.card_Icc]; omega)

private noncomputable def braidPermEquivPerm (n : ℕ) : BraidPerm n ≃ Equiv.Perm (Fin n) where
  toFun σ := Equiv.ofBijective
    (fun i : Fin n ↦ ⟨σ.1 i - 2, by
      have h1 := σ.two_le_apply i; have h2 := σ.apply_le_succ i; omega⟩)
    (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨fun i j hij ↦ by
      have hsub : σ.1 i - 2 = σ.1 j - 2 := congrArg Fin.val hij
      have h1 := σ.two_le_apply i; have h2 := σ.two_le_apply j
      exact σ.2.1 (by omega), rfl⟩)
  invFun π := ⟨fun i ↦ (π i).1 + 2,
    ⟨fun i j hij ↦ by dsimp only at hij; exact π.injective (Fin.ext (by omega)),
      fun i ↦ by dsimp only; exact mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  left_inv σ := by ext i; dsimp [Equiv.ofBijective]; have := σ.two_le_apply i; omega
  right_inv π := by ext i; dsimp [Equiv.ofBijective]; omega

/-- Finite-type structure on `BraidPerm n`, constructed from filtered tuples in
`Fintype.piFinset (fun _ : Fin n ↦ Icc 2 (n + 1))`. -/
instance instFintypeBraidPerm (n : ℕ) : Fintype (BraidPerm n) :=
  let S : Finset (Fin n → ℕ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Icc 2 (n + 1)).filter fun σ ↦ Function.Injective σ
  let f : {σ // σ ∈ S} → BraidPerm n :=
    fun s ↦ ⟨s.1, (mem_filter.mp s.2).2, Fintype.mem_piFinset.mp (mem_filter.mp s.2).1⟩
  let emb : {σ // σ ∈ S} ↪ BraidPerm n :=
    ⟨f, fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : BraidPerm n → _) h)⟩
  { elems := S.attach.map emb
    complete := fun σ ↦ mem_map.mpr
      ⟨⟨σ.1, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr σ.2.2, σ.2.1⟩⟩, mem_attach _ _, rfl⟩ }

/-- There are `n!` permutations in `BraidPerm n`. -/
@[simp]
theorem card_braidPerm (n : ℕ) : Fintype.card (BraidPerm n) = n.factorial := by
  rw [Fintype.card_congr (braidPermEquivPerm n), Fintype.card_perm, Fintype.card_fin]

/-- Bounded inversion tuples $a = (a_1, \dots, a_n)$ satisfying $a_i \in \{1, \dots, n + 1 - i\}$
(indexed $0$-based by `i : Fin n` as `a i ∈ Finset.Icc 1 (n - i.1)`). -/
@[expose] def BraidInvTuple (n : ℕ) : Type :=
  {a : Fin n → ℕ // ∀ i : Fin n, a i ∈ Icc 1 (n - i.1)}

/-- Extensionality for `BraidInvTuple n`. -/
@[ext]
theorem BraidInvTuple.ext {n : ℕ} {a b : BraidInvTuple n} (h : ∀ i : Fin n, a.1 i = b.1 i) :
    a = b :=
  Subtype.ext (funext h)

/-- Decidable equality on `BraidInvTuple n`. -/
instance instDecidableEqBraidInvTuple (n : ℕ) : DecidableEq (BraidInvTuple n) :=
  inferInstanceAs (DecidableEq {a : Fin n → ℕ // ∀ i : Fin n, a i ∈ Icc 1 (n - i.1)})

/-- Finite-type structure on `BraidInvTuple n` via `Fintype.piFinset`. -/
instance instFintypeBraidInvTuple (n : ℕ) : Fintype (BraidInvTuple n) :=
  let S : Finset (Fin n → ℕ) := Fintype.piFinset fun i : Fin n ↦ Icc 1 (n - i.1)
  let f : {a // a ∈ S} → BraidInvTuple n := fun s ↦ ⟨s.1, Fintype.mem_piFinset.mp s.2⟩
  let emb : {a // a ∈ S} ↪ BraidInvTuple n :=
    ⟨f, fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : BraidInvTuple n → _) h)⟩
  { elems := S.attach.map emb
    complete := fun a ↦ mem_map.mpr ⟨⟨a.1, Fintype.mem_piFinset.mpr a.2⟩, mem_attach _ _, rfl⟩ }

private lemma prod_sub_val_eq_factorial : ∀ n : ℕ, (∏ i : Fin n, (n - i.1)) = n.factorial
  | 0 => rfl
  | n + 1 => by
      have hprod : (∏ j : Fin n, (n + 1 - (j.succ).1)) = ∏ j : Fin n, (n - j.1) :=
        prod_congr rfl fun j _ ↦ by rw [Fin.val_succ]; omega
      rw [Fin.prod_univ_succ, Fin.val_zero, Nat.sub_zero, hprod, prod_sub_val_eq_factorial n,
        Nat.factorial_succ]

private def braidInvTupleEquivPi (n : ℕ) :
    BraidInvTuple n ≃ ∀ i : Fin n, Icc 1 (n - i.1) where
  toFun a i := ⟨a.1 i, a.2 i⟩
  invFun f := ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- There are `n!` bounded inversion tuples in `BraidInvTuple n`. -/
@[simp]
theorem card_braidInvTuple (n : ℕ) : Fintype.card (BraidInvTuple n) = n.factorial := by
  rw [Fintype.card_congr (braidInvTupleEquivPi n), Fintype.card_pi]
  have hcongr : (∏ i : Fin n, Fintype.card (Icc 1 (n - i.1))) = ∏ i : Fin n, (n - i.1) :=
    prod_congr rfl fun i _ ↦ by rw [Fintype.card_coe, Nat.card_Icc]; omega
  rw [hcongr, prod_sub_val_eq_factorial]

/-- The tailor-made inversion sequence $\mathrm{Inv}(\sigma) = (a_1, \dots, a_n)$ of a permutation
`σ : BraidPerm n`, defined by $a_i = \#\{j \ge i \mid \sigma_j \le \sigma_i\}$. -/
@[expose] def invSeq {n : ℕ} (σ : BraidPerm n) : BraidInvTuple n :=
  ⟨fun i ↦ #{j : Fin n | i ≤ j ∧ σ.1 j ≤ σ.1 i}, fun i ↦ by
    rw [mem_Icc]
    refine ⟨card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, le_rfl, le_rfl⟩⟩, ?_⟩
    have hsub : ({j : Fin n | i ≤ j ∧ σ.1 j ≤ σ.1 i} : Finset (Fin n)) ⊆ Ici i :=
      fun j hj ↦ mem_Ici.mpr (mem_filter.mp hj).2.1
    exact (card_le_card hsub).trans_eq (by rw [Fin.card_Ici])⟩

/-- Explicit subtype formula for `invSeq`. -/
theorem invSeq_def {n : ℕ} (σ : BraidPerm n) :
    (invSeq σ).1 = fun i : Fin n ↦ #{j : Fin n | i ≤ j ∧ σ.1 j ≤ σ.1 i} := rfl

/-- Coordinate evaluation of `invSeq σ` at `i : Fin n`. -/
@[simp, grind =]
theorem invSeq_apply {n : ℕ} (σ : BraidPerm n) (i : Fin n) :
    (invSeq σ).1 i = #{j : Fin n | i ≤ j ∧ σ.1 j ≤ σ.1 i} := rfl

/-! ### 2. Prefix Subtraction Identity, $n = 3$ Table, Bijectivity, and Descent Preservation -/

private lemma card_filter_le_apply {n : ℕ} (σ : BraidPerm n) (i : Fin n) :
    #{j : Fin n | σ.1 j ≤ σ.1 i} = σ.1 i - 1 := by
  let T : Finset (Fin n) := univ.filter fun j : Fin n ↦ σ.1 j ≤ σ.1 i
  have himg : T.image σ.1 = Icc 2 (σ.1 i) := by
    ext k
    simp only [T, mem_image, mem_filter, mem_univ, true_and, mem_Icc]
    refine ⟨?_, fun ⟨hk2, hki⟩ ↦ ?_⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨σ.two_le_apply j, hj⟩
    · have hk_mem : k ∈ Icc 2 (n + 1) := mem_Icc.mpr ⟨hk2, hki.trans (σ.apply_le_succ i)⟩
      rw [← σ.image_eq_Icc, mem_image] at hk_mem
      rcases hk_mem with ⟨j, -, rfl⟩
      exact ⟨j, hki, rfl⟩
  have hcard := card_image_of_injective T σ.2.1
  rw [himg, Nat.card_Icc] at hcard
  change #T = σ.1 i - 1
  have h2 := σ.two_le_apply i
  omega

private lemma prefix_add_invSeq_eq_apply {n : ℕ} (σ : BraidPerm n) (i : Fin n) :
    #{j : Fin n | j ≤ i ∧ σ.1 j ≤ σ.1 i} + (invSeq σ).1 i = σ.1 i := by
  let P : Finset (Fin n) := univ.filter fun j : Fin n ↦ j ≤ i ∧ σ.1 j ≤ σ.1 i
  let S : Finset (Fin n) := univ.filter fun j : Fin n ↦ i ≤ j ∧ σ.1 j ≤ σ.1 i
  have hunion : P ∪ S = univ.filter (fun j : Fin n ↦ σ.1 j ≤ σ.1 i) := by
    ext j
    simp only [P, S, mem_union, mem_filter, mem_univ, true_and]
    refine ⟨fun h ↦ h.elim And.right And.right, fun h ↦ ?_⟩
    rcases le_total j i with hji | hij
    · exact Or.inl ⟨hji, h⟩
    · exact Or.inr ⟨hij, h⟩
  have hinter : P ∩ S = {i} := by
    ext j
    simp only [P, S, mem_inter, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1.1 h2.1, fun h ↦ by
      subst h; exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩⟩
  have hcard := card_union_add_card_inter P S
  rw [hunion, hinter, card_singleton, card_filter_le_apply] at hcard
  rw [invSeq_apply]
  change #P + #S = σ.1 i
  have h2 := σ.two_le_apply i
  omega

/-- Guarding bound for truncated subtraction: for every `σ : BraidPerm n` and `i : Fin n`, the
number of prefix indices `j ≤ i` with `σ.1 j ≤ σ.1 i` is strictly less than `σ.1 i`. -/
theorem card_le_le_apply {n : ℕ} (σ : BraidPerm n) (i : Fin n) :
    #{j : Fin n | j ≤ i ∧ σ.1 j ≤ σ.1 i} < σ.1 i := by
  have hsum := prefix_add_invSeq_eq_apply σ i
  have hpos : 1 ≤ (invSeq σ).1 i := (mem_Icc.mp ((invSeq σ).2 i)).1
  omega

/-- Partial-permutation formula for `invSeq`: the `i`-th entry of $\mathrm{Inv}(\sigma)$ equals
$\sigma_i - \#\{j \le i \mid \sigma_j \le \sigma_i\}$. -/
theorem invSeq_apply_eq_sub_prefix {n : ℕ} (σ : BraidPerm n) (i : Fin n) :
    (invSeq σ).1 i = σ.1 i - #{j : Fin n | j ≤ i ∧ σ.1 j ≤ σ.1 i} := by
  have hsum := prefix_add_invSeq_eq_apply σ i
  omega

/-- Constructor helper packaging a triple `(x, y, z)` of distinct elements of `{2, 3, 4}` as an
element of `BraidPerm 3`. -/
@[expose] def mkBraidPerm3 (x y z : ℕ)
    (h : Function.Injective ![x, y, z] ∧ ∀ i : Fin 3, (![x, y, z] : Fin 3 → ℕ) i ∈ Icc 2 4) :
    BraidPerm 3 :=
  ⟨![x, y, z], h⟩

/-- Constructor helper packaging a triple `(a, b, c)` as an element of `BraidInvTuple 3`. -/
@[expose] def mkBraidInvTuple3 (a b c : ℕ)
    (h : ∀ i : Fin 3, (![a, b, c] : Fin 3 → ℕ) i ∈ Icc 1 (3 - i.1)) :
    BraidInvTuple 3 :=
  ⟨![a, b, c], h⟩

/-- Verification of all six rows of the $n = 3$ inversion-sequence table on permutations of
$\{2, 3, 4\}$:
`[2, 3, 4] ↦ (1, 1, 1)`, `[2, 4, 3] ↦ (1, 2, 1)`, `[3, 2, 4] ↦ (2, 1, 1)`,
`[3, 4, 2] ↦ (2, 2, 1)`, `[4, 2, 3] ↦ (3, 1, 1)`, and `[4, 3, 2] ↦ (3, 2, 1)`. -/
theorem example_invSeq_three :
    invSeq (mkBraidPerm3 2 3 4 (by decide)) = mkBraidInvTuple3 1 1 1 (by decide) ∧
    invSeq (mkBraidPerm3 2 4 3 (by decide)) = mkBraidInvTuple3 1 2 1 (by decide) ∧
    invSeq (mkBraidPerm3 3 2 4 (by decide)) = mkBraidInvTuple3 2 1 1 (by decide) ∧
    invSeq (mkBraidPerm3 3 4 2 (by decide)) = mkBraidInvTuple3 2 2 1 (by decide) ∧
    invSeq (mkBraidPerm3 4 2 3 (by decide)) = mkBraidInvTuple3 3 1 1 (by decide) ∧
    invSeq (mkBraidPerm3 4 3 2 (by decide)) = mkBraidInvTuple3 3 2 1 (by decide) := by
  decide

private lemma image_Ici_eq_sdiff_image_Iio {n : ℕ} (σ : BraidPerm n) (i : Fin n) :
    (Ici i).image σ.1 = Icc 2 (n + 1) \ (Iio i).image σ.1 := by
  ext x
  simp only [mem_image, mem_Ici, mem_sdiff, mem_Iio]
  refine ⟨?_, fun ⟨hx, hnot⟩ ↦ ?_⟩
  · rintro ⟨j, hij, rfl⟩
    exact ⟨σ.2.2 j, fun ⟨k, hki, hkj⟩ ↦ absurd (σ.2.1 hkj ▸ hki) (not_lt_of_ge hij)⟩
  · rw [← σ.image_eq_Icc, mem_image] at hx
    rcases hx with ⟨j, -, rfl⟩
    exact ⟨j, le_of_not_gt fun hji ↦ hnot ⟨j, hji, rfl⟩, rfl⟩

private lemma card_filter_le_lt_of_lt {R : Finset ℕ} {a b : ℕ} (hb : b ∈ R) (hab : a < b) :
    #(R.filter (· ≤ a)) < #(R.filter (· ≤ b)) := by
  refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
  · exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans hab.le⟩
  · have hb_in : b ∈ R.filter (· ≤ a) := heq ▸ mem_filter.mpr ⟨hb, le_rfl⟩
    exact not_le_of_gt hab (mem_filter.mp hb_in).2

/-- The inversion sequence map `invSeq` on `BraidPerm n` is injective. -/
theorem invSeq_injective (n : ℕ) : Function.Injective (invSeq (n := n)) := by
  intro σ τ hEq
  suffices hall : ∀ m : ℕ, ∀ (hm : m < n), σ.1 ⟨m, hm⟩ = τ.1 ⟨m, hm⟩ by
    ext ⟨m, hm⟩; exact hall m hm
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    let i : Fin n := ⟨m, hm⟩
    have hIio : (Iio i).image σ.1 = (Iio i).image τ.1 :=
      image_congr fun j hj ↦ ih j.1 (Fin.lt_def.mp (mem_Iio.mp hj)) j.2
    let R : Finset ℕ := Icc 2 (n + 1) \ (Iio i).image σ.1
    have hRσ : (Ici i).image σ.1 = R := image_Ici_eq_sdiff_image_Iio σ i
    have hRτ : (Ici i).image τ.1 = R := by rw [image_Ici_eq_sdiff_image_Iio τ i, ← hIio]
    have hcard_eq : ∀ (π : BraidPerm n), (Ici i).image π.1 = R →
        (invSeq π).1 i = #(R.filter (· ≤ π.1 i)) := fun π hπ ↦ by
      rw [invSeq_apply, ← hπ, filter_image, card_image_of_injective _ π.2.1]
      congr 1; ext j; simp [mem_Ici]
    have hval : #(R.filter (· ≤ σ.1 i)) = #(R.filter (· ≤ τ.1 i)) := by
      rw [← hcard_eq σ hRσ, ← hcard_eq τ hRτ, hEq]
    have hmemσ : σ.1 i ∈ R := hRσ ▸ mem_image_of_mem σ.1 (mem_Ici.mpr le_rfl)
    have hmemτ : τ.1 i ∈ R := hRτ ▸ mem_image_of_mem τ.1 (mem_Ici.mpr le_rfl)
    rcases lt_trichotomy (σ.1 i) (τ.1 i) with hlt | heq | hgt
    · exact absurd hval (card_filter_le_lt_of_lt hmemτ hlt).ne
    · exact heq
    · exact absurd hval.symm (card_filter_le_lt_of_lt hmemσ hgt).ne

/-- The inversion sequence map `invSeq : BraidPerm n → BraidInvTuple n` is bijective. -/
theorem invSeq_bijective (n : ℕ) : Function.Bijective (invSeq (n := n)) :=
  (Fintype.bijective_iff_injective_and_card invSeq).mpr
    ⟨invSeq_injective n, by rw [card_braidPerm, card_braidInvTuple]⟩

/-- Equivalence `BraidPerm n ≃ BraidInvTuple n` induced by the inversion-sequence bijection
$\sigma \mapsto \mathrm{Inv}(\sigma)$. -/
noncomputable def invSeqEquiv (n : ℕ) : BraidPerm n ≃ BraidInvTuple n :=
  Equiv.ofBijective invSeq (invSeq_bijective n)

/-- Forward evaluation of `invSeqEquiv` agrees with `invSeq`. -/
@[simp, grind =]
theorem invSeqEquiv_apply {n : ℕ} (σ : BraidPerm n) :
    invSeqEquiv n σ = invSeq σ := by
  simp [invSeqEquiv]

/-- Applying `invSeq` to `(invSeqEquiv n).symm a` recovers `a`. -/
@[simp]
theorem invSeq_invSeqEquiv_symm {n : ℕ} (a : BraidInvTuple n) :
    invSeq ((invSeqEquiv n).symm a) = a :=
  (invSeqEquiv n).apply_symm_apply a

/-- Applying `(invSeqEquiv n).symm` to `invSeq σ` recovers `σ`. -/
@[simp]
theorem invSeqEquiv_symm_invSeq {n : ℕ} (σ : BraidPerm n) :
    (invSeqEquiv n).symm (invSeq σ) = σ :=
  (invSeqEquiv n).symm_apply_apply σ

/-- Adjacent-descent preservation under `invSeq`: for every permutation `σ : BraidPerm n` and
adjacent index pair `(i, i + 1)` with `i + 1 < n`, $\mathrm{Inv}(\sigma)_{i+1} <
\mathrm{Inv}(\sigma)_i$ holds if and only if $\sigma_{i+1} < \sigma_i$. -/
theorem invSeq_lt_iff {n : ℕ} (σ : BraidPerm n) {i : ℕ} (hi : i + 1 < n) :
    (invSeq σ).1 ⟨i + 1, hi⟩ < (invSeq σ).1 ⟨i, Nat.lt_of_succ_lt hi⟩ ↔
      σ.1 ⟨i + 1, hi⟩ < σ.1 ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  let i₀ : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
  let i₁ : Fin n := ⟨i + 1, hi⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  let A₀ : Finset (Fin n) := univ.filter fun j : Fin n ↦ i₀ ≤ j ∧ σ.1 j ≤ σ.1 i₀
  let A₁ : Finset (Fin n) := univ.filter fun j : Fin n ↦ i₁ ≤ j ∧ σ.1 j ≤ σ.1 i₁
  rw [invSeq_apply, invSeq_apply]
  change #A₁ < #A₀ ↔ σ.1 i₁ < σ.1 i₀
  refine ⟨fun hcard ↦ ?_, fun hlt ↦ ?_⟩
  · refine lt_of_le_of_ne ?_ (fun hEq ↦ hne (σ.2.1 hEq.symm))
    by_contra! hlt
    have hi₀_mem : i₀ ∈ A₀ := mem_filter.mpr ⟨mem_univ _, le_rfl, le_rfl⟩
    have hi₁_mem : i₁ ∈ A₁ := mem_filter.mpr ⟨mem_univ _, le_rfl, le_rfl⟩
    have hsub : A₀.erase i₀ ⊆ A₁.erase i₁ := fun j hj ↦ by
      obtain ⟨hj_ne₀, hjA₀⟩ := mem_erase.mp hj
      obtain ⟨-, hij₀, hσj⟩ := mem_filter.mp hjA₀
      have hij₁ : i₁ ≤ j := by
        change i + 1 ≤ j.1
        have hlt₀ : i < j.1 := lt_of_le_of_ne hij₀ fun hval ↦ hj_ne₀ (Fin.ext hval.symm)
        omega
      have hj_ne₁ : j ≠ i₁ := fun h ↦ by subst h; exact not_le_of_gt hlt hσj
      exact mem_erase.mpr ⟨hj_ne₁, mem_filter.mpr ⟨mem_univ _, hij₁, hσj.trans hlt.le⟩⟩
    have hle_erase := card_le_card hsub
    have hc₀ := card_erase_add_one hi₀_mem
    have hc₁ := card_erase_add_one hi₁_mem
    omega
  · refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ ?_, fun hEq ↦ ?_⟩)
    · obtain ⟨-, hij₁, hσj⟩ := mem_filter.mp hj
      have hij₀ : i₀ ≤ j := le_trans (show i₀ ≤ i₁ from Nat.le_succ i) hij₁
      exact mem_filter.mpr ⟨mem_univ _, hij₀, hσj.trans hlt.le⟩
    · have hi₀A₁ : i₀ ∈ A₁ := by rw [hEq]; exact mem_filter.mpr ⟨mem_univ _, le_rfl, le_rfl⟩
      have hij₁ : i + 1 ≤ i := (mem_filter.mp hi₀A₁).2.1
      omega

end Papers.arxiv_2406_18932
