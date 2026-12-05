module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aard Vark, Yan X Zhang, "Folding Custom
   Gates with Verifier Input", arXiv:2401.11364, https://arxiv.org/abs/2401.11364. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Rat.Init
public import Papers.arxiv_2401_11364.Folding
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Origami: Folding Halo2 Lookup Arguments

This module formalizes Section 4 (`\label{sec:lookups}`, `main.tex:339-530`) of Aard Vark and
Yan X Zhang, *Folding Custom Gates with Verifier Input* (`arXiv:2401.11364`), showing that
Halo2-style lookup arguments fit inside the custom-gates-with-verifier-input folding framework.

## Main definitions

* `Papers.arxiv_2401_11364.IsLookup`, `Papers.arxiv_2401_11364.IsPermOf`,
  `Papers.arxiv_2401_11364.IsHalo2LookupWitness`: the lookup relation and Halo2 sorted-run
  permutation witness (`main.tex:347-351`).
* `Papers.arxiv_2401_11364.OrigamiSelectors`, `Papers.arxiv_2401_11364.OrigamiTrace`,
  `Papers.arxiv_2401_11364.OrigamiRelaxedPair`: selector columns `(Q^0, Q^{blind}, Q^{last})`,
  six trace columns `(A, S, A', S', Z, W)`, verifier input `(β, γ)`, and slack terms
  `E_1, ..., E_5` (`main.tex:357-366, 472-485`).
* `Papers.arxiv_2401_11364.origamiCGVISystem`: realization of the eight Origami lookup
  polynomials `f_1, ..., f_8` as a `CGVISystem` (`main.tex:358-365, 524-529`).
* `Papers.arxiv_2401_11364.origamiB1` through `Papers.arxiv_2401_11364.origamiB5`: the five
  explicit quadratic cross-term vectors (`main.tex:489-503`), with `γ` in `origamiB2`.
* `Papers.arxiv_2401_11364.origamiB2Literal`: the literal `β`-substituted `B_2` printed in
  `main.tex:493-495` (documented with a counterexample below).

## Main results

* `Papers.arxiv_2401_11364.isLookup_of_isHalo2LookupWitness` and
  `Papers.arxiv_2401_11364.exists_isHalo2LookupWitness_of_isLookup`: bidirectional soundness
  and completeness of the Halo2 permutation encoding of lookups (`main.tex:351`).
* `Papers.arxiv_2401_11364.origamiF1_fold` through `Papers.arxiv_2401_11364.origamiF8_fold`:
  explicit quadratic (`f_1, ..., f_5`) and linear (`f_6, ..., f_8`) folding identities
  (`main.tex:488-516`), together with exact agreement with `origamiCGVISystem`.
* `Papers.arxiv_2401_11364.origamiB2Literal_not_folding_identity`: counterexample showing that
  the literal `\beta` print typo in `main.tex:493-495` breaks the `f_2` folding identity when
  `β ≠ γ`.
* `Papers.arxiv_2401_11364.origami_singleFold_complete` and
  `Papers.arxiv_2401_11364.origami_fullFold_complete`: completeness of Origami single-fold and
  `N`-step folding.
* `Papers.arxiv_2401_11364.origami_worked_example`: verification of the concrete Section 4.2
  example (Tables 2–4, `main.tex:389-467`), including that the folded trace fails `IsLookup` while
  preserving the relaxed Origami constraints.
-/

public section

namespace Papers.arxiv_2401_11364

open MvPolynomial

/-! ### Section 4.1: Lookup relation and Halo2 sorted-permutation characterization -/

/-- A lookup relation (`main.tex:347`): every entry of `A` appears somewhere in `S`. -/
@[expose] def IsLookup {F : Type*} {m n : ℕ} (A : Fin m → F) (S : Fin n → F) : Prop :=
  ∀ i : Fin m, ∃ j : Fin n, A i = S j

/-- `v` is a permutation of `w` (`main.tex:351`). -/
@[expose] def IsPermOf {α : Type*} {n : ℕ} (v w : Fin n → α) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i, v i = w (σ i)

/-- A Halo2 lookup permutation witness `(A', S')` for `(A, S)` (`main.tex:351`): `A'` permutes `A`,
`S'` permutes `S`, row `0` satisfies `A' 0 = S' 0`, and every subsequent row satisfies either
`A' j = A' (j - 1)` or `A' j = S' j`. -/
@[expose] def IsHalo2LookupWitness {F : Type*} {n : ℕ} (A S A' S' : Fin n → F) : Prop :=
  IsPermOf A' A ∧ IsPermOf S' S ∧
    (∀ j : Fin n,
      (j.val = 0 → A' j = S' j) ∧
      (∀ hj : 0 < j.val, A' j = A' ⟨j.val - 1, by omega⟩ ∨ A' j = S' j))

/-- **Soundness of Halo2 lookup permutation encoding (`main.tex:351`)**: if `(A', S')` is a valid
Halo2 lookup witness for `(A, S)`, then `IsLookup A S` holds. -/
theorem isLookup_of_isHalo2LookupWitness {F : Type*} {n : ℕ} {A S A' S' : Fin n → F}
    (h : IsHalo2LookupWitness A S A' S') : IsLookup A S := by
  rcases h with ⟨⟨σA, hA'⟩, ⟨σS, hS'⟩, hrow⟩
  have haux : ∀ (k : ℕ) (hk : k < n), ∃ j : Fin n, A' ⟨k, hk⟩ = S j := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨σS ⟨0, hk⟩, ?_⟩
      rw [(hrow ⟨0, hk⟩).1 rfl, hS']
    | succ m ih =>
      intro hk
      rcases (hrow ⟨m + 1, hk⟩).2 (Nat.succ_pos m) with hprev | heq
      · obtain ⟨j, hj⟩ := ih (Nat.lt_of_succ_lt hk)
        exact ⟨j, by simpa using hprev.trans hj⟩
      · exact ⟨σS ⟨m + 1, hk⟩, heq.trans (hS' ⟨m + 1, hk⟩)⟩
  intro i
  obtain ⟨j, hj⟩ := haux (σA.symm i).val (σA.symm i).isLt
  refine ⟨j, ?_⟩
  have hAi : A i = A' (σA.symm i) := by rw [hA', Equiv.apply_symm_apply]
  rw [hAi]
  exact hj

/-- **Completeness of Halo2 lookup permutation encoding (`main.tex:351`)**: for equal-length
vectors `A, S : Fin n → F` satisfying `IsLookup A S`, there exist permutations `A', S'` forming a
valid Halo2 lookup witness. -/
theorem exists_isHalo2LookupWitness_of_isLookup {F : Type*} {n : ℕ} {A S : Fin n → F}
    (hlook : IsLookup A S) : ∃ A' S' : Fin n → F, IsHalo2LookupWitness A S A' S' := by
  classical
  -- Map each index `i` to the minimum index carrying value `A i`, so equal values receive
  -- equal keys.
  let key : Fin n → ℕ := fun i =>
    ((Finset.univ.filter fun k : Fin n => A k = A i).min'
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩).val
  have hkey_eq : ∀ i j : Fin n, key i = key j ↔ A i = A j := by
    intro i j
    constructor
    · intro h
      have hi_mem := Finset.min'_mem (Finset.univ.filter fun k : Fin n => A k = A i)
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      have hj_mem := Finset.min'_mem (Finset.univ.filter fun k : Fin n => A k = A j)
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
      have hmin : (Finset.univ.filter fun k : Fin n => A k = A i).min'
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩ =
          (Finset.univ.filter fun k : Fin n => A k = A j).min'
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩ := Fin.ext h
      have h1 := (Finset.mem_filter.mp hi_mem).2
      have h2 := (Finset.mem_filter.mp hj_mem).2
      rw [hmin] at h1
      exact h1.symm.trans h2
    · intro h
      have hset : (Finset.univ.filter fun k : Fin n => A k = A i) =
          (Finset.univ.filter fun k : Fin n => A k = A j) := by
        ext k; simp [h]
      simp only [key, hset]
  -- Sort `Fin n` by `key` via `Finset.sort` on the linear preorder induced by `key` + tie-breaker.
  let r : Fin n → Fin n → Prop := fun i j => key i < key j ∨ (key i = key j ∧ i ≤ j)
  have hr_trans : ∀ a b c, r a b → r b c → r a c := by
    rintro a b c (h1 | ⟨h1, h1'⟩) (h2 | ⟨h2, h2'⟩)
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1.symm ▸ h2)
    · exact Or.inr ⟨h1.trans h2, le_trans h1' h2'⟩
  have hr_antisymm : ∀ a b, r a b → r b a → a = b := by
    rintro a b (h1 | ⟨h1, h1'⟩) (h2 | ⟨h2, h2'⟩)
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd h1 (by omega)
    · exact absurd h2 (by omega)
    · exact le_antisymm h1' h2'
  have hr_total : ∀ a b, r a b ∨ r b a := by
    intro a b
    rcases lt_trichotomy (key a) (key b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨heq, hab⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
    · exact Or.inr (Or.inl hgt)
  have : Std.Total r := ⟨hr_total⟩
  have : IsTrans (Fin n) r := ⟨hr_trans⟩
  have : Std.Antisymm r := ⟨hr_antisymm⟩
  let L : List (Fin n) := Finset.univ.sort r
  have hL_len : L.length = n := by
    rw [Finset.length_sort, Finset.card_univ, Fintype.card_fin]
  have hL_nodup : L.Nodup := Finset.sort_nodup Finset.univ r
  have hL_sorted : L.Pairwise r := Finset.pairwise_sort Finset.univ r
  let fA : Fin n → Fin n := fun i => L[i.val]'(by omega)
  have hfA_inj : Function.Injective fA := by
    intro i j hij
    have hnd := (List.nodup_iff_injective_getElem.mp hL_nodup)
    have hval : (⟨i.val, by omega⟩ : Fin L.length) = ⟨j.val, by omega⟩ := hnd hij
    exact Fin.ext (by simpa using congrArg Fin.val hval)
  let σA : Equiv.Perm (Fin n) := Equiv.ofBijective fA ((Finite.injective_iff_bijective).mp hfA_inj)
  let A' : Fin n → F := fun i => A (σA i)
  have hkey_mono : ∀ i j : Fin n, i ≤ j → key (σA i) ≤ key (σA j) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hpair := List.pairwise_iff_getElem.mp hL_sorted i.val j.val (by omega) (by omega) hlt
      rcases hpair with h1 | ⟨h1, _⟩
      · exact le_of_lt h1
      · exact le_of_eq h1
  -- Define run starts `R`: positions `j` where `j = 0` or `A' j ≠ A' (j - 1)`.
  let isStart : Fin n → Prop := fun j =>
    j.val = 0 ∨ ∀ hj : 0 < j.val, A' j ≠ A' ⟨j.val - 1, by omega⟩
  let R : Finset (Fin n) := Finset.univ.filter isStart
  -- Equal values of `A'` cannot appear at two distinct run starts.
  have hA'_inj_on_R : Set.InjOn A' (R : Set (Fin n)) := by
    intro i hi j hj hAeq
    have hk_eq : key (σA i) = key (σA j) := (hkey_eq _ _).mpr hAeq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hj hi hAeq.symm hk_eq.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hj_pos : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le i.val) hlt
    let prev : Fin n := ⟨j.val - 1, by omega⟩
    have hi_le_prev : i ≤ prev := by change i.val ≤ j.val - 1; omega
    have hprev_le_j : prev ≤ j := by change j.val - 1 ≤ j.val; omega
    have h1 := hkey_mono i prev hi_le_prev
    have h2 := hkey_mono prev j hprev_le_j
    have hprev_key : key (σA prev) = key (σA j) := le_antisymm h2 (hk_eq ▸ h1)
    have hprev_A : A' j = A' prev := ((hkey_eq _ _).mp hprev_key).symm
    rcases (Finset.mem_filter.mp hj).2 with hj0 | hneq
    · omega
    · exact hneq hj_pos hprev_A
  -- For each `j ∈ R`, pick `g j` with `A' j = S (g j)`.
  let g : Fin n → Fin n := fun j => Classical.choose (hlook (σA j))
  have hg_spec : ∀ j : Fin n, A' j = S (g j) := fun j => Classical.choose_spec (hlook (σA j))
  have hg_inj : Set.InjOn g (R : Set (Fin n)) := by
    intro i hi j hj hgeq
    exact hA'_inj_on_R hi hj (by rw [hg_spec i, hg_spec j, hgeq])
  -- Extend the injection `g : R → g '' R` to a permutation `σS : Equiv.Perm (Fin n)`.
  let imgR : Finset (Fin n) := R.image g
  have hcard_eq : R.card = imgR.card := (Finset.card_image_of_injOn hg_inj).symm
  have hcompl_card : Fintype.card {x : Fin n // x ∉ R} = Fintype.card {y : Fin n // y ∉ imgR} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard_eq]
  let eCompl : {x : Fin n // x ∉ R} ≃ {y : Fin n // y ∉ imgR} :=
    Fintype.equivOfCardEq hcompl_card
  let fS : Fin n → Fin n := fun j =>
    if hj : j ∈ R then g j else (eCompl ⟨j, hj⟩).val
  have hfS_inj : Function.Injective fS := by
    intro i j hij
    by_cases hi : i ∈ R <;> by_cases hj : j ∈ R
    · simp only [fS, hi, hj, ↓reduceDIte] at hij
      exact hg_inj hi hj hij
    · simp only [fS, hi, hj, ↓reduceDIte] at hij
      have hmem : (eCompl ⟨j, hj⟩).val ∈ imgR := hij ▸ Finset.mem_image_of_mem g hi
      exact absurd hmem (eCompl ⟨j, hj⟩).property
    · simp only [fS, hi, hj, ↓reduceDIte] at hij
      have hmem : (eCompl ⟨i, hi⟩).val ∈ imgR := hij.symm ▸ Finset.mem_image_of_mem g hj
      exact absurd hmem (eCompl ⟨i, hi⟩).property
    · simp only [fS, hi, hj, ↓reduceDIte] at hij
      have hsub : eCompl ⟨i, hi⟩ = eCompl ⟨j, hj⟩ := Subtype.ext hij
      exact congrArg Subtype.val (eCompl.injective hsub)
  let σS : Equiv.Perm (Fin n) := Equiv.ofBijective fS ((Finite.injective_iff_bijective).mp hfS_inj)
  let S' : Fin n → F := fun i => S (σS i)
  refine ⟨A', S', ⟨σA, fun _ => rfl⟩, ⟨σS, fun _ => rfl⟩, fun j => ⟨?_, ?_⟩⟩
  · intro hj0
    have hjR : j ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl hj0⟩
    have hσS : σS j = g j := by simp [σS, fS, hjR]
    rw [show S' j = S (σS j) from rfl, hσS, ← hg_spec j]
  · intro hj_pos
    by_cases hprev : A' j = A' ⟨j.val - 1, by omega⟩
    · exact Or.inl hprev
    · right
      have hjR : j ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr fun _ => hprev⟩
      have hσS : σS j = g j := by simp [σS, fS, hjR]
      rw [show S' j = S (σS j) from rfl, hσS, ← hg_spec j]

/-! ### Section 4.3: Origami Relaxed Constraints, Cross Terms, and CGVI Realization -/

/-- Public selector vectors `(Q^0, Q^{blind}, Q^{last})` for Origami (`main.tex:357-385`). -/
@[ext]
structure OrigamiSelectors (F : Type*) (n : ℕ) where
  /-- Initial-row selector `Q^0`. -/
  qZero : Fin n → F
  /-- Blinding-row selector `Q^{blind}`. -/
  qBlind : Fin n → F
  /-- Last active-row selector `Q^{last}`. -/
  qLast : Fin n → F

/-- An Origami lookup trace with partial trace `T_0 = (A, S, A', S')` and verifier-dependent grand
product columns `T_1 = (Z, W)` (`main.tex:357, 524-529`). -/
@[ext]
structure OrigamiTrace (F : Type*) (n : ℕ) where
  /-- Lookup query column `A`. -/
  A : Fin n → F
  /-- Lookup table column `S`. -/
  S : Fin n → F
  /-- Permuted query column `A'`. -/
  A' : Fin n → F
  /-- Permuted table column `S'`. -/
  S' : Fin n → F
  /-- Grand-product column `Z` for `(A, A', β)`. -/
  Z : Fin n → F
  /-- Grand-product column `W` for `(S, S', γ)`. -/
  W : Fin n → F

/-- A relaxed Origami instance-witness pair `(u, β, γ, T, E_1, ..., E_5)` (`main.tex:472-485`). -/
@[ext]
structure OrigamiRelaxedPair (F : Type*) (n : ℕ) where
  /-- Homogenization scalar `u`. -/
  u : F
  /-- Verifier challenge `β`. -/
  β : F
  /-- Verifier challenge `γ`. -/
  γ : F
  /-- Six-column trace `(A, S, A', S', Z, W)`. -/
  trace : OrigamiTrace F n
  /-- Quadratic slack vector `E_1` for `f_1` (`main.tex:473`). -/
  E1 : Fin n → F
  /-- Quadratic slack vector `E_2` for `f_2` (`main.tex:474`). -/
  E2 : Fin n → F
  /-- Quadratic slack vector `E_3` for `f_3` (`main.tex:475`). -/
  E3 : Fin n → F
  /-- Quadratic slack vector `E_4` for `f_4` (`main.tex:476`). -/
  E4 : Fin n → F
  /-- Quadratic slack vector `E_5` for `f_5` (`main.tex:477`). -/
  E5 : Fin n → F

section OrigamiEquations

variable {F : Type*} [CommRing F] {n : ℕ} [NeZero n]

/-- Active-row mask `1 - q^{blind}_j - q^{last}_j` used in `f_1, f_2, f_5` (`main.tex:358-362`). -/
@[expose] def activeMask (sel : OrigamiSelectors F n) (j : Fin n) : F :=
  1 - sel.qBlind j - sel.qLast j

/-- Relaxed Origami constraint `f_1` (`main.tex:473`):
`(1 - Q^{blind} - Q^{last}) (Z[-1] (A' + β) - Z (A + β))`. -/
@[expose] def origamiF1 (sel : OrigamiSelectors F n) (β : F) (T : OrigamiTrace F n) (j : Fin n) :
    F :=
  activeMask sel j * (T.Z (j - 1) * (T.A' j + β) - T.Z j * (T.A j + β))

/-- Relaxed Origami constraint `f_2` (`main.tex:474`):
`(1 - Q^{blind} - Q^{last}) (W[-1] (S' + γ) - W (S + γ))`. -/
@[expose] def origamiF2 (sel : OrigamiSelectors F n) (γ : F) (T : OrigamiTrace F n) (j : Fin n) :
    F :=
  activeMask sel j * (T.W (j - 1) * (T.S' j + γ) - T.W j * (T.S j + γ))

/-- Relaxed Origami constraint `f_3` (`main.tex:475`): `Q^{last} (Z^2 - u Z)`. -/
@[expose] def origamiF3 (sel : OrigamiSelectors F n) (u : F) (T : OrigamiTrace F n) (j : Fin n) :
    F :=
  sel.qLast j * (T.Z j ^ 2 - u * T.Z j)

/-- Relaxed Origami constraint `f_4` (`main.tex:476`): `Q^{last} (W^2 - u W)`. -/
@[expose] def origamiF4 (sel : OrigamiSelectors F n) (u : F) (T : OrigamiTrace F n) (j : Fin n) :
    F :=
  sel.qLast j * (T.W j ^ 2 - u * T.W j)

/-- Relaxed Origami constraint `f_5` (`main.tex:477`):
`(1 - Q^{blind} - Q^{last}) (A' - S') (A' - A'[1])`. -/
@[expose] def origamiF5 (sel : OrigamiSelectors F n) (T : OrigamiTrace F n) (j : Fin n) : F :=
  activeMask sel j * (T.A' j - T.S' j) * (T.A' j - T.A' (j + 1))

/-- Linear Origami constraint `f_6` (`main.tex:478`): `Q^0 (A' - S')`. -/
@[expose] def origamiF6 (sel : OrigamiSelectors F n) (T : OrigamiTrace F n) (j : Fin n) : F :=
  sel.qZero j * (T.A' j - T.S' j)

/-- Linear Origami constraint `f_7` (`main.tex:479`): `Q^0 (Z - u)`. -/
@[expose] def origamiF7 (sel : OrigamiSelectors F n) (u : F) (T : OrigamiTrace F n) (j : Fin n) :
    F :=
  sel.qZero j * (T.Z j - u)

/-- Linear Origami constraint `f_8` (`main.tex:480`): `Q^0 (W - u)`. -/
@[expose] def origamiF8 (sel : OrigamiSelectors F n) (u : F) (T : OrigamiTrace F n) (j : Fin n) :
    F :=
  sel.qZero j * (T.W j - u)

/-- Explicit cross term `B_1` (`main.tex:490-492`). -/
@[expose] def origamiB1 (sel : OrigamiSelectors F n) (β₁ β₂ : F) (T₁ T₂ : OrigamiTrace F n)
    (j : Fin n) : F :=
  activeMask sel j *
    (T₁.Z (j - 1) * (T₂.A' j + β₂) + T₂.Z (j - 1) * (T₁.A' j + β₁) -
      T₁.Z j * (T₂.A j + β₂) - T₂.Z j * (T₁.A j + β₁))

/-- Repaired cross term `B_2` using `γ^{(1)}, γ^{(2)}` (repairing the copy-paste `\beta` typo in
`main.tex:493-495` to match `f_2` in `main.tex:474`). -/
@[expose] def origamiB2 (sel : OrigamiSelectors F n) (γ₁ γ₂ : F) (T₁ T₂ : OrigamiTrace F n)
    (j : Fin n) : F :=
  activeMask sel j *
    (T₁.W (j - 1) * (T₂.S' j + γ₂) + T₂.W (j - 1) * (T₁.S' j + γ₁) -
      T₁.W j * (T₂.S j + γ₂) - T₂.W j * (T₁.S j + γ₁))

/-- Literal printed cross term `B_2` from `main.tex:493-495` (which uses `β` instead of `γ`). -/
@[expose] def origamiB2Literal (sel : OrigamiSelectors F n) (β₁ β₂ : F)
    (T₁ T₂ : OrigamiTrace F n) (j : Fin n) : F :=
  activeMask sel j *
    (T₁.W (j - 1) * (T₂.S' j + β₂) + T₂.W (j - 1) * (T₁.S' j + β₁) -
      T₁.W j * (T₂.S j + β₂) - T₂.W j * (T₁.S j + β₁))

/-- Explicit cross term `B_3` (`main.tex:496, 503`). -/
@[expose] def origamiB3 (sel : OrigamiSelectors F n) (u₁ u₂ : F) (T₁ T₂ : OrigamiTrace F n)
    (j : Fin n) : F :=
  sel.qLast j * (2 * T₁.Z j * T₂.Z j - u₁ * T₂.Z j - u₂ * T₁.Z j)

/-- Explicit cross term `B_4` (`main.tex:497`). -/
@[expose] def origamiB4 (sel : OrigamiSelectors F n) (u₁ u₂ : F) (T₁ T₂ : OrigamiTrace F n)
    (j : Fin n) : F :=
  sel.qLast j * (2 * T₁.W j * T₂.W j - u₁ * T₂.W j - u₂ * T₁.W j)

/-- Explicit cross term `B_5` (`main.tex:498-500`). -/
@[expose] def origamiB5 (sel : OrigamiSelectors F n) (T₁ T₂ : OrigamiTrace F n) (j : Fin n) : F :=
  activeMask sel j *
    (2 * T₁.A' j * T₂.A' j - T₁.S' j * T₂.A' j - T₂.S' j * T₁.A' j -
      T₁.A' j * T₂.A' (j + 1) - T₂.A' j * T₁.A' (j + 1) +
      T₁.S' j * T₂.A' (j + 1) + T₂.S' j * T₁.A' (j + 1))

/-- Linear combination `T₁ + r • T₂` of two Origami traces. -/
@[expose] def OrigamiTrace.fold (T₁ T₂ : OrigamiTrace F n) (r : F) : OrigamiTrace F n where
  A := T₁.A + r • T₂.A
  S := T₁.S + r • T₂.S
  A' := T₁.A' + r • T₂.A'
  S' := T₁.S' + r • T₂.S'
  Z := T₁.Z + r • T₂.Z
  W := T₁.W + r • T₂.W

/-- Folding identity for `f_1` (`main.tex:473, 490-492, 508`). -/
theorem origamiF1_fold (sel : OrigamiSelectors F n) (β₁ β₂ r : F)
    (T₁ T₂ : OrigamiTrace F n) (j : Fin n) :
    origamiF1 sel (β₁ + r * β₂) (T₁.fold T₂ r) j =
      origamiF1 sel β₁ T₁ j + r ^ 2 * origamiF1 sel β₂ T₂ j +
        r * origamiB1 sel β₁ β₂ T₁ T₂ j := by
  simp only [origamiF1, origamiB1, OrigamiTrace.fold, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Folding identity for `f_2` with repaired `origamiB2` using `γ` (`main.tex:474, 508`). -/
theorem origamiF2_fold (sel : OrigamiSelectors F n) (γ₁ γ₂ r : F)
    (T₁ T₂ : OrigamiTrace F n) (j : Fin n) :
    origamiF2 sel (γ₁ + r * γ₂) (T₁.fold T₂ r) j =
      origamiF2 sel γ₁ T₁ j + r ^ 2 * origamiF2 sel γ₂ T₂ j +
        r * origamiB2 sel γ₁ γ₂ T₁ T₂ j := by
  simp only [origamiF2, origamiB2, OrigamiTrace.fold, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [NeZero n] in
/-- Folding identity for `f_3` (`main.tex:475, 496, 509-516`). -/
theorem origamiF3_fold (sel : OrigamiSelectors F n) (u₁ u₂ r : F)
    (T₁ T₂ : OrigamiTrace F n) (j : Fin n) :
    origamiF3 sel (u₁ + r * u₂) (T₁.fold T₂ r) j =
      origamiF3 sel u₁ T₁ j + r ^ 2 * origamiF3 sel u₂ T₂ j +
        r * origamiB3 sel u₁ u₂ T₁ T₂ j := by
  simp only [origamiF3, origamiB3, OrigamiTrace.fold, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [NeZero n] in
/-- Folding identity for `f_4` (`main.tex:476, 497, 508`). -/
theorem origamiF4_fold (sel : OrigamiSelectors F n) (u₁ u₂ r : F)
    (T₁ T₂ : OrigamiTrace F n) (j : Fin n) :
    origamiF4 sel (u₁ + r * u₂) (T₁.fold T₂ r) j =
      origamiF4 sel u₁ T₁ j + r ^ 2 * origamiF4 sel u₂ T₂ j +
        r * origamiB4 sel u₁ u₂ T₁ T₂ j := by
  simp only [origamiF4, origamiB4, OrigamiTrace.fold, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Folding identity for `f_5` (`main.tex:477, 498-500, 508`). -/
theorem origamiF5_fold (sel : OrigamiSelectors F n) (r : F)
    (T₁ T₂ : OrigamiTrace F n) (j : Fin n) :
    origamiF5 sel (T₁.fold T₂ r) j =
      origamiF5 sel T₁ j + r ^ 2 * origamiF5 sel T₂ j + r * origamiB5 sel T₁ T₂ j := by
  simp only [origamiF5, origamiB5, OrigamiTrace.fold, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [NeZero n] in
/-- Linear folding identity for `f_6` (`main.tex:478, 488, 506`). -/
theorem origamiF6_fold (sel : OrigamiSelectors F n) (r : F)
    (T₁ T₂ : OrigamiTrace F n) (j : Fin n) :
    origamiF6 sel (T₁.fold T₂ r) j = origamiF6 sel T₁ j + r * origamiF6 sel T₂ j := by
  simp only [origamiF6, OrigamiTrace.fold, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [NeZero n] in
/-- Linear folding identity for `f_7` (`main.tex:479, 488, 506`). -/
theorem origamiF7_fold (sel : OrigamiSelectors F n) (u₁ u₂ r : F)
    (T₁ T₂ : OrigamiTrace F n) (j : Fin n) :
    origamiF7 sel (u₁ + r * u₂) (T₁.fold T₂ r) j =
      origamiF7 sel u₁ T₁ j + r * origamiF7 sel u₂ T₂ j := by
  simp only [origamiF7, OrigamiTrace.fold, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [NeZero n] in
/-- Linear folding identity for `f_8` (`main.tex:480, 488, 506`). -/
theorem origamiF8_fold (sel : OrigamiSelectors F n) (u₁ u₂ r : F)
    (T₁ T₂ : OrigamiTrace F n) (j : Fin n) :
    origamiF8 sel (u₁ + r * u₂) (T₁.fold T₂ r) j =
      origamiF8 sel u₁ T₁ j + r * origamiF8 sel u₂ T₂ j := by
  simp only [origamiF8, OrigamiTrace.fold, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Satisfaction of the 8 relaxed Origami equations (`main.tex:473-480`). -/
@[expose] def OrigamiSatisfiesRelaxed (sel : OrigamiSelectors F n)
    (I : OrigamiRelaxedPair F n) : Prop :=
  (∀ j, origamiF1 sel I.β I.trace j = I.E1 j) ∧
  (∀ j, origamiF2 sel I.γ I.trace j = I.E2 j) ∧
  (∀ j, origamiF3 sel I.u I.trace j = I.E3 j) ∧
  (∀ j, origamiF4 sel I.u I.trace j = I.E4 j) ∧
  (∀ j, origamiF5 sel I.trace j = I.E5 j) ∧
  (∀ j, origamiF6 sel I.trace j = 0) ∧
  (∀ j, origamiF7 sel I.u I.trace j = 0) ∧
  (∀ j, origamiF8 sel I.u I.trace j = 0)

/-- Fold two relaxed Origami instance-witness pairs with challenge `r` (`main.tex:471-529`). -/
@[expose] def origamiSingleFold (sel : OrigamiSelectors F n)
    (I₁ I₂ : OrigamiRelaxedPair F n) (r : F) : OrigamiRelaxedPair F n where
  u := I₁.u + r * I₂.u
  β := I₁.β + r * I₂.β
  γ := I₁.γ + r * I₂.γ
  trace := I₁.trace.fold I₂.trace r
  E1 j := I₁.E1 j + r ^ 2 * I₂.E1 j + r * origamiB1 sel I₁.β I₂.β I₁.trace I₂.trace j
  E2 j := I₁.E2 j + r ^ 2 * I₂.E2 j + r * origamiB2 sel I₁.γ I₂.γ I₁.trace I₂.trace j
  E3 j := I₁.E3 j + r ^ 2 * I₂.E3 j + r * origamiB3 sel I₁.u I₂.u I₁.trace I₂.trace j
  E4 j := I₁.E4 j + r ^ 2 * I₂.E4 j + r * origamiB4 sel I₁.u I₂.u I₁.trace I₂.trace j
  E5 j := I₁.E5 j + r ^ 2 * I₂.E5 j + r * origamiB5 sel I₁.trace I₂.trace j

/-- **Completeness of Origami single-fold (`main.tex:471-529`)**: folding two satisfying relaxed
Origami instances yields a satisfying relaxed Origami instance for every challenge `r : F`. -/
theorem origami_singleFold_complete (sel : OrigamiSelectors F n)
    {I₁ I₂ : OrigamiRelaxedPair F n}
    (h₁ : OrigamiSatisfiesRelaxed sel I₁) (h₂ : OrigamiSatisfiesRelaxed sel I₂) (r : F) :
    OrigamiSatisfiesRelaxed sel (origamiSingleFold sel I₁ I₂ r) := by
  rcases h₁ with ⟨h11, h12, h13, h14, h15, h16, h17, h18⟩
  rcases h₂ with ⟨h21, h22, h23, h24, h25, h26, h27, h28⟩
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, fun j => ?_, fun j => ?_⟩
  · simpa [origamiSingleFold, h11 j, h21 j] using origamiF1_fold sel I₁.β I₂.β r I₁.trace I₂.trace j
  · simpa [origamiSingleFold, h12 j, h22 j] using origamiF2_fold sel I₁.γ I₂.γ r I₁.trace I₂.trace j
  · simpa [origamiSingleFold, h13 j, h23 j] using origamiF3_fold sel I₁.u I₂.u r I₁.trace I₂.trace j
  · simpa [origamiSingleFold, h14 j, h24 j] using origamiF4_fold sel I₁.u I₂.u r I₁.trace I₂.trace j
  · simpa [origamiSingleFold, h15 j, h25 j] using origamiF5_fold sel r I₁.trace I₂.trace j
  · simp [origamiSingleFold, origamiF6_fold, h16 j, h26 j]
  · simp [origamiSingleFold, origamiF7_fold, h17 j, h27 j]
  · simp [origamiSingleFold, origamiF8_fold, h18 j, h28 j]

/-- Promote an unrelaxed Origami execution `(β, γ, T)` (`u = 1`, `E_1 = ... = E_5 = 0`). -/
@[expose] def promoteOrigami (β γ : F) (T : OrigamiTrace F n) : OrigamiRelaxedPair F n where
  u := 1
  β := β
  γ := γ
  trace := T
  E1 := 0
  E2 := 0
  E3 := 0
  E4 := 0
  E5 := 0

/-- All-zero initial cumulative Origami instance. -/
@[expose] def zeroOrigamiPair : OrigamiRelaxedPair F n where
  u := 0
  β := 0
  γ := 0
  trace := ⟨0, 0, 0, 0, 0, 0⟩
  E1 := 0
  E2 := 0
  E3 := 0
  E4 := 0
  E5 := 0

/-- The all-zero Origami instance satisfies the relaxed Origami constraints. -/
theorem origami_satisfiesRelaxed_zero (sel : OrigamiSelectors F n) :
    OrigamiSatisfiesRelaxed sel zeroOrigamiPair := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, fun j => ?_, fun j => ?_⟩ <;>
    simp [zeroOrigamiPair, origamiF1, origamiF2, origamiF3, origamiF4, origamiF5,
      origamiF6, origamiF7, origamiF8]

/-- `N`-step Origami folding prover (`main.tex:524-529`). -/
def origamiFullFold (sel : OrigamiSelectors F n) :
    ∀ {N : ℕ}, (Fin N → F) → (Fin N → F) → (Fin N → OrigamiTrace F n) → (Fin N → F) →
      OrigamiRelaxedPair F n
  | 0, _, _, _, _ => zeroOrigamiPair
  | _ + 1, βs, γs, Ts, rs =>
    origamiSingleFold sel
      (origamiFullFold sel (fun i => βs i.castSucc) (fun i => γs i.castSucc)
        (fun i => Ts i.castSucc) (fun i => rs i.castSucc))
      (promoteOrigami (βs (Fin.last _)) (γs (Fin.last _)) (Ts (Fin.last _)))
      (rs (Fin.last _))

/-- **Completeness of `N`-step Origami folding (`main.tex:524-529`)**: folding `N` valid unrelaxed
Origami instances produces a satisfying relaxed Origami instance. -/
theorem origami_fullFold_complete (sel : OrigamiSelectors F n) :
    ∀ {N : ℕ} (βs γs : Fin N → F) (Ts : Fin N → OrigamiTrace F n) (rs : Fin N → F),
      (∀ i, OrigamiSatisfiesRelaxed sel (promoteOrigami (βs i) (γs i) (Ts i))) →
      OrigamiSatisfiesRelaxed sel (origamiFullFold sel βs γs Ts rs)
  | 0, _, _, _, _, _ => origami_satisfiesRelaxed_zero sel
  | _ + 1, βs, γs, Ts, rs, hvalid =>
    origami_singleFold_complete sel
      (origami_fullFold_complete sel (fun i => βs i.castSucc) (fun i => γs i.castSucc)
        (fun i => Ts i.castSucc) (fun i => rs i.castSucc) (fun i => hvalid i.castSucc))
      (hvalid (Fin.last _))
      (rs (Fin.last _))

/-! ### Embedding Origami directly into `CGVISystem` (`main.tex:376, 524-529`) -/

/-- Variable indices for Origami partial trace `T_0 = (A, S, A', S')` (`Fin n × Fin 4`),
completion trace `T_1 = (Z, W)` (`Fin n × Fin 2`), and verifier input `R = (β, γ)` (`Fin 2`). -/
abbrev OrigamiVar (n : ℕ) := (Fin n × Fin 4) ⊕ (Fin n × Fin 2) ⊕ Fin 2

private noncomputable def varA (j : Fin n) : MvPolynomial (OrigamiVar n) F :=
  X (Sum.inl (j, 0))

private noncomputable def varS (j : Fin n) : MvPolynomial (OrigamiVar n) F :=
  X (Sum.inl (j, 1))

private noncomputable def varA' (j : Fin n) : MvPolynomial (OrigamiVar n) F :=
  X (Sum.inl (j, 2))

private noncomputable def varS' (j : Fin n) : MvPolynomial (OrigamiVar n) F :=
  X (Sum.inl (j, 3))

private noncomputable def varZ (j : Fin n) : MvPolynomial (OrigamiVar n) F :=
  X (Sum.inr (Sum.inl (j, 0)))

private noncomputable def varW (j : Fin n) : MvPolynomial (OrigamiVar n) F :=
  X (Sum.inr (Sum.inl (j, 1)))

private noncomputable def varβ : MvPolynomial (OrigamiVar n) F :=
  X (Sum.inr (Sum.inr 0))

private noncomputable def varγ : MvPolynomial (OrigamiVar n) F :=
  X (Sum.inr (Sum.inr 1))

/-- The 8 Origami constraint polynomials `f_1, ..., f_8` at row `j` (`main.tex:358-365`). -/
noncomputable def origamiPoly (sel : OrigamiSelectors F n) :
    Fin 8 × Fin n → MvPolynomial (OrigamiVar n) F
  | (⟨0, _⟩, j) =>
    C (activeMask sel j) * (varZ (j - 1) * (varA' j + varβ) - varZ j * (varA j + varβ))
  | (⟨1, _⟩, j) =>
    C (activeMask sel j) * (varW (j - 1) * (varS' j + varγ) - varW j * (varS j + varγ))
  | (⟨2, _⟩, j) => C (sel.qLast j) * (varZ j ^ 2 - varZ j)
  | (⟨3, _⟩, j) => C (sel.qLast j) * (varW j ^ 2 - varW j)
  | (⟨4, _⟩, j) => C (activeMask sel j) * (varA' j - varS' j) * (varA' j - varA' (j + 1))
  | (⟨5, _⟩, j) => C (sel.qZero j) * (varA' j - varS' j)
  | (⟨6, _⟩, j) => C (sel.qZero j) * (varZ j - 1)
  | (⟨7, _⟩, j) => C (sel.qZero j) * (varW j - 1)

/-- Degree bounds for the 8 Origami constraints: quadratic (`2`) for `f_1..f_5`, linear (`1`)
for `f_6..f_8`. -/
@[expose] def origamiDeg : Fin 8 × Fin n → ℕ
  | (⟨0, _⟩, _) => 2
  | (⟨1, _⟩, _) => 2
  | (⟨2, _⟩, _) => 2
  | (⟨3, _⟩, _) => 2
  | (⟨4, _⟩, _) => 2
  | (⟨5, _⟩, _) => 1
  | (⟨6, _⟩, _) => 1
  | (⟨7, _⟩, _) => 1

omit [NeZero n] in
private lemma totalDegree_C_mul_le (c : F) (p : MvPolynomial (OrigamiVar n) F) :
    (C c * p).totalDegree ≤ p.totalDegree :=
  (totalDegree_mul (C c) p).trans (by simp)

omit [NeZero n] in
private lemma totalDegree_sub_le (p q : MvPolynomial (OrigamiVar n) F) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    have heq : -q = C (-1 : F) * q := by simp
    rw [heq]
    exact totalDegree_C_mul_le (-1) q
  rw [sub_eq_add_neg]
  exact (totalDegree_add p (-q)).trans (max_le_max_left _ hneg)

private lemma totalDegree_origamiPoly_le (sel : OrigamiSelectors F n) (k : Fin 8 × Fin n) :
    (origamiPoly sel k).totalDegree ≤ origamiDeg k := by
  rcases k with ⟨⟨idx, hidx⟩, j⟩
  have hX (v : OrigamiVar n) : (X v : MvPolynomial (OrigamiVar n) F).totalDegree ≤ 1 := by
    rw [X]
    exact (totalDegree_monomial_le (Finsupp.single v 1) (1 : F)).trans (by simp)
  have hlin (v w : OrigamiVar n) :
      (X v + X w : MvPolynomial (OrigamiVar n) F).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (hX v) (hX w))
  have hsub (v w : OrigamiVar n) :
      (X v - X w : MvPolynomial (OrigamiVar n) F).totalDegree ≤ 1 :=
    (totalDegree_sub_le _ _).trans (max_le (hX v) (hX w))
  have hsub1 (v : OrigamiVar n) :
      (X v - 1 : MvPolynomial (OrigamiVar n) F).totalDegree ≤ 1 :=
    (totalDegree_sub_le _ _).trans (max_le (hX v) (by simp))
  have hmul11 {p q : MvPolynomial (OrigamiVar n) F}
      (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) : (p * q).totalDegree ≤ 2 :=
    (totalDegree_mul p q).trans (by omega)
  match idx, hidx with
  | 0, _ =>
    refine (totalDegree_C_mul_le _ _).trans ((totalDegree_sub_le _ _).trans (max_le ?_ ?_))
    · exact hmul11 (hX _) (hlin _ _)
    · exact hmul11 (hX _) (hlin _ _)
  | 1, _ =>
    refine (totalDegree_C_mul_le _ _).trans ((totalDegree_sub_le _ _).trans (max_le ?_ ?_))
    · exact hmul11 (hX _) (hlin _ _)
    · exact hmul11 (hX _) (hlin _ _)
  | 2, _ =>
    refine (totalDegree_C_mul_le _ _).trans ((totalDegree_sub_le _ _).trans (max_le ?_ ?_))
    · rw [sq]; exact hmul11 (hX _) (hX _)
    · exact (hX _).trans (Nat.le_succ 1)
  | 3, _ =>
    refine (totalDegree_C_mul_le _ _).trans ((totalDegree_sub_le _ _).trans (max_le ?_ ?_))
    · rw [sq]; exact hmul11 (hX _) (hX _)
    · exact (hX _).trans (Nat.le_succ 1)
  | 4, _ =>
    change (C (activeMask sel j) * (varA' j - varS' j) * (varA' j - varA' (j + 1))).totalDegree ≤ 2
    rw [mul_assoc]
    exact (totalDegree_C_mul_le _ _).trans (hmul11 (hsub _ _) (hsub _ _))
  | 5, _ => exact (totalDegree_C_mul_le _ _).trans (hsub _ _)
  | 6, _ => exact (totalDegree_C_mul_le _ _).trans (hsub1 _)
  | 7, _ => exact (totalDegree_C_mul_le _ _).trans (hsub1 _)

/-- **Origami realized as a `CGVISystem`** (`main.tex:376, 524-529`). -/
noncomputable def origamiCGVISystem (sel : OrigamiSelectors F n) :
    CGVISystem F (Fin n × Fin 4) (Fin n × Fin 2) (Fin 2) (Fin 8 × Fin n) where
  polys := origamiPoly sel
  deg := origamiDeg
  deg_pos k := by
    rcases k with ⟨⟨idx, hidx⟩, j⟩
    match idx, hidx with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [origamiDeg]
  totalDegree_le := totalDegree_origamiPoly_le sel

/-- Encode an `OrigamiTrace` into `(t₀, t₁)` for `origamiCGVISystem`. -/
@[expose] def OrigamiTrace.toPartial (T : OrigamiTrace F n) : Fin n × Fin 4 → F
  | (j, ⟨0, _⟩) => T.A j
  | (j, ⟨1, _⟩) => T.S j
  | (j, ⟨2, _⟩) => T.A' j
  | (j, ⟨3, _⟩) => T.S' j

/-- Encode the grand-product columns `(Z, W)` of an `OrigamiTrace` into `t₁`. -/
@[expose] def OrigamiTrace.toCompletion (T : OrigamiTrace F n) : Fin n × Fin 2 → F
  | (j, ⟨0, _⟩) => T.Z j
  | (j, ⟨1, _⟩) => T.W j

/-- Encode verifier challenges `(β, γ)` into `R : Fin 2 → F`. -/
@[expose] def origamiVerifIn (β γ : F) : Fin 2 → F
  | ⟨0, _⟩ => β
  | ⟨1, _⟩ => γ

/-- Unrelaxed validity of `origamiCGVISystem` matches `OrigamiSatisfiesRelaxed` at `u = 1`,
`E = 0` (`main.tex:358-365, 376`). -/
theorem origamiCGVISystem_isValid_iff (sel : OrigamiSelectors F n) (β γ : F)
    (T : OrigamiTrace F n) :
    (origamiCGVISystem sel).IsValid T.toPartial T.toCompletion (origamiVerifIn β γ) ↔
      OrigamiSatisfiesRelaxed sel (promoteOrigami β γ T) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_,
      fun j => ?_, fun j => ?_, fun j => ?_⟩
    · simpa [origamiCGVISystem, origamiPoly, varZ, varA', varA, varβ,
        OrigamiTrace.toPartial, OrigamiTrace.toCompletion, origamiVerifIn,
        origamiF1, promoteOrigami] using h (⟨0, by decide⟩, j)
    · simpa [origamiCGVISystem, origamiPoly, varW, varS', varS, varγ,
        OrigamiTrace.toPartial, OrigamiTrace.toCompletion, origamiVerifIn,
        origamiF2, promoteOrigami] using h (⟨1, by decide⟩, j)
    · simpa [origamiCGVISystem, origamiPoly, varZ,
        OrigamiTrace.toCompletion, origamiF3, promoteOrigami] using h (⟨2, by decide⟩, j)
    · simpa [origamiCGVISystem, origamiPoly, varW,
        OrigamiTrace.toCompletion, origamiF4, promoteOrigami] using h (⟨3, by decide⟩, j)
    · simpa [origamiCGVISystem, origamiPoly, varA', varS',
        OrigamiTrace.toPartial, origamiF5, promoteOrigami] using h (⟨4, by decide⟩, j)
    · simpa [origamiCGVISystem, origamiPoly, varA', varS',
        OrigamiTrace.toPartial, origamiF6, promoteOrigami] using h (⟨5, by decide⟩, j)
    · simpa [origamiCGVISystem, origamiPoly, varZ,
        OrigamiTrace.toCompletion, origamiF7, promoteOrigami] using h (⟨6, by decide⟩, j)
    · simpa [origamiCGVISystem, origamiPoly, varW,
        OrigamiTrace.toCompletion, origamiF8, promoteOrigami] using h (⟨7, by decide⟩, j)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ⟨⟨idx, hidx⟩, j⟩
    match idx, hidx with
    | 0, _ =>
      simpa [origamiCGVISystem, origamiPoly, varZ, varA', varA, varβ,
        OrigamiTrace.toPartial, OrigamiTrace.toCompletion, origamiVerifIn,
        origamiF1, promoteOrigami] using h1 j
    | 1, _ =>
      simpa [origamiCGVISystem, origamiPoly, varW, varS', varS, varγ,
        OrigamiTrace.toPartial, OrigamiTrace.toCompletion, origamiVerifIn,
        origamiF2, promoteOrigami] using h2 j
    | 2, _ =>
      simpa [origamiCGVISystem, origamiPoly, varZ,
        OrigamiTrace.toCompletion, origamiF3, promoteOrigami] using h3 j
    | 3, _ =>
      simpa [origamiCGVISystem, origamiPoly, varW,
        OrigamiTrace.toCompletion, origamiF4, promoteOrigami] using h4 j
    | 4, _ =>
      simpa [origamiCGVISystem, origamiPoly, varA', varS',
        OrigamiTrace.toPartial, origamiF5, promoteOrigami] using h5 j
    | 5, _ =>
      simpa [origamiCGVISystem, origamiPoly, varA', varS',
        OrigamiTrace.toPartial, origamiF6, promoteOrigami] using h6 j
    | 6, _ =>
      simpa [origamiCGVISystem, origamiPoly, varZ,
        OrigamiTrace.toCompletion, origamiF7, promoteOrigami] using h7 j
    | 7, _ =>
      simpa [origamiCGVISystem, origamiPoly, varW,
        OrigamiTrace.toCompletion, origamiF8, promoteOrigami] using h8 j

end OrigamiEquations

/-! ### Source note counterexample for `B_2` (`main.tex:493-495`) -/

/-- Counterexample showing that the literal `B_2` expression printed in `main.tex:493-495`
(which uses `\beta` instead of `\gamma`) fails the quadratic folding identity for `f_2` whenever
`β ≠ γ` on a nontrivial active row. -/
theorem origamiB2Literal_not_folding_identity :
    ∃ (sel : OrigamiSelectors ℚ 2) (β₁ β₂ γ₁ γ₂ r : ℚ)
      (T₁ T₂ : OrigamiTrace ℚ 2) (j : Fin 2),
      origamiF2 sel (γ₁ + r * γ₂) (T₁.fold T₂ r) j ≠
        origamiF2 sel γ₁ T₁ j + r ^ 2 * origamiF2 sel γ₂ T₂ j +
          r * origamiB2Literal sel β₁ β₂ T₁ T₂ j := by
  let sel : OrigamiSelectors ℚ 2 := ⟨0, 0, 0⟩
  let T₁ : OrigamiTrace ℚ 2 := ⟨0, 0, 0, 0, 0, fun j => if j = 0 then 1 else 0⟩
  let T₂ : OrigamiTrace ℚ 2 := ⟨0, 0, 0, 0, 0, 0⟩
  refine ⟨sel, 0, 0, 0, 1, 1, T₁, T₂, 0, ?_⟩
  norm_num [sel, T₁, T₂, origamiF2, origamiB2Literal, OrigamiTrace.fold, activeMask]

/-! ### Section 4.2 Worked Example (Tables 2–4, `main.tex:389-467`) -/

/-- Column `A^{(1)}` from Table 2 (`main.tex:393-411`). -/
def exampleA1 : Fin 4 → ℚ := ![3, 7, 3, 5]
/-- Column `S^{(1)}` from Table 2 (`main.tex:393-411`). -/
def exampleS1 : Fin 4 → ℚ := ![1, 3, 5, 7]
/-- Column `A'^{(1)}` from Table 2 (`main.tex:393-411`). -/
def exampleA1' : Fin 4 → ℚ := ![3, 3, 5, 7]
/-- Column `S'^{(1)}` from Table 2 (`main.tex:393-411`). -/
def exampleS1' : Fin 4 → ℚ := ![3, 1, 5, 7]
/-- Column `A^{(2)}` from Table 3 (`main.tex:419-437`). -/
def exampleA2 : Fin 4 → ℚ := ![6, 4, 4, 4]
/-- Column `S^{(2)}` from Table 3 (`main.tex:419-437`). -/
def exampleS2 : Fin 4 → ℚ := ![2, 4, 6, 8]
/-- Column `A'^{(2)}` from Table 3 (`main.tex:419-437`). -/
def exampleA2' : Fin 4 → ℚ := ![4, 4, 4, 6]
/-- Column `S'^{(2)}` from Table 3 (`main.tex:419-437`). -/
def exampleS2' : Fin 4 → ℚ := ![4, 8, 2, 6]

/-- **Section 4.2 worked example (`main.tex:389-467`, Tables 2–4)**:
both input tables satisfy `IsHalo2LookupWitness` (hence `IsLookup`), while the folded vectors at
`r = 100` match Table 4 (`(603, 407, 403, 405)` and `(201, 403, 605, 807)`) and fail `IsLookup`
because `603` does not appear in `S^{(1)} + 100 S^{(2)}`. -/
theorem origami_worked_example :
    IsHalo2LookupWitness exampleA1 exampleS1 exampleA1' exampleS1' ∧
    IsHalo2LookupWitness exampleA2 exampleS2 exampleA2' exampleS2' ∧
    (exampleA1 + (100 : ℚ) • exampleA2) = ![603, 407, 403, 405] ∧
    (exampleS1 + (100 : ℚ) • exampleS2) = ![201, 403, 605, 807] ∧
    ¬ IsLookup (exampleA1 + (100 : ℚ) • exampleA2) (exampleS1 + (100 : ℚ) • exampleS2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3, ?_⟩,
      ⟨Equiv.swap (0 : Fin 4) 1, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
    · intro j; fin_cases j <;> decide
  · refine ⟨⟨Equiv.swap (0 : Fin 4) 3, ?_⟩,
      ⟨Equiv.swap (0 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 3 * Equiv.swap (0 : Fin 4) 1, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
    · intro j; fin_cases j <;> decide
  · funext i; fin_cases i <;> norm_num [exampleA1, exampleA2]
  · funext i; fin_cases i <;> norm_num [exampleS1, exampleS2]
  · intro h
    obtain ⟨j, hj⟩ := h 0
    fin_cases j <;> norm_num [exampleA1, exampleA2, exampleS1, exampleS2] at hj

end Papers.arxiv_2401_11364
