module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kessouri, Moussa Ahmia, Hasan Arslan,
   Salim Mesbahi, "Combinatorics of $q$-Mahonian numbers of type $B$ and log-concavity",
   arXiv:2408.02424, https://arxiv.org/abs/2408.02424v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Papers.arxiv_2408_02424.KnuthNetto

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.LaurentSeries.Substitution.Basic

/-!
# Generating Functions for the Subdiagonals of the Mahonian Triangle of Type $B$

This module formalizes Subsection 3.2 of Kessouri, Ahmia, Arslan, and Mesbahi
(`arXiv:2408.02424v1`): subdiagonal generating functions $T_j(x)$ and $S_j(x)$, Catalan
prefix-inversion sets $\mathcal{C}_n$ and $\mathcal{C}_B(n)$, combinatorial subdiagonal
factorization, and Lagrange inversion formulas $S_0(X) = R(X C(X))$ and $T_0(X) = L(X C(X))$.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.02424v1`, lines 469–591):
- Subdiagonal generating functions and initial expansions (lines 471–487): `typeBSubdiagGF`,
  `symmSubdiagGF`, `shiftedCatalanSeries`, `coeff_typeBSubdiagGF_zero_example`–`three_example`,
  `symmSubdiagGF_eq_pow_mul`.
- Catalan prefix sets (`\label{ctln}`, lines 496–523): `typeBPrefixInv`,
  `symmPrefixInv`, `symmCatalanPermSet`, `typeBCatalanPermSet`, `symmCatalanEquivTypeBCatalan`,
  `card_symmCatalanPermSet`, `card_typeBCatalanPermSet`, `typeBInvSet_three_two_signedVal`,
  `typeBCatalanPermSet_three_signedVal`, `card_typeBCatalanPermSet_three`.
- Subdiagonal factorization (`\label{thmc}`, lines 531–541):
  `typeBSubdiagDecompEquiv`, `typeBSubdiagGF_succ`, `typeBSubdiagGF_eq_pow_mul`,
  `typeBMahonian_subdiag_conv`.
- Main diagonal Lagrange-inversion formulas (`\label{gfs}`, lines 575–590):
  `geomTwoSeries`, `symmDiagKernel`, `typeBDiagKernel`, `shiftedCatalanSeries_eq_lagrangeSeries`,
  `symmSubdiagGF_zero_eq_subst`, `typeBSubdiagGF_zero_eq_subst`, `typeBSubdiagGF_eq_pow_mul_subst`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02424

open scoped Finset LaurentSeries PowerSeries

/-! ### 1. Subdiagonal Generating Functions and Initial Expansions -/

/-- Generating function $T_j(X) = \sum_{n \ge 0} i_B(n, n - j) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def typeBSubdiagGF (R : Type*) [CommSemiring R] (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (typeBMahonian n ((n : ℤ) - j) : R)

@[simp, grind =] theorem coeff_typeBSubdiagGF (R : Type*) [CommSemiring R] (j n : ℕ) :
    PowerSeries.coeff n (typeBSubdiagGF R j) = (typeBMahonian n ((n : ℤ) - j) : R) := by
  simp [typeBSubdiagGF]

@[simp] theorem constantCoeff_typeBSubdiagGF (R : Type*) [CommSemiring R] (j : ℕ) :
    PowerSeries.constantCoeff (typeBSubdiagGF R j) = if j = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_typeBSubdiagGF]
  by_cases hj : j = 0 <;> simp [hj]

theorem map_typeBSubdiagGF {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (j : ℕ) :
    PowerSeries.map f (typeBSubdiagGF R j) = typeBSubdiagGF S j := by ext n; simp

/-- Generating function $S_j(X) = \sum_{n \ge 0} i(n, n - j) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def symmSubdiagGF (R : Type*) [CommSemiring R] (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (symmMahonian n ((n : ℤ) - j) : R)

@[simp, grind =] theorem coeff_symmSubdiagGF (R : Type*) [CommSemiring R] (j n : ℕ) :
    PowerSeries.coeff n (symmSubdiagGF R j) = (symmMahonian n ((n : ℤ) - j) : R) := by
  simp [symmSubdiagGF]

theorem map_symmSubdiagGF {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (j : ℕ) :
    PowerSeries.map f (symmSubdiagGF R j) = symmSubdiagGF S j := by ext n; simp

/-- Shifted Catalan series $X C(X) = \sum_{m \ge 0} C_m X^{m + 1} \in R\llbracket X \rrbracket$. -/
noncomputable def shiftedCatalanSeries (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  PowerSeries.X * PowerSeries.map (Nat.castRingHom R) PowerSeries.catalanSeries

@[simp, grind =] theorem constantCoeff_shiftedCatalanSeries (R : Type*) [CommSemiring R] :
    PowerSeries.constantCoeff (shiftedCatalanSeries R) = 0 := by simp [shiftedCatalanSeries]

@[simp] theorem coeff_zero_shiftedCatalanSeries (R : Type*) [CommSemiring R] :
    PowerSeries.coeff 0 (shiftedCatalanSeries R) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_shiftedCatalanSeries]

@[simp, grind =] theorem coeff_succ_shiftedCatalanSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff (n + 1) (shiftedCatalanSeries R) = (catalan n : R) := by
  rw [shiftedCatalanSeries, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map,
    PowerSeries.catalanSeries_coeff, Nat.coe_castRingHom]

theorem map_shiftedCatalanSeries {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) :
    PowerSeries.map f (shiftedCatalanSeries R) = shiftedCatalanSeries S := by ext (_ | n) <;> simp

private def fastTypeBMahonian : ℕ → ℤ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => if k < 0 then 0 else ∑ j ∈ Finset.range (2 * (n + 1)), fastTypeBMahonian n (k - j)

private lemma fastTypeBMahonian_eq : ∀ (n : ℕ) (k : ℤ), fastTypeBMahonian n k = typeBMahonian n k
  | 0, k => (typeBMahonian_zero_left k).symm
  | n + 1, k => by
    rw [fastTypeBMahonian]; split_ifs with hk
    · exact (typeBMahonian_eq_zero_of_lt_zero hk).symm
    · rw [typeBMahonian_sum_rec]; exact Finset.sum_congr rfl fun j _ ↦ fastTypeBMahonian_eq n _

/-- Initial coefficients of $T_0(x) = 1 + x + 2x^2 + 7x^3 + 24x^4 + 86x^5 + \cdots$. -/
theorem coeff_typeBSubdiagGF_zero_example :
    (List.range 6).map (fun n ↦ PowerSeries.coeff n (typeBSubdiagGF ℕ 0)) = [1, 1, 2, 7, 24, 86] :=
  by simp_rw [coeff_typeBSubdiagGF, Nat.cast_id, ← fastTypeBMahonian_eq]; decide

/-- Initial coefficients of $T_1(x) = x + 2x^2 + 5x^3 + 16x^4 + 54x^5 + 190x^6 + \cdots$. -/
theorem coeff_typeBSubdiagGF_one_example :
    (List.range 7).map (fun n ↦ PowerSeries.coeff n (typeBSubdiagGF ℕ 1)) =
      [0, 1, 2, 5, 16, 54, 190] := by
  simp_rw [coeff_typeBSubdiagGF, Nat.cast_id, ← fastTypeBMahonian_eq]; decide

/-- Initial coefficients of $T_2(x) = x^2 + 3x^3 + 9x^4 + 30x^5 + 104x^6 + 371x^7 + \cdots$. -/
theorem coeff_typeBSubdiagGF_two_example :
    (List.range 8).map (fun n ↦ PowerSeries.coeff n (typeBSubdiagGF ℕ 2)) =
      [0, 0, 1, 3, 9, 30, 104, 371] := by
  simp_rw [coeff_typeBSubdiagGF, Nat.cast_id, ← fastTypeBMahonian_eq]; decide

/-- Initial coefficients of $T_3(x) = x^3 + 4x^4 + 14x^5 + 50x^6 + 181x^7 + 664x^8 + \cdots$. -/
theorem coeff_typeBSubdiagGF_three_example :
    (List.range 9).map (fun n ↦ PowerSeries.coeff n (typeBSubdiagGF ℕ 3)) =
      [0, 0, 0, 1, 4, 14, 50, 181, 664] := by
  simp_rw [coeff_typeBSubdiagGF, Nat.cast_id, ← fastTypeBMahonian_eq]; decide

/-! ### 2. Prefix Inversions and Catalan Prefix Sets $\mathcal{C}_n$ and $\mathcal{C}_B(n)$ -/

private abbrev pfxSum {n : ℕ} (f : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m.1 < k), f m

private lemma pfxSum_self {n : ℕ} (f : Fin n → ℕ) : pfxSum f n = ∑ m : Fin n, f m := by
  rw [pfxSum, show Finset.univ.filter (fun m : Fin n ↦ m.1 < n) = Finset.univ by ext m; simp]

private lemma pfxSum_eq_sum_range {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℕ) :
    pfxSum f k = ∑ m ∈ Finset.range k, if hm : m < n then f ⟨m, hm⟩ else 0 :=
  Finset.sum_bij (fun m _ ↦ m.1) (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    (fun m _ ↦ by simp [m.2])

private lemma pfxSum_succ {n : ℕ} (m : Fin n) (f : Fin n → ℕ) :
    pfxSum f (m.1 + 1) = pfxSum f m.1 + f m := by
  rw [pfxSum_eq_sum_range m.2, pfxSum_eq_sum_range (le_of_lt m.2), Finset.sum_range_succ]
  simp [m.2]

/-- Number of type-$B$ inversions in the $k$-prefix $\pi_1 \cdots \pi_k$ of `π : SignedPerm n`. -/
def typeBPrefixInv {n : ℕ} (π : SignedPerm n) (k : ℕ) : ℕ := pfxSum (typeBInvAtPos π) k
@[simp] theorem typeBPrefixInv_zero {n : ℕ} (π : SignedPerm n) : typeBPrefixInv π 0 = 0 := by
  simp [typeBPrefixInv, pfxSum]
@[simp] theorem typeBPrefixInv_self {n : ℕ} (π : SignedPerm n) : typeBPrefixInv π n = typeBInv π :=
  (pfxSum_self _).trans (typeBInv_def π).symm

/-- Deleting the last entry of `π` preserves $k$-prefix type-$B$ inversion counts ($k \le n$). -/
theorem typeBPrefixInv_deleteLast {n : ℕ} (π : SignedPerm (n + 1)) {k : ℕ} (hk : k ≤ n) :
    typeBPrefixInv (deleteLast π) k = typeBPrefixInv π k := by
  rw [typeBPrefixInv, pfxSum_eq_sum_range hk, typeBPrefixInv, pfxSum_eq_sum_range (by omega)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m < n := lt_of_lt_of_le (Finset.mem_range.mp hm) hk
  simp only [hmn, show m < n + 1 by omega, ↓reduceDIte]; exact typeBInvAtPos_deleteLast π ⟨m, hmn⟩

/-- Number of classical inversions in the $k$-prefix $\sigma_1 \cdots \sigma_k$ of `σ`. -/
def symmPrefixInv {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  #((Finset.univ.filter (fun m : Fin n ↦ m.1 < k)).inversions σ)
@[simp] theorem symmPrefixInv_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : symmPrefixInv σ 0 = 0 := by
  rw [symmPrefixInv, show Finset.univ.filter (fun m : Fin n ↦ m.1 < 0) = ∅ by ext m; simp,
    Finset.inversions_empty, Finset.card_empty]
@[simp] theorem symmPrefixInv_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    symmPrefixInv σ n = symmInv σ := by
  rw [symmPrefixInv, show Finset.univ.filter (fun m : Fin n ↦ m.1 < n) = Finset.univ by ext m; simp,
    symmInv_def]

/-- Embedding `σ : Equiv.Perm (Fin n)` via `ofPerm` preserves all $k$-prefix inversion counts. -/
@[simp] theorem typeBPrefixInv_ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    typeBPrefixInv (ofPerm σ) k = symmPrefixInv σ k := by
  let s : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ m.1 < k
  rw [symmPrefixInv, Finset.card_eq_sum_card_fiberwise
    (f := Prod.snd) (t := s) (fun p hp ↦ (Finset.mem_inversions.mp hp).2.1), typeBPrefixInv, pfxSum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [typeBInvAtPos_of_sign_false (ofPerm_sign σ m), ofPerm_perm]
  refine Finset.card_bij (fun r _ ↦ (r, m)) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ congrArg Prod.fst h)
    fun p hp ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, s] at hr hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_inversions.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hr.1 hm⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, hr.1, hr.2⟩, rfl⟩
  · simp only [Finset.mem_filter, Finset.mem_inversions] at hp
    rcases hp with ⟨⟨_, _, hlt, hinv⟩, rfl⟩
    exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hinv⟩, rfl⟩

/-- Embedding `σ : Equiv.Perm (Fin n)` via `ofPerm` preserves the total inversion number. -/
@[simp] theorem typeBInv_ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    typeBInv (ofPerm σ) = symmInv σ := by
  rw [← typeBPrefixInv_self, typeBPrefixInv_ofPerm, symmPrefixInv_self]

/-- Subset $\mathcal{C}_n \subseteq I(n, n - 1)$ of permutations whose nonempty prefixes of length
$k$ have fewer than $k$ inversions. -/
def symmCatalanPermSet (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  @Finset.filter _ (fun σ ↦ ∀ k ∈ Finset.Icc 1 n, symmPrefixInv σ k < k)
    (fun _ ↦ Finset.decidableDforallFinset) (symmInvFinset n ((n : ℤ) - 1))
@[simp, grind =] theorem mem_symmCatalanPermSet_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ symmCatalanPermSet n ↔
      (symmInv σ : ℤ) = (n : ℤ) - 1 ∧ ∀ k ∈ Finset.Icc 1 n, symmPrefixInv σ k < k := by
  rw [symmCatalanPermSet, Finset.mem_filter, mem_symmInvFinset_iff]
@[simp] theorem symmCatalanPermSet_zero : symmCatalanPermSet 0 = ∅ := by ext σ; simp

/-- Subset $\mathcal{C}_B(n) \subseteq I_B(n, n - 1)$ of signed permutations whose nonempty prefixes
of length $k$ have fewer than $k$ type-$B$ inversions. -/
def typeBCatalanPermSet (n : ℕ) : Finset (SignedPerm n) :=
  @Finset.filter _ (fun π ↦ ∀ k ∈ Finset.Icc 1 n, typeBPrefixInv π k < k)
    (fun _ ↦ Finset.decidableDforallFinset) (typeBInvSet n ((n : ℤ) - 1))
@[simp, grind =] theorem mem_typeBCatalanPermSet_iff {n : ℕ} {π : SignedPerm n} :
    π ∈ typeBCatalanPermSet n ↔
      (typeBInv π : ℤ) = (n : ℤ) - 1 ∧ ∀ k ∈ Finset.Icc 1 n, typeBPrefixInv π k < k := by
  rw [typeBCatalanPermSet, Finset.mem_filter, mem_typeBInvSet_iff]
@[simp] theorem typeBCatalanPermSet_zero : typeBCatalanPermSet 0 = ∅ := by ext π; simp

/-- Every signed permutation in $\mathcal{C}_B(n)$ has all positive signs (`π.sign m = false`). -/
theorem sign_eq_false_of_mem_typeBCatalanPermSet {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ typeBCatalanPermSet n) (m : Fin n) : π.sign m = false := by
  by_contra hne
  have hlt := (mem_typeBCatalanPermSet_iff.mp hπ).2 (m.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, m.2⟩)
  have hge := add_one_le_typeBInvAtPos_of_sign_true (Bool.eq_true_of_not_eq_false hne)
  rw [typeBPrefixInv, pfxSum_succ m (typeBInvAtPos π)] at hlt; omega

private lemma ofPerm_perm_eq_of_mem_catalan {n : ℕ} {π : SignedPerm n}
    (hπ : π ∈ typeBCatalanPermSet n) : ofPerm π.perm = π := by
  have hsign : π.sign = fun _ ↦ false :=
    funext fun m ↦ sign_eq_false_of_mem_typeBCatalanPermSet hπ m
  conv_rhs => rw [mul_perm_sign_decomp π, hsign, ofSign_false, mul_one]

/-- $\mathcal{C}_B(n)$ is the image of $\mathcal{C}_n$ under `ofPerm`. -/
theorem typeBCatalanPermSet_eq_map_ofPerm (n : ℕ) :
    typeBCatalanPermSet n = (symmCatalanPermSet n).map ⟨ofPerm, ofPerm_injective n⟩ := by
  ext π; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_typeBCatalanPermSet_iff,
    mem_symmCatalanPermSet_iff]
  refine ⟨fun hπ ↦ ?_, fun ⟨σ, ⟨hinv, hpref⟩, hEq⟩ ↦ ?_⟩
  · have hpi := ofPerm_perm_eq_of_mem_catalan (mem_typeBCatalanPermSet_iff.mpr hπ)
    exact ⟨π.perm, ⟨by rw [← typeBInv_ofPerm, hpi]; exact hπ.1,
      fun k hk ↦ by rw [← typeBPrefixInv_ofPerm, hpi]; exact hπ.2 k hk⟩, hpi⟩
  · subst hEq; exact ⟨by simpa using hinv, fun k hk ↦ by simpa using hpref k hk⟩

/-- Canonical bijection $\mathcal{C}_n \simeq \mathcal{C}_B(n)$ induced by `ofPerm`. -/
def symmCatalanEquivTypeBCatalan (n : ℕ) : symmCatalanPermSet n ≃ typeBCatalanPermSet n where
  toFun σ := ⟨ofPerm σ.1, by
    rw [typeBCatalanPermSet_eq_map_ofPerm]; exact Finset.mem_map.mpr ⟨σ.1, σ.2, rfl⟩⟩
  invFun π := ⟨π.1.perm, by
    let π₀ : SignedPerm n := π.1
    have hmem : π₀ ∈ typeBCatalanPermSet n := π.2
    rw [typeBCatalanPermSet_eq_map_ofPerm] at hmem
    rcases Finset.mem_map.mp hmem with ⟨σ, hσ, hEq⟩
    rwa [show π₀.perm = σ by rw [← hEq]; exact ofPerm_perm σ]⟩
  left_inv σ := Subtype.ext (ofPerm_perm σ.1)
  right_inv π := Subtype.ext (ofPerm_perm_eq_of_mem_catalan π.2)

@[simp] theorem symmCatalanEquivTypeBCatalan_apply_val {n : ℕ} (σ : symmCatalanPermSet n) :
    (symmCatalanEquivTypeBCatalan n σ).1 = ofPerm σ.1 := by rfl

/-- $|\mathcal{C}_B(n)| = |\mathcal{C}_n|$ for every $n \in \mathbb{N}$. -/
theorem card_typeBCatalanPermSet_eq_symm (n : ℕ) :
    #(typeBCatalanPermSet n) = #(symmCatalanPermSet n) := by
  rw [typeBCatalanPermSet_eq_map_ofPerm, Finset.card_map]

/-! ### 3. Combinatorial Subdiagonal Factorization -/

private abbrev TypeBVec (n : ℕ) : Type := (m : Fin n) → Fin (2 * m.1 + 2)
private lemma fin_dep_val_congr {b : ℕ} (u : TypeBVec b) {x y : Fin b} (h : x = y) :
    (u x).1 = (u y).1 := by subst h; rfl

private def vecDeficit {n : ℕ} (f : Fin n → ℕ) (k : ℕ) : ℤ := (pfxSum f k : ℤ) - k

private lemma vecDeficit_zero {n : ℕ} (f : Fin n → ℕ) : vecDeficit f 0 = 0 := by
  simp [vecDeficit, pfxSum]

private lemma vecDeficit_self {n : ℕ} (f : Fin n → ℕ) :
    vecDeficit f n = ((∑ m : Fin n, f m : ℕ) : ℤ) - n := by rw [vecDeficit, pfxSum_self]

private lemma vecDeficit_step {n : ℕ} (f : Fin n → ℕ) (k : ℕ) (hk : k < n) :
    vecDeficit f k - 1 ≤ vecDeficit f (k + 1) := by
  have hs := pfxSum_succ ⟨k, hk⟩ f; simp only [vecDeficit] at *; rw [hs, Nat.cast_add]; omega

private lemma vecDeficit_add {n : ℕ} (f : Fin n → ℕ) {a t : ℕ} (ha : a ≤ n) (ht : t ≤ n - a) :
    vecDeficit f (a + t) =
      vecDeficit f a + vecDeficit (fun s : Fin (n - a) ↦ f ⟨a + s.1, by omega⟩) t := by
  have hp : pfxSum f (a + t) =
      pfxSum f a + pfxSum (fun s : Fin (n - a) ↦ f ⟨a + s.1, by omega⟩) t := by
    rw [pfxSum_eq_sum_range (by omega), pfxSum_eq_sum_range ha, pfxSum_eq_sum_range ht,
      Finset.sum_range_add]
    congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs; simp [show a + s < n by omega, show s < n - a by omega]
  simp only [vecDeficit, hp, Nat.cast_add]; ring

private lemma exists_eq_of_step_down {g : ℕ → ℤ} {n : ℕ} (a b : ℕ) {c : ℤ}
    (hstep : ∀ k, k < n → g k - 1 ≤ g (k + 1)) (hab : a ≤ b) (hbn : b ≤ n)
    (ha : c ≤ g a) (hb : g b < c) : ∃ k, a ≤ k ∧ k < b ∧ g k = c := by
  induction b with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hab; omega
  | succ b' ih =>
    rcases eq_or_lt_of_le hab with rfl | _
    · omega
    · by_cases hb' : g b' < c
      · obtain ⟨k, hak, _, hgk⟩ := ih (by omega) (by omega) hb'
        exact ⟨k, hak, by omega, hgk⟩
      · have := hstep b' (by omega); exact ⟨b', by omega, by omega, by omega⟩

private def typeBVecInvSet (n : ℕ) (k : ℤ) : Finset (TypeBVec n) :=
  Finset.univ.filter fun f ↦ ((∑ m : Fin n, (f m).1 : ℕ) : ℤ) = k

private def typeBVecCatSet (n : ℕ) : Finset (TypeBVec n) :=
  @Finset.filter _
    (fun g ↦ ((∑ m : Fin n, (g m).1 : ℕ) : ℤ) = (n : ℤ) - 1 ∧
      ∀ k ∈ Finset.Icc 1 n, pfxSum (fun m ↦ (g m).1) k < k)
    (fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset) Finset.univ

private lemma mem_typeBVecCatSet_iff {n : ℕ} {g : TypeBVec n} :
    g ∈ typeBVecCatSet n ↔ ((∑ m : Fin n, (g m).1 : ℕ) : ℤ) = (n : ℤ) - 1 ∧
      ∀ k ∈ Finset.Icc 1 n, pfxSum (fun m ↦ (g m).1) k < k := by
  rw [typeBVecCatSet, Finset.mem_filter]; simp

private def concatTypeBVec {n : ℕ} (i : Fin (n + 1)) (u₁ : TypeBVec i.1) (u₂ : TypeBVec (n - i.1)) :
    TypeBVec n := fun m ↦
  if hm : m.1 < i.1 then u₁ ⟨m.1, hm⟩
  else ⟨(u₂ ⟨m.1 - i.1, by omega⟩).1, by
    have hlt := (u₂ ⟨m.1 - i.1, by omega⟩).2; dsimp only at hlt; omega⟩

private lemma vecDeficit_concat {n : ℕ} (i : Fin (n + 1)) (u₁ : TypeBVec i.1)
    (u₂ : TypeBVec (n - i.1)) {t : ℕ} (ht : t ≤ n - i.1) :
    vecDeficit (fun m ↦ (concatTypeBVec i u₁ u₂ m).1) (i.1 + t) =
      (((∑ m : Fin i.1, (u₁ m).1 : ℕ) : ℤ) - i.1) + vecDeficit (fun s ↦ (u₂ s).1) t := by
  rw [vecDeficit_add _ (Nat.lt_succ_iff.mp i.2) ht]; congr 1
  · rw [vecDeficit, pfxSum_eq_sum_range (Nat.lt_succ_iff.mp i.2), ← Fin.sum_univ_eq_sum_range]
    congr 2; exact Finset.sum_congr rfl fun m _ ↦ by
      simp [concatTypeBVec, m.2, lt_of_lt_of_le m.2 (Nat.lt_succ_iff.mp i.2)]
  · congr 1; funext s
    simp only [concatTypeBVec, show ¬ (i.1 + s.1 < i.1) by omega, ↓reduceDIte]
    exact fin_dep_val_congr u₂ (Fin.ext (by dsimp; omega))

private noncomputable def typeBVecSubdiagEquiv (n j : ℕ) :
    typeBVecInvSet n ((n : ℤ) - j - 1) ≃
      Σ i : Fin (n + 1), typeBVecInvSet i.1 ((i.1 : ℤ) - j) × typeBVecCatSet (n - i.1) := by
  have hlt_cat : ∀ {i : Fin (n + 1)} {u₂ : TypeBVec (n - i.1)},
      u₂ ∈ typeBVecCatSet (n - i.1) → i.1 < n := fun {i u₂} hu₂ ↦ by
    by_contra hge
    have h0 : ∑ s : Fin (n - i.1), (u₂ s).1 = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by exfalso; have := s.2; omega
    have h2 := (mem_typeBVecCatSet_iff.mp hu₂).1; rw [h0] at h2; omega
  let Φ : (Σ i : Fin (n + 1), typeBVecInvSet i.1 ((i.1 : ℤ) - j) × typeBVecCatSet (n - i.1)) →
      typeBVecInvSet n ((n : ℤ) - j - 1) := fun ⟨i, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ ↦
    ⟨concatTypeBVec i u₁ u₂, by
      have hin := hlt_cat hu₂
      simp only [typeBVecInvSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ ⊢
      have hv := vecDeficit_concat i u₁ u₂ le_rfl
      rw [Nat.add_sub_of_le (le_of_lt hin), vecDeficit_self, vecDeficit_self, hu₁,
        (mem_typeBVecCatSet_iff.mp hu₂).1] at hv; omega⟩
  have hdef : ∀ x : Σ i : Fin (n + 1),
      typeBVecInvSet i.1 ((i.1 : ℤ) - j) × typeBVecCatSet (n - i.1),
      vecDeficit (fun m ↦ ((Φ x).1 m).1) x.1.1 = -(j : ℤ) ∧
        ∀ r : Fin (n + 1), x.1 < r → vecDeficit (fun m ↦ ((Φ x).1 m).1) r.1 < -(j : ℤ) := by
    rintro ⟨i, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩; have hin := hlt_cat hu₂
    simp only [typeBVecInvSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁
    refine ⟨?_, fun r hir ↦ ?_⟩
    · have h0 := vecDeficit_concat i u₁ u₂ (Nat.zero_le _)
      rw [add_zero, vecDeficit_zero, hu₁] at h0; dsimp only [Φ]; omega
    · have hir' : i.1 < r.1 := hir
      have hv := vecDeficit_concat i u₁ u₂ (t := r.1 - i.1) (by omega)
      have hd2 : vecDeficit (fun s ↦ (u₂ s).1) (r.1 - i.1) =
          (pfxSum (fun s ↦ (u₂ s).1) (r.1 - i.1) : ℤ) - (r.1 - i.1 : ℕ) := rfl
      rw [Nat.add_sub_of_le (le_of_lt hir'), hu₁, hd2] at hv
      have hlt2 := (mem_typeBVecCatSet_iff.mp hu₂).2 (r.1 - i.1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      dsimp only [Φ]; omega
  refine (Equiv.ofBijective Φ ⟨fun x y hxy ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩).symm
  · have hf_eq : (fun m ↦ ((Φ x).1 m).1) = (fun m ↦ ((Φ y).1 m).1) :=
      funext fun m ↦ congrArg (fun z ↦ (z.1 m).1) hxy
    rcases x with ⟨i₁, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩; rcases y with ⟨i₂, ⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
    have hx := hdef ⟨i₁, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩; have hy := hdef ⟨i₂, ⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
    rw [← hf_eq] at hy
    have hi : i₁ = i₂ := le_antisymm
      (not_lt.mp fun h ↦ by have := hy.2 i₁ h; linarith [hx.1])
      (not_lt.mp fun h ↦ by have := hx.2 i₂ h; linarith [hy.1])
    subst hi; have hin := hlt_cat hu₂
    have hv_eq : concatTypeBVec i₁ u₁ u₂ = concatTypeBVec i₁ v₁ v₂ := congrArg Subtype.val hxy
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, Subtype.mk.injEq, true_and]
    refine ⟨funext fun m ↦ ?_, funext fun s ↦ Fin.ext ?_⟩
    · simpa [concatTypeBVec, m.2] using congrFun hv_eq ⟨m.1, lt_trans m.2 hin⟩
    · have hs := congrArg Fin.val (congrFun hv_eq ⟨i₁.1 + s.1, by omega⟩)
      simp only [concatTypeBVec, show ¬ (i₁.1 + s.1 < i₁.1) by omega, ↓reduceDIte] at hs
      have hidx : (⟨i₁.1 + s.1 - i₁.1, by omega⟩ : Fin (n - i₁.1)) = s := Fin.ext (by dsimp; omega)
      rwa [fin_dep_val_congr u₂ hidx, fin_dep_val_congr v₂ hidx] at hs
  · have hf' : ((∑ m : Fin n, (f m).1 : ℕ) : ℤ) = (n : ℤ) - j - 1 := by
      simpa [typeBVecInvSet] using hf
    have hgn : vecDeficit (fun m ↦ (f m).1) n = -(j : ℤ) - 1 := by
      rw [vecDeficit_self, hf']; omega
    let S : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun i : Fin (n + 1) ↦ vecDeficit (fun m ↦ (f m).1) i.1 = -(j : ℤ)
    have hS : S.Nonempty := by
      obtain ⟨k₀, _, hk₀n, hgk₀⟩ := exists_eq_of_step_down 0 n (vecDeficit_step (fun m ↦ (f m).1))
        (Nat.zero_le n) le_rfl (c := -(j : ℤ)) (by rw [vecDeficit_zero]; omega) (by omega)
      exact ⟨⟨k₀, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgk₀⟩⟩
    let i : Fin (n + 1) := S.max' hS
    have hgi : vecDeficit (fun m ↦ (f m).1) i.1 = -(j : ℤ) :=
      (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hin : i.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) fun h ↦ by rw [h] at hgi; omega
    have hcat : ∀ t ∈ Finset.Icc 1 (n - i.1),
        pfxSum (fun s : Fin (n - i.1) ↦ (f ⟨i.1 + s.1, by omega⟩).1) t < t := fun t ht ↦ by
      rw [Finset.mem_Icc] at ht
      have hafter : vecDeficit (fun m ↦ (f m).1) (i.1 + t) < -(j : ℤ) := by
        by_contra hge
        obtain ⟨k, hik, hkn, hgk⟩ := exists_eq_of_step_down (i.1 + t) n
          (vecDeficit_step (fun m ↦ (f m).1)) (by omega) le_rfl (not_lt.mp hge) (by omega)
        have hle : k ≤ i.1 := Finset.le_max' S (⟨k, by omega⟩ : Fin (n + 1))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgk⟩)
        omega
      rw [vecDeficit_add _ (le_of_lt hin) ht.2, hgi, vecDeficit] at hafter; omega
    refine ⟨⟨i, ⟨fun m ↦ f ⟨m.1, lt_trans m.2 hin⟩, by
        simp only [typeBVecInvSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hp : pfxSum (fun m ↦ (f m).1) i.1 = ∑ m : Fin i.1, (f ⟨m.1, lt_trans m.2 hin⟩).1 := by
          rw [pfxSum_eq_sum_range (le_of_lt hin), ← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun m _ ↦ by simp [lt_trans m.2 hin]
        rw [vecDeficit, hp] at hgi; omega⟩,
      ⟨fun s ↦ ⟨(f ⟨i.1 + s.1, by omega⟩).1, by
          have hlt := hcat (s.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, s.2⟩)
          rw [pfxSum_succ s (fun s' : Fin (n - i.1) ↦ (f ⟨i.1 + s'.1, by omega⟩).1)] at hlt
          omega⟩, by
        rw [mem_typeBVecCatSet_iff]
        have hv := vecDeficit_add (fun m ↦ (f m).1) (le_of_lt hin) le_rfl
        rw [Nat.add_sub_of_le (le_of_lt hin), hgn, hgi, vecDeficit_self] at hv
        exact ⟨by dsimp only at hv ⊢; omega, hcat⟩⟩⟩,
      Subtype.ext <| funext fun m ↦ Fin.ext <| by
        dsimp only [Φ, concatTypeBVec]; split_ifs with hm
        · rfl
        · exact congrArg (fun x ↦ (f x).1) (Fin.ext (Nat.add_sub_of_le (not_lt.mp hm)))⟩

private def typeBInvSetVecEquiv (n : ℕ) (k : ℤ) : typeBInvSet n k ≃ typeBVecInvSet n k :=
  Equiv.subtypeEquiv (typeBInvTableEquiv n) fun π ↦ by
    simp only [mem_typeBInvSet_iff, typeBVecInvSet, Finset.mem_filter, Finset.mem_univ, true_and,
      typeBInv_def, typeBInvTableEquiv_apply_val]

private def typeBCatVecEquiv (n : ℕ) : typeBCatalanPermSet n ≃ typeBVecCatSet n :=
  Equiv.subtypeEquiv (typeBInvTableEquiv n) fun π ↦ by
    simp only [mem_typeBCatalanPermSet_iff, mem_typeBVecCatSet_iff, typeBInv_def, typeBPrefixInv,
      typeBInvTableEquiv_apply_val]

/-- Combinatorial subdiagonal factorization: for every $n, j \in \mathbb{N}$,
$I_B(n, n - j - 1) \simeq \bigsqcup_{i = 0}^n I_B(i, i - j) \times \mathcal{C}_B(n - i)$. -/
noncomputable def typeBSubdiagDecompEquiv (n j : ℕ) :
    typeBInvSet n ((n : ℤ) - j - 1) ≃
      Σ i : Fin (n + 1), typeBInvSet i.1 ((i.1 : ℤ) - j) × typeBCatalanPermSet (n - i.1) :=
  (typeBInvSetVecEquiv n ((n : ℤ) - j - 1)).trans
    ((typeBVecSubdiagEquiv n j).trans
      (Equiv.sigmaCongrRight fun i ↦
        Equiv.prodCongr (typeBInvSetVecEquiv i.1 ((i.1 : ℤ) - j)).symm
          (typeBCatVecEquiv (n - i.1)).symm))

/-! ### 4. Main Diagonal Kernels, Lagrange Inversion, Catalan Sets, and Subdiagonal GFs -/

/-- Formal geometric series $(1 - 2X)^{-1} = \sum_{n \ge 0} 2^n X^n$. -/
def geomTwoSeries (R : Type*) [CommSemiring R] : R⟦X⟧ := PowerSeries.mk fun n ↦ (2 : R) ^ n
@[simp, grind =] theorem coeff_geomTwoSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (geomTwoSeries R) = (2 : R) ^ n := by simp [geomTwoSeries]

/-- `(1 - 2 * X) * geomTwoSeries R = 1` in `R⟦X⟧`. -/
@[simp] theorem one_sub_two_X_mul_geomTwoSeries (R : Type*) [CommRing R] :
    (1 - 2 * (PowerSeries.X : R⟦X⟧)) * geomTwoSeries R = 1 := by
  ext (_ | n)
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one, map_mul,
      PowerSeries.constantCoeff_X, mul_zero, sub_zero, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_geomTwoSeries, pow_zero]
  · rw [show (1 - 2 * (PowerSeries.X : R⟦X⟧)) * geomTwoSeries R =
        geomTwoSeries R - PowerSeries.X * geomTwoSeries R - PowerSeries.X * geomTwoSeries R by ring,
      map_sub, map_sub, PowerSeries.coeff_succ_X_mul, coeff_geomTwoSeries, coeff_geomTwoSeries,
      pow_succ', PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n)]
    ring

private lemma hasSubst_X_sq (R : Type*) [CommRing R] :
    PowerSeries.HasSubst ((PowerSeries.X : R⟦X⟧) ^ 2) := .of_constantCoeff_zero' (by simp)

private lemma prod_one_sub_X_even_eq_subst {R : Type*} [CommRing R] (s : Finset ℕ) :
    ∏ n ∈ s, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (n + 1))) =
      (∏ n ∈ s, (1 - (PowerSeries.X : R⟦X⟧) ^ (n + 1))).subst (PowerSeries.X ^ 2) := by
  rw [← PowerSeries.coe_substAlgHom (hasSubst_X_sq R), map_prod]
  exact Finset.prod_congr rfl fun n _ ↦ by
    rw [map_sub, map_one, map_pow, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X (hasSubst_X_sq R), ← pow_mul]

/-- Coefficients of $\prod_{n \in s} (1 - X^{2(n + 1)})$ eventually equal `evenPentagonalSeries`. -/
theorem coeff_prod_one_sub_X_even_eventually_eq (R : Type*) [CommRing R] (r : ℕ) :
    ∀ᶠ s in Filter.atTop,
      PowerSeries.coeff r (∏ n ∈ s, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (n + 1)))) =
        PowerSeries.coeff r (evenPentagonalSeries R) := by
  refine (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq R (r / 2)).mono fun s hs ↦ ?_
  rw [prod_one_sub_X_even_eq_subst, evenPentagonalSeries_def,
    PowerSeries.coeff_subst_X_pow (by decide : 2 ≠ 0),
    PowerSeries.coeff_subst_X_pow (by decide : 2 ≠ 0), hs]

/-- Symmetric-group main-diagonal kernel $R(X) = \frac{1 - X}{1 - 2X} \prod_{n \ge 1} (1 - X^n)$. -/
noncomputable def symmDiagKernel (R : Type*) [CommRing R] : R⟦X⟧ :=
  (1 - PowerSeries.X) * geomTwoSeries R * PowerSeries.pentagonalSeries R

/-- Verifies $(1 - 2X) R(X) = (1 - X) \prod_{n \ge 1} (1 - X^n)$. -/
theorem one_sub_two_X_mul_symmDiagKernel (R : Type*) [CommRing R] :
    (1 - 2 * PowerSeries.X) * symmDiagKernel R =
      (1 - PowerSeries.X) * PowerSeries.pentagonalSeries R := by
  rw [symmDiagKernel, show (1 - 2 * PowerSeries.X) *
      ((1 - PowerSeries.X) * geomTwoSeries R * PowerSeries.pentagonalSeries R) =
      (1 - PowerSeries.X) * ((1 - 2 * PowerSeries.X) * geomTwoSeries R) *
        PowerSeries.pentagonalSeries R by ring, one_sub_two_X_mul_geomTwoSeries, mul_one]

/-- Type-$B$ main-diagonal kernel $L(X) = \frac{1 - X}{1 - 2X} \prod_{n \ge 1} (1 - X^{2n})$. -/
noncomputable def typeBDiagKernel (R : Type*) [CommRing R] : R⟦X⟧ :=
  (1 - PowerSeries.X) * geomTwoSeries R * evenPentagonalSeries R

/-- Verifies $(1 - 2X) L(X) = (1 - X) \prod_{n \ge 1} (1 - X^{2n})$. -/
theorem one_sub_two_X_mul_typeBDiagKernel (R : Type*) [CommRing R] :
    (1 - 2 * PowerSeries.X) * typeBDiagKernel R =
      (1 - PowerSeries.X) * evenPentagonalSeries R := by
  rw [typeBDiagKernel, show (1 - 2 * PowerSeries.X) *
      ((1 - PowerSeries.X) * geomTwoSeries R * evenPentagonalSeries R) =
      (1 - PowerSeries.X) * ((1 - 2 * PowerSeries.X) * geomTwoSeries R) *
        evenPentagonalSeries R by ring, one_sub_two_X_mul_geomTwoSeries, mul_one]

/-- `(PowerSeries.mk 1 : R⟦X⟧)` ($(1 - X)^{-1}$) has unit constant coefficient `1`. -/
theorem isUnit_constantCoeff_mk_one (R : Type*) [CommRing R] :
    IsUnit (PowerSeries.constantCoeff (PowerSeries.mk 1 : R⟦X⟧)) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, Pi.one_apply]
  exact isUnit_one

/-- `shiftedCatalanSeries R` equals `PowerSeries.lagrangeSeries (PowerSeries.mk 1) hφ`. -/
theorem shiftedCatalanSeries_eq_lagrangeSeries (R : Type*) [CommRing R]
    (hφ : IsUnit (PowerSeries.constantCoeff (PowerSeries.mk 1 : R⟦X⟧))) :
    shiftedCatalanSeries R = PowerSeries.lagrangeSeries (PowerSeries.mk 1 : R⟦X⟧) hφ := by
  rw [PowerSeries.eq_lagrangeSeries_iff]; refine ⟨constantCoeff_shiftedCatalanSeries R, ?_⟩
  let C_R : R⟦X⟧ := PowerSeries.map (Nat.castRingHom R) PowerSeries.catalanSeries
  let U : R⟦X⟧ := shiftedCatalanSeries R
  have hUs : PowerSeries.HasSubst U :=
    .of_constantCoeff_zero' (constantCoeff_shiftedCatalanSeries R)
  have hcat : C_R ^ 2 * PowerSeries.X + 1 = C_R := by
    simpa [C_R] using congrArg (PowerSeries.map (Nat.castRingHom R))
      PowerSeries.catalanSeries_sq_mul_X_add_one
  have hinv_C : C_R * (1 - U) = 1 := by
    change C_R * (1 - PowerSeries.X * C_R) = 1; linear_combination -hcat
  have hinv_φ : (PowerSeries.mk 1 : R⟦X⟧).subst U * (1 - U) = 1 := by
    have hsub := congrArg (PowerSeries.substAlgHom hUs) (PowerSeries.mk_one_mul_one_sub_eq_one R)
    rw [map_mul, map_one, map_sub, map_one] at hsub
    simpa [PowerSeries.coe_substAlgHom, PowerSeries.subst_X hUs] using hsub
  have hC_eq : C_R = (PowerSeries.mk 1 : R⟦X⟧).subst U := by
    calc C_R = (C_R * (1 - U)) * (PowerSeries.mk 1 : R⟦X⟧).subst U := by
            linear_combination -C_R * hinv_φ
      _ = (PowerSeries.mk 1 : R⟦X⟧).subst U := by rw [hinv_C, one_mul]
  exact congrArg (PowerSeries.X * ·) hC_eq

private lemma map_subst_single {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) (f a : R⟦X⟧)
    (ha : PowerSeries.HasSubst a) :
    PowerSeries.map h (f.subst a) = (PowerSeries.map h f).subst (PowerSeries.map h a) :=
  PowerSeries.map_subst ha f

private lemma single_neg_one_pow_rat (m : ℕ) :
    (HahnSeries.single (-1 : ℤ) (1 : ℚ)) ^ m = HahnSeries.single (-(m : ℤ)) (1 : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one,
      show -(m : ℤ) + (-1 : ℤ) = -(((m + 1 : ℕ) : ℤ)) by omega]

private lemma coeff_subst_shiftedCatalanSeries_kernel_all (Q : ℤ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n
      (((1 - PowerSeries.X) * geomTwoSeries ℤ * Q).subst (shiftedCatalanSeries ℤ)) =
      PowerSeries.coeff n ((PowerSeries.mk 1 : ℤ⟦X⟧) ^ n * Q) := by
  let ι : ℤ →+* ℚ := Int.castRingHom ℚ
  apply Int.cast_injective (α := ℚ)
  let φ : ℚ⟦X⟧ := PowerSeries.mk 1
  have hφ : IsUnit (PowerSeries.constantCoeff φ) := isUnit_constantCoeff_mk_one ℚ
  let P : ℚ⟦X⟧ := PowerSeries.lagrangeParam φ hφ
  let T : ℚ⟦X⟧ := PowerSeries.lagrangeSeries φ hφ
  let Q' : ℚ⟦X⟧ := PowerSeries.map ι Q
  let G : ℚ⟦X⟧ := ((1 - PowerSeries.X) * geomTwoSeries ℚ * Q').subst T
  have hP0 : PowerSeries.constantCoeff P = 0 := PowerSeries.constantCoeff_lagrangeParam φ hφ
  have hP1 : PowerSeries.coeff 1 P ≠ 0 := (PowerSeries.isUnit_coeff_one_lagrangeParam φ hφ).ne_zero
  have hP_ne : P ≠ 0 := fun h ↦ hP1 (by simp [h])
  have hP_ord : P.order = 1 := by
    rw [← Nat.cast_one, PowerSeries.order_eq_nat]; refine ⟨hP1, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hP0
  have hGP : G.subst P = (1 - PowerSeries.X) * geomTwoSeries ℚ * Q' := by
    rw [PowerSeries.subst_comp_subst_apply (PowerSeries.hasSubst_lagrangeSeries φ hφ)
      (.of_constantCoeff_zero' hP0), PowerSeries.subst_lagrangeSeries_left, PowerSeries.X_subst]
  have hdP : d⁄dX P = 1 - 2 * PowerSeries.X := by
    have hP_eq : P = PowerSeries.X - PowerSeries.X ^ 2 := by
      calc P = (P * φ) * (1 - PowerSeries.X) := by
              linear_combination -P * PowerSeries.mk_one_mul_one_sub_eq_one ℚ
        _ = PowerSeries.X - PowerSeries.X ^ 2 := by rw [PowerSeries.lagrangeParam_mul_self]; ring
    rw [hP_eq]; ext (_ | _ | m) <;> simp
  have hP_inv : ((P : ℚ⸨X⸩))⁻¹ = HahnSeries.single (-1 : ℤ) (1 : ℚ) * (φ : ℚ⸨X⸩) :=
    inv_eq_of_mul_eq_one_right <| by
      rw [mul_left_comm, ← PowerSeries.coe_mul, PowerSeries.lagrangeParam_mul_self,
        PowerSeries.coe_X, HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl
  have hP_zpow : (P : ℚ⸨X⸩) ^ (-((n + 1 : ℕ) : ℤ)) =
      HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : ℚ) * ((φ ^ (n + 1) : ℚ⟦X⟧) : ℚ⸨X⸩) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, hP_inv, mul_pow, single_neg_one_pow_rat,
      PowerSeries.coe_pow]
  have hsc : ∀ H : ℚ⟦X⟧, (HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : ℚ) * (H : ℚ⸨X⸩)).coeff (-1) =
      PowerSeries.coeff n H := fun H ↦ by
    rw [HahnSeries.coeff_single_mul, one_mul, show (-1 : ℤ) - -((n + 1 : ℕ) : ℤ) = (n : ℤ) by omega,
      PowerSeries.coeff_coe, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Int.natAbs_natCast]
  let F : ℚ⸨X⸩ := HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : ℚ) * (G : ℚ⸨X⸩)
  have hres := TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative hP0 hP_ne hP_ord F
  have halg : φ ^ (n + 1) * (G.subst P * d⁄dX P) = φ ^ n * Q' := by
    rw [hGP, hdP, show φ ^ (n + 1) * ((1 - PowerSeries.X) * geomTwoSeries ℚ * Q' *
        (1 - 2 * PowerSeries.X)) = φ ^ n * (φ * (1 - PowerSeries.X)) *
        ((1 - 2 * PowerSeries.X) * geomTwoSeries ℚ) * Q' by rw [pow_succ]; ring,
      PowerSeries.mk_one_mul_one_sub_eq_one, one_sub_two_X_mul_geomTwoSeries, mul_one, mul_one]
  have hF_lhs : (TauCeti.LaurentSeries.substAlgHom hP0 hP_ne F *
      _root_.LaurentSeries.derivative ℚ (P : ℚ⸨X⸩)).coeff (-1) = PowerSeries.coeff n (φ ^ n * Q') :=
    by rw [TauCeti.LaurentSeries.substAlgHom_single_mul_coe, ← PowerSeries.coe_derivative,
        mul_assoc, ← PowerSeries.coe_mul, hP_zpow, mul_assoc, ← PowerSeries.coe_mul, halg, hsc]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_shiftedCatalanSeries ℤ)
  have hmap_lhs : ((PowerSeries.coeff n (((1 - PowerSeries.X) * geomTwoSeries ℤ * Q).subst
      (shiftedCatalanSeries ℤ)) : ℤ) : ℚ) = PowerSeries.coeff n G := by
    have hm : PowerSeries.map ι (((1 - PowerSeries.X) * geomTwoSeries ℤ * Q).subst
        (shiftedCatalanSeries ℤ)) = G := by
      rw [map_subst_single _ _ _ hs, map_shiftedCatalanSeries,
        shiftedCatalanSeries_eq_lagrangeSeries ℚ hφ, map_mul, map_mul]
      congr 3 <;> [simp; (ext m; simp [ι])]
    have hc := congrArg (PowerSeries.coeff n) hm; rw [PowerSeries.coeff_map] at hc; exact hc
  have hmap_rhs : ((PowerSeries.coeff n ((PowerSeries.mk 1 : ℤ⟦X⟧) ^ n * Q) : ℤ) : ℚ) =
      PowerSeries.coeff n (φ ^ n * Q') := by
    have hm : PowerSeries.map ι ((PowerSeries.mk 1 : ℤ⟦X⟧) ^ n * Q) = φ ^ n * Q' := by
      rw [map_mul, map_pow, show PowerSeries.map ι (PowerSeries.mk 1) = φ by ext m; simp [φ, ι]]
    have hc := congrArg (PowerSeries.coeff n) hm; rw [PowerSeries.coeff_map] at hc; exact hc
  rw [hmap_lhs, ← hsc G, ← hres, hF_lhs, ← hmap_rhs]

private lemma coeff_prod_one_sub_X_pow_eq_pentagonal {R : Type*} [CommRing R] {m r : ℕ}
    (hr : r ≤ m) :
    PowerSeries.coeff r (∏ k ∈ Finset.range m, (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1))) =
      PowerSeries.coeff r (PowerSeries.pentagonalSeries R) := by
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp
    (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq R r)
  let M : ℕ := max m (s₀.sup id + 1)
  have hstep : ∀ d : ℕ,
      PowerSeries.coeff r (∏ k ∈ Finset.range (m + d), (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1))) =
        PowerSeries.coeff r (∏ k ∈ Finset.range m, (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1))) := by
    intro d; induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, Finset.prod_range_succ, mul_sub, mul_one, map_sub,
        mul_comm _ (PowerSeries.X ^ _), PowerSeries.coeff_X_pow_mul',
        ite_eq_right_iff.mpr fun h ↦ by omega, sub_zero, ih]
  rw [← hstep (M - m), show m + (M - m) = M by dsimp [M]; omega]
  exact hs₀ (Finset.range M) fun x hx ↦
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hx) (by dsimp [M]; omega))

private lemma one_sub_X_pow_mul_prod_geom (m : ℕ) (f : ℕ → ℕ) :
    (1 - (PowerSeries.X : ℤ⟦X⟧)) ^ m *
      ∏ k ∈ Finset.range m, ∑ t ∈ Finset.range (f k), (PowerSeries.X : ℤ⟦X⟧) ^ t =
      ∏ k ∈ Finset.range m, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ f k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      show (1 - (PowerSeries.X : ℤ⟦X⟧)) ^ m * (1 - PowerSeries.X) *
          ((∏ k ∈ Finset.range m, ∑ t ∈ Finset.range (f k), PowerSeries.X ^ t) *
            ∑ t ∈ Finset.range (f m), PowerSeries.X ^ t) =
        ((1 - PowerSeries.X) ^ m *
          ∏ k ∈ Finset.range m, ∑ t ∈ Finset.range (f k), PowerSeries.X ^ t) *
          ((1 - PowerSeries.X) * ∑ t ∈ Finset.range (f m), PowerSeries.X ^ t) by ring, ih]
    congr 1; linear_combination geom_sum_mul_neg (PowerSeries.X : ℤ⟦X⟧) (f m)

private lemma coeff_mahonian_le_eq_prod {n k : ℕ} (B : ℕ) (c : ℕ → ℕ) (f : ℕ → ℕ) (P : ℤ⟦X⟧)
    (hzero : B ≤ k → c k = 0)
    (hpoly : ∑ r ∈ Finset.range B, (c r : ℤ⟦X⟧) * PowerSeries.X ^ r =
      ∏ r ∈ Finset.range n, ∑ t ∈ Finset.range (f r), (PowerSeries.X : ℤ⟦X⟧) ^ t)
    (hP : ∀ r ≤ n, PowerSeries.coeff r (∏ j ∈ Finset.range n, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ f j)) =
      PowerSeries.coeff r P) (hkn : k ≤ n) :
    (c k : ℤ) = PowerSeries.coeff k ((PowerSeries.mk 1 : ℤ⟦X⟧) ^ n * P) := by
  have hinv : (PowerSeries.mk 1 : ℤ⟦X⟧) ^ n * (1 - PowerSeries.X) ^ n = 1 := by
    rw [← mul_pow, PowerSeries.mk_one_mul_one_sub_eq_one, one_pow]
  have hprod : ∑ r ∈ Finset.range B, (c r : ℤ⟦X⟧) * PowerSeries.X ^ r =
      (PowerSeries.mk 1 : ℤ⟦X⟧) ^ n * ∏ r ∈ Finset.range n, (1 - PowerSeries.X ^ f r) := by
    rw [← one_sub_X_pow_mul_prod_geom n f, ← mul_assoc, hinv, one_mul, hpoly]
  have hck : PowerSeries.coeff k (∑ r ∈ Finset.range B, (c r : ℤ⟦X⟧) * PowerSeries.X ^ r) =
      (c k : ℤ) := by
    simp_rw [map_sum, ← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul_X_pow,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk; · rfl
    · simp [hzero (not_lt.mp hk)]
  rw [← hck, hprod, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact Finset.sum_congr rfl fun ab hab ↦ congrArg _
    (hP ab.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab; omega))

private lemma symmMahonian_le_eq_coeff_pentagonal {n k : ℕ} (hkn : k ≤ n) :
    (symmMahonian n k : ℤ) =
      PowerSeries.coeff k ((PowerSeries.mk 1 : ℤ⟦X⟧) ^ n * PowerSeries.pentagonalSeries ℤ) :=
  coeff_mahonian_le_eq_prod (n.choose 2 + 1) (fun m ↦ symmMahonian n m) (· + 1)
    (PowerSeries.pentagonalSeries ℤ) (fun hle ↦ symmMahonian_eq_zero_of_choose_two_lt (by omega))
    (sum_range_symmMahonian_mul_pow n (PowerSeries.X : ℤ⟦X⟧))
    (fun _ hr ↦ coeff_prod_one_sub_X_pow_eq_pentagonal hr) hkn

private lemma typeBMahonian_le_eq_coeff_evenPentagonal {n k : ℕ} (hkn : k ≤ n) :
    (typeBMahonian n k : ℤ) =
      PowerSeries.coeff k ((PowerSeries.mk 1 : ℤ⟦X⟧) ^ n * evenPentagonalSeries ℤ) := by
  refine coeff_mahonian_le_eq_prod (n ^ 2 + 1) (fun m ↦ typeBMahonian n m) (fun r ↦ 2 * (r + 1))
    (evenPentagonalSeries ℤ) (fun hle ↦ typeBMahonian_eq_zero_of_sq_lt
      (show (n ^ 2 : ℤ) < (k : ℤ) by exact_mod_cast (show n ^ 2 < k by omega))) ?_
    (fun r hr ↦ ?_) hkn
  · rw [sum_range_typeBMahonian_mul_pow n (PowerSeries.X : ℤ⟦X⟧)]
    exact Finset.prod_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩,
        by omega⟩)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega])
  · rw [prod_one_sub_X_even_eq_subst, evenPentagonalSeries_def,
      PowerSeries.coeff_subst_X_pow (by decide : 2 ≠ 0),
      PowerSeries.coeff_subst_X_pow (by decide : 2 ≠ 0),
      coeff_prod_one_sub_X_pow_eq_pentagonal (by omega : r / 2 ≤ n)]

private lemma map_intCast_pentagonalSeries (R : Type*) [CommRing R] :
    PowerSeries.map (Int.castRingHom R) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.pentagonalSeries R := by
  ext n; rw [PowerSeries.coeff_map, Int.coe_castRingHom]
  by_cases h : n ∈ Set.range pentagonal
  · rcases h with ⟨k, rfl⟩
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,
      PowerSeries.coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd k with hk | hk <;> [rw [Int.negOnePow_even k hk];
      rw [Int.negOnePow_odd k hk]] <;> simp
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ h,
      PowerSeries.coeff_pentagonalSeries_eq_zero R h]; simp

private lemma subdiagGF_int_eq_pow_mul_subst (a : ℕ → ℤ → ℕ) (P : ℤ⟦X⟧)
    (hneg : ∀ n (k : ℤ), k < 0 → a n k = 0)
    (hle : ∀ {n k : ℕ}, k ≤ n →
      (a n k : ℤ) = PowerSeries.coeff k ((PowerSeries.mk 1 : ℤ⟦X⟧) ^ n * P)) (j : ℕ) :
    PowerSeries.mk (fun n ↦ (a n ((n : ℤ) - j) : ℤ)) =
      shiftedCatalanSeries ℤ ^ j *
        ((1 - PowerSeries.X) * geomTwoSeries ℤ * P).subst (shiftedCatalanSeries ℤ) := by
  have hUs := PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_shiftedCatalanSeries ℤ)
  let ψ : ℤ⟦X⟧ →ₐ[ℤ] ℤ⟦X⟧ := PowerSeries.substAlgHom hUs
  have hmul : shiftedCatalanSeries ℤ ^ j *
      ((1 - PowerSeries.X) * geomTwoSeries ℤ * P).subst (shiftedCatalanSeries ℤ) =
      ((1 - PowerSeries.X) * geomTwoSeries ℤ * (PowerSeries.X ^ j * P)).subst
        (shiftedCatalanSeries ℤ) := by
    calc shiftedCatalanSeries ℤ ^ j * _
        = ψ (PowerSeries.X ^ j) * ψ ((1 - PowerSeries.X) * geomTwoSeries ℤ * P) := by
            simp only [ψ, map_pow, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hUs]
      _ = _ := by rw [← map_mul, ← PowerSeries.coe_substAlgHom hUs]; congr 1; ring
  rw [hmul]; ext n
  rw [PowerSeries.coeff_mk, coeff_subst_shiftedCatalanSeries_kernel_all,
    show (PowerSeries.mk 1 : ℤ⟦X⟧) ^ n * (PowerSeries.X ^ j * P) =
      PowerSeries.X ^ j * ((PowerSeries.mk 1 : ℤ⟦X⟧) ^ n * P) by ring,
    PowerSeries.coeff_X_pow_mul']
  split_ifs with hjn
  · rw [show ((n : ℤ) - j) = ↑(n - j) by omega, hle (Nat.sub_le n j)]
  · rw [hneg n _ (by omega), Nat.cast_zero]

/-- Main-diagonal Lagrange-inversion identity $S_0(X) = R(X C(X))$ over every commutative ring
`R`. -/
theorem symmSubdiagGF_zero_eq_subst (R : Type*) [CommRing R] :
    symmSubdiagGF R 0 = (symmDiagKernel R).subst (shiftedCatalanSeries R) := by
  have hZ : symmSubdiagGF ℤ 0 = (symmDiagKernel ℤ).subst (shiftedCatalanSeries ℤ) := by
    simpa [symmSubdiagGF, symmDiagKernel] using subdiagGF_int_eq_pow_mul_subst symmMahonian
      (PowerSeries.pentagonalSeries ℤ) (fun _ _ hk ↦ symmMahonian_eq_zero_of_lt_zero hk)
      symmMahonian_le_eq_coeff_pentagonal 0
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  rw [map_symmSubdiagGF,
    map_subst_single _ _ _ (.of_constantCoeff_zero' (constantCoeff_shiftedCatalanSeries ℤ)),
    map_shiftedCatalanSeries] at hmap
  refine hmap.trans (congrArg (PowerSeries.subst (shiftedCatalanSeries R)) ?_)
  rw [symmDiagKernel, symmDiagKernel, map_mul, map_mul, map_intCast_pentagonalSeries]
  congr 2 <;> [simp; (ext n; simp)]

/-- Main-diagonal Lagrange-inversion identity $T_0(X) = L(X C(X))$ over every commutative ring
`R`. -/
theorem typeBSubdiagGF_zero_eq_subst (R : Type*) [CommRing R] :
    typeBSubdiagGF R 0 = (typeBDiagKernel R).subst (shiftedCatalanSeries R) := by
  have hZ : typeBSubdiagGF ℤ 0 = (typeBDiagKernel ℤ).subst (shiftedCatalanSeries ℤ) := by
    simpa [typeBSubdiagGF, typeBDiagKernel] using subdiagGF_int_eq_pow_mul_subst typeBMahonian
      (evenPentagonalSeries ℤ) (fun _ _ hk ↦ typeBMahonian_eq_zero_of_lt_zero hk)
      typeBMahonian_le_eq_coeff_evenPentagonal 0
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  rw [map_typeBSubdiagGF,
    map_subst_single _ _ _ (.of_constantCoeff_zero' (constantCoeff_shiftedCatalanSeries ℤ)),
    map_shiftedCatalanSeries] at hmap
  refine hmap.trans (congrArg (PowerSeries.subst (shiftedCatalanSeries R)) ?_)
  rw [typeBDiagKernel, typeBDiagKernel, map_mul, map_mul, evenPentagonalSeries_def,
    evenPentagonalSeries_def, map_subst_single _ _ _ (hasSubst_X_sq ℤ),
    map_intCast_pentagonalSeries, map_pow, PowerSeries.map_X]
  congr 2 <;> [simp; (ext n; simp)]

private lemma subdiagGF_eq_pow_mul_of_int {R : Type*} [CommSemiring R] (a : ℕ → ℤ → ℕ) (j : ℕ)
    (hZ : PowerSeries.mk (fun n ↦ (a n ((n : ℤ) - j) : ℤ)) =
      shiftedCatalanSeries ℤ ^ j * PowerSeries.mk (fun n ↦ (a n (n : ℤ) : ℤ))) :
    PowerSeries.mk (fun n ↦ (a n ((n : ℤ) - j) : R)) =
      shiftedCatalanSeries R ^ j * PowerSeries.mk (fun n ↦ (a n (n : ℤ) : R)) := by
  have hN : PowerSeries.mk (fun n ↦ a n ((n : ℤ) - j)) =
      shiftedCatalanSeries ℕ ^ j * PowerSeries.mk (fun n ↦ a n (n : ℤ)) := by
    ext n; apply Nat.cast_injective (R := ℤ)
    have hc := congrArg (PowerSeries.coeff n) hZ
    have hm1 : PowerSeries.map (Nat.castRingHom ℤ) (PowerSeries.mk fun m ↦ a m ((m : ℤ) - j)) =
        PowerSeries.mk fun m ↦ (a m ((m : ℤ) - j) : ℤ) := by ext m; simp
    have hm0 : PowerSeries.map (Nat.castRingHom ℤ) (PowerSeries.mk fun m ↦ a m (m : ℤ)) =
        PowerSeries.mk fun m ↦ (a m (m : ℤ) : ℤ) := by ext m; simp
    rwa [← hm1, ← hm0, ← map_shiftedCatalanSeries (Nat.castRingHom ℤ), ← map_pow, ← map_mul,
      PowerSeries.coeff_map, PowerSeries.coeff_map] at hc
  have hR := congrArg (PowerSeries.map (Nat.castRingHom R)) hN
  rw [map_mul, map_pow, map_shiftedCatalanSeries] at hR
  exact (by ext m; simp : _ = PowerSeries.map (Nat.castRingHom R) _).trans
    (hR.trans (congrArg _ (by ext m; simp)))

/-- Subdiagonal factorization $T_j(X) = (X C(X))^j T_0(X)$ for all $j \in \mathbb{N}$. -/
theorem typeBSubdiagGF_eq_pow_mul (R : Type*) [CommSemiring R] (j : ℕ) :
    typeBSubdiagGF R j = shiftedCatalanSeries R ^ j * typeBSubdiagGF R 0 := by
  simpa [typeBSubdiagGF] using subdiagGF_eq_pow_mul_of_int typeBMahonian j <| by
    simpa [typeBSubdiagGF, typeBDiagKernel] using (subdiagGF_int_eq_pow_mul_subst typeBMahonian
      (evenPentagonalSeries ℤ) (fun _ _ hk ↦ typeBMahonian_eq_zero_of_lt_zero hk)
      typeBMahonian_le_eq_coeff_evenPentagonal j).trans
        (congrArg (shiftedCatalanSeries ℤ ^ j * ·) (typeBSubdiagGF_zero_eq_subst ℤ).symm)

/-- Subdiagonal recurrence $T_{j + 1}(X) = X C(X) T_j(X)$. -/
theorem typeBSubdiagGF_succ (R : Type*) [CommSemiring R] (j : ℕ) :
    typeBSubdiagGF R (j + 1) = shiftedCatalanSeries R * typeBSubdiagGF R j := by
  rw [typeBSubdiagGF_eq_pow_mul R (j + 1), typeBSubdiagGF_eq_pow_mul R j, pow_succ', mul_assoc]

/-- Closed form $T_j(X) = (X C(X))^j L(X C(X))$ for all $j \in \mathbb{N}$ over `[CommRing R]`. -/
theorem typeBSubdiagGF_eq_pow_mul_subst (R : Type*) [CommRing R] (j : ℕ) :
    typeBSubdiagGF R j =
      shiftedCatalanSeries R ^ j * (typeBDiagKernel R).subst (shiftedCatalanSeries R) := by
  rw [typeBSubdiagGF_eq_pow_mul, typeBSubdiagGF_zero_eq_subst]

/-- Symmetric-group subdiagonal factorization $S_j(X) = (X C(X))^j S_0(X)$ for all
$j \in \mathbb{N}$. -/
theorem symmSubdiagGF_eq_pow_mul (R : Type*) [CommSemiring R] (j : ℕ) :
    symmSubdiagGF R j = shiftedCatalanSeries R ^ j * symmSubdiagGF R 0 := by
  simpa [symmSubdiagGF] using subdiagGF_eq_pow_mul_of_int symmMahonian j <| by
    simpa [symmSubdiagGF, symmDiagKernel] using (subdiagGF_int_eq_pow_mul_subst symmMahonian
      (PowerSeries.pentagonalSeries ℤ) (fun _ _ hk ↦ symmMahonian_eq_zero_of_lt_zero hk)
      symmMahonian_le_eq_coeff_pentagonal j).trans
        (congrArg (shiftedCatalanSeries ℤ ^ j * ·) (symmSubdiagGF_zero_eq_subst ℤ).symm)

/-- Symmetric-group subdiagonal recurrence $S_{j + 1}(X) = X C(X) S_j(X)$. -/
theorem symmSubdiagGF_succ (R : Type*) [CommSemiring R] (j : ℕ) :
    symmSubdiagGF R (j + 1) = shiftedCatalanSeries R * symmSubdiagGF R j := by
  rw [symmSubdiagGF_eq_pow_mul R (j + 1), symmSubdiagGF_eq_pow_mul R j, pow_succ', mul_assoc]

/-- Convolution identity $i_B(n, n - j - 1) = \sum_{i = 0}^{n - 1} i_B(i, i - j) C_{n - 1 - i}$. -/
theorem typeBMahonian_subdiag_conv (n j : ℕ) :
    typeBMahonian n ((n : ℤ) - j - 1) =
      ∑ i ∈ Finset.range n, typeBMahonian i ((i : ℤ) - j) * catalan (n - 1 - i) := by
  have hc := congrArg (PowerSeries.coeff n) (typeBSubdiagGF_succ ℕ j)
  rw [coeff_typeBSubdiagGF, Nat.cast_id, mul_comm,
    show ((n : ℤ) - ↑(j + 1)) = (n : ℤ) - j - 1 by push_cast; ring, PowerSeries.coeff_mul] at hc
  rw [hc]; rcases n with _ | m
  · simp
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (typeBSubdiagGF ℕ j) *
        PowerSeries.coeff b (shiftedCatalanSeries ℕ)) (m + 1), Finset.sum_range_succ,
      Nat.sub_self, coeff_zero_shiftedCatalanSeries, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [coeff_typeBSubdiagGF, Nat.cast_id, show m + 1 - i = (m - i) + 1 by omega,
      coeff_succ_shiftedCatalanSeries, Nat.cast_id, Nat.add_sub_cancel]

private lemma rawCatalanGF_eq_shiftedCatalanSeries :
    (PowerSeries.mk fun k ↦ (#(typeBCatalanPermSet k) : ℤ)) = shiftedCatalanSeries ℤ := by
  have hraw : typeBSubdiagGF ℤ 1 =
      PowerSeries.mk (fun k ↦ (#(typeBCatalanPermSet k) : ℤ)) * typeBSubdiagGF ℤ 0 := by
    ext n; rw [coeff_typeBSubdiagGF, PowerSeries.coeff_mul,
      show ((n : ℤ) - ↑(1 : ℕ)) = (n : ℤ) - ↑(0 : ℕ) - 1 by push_cast; ring, typeBMahonian_def,
      ← Fintype.card_coe, Fintype.card_congr (typeBSubdiagDecompEquiv n 0), Fintype.card_sigma,
      Nat.cast_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ PowerSeries.coeff x (PowerSeries.mk fun k ↦ (#(typeBCatalanPermSet k) : ℤ)) *
          PowerSeries.coeff y (typeBSubdiagGF ℤ 0)) n, ← Fin.sum_univ_eq_sum_range _ (n + 1)]
    refine Finset.sum_bij (fun i _ ↦ i.rev) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun k _ ↦ ⟨k.rev, Finset.mem_univ _, Fin.rev_rev k⟩)
      fun i _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, ← typeBMahonian_def,
      PowerSeries.coeff_mk, coeff_typeBSubdiagGF, Fin.val_rev,
      show n + 1 - (i.1 + 1) = n - i.1 by omega, show n - (n - i.1) = i.1 by have := i.2; omega,
      Nat.cast_mul, mul_comm]
  have hunit : IsUnit (typeBSubdiagGF ℤ 0) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_typeBSubdiagGF]
    simp only [↓reduceIte]; exact isUnit_one
  exact hunit.mul_right_cancel (hraw.symm.trans (typeBSubdiagGF_succ ℤ 0))

/-- For $n \ge 1$, the symmetric Catalan prefix set $\mathcal{C}_n$ has cardinality $C_{n - 1}$. -/
theorem card_symmCatalanPermSet {n : ℕ} (hn : 1 ≤ n) :
    #(symmCatalanPermSet n) = catalan (n - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 d, Nat.add_sub_cancel, ← card_typeBCatalanPermSet_eq_symm]
  have hc := congrArg (PowerSeries.coeff (d + 1)) rawCatalanGF_eq_shiftedCatalanSeries
  rw [PowerSeries.coeff_mk, coeff_succ_shiftedCatalanSeries] at hc; exact_mod_cast hc

/-- For $n \ge 1$, $|\mathcal{C}_B(n)| = |\mathcal{C}_n| = C_{n - 1}$. -/
theorem card_typeBCatalanPermSet {n : ℕ} (hn : 1 ≤ n) :
    #(typeBCatalanPermSet n) = #(symmCatalanPermSet n) ∧
      #(typeBCatalanPermSet n) = catalan (n - 1) :=
  ⟨card_typeBCatalanPermSet_eq_symm n,
    (card_typeBCatalanPermSet_eq_symm n).trans (card_symmCatalanPermSet hn)⟩

/-- Explicit elements of $I_B(3, 2) = \{231, 312, 2\text{-}13, \text{-}132, \text{-}213\}$. -/
theorem typeBInvSet_three_two_signedVal :
    (typeBInvSet 3 2).image (fun π m ↦ π.signedVal m) =
      {![2, 3, 1], ![3, 1, 2], ![2, -1, 3], ![-1, 3, 2], ![-2, 1, 3]} := by
  rw [typeBInvSet_def]; simp_rw [typeBInv_def, SignedPerm.signedVal_def]; decide

/-- Explicit elements of $\mathcal{C}_B(3) = \{231, 312\}$. -/
theorem typeBCatalanPermSet_three_signedVal :
    (typeBCatalanPermSet 3).image (fun π m ↦ π.signedVal m) = {![2, 3, 1], ![3, 1, 2]} := by
  rw [typeBCatalanPermSet, typeBInvSet_def]
  simp_rw [typeBInv_def, typeBPrefixInv, pfxSum, SignedPerm.signedVal_def]; decide

/-- Verification that $|\mathcal{C}_B(3)| = C_2 = 2$. -/
theorem card_typeBCatalanPermSet_three :
    #(typeBCatalanPermSet 3) = catalan 2 ∧ #(typeBCatalanPermSet 3) = 2 := by
  have h := (card_typeBCatalanPermSet (by omega : 1 ≤ 3)).2; exact ⟨h, h.trans catalan_two⟩

end Papers.arxiv_2408_02424
