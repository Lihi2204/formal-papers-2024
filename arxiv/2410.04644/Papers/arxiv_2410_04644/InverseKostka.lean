module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karlee J. Westrem, "A New Symmetric
   Function Identity With an Application to symmetric group character values",
   arXiv:2410.04644 (v1), https://arxiv.org/abs/2410.04644v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_04644/README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.Bases

import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Two-Copy Monomial Symmetric Functions and Inverse Kostka Numbers

This module develops the symmetric-function building blocks, monomial exponent bounds, and
inverse Kostka triangularity machinery under standard Lean axioms for Westrem's identity and
its application to character row sums of the symmetric group (`arXiv:2410.04644v1`).

## Main declarations

- `Papers.arxiv_2410_04644.doublePart`: the two-copy partition $(k, k) \vdash 2k$ for $k > 0$.
- `Papers.arxiv_2410_04644.psum_sq_sub_psum_two_mul_eq_two_mul_msymm_doublePart`,
  `Papers.arxiv_2410_04644.stablePsum_sq_sub_two_mul_eq_two_mul_stableMsymm_doublePart`,
  `Papers.arxiv_2410_04644.of_stablePsum_sq_sub_two_mul_eq_two_mul_stableMsymm_doublePart`:
  the single-part identity $p_k^2 - p_{2k} = 2 m_{(k, k)}$ in finite alphabets, homogeneous
  degree $2k$, and the graded ring of symmetric functions.
- `Papers.arxiv_2410_04644.stableMsymm_doublePart_one`,
  `Papers.arxiv_2410_04644.of_stableMsymm_doublePart_one`,
  `Papers.arxiv_2410_04644.of_stableMsymm_doublePart_two`: elementary-symmetric expansions of
  $m_{(1,1)}$ and $m_{(2,2)}$.
- `Papers.arxiv_2410_04644.le_of_coeff_msymm_doublePart_ne_zero`,
  `Papers.arxiv_2410_04644.le_add_of_coeff_mul_ne_zero`,
  `Papers.arxiv_2410_04644.stableMsymmBasis_repr_prod_doublePart_eq_zero_of_lt`: individual
  exponent bounds and vanishing of monomial coordinates of $\prod_i m_{(L_i, L_i)}$ when
  $\tau_1 > n$.
- `Papers.arxiv_2410_04644.invKostkaNumber`,
  `Papers.arxiv_2410_04644.invKostkaNumber_eq_zero_of_not_dominates`,
  `Papers.arxiv_2410_04644.stableHallInner_prod_doublePart_stableSchur_eq_zero_of_lt`,
  `Papers.arxiv_2410_04644.invKostkaNumber_two_witness`: inverse Kostka numbers
  $K^{-1}(\tau, \mu)$, unitriangularity with respect to dominance, and vanishing of the Hall
  pairing $\langle \prod_i m_{(L_i, L_i)}, s_\mu \rangle$ for $\mu_1 > n$.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.04644v1`)

- Section 2, lines 98–205 (monomial and power-sum symmetric functions, single-part identity
  $p_k^2 - p_{2k} = 2 m_{(k,k)}$): `doublePart`,
  `psum_sq_sub_psum_two_mul_eq_two_mul_msymm_doublePart`,
  `stablePsum_sq_sub_two_mul_eq_two_mul_stableMsymm_doublePart`,
  `of_stablePsum_sq_sub_two_mul_eq_two_mul_stableMsymm_doublePart`,
  `stableMsymm_doublePart_one`, `of_stableMsymm_doublePart_one`,
  `of_stableMsymm_doublePart_two`.
- Section 3, lines 346–360 (inverse Kostka transition $m_\tau = \sum_\mu K^{-1}(\tau, \mu) s_\mu$,
  dominance vanishing, and first-row bound $\tau_1 \le n$ on
  $\prod_{i=1}^r m_{\lambda_i,\lambda_i}$):
  `le_of_coeff_msymm_doublePart_ne_zero`, `le_add_of_coeff_mul_ne_zero`,
  `stableMsymmBasis_repr_prod_doublePart_eq_zero_of_lt`, `invKostkaNumber`,
  `stableMsymm_eq_sum_invKostkaNumber_smul_stableSchur`,
  `stableHallInner_stableMsymm_stableSchur`, `sum_kostkaNumber_mul_invKostkaNumber`,
  `sum_invKostkaNumber_mul_kostkaNumber`, `invKostkaNumber_self`,
  `invKostkaNumber_eq_zero_of_not_dominates`, `invKostkaNumber_eq_zero_of_rowLen_lt`,
  `stableHallInner_prod_doublePart_stableSchur_eq_zero_of_lt`, `invKostkaNumber_two_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04644

open Finset MvPolynomial DirectSum

/-! ### 1. The two-copy partition `(k, k) ⊢ 2 * k` -/

private theorem replicate_two_pos {k : ℕ} (hk : 0 < k) {x : ℕ}
    (hx : x ∈ Multiset.replicate 2 k) : 0 < x :=
  (Multiset.eq_of_mem_replicate hx) ▸ hk

/-- Two-copy partition $(k, k) \vdash 2k$ for $k > 0$. -/
def doublePart (k : ℕ) (hk : 0 < k) : (2 * k).Partition where
  parts := Multiset.replicate 2 k
  parts_pos := replicate_two_pos hk
  parts_sum := by rw [Multiset.sum_replicate]; rfl

/-- Explicit characterization of `doublePart` via `Nat.Partition.ofSums` on
`Multiset.replicate 2 k`. -/
theorem doublePart_def (k : ℕ) (hk : 0 < k) :
    doublePart k hk =
      Nat.Partition.ofSums (2 * k) (Multiset.replicate 2 k)
        (by rw [Multiset.sum_replicate]; rfl) := by
  refine Nat.Partition.ext ?_
  change Multiset.replicate 2 k = _
  rw [Nat.Partition.ofSums_parts,
    Multiset.filter_eq_self.mpr fun x hx ↦ (replicate_two_pos hk hx).ne']

/-- The parts multiset of `doublePart k hk` is `{k, k}`. -/
@[simp, grind =]
theorem doublePart_parts (k : ℕ) (hk : 0 < k) :
    (doublePart k hk).parts = {k, k} := by
  rw [doublePart_def, Nat.Partition.ofSums_parts,
    Multiset.filter_eq_self.mpr fun x hx ↦ (replicate_two_pos hk hx).ne']
  rfl

/-- `doublePart k hk` has length $2$. -/
@[grind =]
theorem card_parts_doublePart (k : ℕ) (hk : 0 < k) :
    (doublePart k hk).parts.card = 2 := by
  rw [doublePart_parts]
  rfl

/-- Decreasingly sorted parts of `doublePart k hk` are `[k, k]`. -/
theorem sort_parts_doublePart (k : ℕ) (hk : 0 < k) :
    (doublePart k hk).parts.sort (· ≥ ·) = [k, k] := by
  rw [doublePart_parts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
    Multiset.sort_singleton]

/-- First row length of the Young diagram of `doublePart k hk` is $k$. -/
@[grind =]
theorem rowLen_ofPartition_doublePart_zero (k : ℕ) (hk : 0 < k) :
    (YoungDiagram.ofPartition (doublePart k hk)).rowLen 0 = k := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_doublePart]
  rfl

/-- Second row length of the Young diagram of `doublePart k hk` is $k$. -/
@[grind =]
theorem rowLen_ofPartition_doublePart_one (k : ℕ) (hk : 0 < k) :
    (YoungDiagram.ofPartition (doublePart k hk)).rowLen 1 = k := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_doublePart]
  rfl

private theorem partition_two_eq_indiscrete_or_ones (μ : (2 : ℕ).Partition) :
    μ = Nat.Partition.indiscrete 2 ∨ μ = TauCeti.Nat.Partition.ones 2 := by
  have hsum := Nat.Partition.sum_sort_parts μ
  cases hs : μ.parts.sort (· ≥ ·) with
  | nil =>
    rw [hs] at hsum
    simp at hsum
  | cons a l =>
    have ha : 0 < a := μ.parts_pos ((Multiset.mem_sort _).mp (by rw [hs]; simp))
    cases l with
    | nil =>
      rw [hs, List.sum_cons, List.sum_nil, add_zero] at hsum
      left
      refine Nat.Partition.ext ?_
      rw [← Multiset.sort_eq μ.parts (· ≥ ·), hs, hsum,
        Nat.Partition.indiscrete_parts (by omega : 2 ≠ 0)]
      rfl
    | cons b l' =>
      have hb : 0 < b := μ.parts_pos ((Multiset.mem_sort _).mp (by rw [hs]; simp))
      cases l' with
      | nil =>
        rw [hs, List.sum_cons, List.sum_cons, List.sum_nil, add_zero] at hsum
        have hab : a = 1 ∧ b = 1 := by omega
        right
        refine Nat.Partition.ext ?_
        rw [← Multiset.sort_eq μ.parts (· ≥ ·), hs, hab.1, hab.2,
          TauCeti.Nat.Partition.ones_parts]
        rfl
      | cons c l'' =>
        have hc : 0 < c := μ.parts_pos ((Multiset.mem_sort _).mp (by rw [hs]; simp))
        rw [hs, List.sum_cons, List.sum_cons, List.sum_cons] at hsum
        omega

/-- For `k = 1`, `doublePart 1 Nat.one_pos` coincides with `TauCeti.Nat.Partition.ones 2`. -/
theorem doublePart_one_eq_ones :
    doublePart 1 Nat.one_pos = TauCeti.Nat.Partition.ones 2 :=
  Nat.Partition.ext (by rw [doublePart_parts, TauCeti.Nat.Partition.ones_parts]; rfl)

/-! ### 2. Single-part power-sum vs monomial identity $p_k^2 - p_{2k} = 2 m_{(k, k)}$ -/

private theorem support_single_add_single_of_ne {σ : Type*} [DecidableEq σ] {i j : σ} (hij : i ≠ j)
    {k : ℕ} (hk : 0 < k) :
    (Finsupp.single i k + Finsupp.single j k).support = {i, j} := by
  ext x
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, mem_insert, mem_singleton]
  by_cases hxi : x = i
  · subst hxi
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij, add_zero]
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hk.ne'⟩
  · by_cases hxj : x = j
    · subst hxj
      rw [Finsupp.single_eq_of_ne (Ne.symm hij), Finsupp.single_eq_same, zero_add]
      exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hk.ne'⟩
    · rw [Finsupp.single_eq_of_ne hxi, Finsupp.single_eq_of_ne hxj, add_zero]
      exact ⟨fun h ↦ absurd rfl h, fun h ↦ h.elim (fun h1 ↦ absurd h1 hxi)
        (fun h2 ↦ absurd h2 hxj)⟩

private theorem weightPartition_eq_doublePart_iff {σ : Type*} [DecidableEq σ] {k : ℕ} (hk : 0 < k)
    {d : σ →₀ ℕ} (hd : d.degree = 2 * k) :
    TauCeti.weightPartition d hd = doublePart k hk ↔
      ∃ i j : σ, i ≠ j ∧ d = Finsupp.single i k + Finsupp.single j k := by
  constructor
  · intro hpart
    have hmap : Multiset.map d d.support.val = k ::ₘ {k} := by
      have hc := congrArg Nat.Partition.parts hpart
      rwa [TauCeti.weightPartition_parts, doublePart_parts, Multiset.insert_eq_cons] at hc
    have hcard : d.support.card = 2 := by
      have hc := congrArg Multiset.card hmap
      rw [Multiset.card_map, Multiset.card_cons, Multiset.card_singleton] at hc
      exact hc
    obtain ⟨i, j, hij, hsupp⟩ := Finset.card_eq_two.mp hcard
    have hvals : ∀ x ∈ d.support, d x = k := by
      intro x hx
      have hmem : d x ∈ Multiset.map d d.support.val :=
        Multiset.mem_map.mpr ⟨x, hx, rfl⟩
      rw [hmap] at hmem
      rcases Multiset.mem_cons.mp hmem with h1 | h2
      · exact h1
      · exact Multiset.mem_singleton.mp h2
    refine ⟨i, j, hij, Finsupp.ext fun x ↦ ?_⟩
    rw [Finsupp.add_apply]
    by_cases hxi : x = i
    · subst hxi
      have hxmem : x ∈ d.support := by rw [hsupp]; simp
      rw [hvals x hxmem, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij, add_zero]
    · by_cases hxj : x = j
      · subst hxj
        have hxmem : x ∈ d.support := by rw [hsupp]; simp
        rw [hvals x hxmem, Finsupp.single_eq_of_ne (Ne.symm hij), Finsupp.single_eq_same, zero_add]
      · have hxnot : x ∉ d.support := by rw [hsupp]; simp [hxi, hxj]
        rw [Finsupp.notMem_support_iff.mp hxnot, Finsupp.single_eq_of_ne hxi,
          Finsupp.single_eq_of_ne hxj, add_zero]
  · rintro ⟨i, j, hij, rfl⟩
    refine Nat.Partition.ext ?_
    rw [TauCeti.weightPartition_parts, doublePart_parts, support_single_add_single_of_ne hij hk,
      Finset.insert_val_of_notMem (by simp [hij]), Finset.singleton_val, Multiset.map_cons,
      Multiset.map_singleton, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij, add_zero, Finsupp.single_eq_of_ne (Ne.symm hij),
      Finsupp.single_eq_same, zero_add, Multiset.insert_eq_cons]

/-- Single-part power-sum vs monomial identity in a finite alphabet:
$p_k^2 - p_{2k} = 2 m_{(k, k)}$ in `MvPolynomial σ R` over any commutative ring $R$. -/
theorem psum_sq_sub_psum_two_mul_eq_two_mul_msymm_doublePart {σ : Type*} [Fintype σ]
    [DecidableEq σ] (R : Type*) [CommRing R] {k : ℕ} (hk : 0 < k) :
    psum σ R k ^ 2 - psum σ R (2 * k) = 2 * msymm σ R (doublePart k hk) := by
  have hexp : psum σ R k ^ 2 - psum σ R (2 * k) =
      ∑ p ∈ (univ ×ˢ univ : Finset (σ × σ)) with p.1 ≠ p.2,
        monomial (Finsupp.single p.1 k + Finsupp.single p.2 k) (1 : R) := by
    rw [sq, psum, psum, sum_mul_sum, ← sum_product']
    have hdiag : (∑ i : σ, (X i : MvPolynomial σ R) ^ (2 * k)) =
        ∑ p ∈ (univ ×ˢ univ : Finset (σ × σ)) with ¬(p.1 ≠ p.2),
          (X p.1 : MvPolynomial σ R) ^ k * X p.2 ^ k := by
      simp only [not_not]
      refine sum_bij (fun i _ ↦ (i, i)) (fun i _ ↦ by simp)
        (fun i₁ _ i₂ _ h ↦ (Prod.mk.inj h).1)
        (fun ⟨i, j⟩ hp ↦ ⟨i, mem_univ i, by
          have hij : i = j := (mem_filter.mp hp).2
          subst hij; rfl⟩)
        (fun i _ ↦ by rw [← pow_add, ← two_mul])
    rw [hdiag, ← sum_filter_add_sum_filter_not (univ ×ˢ univ) (fun p : σ × σ ↦ p.1 ≠ p.2)
      (fun p ↦ (X p.1 : MvPolynomial σ R) ^ k * X p.2 ^ k), add_sub_cancel_right]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  ext d
  rw [hexp, coeff_sum, show (2 : MvPolynomial σ R) = C 2 from rfl, coeff_C_mul]
  simp only [coeff_monomial]
  rw [sum_boole]
  by_cases hd : d.degree = 2 * k
  · rw [TauCeti.coeff_msymm R (doublePart k hk) hd]
    by_cases hw : TauCeti.weightPartition d hd = doublePart k hk
    · rw [ite_eq_left hw, mul_one]
      obtain ⟨i, j, hij, rfl⟩ := (weightPartition_eq_doublePart_iff hk hd).mp hw
      have hset : ({p ∈ (univ ×ˢ univ : Finset (σ × σ)) | p.1 ≠ p.2}.filter
          fun p ↦ Finsupp.single p.1 k + Finsupp.single p.2 k =
            Finsupp.single i k + Finsupp.single j k) = {(i, j), (j, i)} := by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_product, mem_univ, true_and, ne_eq, mem_insert,
          mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨hab, heq⟩ ↦ ?_, ?_⟩
        · have hsupp_eq : ({a, b} : Finset σ) = {i, j} := by
            rw [← support_single_add_single_of_ne hab hk, heq,
              support_single_add_single_of_ne hij hk]
          have ha : a ∈ ({i, j} : Finset σ) := by rw [← hsupp_eq]; simp
          have hb : b ∈ ({i, j} : Finset σ) := by rw [← hsupp_eq]; simp
          simp only [mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
          · exact absurd rfl hab
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hij, rfl⟩
          · exact ⟨hij.symm, add_comm _ _⟩
      rw [hset, card_pair (by intro h; exact hij (Prod.mk.inj h).1), Nat.cast_ofNat]
    · rw [ite_eq_right hw, mul_zero]
      suffices ({p ∈ (univ ×ˢ univ : Finset (σ × σ)) | p.1 ≠ p.2}.filter
          fun p ↦ Finsupp.single p.1 k + Finsupp.single p.2 k = d) = ∅ by
        rw [this, card_empty, Nat.cast_zero]
      rw [filter_eq_empty_iff]
      rintro ⟨a, b⟩ hp heq
      have hab : a ≠ b := (mem_filter.mp hp).2
      exact hw ((weightPartition_eq_doublePart_iff hk hd).mpr ⟨a, b, hab, heq.symm⟩)
  · rw [TauCeti.coeff_msymm_eq_zero_of_degree_ne R (doublePart k hk) hd, mul_zero]
    suffices ({p ∈ (univ ×ˢ univ : Finset (σ × σ)) | p.1 ≠ p.2}.filter
        fun p ↦ Finsupp.single p.1 k + Finsupp.single p.2 k = d) = ∅ by
      rw [this, card_empty, Nat.cast_zero]
    rw [filter_eq_empty_iff]
    rintro ⟨a, b⟩ _ rfl
    apply hd
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single, ← two_mul]

/-- Homogeneous degree-$2k$ identity $p_k^2 - p_{2k} = 2 m_{(k, k)}$ in
`TauCeti.stableSymmetricSubmodule R (2 * k)`. -/
theorem stablePsum_sq_sub_two_mul_eq_two_mul_stableMsymm_doublePart (R : Type*) [CommRing R]
    {k : ℕ} (hk : 0 < k) :
    (show k + k = 2 * k by omega) ▸
      TauCeti.stableSymmetricMul R k k (TauCeti.stablePsum R hk.ne') (TauCeti.stablePsum R hk.ne') -
      TauCeti.stablePsum R (by omega : 2 * k ≠ 0) =
      (2 : R) • TauCeti.stableMsymm R (doublePart k hk) := by
  refine TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
  have hcast : ∀ {n m : ℕ} (hnm : n = m) (x : TauCeti.stableSymmetricSubmodule R n),
      (TauCeti.stableSymmetricProj R m d (hnm ▸ x) : MvPolynomial (Fin d) R) =
        TauCeti.stableSymmetricProj R n d x := by
    rintro n _ rfl x; rfl
  rw [map_sub, Submodule.coe_sub, hcast (show k + k = 2 * k by omega),
    TauCeti.coe_stableSymmetricProj_stableSymmetricMul,
    TauCeti.coe_stableSymmetricProj_stablePsum, TauCeti.coe_stableSymmetricProj_stablePsum,
    map_smul, Submodule.coe_smul, TauCeti.coe_stableSymmetricProj_stableMsymm,
    ← sq, psum_sq_sub_psum_two_mul_eq_two_mul_msymm_doublePart R hk, Algebra.smul_def, map_ofNat]

/-- Graded-ring identity $p_k^2 - p_{2k} = 2 m_{(k, k)}$ in `TauCeti.SymmetricFunction R`. -/
theorem of_stablePsum_sq_sub_two_mul_eq_two_mul_stableMsymm_doublePart (R : Type*) [CommRing R]
    {k : ℕ} (hk : 0 < k) :
    (DirectSum.of _ k (TauCeti.stablePsum R hk.ne') : TauCeti.SymmetricFunction R) ^ 2 -
      DirectSum.of _ (2 * k) (TauCeti.stablePsum R (by omega : 2 * k ≠ 0)) =
      2 * DirectSum.of _ (2 * k) (TauCeti.stableMsymm R (doublePart k hk)) := by
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  simp only [map_sub, map_pow, map_mul, map_ofNat, TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stablePsum, TauCeti.coe_stableSymmetricProj_stableMsymm]
  exact psum_sq_sub_psum_two_mul_eq_two_mul_msymm_doublePart R hk

/-- Elementary-symmetric specialization $m_{(1, 1)} = e_2$ in degree $2$. -/
theorem stableMsymm_doublePart_one (R : Type*) [CommRing R] :
    TauCeti.stableMsymm R (doublePart 1 Nat.one_pos) = TauCeti.stableEsymm R 2 := by
  refine TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
  rw [TauCeti.coe_stableSymmetricProj_stableMsymm, TauCeti.coe_stableSymmetricProj_stableEsymm,
    doublePart_one_eq_ones, ← TauCeti.schurPoly_ones,
    TauCeti.schurPoly_eq_sum_kostkaNumber_smul_msymm]
  have hne : TauCeti.Nat.Partition.ones 2 ≠ Nat.Partition.indiscrete 2 := by
    intro h
    have hc := congrArg (fun p : (2 : ℕ).Partition ↦ p.parts.card) h
    simp [TauCeti.Nat.Partition.ones_parts] at hc
  rw [Finset.sum_eq_single (TauCeti.Nat.Partition.ones 2)]
  · rw [TauCeti.kostkaNumber_self, Nat.cast_one, one_smul]
  · intro ν _ hν
    rcases partition_two_eq_indiscrete_or_ones ν with rfl | rfl
    · rw [TauCeti.kostkaNumber_eq_zero_of_not_dominates, Nat.cast_zero, zero_smul]
      rw [Nat.Partition.dominates_indiscrete_iff]
      exact hne
    · exact absurd rfl hν
  · intro hmem
    exact absurd (mem_univ _) hmem

/-- Graded elementary-symmetric specialization $m_{(1, 1)} = e_2$ in
`TauCeti.SymmetricFunction R`. -/
theorem of_stableMsymm_doublePart_one (R : Type*) [CommRing R] :
    (DirectSum.of _ 2 (TauCeti.stableMsymm R (doublePart 1 Nat.one_pos)) :
        TauCeti.SymmetricFunction R) =
      DirectSum.of _ 2 (TauCeti.stableEsymm R 2) :=
  congrArg (DirectSum.of _ 2) (stableMsymm_doublePart_one R)

private theorem msymm_doublePart_two_fin_four :
    msymm (Fin 4) ℤ (doublePart 2 Nat.two_pos) =
      esymm (Fin 4) ℤ 2 ^ 2 - 2 * esymm (Fin 4) ℤ 3 * esymm (Fin 4) ℤ 1 +
        2 * esymm (Fin 4) ℤ 4 := by
  have he := TauCeti.esymm_fin_four (R := ℤ)
  have h2 := psum_sq_sub_psum_two_mul_eq_two_mul_msymm_doublePart (σ := Fin 4) ℤ Nat.two_pos
  have hp2 : psum (Fin 4) ℤ 2 = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 := by
    simp [psum, Fin.sum_univ_four, add_assoc]
  have hp4 : psum (Fin 4) ℤ (2 * 2) = X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 + X 3 ^ 4 := by
    simp [psum, Fin.sum_univ_four, add_assoc]
  have hmul : 2 * msymm (Fin 4) ℤ (doublePart 2 Nat.two_pos) =
      2 * (esymm (Fin 4) ℤ 2 ^ 2 - 2 * esymm (Fin 4) ℤ 3 * esymm (Fin 4) ℤ 1 +
        2 * esymm (Fin 4) ℤ 4) := by
    rw [← h2, hp2, hp4, he.1, he.2.1, he.2.2.1, he.2.2.2]
    ring
  ext u
  have hu := congrArg (fun f : MvPolynomial (Fin 4) ℤ ↦ f.coeff u) hmul
  change (C (2 : ℤ) * _).coeff u = (C (2 : ℤ) * _).coeff u at hu
  rw [coeff_C_mul, coeff_C_mul] at hu
  omega

private theorem map_intCast_msymm {σ : Type*} [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]
    {m : ℕ} (τ : m.Partition) :
    MvPolynomial.map (Int.castRingHom R) (msymm σ ℤ τ) = msymm σ R τ := by
  ext u
  rw [coeff_map]
  by_cases hu : u.degree = m
  · rw [TauCeti.coeff_msymm ℤ τ hu, TauCeti.coeff_msymm R τ hu]
    split_ifs <;> simp
  · rw [TauCeti.coeff_msymm_eq_zero_of_degree_ne ℤ τ hu,
      TauCeti.coeff_msymm_eq_zero_of_degree_ne R τ hu, map_zero]

/-- Elementary-symmetric expansion $m_{(2, 2)} = e_2^2 - 2 e_3 e_1 + 2 e_4$ in
`TauCeti.SymmetricFunction R`. -/
theorem of_stableMsymm_doublePart_two (R : Type*) [CommRing R] :
    (DirectSum.of _ 4 (TauCeti.stableMsymm R (doublePart 2 Nat.two_pos)) :
        TauCeti.SymmetricFunction R) =
      DirectSum.of _ 2 (TauCeti.stableEsymm R 2) ^ 2 -
        2 * DirectSum.of _ 3 (TauCeti.stableEsymm R 3) *
          DirectSum.of _ 1 (TauCeti.stableEsymm R 1) +
        2 * DirectSum.of _ 4 (TauCeti.stableEsymm R 4) := by
  have hint : (DirectSum.of _ 4 (TauCeti.stableMsymm ℤ (doublePart 2 Nat.two_pos)) :
      TauCeti.SymmetricFunction ℤ) =
        DirectSum.of _ 2 (TauCeti.stableEsymm ℤ 2) ^ 2 -
          2 * DirectSum.of _ 3 (TauCeti.stableEsymm ℤ 3) *
            DirectSum.of _ 1 (TauCeti.stableEsymm ℤ 1) +
          2 * DirectSum.of _ 4 (TauCeti.stableEsymm ℤ 4) := by
    let g : TauCeti.stableSymmetricSubmodule ℤ 4 :=
      TauCeti.stableSymmetricMul ℤ 2 2 (TauCeti.stableEsymm ℤ 2) (TauCeti.stableEsymm ℤ 2) -
        (2 : ℤ) • TauCeti.stableSymmetricMul ℤ 3 1
          (TauCeti.stableEsymm ℤ 3) (TauCeti.stableEsymm ℤ 1) +
        (2 : ℤ) • TauCeti.stableEsymm ℤ 4
    have hg_eq : (DirectSum.of _ 4 g : TauCeti.SymmetricFunction ℤ) =
        DirectSum.of _ 2 (TauCeti.stableEsymm ℤ 2) ^ 2 -
          2 * DirectSum.of _ 3 (TauCeti.stableEsymm ℤ 3) *
            DirectSum.of _ 1 (TauCeti.stableEsymm ℤ 1) +
          2 * DirectSum.of _ 4 (TauCeti.stableEsymm ℤ 4) := by
      refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
      rw [TauCeti.SymmetricFunction.specialization_of]
      simp only [g, map_add, map_sub, map_smul, map_mul, map_pow, map_ofNat, Submodule.coe_add,
        Submodule.coe_sub, Submodule.coe_smul, TauCeti.SymmetricFunction.specialization_of]
      rw [TauCeti.coe_stableSymmetricProj_stableSymmetricMul (n := 2) (m := 2) d,
        TauCeti.coe_stableSymmetricProj_stableSymmetricMul (n := 3) (m := 1) d]
      simp only [TauCeti.coe_stableSymmetricProj_stableEsymm, Algebra.smul_def, map_ofNat]
      ring
    rw [← hg_eq]
    congr 1
    refine TauCeti.stableSymmetricProj_injective (le_rfl : 4 ≤ 4) (Subtype.ext ?_)
    rw [TauCeti.coe_stableSymmetricProj_stableMsymm, ← TauCeti.SymmetricFunction.specialization_of,
      hg_eq]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat,
      TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableEsymm]
    exact msymm_doublePart_two_fin_four
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  have hd_int := congrArg (MvPolynomial.map (Int.castRingHom R) ∘
    TauCeti.SymmetricFunction.specialization ℤ d) hint
  simp only [Function.comp_apply, map_add, map_sub, map_mul, map_pow, map_ofNat,
    TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableMsymm,
    TauCeti.coe_stableSymmetricProj_stableEsymm, map_esymm, map_intCast_msymm] at hd_int ⊢
  exact hd_int

/-! ### 3. Monomial exponent bound and first-part support of $\prod_i m_{(L_i, L_i)}$ -/

/-- Every monomial appearing with nonzero coefficient in $m_{(k, k)}$ has individual variable
exponents bounded by $k$. -/
theorem le_of_coeff_msymm_doublePart_ne_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    {R : Type*} [CommSemiring R] {k : ℕ} (hk : 0 < k) {d : σ →₀ ℕ}
    (hd : (msymm σ R (doublePart k hk)).coeff d ≠ 0) (a : σ) : d a ≤ k := by
  have hdeg : d.degree = 2 * k := by
    by_contra hne
    exact hd (TauCeti.coeff_msymm_eq_zero_of_degree_ne R (doublePart k hk) hne)
  have hw : TauCeti.weightPartition d hdeg = doublePart k hk := by
    rw [TauCeti.coeff_msymm R (doublePart k hk) hdeg] at hd
    by_contra hne
    rw [ite_eq_right hne] at hd
    exact hd rfl
  obtain ⟨i, j, hij, rfl⟩ := (weightPartition_eq_doublePart_iff hk hdeg).mp hw
  rw [Finsupp.add_apply]
  by_cases hai : a = i
  · subst hai
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij, add_zero]
  · by_cases haj : a = j
    · subst haj
      rw [Finsupp.single_eq_of_ne (Ne.symm hij), Finsupp.single_eq_same, zero_add]
    · rw [Finsupp.single_eq_of_ne hai, Finsupp.single_eq_of_ne haj, add_zero]
      exact Nat.zero_le k

/-- Individual variable exponent bounds add under multiplication in `MvPolynomial σ R`. -/
theorem le_add_of_coeff_mul_ne_zero {σ : Type*} {R : Type*} [CommSemiring R]
    {f g : MvPolynomial σ R} {B₁ B₂ : ℕ}
    (hf : ∀ d, f.coeff d ≠ 0 → ∀ a : σ, d a ≤ B₁)
    (hg : ∀ d, g.coeff d ≠ 0 → ∀ a : σ, d a ≤ B₂)
    {d : σ →₀ ℕ} (hfg : (f * g).coeff d ≠ 0) (a : σ) : d a ≤ B₁ + B₂ := by
  classical
  rw [coeff_mul] at hfg
  obtain ⟨⟨u, v⟩, huv_mem, huv_ne⟩ := exists_ne_zero_of_sum_ne_zero hfg
  have huv_eq : u + v = d := mem_antidiagonal.mp huv_mem
  have hu : f.coeff u ≠ 0 := left_ne_zero_of_mul huv_ne
  have hv : g.coeff v ≠ 0 := right_ne_zero_of_mul huv_ne
  rw [← huv_eq, Finsupp.add_apply]
  exact Nat.add_le_add (hf u hu a) (hg v hv a)

private theorem le_sum_of_coeff_prod_ne_zero {ι σ : Type*} {R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (B : ι → ℕ)
    (hB : ∀ i ∈ s, ∀ d, (f i).coeff d ≠ 0 → ∀ a : σ, d a ≤ B i) :
    ∀ d, (∏ i ∈ s, f i).coeff d ≠ 0 → ∀ a : σ, d a ≤ ∑ i ∈ s, B i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d hd a
    rw [prod_empty, coeff_one] at hd
    by_cases hd0 : 0 = d
    · subst hd0
      simp
    · rw [ite_eq_right hd0] at hd
      exact absurd rfl hd
  | insert i s his ih =>
    intro d hd a
    rw [prod_insert his] at hd
    rw [sum_insert his]
    exact le_add_of_coeff_mul_ne_zero (hB i (mem_insert_self i s))
      (ih fun j hj ↦ hB j (mem_insert_of_mem hj)) hd a

private theorem rowLen_zero_le_size {m : ℕ} (τ : m.Partition) :
    (YoungDiagram.ofPartition τ).rowLen 0 ≤ m := by
  have hsum := Nat.Partition.sum_sort_parts τ
  rw [YoungDiagram.rowLen_ofPartition]
  cases hs : τ.parts.sort (· ≥ ·) with
  | nil => simp
  | cons a l =>
    rw [hs, List.sum_cons] at hsum
    change a ≤ m
    omega

/-- Vanishing of the monomial coordinate of $\prod_{i=1}^r m_{(L_i, L_i)}$ at any partition
$\tau \vdash 2n$ whose first part $\tau_1$ exceeds $n = \sum_i L_i$. -/
theorem stableMsymmBasis_repr_prod_doublePart_eq_zero_of_lt (R : Type*) [CommRing R]
    {r n : ℕ} (L : Fin r → ℕ) (hpos : ∀ i, 0 < L i) (hn : ∑ i, L i = n)
    (τ : (2 * n).Partition) (hτ : n < (YoungDiagram.ofPartition τ).rowLen 0) :
    (TauCeti.stableMsymmBasis R (2 * n)).repr
      (((∏ i : Fin r,
          (DirectSum.of _ (2 * L i) (TauCeti.stableMsymm R (doublePart (L i) (hpos i))) :
            TauCeti.SymmetricFunction R)) (2 * n))) τ = 0 := by
  rw [TauCeti.stableMsymmBasis_repr_apply (le_rfl : 2 * n ≤ 2 * n),
    TauCeti.msymmBasis_repr_apply, TauCeti.partitionEquivSchurIndex_apply,
    ← TauCeti.SymmetricFunction.homogeneousComponent_specialization, map_prod]
  simp only [TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stableMsymm]
  have hhom : (∏ i : Fin r, msymm (Fin (2 * n)) R (doublePart (L i) (hpos i))).IsHomogeneous
      (2 * n) := by
    have hp := IsHomogeneous.prod univ
      (fun i : Fin r ↦ msymm (Fin (2 * n)) R (doublePart (L i) (hpos i)))
      (fun i : Fin r ↦ 2 * L i)
      (fun i _ ↦ TauCeti.isHomogeneous_msymm R (doublePart (L i) (hpos i)))
    rwa [← mul_sum, hn] at hp
  rw [homogeneousComponent_of_mem hhom, ite_eq_left rfl]
  have hrow_le := rowLen_zero_le_size τ
  have hn_pos : 0 < 2 * n := by omega
  let a₀ : Fin (2 * n) := (Fintype.equivFin (Fin (2 * n))).symm ⟨0, by simp [hn_pos]⟩
  have hpw : TauCeti.partWeight (Fin (2 * n)) τ a₀ = (YoungDiagram.ofPartition τ).rowLen 0 := by
    rw [TauCeti.partWeight_apply, Equiv.apply_symm_apply]
  by_contra hne
  have hbound := le_sum_of_coeff_prod_ne_zero univ
    (fun i : Fin r ↦ msymm (Fin (2 * n)) R (doublePart (L i) (hpos i))) L
    (fun i _ _ hd ↦ le_of_coeff_msymm_doublePart_ne_zero (hpos i) hd)
    (TauCeti.partWeight (Fin (2 * n)) τ) hne a₀
  rw [hn, hpw] at hbound
  omega

/-! ### 4. Inverse Kostka numbers $K^{-1}(\tau, \mu)$ and Schur pairing vanishing -/

/-- Inverse Kostka number $K^{-1}(\tau, \mu) \in \mathbb{Z}$, defined as the coordinate of the
monomial symmetric function $m_\tau$ at the Schur function $s_\mu$ in $\Lambda_{\mathbb{Z}}^m$. -/
noncomputable def invKostkaNumber {m : ℕ} (τ μ : m.Partition) : ℤ :=
  (TauCeti.stableSchurBasis ℤ m).repr (TauCeti.stableMsymm ℤ τ) μ

/-- Definitional expansion of `invKostkaNumber`. -/
theorem invKostkaNumber_def {m : ℕ} (τ μ : m.Partition) :
    invKostkaNumber τ μ = (TauCeti.stableSchurBasis ℤ m).repr (TauCeti.stableMsymm ℤ τ) μ :=
  (rfl)

/-- Expansion of the monomial symmetric function $m_\tau$ in the Schur basis over any commutative
ring $R$: $m_\tau = \sum_{\mu \vdash m} K^{-1}(\tau, \mu) s_\mu$. -/
theorem stableMsymm_eq_sum_invKostkaNumber_smul_stableSchur (R : Type*) [CommRing R] {m : ℕ}
    (τ : m.Partition) :
    TauCeti.stableMsymm R τ =
      ∑ μ : m.Partition, (invKostkaNumber τ μ : R) • TauCeti.stableSchur R μ := by
  have hint := ((TauCeti.stableSchurBasis ℤ m).sum_repr (TauCeti.stableMsymm ℤ τ)).symm
  refine TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
  have hd := congrArg (fun f : TauCeti.stableSymmetricSubmodule ℤ m ↦
    MvPolynomial.map (Int.castRingHom R)
      (TauCeti.stableSymmetricProj ℤ m d f : MvPolynomial (Fin d) ℤ)) hint
  rw [TauCeti.coe_stableSymmetricProj_stableMsymm, map_intCast_msymm, map_sum,
    Submodule.coe_sum, map_sum] at hd
  rw [TauCeti.coe_stableSymmetricProj_stableMsymm, hd, map_sum, Submodule.coe_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [← invKostkaNumber_def τ μ, map_zsmul, SetLike.val_smul, TauCeti.stableSchurBasis_apply,
    TauCeti.coe_stableSymmetricProj_stableSchur, map_zsmul, TauCeti.map_schurPoly, map_smul,
    Submodule.coe_smul, TauCeti.coe_stableSymmetricProj_stableSchur, Int.cast_smul_eq_zsmul]

/-- Schur coordinate of $m_\tau$ over any commutative ring $R$ equals $K^{-1}(\tau, \mu)$. -/
theorem stableSchurBasis_repr_stableMsymm (R : Type*) [CommRing R] {m : ℕ} (τ μ : m.Partition) :
    (TauCeti.stableSchurBasis R m).repr (TauCeti.stableMsymm R τ) μ =
      (invKostkaNumber τ μ : R) := by
  rw [stableMsymm_eq_sum_invKostkaNumber_smul_stableSchur R τ, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, ← TauCeti.stableSchurBasis_apply, Module.Basis.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, sum_ite_eq', mem_univ,
    ↓reduceIte]

/-- Hall inner product $\langle m_\tau, s_\mu \rangle_m = K^{-1}(\tau, \mu)$. -/
theorem stableHallInner_stableMsymm_stableSchur (R : Type*) [CommRing R] {m : ℕ}
    (τ μ : m.Partition) :
    TauCeti.stableHallInner R m (TauCeti.stableMsymm R τ) (TauCeti.stableSchur R μ) =
      (invKostkaNumber τ μ : R) := by
  rw [TauCeti.stableHallInner_stableSchur_right, stableSchurBasis_repr_stableMsymm]

/-- Left orthogonality relation $\sum_{\tau \vdash m} K_{\lambda, \tau} K^{-1}(\tau, \mu) =
\delta_{\lambda, \mu}$. -/
theorem sum_kostkaNumber_mul_invKostkaNumber {m : ℕ} (lam μ : m.Partition) :
    (∑ τ : m.Partition, (TauCeti.kostkaNumber lam τ : ℤ) * invKostkaNumber τ μ) =
      if lam = μ then 1 else 0 := by
  have h := congrArg (fun f ↦ (TauCeti.stableSchurBasis ℤ m).repr f μ)
    (TauCeti.stableSchur_eq_sum_kostkaNumber_smul_stableMsymm (R := ℤ) lam)
  rw [← TauCeti.stableSchurBasis_apply, Module.Basis.repr_self, Finsupp.single_apply,
    map_sum, Finsupp.finsetSum_apply] at h
  simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, stableSchurBasis_repr_stableMsymm,
    Int.cast_id] using h.symm

/-- Right orthogonality relation $\sum_{\mu \vdash m} K^{-1}(\tau, \mu) K_{\mu, \nu} =
\delta_{\tau, \nu}$. -/
theorem sum_invKostkaNumber_mul_kostkaNumber {m : ℕ} (τ ν : m.Partition) :
    (∑ μ : m.Partition, invKostkaNumber τ μ * (TauCeti.kostkaNumber μ ν : ℤ)) =
      if τ = ν then 1 else 0 := by
  have h := congrArg (fun f ↦ (TauCeti.stableMsymmBasis ℤ m).repr f ν)
    (stableMsymm_eq_sum_invKostkaNumber_smul_stableSchur ℤ τ)
  rw [TauCeti.stableMsymmBasis_repr_stableMsymm, Finsupp.single_apply, map_sum,
    Finsupp.finsetSum_apply] at h
  simpa only [Int.cast_id, map_smul, Finsupp.smul_apply, smul_eq_mul,
    TauCeti.stableMsymmBasis_repr_stableSchur] using h.symm

/-- Dominance triangularity of inverse Kostka numbers: $K^{-1}(\tau, \mu) = 0$ unless
$\tau \unrhd \mu$. -/
theorem invKostkaNumber_eq_zero_of_not_dominates {m : ℕ} {τ μ : m.Partition}
    (h : ¬ τ.Dominates μ) : invKostkaNumber τ μ = 0 := by
  open scoped TauCeti.DominanceOrder in
  refine WellFounded.induction wellFounded_lt
    (C := fun τ ↦ ¬ τ.Dominates μ → invKostkaNumber τ μ = 0) τ (fun τ ih hτ ↦ ?_) h
  have horth := sum_kostkaNumber_mul_invKostkaNumber τ μ
  have hne : τ ≠ μ := fun heq ↦ hτ (heq ▸ Nat.Partition.dominates_refl τ)
  rw [ite_eq_right hne, ← add_sum_erase _ _ (mem_univ τ), TauCeti.kostkaNumber_self,
    Nat.cast_one, one_mul] at horth
  have hrest : ∑ ν ∈ univ.erase τ, (TauCeti.kostkaNumber τ ν : ℤ) * invKostkaNumber ν μ = 0 := by
    refine sum_eq_zero fun ν hν ↦ ?_
    have hν_ne : ν ≠ τ := (mem_erase.mp hν).1
    by_cases hdom : τ.Dominates ν
    · have hlt : ν < τ := TauCeti.DominanceOrder.partition_lt_iff.mpr ⟨hdom, hν_ne⟩
      have hnot : ¬ ν.Dominates μ := fun hνμ ↦ hτ (hdom.trans hνμ)
      rw [ih ν hlt hnot, mul_zero]
    · rw [TauCeti.kostkaNumber_eq_zero_of_not_dominates hdom, Nat.cast_zero, zero_mul]
  rw [hrest, add_zero] at horth
  exact horth

/-- Diagonal unitriangularity of inverse Kostka numbers: $K^{-1}(\tau, \tau) = 1$. -/
@[simp, grind =]
theorem invKostkaNumber_self {m : ℕ} (τ : m.Partition) : invKostkaNumber τ τ = 1 := by
  have horth := sum_kostkaNumber_mul_invKostkaNumber τ τ
  rw [ite_eq_left rfl, ← add_sum_erase _ _ (mem_univ τ), TauCeti.kostkaNumber_self,
    Nat.cast_one, one_mul] at horth
  have hrest : ∑ ν ∈ univ.erase τ, (TauCeti.kostkaNumber τ ν : ℤ) * invKostkaNumber ν τ = 0 := by
    refine sum_eq_zero fun ν hν ↦ ?_
    have hν_ne : ν ≠ τ := (mem_erase.mp hν).1
    by_cases hdom : τ.Dominates ν
    · have hnot : ¬ ν.Dominates τ := fun hντ ↦ hν_ne (hντ.antisymm hdom)
      rw [invKostkaNumber_eq_zero_of_not_dominates hnot, mul_zero]
    · rw [TauCeti.kostkaNumber_eq_zero_of_not_dominates hdom, Nat.cast_zero, zero_mul]
  rw [hrest, add_zero] at horth
  exact horth

/-- First-row vanishing criterion for inverse Kostka numbers: if $\tau_1 < \mu_1$, then
$K^{-1}(\tau, \mu) = 0$. -/
theorem invKostkaNumber_eq_zero_of_rowLen_lt {m : ℕ} {τ μ : m.Partition}
    (h : (YoungDiagram.ofPartition τ).rowLen 0 < (YoungDiagram.ofPartition μ).rowLen 0) :
    invKostkaNumber τ μ = 0 := by
  refine invKostkaNumber_eq_zero_of_not_dominates fun hdom ↦ ?_
  have h1 := Nat.Partition.dominates_iff.mp hdom 1
  have htake : ∀ ξ : m.Partition,
      ((ξ.parts.sort (· ≥ ·)).take 1).sum = (YoungDiagram.ofPartition ξ).rowLen 0 := by
    intro ξ
    rw [YoungDiagram.rowLen_ofPartition]
    cases ξ.parts.sort (· ≥ ·) <;> simp
  rw [htake μ, htake τ] at h1
  omega

/-- Hall inner product vanishing for products of two-copy monomial symmetric functions:
if $\mu \vdash 2n$ satisfies $\mu_1 > n = \sum_{i=1}^r L_i$, then
$\langle \prod_{i=1}^r m_{(L_i, L_i)}, s_\mu \rangle_{2n} = 0$. -/
theorem stableHallInner_prod_doublePart_stableSchur_eq_zero_of_lt (R : Type*) [CommRing R]
    {r n : ℕ} (L : Fin r → ℕ) (hpos : ∀ i, 0 < L i) (hn : ∑ i, L i = n)
    (μ : (2 * n).Partition) (hμ : n < (YoungDiagram.ofPartition μ).rowLen 0) :
    TauCeti.stableHallInner R (2 * n)
      (((∏ i : Fin r,
          (DirectSum.of _ (2 * L i) (TauCeti.stableMsymm R (doublePart (L i) (hpos i))) :
            TauCeti.SymmetricFunction R)) (2 * n)))
      (TauCeti.stableSchur R μ) = 0 := by
  let P : TauCeti.stableSymmetricSubmodule R (2 * n) :=
    (∏ i : Fin r,
      (DirectSum.of _ (2 * L i) (TauCeti.stableMsymm R (doublePart (L i) (hpos i))) :
        TauCeti.SymmetricFunction R)) (2 * n)
  change TauCeti.stableHallInner R (2 * n) P (TauCeti.stableSchur R μ) = 0
  rw [← (TauCeti.stableMsymmBasis R (2 * n)).sum_repr P, map_sum, LinearMap.sum_apply]
  refine sum_eq_zero fun τ _ ↦ ?_
  rw [TauCeti.stableMsymmBasis_apply, map_smul, LinearMap.smul_apply,
    stableHallInner_stableMsymm_stableSchur, smul_eq_mul]
  rcases lt_or_ge n ((YoungDiagram.ofPartition τ).rowLen 0) with hτ | hτ
  · rw [stableMsymmBasis_repr_prod_doublePart_eq_zero_of_lt R L hpos hn τ hτ, zero_mul]
  · rw [invKostkaNumber_eq_zero_of_rowLen_lt (lt_of_le_of_lt hτ hμ), Int.cast_zero, mul_zero]

/-- Concrete non-vacuity witness for `invKostkaNumber` at $m = 2$:
$K^{-1}((2), (1, 1)) = -1$ and $K^{-1}((1, 1), (2)) = 0$. -/
theorem invKostkaNumber_two_witness :
    invKostkaNumber (Nat.Partition.indiscrete 2) (TauCeti.Nat.Partition.ones 2) = -1 ∧
      invKostkaNumber (TauCeti.Nat.Partition.ones 2) (Nat.Partition.indiscrete 2) = 0 := by
  have hne : TauCeti.Nat.Partition.ones 2 ≠ Nat.Partition.indiscrete 2 := by
    intro h
    have hc := congrArg (fun p : (2 : ℕ).Partition ↦ p.parts.card) h
    simp [TauCeti.Nat.Partition.ones_parts] at hc
  have hzero : invKostkaNumber (TauCeti.Nat.Partition.ones 2) (Nat.Partition.indiscrete 2) = 0 := by
    refine invKostkaNumber_eq_zero_of_not_dominates ?_
    rw [Nat.Partition.dominates_indiscrete_iff]
    exact hne
  refine ⟨?_, hzero⟩
  have horth := sum_kostkaNumber_mul_invKostkaNumber (Nat.Partition.indiscrete 2)
    (TauCeti.Nat.Partition.ones 2)
  have huniv : (univ : Finset (2 : ℕ).Partition) =
      {Nat.Partition.indiscrete 2, TauCeti.Nat.Partition.ones 2} := by
    ext ν
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact partition_two_eq_indiscrete_or_ones ν
  rw [ite_eq_right hne.symm, huniv, sum_pair hne.symm, invKostkaNumber_self, mul_one,
    TauCeti.kostkaNumber_self, Nat.cast_one, one_mul] at horth
  have hk21 : (TauCeti.kostkaNumber (Nat.Partition.indiscrete 2)
      (TauCeti.Nat.Partition.ones 2) : ℤ) = 1 := by
    have hhsymm_sum : hsymm (Fin 2) ℤ 2 = ∑ ν : (2 : ℕ).Partition, msymm (Fin 2) ℤ ν := by
      rw [hsymm]
      simpa only [msymm] using
        (Fintype.sum_fiberwise (fun a : Sym (Fin 2) 2 ↦ Nat.Partition.ofSym a)
          fun a ↦ (a.1.map (X : Fin 2 → MvPolynomial (Fin 2) ℤ)).prod).symm
    have hdiff : (TauCeti.kostkaNumber (Nat.Partition.indiscrete 2)
          (TauCeti.Nat.Partition.ones 2) : ℤ) •
        msymm (Fin 2) ℤ (TauCeti.Nat.Partition.ones 2) =
      msymm (Fin 2) ℤ (TauCeti.Nat.Partition.ones 2) := by
      have hexp := TauCeti.schurPoly_eq_sum_kostkaNumber_smul_msymm (σ := Fin 2) ℤ
        (Nat.Partition.indiscrete 2)
      rw [TauCeti.schurPoly_indiscrete, hhsymm_sum, huniv, sum_pair hne.symm, sum_pair hne.symm,
        TauCeti.kostkaNumber_self, Nat.cast_one, one_smul] at hexp
      exact add_left_cancel hexp.symm
    have hm11 : eval (fun _ : Fin 2 ↦ (1 : ℤ))
        (msymm (Fin 2) ℤ (TauCeti.Nat.Partition.ones 2)) = 1 := by
      rw [← doublePart_one_eq_ones]
      have hid := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℤ)))
        (psum_sq_sub_psum_two_mul_eq_two_mul_msymm_doublePart (σ := Fin 2) ℤ Nat.one_pos)
      simp [psum, Fin.sum_univ_two] at hid
      omega
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℤ))) hdiff
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, hm11, nsmul_eq_mul, mul_one] at hev
    exact hev
  rw [hk21] at horth
  omega

end Papers.arxiv_2410_04644
