module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "An explicit formula for
   zonal polynomials", arXiv:2410.13558, https://arxiv.org/abs/2410.13558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13558/README.md.
-/

public import Papers.arxiv_2410_13558.RadialLaplaceBeltramiCore
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

/-!
# Partition Invariants and Dominance Bounds for Zonal Polynomials

Partition quadratic and weighted invariants `A_κ = ∑ κᵢ²` and `B_κ = ∑ i κᵢ`, strict positivity
of the Laplace–Beltrami eigenvalue gap `A_κ - A_μ + B_μ - B_κ` under dominance, partition-length
monotonicity under dominance, and the upper-triangular transition coefficients
`laplaceBeltramiUpperCoeff` used in James's recursion (Section 5, Theorem 5.1, line 600 of
`arXiv:2410.13558`).

## Main declarations

* `Papers.arxiv_2410_13558.partQuadSum`, `Papers.arxiv_2410_13558.partWeightedSum`,
  `Papers.arxiv_2410_13558.partQuadSum_eq_sum_padParts`,
  `Papers.arxiv_2410_13558.partWeightedSum_eq_sum_padParts`,
  `Papers.arxiv_2410_13558.laplaceBeltramiRadialEigenvalue_sub_eq`: exact identities for `A_κ`,
  `B_κ`, and `λ_κ - λ_μ` requiring only `κ.parts.card ≤ n` and `μ.parts.card ≤ n`.
* `Papers.arxiv_2410_13558.partQuadSum_sub_add_partWeightedSum_sub_pos`: strict positivity of
  `A_κ - A_μ + B_μ - B_κ` whenever `κ.StrictlyDominates μ`.
* `Papers.arxiv_2410_13558.card_parts_le_of_dominates` and
  `Papers.arxiv_2410_13558.msymm_eq_zero_of_lt_card_parts`: dominance increases partition length,
  so `MvPolynomial.msymm (Fin n) ℝ μ = 0` when `n < μ.parts.card`.
* `Papers.arxiv_2410_13558.laplaceBeltramiUpperCoeff`,
  `Papers.arxiv_2410_13558.dominates_bottomPartition`, `Papers.arxiv_2410_13558.domDist`.

## Source correspondence

* `inventiones.tex` Section 5 (Theorem 5.1, lines 597–605).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_13558

open Finset MvPolynomial

section PartitionInvariants

/-- Quadratic part sum `A_κ = ∑ κ_i²` of a partition `κ`. -/
def partQuadSum {f : ℕ} (κ : f.Partition) : ℕ :=
  (κ.parts.map (fun x ↦ x ^ 2)).sum

theorem partQuadSum_def {f : ℕ} (κ : f.Partition) :
    partQuadSum κ = (κ.parts.map (fun x ↦ x ^ 2)).sum := by rfl

/-- 1-indexed weighted part sum `B_κ = ∑_{i=1}^{ℓ(κ)} i κ_i` of a partition `κ`. -/
def partWeightedSum {f : ℕ} (κ : f.Partition) : ℕ :=
  ∑ i ∈ Finset.range (κ.parts.sort (· ≥ ·)).length, (i + 1) * (κ.parts.sort (· ≥ ·)).getD i 0

theorem partWeightedSum_def {f : ℕ} (κ : f.Partition) :
    partWeightedSum κ =
      ∑ i ∈ Finset.range (κ.parts.sort (· ≥ ·)).length,
        (i + 1) * (κ.parts.sort (· ≥ ·)).getD i 0 := by rfl

private def padPartAt {f : ℕ} (ξ : f.Partition) (i : ℕ) : ℕ :=
  (ξ.parts.sort (· ≥ ·)).getD i 0

private lemma padParts_eq_padPartAt (n : ℕ) {f : ℕ} (ξ : f.Partition) (i : Fin n) :
    padParts n ξ i = padPartAt ξ i.1 :=
  padParts_apply n ξ i

/-- `partQuadSum κ` equals `∑ i : Fin n, (padParts n κ i)^2` whenever `κ` has at most `n` parts. -/
theorem partQuadSum_eq_sum_padParts {n f : ℕ} (κ : f.Partition) (hκ : κ.parts.card ≤ n) :
    (partQuadSum κ : ℝ) = ∑ i : Fin n, (padParts n κ i : ℝ) ^ 2 := by
  have hlen : (κ.parts.sort (· ≥ ·)).length ≤ n := by rw [Multiset.length_sort]; exact hκ
  have hsort : (∑ k ∈ Finset.range (κ.parts.sort (· ≥ ·)).length,
      ((κ.parts.sort (· ≥ ·)).getD k 0 : ℝ) ^ 2) = (partQuadSum κ : ℝ) := by
    have h1 : ∀ (L : List ℕ), ∑ k ∈ Finset.range L.length, (L.getD k 0 : ℝ) ^ 2 =
        (((L.map (fun x : ℕ ↦ x ^ 2)).sum : ℕ) : ℝ) := fun L ↦ by
      induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero]
        simp only [List.getD_cons_succ, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_pow]
        rw [ih]; ring
    have hcoe : ((κ.parts.sort (· ≥ ·)).map (fun x : ℕ ↦ x ^ 2)).sum = partQuadSum κ := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]; rfl
    rw [h1, hcoe]
  simp_rw [padParts_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((κ.parts.sort (· ≥ ·)).getD k 0 : ℝ) ^ 2) n,
    ← Finset.sum_range_add_sum_Ico (fun k : ℕ ↦ ((κ.parts.sort (· ≥ ·)).getD k 0 : ℝ) ^ 2) hlen,
    Finset.sum_eq_zero (s := Finset.Ico (κ.parts.sort (· ≥ ·)).length n) (fun k hk ↦ by
      rw [List.getD_eq_default _ _ (Finset.mem_Ico.mp hk).1]; simp), add_zero, hsort]

/-- `partWeightedSum κ` equals `∑ i : Fin n, (i + 1) * padParts n κ i` whenever `κ` has at most
`n` parts. -/
theorem partWeightedSum_eq_sum_padParts {n f : ℕ} (κ : f.Partition) (hκ : κ.parts.card ≤ n) :
    (partWeightedSum κ : ℝ) = ∑ i : Fin n, ((i.1 : ℝ) + 1) * (padParts n κ i : ℝ) := by
  have hlen : (κ.parts.sort (· ≥ ·)).length ≤ n := by rw [Multiset.length_sort]; exact hκ
  dsimp only [partWeightedSum]
  simp_rw [padParts_apply]
  rw [Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ ((k : ℝ) + 1) * ((κ.parts.sort (· ≥ ·)).getD k 0 : ℝ)) n,
    ← Finset.sum_range_add_sum_Ico
      (fun k : ℕ ↦ ((k : ℝ) + 1) * ((κ.parts.sort (· ≥ ·)).getD k 0 : ℝ)) hlen,
    Finset.sum_eq_zero (s := Finset.Ico (κ.parts.sort (· ≥ ·)).length n) (fun k hk ↦ by
      rw [List.getD_eq_default _ _ (Finset.mem_Ico.mp hk).1]; simp), add_zero]
  push_cast; rfl

/-- Exact identity expressing the radial Laplace–Beltrami eigenvalue difference `λ_κ - λ_μ` as
`A_κ - A_μ + B_μ - B_κ` whenever both partitions have at most `n` parts. -/
theorem laplaceBeltramiRadialEigenvalue_sub_eq {n f : ℕ} (κ μ : f.Partition)
    (hκ : κ.parts.card ≤ n) (hμ : μ.parts.card ≤ n) :
    laplaceBeltramiRadialEigenvalue n (padParts n κ) -
      laplaceBeltramiRadialEigenvalue n (padParts n μ) =
    (partQuadSum κ : ℝ) - (partQuadSum μ : ℝ) +
      (partWeightedSum μ : ℝ) - (partWeightedSum κ : ℝ) := by
  have hsingle : ∀ ξ : f.Partition, ξ.parts.card ≤ n →
      laplaceBeltramiRadialEigenvalue n (padParts n ξ) =
        (partQuadSum ξ : ℝ) - (partWeightedSum ξ : ℝ) + 2 * (f : ℝ) := fun ξ hξ ↦ by
    have hsum_f : (∑ i : Fin n, (padParts n ξ i : ℝ)) = (f : ℝ) := by
      exact_mod_cast sum_padParts_eq n ξ hξ
    rw [laplaceBeltramiRadialEigenvalue_def]
    calc (∑ i : Fin n, (padParts n ξ i : ℝ) * ((padParts n ξ i : ℝ) - (i.1 : ℝ) + 1))
        = ∑ i : Fin n, ((padParts n ξ i : ℝ) ^ 2 -
            ((i.1 : ℝ) + 1) * (padParts n ξ i : ℝ) + 2 * (padParts n ξ i : ℝ)) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin n, (padParts n ξ i : ℝ) ^ 2) -
            (∑ i : Fin n, ((i.1 : ℝ) + 1) * (padParts n ξ i : ℝ)) +
            2 * ∑ i : Fin n, (padParts n ξ i : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = (partQuadSum ξ : ℝ) - (partWeightedSum ξ : ℝ) + 2 * (f : ℝ) := by
          rw [← partQuadSum_eq_sum_padParts ξ hξ, ← partWeightedSum_eq_sum_padParts ξ hξ, hsum_f]
  rw [hsingle κ hκ, hsingle μ hμ]; ring

/-- Prefix sum of zero-padded sorted parts agrees with `List.take`. -/
theorem sum_range_getD_sort_eq_sum_take {f : ℕ} (ξ : f.Partition) (k : ℕ) :
    ∑ i ∈ Finset.range k, (ξ.parts.sort (· ≥ ·)).getD i 0 =
      ((ξ.parts.sort (· ≥ ·)).take k).sum := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases lt_or_ge m (ξ.parts.sort (· ≥ ·)).length with hm | hm
    · rw [List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some, List.sum_append,
        List.sum_singleton, List.getD_eq_getElem _ _ hm]
    · rw [List.take_of_length_le hm, List.take_of_length_le (by omega),
        List.getD_eq_default _ _ hm, add_zero]

/-- Two partitions of `f` with equal zero-padded length-`f` vectors are equal. -/
theorem partition_eq_of_padParts_eq {f : ℕ} {μ ν : f.Partition}
    (h : ∀ i : Fin f, padParts f μ i = padParts f ν i) : μ = ν := by
  simp_rw [padParts_apply] at h
  let L1 := μ.parts.sort (· ≥ ·); let L2 := ν.parts.sort (· ≥ ·)
  have hlen1 : L1.length ≤ f := by rw [Multiset.length_sort]; exact μ.card_parts_le
  have hlen2 : L2.length ≤ f := by rw [Multiset.length_sort]; exact ν.card_parts_le
  refine Nat.Partition.sort_parts_injective (List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_)
  · change L1.length = L2.length
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp := h ⟨L1.length, by omega⟩
      change L1.getD L1.length 0 = L2.getD L1.length 0 at hp
      rw [List.getD_eq_default _ _ le_rfl, List.getD_eq_getElem _ _ hlt] at hp
      have := ν.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlt)); omega
    · have hp := h ⟨L2.length, by omega⟩
      change L1.getD L2.length 0 = L2.getD L2.length 0 at hp
      rw [List.getD_eq_getElem _ _ hgt, List.getD_eq_default _ _ le_rfl] at hp
      have := μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hgt)); omega
  · have hp := h ⟨i, lt_of_lt_of_le hi1 hlen1⟩
    change L1.getD i 0 = L2.getD i 0 at hp
    simpa only [L1, L2, List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] using hp

/-- Dominance is monotone in the number of parts: `κ ⊵ g` implies `κ.parts.card ≤ g.parts.card`. -/
theorem card_parts_le_of_dominates {f : ℕ} {κ g : f.Partition} (hdom : κ.Dominates g) :
    κ.parts.card ≤ g.parts.card := by
  by_contra hlt; push Not at hlt
  have hpref := Nat.Partition.dominates_iff.mp hdom g.parts.card
  have hg_len : (g.parts.sort (· ≥ ·)).length = g.parts.card := Multiset.length_sort _
  have hκ_len : (κ.parts.sort (· ≥ ·)).length = κ.parts.card := Multiset.length_sort _
  rw [List.take_of_length_le hg_len.le, Nat.Partition.sum_sort_parts] at hpref
  have hsplit : ((κ.parts.sort (· ≥ ·)).take g.parts.card).sum +
      ((κ.parts.sort (· ≥ ·)).drop g.parts.card).sum = f := by
    rw [← List.sum_append, List.take_append_drop, Nat.Partition.sum_sort_parts]
  have hdrop_ne : (κ.parts.sort (· ≥ ·)).drop g.parts.card ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [List.length_drop, hκ_len, List.length_nil] at hlen; omega
  obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hdrop_ne
  have hx_mem : x ∈ κ.parts := (Multiset.mem_sort (· ≥ ·)).mp
    (List.mem_of_mem_drop (hxs ▸ List.mem_cons_self))
  have hx_pos : 0 < x := κ.parts_pos hx_mem
  have hdrop_pos : 0 < ((κ.parts.sort (· ≥ ·)).drop g.parts.card).sum := by
    rw [hxs, List.sum_cons]; omega
  omega

/-- A monomial symmetric polynomial in `n` variables indexed by a partition with more than `n`
parts is identically zero. -/
theorem msymm_eq_zero_of_lt_card_parts {n f : ℕ} {μ : f.Partition} (h : n < μ.parts.card) :
    MvPolynomial.msymm (Fin n) ℝ μ = 0 := by
  ext d; rw [AddMonoidAlgebra.coeff_zero]
  by_cases hd : d.degree = f
  · rw [TauCeti.coeff_msymm (σ := Fin n) ℝ μ hd]
    refine ite_eq_right_iff.mpr fun hEq ↦ ?_
    have hle : (TauCeti.weightPartition d hd).parts.card ≤ n := by
      simpa [Fintype.card_fin] using TauCeti.card_parts_weightPartition_le (σ := Fin n) d hd
    rw [hEq] at hle; omega
  · exact TauCeti.coeff_msymm_eq_zero_of_degree_ne (σ := Fin n) ℝ μ hd

/-- Strict dominance yields a strictly smaller prefix sum at some index `k < f`. -/
theorem strictlyDominates_exists_strict_prefix {f : ℕ} {κ μ : f.Partition}
    (hstrict : κ.StrictlyDominates μ) :
    ∃ k < f, ∑ i ∈ Finset.range (k + 1), (μ.parts.sort (· ≥ ·)).getD i 0 <
      ∑ i ∈ Finset.range (k + 1), (κ.parts.sort (· ≥ ·)).getD i 0 := by
  rw [Nat.Partition.strictlyDominates_iff] at hstrict
  by_contra h_all; push Not at h_all; apply hstrict.2
  refine partition_eq_of_padParts_eq fun i ↦ ?_
  have hdom_r : ∀ k, ∑ r ∈ Finset.range k, (μ.parts.sort (· ≥ ·)).getD r 0 ≤
      ∑ r ∈ Finset.range k, (κ.parts.sort (· ≥ ·)).getD r 0 := fun k ↦ by
    rw [sum_range_getD_sort_eq_sum_take μ k, sum_range_getD_sort_eq_sum_take κ k]
    exact (Nat.Partition.dominates_iff.mp hstrict.1) k
  have heq1 := le_antisymm (h_all i.1 i.2) (hdom_r (i.1 + 1))
  have heq0 : ∑ r ∈ Finset.range i.1, (κ.parts.sort (· ≥ ·)).getD r 0 =
      ∑ r ∈ Finset.range i.1, (μ.parts.sort (· ≥ ·)).getD r 0 := by
    cases hi0 : i.1 with
    | zero => simp
    | succ m => exact le_antisymm (h_all m (by omega)) (hdom_r (m + 1))
  rw [Finset.sum_range_succ, Finset.sum_range_succ, heq0] at heq1
  rw [padParts_apply, padParts_apply]; omega

/-- **Strict positivity of the zonal recursion denominator**: whenever `κ` strictly dominates `μ`,
`0 < A_κ - A_μ + B_μ - B_κ`. -/
theorem partQuadSum_sub_add_partWeightedSum_sub_pos {f : ℕ} {κ μ : f.Partition}
    (hstrict : κ.StrictlyDominates μ) :
    0 < (partQuadSum κ : ℝ) - (partQuadSum μ : ℝ) +
      (partWeightedSum μ : ℝ) - (partWeightedSum κ : ℝ) := by
  have hdom := (Nat.Partition.strictlyDominates_iff.mp hstrict).1
  obtain ⟨k₀, hk₀_lt, hk₀_strict⟩ := strictlyDominates_exists_strict_prefix hstrict
  let a : ℕ → ℤ := fun i ↦ (padPartAt κ i : ℤ); let b : ℕ → ℤ := fun i ↦ (padPartAt μ i : ℤ)
  let D : ℕ → ℤ := fun k ↦ ∑ i ∈ Finset.range k, (a i - b i)
  have hD_nonneg : ∀ k : ℕ, 0 ≤ D k := fun k ↦ by
    dsimp only [D, a, b, padPartAt]; rw [Finset.sum_sub_distrib]
    have hle : (∑ i ∈ Finset.range k, ((μ.parts.sort (· ≥ ·)).getD i 0 : ℤ)) ≤
        ∑ i ∈ Finset.range k, ((κ.parts.sort (· ≥ ·)).getD i 0 : ℤ) := by
      exact_mod_cast (by
        rw [sum_range_getD_sort_eq_sum_take μ k, sum_range_getD_sort_eq_sum_take κ k]
        exact (Nat.Partition.dominates_iff.mp hdom) k)
    linarith
  have hD_f : D f = 0 := by
    dsimp only [D, a, b]; rw [Finset.sum_sub_distrib]
    have h1 : (∑ i ∈ Finset.range f, (padPartAt κ i : ℤ)) = f := by
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (padPartAt κ i : ℤ)) f]
      simp_rw [← padParts_eq_padPartAt f κ]
      exact_mod_cast sum_padParts_eq f κ κ.card_parts_le
    have h2 : (∑ i ∈ Finset.range f, (padPartAt μ i : ℤ)) = f := by
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (padPartAt μ i : ℤ)) f]
      simp_rw [← padParts_eq_padPartAt f μ]
      exact_mod_cast sum_padParts_eq f μ μ.card_parts_le
    linarith
  have hD_k₀ : 1 ≤ D (k₀ + 1) := by
    dsimp only [D, a, b, padPartAt]; rw [Finset.sum_sub_distrib]
    have hlt : (∑ i ∈ Finset.range (k₀ + 1), ((μ.parts.sort (· ≥ ·)).getD i 0 : ℤ)) <
        ∑ i ∈ Finset.range (k₀ + 1), ((κ.parts.sort (· ≥ ·)).getD i 0 : ℤ) := by
      exact_mod_cast hk₀_strict
    omega
  have hk₀_ne_pred : k₀ ≠ f - 1 := fun heq ↦ by rw [show k₀ + 1 = f by omega, hD_f] at hD_k₀; omega
  have hf2 : 2 ≤ f := by omega
  let w : ℕ → ℤ := fun i ↦ a i + b i - ((i : ℤ) + 1)
  have hw_step : ∀ i < f - 1, 1 ≤ w i - w (i + 1) := fun i hi ↦ by
    have hle_fin : (⟨i, by omega⟩ : Fin f) ≤ ⟨i + 1, by omega⟩ := Fin.mk_le_mk.mpr (Nat.le_succ i)
    have ha_anti : a (i + 1) ≤ a i := Int.ofNat_le.mpr (by
      simpa only [padParts_eq_padPartAt] using padParts_antitone f κ hle_fin)
    have hb_anti : b (i + 1) ≤ b i := Int.ofNat_le.mpr (by
      simpa only [padParts_eq_padPartAt] using padParts_antitone f μ hle_fin)
    dsimp only [w]; push_cast; linarith
  have habel : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), (D (i + 1) - D i) * w i =
      D (m + 1) * w m - D 0 * w 0 + ∑ i ∈ Finset.range m, D (i + 1) * (w i - w (i + 1)) := by
    intro m; induction m with
    | zero => simp; ring
    | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  have hsum_int : ((partQuadSum κ : ℤ) - (partQuadSum μ : ℤ) +
      (partWeightedSum μ : ℤ) - (partWeightedSum κ : ℤ)) =
      ∑ i ∈ Finset.range (f - 1), D (i + 1) * (w i - w (i + 1)) := by
    have hq : ∀ ξ : f.Partition,
        (partQuadSum ξ : ℤ) = ∑ i ∈ Finset.range f, (padPartAt ξ i : ℤ) ^ 2 := fun ξ ↦ by
      have h' : (partQuadSum ξ : ℝ) = ∑ i ∈ Finset.range f, (padPartAt ξ i : ℝ) ^ 2 := by
        rw [partQuadSum_eq_sum_padParts ξ ξ.card_parts_le]
        simp_rw [padParts_eq_padPartAt]
        exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (padPartAt ξ i : ℝ) ^ 2) f
      exact_mod_cast h'
    have hw : ∀ ξ : f.Partition,
        (partWeightedSum ξ : ℤ) =
          ∑ i ∈ Finset.range f, ((i : ℤ) + 1) * (padPartAt ξ i : ℤ) := fun ξ ↦ by
      have h' : (partWeightedSum ξ : ℝ) =
          ∑ i ∈ Finset.range f, ((i : ℝ) + 1) * (padPartAt ξ i : ℝ) := by
        rw [partWeightedSum_eq_sum_padParts ξ ξ.card_parts_le]
        simp_rw [padParts_eq_padPartAt]
        exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i : ℝ) + 1) * (padPartAt ξ i : ℝ)) f
      exact_mod_cast h'
    have h1 : ((partQuadSum κ : ℤ) - (partQuadSum μ : ℤ) +
        (partWeightedSum μ : ℤ) - (partWeightedSum κ : ℤ)) =
        ∑ i ∈ Finset.range f, (D (i + 1) - D i) * w i := by
      rw [hq κ, hq μ, hw κ, hw μ, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hDi : D (i + 1) - D i = a i - b i := by dsimp only [D]; rw [Finset.sum_range_succ]; ring
      rw [hDi]; dsimp only [w, a, b]; ring
    rw [h1, show f = (f - 1) + 1 by omega, habel, show (f - 1) + 1 = f by omega,
      hD_f, show D 0 = 0 by simp [D]]; ring
  have hterm_pos : 1 ≤ D (k₀ + 1) * (w k₀ - w (k₀ + 1)) := by nlinarith [hw_step k₀ (by omega)]
  have hge1 : (1 : ℤ) ≤ (partQuadSum κ : ℤ) - (partQuadSum μ : ℤ) +
      (partWeightedSum μ : ℤ) - (partWeightedSum κ : ℤ) := by
    rw [hsum_int]
    exact hterm_pos.trans (Finset.single_le_sum (fun i hi ↦ mul_nonneg (hD_nonneg (i + 1))
      (by linarith [hw_step i (Finset.mem_range.mp hi)])) (Finset.mem_range.mpr (by omega)))
  have hreal : (1 : ℝ) ≤ (partQuadSum κ : ℝ) - (partQuadSum μ : ℝ) +
      (partWeightedSum μ : ℝ) - (partWeightedSum κ : ℝ) := by exact_mod_cast hge1
  linarith

/-- Upper-triangular Laplace–Beltrami transition coefficient `(1/2) C_{μ,ν}` between `m_μ` and
`m_ν` for `μ ⊳ ν`. -/
noncomputable def laplaceBeltramiUpperCoeff {f : ℕ} (μ ν : f.Partition) : ℝ :=
  ((2 : ℝ)⁻¹) * ∑ i : Fin f, ∑ j : Fin f,
    ∑ a ∈ (MvPolynomial.msymm (Fin f) ℝ μ).support.filter (fun a ↦ a j < a i),
      ∑ t ∈ Finset.Icc 1 (a i - a j - 1),
        if transferExp a i j t = TauCeti.partWeight (Fin f) ν then ((a i - a j : ℕ) : ℝ) else 0

theorem laplaceBeltramiUpperCoeff_def {f : ℕ} (μ ν : f.Partition) :
    laplaceBeltramiUpperCoeff μ ν =
      ((2 : ℝ)⁻¹) * ∑ i : Fin f, ∑ j : Fin f,
        ∑ a ∈ (MvPolynomial.msymm (Fin f) ℝ μ).support.filter (fun a ↦ a j < a i),
          ∑ t ∈ Finset.Icc 1 (a i - a j - 1),
            if transferExp a i j t = TauCeti.partWeight (Fin f) ν then
              ((a i - a j : ℕ) : ℝ) else 0 := by rfl

theorem laplaceBeltramiUpperCoeff_nonneg {f : ℕ} (μ ν : f.Partition) :
    0 ≤ laplaceBeltramiUpperCoeff μ ν := by
  dsimp only [laplaceBeltramiUpperCoeff]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_)
  split_ifs <;> positivity

/-- Every partition `κ` of `f` dominates the all-ones partition `TauCeti.Nat.Partition.ones f`. -/
theorem dominates_bottomPartition {f : ℕ} (κ : f.Partition) :
    κ.Dominates (TauCeti.Nat.Partition.ones f) := by
  rw [Nat.Partition.dominates_iff]; intro k
  have hcoe : (((TauCeti.Nat.Partition.ones f).parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) =
      Multiset.replicate f 1 := by
    rw [Multiset.sort_eq, TauCeti.Nat.Partition.ones_parts]
  have hsort : (TauCeti.Nat.Partition.ones f).parts.sort (· ≥ ·) = List.replicate f 1 :=
    List.eq_replicate_iff.mpr ⟨by simp [TauCeti.Nat.Partition.ones_parts], fun x hx ↦
      (Multiset.mem_replicate.mp (hcoe ▸ Multiset.mem_coe.mpr hx)).2⟩
  rw [hsort, List.take_replicate, List.sum_replicate, smul_eq_mul, mul_one]
  by_cases hkf : k ≤ f
  · rw [min_eq_left hkf]
    rcases le_or_gt (κ.parts.sort (· ≥ ·)).length k with hlen | hlen
    · rw [List.take_of_length_le hlen, Nat.Partition.sum_sort_parts]; exact hkf
    · have h1 : ∀ (L : List ℕ) (m : ℕ), m ≤ L.length → (∀ x ∈ L, 1 ≤ x) →
          m ≤ (L.take m).sum := fun L ↦ by
        induction L with
        | nil => intro m hm _; simp at hm; omega
        | cons x xs ih =>
          intro m hm hpos; cases m with
          | zero => simp
          | succ m' =>
            simp only [List.take_succ_cons, List.sum_cons]
            have hx1 := hpos x (by simp)
            have hxs := ih m' (by simp at hm; omega) (fun y hy ↦ hpos y (by simp [hy]))
            omega
      exact h1 _ k hlen.le (fun x hx ↦ κ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx))
  · rw [min_eq_right (by omega)]
    rcases le_or_gt (κ.parts.sort (· ≥ ·)).length k with hlen | hlen
    · rw [List.take_of_length_le hlen, Nat.Partition.sum_sort_parts]
    · have := κ.card_parts_le; rw [Multiset.length_sort] at hlen; omega

/-- Integer dominance distance `(A_κ - B_κ) - (A_g - B_g)` used to terminate James's recursion. -/
def domDist {f : ℕ} (κ g : f.Partition) : ℕ :=
  Int.toNat (((partQuadSum κ : ℤ) - (partWeightedSum κ : ℤ)) -
    ((partQuadSum g : ℤ) - (partWeightedSum g : ℤ)))

theorem domDist_def {f : ℕ} (κ g : f.Partition) :
    domDist κ g =
      Int.toNat (((partQuadSum κ : ℤ) - (partWeightedSum κ : ℤ)) -
        ((partQuadSum g : ℤ) - (partWeightedSum g : ℤ))) := by rfl

/-- Strict monotonicity of `domDist κ` along strict dominance steps. -/
theorem domDist_lt_of_strictlyDominates {f : ℕ} {κ h g : f.Partition}
    (hκh : κ.Dominates h) (hhg : h.StrictlyDominates g) :
    domDist κ h < domDist κ g := by
  have h1z : (1 : ℤ) ≤ (partQuadSum h : ℤ) - (partQuadSum g : ℤ) +
      (partWeightedSum g : ℤ) - (partWeightedSum h : ℤ) := by
    have hlt : (0 : ℤ) < (partQuadSum h : ℤ) - (partQuadSum g : ℤ) +
        (partWeightedSum g : ℤ) - (partWeightedSum h : ℤ) := by
      exact_mod_cast partQuadSum_sub_add_partWeightedSum_sub_pos hhg
    omega
  have h2 : (0 : ℤ) ≤ ((partQuadSum κ : ℤ) - (partWeightedSum κ : ℤ)) -
      ((partQuadSum h : ℤ) - (partWeightedSum h : ℤ)) := by
    rcases eq_or_ne κ h with rfl | hne
    · simp
    · have hlt : (0 : ℤ) < (partQuadSum κ : ℤ) - (partQuadSum h : ℤ) +
          (partWeightedSum h : ℤ) - (partWeightedSum κ : ℤ) := by
        exact_mod_cast partQuadSum_sub_add_partWeightedSum_sub_pos
          (Nat.Partition.strictlyDominates_iff.mpr ⟨hκh, hne⟩)
      omega
  dsimp only [domDist]; omega

end PartitionInvariants

end Papers.arxiv_2410_13558
