module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mary, "Enumeration of minimal
   transversals of hypergraphs of bounded VC-dimension", arXiv:2407.00694,
   https://arxiv.org/abs/2407.00694. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Girth
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2407_00694.Traces

/-!
# Preliminaries: Sauer–Shelah Bounds and Partial Subhypergraphs

This module formalizes the Sauer–Shelah polynomial bounds (Lemma 1 and Section 2 Corollary 2) for
hypergraphs and their `$k$-extensions`, together with the partial subhypergraph constructions
(`partialSub` and `nonemptyPartialSub`) and non-isolated composite factorizations from Sections 1
and 2 of Arnaud Mary, *Enumeration of minimal transversals of hypergraphs of bounded VC-dimension*
(`arXiv:2407.00694`, v2, 2026-01-30 revision).

## Main declarations

- `Papers.arxiv_2407_00694.sum_choose_lt_le_pow_pred`,
  `Papers.arxiv_2407_00694.sum_choose_lt_le_pow_add_one`,
  `Papers.arxiv_2407_00694.isBigO_sum_choose_pow`: binomial partial-sum polynomial bounds and
  `O(n ^ k)` asymptotic growth.
- `Papers.arxiv_2407_00694.card_trace_le_sum_choose_of_vcDim_lt`,
  `Papers.arxiv_2407_00694.card_kExtensionOn_le_sum_choose_of_vcDim_lt`,
  `Papers.arxiv_2407_00694.card_kExtensionOn_le_pow_pred_of_vcDim_lt`,
  `Papers.arxiv_2407_00694.card_kExtensionOn_le_pow_add_one_of_vcDim_lt`,
  `Papers.arxiv_2407_00694.card_le_sum_choose_of_vcDim_lt`,
  `Papers.arxiv_2407_00694.card_le_pow_pred_of_vcDim_lt`,
  `Papers.arxiv_2407_00694.card_le_pow_add_one_of_vcDim_lt`,
  `Papers.arxiv_2407_00694.card_kExtension_le_sum_choose_of_vcDim_lt`,
  `Papers.arxiv_2407_00694.card_kExtension_le_pow_pred_of_vcDim_lt`,
  `Papers.arxiv_2407_00694.card_kExtension_le_pow_add_one_of_vcDim_lt`: Sauer–Shelah bounds for
  set families and `$k$-extensions`.
- `Papers.arxiv_2407_00694.partialSub`, `Papers.arxiv_2407_00694.nonemptyPartialSub`,
  `Papers.arxiv_2407_00694.spanningSub_trace_eq_nonemptyPartialSub`,
  `Papers.arxiv_2407_00694.exists_nonemptyPartialSub_not_isIsolated_iff_exists_trace_edgeInduce`,
  `Papers.arxiv_2407_00694.exists_nonemptyPartialSub_not_isIsolated_iff_exists_edgeInduce_trace`,
  `Papers.arxiv_2407_00694.exists_trace_edgeInduce_iff_exists_edgeInduce_trace`: partial
  subhypergraphs and non-isolated composite factorizations.

## Source correspondence

From `vcdim4.tex` (`arXiv:2407.00694`, v2, 2026-01-30 revision):

- Section 2 (Lemma 1, lines 235–237): `card_le_sum_choose_of_vcDim_lt`,
  `card_le_pow_pred_of_vcDim_lt`, `card_le_pow_add_one_of_vcDim_lt`, `isBigO_sum_choose_pow`.
- Section 2 (Corollary 2, lines 241–247): `card_kExtensionOn_le_sum_choose_of_vcDim_lt`,
  `card_kExtensionOn_le_pow_pred_of_vcDim_lt`, `card_kExtensionOn_le_pow_add_one_of_vcDim_lt`,
  `card_kExtension_le_sum_choose_of_vcDim_lt`, `card_kExtension_le_pow_pred_of_vcDim_lt`,
  `card_kExtension_le_pow_add_one_of_vcDim_lt`.
- Section 1 (line 167) and Section 2 (lines 251–252): `partialSub`, `nonemptyPartialSub`,
  `spanningSub_trace_eq_nonemptyPartialSub`,
  `exists_nonemptyPartialSub_not_isIsolated_iff_exists_trace_edgeInduce`,
  `exists_nonemptyPartialSub_not_isIsolated_iff_exists_edgeInduce_trace`,
  `exists_trace_edgeInduce_iff_exists_edgeInduce_trace`.
-/

@[expose] public section

namespace Papers.arxiv_2407_00694

open Finset Hypergraph

/-! ### Sauer–Shelah polynomial bounds -/

section PolynomialBounds

private lemma sum_range_succ_choose_le_add_one_pow :
    ∀ n d : ℕ, ∑ i ∈ range (d + 1), n.choose i ≤ (n + 1) ^ d
  | 0, _ => by rw [sum_range_succ']; simp
  | _ + 1, 0 => by simp
  | n + 1, d + 1 => by
    have hsplit : ∑ i ∈ range (d + 2), (n + 1).choose i =
        ∑ i ∈ range (d + 1), n.choose i + ∑ i ∈ range (d + 2), n.choose i := by
      rw [sum_range_succ' _ (d + 1), sum_range_succ' n.choose (d + 1)]
      simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Nat.succ_eq_add_one, sum_add_distrib]
      omega
    calc
      ∑ i ∈ range (d + 2), (n + 1).choose i
        = ∑ i ∈ range (d + 1), n.choose i + ∑ i ∈ range (d + 2), n.choose i := hsplit
      _ ≤ (n + 1) ^ d + (n + 1) ^ (d + 1) :=
          Nat.add_le_add (sum_range_succ_choose_le_add_one_pow n d)
            (sum_range_succ_choose_le_add_one_pow n (d + 1))
      _ = (n + 1) ^ d * (n + 2) := by rw [pow_succ]; ring
      _ ≤ (n + 2) ^ d * (n + 2) :=
          Nat.mul_le_mul_right (n + 2) (Nat.pow_le_pow_left (Nat.le_succ (n + 1)) d)
      _ = (n + 2) ^ (d + 1) := (pow_succ (n + 2) d).symm

/-- For `1 ≤ k`, the partial binomial sum `∑ i < k, n.choose i` is at most `(n + 1) ^ (k - 1)`. -/
theorem sum_choose_lt_le_pow_pred (n k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ range k, n.choose i ≤ (n + 1) ^ (k - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using sum_range_succ_choose_le_add_one_pow n d

private lemma choose_le_pow_self (n i : ℕ) : n.choose i ≤ n ^ i := by
  calc
    n.choose i = 1 * n.choose i := (one_mul _).symm
    _ ≤ i.factorial * n.choose i := Nat.mul_le_mul_right _ (Nat.factorial_pos i)
    _ = n.descFactorial i := (Nat.descFactorial_eq_factorial_mul_choose n i).symm
    _ ≤ n ^ i := Nat.descFactorial_le_pow n i

private lemma sum_pow_lt_le_pow_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∀ k : ℕ, ∑ i ∈ range k, n ^ i ≤ n ^ k
  | 0 => by simp
  | k + 1 => by
    calc
      ∑ i ∈ range (k + 1), n ^ i = (∑ i ∈ range k, n ^ i) + n ^ k := sum_range_succ _ k
      _ ≤ n ^ k + n ^ k := Nat.add_le_add_right (sum_pow_lt_le_pow_of_two_le hn k) (n ^ k)
      _ = 2 * n ^ k := (two_mul (n ^ k)).symm
      _ ≤ n * n ^ k := Nat.mul_le_mul_right (n ^ k) hn
      _ = n ^ (k + 1) := (pow_succ' n k).symm

/-- For `1 ≤ k` and every `n : ℕ`, `∑ i < k, n.choose i ≤ n ^ k + 1`. -/
theorem sum_choose_lt_le_pow_add_one (n k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ range k, n.choose i ≤ n ^ k + 1 := by
  rcases n with _ | _ | m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [sum_range_succ', zero_pow (by omega)]; simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [zero_add, one_pow]
    rcases d with _ | d
    · simp
    · rw [sum_range_succ', sum_range_succ',
        sum_eq_zero fun i _ ↦ Nat.choose_eq_zero_of_lt (by omega)]
      simp
  · calc
      ∑ i ∈ range k, (m + 2).choose i ≤ ∑ i ∈ range k, (m + 2) ^ i :=
        sum_le_sum fun i _ ↦ choose_le_pow_self (m + 2) i
      _ ≤ (m + 2) ^ k := sum_pow_lt_le_pow_of_two_le (by omega) k
      _ ≤ (m + 2) ^ k + 1 := Nat.le_succ _

/-- For every fixed `k : ℕ`, `∑ i < k, n.choose i = O(n ^ k)` as `n → ∞`. -/
theorem isBigO_sum_choose_pow (k : ℕ) :
    (fun n : ℕ ↦ (∑ i ∈ range k, n.choose i : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ k) := by
  refine Asymptotics.IsBigO.of_bound 2 (Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  have hnat : ∑ i ∈ range k, n.choose i ≤ 2 * n ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h1 : 1 ≤ n ^ k := Nat.one_le_pow k n hn
      have hle := sum_choose_lt_le_pow_add_one n k hk
      omega
  have hcast : ((∑ i ∈ range k, n.choose i : ℕ) : ℝ) ≤ 2 * ((n ^ k : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [← Nat.cast_sum, Real.norm_of_nonneg (Nat.cast_nonneg _),
    ← Nat.cast_pow, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hcast

end PolynomialBounds

section SauerShelahBounds

section LocalizedBounds

variable {V : Type*} [DecidableEq V] {W : Finset V} {H : Finset (Finset V)} {k : ℕ}

/-- **Localized Sauer–Shelah bound (`vcDim < k`)**: if `(H.trace W).vcDim < k`, then
`#(H.trace W) ≤ ∑ i ∈ range k, (#W).choose i`. -/
theorem card_trace_le_sum_choose_of_vcDim_lt (h : (H.trace W).vcDim < k) :
    #(H.trace W) ≤ ∑ i ∈ range k, (#W).choose i := by
  have hk : 1 ≤ k := by omega
  have htr := card_trace_le_sum_of_vcDim_le (d := k - 1) (by omega) W (𝒜 := H.trace W)
  rw [trace_idem, ← Nat.range_succ_eq_Iic, Nat.sub_add_cancel hk] at htr
  exact htr

/-- **Localized `$k$-extension` Sauer–Shelah bound (binomial sum form)**: if
`(H.trace W).vcDim < k`, then `#(kExtensionOn k W H) ≤ ∑ i ∈ range k, (#W).choose i`. -/
theorem card_kExtensionOn_le_sum_choose_of_vcDim_lt (h : (H.trace W).vcDim < k) :
    #(kExtensionOn k W H) ≤ ∑ i ∈ range k, (#W).choose i := by
  have hvc : ((kExtensionOn k W H).trace W).vcDim < k := by
    rw [trace_kExtensionOn_self]; exact vcDim_kExtensionOn_lt h
  simpa only [trace_kExtensionOn_self] using card_trace_le_sum_choose_of_vcDim_lt hvc

/-- **Localized `$k$-extension` Sauer–Shelah bound (`(#W + 1) ^ (k - 1)` form)**: if
`(H.trace W).vcDim < k`, then `#(kExtensionOn k W H) ≤ (#W + 1) ^ (k - 1)`. -/
theorem card_kExtensionOn_le_pow_pred_of_vcDim_lt (h : (H.trace W).vcDim < k) :
    #(kExtensionOn k W H) ≤ (#W + 1) ^ (k - 1) :=
  (card_kExtensionOn_le_sum_choose_of_vcDim_lt h).trans
    (sum_choose_lt_le_pow_pred #W k (by omega))

/-- **Localized `$k$-extension` Sauer–Shelah bound (`(#W) ^ k + 1` form)**: if
`(H.trace W).vcDim < k`, then `#(kExtensionOn k W H) ≤ (#W) ^ k + 1`. -/
theorem card_kExtensionOn_le_pow_add_one_of_vcDim_lt (h : (H.trace W).vcDim < k) :
    #(kExtensionOn k W H) ≤ (#W) ^ k + 1 :=
  (card_kExtensionOn_le_sum_choose_of_vcDim_lt h).trans
    (sum_choose_lt_le_pow_add_one #W k (by omega))

end LocalizedBounds

section AmbientBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {k : ℕ}

/-- **Sauer–Shelah lemma (binomial sum form)**: if `H.vcDim < k`, then
`#H ≤ ∑ i ∈ range k, (Fintype.card V).choose i`. -/
theorem card_le_sum_choose_of_vcDim_lt (h : H.vcDim < k) :
    #H ≤ ∑ i ∈ range k, (Fintype.card V).choose i := by
  simpa only [trace_univ, card_univ] using
    card_trace_le_sum_choose_of_vcDim_lt (W := (univ : Finset V)) (by rwa [trace_univ])

/-- **Sauer–Shelah lemma (`(n + 1) ^ (k - 1)` form)**: if `H.vcDim < k`, then
`#H ≤ (Fintype.card V + 1) ^ (k - 1)`. -/
theorem card_le_pow_pred_of_vcDim_lt (h : H.vcDim < k) :
    #H ≤ (Fintype.card V + 1) ^ (k - 1) :=
  (card_le_sum_choose_of_vcDim_lt h).trans
    (sum_choose_lt_le_pow_pred (Fintype.card V) k (by omega))

/-- **Sauer–Shelah lemma (`n ^ k + 1` form)**: if `H.vcDim < k`, then
`#H ≤ Fintype.card V ^ k + 1`. -/
theorem card_le_pow_add_one_of_vcDim_lt (h : H.vcDim < k) :
    #H ≤ Fintype.card V ^ k + 1 :=
  (card_le_sum_choose_of_vcDim_lt h).trans
    (sum_choose_lt_le_pow_add_one (Fintype.card V) k (by omega))

/-- **Sauer–Shelah corollary for `$k$-extensions` (binomial sum form)**: if `H.vcDim < k`, then
`#(kExtension k H) ≤ ∑ i ∈ range k, (Fintype.card V).choose i`. -/
theorem card_kExtension_le_sum_choose_of_vcDim_lt (h : H.vcDim < k) :
    #(kExtension k H) ≤ ∑ i ∈ range k, (Fintype.card V).choose i :=
  card_le_sum_choose_of_vcDim_lt (vcDim_kExtension_lt h)

/-- **Sauer–Shelah corollary for `$k$-extensions` (`(n + 1) ^ (k - 1)` form)**: if `H.vcDim < k`,
then `#(kExtension k H) ≤ (Fintype.card V + 1) ^ (k - 1)`. -/
theorem card_kExtension_le_pow_pred_of_vcDim_lt (h : H.vcDim < k) :
    #(kExtension k H) ≤ (Fintype.card V + 1) ^ (k - 1) :=
  card_le_pow_pred_of_vcDim_lt (vcDim_kExtension_lt h)

/-- **Sauer–Shelah corollary for `$k$-extensions` (`n ^ k + 1` form)**: if `H.vcDim < k`, then
`#(kExtension k H) ≤ Fintype.card V ^ k + 1`. -/
theorem card_kExtension_le_pow_add_one_of_vcDim_lt (h : H.vcDim < k) :
    #(kExtension k H) ≤ Fintype.card V ^ k + 1 :=
  card_le_pow_add_one_of_vcDim_lt (vcDim_kExtension_lt h)

end AmbientBounds

end SauerShelahBounds

/-! ### Partial subhypergraphs and non-isolated factorizations -/

section PartialSubhypergraphs

variable {V : Type*}

/-- The *partial subhypergraph* `partialSub H X F` of `H` obtained by restricting the vertex set
to `V(H) ∩ X` and restricting every hyperedge in `F ∩ E(H)` to `X` (retaining `∅` when
`e ∩ X = ∅`). -/
def partialSub (H : Hypergraph V) (X : Set V) (F : Set (Set V)) : Hypergraph V where
  vertexSet := V(H) ∩ X
  edgeSet := (fun e ↦ e ∩ X) '' (F ∩ E(H))
  subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, he, h⟩ ↦
    h ▸ Set.inter_subset_inter_left X (H.subset_vertexSet_of_mem_edgeSet he.2)

lemma partialSub_def (H : Hypergraph V) (X : Set V) (F : Set (Set V)) :
    partialSub H X F =
      { vertexSet := V(H) ∩ X
        edgeSet := (fun e ↦ e ∩ X) '' (F ∩ E(H))
        subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, he, h⟩ ↦
          h ▸ Set.inter_subset_inter_left X (H.subset_vertexSet_of_mem_edgeSet he.2) } := rfl

@[simp, grind =] theorem partialSub_vertexSet (H : Hypergraph V) (X : Set V) (F : Set (Set V)) :
    V(partialSub H X F) = V(H) ∩ X := rfl

/-- The hyperedge set of `partialSub H X F` equals `(fun e ↦ e ∩ X) '' (F ∩ E(H))`. -/
theorem partialSub_edgeSet (H : Hypergraph V) (X : Set V) (F : Set (Set V)) :
    E(partialSub H X F) = (fun e ↦ e ∩ X) '' (F ∩ E(H)) := rfl

@[simp, grind =] theorem mem_partialSub_edgeSet_iff {H : Hypergraph V} {X : Set V}
    {F : Set (Set V)} {d : Set V} :
    d ∈ E(partialSub H X F) ↔ ∃ e ∈ F ∩ E(H), e ∩ X = d := Iff.rfl

/-- The *nonempty-edge partial subhypergraph* `nonemptyPartialSub H X F` of `H` induced by `X`
and `F`: vertex set `V(H) ∩ X` and hyperedges `{e ∩ X | e ∈ F ∩ E(H), (e ∩ X).Nonempty}`. -/
def nonemptyPartialSub (H : Hypergraph V) (X : Set V) (F : Set (Set V)) : Hypergraph V where
  vertexSet := V(H) ∩ X
  edgeSet := {d | ∃ e ∈ F ∩ E(H), (e ∩ X).Nonempty ∧ e ∩ X = d}
  subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, he, _, h⟩ ↦
    h ▸ Set.inter_subset_inter_left X (H.subset_vertexSet_of_mem_edgeSet he.2)

lemma nonemptyPartialSub_def (H : Hypergraph V) (X : Set V) (F : Set (Set V)) :
    nonemptyPartialSub H X F =
      { vertexSet := V(H) ∩ X
        edgeSet := {d | ∃ e ∈ F ∩ E(H), (e ∩ X).Nonempty ∧ e ∩ X = d}
        subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, he, _, h⟩ ↦
          h ▸ Set.inter_subset_inter_left X (H.subset_vertexSet_of_mem_edgeSet he.2) } := rfl

@[simp, grind =] theorem nonemptyPartialSub_vertexSet (H : Hypergraph V) (X : Set V)
    (F : Set (Set V)) : V(nonemptyPartialSub H X F) = V(H) ∩ X := rfl

/-- The hyperedge set of `nonemptyPartialSub H X F`. -/
theorem nonemptyPartialSub_edgeSet (H : Hypergraph V) (X : Set V) (F : Set (Set V)) :
    E(nonemptyPartialSub H X F) = {d | ∃ e ∈ F ∩ E(H), (e ∩ X).Nonempty ∧ e ∩ X = d} := rfl

@[simp, grind =] theorem mem_nonemptyPartialSub_edgeSet_iff {H : Hypergraph V} {X : Set V}
    {F : Set (Set V)} {d : Set V} :
    d ∈ E(nonemptyPartialSub H X F) ↔ ∃ e ∈ F ∩ E(H), (e ∩ X).Nonempty ∧ e ∩ X = d := Iff.rfl

/-- Every `nonemptyPartialSub H X F` has nonempty hyperedges. -/
theorem hasNonemptyEdges_nonemptyPartialSub (H : Hypergraph V) (X : Set V) (F : Set (Set V)) :
    (nonemptyPartialSub H X F).HasNonemptyEdges := fun _ ⟨_, _, hne, h⟩ ↦ h ▸ hne

/-- Tracing a spanning subhypergraph `H.spanningSub F` onto `X` equals
`nonemptyPartialSub H X F`. -/
theorem spanningSub_trace_eq_nonemptyPartialSub (H : Hypergraph V) (X : Set V)
    (F : Set (Set V)) : (H.spanningSub F).trace X = nonemptyPartialSub H X F := rfl

/-- Tracing an edge-induced subhypergraph `(H.edgeInduce F).trace X` yields a hypergraph with no
isolated vertices (`⋃₀ E(...) = V(...)`). -/
@[scoped simp] theorem sUnion_edgeSet_edgeInduce_trace (H : Hypergraph V) (F : Set (Set V))
    (X : Set V) :
    ⋃₀ E((H.edgeInduce F).trace X) = V((H.edgeInduce F).trace X) := by
  apply Set.Subset.antisymm sUnion_edgeSet_subset_vertexSet
  rintro v ⟨⟨e, he, hve⟩, hvX⟩
  exact ⟨e ∩ X, mem_trace_edgeSet_iff.2 ⟨e, he, ⟨v, hve, hvX⟩, rfl⟩, hve, hvX⟩

/-- Every vertex of `(H.edgeInduce F).trace X` belongs to at least one hyperedge. -/
theorem not_isIsolated_edgeInduce_trace {H : Hypergraph V} {F : Set (Set V)} {X : Set V}
    {v : V} (hv : v ∈ V((H.edgeInduce F).trace X)) :
    ¬ ((H.edgeInduce F).trace X).IsIsolated v :=
  sUnion_edgeSet_eq_vertexSet_iff_all_vertex_not_isolated.1
    (sUnion_edgeSet_edgeInduce_trace H F X) v hv

/-- When `nonemptyPartialSub H X F` has no isolated vertices, it coincides with
`(H.edgeInduce F).trace X`. -/
theorem nonemptyPartialSub_eq_edgeInduce_trace_of_not_isIsolated {H : Hypergraph V}
    {X : Set V} {F : Set (Set V)}
    (hiso : ∀ v ∈ V(nonemptyPartialSub H X F), ¬ (nonemptyPartialSub H X F).IsIsolated v) :
    nonemptyPartialSub H X F = (H.edgeInduce F).trace X := by
  have hedge : E(nonemptyPartialSub H X F) = E((H.edgeInduce F).trace X) := rfl
  apply Hypergraph.ext _ hedge
  rw [← sUnion_edgeSet_eq_vertexSet_iff_all_vertex_not_isolated.2 hiso,
    ← sUnion_edgeSet_edgeInduce_trace, hedge]

/-- **Non-isolated partial subhypergraph factorization (first form)**: a hypergraph `P` is a
nonempty-edge partial subhypergraph of `H` without isolated vertices if and only if `P` is an
edge-induced subhypergraph `(H.trace X).edgeInduce S` of a vertex-induced trace subhypergraph of
`H`. -/
theorem exists_nonemptyPartialSub_not_isIsolated_iff_exists_trace_edgeInduce
    {H P : Hypergraph V} :
    ((∃ X F, P = nonemptyPartialSub H X F) ∧ ∀ v ∈ V(P), ¬ P.IsIsolated v) ↔
      ∃ X S, P = (H.trace X).edgeInduce S := by
  constructor
  · rintro ⟨⟨X, F, rfl⟩, hiso⟩
    refine ⟨X, E(nonemptyPartialSub H X F), ?_⟩
    have hsub : E(nonemptyPartialSub H X F) ⊆ E(H.trace X) :=
      fun _ ⟨e, he, hne, hd⟩ ↦ ⟨e, he.2, hne, hd⟩
    obtain ⟨hV, hE⟩ := edgeInduce_eq_of_subset hsub
    exact Hypergraph.ext
      ((sUnion_edgeSet_eq_vertexSet_iff_all_vertex_not_isolated.2 hiso).symm.trans hV.symm)
      hE.symm
  · rintro ⟨X, S, rfl⟩
    refine ⟨⟨V((H.trace X).edgeInduce S), {e ∈ E(H) | e ∩ X ∈ S}, ?_⟩,
      sUnion_edgeSet_eq_vertexSet_iff_all_vertex_not_isolated.1
        (sUnion_edgeSet_edgeInduce (H.trace X) S)⟩
    set X' : Set V := V((H.trace X).edgeInduce S)
    have hX'sub : X' ⊆ V(H) ∩ X := fun _ ⟨_, hd, hvd⟩ ↦
      (H.trace X).mem_vertexSet_of_mem_edgeSet hd.2 hvd
    apply Hypergraph.ext
    · rw [nonemptyPartialSub_vertexSet, Set.inter_eq_self_of_subset_right
        (hX'sub.trans Set.inter_subset_left)]
    · ext d
      simp only [edgeInduce_edgeSet, Set.mem_inter_iff, mem_trace_edgeSet_iff,
        mem_nonemptyPartialSub_edgeSet_iff, Set.mem_sep_iff]
      constructor
      · rintro ⟨hdS, e, heH, hne, rfl⟩
        have hdX' : e ∩ X ⊆ X' := Set.subset_sUnion_of_mem ⟨hdS, ⟨e, heH, hne, rfl⟩⟩
        have heq : e ∩ X' = e ∩ X :=
          Set.Subset.antisymm
            (Set.inter_subset_inter_right e (hX'sub.trans Set.inter_subset_right))
            (Set.subset_inter Set.inter_subset_left hdX')
        exact ⟨e, ⟨⟨heH, hdS⟩, heH⟩, heq ▸ hne, heq⟩
      · rintro ⟨e, ⟨⟨heH, heXS⟩, _⟩, hne', rfl⟩
        have hX'X : X' ⊆ X := hX'sub.trans Set.inter_subset_right
        have hne : (e ∩ X).Nonempty := hne'.mono (Set.inter_subset_inter_right e hX'X)
        have hdX' : e ∩ X ⊆ X' := Set.subset_sUnion_of_mem ⟨heXS, ⟨e, heH, hne, rfl⟩⟩
        have heq : e ∩ X' = e ∩ X :=
          Set.Subset.antisymm (Set.inter_subset_inter_right e hX'X)
            (Set.subset_inter Set.inter_subset_left hdX')
        rw [heq]
        exact ⟨heXS, e, heH, hne, rfl⟩

/-- **Non-isolated partial subhypergraph factorization (second form)**: a hypergraph `P` is a
nonempty-edge partial subhypergraph of `H` without isolated vertices if and only if `P` is a trace
`(H.edgeInduce F).trace X` of an edge-induced subhypergraph of `H` with no isolated vertices. -/
theorem exists_nonemptyPartialSub_not_isIsolated_iff_exists_edgeInduce_trace
    {H P : Hypergraph V} :
    ((∃ X F, P = nonemptyPartialSub H X F) ∧ ∀ v ∈ V(P), ¬ P.IsIsolated v) ↔
      (∃ X F, P = (H.edgeInduce F).trace X) ∧ ∀ v ∈ V(P), ¬ P.IsIsolated v := by
  refine and_congr_left fun hiso ↦ ⟨?_, ?_⟩
  · rintro ⟨X, F, rfl⟩
    exact ⟨X, F, nonemptyPartialSub_eq_edgeInduce_trace_of_not_isIsolated hiso⟩
  · rintro ⟨X, F, rfl⟩
    refine ⟨V((H.edgeInduce F).trace X), F, ?_⟩
    have hsub : ⋃₀ (F ∩ E(H)) ⊆ V(H) := (H.isSubhypergraph_edgeInduce F).1
    apply Hypergraph.ext
    · rw [nonemptyPartialSub_vertexSet, trace_vertexSet, edgeInduce_vertexSet,
        Set.inter_eq_self_of_subset_right (Set.inter_subset_left.trans hsub)]
    · ext d
      simp only [trace_vertexSet, edgeInduce_vertexSet, mem_trace_edgeSet_iff, edgeInduce_edgeSet,
        mem_nonemptyPartialSub_edgeSet_iff]
      refine exists_congr fun e ↦ and_congr_right fun he ↦ ?_
      have hesub : e ∩ X ⊆ (⋃₀ (F ∩ E(H))) ∩ X :=
        Set.inter_subset_inter_left X (Set.subset_sUnion_of_mem he)
      have heq : e ∩ ((⋃₀ (F ∩ E(H))) ∩ X) = e ∩ X :=
        Set.Subset.antisymm (Set.inter_subset_inter_right e Set.inter_subset_right)
          (Set.subset_inter Set.inter_subset_left hesub)
      rw [heq]

/-- Equivalence between the two non-isolated composite factorizations `(H.trace X).edgeInduce S`
and `(H.edgeInduce F).trace X`. -/
theorem exists_trace_edgeInduce_iff_exists_edgeInduce_trace {H P : Hypergraph V} :
    (∃ X S, P = (H.trace X).edgeInduce S) ↔ ∃ X F, P = (H.edgeInduce F).trace X := by
  rw [← exists_nonemptyPartialSub_not_isIsolated_iff_exists_trace_edgeInduce,
    exists_nonemptyPartialSub_not_isIsolated_iff_exists_edgeInduce_trace, and_iff_left_iff_imp]
  rintro ⟨X, F, rfl⟩ v hv
  exact not_isIsolated_edgeInduce_trace hv

/-- Concrete witness on `Fin 2` showing that `nonemptyPartialSub H X F` with an isolated vertex
need not be of the form `(H.trace X').edgeInduce S`. -/
theorem exists_nonemptyPartialSub_isolated_not_edgeInduce_fin_two :
    ∃ (H P : Hypergraph (Fin 2)),
      (∃ X F, P = nonemptyPartialSub H X F) ∧
        (∃ v ∈ V(P), P.IsIsolated v) ∧
        ¬ (∃ X S, P = (H.trace X).edgeInduce S) := by
  let H : Hypergraph (Fin 2) := completeOn Set.univ
  let P : Hypergraph (Fin 2) := nonemptyPartialSub H Set.univ {{0}}
  have h1iso : P.IsIsolated 1 := by
    intro d hd
    simp only [P, H, mem_nonemptyPartialSub_edgeSet_iff, Set.mem_inter_iff, Set.mem_singleton_iff,
      completeOn_edgeSet, Set.mem_powerset_iff, Set.subset_univ, and_true, Set.inter_univ] at hd
    obtain ⟨_, rfl, _, rfl⟩ := hd
    decide
  refine ⟨H, P, ⟨Set.univ, {{0}}, rfl⟩, ⟨1, by simp [P, H], h1iso⟩, ?_⟩
  rintro ⟨X, S, hP⟩
  exact (hP ▸ sUnion_edgeSet_eq_vertexSet_iff_all_vertex_not_isolated.1
    (sUnion_edgeSet_edgeInduce (H.trace X) S) : ∀ v ∈ V(P), ¬ P.IsIsolated v)
    1 (by simp [P, H]) h1iso

end PartialSubhypergraphs

end Papers.arxiv_2407_00694
