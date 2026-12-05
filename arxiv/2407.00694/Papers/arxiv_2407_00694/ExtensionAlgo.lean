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

public import Papers.arxiv_2407_00694.Preliminaries
public import Papers.arxiv_2407_00694.TransHypPrimitives

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith

/-!
# Incremental Polynomial-Time Computation of the $k$-Extension (`ext_k(H)`)

This module formalizes Section 3.2 (`\label{sec:extk}`, lines 371–415) of Arnaud Mary,
*Enumeration of minimal transversals of hypergraphs of bounded VC-dimension* (`arXiv:2407.00694`,
2026-01-30 revision): vertex prefixes `prefixVertices n i`, the base identity
`ext_k(H_k) = H_k`, the single-vertex downward projection
`E \ {v_i} ∈ ext_k(H_{i-1})`, the single-vertex extension criterion with
strictly-increasing `(k - 1)`-tuple indexing, and the budgeted iterative algorithm
`computeExtKBudgeted` together with its fixed-`k` polynomial-time corollary `computeExtK`.

## Main declarations

- `Papers.arxiv_2407_00694.prefixVertices`: initial vertex prefix `{v : Fin n | v.1 < i}` and
  its cardinality, monotonicity, and single-vertex insertion lemmas.
- `Papers.arxiv_2407_00694.kExtensionOn_prefixVertices_eq_self`,
  `Papers.arxiv_2407_00694.kExtensionOn_prefixVertices_zero_of_one_le`,
  `Papers.arxiv_2407_00694.kExtensionOn_prefixVertices_eq_powerset_of_lt`,
  `Papers.arxiv_2407_00694.erase_mem_kExtensionOn_of_mem_succ`,
  `Papers.arxiv_2407_00694.erase_mem_kExtensionOn_of_mem_succ_of_lt`: base cases and single-vertex
  projection lemmas for localized `$k$-extensions`.
- `Papers.arxiv_2407_00694.isKCompatibleOn_succ_iff`,
  `Papers.arxiv_2407_00694.isKCompatibleOn_succ_iff_mem`,
  `Papers.arxiv_2407_00694.isStrictTuple`, `Papers.arxiv_2407_00694.inTupleSet`,
  `Papers.arxiv_2407_00694.tupleSubset`,
  `Papers.arxiv_2407_00694.exists_lt_pow_tupleSubset_eq`,
  `Papers.arxiv_2407_00694.forall_kSubset_mem_iff_forall_tupleSubset`: single-vertex extension
  criterion and strictly-increasing `(k - 1)`-tuple parameterization.
- `Papers.arxiv_2407_00694.extKTestCand`, `Papers.arxiv_2407_00694.rawHyperedges`,
  `Papers.arxiv_2407_00694.extKInit`, `Papers.arxiv_2407_00694.extKStep`,
  `Papers.arxiv_2407_00694.extKIter`, `Papers.arxiv_2407_00694.computeExtKBudgeted`,
  `Papers.arxiv_2407_00694.computeExtKBudgeted_snd_subset`,
  `Papers.arxiv_2407_00694.computeExtKBudgeted_snd_eq`,
  `Papers.arxiv_2407_00694.computeExtKBudgeted_snd_eq_of_two_pow_le`,
  `Papers.arxiv_2407_00694.computableInPolyTime_computeExtKBudgeted`: budgeted iterative
  `$k$-extension` algorithm, unconditional soundness, exactness under `vcDim < k` or exponential
  budget, and uniform polynomial-time computability.
- `Papers.arxiv_2407_00694.computeExtK`,
  `Papers.arxiv_2407_00694.computableInPolyTime_computeExtK`,
  `Papers.arxiv_2407_00694.computeExtK_eq_kExtension`,
  `Papers.arxiv_2407_00694.card_computeExtK_le_pow_add_one`: fixed-`k` polynomial-time algorithm
  computing `kExtension k I.2` when `I.2.vcDim < k`.

## Source correspondence

From `vcdim4.tex` (`arXiv:2407.00694`, 2026-01-30 revision):

- Section 3.2 (`\label{sec:extk}`, lines 371–381): `prefixVertices`,
  `kExtensionOn_prefixVertices_zero_of_one_le`.
- Section 3.2 (`\label{lem:initial}`, lines 382–387): `kExtensionOn_prefixVertices_eq_self`.
- Section 3.2 (`\label{lem:nextext}`, lines 390–395): `erase_mem_kExtensionOn_of_mem_succ`,
  `erase_mem_kExtensionOn_of_mem_succ_of_lt`, `kExtensionOn_prefixVertices_eq_powerset_of_lt`.
- Section 3.2 (`\label{prop:computeextk}`, lines 398–415): `isKCompatibleOn_succ_iff`,
  `computeExtKBudgeted`, `computeExtKBudgeted_snd_subset`, `computeExtKBudgeted_snd_eq`,
  `computeExtKBudgeted_snd_eq_of_two_pow_le`, `computableInPolyTime_computeExtKBudgeted`,
  `computeExtK`, `computableInPolyTime_computeExtK`, `computeExtK_eq_kExtension`,
  `card_computeExtK_le_pow_add_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_00694

open scoped Finset
open Computability

/-! ### Vertex Prefixes `prefixVertices` -/

section PrefixVertices

/-- The initial vertex prefix `{v : Fin n | v.1 < i}` of the first `min i n` vertices. -/
def prefixVertices (n i : ℕ) : Finset (Fin n) := Finset.univ.filter fun v ↦ v.1 < i

lemma prefixVertices_def (n i : ℕ) :
    prefixVertices n i = Finset.univ.filter fun v ↦ v.1 < i := rfl

@[simp, grind =] theorem mem_prefixVertices_iff {n i : ℕ} {v : Fin n} :
    v ∈ prefixVertices n i ↔ v.1 < i := by simp [prefixVertices_def]

@[simp] theorem prefixVertices_zero (n : ℕ) : prefixVertices n 0 = ∅ := by ext v; simp

/-- When `n ≤ i`, `prefixVertices n i` equals the full vertex set `Finset.univ`. -/
theorem prefixVertices_eq_univ_of_le {n i : ℕ} (hi : n ≤ i) :
    prefixVertices n i = Finset.univ := by
  ext v; simp only [mem_prefixVertices_iff, Finset.mem_univ, iff_true]; exact lt_of_lt_of_le v.2 hi

@[simp] theorem prefixVertices_self (n : ℕ) : prefixVertices n n = Finset.univ :=
  prefixVertices_eq_univ_of_le le_rfl

/-- Exact cardinality of `prefixVertices n i`: `#(prefixVertices n i) = min i n`. -/
@[simp] theorem card_prefixVertices (n i : ℕ) : #(prefixVertices n i) = min i n := by
  rw [← Finset.card_range (min i n)]
  refine Finset.card_bij (fun v _ ↦ v.1) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ?_)
  · exact Finset.mem_range.mpr (lt_min (mem_prefixVertices_iff.mp hv) v.2)
  · rw [Finset.mem_range, lt_min_iff] at hj
    exact ⟨⟨j, hj.2⟩, mem_prefixVertices_iff.mpr hj.1, rfl⟩

/-- When `i ≤ n`, `#(prefixVertices n i) = i`. -/
theorem card_prefixVertices_of_le {n i : ℕ} (hi : i ≤ n) : #(prefixVertices n i) = i := by
  rw [card_prefixVertices, min_eq_left hi]

/-- Monotonicity of `prefixVertices n i` in `i`. -/
@[gcongr] theorem prefixVertices_mono {n i j : ℕ} (hij : i ≤ j) :
    prefixVertices n i ⊆ prefixVertices n j := fun _ hv ↦
  mem_prefixVertices_iff.mpr ((mem_prefixVertices_iff.mp hv).trans_le hij)

/-- Vertex `⟨i, hi⟩` does not belong to `prefixVertices n i`. -/
theorem fin_notMem_prefixVertices {n i : ℕ} (hi : i < n) :
    (⟨i, hi⟩ : Fin n) ∉ prefixVertices n i := by simp

/-- Inserting vertex `⟨i, hi⟩` into `prefixVertices n i` yields `prefixVertices n (i + 1)`. -/
theorem insert_fin_prefixVertices {n i : ℕ} (hi : i < n) :
    insert ⟨i, hi⟩ (prefixVertices n i) = prefixVertices n (i + 1) := by
  ext v; simp only [Finset.mem_insert, mem_prefixVertices_iff, Fin.ext_iff]; omega

/-- Erasing `⟨i, hi⟩` from `prefixVertices n (i + 1)` recovers `prefixVertices n i`. -/
theorem erase_fin_prefixVertices_succ {n i : ℕ} (hi : i < n) :
    (prefixVertices n (i + 1)).erase ⟨i, hi⟩ = prefixVertices n i := by
  rw [← insert_fin_prefixVertices hi, Finset.erase_insert (fin_notMem_prefixVertices hi)]

end PrefixVertices

/-! ### Base Cases and Single-Vertex Projection Lemmas (Lemmas 9 and 10) -/

section ExtensionPrefixLemmas

/-- **Base identity (`k ≤ n`)**: on the first `k` vertices, `kExtensionOn` on
`H.trace (prefixVertices n k)` equals `H.trace (prefixVertices n k)` itself. -/
theorem kExtensionOn_prefixVertices_eq_self {n k : ℕ} (hk : k ≤ n) (H : Finset (Finset (Fin n))) :
    kExtensionOn k (prefixVertices n k) (H.trace (prefixVertices n k)) =
      H.trace (prefixVertices n k) := by
  refine Finset.Subset.antisymm (fun E hE ↦ ?_) ?_
  · obtain ⟨hEW, hall⟩ := mem_kExtensionOn_iff_forall.mp hE
    obtain ⟨F, hF, hEF⟩ :=
      hall (prefixVertices n k) Finset.Subset.rfl (card_prefixVertices_of_le hk)
    have hFW : F ⊆ prefixVertices n k :=
      Finset.mem_powerset.mp (Finset.trace_subset_powerset H (prefixVertices n k) hF)
    rw [Finset.inter_eq_left.mpr hEW, Finset.inter_eq_left.mpr hFW] at hEF
    exact hEF ▸ hF
  · rw [kExtensionOn_trace]; exact trace_subset_kExtensionOn k (prefixVertices n k) H

/-- When `i < k`, every subset of `prefixVertices n i` is vacuously `$k$-compatible`, so
`kExtensionOn` equals `(prefixVertices n i).powerset`. -/
theorem kExtensionOn_prefixVertices_eq_powerset_of_lt {n k i : ℕ} (hik : i < k)
    (H : Finset (Finset (Fin n))) :
    kExtensionOn k (prefixVertices n i) (H.trace (prefixVertices n i)) =
      (prefixVertices n i).powerset := by
  refine kExtensionOn_eq_powerset_of_card_lt ?_ _
  rw [card_prefixVertices]
  exact lt_of_le_of_lt (min_le_left i n) hik

/-- For `1 ≤ k`, the `$k$-extension` on the empty prefix `prefixVertices n 0` is `{∅}`. -/
theorem kExtensionOn_prefixVertices_zero_of_one_le {n k : ℕ} (hk : 1 ≤ k)
    (H : Finset (Finset (Fin n))) :
    kExtensionOn k (prefixVertices n 0) (H.trace (prefixVertices n 0)) = {∅} := by
  rw [kExtensionOn_prefixVertices_eq_powerset_of_lt (by omega) H, prefixVertices_zero,
    Finset.powerset_empty]

private lemma erase_mem_trace_prefixVertices_succ {n i : ℕ} (hi : i < n)
    {H : Finset (Finset (Fin n))} {F : Finset (Fin n)}
    (hF : F ∈ H.trace (prefixVertices n (i + 1))) :
    F.erase ⟨i, hi⟩ ∈ H.trace (prefixVertices n i) := by
  obtain ⟨A, hA, rfl⟩ := Finset.mem_trace.mp hF
  refine Finset.mem_trace.mpr ⟨A, hA, ?_⟩
  ext v
  simp only [Finset.mem_inter, Finset.mem_erase, mem_prefixVertices_iff, ne_eq, Fin.ext_iff]
  by_cases hv : v ∈ A <;> simp [hv]; omega

/-- **Single-vertex downward projection**: if `E` belongs to `kExtensionOn` on
`prefixVertices n (i + 1)`, then `E.erase ⟨i, hi⟩` belongs to `kExtensionOn` on
`prefixVertices n i` (holding uniformly for both `k ≤ i` and `i < k`). -/
theorem erase_mem_kExtensionOn_of_mem_succ {n k i : ℕ} (hi : i < n)
    {H : Finset (Finset (Fin n))} {E : Finset (Fin n)}
    (hE : E ∈ kExtensionOn k (prefixVertices n (i + 1)) (H.trace (prefixVertices n (i + 1)))) :
    E.erase ⟨i, hi⟩ ∈ kExtensionOn k (prefixVertices n i) (H.trace (prefixVertices n i)) := by
  obtain ⟨hEsub, hall⟩ := mem_kExtensionOn_iff_forall.mp hE
  refine mem_kExtensionOn_iff_forall.mpr ⟨?_, fun S hSW hSk ↦ ?_⟩
  · rw [← erase_fin_prefixVertices_succ hi]; exact Finset.erase_subset_erase _ hEsub
  · obtain ⟨F, hF, hEF⟩ := hall S (hSW.trans (prefixVertices_mono (Nat.le_succ i))) hSk
    have hiS : (⟨i, hi⟩ : Fin n) ∉ S := fun hmem ↦ fin_notMem_prefixVertices hi (hSW hmem)
    refine ⟨F.erase ⟨i, hi⟩, erase_mem_trace_prefixVertices_succ hi hF, ?_⟩
    ext v; simp only [Finset.mem_inter, Finset.mem_erase]
    have h1 := Finset.ext_iff.mp hEF v; simp only [Finset.mem_inter] at h1
    exact ⟨fun ⟨⟨_, hEv⟩, hvS⟩ ↦ ⟨⟨fun h ↦ hiS (h ▸ hvS), (h1.mp ⟨hEv, hvS⟩).1⟩, hvS⟩,
      fun ⟨⟨_, hFv⟩, hvS⟩ ↦ ⟨⟨fun h ↦ hiS (h ▸ hvS), (h1.mpr ⟨hFv, hvS⟩).1⟩, hvS⟩⟩

/-- Vacuous `i < k` specialization of `erase_mem_kExtensionOn_of_mem_succ` via
`kExtensionOn_prefixVertices_eq_powerset_of_lt`. -/
theorem erase_mem_kExtensionOn_of_mem_succ_of_lt {n k i : ℕ} (hi : i < n) (hik : i < k)
    {H : Finset (Finset (Fin n))} {E : Finset (Fin n)}
    (hE : E ∈ kExtensionOn k (prefixVertices n (i + 1)) (H.trace (prefixVertices n (i + 1)))) :
    E.erase ⟨i, hi⟩ ∈ kExtensionOn k (prefixVertices n i) (H.trace (prefixVertices n i)) := by
  rw [kExtensionOn_prefixVertices_eq_powerset_of_lt hik H, Finset.mem_powerset,
    ← erase_fin_prefixVertices_succ hi]
  exact Finset.erase_subset_erase _ (subset_of_mem_kExtensionOn hE)

end ExtensionPrefixLemmas

/-! ### Single-Vertex Extension Criterion and Tuple Parameterization -/

section SingleVertexCriterion

private lemma trace_inter_eq_mem_iff {n i : ℕ} {H : Finset (Finset (Fin n))}
    {E_cand S : Finset (Fin n)} (hS : S ⊆ prefixVertices n (i + 1)) :
    (∃ F ∈ H.trace (prefixVertices n (i + 1)), E_cand ∩ S = F ∩ S) ↔
      ∃ F ∈ H, E_cand ∩ S = F ∩ S := by
  constructor
  · rintro ⟨F, hF, hEq⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_trace.mp hF
    refine ⟨A, hA, ?_⟩
    rwa [Finset.inter_comm (prefixVertices n (i + 1)) A, Finset.inter_assoc,
      Finset.inter_eq_right.mpr hS] at hEq
  · rintro ⟨A, hA, hEq⟩
    refine ⟨prefixVertices n (i + 1) ∩ A, Finset.mem_trace.mpr ⟨A, hA, rfl⟩, ?_⟩
    rwa [Finset.inter_comm (prefixVertices n (i + 1)) A, Finset.inter_assoc,
      Finset.inter_eq_right.mpr hS]

/-- **Single-vertex extension criterion**: if `E` is `$k$-compatible` on `prefixVertices n i` and
`E_cand ⊆ prefixVertices n (i + 1)` satisfies `E_cand.erase ⟨i, hi⟩ = E`, then `E_cand` is
`$k$-compatible` on `prefixVertices n (i + 1)` iff `E_cand` agrees with some hyperedge of
`H.trace (prefixVertices n (i + 1))` on every `$k$-subset` `S ⊆ prefixVertices n (i + 1)`
containing `⟨i, hi⟩`. -/
theorem isKCompatibleOn_succ_iff {n k i : ℕ} (hi : i < n) {H : Finset (Finset (Fin n))}
    {E E_cand : Finset (Fin n)}
    (hE : IsKCompatibleOn k (prefixVertices n i) (H.trace (prefixVertices n i)) E)
    (hCandSub : E_cand ⊆ prefixVertices n (i + 1))
    (hCandErase : E_cand.erase ⟨i, hi⟩ = E) :
    IsKCompatibleOn k (prefixVertices n (i + 1)) (H.trace (prefixVertices n (i + 1))) E_cand ↔
      ∀ S ⊆ prefixVertices n (i + 1), #S = k → ⟨i, hi⟩ ∈ S →
        ∃ F ∈ H.trace (prefixVertices n (i + 1)), E_cand ∩ S = F ∩ S := by
  rw [isKCompatibleOn_iff_forall]
  refine ⟨fun ⟨_, hall⟩ S hSW hSk _ ↦ hall S hSW hSk, fun hnew ↦ ⟨hCandSub, fun S hSW hSk ↦ ?_⟩⟩
  by_cases hiS : (⟨i, hi⟩ : Fin n) ∈ S
  · exact hnew S hSW hSk hiS
  · have hSi : S ⊆ prefixVertices n i := by
      rw [← erase_fin_prefixVertices_succ hi]; exact Finset.subset_erase.mpr ⟨hSW, hiS⟩
    obtain ⟨F₀, hF₀, hEF₀⟩ := (isKCompatibleOn_iff_forall.mp hE).2 S hSi hSk
    obtain ⟨A, hA, rfl⟩ := Finset.mem_trace.mp hF₀
    refine ⟨prefixVertices n (i + 1) ∩ A, Finset.mem_trace.mpr ⟨A, hA, rfl⟩, ?_⟩
    have hEinter : E_cand ∩ S = E ∩ S := by
      ext v; simp only [Finset.mem_inter]
      rw [← hCandErase, Finset.mem_erase]
      exact ⟨fun ⟨hvE, hvS⟩ ↦ ⟨⟨fun h ↦ hiS (h ▸ hvS), hvE⟩, hvS⟩,
        fun ⟨⟨_, hvE⟩, hvS⟩ ↦ ⟨hvE, hvS⟩⟩
    rw [hEinter, hEF₀, Finset.inter_comm (prefixVertices n i) A, Finset.inter_assoc,
      Finset.inter_eq_right.mpr hSi, Finset.inter_comm (prefixVertices n (i + 1)) A,
      Finset.inter_assoc, Finset.inter_eq_right.mpr hSW]

/-- Ambient-hyperedge variant of `isKCompatibleOn_succ_iff`, testing `F ∈ H` directly. -/
theorem isKCompatibleOn_succ_iff_mem {n k i : ℕ} (hi : i < n) {H : Finset (Finset (Fin n))}
    {E E_cand : Finset (Fin n)}
    (hE : IsKCompatibleOn k (prefixVertices n i) (H.trace (prefixVertices n i)) E)
    (hCandSub : E_cand ⊆ prefixVertices n (i + 1))
    (hCandErase : E_cand.erase ⟨i, hi⟩ = E) :
    IsKCompatibleOn k (prefixVertices n (i + 1)) (H.trace (prefixVertices n (i + 1))) E_cand ↔
      ∀ S ⊆ prefixVertices n (i + 1), #S = k → ⟨i, hi⟩ ∈ S → ∃ F ∈ H, E_cand ∩ S = F ∩ S := by
  rw [isKCompatibleOn_succ_iff hi hE hCandSub hCandErase]
  exact forall₂_congr fun S hSW ↦ forall₂_congr fun _ _ ↦ trace_inter_eq_mem_iff hSW

private lemma not_exists_card_zero_mem {n i : ℕ} (hi : i < n) :
    ¬ ∃ S : Finset (Fin n), #S = 0 ∧ ⟨i, hi⟩ ∈ S := by
  rintro ⟨S, h0, hmem⟩; rw [Finset.card_eq_zero.mp h0] at hmem; exact Finset.notMem_empty _ hmem

private lemma div_powCap_eq_div_pow (base r idx : ℕ) :
    idx / powCap base r idx = idx / base ^ r := by
  rw [powCap_eq_min_pow]
  rcases le_or_gt (base ^ r) (idx + 1) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h.le, Nat.div_eq_of_lt (Nat.lt_succ_self idx),
      Nat.div_eq_of_lt (Nat.lt_of_succ_lt h)]

/-- Checks whether the first `m` base-`base` digits of `idx` are strictly increasing. -/
def isStrictTuple (base m idx : ℕ) : Bool :=
  (List.range (m - 1)).all fun r ↦ decide (tupleDigit base idx r < tupleDigit base idx (r + 1))

lemma isStrictTuple_def (base m idx : ℕ) :
    isStrictTuple base m idx =
      (List.range (m - 1)).all fun r ↦
        decide (tupleDigit base idx r < tupleDigit base idx (r + 1)) := rfl

@[simp, grind =] theorem isStrictTuple_eq_true_iff {base m idx : ℕ} :
    isStrictTuple base m idx = true ↔
      ∀ r, r + 1 < m → tupleDigit base idx r < tupleDigit base idx (r + 1) := by
  rw [isStrictTuple_def, List.all_eq_true]
  simp only [List.mem_range, decide_eq_true_eq]
  exact ⟨fun h r hr ↦ h r (by omega), fun h r hr ↦ h r (by omega)⟩

/-- If `isStrictTuple base m idx = true`, then `r ↦ tupleDigit base idx r.1` is strictly monotone
on `Fin m`. -/
theorem strictMono_tupleDigit_of_isStrictTuple {base m idx : ℕ}
    (h : isStrictTuple base m idx = true) :
    StrictMono (fun r : Fin m ↦ tupleDigit base idx r.1) := by
  rw [isStrictTuple_eq_true_iff] at h
  intro a b hab
  have hstep : ∀ d : ℕ, a.1 + d + 1 < m →
      tupleDigit base idx a.1 < tupleDigit base idx (a.1 + d + 1) := by
    intro d; induction d with
    | zero => exact h a.1
    | succ d ih => intro hd; exact lt_trans (ih (by omega)) (h (a.1 + d + 1) hd)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  have hlt := hstep d (by omega)
  rwa [show a.1 + d + 1 = b.1 by omega] at hlt

/-- Boolean membership predicate deciding `v ∈ tupleSubset n k i idx` for `v : Fin n`. -/
def inTupleSet (k i idx v : ℕ) : Bool :=
  decide (1 ≤ k) &&
    (decide (v = i) ||
      (decide (v < i) && (List.range (k - 1)).any fun r ↦ decide (tupleDigit i idx r = v)))

lemma inTupleSet_def (k i idx v : ℕ) :
    inTupleSet k i idx v =
      (decide (1 ≤ k) &&
        (decide (v = i) ||
          (decide (v < i) &&
            (List.range (k - 1)).any fun r ↦ decide (tupleDigit i idx r = v)))) := rfl

/-- Decodes a `(k - 1)`-tuple index `idx` (base `i`) together with vertex `i` into a subset of
`Fin n` (`∅` when `k = 0`). -/
def tupleSubset (n k i idx : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ inTupleSet k i idx v.1

lemma tupleSubset_def (n k i idx : ℕ) :
    tupleSubset n k i idx = Finset.univ.filter fun v : Fin n ↦ inTupleSet k i idx v.1 := rfl

@[simp, grind =] theorem inTupleSet_eq_true_iff {n k i idx : ℕ} {v : Fin n} :
    inTupleSet k i idx v.1 = true ↔ v ∈ tupleSubset n k i idx := by
  simp [tupleSubset_def]

@[simp, grind =] theorem mem_tupleSubset_iff {n k i idx : ℕ} {v : Fin n} :
    v ∈ tupleSubset n k i idx ↔
      1 ≤ k ∧ (v.1 = i ∨ (v.1 < i ∧ ∃ r < k - 1, tupleDigit i idx r = v.1)) := by
  rw [← inTupleSet_eq_true_iff, inTupleSet_def]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]

/-- Every `tupleSubset n k i idx` is a subset of `prefixVertices n (i + 1)`. -/
theorem tupleSubset_subset_prefixVertices (n k i idx : ℕ) :
    tupleSubset n k i idx ⊆ prefixVertices n (i + 1) := fun v hv ↦ by
  rw [mem_tupleSubset_iff] at hv; rw [mem_prefixVertices_iff]
  rcases hv.2 with hvi | ⟨hvi, _⟩ <;> omega

/-- When `i < n` and `1 ≤ k`, `⟨i, hi⟩` belongs to `tupleSubset n k i idx`. -/
theorem mem_tupleSubset_self {n k i : ℕ} (hi : i < n) (hk : 1 ≤ k) (idx : ℕ) :
    ⟨i, hi⟩ ∈ tupleSubset n k i idx :=
  mem_tupleSubset_iff.mpr ⟨hk, Or.inl rfl⟩

/-- When `i < n`, `1 ≤ k`, `idx < i ^ (k - 1)`, and `isStrictTuple i (k - 1) idx = true`,
`tupleSubset n k i idx` has exact cardinality `k`. -/
theorem card_tupleSubset {n k i idx : ℕ} (hi : i < n) (hk : 1 ≤ k)
    (hidx : idx < i ^ (k - 1)) (hstrict : isStrictTuple i (k - 1) idx = true) :
    #(tupleSubset n k i idx) = k := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have heq : tupleSubset n 1 i idx = {⟨i, hi⟩} := by ext v; simp [Fin.ext_iff]
    rw [heq, Finset.card_singleton]
  · have hi_pos : 0 < i := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_pow (by omega)] at hidx; omega
    let g : Fin (k - 1) → Fin n := fun r ↦
      ⟨tupleDigit i idx r.1, (tupleDigit_lt idx r.1 hi_pos).trans hi⟩
    have hginj : Function.Injective g := fun r₁ r₂ h ↦
      (strictMono_tupleDigit_of_isStrictTuple hstrict).injective (Fin.ext_iff.mp h)
    have hsplit : tupleSubset n k i idx = insert ⟨i, hi⟩ (Finset.univ.image g) := by
      ext v
      simp only [mem_tupleSubset_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and, hk, true_and]
      refine ⟨fun h ↦ h.elim (fun hvi ↦ Or.inl (Fin.ext hvi)) ?_,
        fun h ↦ h.elim (fun hvi ↦ Or.inl (Fin.ext_iff.mp hvi)) ?_⟩
      · rintro ⟨_, r, hr, hrEq⟩; exact Or.inr ⟨⟨r, hr⟩, Fin.ext hrEq⟩
      · rintro ⟨r, rfl⟩; exact Or.inr ⟨tupleDigit_lt idx r.1 hi_pos, r.1, r.2, rfl⟩
    have hnotmem : (⟨i, hi⟩ : Fin n) ∉ Finset.univ.image g := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro r hr
      have hlt := tupleDigit_lt idx r.1 hi_pos
      have heq : (g r).1 = i := congrArg Fin.val hr
      dsimp only [g] at heq; omega
    rw [hsplit, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hginj,
      Finset.card_fin]
    omega

/-- Surjectivity of strictly-increasing `(k - 1)`-tuple parameterization: every `$k$-subset`
`S ⊆ prefixVertices n (i + 1)` containing `⟨i, hi⟩` equals `tupleSubset n k i idx` for some
`idx < i ^ (k - 1)` with `isStrictTuple i (k - 1) idx = true`. -/
theorem exists_lt_pow_tupleSubset_eq {n k i : ℕ} (hi : i < n) (hk : 1 ≤ k)
    {S : Finset (Fin n)} (hSW : S ⊆ prefixVertices n (i + 1)) (hSk : #S = k)
    (hiS : ⟨i, hi⟩ ∈ S) :
    ∃ idx < i ^ (k - 1), isStrictTuple i (k - 1) idx = true ∧ tupleSubset n k i idx = S := by
  let S' : Finset (Fin n) := S.erase ⟨i, hi⟩
  have hS'sub : S' ⊆ prefixVertices n i := by
    rw [← erase_fin_prefixVertices_succ hi]; exact Finset.erase_subset_erase _ hSW
  have hS'card : #S' = k - 1 := by rw [Finset.card_erase_of_mem hiS, hSk]
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨0, by simp, by simp [isStrictTuple_def], ?_⟩
    have hSeq : S = {⟨i, hi⟩} := by
      rw [← Finset.insert_erase hiS, show S.erase ⟨i, hi⟩ = ∅ from Finset.card_eq_zero.mp hS'card]
      rfl
    ext v; simp [hSeq, Fin.ext_iff]
  · have hi_pos : 0 < i := by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #S')
      exact Nat.pos_of_ne_zero fun h0 ↦ by have := mem_prefixVertices_iff.mp (hS'sub hv); omega
    let L : List (Fin n) := S'.sort (· ≤ ·)
    have hLlen : L.length = k - 1 := by simp [L, hS'card]
    let f : Fin (k - 1) → Fin i := fun r ↦
      ⟨(L[r.1]'(by omega)).1,
        mem_prefixVertices_iff.mp (hS'sub ((S'.mem_sort (· ≤ ·)).mp (List.getElem_mem _)))⟩
    obtain ⟨idx, hidx, hdig⟩ := exists_lt_pow_tupleDigit_eq hi_pos f
    have hpw : L.Pairwise (· < ·) := by
      have hle : L.Pairwise (· ≤ ·) := S'.pairwise_sort (· ≤ ·)
      have hnd : L.Nodup := S'.sort_nodup (· ≤ ·)
      rw [List.pairwise_iff_getElem] at hle ⊢
      intro a b ha hb hab
      have hne : L[a] ≠ L[b] := fun heq ↦ Nat.ne_of_lt hab (Fin.val_eq_of_eq
        (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq))
      exact lt_of_le_of_ne (hle a b ha hb hab) hne
    have hstrict : isStrictTuple i (k - 1) idx = true := by
      rw [isStrictTuple_eq_true_iff]; intro r hr
      rw [hdig ⟨r, by omega⟩, hdig ⟨r + 1, hr⟩]
      exact (List.pairwise_iff_getElem.mp hpw) r (r + 1) (by omega) (by omega) (Nat.lt_succ_self r)
    refine ⟨idx, hidx, hstrict, ?_⟩
    ext v; rw [mem_tupleSubset_iff]
    by_cases hvi : v = ⟨i, hi⟩
    · subst hvi; simp [hk, hiS]
    · have hvne : v.1 ≠ i := fun h ↦ hvi (Fin.ext h)
      have hvS : v ∈ S ↔ v ∈ S' := (Finset.mem_erase.trans (and_iff_right hvi)).symm
      rw [hvS, ← S'.mem_sort (· ≤ ·)]
      change (1 ≤ k ∧ (v.1 = i ∨ v.1 < i ∧ ∃ r < k - 1, tupleDigit i idx r = v.1)) ↔ v ∈ L
      simp only [hk, hvne, false_or, true_and]
      refine ⟨fun ⟨_, r, hr, hrEq⟩ ↦ ?_, fun hvL ↦ ?_⟩
      · have hget : L[r]'(by omega) = v :=
          Fin.ext (by have h1 := hdig ⟨r, hr⟩; dsimp only [f] at h1; linarith)
        exact hget ▸ List.getElem_mem _
      · obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hvL
        have hr' : r < k - 1 := by omega
        refine ⟨mem_prefixVertices_iff.mp (hS'sub ((S'.mem_sort (· ≤ ·)).mp hvL)), r, hr', ?_⟩
        rw [hdig ⟨r, hr'⟩]; exact congrArg Fin.val hget

/-- Equivalence between quantification over `$k$-subsets` `S ⊆ prefixVertices n (i + 1)`
containing `⟨i, hi⟩` and strictly-increasing `(k - 1)`-tuple indices `idx < i ^ (k - 1)`. -/
theorem forall_kSubset_mem_iff_forall_tupleSubset {n k i : ℕ} (hi : i < n) (hk : 1 ≤ k)
    (P : Finset (Fin n) → Prop) :
    (∀ S ⊆ prefixVertices n (i + 1), #S = k → ⟨i, hi⟩ ∈ S → P S) ↔
      ∀ idx < i ^ (k - 1), isStrictTuple i (k - 1) idx = true → P (tupleSubset n k i idx) := by
  refine ⟨fun h idx hidx hstrict ↦ h _ (tupleSubset_subset_prefixVertices n k i idx)
      (card_tupleSubset hi hk hidx hstrict) (mem_tupleSubset_self hi hk idx),
    fun h S hSW hSk hiS ↦ ?_⟩
  obtain ⟨idx, hidx, hstrict, rfl⟩ := exists_lt_pow_tupleSubset_eq hi hk hSW hSk hiS
  exact h idx hidx hstrict

end SingleVertexCriterion

/-! ### Budgeted Iterative `$k$-Extension` Algorithm (`computeExtKBudgeted`) -/

section BudgetedAlgorithm

/-- Tests whether the `I.1`-bit characteristic vector `candBits` passes the single-vertex
extension criterion at vertex `i` with tuple-iteration budget `B` against `I : FinHypergraph`. -/
def extKTestCand (k B i : ℕ) (I : FinHypergraph) (candBits : List Bool) : Bool :=
  if k = 0 then true
  else
    let limit := powCap i (k - 1) B
    decide (limit ≤ B) &&
      (List.range limit).all fun idx ↦
        !(isStrictTuple i (k - 1) idx) ||
          (List.range #I.2).any fun fIdx ↦
            (List.range I.1).all fun v ↦
              !(inTupleSet k i idx v) ||
                (candBits.getD v false ==
                  ((sortedHyperedges I.2).flatMap encodeFinsetBits).getD
                    (fIdx * I.1 + v) false)

lemma extKTestCand_def (k B i : ℕ) (I : FinHypergraph) (candBits : List Bool) :
    extKTestCand k B i I candBits =
      if k = 0 then true
      else
        let limit := powCap i (k - 1) B
        decide (limit ≤ B) &&
          (List.range limit).all fun idx ↦
            !(isStrictTuple i (k - 1) idx) ||
              (List.range #I.2).any fun fIdx ↦
                (List.range I.1).all fun v ↦
                  !(inTupleSet k i idx v) ||
                    (candBits.getD v false ==
                      ((sortedHyperedges I.2).flatMap encodeFinsetBits).getD
                        (fIdx * I.1 + v) false) := rfl

private lemma extKTestCand_sound {k B i : ℕ} {I : FinHypergraph} (hi : i < I.1)
    {E E_cand : Finset (Fin I.1)} {candBits : List Bool}
    (hCandBits : decodeFinsetBits I.1 candBits = E_cand)
    (hE : IsKCompatibleOn k (prefixVertices I.1 i) (I.2.trace (prefixVertices I.1 i)) E)
    (hCandSub : E_cand ⊆ prefixVertices I.1 (i + 1))
    (hCandErase : E_cand.erase ⟨i, hi⟩ = E)
    (hTest : extKTestCand k B i I candBits = true) :
    IsKCompatibleOn k (prefixVertices I.1 (i + 1)) (I.2.trace (prefixVertices I.1 (i + 1)))
      E_cand := by
  rw [isKCompatibleOn_succ_iff_mem hi hE hCandSub hCandErase]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro S _ hS0 hiS; exact absurd ⟨S, hS0, hiS⟩ (not_exists_card_zero_mem hi)
  · have hk0 : k ≠ 0 := by omega
    rw [extKTestCand_def] at hTest; simp only [hk0, ↓reduceIte] at hTest
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at hTest
    rcases hTest with ⟨hlim, hall⟩
    have hpow_le : i ^ (k - 1) ≤ B := by
      rw [powCap_eq_min_pow] at hlim
      rcases le_or_gt (i ^ (k - 1)) (B + 1) with hle | hgt
      · rwa [min_eq_left hle] at hlim
      · rw [min_eq_right hgt.le] at hlim; omega
    have hlim_eq : powCap i (k - 1) B = i ^ (k - 1) := by
      rw [powCap_eq_min_pow, min_eq_left (hpow_le.trans (Nat.le_succ B))]
    rw [forall_kSubset_mem_iff_forall_tupleSubset hi hk]
    intro idx hidx hstrict
    obtain (hns | ⟨fIdx, hfIdx, hmatch⟩) := hall idx (hlim_eq ▸ hidx)
    · rw [hstrict] at hns; cases hns
    · have hfIdx' : fIdx < (sortedHyperedges I.2).length := by
        rw [length_sortedHyperedges]; exact hfIdx
      refine ⟨(sortedHyperedges I.2)[fIdx]'hfIdx',
        mem_sortedHyperedges_iff.mp (List.getElem_mem hfIdx'), ?_⟩
      ext v; simp only [Finset.mem_inter]; refine and_congr_left fun hv ↦ ?_
      have hv_in : inTupleSet k i idx v.1 = true := inTupleSet_eq_true_iff.mpr hv
      obtain (hnot | hbit) := hmatch v.1 v.2
      · rw [hv_in] at hnot; cases hnot
      · have hIbit := getD_hyperedgeBits I hfIdx v
        rw [← hCandBits, mem_decodeFinsetBits_iff, hbit, hIbit, decide_eq_true_eq]

private lemma extKTestCand_complete {k B i : ℕ} {I : FinHypergraph} (hi : i < I.1)
    (hPow : i ^ (k - 1) ≤ B) {E_cand : Finset (Fin I.1)} {candBits : List Bool}
    (hCandBits : decodeFinsetBits I.1 candBits = E_cand)
    (hCand : E_cand ∈ kExtensionOn k (prefixVertices I.1 (i + 1))
      (I.2.trace (prefixVertices I.1 (i + 1)))) :
    extKTestCand k B i I candBits = true := by
  by_cases hk0 : k = 0
  · subst hk0; rw [extKTestCand_def]; rfl
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hlim_eq : powCap i (k - 1) B = i ^ (k - 1) := by
    rw [powCap_eq_min_pow, min_eq_left (hPow.trans (Nat.le_succ B))]
  rw [extKTestCand_def]; simp only [hk0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
    beq_iff_eq]
  refine ⟨hlim_eq ▸ hPow, fun idx hidx ↦ ?_⟩
  by_cases hstrict : isStrictTuple i (k - 1) idx = true
  · right
    let S := tupleSubset I.1 k i idx
    have hSW : S ⊆ prefixVertices I.1 (i + 1) := tupleSubset_subset_prefixVertices I.1 k i idx
    have hSk : #S = k := card_tupleSubset hi hk (hlim_eq ▸ hidx) hstrict
    obtain ⟨F, hF, hEF⟩ := (mem_kExtensionOn_iff_forall.mp hCand).2 S hSW hSk
    obtain ⟨A, hA, hFA⟩ := Finset.mem_trace.mp hF
    obtain ⟨fIdx, hfIdx, rfl⟩ := List.getElem_of_mem (mem_sortedHyperedges_iff.mpr hA)
    have hfIdx' : fIdx < #I.2 := by rwa [← length_sortedHyperedges]
    refine ⟨fIdx, hfIdx', fun v hv ↦ ?_⟩
    by_cases hvS : inTupleSet k i idx v = true
    · right
      have hvMem : (⟨v, hv⟩ : Fin I.1) ∈ S := inTupleSet_eq_true_iff.mp hvS
      have hSub : (⟨v, hv⟩ : Fin I.1) ∈ E_cand ↔ (⟨v, hv⟩ : Fin I.1) ∈ F := by
        simpa [Finset.mem_inter, hvMem] using Finset.ext_iff.mp hEF ⟨v, hv⟩
      have hSubA : (⟨v, hv⟩ : Fin I.1) ∈ E_cand ↔
          (⟨v, hv⟩ : Fin I.1) ∈ (sortedHyperedges I.2)[fIdx] := by
        rw [hSub, ← hFA, Finset.mem_inter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSW hvMem, h⟩⟩
      have hL : candBits.getD v false = true ↔ (⟨v, hv⟩ : Fin I.1) ∈ E_cand := by
        rw [← hCandBits, mem_decodeFinsetBits_iff]
      have hR := getD_hyperedgeBits I hfIdx' ⟨v, hv⟩
      rw [Bool.eq_iff_iff, hL, hR, decide_eq_true_eq]
      exact hSubA
    · exact Or.inl (Bool.eq_false_iff.mpr hvS)
  · exact Or.inl (Bool.eq_false_iff.mpr hstrict)

/-- Decodes `rawM` candidate `n`-bit rows packed in `rawBits` into a deduplicated hyperedge
family over `Fin n`. -/
def rawHyperedges (n rawM : ℕ) (rawBits : List Bool) : Finset (Finset (Fin n)) :=
  ((List.range rawM).map fun j ↦
    decodeFinsetBits n ((List.range n).map fun i ↦ rawBits.getD (j * n + i) false)).toFinset

lemma rawHyperedges_def (n rawM : ℕ) (rawBits : List Bool) :
    rawHyperedges n rawM rawBits =
      ((List.range rawM).map fun j ↦
        decodeFinsetBits n
          ((List.range n).map fun i ↦ rawBits.getD (j * n + i) false)).toFinset := rfl

private lemma mem_rawHyperedges_iff {n rawM : ℕ} {rawBits : List Bool} {E : Finset (Fin n)} :
    E ∈ rawHyperedges n rawM rawBits ↔
      ∃ j < rawM,
        decodeFinsetBits n ((List.range n).map fun i ↦ rawBits.getD (j * n + i) false) = E := by
  simp only [rawHyperedges_def, List.mem_toFinset, List.mem_map, List.mem_range]

private lemma mem_rawHyperedges_iff_getD {n rawM : ℕ} {rawBits : List Bool}
    {E : Finset (Fin n)} :
    E ∈ rawHyperedges n rawM rawBits ↔
      ∃ j < rawM, ∀ i : Fin n, (i ∈ E ↔ rawBits.getD (j * n + i.1) false = true) := by
  rw [mem_rawHyperedges_iff]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  rw [Finset.ext_iff]; refine forall_congr' fun i ↦ ?_
  rw [mem_decodeFinsetBits_iff, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [i.2])]
  simp only [List.getElem_map, List.getElem_range, Option.getD_some]
  exact ⟨fun h ↦ ⟨h.mpr, h.mp⟩, fun h ↦ ⟨h.mpr, h.mp⟩⟩

private lemma card_rawHyperedges_le (n rawM : ℕ) (rawBits : List Bool) :
    #(rawHyperedges n rawM rawBits) ≤ rawM := by
  rw [rawHyperedges_def]; exact (List.toFinset_card_le _).trans (by simp)

/-- Initial hyperedge family for `computeExtKBudgeted`: restricts up to `min (#I.2) B` hyperedges
of `I.2` onto `prefixVertices I.1 k` when `k ≤ I.1`, and builds `{∅}` capped at `B` rows when
`I.1 < k`. -/
def extKInit (k B : ℕ) (I : FinHypergraph) : Finset (Finset (Fin I.1)) :=
  if k ≤ I.1 then
    let rawM := min (#I.2) B
    let I_bits := (sortedHyperedges I.2).flatMap encodeFinsetBits
    let rawBits := (List.range rawM).flatMap fun j ↦
      (List.range I.1).map fun v ↦ decide (v < k) && I_bits.getD (j * I.1 + v) false
    rawHyperedges I.1 rawM rawBits
  else
    rawHyperedges I.1 (min 1 B) []

lemma extKInit_def (k B : ℕ) (I : FinHypergraph) :
    extKInit k B I =
      if k ≤ I.1 then
        let rawM := min (#I.2) B
        let I_bits := (sortedHyperedges I.2).flatMap encodeFinsetBits
        let rawBits := (List.range rawM).flatMap fun j ↦
          (List.range I.1).map fun v ↦ decide (v < k) && I_bits.getD (j * I.1 + v) false
        rawHyperedges I.1 rawM rawBits
      else rawHyperedges I.1 (min 1 B) [] := rfl

private lemma card_extKInit_le (k B : ℕ) (I : FinHypergraph) : #(extKInit k B I) ≤ B := by
  rw [extKInit_def]; split_ifs
  · exact (card_rawHyperedges_le _ _ _).trans (min_le_right _ _)
  · exact (card_rawHyperedges_le _ _ _).trans (min_le_right _ _)

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.add_one_mul]; omega),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma flatMap_ite_eq_filter_flatMap {α β : Type*} (L : List α) (p : α → Bool)
    (f : α → List β) :
    (L.flatMap fun x ↦ if p x then f x else []) = (L.filter p).flatMap f := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filter_cons]
    cases hpx : p x
    · simpa [hpx] using ih
    · simp [List.flatMap_cons, ih]

private lemma row_flatMap_range (m : ℕ) (L : List ℕ) (f : ℕ → List Bool)
    (hf : ∀ c, (f c).length = m) {r : ℕ} (hr : r < L.length) :
    ((List.range m).map fun v ↦ (L.flatMap f).getD (r * m + v) false) = f (L[r]'hr) := by
  refine List.ext_getElem (by simp [hf]) fun v hv1 _ ↦ ?_
  simp only [List.length_map, List.length_range] at hv1
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, getElem?_flatMap_const hf L r v hv1,
    List.getElem?_eq_getElem hr, Option.bind_some,
    List.getElem?_eq_getElem (by rw [hf]; exact hv1), Option.getD_some]

private lemma extKInit_subset (k B : ℕ) (I : FinHypergraph) :
    extKInit k B I ⊆
      kExtensionOn k (prefixVertices I.1 (if k ≤ I.1 then k else 0))
        (I.2.trace (prefixVertices I.1 (if k ≤ I.1 then k else 0))) := by
  rw [extKInit_def]
  by_cases hk : k ≤ I.1 <;> simp only [hk, ↓reduceIte]
  · intro E hE
    rw [kExtensionOn_prefixVertices_eq_self hk]
    rw [mem_rawHyperedges_iff] at hE
    obtain ⟨j, hj, rfl⟩ := hE
    have hjI : j < #I.2 := lt_of_lt_of_le hj (min_le_left _ _)
    have hj' : j < (sortedHyperedges I.2).length := by rw [length_sortedHyperedges]; exact hjI
    refine Finset.mem_trace.mpr ⟨(sortedHyperedges I.2)[j]'hj',
      mem_sortedHyperedges_iff.mp (List.getElem_mem hj'), ?_⟩
    let rowFn : ℕ → List Bool := fun j' ↦ (List.range I.1).map fun u ↦
      decide (u < k) && ((sortedHyperedges I.2).flatMap encodeFinsetBits).getD (j' * I.1 + u)
        false
    have hrow := row_flatMap_range I.1 (List.range (min (#I.2) B)) rowFn
      (fun _ ↦ by simp [rowFn]) (by rw [List.length_range]; exact hj)
    rw [List.getElem_range] at hrow
    rw [hrow]; ext v
    rw [Finset.mem_inter, mem_prefixVertices_iff, mem_decodeFinsetBits_iff]
    dsimp only [rowFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [v.2])]
    simp only [List.getElem_map, List.getElem_range, Option.getD_some, Bool.and_eq_true,
      decide_eq_true_eq]
    rw [getD_hyperedgeBits I hjI v, decide_eq_true_eq, and_comm]
  · rw [kExtensionOn_prefixVertices_zero_of_one_le (by omega)]
    intro E hE
    rw [mem_rawHyperedges_iff_getD] at hE
    obtain ⟨_, _, hbits⟩ := hE
    rw [Finset.mem_singleton]; ext v; simp [hbits v]

private lemma extKInit_eq_of_le {k B : ℕ} {I : FinHypergraph} (hI : #I.2 ≤ B) (h1B : 1 ≤ B) :
    extKInit k B I =
      kExtensionOn k (prefixVertices I.1 (if k ≤ I.1 then k else 0))
        (I.2.trace (prefixVertices I.1 (if k ≤ I.1 then k else 0))) := by
  refine Finset.Subset.antisymm (extKInit_subset k B I) ?_
  rw [extKInit_def]
  by_cases hk : k ≤ I.1 <;> simp only [hk, ↓reduceIte]
  · rw [kExtensionOn_prefixVertices_eq_self hk]
    have hmin : min (#I.2) B = #I.2 := min_eq_left hI
    intro E hE
    obtain ⟨A, hA, rfl⟩ := Finset.mem_trace.mp hE
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_sortedHyperedges_iff.mpr hA)
    have hjI : j < #I.2 := by rwa [← length_sortedHyperedges]
    rw [mem_rawHyperedges_iff, hmin]; refine ⟨j, hjI, ?_⟩
    let rowFn : ℕ → List Bool := fun j' ↦ (List.range I.1).map fun u ↦
      decide (u < k) && ((sortedHyperedges I.2).flatMap encodeFinsetBits).getD (j' * I.1 + u)
        false
    have hrow := row_flatMap_range I.1 (List.range #I.2) rowFn
      (fun _ ↦ by simp [rowFn]) (by rw [List.length_range]; exact hjI)
    rw [List.getElem_range] at hrow; rw [hrow]; ext v
    rw [mem_decodeFinsetBits_iff, Finset.mem_inter, mem_prefixVertices_iff]
    dsimp only [rowFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [v.2])]
    simp only [List.getElem_map, List.getElem_range, Option.getD_some, Bool.and_eq_true,
      decide_eq_true_eq]
    rw [getD_hyperedgeBits I hjI v, decide_eq_true_eq, and_comm]
  · rw [kExtensionOn_prefixVertices_zero_of_one_le (by omega)]
    intro E hE
    rw [Finset.mem_singleton.mp hE, mem_rawHyperedges_iff_getD]
    exact ⟨0, by rw [min_eq_left h1B]; omega, fun v ↦ by simp⟩

/-- Single vertex-extension iteration step at vertex `i` for `computeExtKBudgeted`. -/
def extKStep (k B i : ℕ) (I : FinHypergraph) (cur : Finset (Finset (Fin I.1))) :
    Finset (Finset (Fin I.1)) :=
  if i < I.1 then
    let curBits := (sortedHyperedges cur).flatMap encodeFinsetBits
    let candBits (c : ℕ) : List Bool :=
      (List.range I.1).map fun v ↦
        if v = i then decide (c % 2 = 1) else curBits.getD ((c / 2) * I.1 + v) false
    let passes (c : ℕ) : Bool := extKTestCand k B i I (candBits c)
    let passCount := ((List.range (2 * #cur)).filter passes).length
    let nextBits := (List.range (2 * #cur)).flatMap fun c ↦ if passes c then candBits c else []
    rawHyperedges I.1 (min passCount B) nextBits
  else cur

lemma extKStep_def (k B i : ℕ) (I : FinHypergraph) (cur : Finset (Finset (Fin I.1))) :
    extKStep k B i I cur =
      if i < I.1 then
        let curBits := (sortedHyperedges cur).flatMap encodeFinsetBits
        let candBits (c : ℕ) : List Bool :=
          (List.range I.1).map fun v ↦
            if v = i then decide (c % 2 = 1) else curBits.getD ((c / 2) * I.1 + v) false
        let passes (c : ℕ) : Bool := extKTestCand k B i I (candBits c)
        let passCount := ((List.range (2 * #cur)).filter passes).length
        let nextBits := (List.range (2 * #cur)).flatMap fun c ↦ if passes c then candBits c else []
        rawHyperedges I.1 (min passCount B) nextBits
      else cur := rfl

private lemma card_extKStep_le {k B i : ℕ} {I : FinHypergraph}
    {cur : Finset (Finset (Fin I.1))} (hB : #cur ≤ B) :
    #(extKStep k B i I cur) ≤ B := by
  rw [extKStep_def]; split_ifs
  · exact (card_rawHyperedges_le _ _ _).trans (min_le_right _ _)
  · exact hB

private lemma decodeFinsetBits_candBits {n : ℕ} {H : Finset (Finset (Fin n))} {i : ℕ}
    (hi : i < n) {c : ℕ} (hc : c < 2 * #H)
    (hEsub : ∀ E ∈ H, E ⊆ prefixVertices n i) :
    let curBits := (sortedHyperedges H).flatMap encodeFinsetBits
    let candBits := (List.range n).map fun v ↦
      if v = i then decide (c % 2 = 1) else curBits.getD ((c / 2) * n + v) false
    let hj : c / 2 < #H := Nat.div_lt_of_lt_mul hc
    let hj' : c / 2 < (sortedHyperedges H).length := by rw [length_sortedHyperedges]; exact hj
    let E := (sortedHyperedges H)[c / 2]'hj'
    decodeFinsetBits n candBits = if c % 2 = 1 then insert ⟨i, hi⟩ E else E := by
  intro curBits candBits hj hj' E
  have hE : E ⊆ prefixVertices n i := hEsub E (mem_sortedHyperedges_iff.mp (List.getElem_mem hj'))
  ext v; rw [mem_decodeFinsetBits_iff]; dsimp only [candBits]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [v.2])]
  simp only [List.getElem_map, List.getElem_range, Option.getD_some]
  by_cases hvi : v.1 = i
  · have hvEq : v = ⟨i, hi⟩ := Fin.ext hvi
    subst hvEq
    have hnot : (⟨i, hi⟩ : Fin n) ∉ E := fun hmem ↦ fin_notMem_prefixVertices hi (hE hmem)
    split_ifs with hmod <;> simp [hnot, hmod]
  · have hvNe : v ≠ ⟨i, hi⟩ := fun h ↦ hvi (Fin.ext_iff.mp h)
    have hcurBit := getD_hyperedgeBits ⟨n, H⟩ hj v
    simp only [hvi, ↓reduceIte]; dsimp only [curBits] at *; rw [hcurBit, decide_eq_true_eq]
    split_ifs <;> simp [E, Finset.mem_insert, hvNe]

private lemma extKStep_subset {k B i : ℕ} {I : FinHypergraph} {H : Finset (Finset (Fin I.1))}
    (hi : i < I.1)
    (hSub : H ⊆ kExtensionOn k (prefixVertices I.1 i) (I.2.trace (prefixVertices I.1 i))) :
    extKStep k B i I H ⊆
      kExtensionOn k (prefixVertices I.1 (i + 1)) (I.2.trace (prefixVertices I.1 (i + 1))) := by
  rw [extKStep_def]; simp only [hi, ↓reduceIte]
  intro E_cand hE_cand
  rw [mem_rawHyperedges_iff] at hE_cand
  obtain ⟨r, hr, rfl⟩ := hE_cand
  let curBits := (sortedHyperedges H).flatMap encodeFinsetBits
  let candBits (c : ℕ) : List Bool :=
    (List.range I.1).map fun v ↦
      if v = i then decide (c % 2 = 1) else curBits.getD ((c / 2) * I.1 + v) false
  let passes (c : ℕ) : Bool := extKTestCand k B i I (candBits c)
  let L' := (List.range (2 * #H)).filter passes
  have hrL' : r < L'.length := lt_of_lt_of_le hr (min_le_left _ _)
  rw [flatMap_ite_eq_filter_flatMap,
    row_flatMap_range I.1 L' candBits (fun _ ↦ by simp [candBits]) hrL']
  have hcMem := List.getElem_mem hrL'
  rw [List.mem_filter, List.mem_range] at hcMem
  rcases hcMem with ⟨hcLt, hPass⟩
  have hj : L'[r] / 2 < #H := Nat.div_lt_of_lt_mul hcLt
  have hj' : L'[r] / 2 < (sortedHyperedges H).length := by rw [length_sortedHyperedges]; exact hj
  let E := (sortedHyperedges H)[L'[r] / 2]'hj'
  have hEcomp : IsKCompatibleOn k (prefixVertices I.1 i) (I.2.trace (prefixVertices I.1 i)) E :=
    isKCompatibleOn_iff.mpr (mem_kExtensionOn_iff.mp
      (hSub (mem_sortedHyperedges_iff.mp (List.getElem_mem hj'))))
  have hDec := decodeFinsetBits_candBits hi hcLt (fun F hF ↦ subset_of_mem_kExtensionOn (hSub hF))
  have hCandSub : decodeFinsetBits I.1 (candBits (L'[r])) ⊆ prefixVertices I.1 (i + 1) := by
    rw [hDec]; split_ifs
    · exact Finset.insert_subset_iff.mpr
        ⟨mem_prefixVertices_iff.mpr (Nat.lt_succ_self i),
          hEcomp.1.trans (prefixVertices_mono (Nat.le_succ i))⟩
    · exact hEcomp.1.trans (prefixVertices_mono (Nat.le_succ i))
  have hCandErase : (decodeFinsetBits I.1 (candBits (L'[r]))).erase ⟨i, hi⟩ = E := by
    rw [hDec]
    have hnot : (⟨i, hi⟩ : Fin I.1) ∉ E := fun hmem ↦ fin_notMem_prefixVertices hi (hEcomp.1 hmem)
    split_ifs <;> [exact Finset.erase_insert hnot; exact Finset.erase_eq_of_notMem hnot]
  exact mem_kExtensionOn_iff.mpr (isKCompatibleOn_iff.mp
    (extKTestCand_sound hi rfl hEcomp hCandSub hCandErase hPass))

private lemma extKStep_eq_of_le {k B i : ℕ} {I : FinHypergraph} {H : Finset (Finset (Fin I.1))}
    (hi : i < I.1) (hPow : i ^ (k - 1) ≤ B)
    (hTwoCur : 2 * #(kExtensionOn k (prefixVertices I.1 i)
      (I.2.trace (prefixVertices I.1 i))) ≤ B)
    (hEq : H = kExtensionOn k (prefixVertices I.1 i) (I.2.trace (prefixVertices I.1 i))) :
    extKStep k B i I H =
      kExtensionOn k (prefixVertices I.1 (i + 1)) (I.2.trace (prefixVertices I.1 (i + 1))) := by
  subst hEq
  refine Finset.Subset.antisymm (extKStep_subset hi Finset.Subset.rfl) ?_
  rw [extKStep_def]; simp only [hi, ↓reduceIte]
  let H₀ := kExtensionOn k (prefixVertices I.1 i) (I.2.trace (prefixVertices I.1 i))
  let curBits := (sortedHyperedges H₀).flatMap encodeFinsetBits
  let candBits (c : ℕ) : List Bool :=
    (List.range I.1).map fun v ↦
      if v = i then decide (c % 2 = 1) else curBits.getD ((c / 2) * I.1 + v) false
  let passes (c : ℕ) : Bool := extKTestCand k B i I (candBits c)
  let L' := (List.range (2 * #H₀)).filter passes
  have hlen : (List.range (2 * #H₀)).length ≤ B := by rw [List.length_range]; exact hTwoCur
  have hmin : min L'.length B = L'.length :=
    min_eq_left ((List.length_filter_le _ _).trans hlen)
  intro E_cand hE_cand
  have hEerase : E_cand.erase ⟨i, hi⟩ ∈ H₀ := erase_mem_kExtensionOn_of_mem_succ hi hE_cand
  obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem (mem_sortedHyperedges_iff.mpr hEerase)
  have hjH : j < #H₀ := by rwa [← length_sortedHyperedges]
  let b : ℕ := if (⟨i, hi⟩ : Fin I.1) ∈ E_cand then 1 else 0
  let c : ℕ := 2 * j + b
  have hcLt : c < 2 * #H₀ := by dsimp only [c, b]; split_ifs <;> omega
  have hcDiv : c / 2 = j := by dsimp only [c, b]; split_ifs <;> omega
  have hDec : decodeFinsetBits I.1 (candBits c) = E_cand := by
    rw [decodeFinsetBits_candBits hi hcLt (fun F hF ↦ subset_of_mem_kExtensionOn hF)]
    have hGet : (sortedHyperedges H₀)[c / 2]'(by rw [length_sortedHyperedges]; exact hcDiv ▸ hjH) =
        E_cand.erase ⟨i, hi⟩ := by rw [← hjEq]; congr 1
    rw [hGet]
    by_cases hiE : (⟨i, hi⟩ : Fin I.1) ∈ E_cand
    · have hc1 : c % 2 = 1 := by dsimp only [c, b]; simp only [hiE, ↓reduceIte]; omega
      simp only [hc1, ↓reduceIte, Finset.insert_erase hiE]
    · have hc0 : c % 2 ≠ 1 := by dsimp only [c, b]; simp only [hiE, ↓reduceIte]; omega
      simp only [hc0, ↓reduceIte, Finset.erase_eq_of_notMem hiE]
  have hPass : passes c = true := extKTestCand_complete hi hPow hDec hE_cand
  obtain ⟨r, hr, hrEq⟩ := List.getElem_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hcLt, hPass⟩)
  rw [mem_rawHyperedges_iff, hmin]; refine ⟨r, hr, ?_⟩
  rw [flatMap_ite_eq_filter_flatMap,
    row_flatMap_range I.1 L' candBits (fun _ ↦ by simp [candBits]) hr, hrEq]
  exact hDec

/-- Runs `t` vertex-extension steps starting from `extKInit k B I` at
`i₀ = if k ≤ I.1 then k else 0`. -/
def extKIter (k B : ℕ) (I : FinHypergraph) : ℕ → Finset (Finset (Fin I.1))
  | 0 => extKInit k B I
  | t + 1 => extKStep k B ((if k ≤ I.1 then k else 0) + t) I (extKIter k B I t)

lemma extKIter_def (k B : ℕ) (I : FinHypergraph) (t : ℕ) :
    extKIter k B I t =
      match t with
      | 0 => extKInit k B I
      | t + 1 => extKStep k B ((if k ≤ I.1 then k else 0) + t) I (extKIter k B I t) := by
  cases t <;> rfl

lemma extKIter_zero (k B : ℕ) (I : FinHypergraph) :
    extKIter k B I 0 = extKInit k B I := rfl

lemma extKIter_succ (k B : ℕ) (I : FinHypergraph) (t : ℕ) :
    extKIter k B I (t + 1) =
      extKStep k B ((if k ≤ I.1 then k else 0) + t) I (extKIter k B I t) := rfl

private lemma card_extKIter_le (k B : ℕ) (I : FinHypergraph) (t : ℕ) : #(extKIter k B I t) ≤ B := by
  induction t with
  | zero => exact card_extKInit_le k B I
  | succ t ih => exact card_extKStep_le ih

private theorem extKIter_subset (k B : ℕ) (I : FinHypergraph) :
    ∀ t ≤ I.1 - (if k ≤ I.1 then k else 0),
      extKIter k B I t ⊆
        kExtensionOn k (prefixVertices I.1 ((if k ≤ I.1 then k else 0) + t))
          (I.2.trace (prefixVertices I.1 ((if k ≤ I.1 then k else 0) + t)))
  | 0, _ => by rw [extKIter_zero, Nat.add_zero]; exact extKInit_subset k B I
  | t + 1, ht => by
    have hi : (if k ≤ I.1 then k else 0) + t < I.1 := by split_ifs at ht ⊢ <;> omega
    have hStep := extKStep_subset (k := k) (B := B) hi (extKIter_subset k B I t (by omega))
    rwa [extKIter_succ, ← Nat.add_assoc]

private theorem extKIter_eq_of_le {k B : ℕ} {I : FinHypergraph}
    (hI : #I.2 ≤ B) (h1B : 1 ≤ B) (hPow : (I.1 + 1) ^ (k - 1) ≤ B)
    (hTwoCur : ∀ i < I.1, 2 * #(kExtensionOn k (prefixVertices I.1 i)
      (I.2.trace (prefixVertices I.1 i))) ≤ B) :
    ∀ t ≤ I.1 - (if k ≤ I.1 then k else 0),
      extKIter k B I t =
        kExtensionOn k (prefixVertices I.1 ((if k ≤ I.1 then k else 0) + t))
          (I.2.trace (prefixVertices I.1 ((if k ≤ I.1 then k else 0) + t)))
  | 0, _ => by rw [extKIter_zero, Nat.add_zero]; exact extKInit_eq_of_le hI h1B
  | t + 1, ht => by
    have hi : (if k ≤ I.1 then k else 0) + t < I.1 := by split_ifs at ht ⊢ <;> omega
    have hStep := extKStep_eq_of_le (k := k) (B := B) hi
      ((Nat.pow_le_pow_left (by omega) _).trans hPow) (hTwoCur _ hi)
      (extKIter_eq_of_le hI h1B hPow hTwoCur t (by omega))
    rwa [extKIter_succ, ← Nat.add_assoc]

/-- Budgeted incremental algorithm computing an approximation of `kExtension k I.2` with
candidate-list and tuple-iteration budget `B`, starting at `i₀ = if k ≤ I.1 then k else 0` and
deduplicating at every step via `finHypergraphOfRawBits`. -/
def computeExtKBudgeted (k B : ℕ) (I : FinHypergraph) : FinHypergraph :=
  ⟨I.1, extKIter k B I (I.1 - (if k ≤ I.1 then k else 0))⟩

lemma computeExtKBudgeted_def (k B : ℕ) (I : FinHypergraph) :
    computeExtKBudgeted k B I = ⟨I.1, extKIter k B I (I.1 - (if k ≤ I.1 then k else 0))⟩ := rfl

@[simp] theorem computeExtKBudgeted_fst (k B : ℕ) (I : FinHypergraph) :
    (computeExtKBudgeted k B I).1 = I.1 := rfl

theorem card_computeExtKBudgeted_snd_le (k B : ℕ) (I : FinHypergraph) :
    #(computeExtKBudgeted k B I).2 ≤ B :=
  card_extKIter_le k B I _

/-- **Unconditional soundness**: for every `k, B : ℕ` and `I : FinHypergraph`, every hyperedge
produced by `computeExtKBudgeted k B I` belongs to `kExtension k I.2`. -/
theorem computeExtKBudgeted_snd_subset (k B : ℕ) (I : FinHypergraph) :
    (computeExtKBudgeted k B I).2 ⊆ kExtension k I.2 := by
  have hSub := extKIter_subset k B I (I.1 - (if k ≤ I.1 then k else 0)) le_rfl
  have hEnd : (if k ≤ I.1 then k else 0) + (I.1 - (if k ≤ I.1 then k else 0)) = I.1 := by
    split_ifs <;> omega
  rwa [hEnd, prefixVertices_self, Finset.trace_univ, ← kExtension_def] at hSub

/-- **Exactness under `vcDim < k`**: whenever `I.2.vcDim < k` and `(I.1 + 1) ^ k + 2 ^ k ≤ B`,
`computeExtKBudgeted k B I` computes `kExtension k I.2` exactly. -/
theorem computeExtKBudgeted_snd_eq {k B : ℕ} {I : FinHypergraph} (hvc : I.2.vcDim < k)
    (hB : (I.1 + 1) ^ k + 2 ^ k ≤ B) :
    (computeExtKBudgeted k B I).2 = kExtension k I.2 := by
  have hk1 : 1 ≤ k := Nat.lt_of_le_of_lt (Nat.zero_le _) hvc
  have hpow : (I.1 + 1) ^ (k - 1) ≤ (I.1 + 1) ^ k :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le k 1)
  have hI : #I.2 ≤ B := by
    have h1 := card_le_pow_pred_of_vcDim_lt hvc; rw [Fintype.card_fin] at h1
    exact (h1.trans hpow).trans ((Nat.le_add_right _ _).trans hB)
  have h1B : 1 ≤ B := by have := Nat.one_le_pow k 2 (by omega); omega
  have hTwo : ∀ i < I.1, 2 * #(kExtensionOn k (prefixVertices I.1 i)
      (I.2.trace (prefixVertices I.1 i))) ≤ B := fun i _ ↦ by
    have htr : (I.2.trace (prefixVertices I.1 i)).vcDim < k :=
      (Finset.vcDim_trace_le I.2 _).trans_lt hvc
    have hcard : #(kExtensionOn k (prefixVertices I.1 i) (I.2.trace (prefixVertices I.1 i))) ≤
        (I.1 + 1) ^ (k - 1) := by
      rw [kExtensionOn_trace]
      exact (card_kExtensionOn_le_pow_pred_of_vcDim_lt htr).trans (Nat.pow_le_pow_left
        (by rw [card_prefixVertices]; exact Nat.add_le_add_right (min_le_right _ _) 1) _)
    have hmul : 2 * (I.1 + 1) ^ (k - 1) ≤ (I.1 + 1) ^ k + 2 ^ k := by
      rcases Nat.eq_zero_or_pos I.1 with h0 | hpos
      · have h2k : 2 ≤ 2 ^ k := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) hk1)
        simp [h0]; omega
      · calc 2 * (I.1 + 1) ^ (k - 1) ≤ (I.1 + 1) * (I.1 + 1) ^ (k - 1) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (I.1 + 1) ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk1]
        _ ≤ (I.1 + 1) ^ k + 2 ^ k := Nat.le_add_right _ _
    omega
  have hEq := extKIter_eq_of_le hI h1B (hpow.trans ((Nat.le_add_right _ _).trans hB)) hTwo _ le_rfl
  have hEnd : (if k ≤ I.1 then k else 0) + (I.1 - (if k ≤ I.1 then k else 0)) = I.1 := by
    split_ifs <;> omega
  rwa [hEnd, prefixVertices_self, Finset.trace_univ, ← kExtension_def] at hEq

/-- **Unconditional exactness under exponential budget**: for every `k : ℕ` and `I : FinHypergraph`
(without any `vcDim` bound), whenever `2 * 2 ^ I.1 + (I.1 + 1) ^ k ≤ B`,
`(computeExtKBudgeted k B I).2 = kExtension k I.2`. -/
theorem computeExtKBudgeted_snd_eq_of_two_pow_le {k B : ℕ} {I : FinHypergraph}
    (hB : 2 * 2 ^ I.1 + (I.1 + 1) ^ k ≤ B) :
    (computeExtKBudgeted k B I).2 = kExtension k I.2 := by
  have hcard2 : ∀ S : Finset (Finset (Fin I.1)), #S ≤ 2 ^ I.1 := fun S ↦
    (Finset.card_le_card (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))).trans_eq
      (by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin])
  have h1 : 1 ≤ 2 ^ I.1 := Nat.one_le_pow I.1 2 (by omega)
  have hI : #I.2 ≤ B := by have := hcard2 I.2; omega
  have hPow : (I.1 + 1) ^ (k - 1) ≤ B :=
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le k 1)).trans ((Nat.le_add_left _ _).trans hB)
  have hEq := extKIter_eq_of_le hI (by omega) hPow
    (fun i _ ↦ (Nat.mul_le_mul_left 2 (hcard2 _)).trans ((Nat.le_add_right _ _).trans hB)) _ le_rfl
  have hEnd : (if k ≤ I.1 then k else 0) + (I.1 - (if k ≤ I.1 then k else 0)) = I.1 := by
    split_ifs <;> omega
  rwa [hEnd, prefixVertices_self, Finset.trace_univ, ← kExtension_def] at hEq

end BudgetedAlgorithm

/-! ### Polynomial-Time Computability and Fixed-`k` Corollary (Proposition 11) -/

section Complexity

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pmin {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ min (f x) (g x)) :=
  (ComputableInPolyTime.ite (ple hf hg) hf hg).of_eq fun x ↦ by
    simp only [decide_eq_true_eq, Nat.min_def]
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-- Runtime extraction of base-`base` tuple digits `tupleDigit base idx r` in unary
`(base, idx, r)` is computable in polynomial time. -/
theorem computableInPolyTime_tupleDigit_runtime :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit) unaryUnit
      (fun q : (ℕ × ℕ) × ℕ ↦ tupleDigit q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit
  have hbase : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) :=
    pfst.comp pfst
  have hidx : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  exact (pmod (pdiv hidx computableInPolyTime_powCap) hbase).of_eq fun ⟨⟨base, idx⟩, r⟩ ↦ by
    rw [tupleDigit_def, div_powCap_eq_div_pow]

/-- Deciding `isStrictTuple base m idx` in unary `(base, m, idx)` is in polynomial time. -/
theorem computableInPolyTime_isStrictTuple :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit) encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦ isStrictTuple q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit
  let encR := encodeProdList enc unaryUnit
  have hbase : ComputableInPolyTime encR unaryUnit (fun u : ((ℕ × ℕ) × ℕ) × ℕ ↦ u.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hidx : ComputableInPolyTime encR unaryUnit (fun u : ((ℕ × ℕ) × ℕ) × ℕ ↦ u.1.2) :=
    pfst.comp psnd
  have hr : ComputableInPolyTime encR unaryUnit (fun u : ((ℕ × ℕ) × ℕ) × ℕ ↦ u.2) := psnd
  have hr1 : ComputableInPolyTime encR unaryUnit (fun u : ((ℕ × ℕ) × ℕ) × ℕ ↦ u.2 + 1) :=
    hr.comp computableInPolyTime_succ_unary
  have hd0 := ((hbase.prodMk hidx).prodMk hr).comp computableInPolyTime_tupleDigit_runtime
  have hd1 := ((hbase.prodMk hidx).prodMk hr1).comp computableInPolyTime_tupleDigit_runtime
  exact (psub (pfst.comp psnd) (pconst 1)).forall_lt (plt hd0 hd1)

/-- Deciding `inTupleSet k i idx v` in unary `(k, i, idx, v)` is in polynomial time. -/
theorem computableInPolyTime_inTupleSet :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit) unaryUnit)
      encodeBool (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ inTupleSet q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit)
    unaryUnit
  let encR := encodeProdList enc unaryUnit
  have hk : ComputableInPolyTime enc unaryUnit (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hi : ComputableInPolyTime enc unaryUnit (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hv : ComputableInPolyTime enc unaryUnit (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.2) := psnd
  have hiR : ComputableInPolyTime encR unaryUnit (fun u : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ u.1.1.1.2) :=
    pfst.comp hi
  have hidxR : ComputableInPolyTime encR unaryUnit
      (fun u : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ u.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hdig := ((hiR.prodMk hidxR).prodMk psnd).comp computableInPolyTime_tupleDigit_runtime
  have hex := (psub hk (pconst 1)).exists_lt (peq hdig (pfst.comp hv))
  exact (ple (pconst 1) hk).and ((peq hv hi).or ((plt hv hi).and hex))

private lemma computableInPolyTime_extKTestCand :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit)
        (encodeProdList encodeFinHypergraph (id : List Bool → List Bool)))
      encodeBool (fun q ↦ extKTestCand q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2) := by
  let encKB := encodeProdList unaryUnit unaryUnit
  let encKBI := encodeProdList encKB unaryUnit
  let encI := encodeProdList encodeFinHypergraph (id : List Bool → List Bool)
  let enc := encodeProdList encKBI encI
  let encIdx := encodeProdList enc unaryUnit
  let encF := encodeProdList encIdx unaryUnit
  let encV := encodeProdList encF unaryUnit
  have hk : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.1) := pfst.comp (pfst.comp pfst)
  have hB : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.2) := pfst.comp (pfst.comp psnd)
  have hi : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hn : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.1.1) :=
    psnd.comp (pfst.comp computableInPolyTime_numVertices_finHypergraph)
  have hm : ComputableInPolyTime enc unaryUnit (fun q ↦ #q.2.1.2) :=
    psnd.comp (pfst.comp computableInPolyTime_numEdges_finHypergraph)
  have hIbits : ComputableInPolyTime enc id
      (fun q ↦ (sortedHyperedges q.2.1.2).flatMap encodeFinsetBits) :=
    psnd.comp (pfst.comp computableInPolyTime_edgeBits_finHypergraph)
  have hcand : ComputableInPolyTime enc id (fun q ↦ q.2.2) := psnd.comp psnd
  have hlim : ComputableInPolyTime enc unaryUnit (fun q ↦ powCap q.1.2 (q.1.1.1 - 1) q.1.1.2) :=
    ((hi.prodMk hB).prodMk (psub hk (pconst 1))).comp computableInPolyTime_powCap
  have hkV : ComputableInPolyTime encV unaryUnit (fun u ↦ u.1.1.1.1.1.1) :=
    (pfst.comp (pfst.comp pfst)).comp hk
  have hiV : ComputableInPolyTime encV unaryUnit (fun u ↦ u.1.1.1.1.2) :=
    (pfst.comp (pfst.comp pfst)).comp hi
  have hnV : ComputableInPolyTime encV unaryUnit (fun u ↦ u.1.1.1.2.1.1) :=
    (pfst.comp (pfst.comp pfst)).comp hn
  have hIbitsV : ComputableInPolyTime encV id
      (fun u ↦ (sortedHyperedges u.1.1.1.2.1.2).flatMap encodeFinsetBits) :=
    (pfst.comp (pfst.comp pfst)).comp hIbits
  have hcandV : ComputableInPolyTime encV id (fun u ↦ u.1.1.1.2.2) :=
    (pfst.comp (pfst.comp pfst)).comp hcand
  have hInS := (((hkV.prodMk hiV).prodMk ((pfst.comp pfst).comp psnd)).prodMk psnd).comp
    computableInPolyTime_inTupleSet
  have hBitMatch := (pgetD hcandV psnd).beq_bool
    (pgetD hIbitsV (padd (pmul (pfst.comp psnd) hnV) psnd))
  have hAllV := ((pfst.comp (pfst.comp hn)).forall_lt (hInS.not.or hBitMatch))
  have hAnyF := ((pfst.comp hm).exists_lt hAllV)
  have hStrict := ((((pfst.comp hi).prodMk (psub (pfst.comp hk) (pconst 1))).prodMk psnd).comp
    computableInPolyTime_isStrictTuple)
  have hBody := (ple hlim hB).and (hlim.forall_lt (hStrict.not.or hAnyF))
  refine (ComputableInPolyTime.ite (peq hk (pconst 0)) (pconst true) hBody).of_eq fun q ↦ ?_
  rw [extKTestCand_def]
  simp only [Function.comp_apply, decide_eq_true_eq]

private def packExtKState (B : ℕ) (H : FinHypergraph) : List Bool :=
  (List.range B).map (fun j ↦ decide (j < #H.2)) ++
    (sortedHyperedges H.2).flatMap encodeFinsetBits

private lemma count_range_packExtKState (B : ℕ) {H : FinHypergraph} (hB : #H.2 ≤ B) :
    ((List.range B).filter fun j ↦ (packExtKState B H).getD j false).length = #H.2 := by
  have hflt : (List.range B).filter (fun j ↦ (packExtKState B H).getD j false) =
      (List.range B).filter (fun j ↦ decide (j < #H.2)) := by
    refine List.filter_congr fun j hj ↦ ?_
    rw [List.mem_range] at hj
    rw [packExtKState, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [hj]), List.getElem?_eq_getElem (by simp [hj])]
    simp
  rw [hflt, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hset : ((List.range B).filter fun j ↦ decide (j < #H.2)).toFinset = Finset.range #H.2 := by
    ext j; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h hB, h⟩⟩
  rw [hset, Finset.card_range]

private lemma getD_packExtKState (B : ℕ) (H : FinHypergraph) (idx : ℕ) :
    (packExtKState B H).getD (B + idx) false =
      ((sortedHyperedges H.2).flatMap encodeFinsetBits).getD idx false := by
  have hlen : ((List.range B).map fun j ↦ decide (j < #H.2)).length ≤ B + idx := by simp
  rw [packExtKState, List.getD_eq_getElem?_getD, List.getElem?_append_right hlen]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left,
    ← List.getD_eq_getElem?_getD]

private def extKStateInit (q : (ℕ × ℕ) × FinHypergraph) : List Bool :=
  packExtKState q.1.2 ⟨q.2.1, extKInit q.1.1 q.1.2 q.2⟩

private def extKStateStep (p : (((ℕ × ℕ) × FinHypergraph) × ℕ) × List Bool) : List Bool :=
  let k := p.1.1.1.1; let B := p.1.1.1.2; let I := p.1.1.2; let t := p.1.2; let s := p.2
  let i := (if k ≤ I.1 then k else 0) + t
  if i < I.1 then
    let curM := ((List.range B).filter fun j ↦ s.getD j false).length
    let candBits (c : ℕ) : List Bool :=
      (List.range I.1).map fun v ↦
        if v = i then decide (c % 2 = 1) else s.getD (B + ((c / 2) * I.1 + v)) false
    let passes (c : ℕ) : Bool := extKTestCand k B i I (candBits c)
    let passCount := ((List.range (2 * curM)).filter passes).length
    let nextBits := (List.range (2 * curM)).flatMap fun c ↦ if passes c then candBits c else []
    packExtKState B (finHypergraphOfRawBits I.1 (min passCount B) nextBits)
  else s

private lemma finHypergraphOfRawBits_eq_mk_raw (n rawM : ℕ) (rawBits : List Bool) :
    finHypergraphOfRawBits n rawM rawBits = ⟨n, rawHyperedges n rawM rawBits⟩ := by
  have h1 : (finHypergraphOfRawBits n rawM rawBits).1 = n :=
    finHypergraphOfRawBits_fst n rawM rawBits
  have hmem : ∀ E : Finset (Fin n),
      E ∈ (finHypergraphOfRawBits n rawM rawBits).2 ↔ E ∈ rawHyperedges n rawM rawBits :=
    fun _ ↦ mem_finHypergraphOfRawBits_snd_iff.trans mem_rawHyperedges_iff.symm
  rcases h : finHypergraphOfRawBits n rawM rawBits with ⟨n', S'⟩
  have hn : n' = n := by rw [← h1, h]
  subst hn
  congr 1; ext E
  have hmemE := hmem E
  have hEq : (finHypergraphOfRawBits n' rawM rawBits).2 = S' := by
    have : HEq (finHypergraphOfRawBits n' rawM rawBits).2 S' := by rw [h]
    exact eq_of_heq this
  rwa [hEq] at hmemE

private lemma iterUnary_extKState_eq_packExtKState (k B : ℕ) (I : FinHypergraph) (t : ℕ) :
    iterUnary extKStateStep extKStateInit ((k, B), I) t =
      packExtKState B ⟨I.1, extKIter k B I t⟩ := by
  induction t with
  | zero => rw [iterUnary_zero]; rfl
  | succ t ih =>
    rw [iterUnary_succ, ih, extKIter_succ]
    dsimp only [extKStateStep]
    set cur := extKIter k B I t
    by_cases hi : (if k ≤ I.1 then k else 0) + t < I.1
    · simp only [hi, ↓reduceIte]
      rw [extKStep_def]; simp only [hi, ↓reduceIte]
      have hcurM :
          ((List.range B).filter fun j ↦ (packExtKState B ⟨I.1, cur⟩).getD j false).length =
            #cur := count_range_packExtKState B (card_extKIter_le k B I t)
      have hcandEq : ∀ c : ℕ,
          ((List.range I.1).map fun v ↦
            if v = (if k ≤ I.1 then k else 0) + t then decide (c % 2 = 1)
            else (packExtKState B ⟨I.1, cur⟩).getD (B + ((c / 2) * I.1 + v)) false) =
          ((List.range I.1).map fun v ↦
            if v = (if k ≤ I.1 then k else 0) + t then decide (c % 2 = 1)
            else ((sortedHyperedges cur).flatMap encodeFinsetBits).getD
              ((c / 2) * I.1 + v) false) := fun c ↦
        List.map_congr_left fun v _ ↦ by
          by_cases hv : v = (if k ≤ I.1 then k else 0) + t
          · simp only [hv, ↓reduceIte]
          · simp only [hv, ↓reduceIte]; exact getD_packExtKState B ⟨I.1, cur⟩ _
      simp only [hcurM, hcandEq, finHypergraphOfRawBits_eq_mk_raw]
    · simp only [hi, ↓reduceIte]
      rw [extKStep_def]; simp only [hi, ↓reduceIte]

private lemma computableInPolyTime_packExtKState :
    ComputableInPolyTime (encodeProdList unaryUnit encodeFinHypergraph) (id : List Bool → List Bool)
      (fun p : ℕ × FinHypergraph ↦ packExtKState p.1 p.2) :=
  ((pfst.build_bool_list
    (plt psnd (pfst.comp (psnd.comp computableInPolyTime_numEdges_finHypergraph)))).prodMk
    (psnd.comp computableInPolyTime_edgeBits_finHypergraph)).comp computableInPolyTime_list_append

private lemma computableInPolyTime_extKStateInit :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeFinHypergraph)
      (id : List Bool → List Bool) extKStateInit := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) encodeFinHypergraph
  have hk : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1) := pfst.comp pfst
  have hB : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hn : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.1) :=
    psnd.comp computableInPolyTime_numVertices_finHypergraph
  have hm : ComputableInPolyTime enc unaryUnit (fun q ↦ #q.2.2) :=
    psnd.comp computableInPolyTime_numEdges_finHypergraph
  have hbits : ComputableInPolyTime enc id
      (fun q ↦ (sortedHyperedges q.2.2).flatMap encodeFinsetBits) :=
    psnd.comp computableInPolyTime_edgeBits_finHypergraph
  have hrawM1 := pmin hm hB
  have hrow1 := ((pfst.comp hn).build_bool_list
    ((plt psnd ((pfst.comp pfst).comp hk)).and
      (pgetD ((pfst.comp pfst).comp hbits)
        (padd (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hn)) psnd))))
  have hbr1 := ((hn.prodMk hrawM1).prodMk (hrawM1.build_flatMap_bool hrow1)).comp
    computableInPolyTime_finHypergraphOfRawBits
  have hbr2 := ((hn.prodMk (pmin (pconst 1) hB)).prodMk (pconst [])).comp
    computableInPolyTime_finHypergraphOfRawBits
  refine (hB.prodMk (ComputableInPolyTime.ite (ple hk hn) hbr1 hbr2)).comp
    computableInPolyTime_packExtKState |>.of_eq fun q ↦ ?_
  dsimp only [Function.comp_apply, extKStateInit]
  congr 1
  rw [extKInit_def]
  by_cases hk' : q.1.1 ≤ q.2.1 <;>
    simp only [hk', decide_eq_true_eq, ↓reduceIte, finHypergraphOfRawBits_eq_mk_raw]

private lemma computableInPolyTime_extKStateStep :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeFinHypergraph)
          unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) extKStateStep := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) encodeFinHypergraph
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let encC := encodeProdList encStep unaryUnit
  have hk : ComputableInPolyTime encStep unaryUnit (fun p ↦ p.1.1.1.1) :=
    (pfst.comp pfst).comp (pfst.comp pfst)
  have hB : ComputableInPolyTime encStep unaryUnit (fun p ↦ p.1.1.1.2) :=
    (pfst.comp pfst).comp (pfst.comp psnd)
  have hI : ComputableInPolyTime encStep encodeFinHypergraph (fun p ↦ p.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hn : ComputableInPolyTime encStep unaryUnit (fun p ↦ p.1.1.2.1) :=
    hI.comp computableInPolyTime_numVertices_finHypergraph
  have ht : ComputableInPolyTime encStep unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hs : ComputableInPolyTime encStep id (fun p ↦ p.2) := psnd
  have hi : ComputableInPolyTime encStep unaryUnit
      (fun p ↦ (if p.1.1.1.1 ≤ p.1.1.2.1 then p.1.1.1.1 else 0) + p.1.2) :=
    padd ((ComputableInPolyTime.ite (ple hk hn) hk (pconst 0)).of_eq fun p ↦ by
      simp only [decide_eq_true_eq]) ht
  have hcurM : ComputableInPolyTime encStep unaryUnit
      (fun p ↦ ((List.range p.1.1.1.2).filter fun j ↦ p.2.getD j false).length) :=
    hB.count_lt (pgetD (pfst.comp hs) psnd)
  have hcandRow : ComputableInPolyTime encC id
      (fun u ↦ (List.range u.1.1.1.2.1).map fun v ↦
        if v = (if u.1.1.1.1.1 ≤ u.1.1.1.2.1 then u.1.1.1.1.1 else 0) + u.1.1.2 then
          decide (u.2 % 2 = 1)
        else u.1.2.getD
          (u.1.1.1.1.2 + ((u.2 / 2) * u.1.1.1.2.1 + v)) false) :=
    ((pfst.comp hn).build_bool_list
      (ComputableInPolyTime.ite (peq psnd (pfst.comp (pfst.comp hi)))
        (peq (pmod (pfst.comp psnd) (pconst 2)) (pconst 1))
        (pgetD (pfst.comp (pfst.comp hs))
          (padd (pfst.comp (pfst.comp hB))
            (padd (pmul (pdiv (pfst.comp psnd) (pconst 2)) (pfst.comp (pfst.comp hn)))
              psnd))))).of_eq fun u ↦ by
      simp only [Function.comp_apply, decide_eq_true_eq]
  have hpasses : ComputableInPolyTime encC encodeBool
      (fun u ↦ extKTestCand u.1.1.1.1.1 u.1.1.1.1.2
        ((if u.1.1.1.1.1 ≤ u.1.1.1.2.1 then u.1.1.1.1.1 else 0) + u.1.1.2) u.1.1.1.2
        ((List.range u.1.1.1.2.1).map fun v ↦
          if v = (if u.1.1.1.1.1 ≤ u.1.1.1.2.1 then u.1.1.1.1.1 else 0) + u.1.1.2 then
            decide (u.2 % 2 = 1)
          else u.1.2.getD
            (u.1.1.1.1.2 + ((u.2 / 2) * u.1.1.1.2.1 + v)) false)) :=
    (((((pfst.comp hk).prodMk (pfst.comp hB)).prodMk (pfst.comp hi)).prodMk
      ((pfst.comp hI).prodMk hcandRow)).comp computableInPolyTime_extKTestCand)
  have htwoM := pmul (pconst 2) hcurM
  have hnextH := ((hn.prodMk (pmin (htwoM.count_lt hpasses) hB)).prodMk
    (htwoM.build_flatMap_bool (ComputableInPolyTime.ite hpasses hcandRow (pconst [])))).comp
    computableInPolyTime_finHypergraphOfRawBits
  refine (ComputableInPolyTime.ite (plt hi hn)
    ((hB.prodMk hnextH).comp computableInPolyTime_packExtKState) hs).of_eq fun p ↦ ?_
  dsimp only [Function.comp_apply, extKStateStep]
  simp only [decide_eq_true_eq]

/-- Uniform polynomial-time computability of `computeExtKBudgeted k B I` in unary `(k, B)` and
`encodeFinHypergraph I`. -/
theorem computableInPolyTime_computeExtKBudgeted :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeFinHypergraph)
      encodeFinHypergraph (fun q ↦ computeExtKBudgeted q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) encodeFinHypergraph
  have hk : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1) := pfst.comp pfst
  have hB : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hn : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.1) :=
    psnd.comp computableInPolyTime_numVertices_finHypergraph
  have hbound : ComputableInPolyTime enc unaryUnit
      (fun q ↦ q.2.1 - (if q.1.1 ≤ q.2.1 then q.1.1 else 0)) :=
    psub hn ((ComputableInPolyTime.ite (ple hk hn) hk (pconst 0)).of_eq fun q ↦ by
      simp only [decide_eq_true_eq])
  have hiter := hbound.iterate_unary computableInPolyTime_extKStateInit
    computableInPolyTime_extKStateStep (Polynomial.X + Polynomial.X * Polynomial.X) fun q j _ ↦ by
      rcases q with ⟨⟨k, B⟩, I⟩
      rw [iterUnary_extKState_eq_packExtKState]
      let H := extKIter k B I j
      have hlen : (packExtKState B ⟨I.1, H⟩).length = B + #H * I.1 := by
        simp only [packExtKState, List.length_append, List.length_map, List.length_range,
          length_hyperedgeBits]
      have hBlen : B ≤ (enc ((k, B), I)).length := by
        simp only [enc, length_encodeProdList, length_unaryUnit, length_encodeFinHypergraph]
        omega
      have hnlen : I.1 ≤ (enc ((k, B), I)).length := by
        simp only [enc, length_encodeProdList, length_unaryUnit, length_encodeFinHypergraph]
        omega
      have hmul : #H * I.1 ≤ (enc ((k, B), I)).length * (enc ((k, B), I)).length :=
        (Nat.mul_le_mul_right _ (card_extKIter_le k B I j)).trans (Nat.mul_le_mul hBlen hnlen)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul]
      rw [hlen]
      exact Nat.add_le_add hBlen hmul
  have hm := hB.count_lt (pgetD (pfst.comp hiter) psnd)
  have hbits := (pmul hm hn).build_bool_list
    (pgetD (pfst.comp hiter) (padd (pfst.comp hB) psnd))
  refine (((hn.prodMk hm).prodMk hbits).comp computableInPolyTime_finHypergraphOfRawBits).of_eq
    fun ⟨⟨k, B⟩, I⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  simp_rw [iterUnary_extKState_eq_packExtKState]
  let H := extKIter k B I (I.1 - (if k ≤ I.1 then k else 0))
  have hmEq : ((List.range B).filter fun j ↦ (packExtKState B ⟨I.1, H⟩).getD j false).length =
      #H := count_range_packExtKState B (card_extKIter_le k B I _)
  have hbitsEq : ((List.range (#H * I.1)).map fun idx ↦
        (packExtKState B ⟨I.1, H⟩).getD (B + idx) false) =
      (sortedHyperedges H).flatMap encodeFinsetBits := by
    refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    have hget := getD_packExtKState B ⟨I.1, H⟩ idx
    dsimp only at hget
    rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  rw [hmEq, hbitsEq, finHypergraphOfRawBits_encodeFinHypergraph ⟨I.1, H⟩]
  rfl

/-- Fixed-`k` polynomial-time `$k$-extension` algorithm instantiating `computeExtKBudgeted` with
budget `(I.1 + 1) ^ k + 2 ^ k`. -/
def computeExtK (k : ℕ) (I : FinHypergraph) : FinHypergraph :=
  computeExtKBudgeted k ((I.1 + 1) ^ k + 2 ^ k) I

lemma computeExtK_def (k : ℕ) (I : FinHypergraph) :
    computeExtK k I = computeExtKBudgeted k ((I.1 + 1) ^ k + 2 ^ k) I := rfl

@[simp] theorem computeExtK_fst (k : ℕ) (I : FinHypergraph) : (computeExtK k I).1 = I.1 := rfl

/-- Unconditional soundness for `computeExtK`: every output hyperedge lies in `kExtension k I.2`. -/
theorem computeExtK_snd_subset (k : ℕ) (I : FinHypergraph) :
    (computeExtK k I).2 ⊆ kExtension k I.2 :=
  computeExtKBudgeted_snd_subset k _ I

/-- For every fixed `k : ℕ`, `computeExtK k` is computable in polynomial time. -/
theorem computableInPolyTime_computeExtK (k : ℕ) :
    ComputableInPolyTime encodeFinHypergraph encodeFinHypergraph (computeExtK k) := by
  have hB : ComputableInPolyTime encodeFinHypergraph unaryUnit
      (fun I ↦ (I.1 + 1) ^ k + 2 ^ k) :=
    padd ((computableInPolyTime_numVertices_finHypergraph.comp computableInPolyTime_succ_unary).comp
      (computableInPolyTime_pow_const k)) (pconst (2 ^ k))
  exact (((pconst k).prodMk hB).prodMk (computableInPolyTime_id encodeFinHypergraph)).comp
    computableInPolyTime_computeExtKBudgeted

/-- **Exactness (`prop:computeextk`)**: when `I.2.vcDim < k`,
`(computeExtK k I).2 = kExtension k I.2`. -/
theorem computeExtK_eq_kExtension {k : ℕ} {I : FinHypergraph} (hvc : I.2.vcDim < k) :
    (computeExtK k I).2 = kExtension k I.2 :=
  computeExtKBudgeted_snd_eq hvc le_rfl

/-- **Polynomial size bound (`prop:computeextk`)**: when `I.2.vcDim < k`,
`#(computeExtK k I).2 ≤ (I.1 + 1) ^ k`. -/
theorem card_computeExtK_le_pow_add_one {k : ℕ} {I : FinHypergraph} (hvc : I.2.vcDim < k) :
    #(computeExtK k I).2 ≤ (I.1 + 1) ^ k := by
  rw [computeExtK_eq_kExtension hvc]
  have h := card_kExtension_le_pow_pred_of_vcDim_lt hvc
  rw [Fintype.card_fin] at h
  exact h.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le k 1))

end Complexity

end Papers.arxiv_2407_00694
