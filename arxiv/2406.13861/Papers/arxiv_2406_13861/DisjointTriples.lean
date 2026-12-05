module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean McGuinness, "Skew circuits and
   circumference in a binary matroid", arXiv:2406.13861, https://arxiv.org/abs/2406.13861.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import Papers.arxiv_2406_13861.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.SplitBy
import Mathlib.Data.ZMod.Basic

/-!
# Uniform $I$-Triple Signatures, Balanced Block Sequences, and Four Disjoint Triples

This module formalizes Section 6 (Subsections 6.1 and 6.2) of Sean McGuinness, *Skew circuits and
circumference in a binary matroid* (`arXiv:2406.13861`), excluding the matrix-type observations
handled separately. Starting from assigned $I$-triples with canonical minimum-element normalization,
binary sign vectors $\bm{\tau}(I) \in \mathbb{Z}_2^k$, and run-length block vectors
$\bm{\varsigma}(I)$, we prove the multicolor hypergraph Ramsey uniformization of signatures, the
parity-preserving block-expansion lemma, the existence of balanced block-size sequences, and the
construction of four pairwise disjoint subsets $U_0, U_1, U_2, U_3 \subseteq \mathrm{Fin}\,q$
whose six ordered pairs all form $(U_i \cup U_j)$-triples of cardinality at least $k$.

## Main declarations

- Assigned $I$-triples, signs, and run lengths: `ReducedChordSystem.assignedTriple`, `tauVec`,
  `tauVec_map_orderEmbedding`, `varsigma`, `sliceBlock`, `tauVec_alternating_blocks`,
  `UniformBlockSignature`.
- Hypergraph Ramsey uniformization: `sameSigBound`, `lemma_same_signature`,
  `uniformBlockSignature_of_uniform_tau`.
- Parity-preserving block expansion: `evenBlocksUnion`, `oddBlocksUnion`,
  `lemma_parity_block_triple`.
- Balanced integer sequences and block sizes: `altSum`, `IsBalancedSeq`, `muSeq`, `tSeq`,
  `isBalancedSeq_tSeq`, `obs_balanced_triple`.
- Four pairwise disjoint triples: `disjointTriplesBound`, `lemma_disjoint_triples`.

## Source correspondence

In `CircuitIntersectSubmit4.tex` (`arXiv:2406.13861`):

- Subsection 6.1 (`\label{sec-triple}`, lines 850–860): `ReducedChordSystem.assignedTriple`,
  `tauVec`, `tauVec_map_orderEmbedding`, `varsigma`.
- Subsection 6.1 (`\label{lem-samesig}`, lines 893–903): `sameSigBound`, `lemma_same_signature`,
  `UniformBlockSignature`, `uniformBlockSignature_of_uniform_tau`.
- Subsection 6.2.2 (lines 931–932): `sliceBlock`, `tauVec_alternating_blocks`.
- Subsection 6.2.2 (`\label{lem11}`, lines 936–955): `lemma_parity_block_triple`.
- Subsection 6.2.3 (`\label{obs-appl}`, lines 958–973): `IsBalancedSeq`, `muSeq`, `tSeq`,
  `isBalancedSeq_tSeq`, `obs_balanced_triple`.
- Subsection 6.2.4 (`\label{lem-disjointtrips}`, lines 914–917, 975–1015):
  `disjointTriplesBound`, `lemma_disjoint_triples`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_13861

open Set Matroid

/-! ### 1. Assigned $I$-Triples, Sign Vector $\bm{\tau}$, and Run-Length Vector $\bm{\varsigma}$ -/

section Signatures

variable {α : Type*} {p : ℕ}

/-- Existence of a normalized $I$-triple `(I₁, I₂, H)` containing `I.min'` in `I₁`: obtained from
any $I$-triple by swapping `(S₁, S₂)` via `ReducedChordSystem.IsITriple.symm` if `I.min'` lies in
`S₂`. -/
theorem ReducedChordSystem.exists_min'_mem_isITriple (S : ReducedChordSystem α p)
    {I : Finset (Fin p)} (hI : I.Nonempty)
    (hnc : ¬ S.N.IsCircuit (symmDiff (S.cycleD I) S.C₁)) :
    ∃ I₁ I₂ : Finset (Fin p), ∃ H : Set α,
      S.IsITriple I I₁ I₂ H ∧ I.min' hI ∈ I₁ := by
  obtain ⟨S₁, S₂, H, hT⟩ := S.exists_isITriple_of_not_isCircuit hI hnc
  have hSu : S₁ ∪ S₂ = I := (S.isITriple_iff.mp hT).2.1
  have hmin : I.min' hI ∈ S₁ ∪ S₂ := hSu.symm ▸ Finset.min'_mem I hI
  rcases Finset.mem_union.mp hmin with hm1 | hm2
  · exact ⟨S₁, S₂, H, hT, hm1⟩
  · exact ⟨S₂, S₁, symmDiff H S.C₁, hT.symm, hm2⟩

/-- The canonical assigned $I$-triple `(I₁, I₂, H_I)` for a nonempty subset `I ⊆ Fin p` when
`D_I ∆ C₁` is not a circuit of `S.N`, normalized so that `I.min' hI ∈ I₁`. -/
noncomputable def ReducedChordSystem.assignedTriple (S : ReducedChordSystem α p)
    {I : Finset (Fin p)} (hI : I.Nonempty)
    (hnc : ¬ S.N.IsCircuit (symmDiff (S.cycleD I) S.C₁)) :
    Finset (Fin p) × Finset (Fin p) × Set α :=
  let h := S.exists_min'_mem_isITriple hI hnc
  (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)

/-- Unfolded definition of `ReducedChordSystem.assignedTriple`. -/
lemma ReducedChordSystem.assignedTriple_def (S : ReducedChordSystem α p)
    {I : Finset (Fin p)} (hI : I.Nonempty)
    (hnc : ¬ S.N.IsCircuit (symmDiff (S.cycleD I) S.C₁)) :
    S.assignedTriple hI hnc =
      let h := S.exists_min'_mem_isITriple hI hnc
      (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose) := by rfl

/-- The components of `S.assignedTriple hI hnc` form an $I$-triple. -/
theorem ReducedChordSystem.assignedTriple_isITriple (S : ReducedChordSystem α p)
    {I : Finset (Fin p)} (hI : I.Nonempty)
    (hnc : ¬ S.N.IsCircuit (symmDiff (S.cycleD I) S.C₁)) :
    S.IsITriple I (S.assignedTriple hI hnc).1 (S.assignedTriple hI hnc).2.1
      (S.assignedTriple hI hnc).2.2 :=
  (S.exists_min'_mem_isITriple hI hnc).choose_spec.choose_spec.choose_spec.1

/-- Normalization convention: the minimum element of `I` belongs to the first component of
`S.assignedTriple hI hnc`. -/
theorem ReducedChordSystem.min'_mem_assignedTriple_fst (S : ReducedChordSystem α p)
    {I : Finset (Fin p)} (hI : I.Nonempty)
    (hnc : ¬ S.N.IsCircuit (symmDiff (S.cycleD I) S.C₁)) :
    I.min' hI ∈ (S.assignedTriple hI hnc).1 :=
  (S.exists_min'_mem_isITriple hI hnc).choose_spec.choose_spec.choose_spec.2

/-- Binary sign vector $\bm{\tau}(I) \in (\mathbb{Z}/2\mathbb{Z})^k$ associated to a $k$-element
subset `I ⊆ Fin p` and a chosen subset `I₁`: the `j`-th entry is `1` if the `j`-th element of `I`
in increasing order belongs to `I₁`, and `0` otherwise. -/
def tauVec {p : ℕ} (k : ℕ) (I I₁ : Finset (Fin p)) (hI : I.card = k) : Fin k → ZMod 2 :=
  fun j ↦ if I.orderEmbOfFin hI j ∈ I₁ then 1 else 0

/-- Unfolded definition of `tauVec`. -/
lemma tauVec_def {p : ℕ} (k : ℕ) (I I₁ : Finset (Fin p)) (hI : I.card = k) :
    tauVec k I I₁ hI = fun j ↦ if I.orderEmbOfFin hI j ∈ I₁ then 1 else 0 := by rfl

@[simp]
lemma tauVec_apply {p : ℕ} (k : ℕ) (I I₁ : Finset (Fin p)) (hI : I.card = k) (j : Fin k) :
    tauVec k I I₁ hI j = if I.orderEmbOfFin hI j ∈ I₁ then 1 else 0 := by rfl

lemma tauVec_eq_one_iff {p : ℕ} {k : ℕ} {I I₁ : Finset (Fin p)} {hI : I.card = k} {j : Fin k} :
    tauVec k I I₁ hI j = 1 ↔ I.orderEmbOfFin hI j ∈ I₁ := by
  rw [tauVec_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

lemma tauVec_eq_zero_iff {p : ℕ} {k : ℕ} {I I₁ : Finset (Fin p)} {hI : I.card = k} {j : Fin k} :
    tauVec k I I₁ hI j = 0 ↔ I.orderEmbOfFin hI j ∉ I₁ := by
  rw [tauVec_apply]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr h)
  · exact iff_of_true rfl h

/-- If `I.min' ∈ I₁`, then the initial coordinate of `tauVec` is `1`. -/
lemma tauVec_zero_eq_one {p k : ℕ} {I I₁ : Finset (Fin p)} (hI : I.card = k) (hk : 0 < k)
    (hmin : I.min' (Finset.card_pos.mp (hI.symm ▸ hk)) ∈ I₁) :
    tauVec k I I₁ hI ⟨0, hk⟩ = 1 := by
  rw [tauVec_eq_one_iff, Finset.orderEmbOfFin_zero hI hk]
  exact hmin

/-- If `I₂ ⊆ I` is disjoint from `I₁` and nonempty, then `tauVec` attains the value `0`. -/
lemma exists_tauVec_eq_zero {p k : ℕ} {I I₁ I₂ : Finset (Fin p)} (hI : I.card = k)
    (hdj : Disjoint I₁ I₂) (hsub : I₂ ⊆ I) (hI₂ : I₂.Nonempty) :
    ∃ j : Fin k, tauVec k I I₁ hI j = 0 := by
  obtain ⟨x, hx₂⟩ := hI₂
  have hxI : x ∈ Set.range (I.orderEmbOfFin hI) := by
    rw [Finset.range_orderEmbOfFin]; exact hsub hx₂
  obtain ⟨j, rfl⟩ := hxI
  exact ⟨j, tauVec_eq_zero_iff.mpr (Finset.disjoint_right.mp hdj hx₂)⟩

/-- Mapping both `I` and `I₁` by an order embedding `f : Fin q ↪o Fin p` preserves `tauVec`. -/
theorem tauVec_map_orderEmbedding {q p k : ℕ} (f : Fin q ↪o Fin p)
    {I I₁ : Finset (Fin q)} (hI : I.card = k) :
    tauVec k (I.map f.toEmbedding) (I₁.map f.toEmbedding) (by simpa using hI) =
      tauVec k I I₁ hI := by
  have hord : (fun j : Fin k ↦ f (I.orderEmbOfFin hI j)) =
      (I.map f.toEmbedding).orderEmbOfFin (by simpa using hI) :=
    Finset.orderEmbOfFin_unique (by simpa using hI)
      (fun j ↦ Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem I hI j, rfl⟩)
      (f.strictMono.comp (I.orderEmbOfFin hI).strictMono)
  have hmem : ∀ x, f x ∈ I₁.map f.toEmbedding ↔ x ∈ I₁ := fun x ↦ by simp
  ext j
  simp only [tauVec_apply, ← congrFun hord j, hmem]

/-- Run-length vector $\bm{\varsigma}(\tau) = (s_1, \dots, s_\ell)$ of maximal contiguous constant
blocks of a binary vector `τ : Fin k → ZMod 2`. -/
def varsigma {k : ℕ} (τ : Fin k → ZMod 2) : List ℕ :=
  ((List.ofFn τ).splitBy (· == ·)).map List.length

/-- Unfolded definition of `varsigma`. -/
lemma varsigma_def {k : ℕ} (τ : Fin k → ZMod 2) :
    varsigma τ = ((List.ofFn τ).splitBy (· == ·)).map List.length := by rfl

/-- Every block length in `varsigma τ` is at least `1`. -/
theorem one_le_of_mem_varsigma {k : ℕ} (τ : Fin k → ZMod 2) {s : ℕ} (hs : s ∈ varsigma τ) :
    1 ≤ s := by
  rw [varsigma_def, List.mem_map] at hs
  obtain ⟨g, hg, rfl⟩ := hs
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem_splitBy hg)

/-- Indexed form of `one_le_of_mem_varsigma`: every entry `(varsigma τ)[r]` is at least `1`. -/
theorem one_le_getElem_varsigma {k : ℕ} (τ : Fin k → ZMod 2) (r : Fin (varsigma τ).length) :
    1 ≤ (varsigma τ)[r.1] :=
  one_le_of_mem_varsigma τ (List.getElem_mem r.2)

/-- The sum of the block lengths in `varsigma τ` equals `k`. -/
@[simp]
theorem varsigma_sum {k : ℕ} (τ : Fin k → ZMod 2) : (varsigma τ).sum = k := by
  rw [varsigma_def, ← List.length_flatten, List.flatten_splitBy, List.length_ofFn]

private lemma list_eq_replicate_head_of_isChain_beq {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ {g : List α} (hne : g ≠ []),
      (g.IsChain fun x y ↦ x == y) → g = List.replicate g.length (g.head hne)
  | [], hne, _ => (hne rfl).elim
  | [a], _, _ => rfl
  | a :: b :: rest, _, hch => by
    rw [List.isChain_cons_cons] at hch
    have hab : a = b := beq_iff_eq.mp hch.1; subst hab
    have ih := list_eq_replicate_head_of_isChain_beq (List.cons_ne_nil a rest) hch.2
    simp only [List.length_cons, List.head_cons] at ih ⊢
    rw [List.replicate_succ, ← ih]

private lemma zmod2_eq_add_one_of_ne {x y : ZMod 2} (h : x ≠ y) : y = x + 1 := by
  fin_cases x <;> fin_cases y <;> first | exact (h rfl).elim | rfl

private lemma zmod2_add_one_add_one (c : ZMod 2) : c + 1 + 1 = c := by
  fin_cases c <;> rfl

/-- If `τ` starts with `1` and also takes the value `0`, then `varsigma τ` has at least two
blocks. -/
theorem two_le_length_varsigma {k : ℕ} {τ : Fin k → ZMod 2} {hk : 0 < k}
    (h0 : τ ⟨0, hk⟩ = 1) (h1 : ∃ j : Fin k, τ j = 0) :
    2 ≤ (varsigma τ).length := by
  obtain ⟨j, hj⟩ := h1
  rw [varsigma_def, List.length_map]
  set runs := (List.ofFn τ).splitBy (· == ·) with hruns_def
  have hfn_ne : List.ofFn τ ≠ [] := by simp [hk.ne']
  rcases hruns : runs with _ | ⟨g, _ | ⟨_, _⟩⟩
  · exact (List.splitBy_ne_nil.mpr hfn_ne hruns).elim
  · exfalso
    have hfl : g = List.ofFn τ := by
      have hf := List.flatten_splitBy (· == ·) (List.ofFn τ)
      rwa [← hruns_def, hruns, List.flatten_cons, List.flatten_nil, List.append_nil] at hf
    have hg_mem : g ∈ (List.ofFn τ).splitBy (· == ·) := by
      rw [← hruns_def, hruns]; exact List.mem_singleton.mpr rfl
    have hg_ne : g ≠ [] := List.ne_nil_of_mem_splitBy hg_mem
    have hrep := list_eq_replicate_head_of_isChain_beq hg_ne (List.isChain_of_mem_splitBy hg_mem)
    have hhead : g.head hg_ne = 1 := by
      have hof : (List.ofFn τ).head hfn_ne = 1 := by
        rw [← List.getElem_zero (List.length_pos_iff.mpr hfn_ne), List.getElem_ofFn, h0]
      simpa [hfl] using hof
    have hjmem : τ j ∈ g := hfl ▸ List.mem_ofFn.mpr ⟨j, rfl⟩
    rw [hrep, hhead] at hjmem
    exact zero_ne_one (hj ▸ List.eq_of_mem_replicate hjmem)
  · simp

private def altBlocks : List ℕ → ZMod 2 → List (List (ZMod 2))
  | [], _ => []
  | n :: rest, c => List.replicate n c :: altBlocks rest (c + 1)

private lemma splitBy_zmod2_eq_altBlocks :
    ∀ (runs : List (List (ZMod 2))) (c : ZMod 2),
      (hnil : [] ∉ runs) →
      (∀ g ∈ runs, g.IsChain fun x y ↦ x == y) →
      (runs.IsChain fun a b ↦ ∃ ha hb, (a.getLast ha == b.head hb) = false) →
      (∀ (h : runs ≠ []),
        (runs.head h).head (fun h0 ↦ hnil (h0 ▸ List.head_mem h)) = c) →
      runs = altBlocks (runs.map List.length) c
  | [], _, _, _, _, _ => rfl
  | [g], c, hnil, hch, _, hhead => by
    have hg_ne : g ≠ [] := fun h ↦ hnil (h ▸ List.mem_singleton.mpr rfl)
    have hrep := list_eq_replicate_head_of_isChain_beq hg_ne (hch g (List.mem_singleton.mpr rfl))
    simp only [List.map_cons, List.map_nil, altBlocks, List.cons.injEq, and_true]
    exact hrep.trans (congrArg _ (hhead (List.cons_ne_nil _ _)))
  | g₁ :: g₂ :: rest, c, hnil, hch, hadj, hhead => by
    have hg₁_ne : g₁ ≠ [] := fun h ↦ hnil (h ▸ List.mem_cons_self)
    have hrep₁ : g₁ = List.replicate g₁.length c :=
      (list_eq_replicate_head_of_isChain_beq hg₁_ne (hch g₁ List.mem_cons_self)).trans
        (congrArg _ (hhead (List.cons_ne_nil _ _)))
    rw [List.isChain_cons_cons] at hadj
    obtain ⟨⟨ha, hb, hneq_b⟩, hrest_adj⟩ := hadj
    have hne12 : c ≠ g₂.head hb := fun heq ↦ by
      have hmem_rep : g₁.getLast ha ∈ List.replicate g₁.length c := by
        rw [← hrep₁]; exact List.getLast_mem ha
      have hl : g₁.getLast ha = c := List.eq_of_mem_replicate hmem_rep
      rw [hl, heq, beq_self_eq_true] at hneq_b
      exact Bool.false_ne_true hneq_b.symm
    exact congrArg₂ List.cons hrep₁
      (splitBy_zmod2_eq_altBlocks (g₂ :: rest) (c + 1)
        (fun h ↦ hnil (List.mem_cons_of_mem _ h))
        (fun g hg ↦ hch g (List.mem_cons_of_mem _ hg))
        hrest_adj (fun _ ↦ zmod2_eq_add_one_of_ne hne12))

private lemma altBlocks_flatten_getElem :
    ∀ (s : List ℕ) (c : ZMod 2) (r j : ℕ), r < s.length →
      ∀ (hj : j < (altBlocks s c).flatten.length),
      (s.take r).sum ≤ j → j < (s.take (r + 1)).sum →
      (altBlocks s c).flatten[j] = if Even r then c else c + 1
  | [], _, _, _, hr, _, _, _ => by simp at hr
  | n :: rest, c, 0, j, _, _, _, hhi => by
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero] at hhi
    have hev0 : Even 0 := Even.zero
    simp only [altBlocks, List.flatten_cons, hev0, ↓reduceIte]
    rw [List.getElem_append_left (by simpa using hhi), List.getElem_replicate]
  | n :: rest, c, r + 1, j, hr, hj, hlo, hhi => by
    simp only [List.take_succ_cons, List.sum_cons] at hlo hhi
    simp only [altBlocks, List.flatten_cons]
    have hj_ge : (List.replicate n c).length ≤ j := by simp; omega
    rw [List.getElem_append_right hj_ge]
    have hj_sub : j - (List.replicate n c).length < (altBlocks rest (c + 1)).flatten.length := by
      simp only [altBlocks, List.flatten_cons, List.length_append] at hj; omega
    rw [altBlocks_flatten_getElem rest (c + 1) r (j - (List.replicate n c).length)
      (Nat.lt_of_succ_lt_succ hr) hj_sub (by simp; omega) (by simp; omega)]
    simp only [Nat.even_add_one]
    by_cases hev : Even r <;> simp [hev, zmod2_add_one_add_one]

private lemma list_getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ)
    (hi : i < l₁.length) : l₁[i] = l₂[i]'(h ▸ hi) := by
  subst h; rfl

/-- Exact coordinate formula for `τ j` in terms of the block-length prefix sums
`ω r = ((varsigma τ).take r).sum` when `τ` starts with `1`. -/
theorem tauVec_coord_of_prefix_sum {k : ℕ} {τ : Fin k → ZMod 2} {hk : 0 < k}
    (h0 : τ ⟨0, hk⟩ = 1) (r : Fin (varsigma τ).length) (j : Fin k)
    (hlo : ((varsigma τ).take r.1).sum ≤ j.1)
    (hhi : j.1 < ((varsigma τ).take (r.1 + 1)).sum) :
    τ j = if Even r.1 then 1 else 0 := by
  set runs := (List.ofFn τ).splitBy (· == ·)
  have hfn_ne : List.ofFn τ ≠ [] := by simp [hk.ne']
  have hnil : [] ∉ runs := List.nil_notMem_splitBy _ _
  have hhead : ∀ (h : runs ≠ []),
      (runs.head h).head (fun h0 ↦ hnil (h0 ▸ List.head_mem h)) = 1 := fun _ ↦ by
    have hof : (List.ofFn τ).head hfn_ne = 1 := by
      rw [← List.getElem_zero (List.length_pos_iff.mpr hfn_ne), List.getElem_ofFn, h0]
    exact (List.head_head_splitBy (· == ·) hfn_ne).trans hof
  have hdecomp : runs = altBlocks (varsigma τ) 1 :=
    splitBy_zmod2_eq_altBlocks runs 1 hnil (fun _ hg ↦ List.isChain_of_mem_splitBy hg)
      (List.isChain_getLast_head_splitBy _ _) hhead
  have hof : List.ofFn τ = (altBlocks (varsigma τ) 1).flatten := by
    rw [← List.flatten_splitBy (· == ·) (List.ofFn τ)]; exact congrArg List.flatten hdecomp
  have hj_ofFn : j.1 < (List.ofFn τ).length := by simp [j.2]
  rw [← List.getElem_ofFn hj_ofFn, list_getElem_of_eq hof j.1 hj_ofFn,
    altBlocks_flatten_getElem (varsigma τ) 1 r.1 j.1 r.2 (hof ▸ hj_ofFn) hlo hhi]
  rfl

/-- The `r`-th contiguous index slice `{i_{ω(r)}, …, i_{ω(r+1)-1}}` of a `k`-element subset
`I ⊆ Fin p` with respect to a block-length list `s : List ℕ` satisfying `s.sum = k`. -/
def sliceBlock {p k : ℕ} (I : Finset (Fin p)) (hI : I.card = k) (s : List ℕ)
    (r : Fin s.length) : Finset (Fin p) :=
  (Finset.univ.filter fun j : Fin k ↦
    (s.take r.1).sum ≤ j.1 ∧ j.1 < (s.take (r.1 + 1)).sum).map
      (I.orderEmbOfFin hI).toEmbedding

/-- Unfolded definition of `sliceBlock`. -/
lemma sliceBlock_def {p k : ℕ} (I : Finset (Fin p)) (hI : I.card = k) (s : List ℕ)
    (r : Fin s.length) :
    sliceBlock I hI s r =
      (Finset.univ.filter fun j : Fin k ↦
        (s.take r.1).sum ≤ j.1 ∧ j.1 < (s.take (r.1 + 1)).sum).map
          (I.orderEmbOfFin hI).toEmbedding := by rfl

private lemma exists_unique_block_of_lt_sum (s : List ℕ) {m : ℕ} (hm : m < s.sum) :
    ∃ r : Fin s.length, (s.take r.1).sum ≤ m ∧ m < (s.take (r.1 + 1)).sum := by
  induction s generalizing m with
  | nil => simp at hm
  | cons a rest ih =>
    simp only [List.sum_cons] at hm
    by_cases hma : m < a
    · exact ⟨⟨0, by simp⟩, by simp, by simpa using hma⟩
    · obtain ⟨r', hlo, hhi⟩ := ih (m := m - a) (by omega)
      exact ⟨⟨r'.1 + 1, Nat.succ_lt_succ r'.2⟩,
        by simp only [List.take_succ_cons, List.sum_cons]; omega,
        by simp only [List.take_succ_cons, List.sum_cons]; omega⟩

private lemma mem_biUnion_sliceBlock_iff {p k : ℕ} {I : Finset (Fin p)} (hI : I.card = k)
    {hk : 0 < k} {τ : Fin k → ZMod 2} (h0 : τ ⟨0, hk⟩ = 1)
    (P : ℕ → Prop) [DecidablePred P] (c : ZMod 2)
    (hc : ∀ n, P n ↔ (if Even n then (1 : ZMod 2) else 0) = c) {x : Fin p} :
    (x ∈ Finset.univ.biUnion fun r : Fin (varsigma τ).length ↦
        if P r.1 then sliceBlock I hI (varsigma τ) r else ∅) ↔
      ∃ j : Fin k, I.orderEmbOfFin hI j = x ∧ τ j = c := by
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, sliceBlock_def]
  constructor
  · rintro ⟨r, hxr⟩
    by_cases hP : P r.1
    · simp only [hP, ↓reduceIte, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding] at hxr
      obtain ⟨j, ⟨hlo, hhi⟩, rfl⟩ := hxr
      exact ⟨j, rfl, (tauVec_coord_of_prefix_sum h0 r j hlo hhi).trans ((hc r.1).mp hP)⟩
    · simp [hP] at hxr
  · rintro ⟨j, rfl, hcj⟩
    obtain ⟨r, hlo, hhi⟩ :=
      exists_unique_block_of_lt_sum (varsigma τ) (by rw [varsigma_sum]; exact j.2)
    have hP : P r.1 := (hc r.1).mpr ((tauVec_coord_of_prefix_sum h0 r j hlo hhi).symm.trans hcj)
    refine ⟨r, ?_⟩
    simp only [hP, ↓reduceIte, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    exact ⟨j, ⟨hlo, hhi⟩, rfl⟩

/-- Alternating-block decomposition of `(I₁, I₂)` from `tauVec k I I₁ hI = τ`:
`0`-indexed even blocks (`Even r.1`, corresponding to `1`-indexed odd blocks) union to `I₁`, and
`0`-indexed odd blocks (`Odd r.1`, corresponding to `1`-indexed even blocks) union to `I₂`. -/
theorem tauVec_alternating_blocks {p k : ℕ} {I I₁ I₂ : Finset (Fin p)} (hI : I.card = k)
    {hk : 0 < k} (hdj : Disjoint I₁ I₂) (hu : I₁ ∪ I₂ = I)
    {τ : Fin k → ZMod 2} (hτ : tauVec k I I₁ hI = τ) (h0 : τ ⟨0, hk⟩ = 1) :
    I₁ = Finset.univ.biUnion (fun r : Fin (varsigma τ).length ↦
        if Even r.1 then sliceBlock I hI (varsigma τ) r else ∅) ∧
      I₂ = Finset.univ.biUnion (fun r : Fin (varsigma τ).length ↦
        if Odd r.1 then sliceBlock I hI (varsigma τ) r else ∅) := by
  have h1 : ∀ n : ℕ, Even n ↔ (if Even n then (1 : ZMod 2) else 0) = 1 := fun n ↦ by
    by_cases h : Even n <;> simp [h]
  have h2 : ∀ n : ℕ, Odd n ↔ (if Even n then (1 : ZMod 2) else 0) = 0 := fun n ↦ by
    rw [← Nat.not_even_iff_odd]; by_cases h : Even n <;> simp [h]
  constructor
  · ext x; rw [mem_biUnion_sliceBlock_iff hI h0 Even 1 h1]
    refine ⟨fun hx1 ↦ ?_, fun ⟨j, hjx, hcj⟩ ↦ ?_⟩
    · have hxrange : x ∈ Set.range (I.orderEmbOfFin hI) := by
        rw [Finset.range_orderEmbOfFin]; exact (hu ▸ Finset.subset_union_left) hx1
      obtain ⟨j, rfl⟩ := hxrange
      exact ⟨j, rfl, hτ ▸ tauVec_eq_one_iff.mpr hx1⟩
    · subst hjx; exact tauVec_eq_one_iff.mp (hτ.symm ▸ hcj)
  · ext x; rw [mem_biUnion_sliceBlock_iff hI h0 Odd 0 h2]
    refine ⟨fun hx2 ↦ ?_, fun ⟨j, hjx, hcj⟩ ↦ ?_⟩
    · have hxrange : x ∈ Set.range (I.orderEmbOfFin hI) := by
        rw [Finset.range_orderEmbOfFin]; exact (hu ▸ Finset.subset_union_right) hx2
      obtain ⟨j, rfl⟩ := hxrange
      exact ⟨j, rfl, hτ ▸ tauVec_eq_zero_iff.mpr (Finset.disjoint_right.mp hdj hx2)⟩
    · subst hjx
      have hn1 : I.orderEmbOfFin hI j ∉ I₁ := tauVec_eq_zero_iff.mp (hτ.symm ▸ hcj)
      have hjI : I.orderEmbOfFin hI j ∈ I₁ ∪ I₂ := hu.symm ▸ Finset.orderEmbOfFin_mem I hI j
      exact (Finset.mem_union.mp hjI).resolve_left hn1

end Signatures

/-! ### 2. Hypergraph Ramsey Uniformization of Signatures -/

section SameSignature

/-- Multicolor $k$-uniform hypergraph Ramsey threshold $\xi(k, q) = R^{(k)}(q, \dots, q)$ over the
$2^{k+2}$-element palette `(Fin k → ZMod 2) × Fin 4`. -/
noncomputable def sameSigBound (k q : ℕ) : ℕ :=
  Finset.hypergraphRamsey k (fun _ : (Fin k → ZMod 2) × Fin 4 ↦ q)

/-- Unfolded definition of `sameSigBound`. -/
lemma sameSigBound_def (k q : ℕ) :
    sameSigBound k q =
      Finset.hypergraphRamsey k (fun _ : (Fin k → ZMod 2) × Fin 4 ↦ q) := by rfl

private noncomputable def cycleCode {α : Type*} {p : ℕ} (S : ReducedChordSystem α p)
    (H : Set α) : Fin 4 := by
  classical
  exact if H = ∅ then 0 else if H = S.C₁ then 1 else if H = S.C₂ then 2 else 3

private def decodeCycle {α : Type*} {p : ℕ} (S : ReducedChordSystem α p) : Fin 4 → Set α
  | 0 => ∅
  | 1 => S.C₁
  | 2 => S.C₂
  | 3 => S.C₁ ∪ S.C₂

private lemma decodeCycle_cycleCode {α : Type*} {p : ℕ} (S : ReducedChordSystem α p)
    {H : Set α} (hHcyc : S.N.IsCycle H) (hHsub : H ⊆ S.C₁ ∪ S.C₂) :
    decodeCycle S (cycleCode S H) = H := by
  classical
  have h1ne : S.C₁ ≠ ∅ := S.isCircuit_C₁.nonempty.ne_empty
  have h2ne : S.C₂ ≠ ∅ := S.isCircuit_C₂.nonempty.ne_empty
  have h2n1 : ∀ {X : Set α}, S.C₂ ⊆ X → X ≠ S.C₁ := fun hs h ↦
    let ⟨e, he⟩ := S.isCircuit_C₂.nonempty; S.disjoint_circuits.le_bot ⟨h ▸ hs he, he⟩
  have h1n2 : ∀ {X : Set α}, S.C₁ ⊆ X → X ≠ S.C₂ := fun hs h ↦
    let ⟨e, he⟩ := S.isCircuit_C₁.nonempty; S.disjoint_circuits.le_bot ⟨he, h ▸ hs he⟩
  rcases S.isCycle_subset_circuits_iff.mp ⟨hHcyc, hHsub⟩ with rfl | rfl | rfl | rfl
  · simp [cycleCode, decodeCycle]
  · simp [cycleCode, decodeCycle, h1ne]
  · simp [cycleCode, decodeCycle, h2ne, h2n1 Subset.rfl]
  · simp [cycleCode, decodeCycle, (S.isCircuit_C₁.nonempty.mono subset_union_left).ne_empty,
      h2n1 subset_union_right, h1n2 subset_union_left]

private lemma decodeCycle_isCycle_and_subset {α : Type*} {p : ℕ} (S : ReducedChordSystem α p)
    (c : Fin 4) :
    S.N.IsCycle (decodeCycle S c) ∧ decodeCycle S c ⊆ S.C₁ ∪ S.C₂ := by
  rw [S.isCycle_subset_circuits_iff]; fin_cases c <;> simp [decodeCycle]

/-- Multicolor Ramsey uniformization of $I$-triple signatures: whenever `1 ≤ k`,
`sameSigBound k q ≤ p`, and `D_I ∆ C₁` is not a circuit for every `k`-subset `I ⊆ Fin p`, there
exist a `q`-element subset `Q ⊆ Fin p`, a sign vector `τ : Fin k → ZMod 2`, and a cycle
`H ⊆ C₁ ∪ C₂` of `S.N` such that every `k`-subset `I ⊆ Q` has assigned $I$-triple with sign vector
`τ` and cycle `H`. -/
theorem lemma_same_signature {α : Type*} {p k q : ℕ} (S : ReducedChordSystem α p)
    (hk : 1 ≤ k) (hp : sameSigBound k q ≤ p)
    (hnc : ∀ I : Finset (Fin p), I.card = k → ¬ S.N.IsCircuit (symmDiff (S.cycleD I) S.C₁)) :
    ∃ (Q : Finset (Fin p)) (τ : Fin k → ZMod 2) (H : Set α),
      Q.card = q ∧ S.N.IsCycle H ∧ H ⊆ S.C₁ ∪ S.C₂ ∧
      ∀ (I : Finset (Fin p)) (hI : I.card = k), I ⊆ Q →
        let T := S.assignedTriple (Finset.card_pos.mp (by omega)) (hnc I hI)
        tauVec k I T.1 hI = τ ∧ T.2.2 = H ∧ S.IsITriple I T.1 T.2.1 H := by
  have hram : Finset.IsHypergraphRamsey k (Fin p)
      (fun _ : (Fin k → ZMod 2) × Fin 4 ↦ q) := by
    rwa [sameSigBound_def, Finset.hypergraphRamsey_le_iff] at hp
  let col : {I : Finset (Fin p) // I.card = k} → (Fin k → ZMod 2) × Fin 4 := fun e ↦
    let T := S.assignedTriple (Finset.card_pos.mp (by omega)) (hnc e.1 e.2)
    (tauVec k e.1 T.1 e.2, cycleCode S T.2.2)
  obtain ⟨⟨τ, c⟩, Q, hQcard, hQmono⟩ := Finset.isHypergraphRamsey_iff.mp hram col
  obtain ⟨hHcyc, hHsub⟩ := decodeCycle_isCycle_and_subset S c
  refine ⟨Q, τ, decodeCycle S c, hQcard, hHcyc, hHsub, fun I hI hIQ ↦ ?_⟩
  have hcol : col ⟨I, hI⟩ = (τ, c) := Finset.isUniformMono_iff.mp hQmono I hI hIQ
  have hT := S.assignedTriple_isITriple (Finset.card_pos.mp (by omega)) (hnc I hI)
  have hTunp := S.isITriple_iff.mp hT
  have hc_eq : cycleCode S (S.assignedTriple (Finset.card_pos.mp (by omega)) (hnc I hI)).2.2 = c :=
    congrArg Prod.snd hcol
  have hHeq : (S.assignedTriple (Finset.card_pos.mp (by omega)) (hnc I hI)).2.2 =
      decodeCycle S c := by
    rw [← hc_eq, decodeCycle_cycleCode S hTunp.2.2.2.2.1 hTunp.2.2.2.2.2.1]
  exact ⟨congrArg Prod.fst hcol, hHeq, hHeq ▸ hT⟩

/-- Union of the `0`-indexed even blocks (`Even r.1`, corresponding to `1`-indexed odd blocks
`[\ell]^o` in the paper) of an ordered family `Q : Fin ℓ → Finset (Fin q)`. -/
def evenBlocksUnion {ℓ q : ℕ} (Q : Fin ℓ → Finset (Fin q)) : Finset (Fin q) :=
  Finset.univ.biUnion fun r : Fin ℓ ↦ if Even r.1 then Q r else ∅

/-- Unfolded definition of `evenBlocksUnion`. -/
lemma evenBlocksUnion_def {ℓ q : ℕ} (Q : Fin ℓ → Finset (Fin q)) :
    evenBlocksUnion Q = Finset.univ.biUnion fun r : Fin ℓ ↦ if Even r.1 then Q r else ∅ := by rfl

/-- Union of the `0`-indexed odd blocks (`Odd r.1`, corresponding to `1`-indexed even blocks
`[\ell]^e` in the paper) of an ordered family `Q : Fin ℓ → Finset (Fin q)`. -/
def oddBlocksUnion {ℓ q : ℕ} (Q : Fin ℓ → Finset (Fin q)) : Finset (Fin q) :=
  Finset.univ.biUnion fun r : Fin ℓ ↦ if Odd r.1 then Q r else ∅

/-- Unfolded definition of `oddBlocksUnion`. -/
lemma oddBlocksUnion_def {ℓ q : ℕ} (Q : Fin ℓ → Finset (Fin q)) :
    oddBlocksUnion Q = Finset.univ.biUnion fun r : Fin ℓ ↦ if Odd r.1 then Q r else ∅ := by rfl

lemma evenBlocksUnion_union_oddBlocksUnion {ℓ q : ℕ} (Q : Fin ℓ → Finset (Fin q)) :
    evenBlocksUnion Q ∪ oddBlocksUnion Q = Finset.univ.biUnion Q := by
  ext x; simp only [evenBlocksUnion_def, oddBlocksUnion_def, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  refine ⟨?_, fun ⟨r, hx⟩ ↦ (Nat.even_or_odd r.1).imp (fun h ↦ ⟨r, by simp [h, hx]⟩)
    fun h ↦ ⟨r, by simp [h, hx]⟩⟩
  rintro (⟨r, hx⟩ | ⟨r, hx⟩)
  · by_cases h : Even r.1
    · simp only [h, ↓reduceIte] at hx; exact ⟨r, hx⟩
    · simp [h] at hx
  · by_cases h : Odd r.1
    · simp only [h, ↓reduceIte] at hx; exact ⟨r, hx⟩
    · simp [h] at hx

/-- Packaged uniform block-signature hypothesis on a `q`-chord reduced system `S`: `s : List ℕ`
has length `ℓ ≥ 2`, positive entries summing to `k`, `H` is a cycle of `S.N` in `C₁ ∪ C₂`, and
every `FinsetLt`-ordered tuple `(Q₀, …, Q_{ℓ-1})` of subsets of `Fin q` with `(Q r).card = s[r]`
has `(evenBlocksUnion Q, oddBlocksUnion Q, H)` as a `(⋃ r, Q r)`-triple.
Here `0`-indexed `Even r.1` corresponds to `1`-indexed odd indices `[\ell]^o`, and `0`-indexed
`Odd r.1` corresponds to `1`-indexed even indices `[\ell]^e`. -/
def UniformBlockSignature {α : Type*} {q : ℕ} (S : ReducedChordSystem α q) (k : ℕ)
    (s : List ℕ) (H : Set α) : Prop :=
  2 ≤ s.length ∧ (∀ r : Fin s.length, 1 ≤ s[r.1]) ∧ s.sum = k ∧
    S.N.IsCycle H ∧ H ⊆ S.C₁ ∪ S.C₂ ∧
    ∀ Q : Fin s.length → Finset (Fin q),
      (∀ i j : Fin s.length, i < j → FinsetLt (Q i) (Q j)) →
      (∀ r : Fin s.length, (Q r).card = s[r.1]) →
      S.IsITriple (evenBlocksUnion Q ∪ oddBlocksUnion Q) (evenBlocksUnion Q) (oddBlocksUnion Q) H

/-- Unfolded definition of `UniformBlockSignature`. -/
lemma uniformBlockSignature_def {α : Type*} {q : ℕ} (S : ReducedChordSystem α q) (k : ℕ)
    (s : List ℕ) (H : Set α) :
    UniformBlockSignature S k s H ↔
      (2 ≤ s.length ∧ (∀ r : Fin s.length, 1 ≤ s[r.1]) ∧ s.sum = k ∧
        S.N.IsCycle H ∧ H ⊆ S.C₁ ∪ S.C₂ ∧
        ∀ Q : Fin s.length → Finset (Fin q),
          (∀ i j : Fin s.length, i < j → FinsetLt (Q i) (Q j)) →
          (∀ r : Fin s.length, (Q r).card = s[r.1]) →
          S.IsITriple (evenBlocksUnion Q ∪ oddBlocksUnion Q)
            (evenBlocksUnion Q) (oddBlocksUnion Q) H) := Iff.rfl

/-- Logical characterization of `UniformBlockSignature`. -/
lemma uniformBlockSignature_iff {α : Type*} {q : ℕ} {S : ReducedChordSystem α q} {k : ℕ}
    {s : List ℕ} {H : Set α} :
    UniformBlockSignature S k s H ↔
      2 ≤ s.length ∧ (∀ r : Fin s.length, 1 ≤ s[r.1]) ∧ s.sum = k ∧
        S.N.IsCycle H ∧ H ⊆ S.C₁ ∪ S.C₂ ∧
        ∀ Q : Fin s.length → Finset (Fin q),
          (∀ i j : Fin s.length, i < j → FinsetLt (Q i) (Q j)) →
          (∀ r : Fin s.length, (Q r).card = s[r.1]) →
          S.IsITriple (evenBlocksUnion Q ∪ oddBlocksUnion Q)
            (evenBlocksUnion Q) (oddBlocksUnion Q) H := Iff.rfl

private lemma take_sum_mono : ∀ (s : List ℕ) {a b : ℕ}, a ≤ b → (s.take a).sum ≤ (s.take b).sum
  | [], _, _, _ => by simp
  | _ :: _, 0, _, _ => by simp
  | _ :: _, _ + 1, 0, hab => by omega
  | x :: rest, _ + 1, _ + 1, hab => by
    simp only [List.take_succ_cons, List.sum_cons]
    exact Nat.add_le_add_left (take_sum_mono rest (by omega)) x

private lemma take_succ_sum_eq (s : List ℕ) (r : Fin s.length) :
    (s.take (r.1 + 1)).sum = (s.take r.1).sum + s[r.1] := by
  rw [List.take_add_one, List.getElem?_eq_getElem r.2, Option.toList_some, List.sum_append,
    List.sum_singleton]

private lemma fin_sum_getElem_eq_sum : ∀ (s : List ℕ), (∑ r : Fin s.length, s[r.1]) = s.sum
  | [] => by simp
  | a :: rest => by
    change (∑ r : Fin (rest.length + 1), (a :: rest)[r.1]) = (a :: rest).sum
    rw [Fin.sum_univ_succ, List.sum_cons]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [fin_sum_getElem_eq_sum rest]

private lemma sliceBlock_eq_of_finsetLt {q k : ℕ} {s : List ℕ} (hsum : s.sum = k)
    {Q : Fin s.length → Finset (Fin q)}
    (hQlt : ∀ i j : Fin s.length, i < j → FinsetLt (Q i) (Q j))
    (hQcard : ∀ r : Fin s.length, (Q r).card = s[r.1])
    (hI : (Finset.univ.biUnion Q).card = k) (r : Fin s.length) :
    sliceBlock (Finset.univ.biUnion Q) hI s r = Q r := by
  have hj_lt_sum : ∀ j : Fin k, j.1 < s.sum := fun j ↦ by omega
  let blk : Fin k → Fin s.length := fun j ↦ (exists_unique_block_of_lt_sum s (hj_lt_sum j)).choose
  have hblk_spec : ∀ j : Fin k,
      (s.take (blk j).1).sum ≤ j.1 ∧ j.1 < (s.take ((blk j).1 + 1)).sum :=
    fun j ↦ (exists_unique_block_of_lt_sum s (hj_lt_sum j)).choose_spec
  have hblk_unique : ∀ (j : Fin k) (r' : Fin s.length),
      (s.take r'.1).sum ≤ j.1 → j.1 < (s.take (r'.1 + 1)).sum → blk j = r' := by
    intro j r' hlo hhi; obtain ⟨hlo0, hhi0⟩ := hblk_spec j; ext; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := take_sum_mono s (by omega : (blk j).1 + 1 ≤ r'.1); omega
    · have := take_sum_mono s (by omega : r'.1 + 1 ≤ (blk j).1); omega
  have hidx_lt : ∀ j : Fin k, j.1 - (s.take (blk j).1).sum < s[(blk j).1] := fun j ↦ by
    obtain ⟨hlo, hhi⟩ := hblk_spec j; rw [take_succ_sum_eq] at hhi; omega
  let f : Fin k → Fin q := fun j ↦
    (Q (blk j)).orderEmbOfFin (hQcard (blk j)) ⟨j.1 - (s.take (blk j).1).sum, hidx_lt j⟩
  have hcast : ∀ (r₁ r₂ : Fin s.length) (_ : r₁ = r₂) (m₁ : Fin s[r₁.1]) (m₂ : Fin s[r₂.1]),
      m₁.1 < m₂.1 →
      (Q r₁).orderEmbOfFin (hQcard r₁) m₁ < (Q r₂).orderEmbOfFin (hQcard r₂) m₂ := by
    intro r₁ r₂ hr m₁ m₂ hm; subst hr; exact ((Q r₁).orderEmbOfFin (hQcard r₁)).strictMono hm
  have hf_mono : StrictMono f := fun j₁ j₂ hj ↦ by
    rcases lt_trichotomy (blk j₁) (blk j₂) with hlt | heq | hgt
    · exact finsetLt_iff.mp (hQlt (blk j₁) (blk j₂) hlt) _ (Finset.orderEmbOfFin_mem _ _ _)
        _ (Finset.orderEmbOfFin_mem _ _ _)
    · dsimp only [f]
      have hlo₁ := (hblk_spec j₁).1; have hj12 : j₁.1 < j₂.1 := hj
      exact hcast (blk j₁) (blk j₂) heq _ _ (by dsimp only; rw [heq] at hlo₁ ⊢; omega)
    · exfalso; have := take_sum_mono s (by omega : (blk j₂).1 + 1 ≤ (blk j₁).1)
      have := (hblk_spec j₂).2; have := (hblk_spec j₁).1; have : j₁.1 < j₂.1 := hj; omega
  have hf_eq : f = (Finset.univ.biUnion Q).orderEmbOfFin hI :=
    Finset.orderEmbOfFin_unique hI
      (fun j ↦ Finset.mem_biUnion.mpr ⟨blk j, Finset.mem_univ _, Finset.orderEmbOfFin_mem _ _ _⟩)
      hf_mono
  ext x; simp only [sliceBlock_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, ← hf_eq]
  refine ⟨fun ⟨j, ⟨hlo, hhi⟩, hx⟩ ↦ hx ▸ hblk_unique j r hlo hhi ▸ Finset.orderEmbOfFin_mem _ _ _,
    fun hxQr ↦ ?_⟩
  obtain ⟨m, rfl⟩ : x ∈ Set.range ((Q r).orderEmbOfFin (hQcard r)) := by
    rwa [Finset.range_orderEmbOfFin]
  have hm_lt_k : (s.take r.1).sum + m.1 < k := by
    have hle_all : (s.take (r.1 + 1)).sum ≤ s.sum := by
      simpa using take_sum_mono s (by omega : r.1 + 1 ≤ s.length)
    have := take_succ_sum_eq s r; omega
  let j : Fin k := ⟨(s.take r.1).sum + m.1, hm_lt_k⟩
  have hlo : (s.take r.1).sum ≤ j.1 := Nat.le_add_right _ _
  have hhi : j.1 < (s.take (r.1 + 1)).sum := by
    rw [take_succ_sum_eq]; exact Nat.add_lt_add_left m.2 _
  have hbr : blk j = r := hblk_unique j r hlo hhi
  have hcast2 : ∀ (r₁ r₂ : Fin s.length) (_ : r₁ = r₂) (m₁ : Fin s[r₁.1]) (m₂ : Fin s[r₂.1]),
      m₁.1 = m₂.1 →
      (Q r₁).orderEmbOfFin (hQcard r₁) m₁ = (Q r₂).orderEmbOfFin (hQcard r₂) m₂ := by
    intro r₁ r₂ hr m₁ m₂ hm; subst hr; exact congrArg _ (Fin.ext hm)
  exact ⟨j, ⟨hlo, hhi⟩,
    hcast2 (blk j) r hbr ⟨j.1 - (s.take (blk j).1).sum, hidx_lt j⟩ m (by simp [j, hbr])⟩

/-- Establishing `UniformBlockSignature S k (varsigma τ) H` from a uniform `tauVec` and cycle `H`
across all `k`-element subsets of `Fin q`. -/
theorem uniformBlockSignature_of_uniform_tau {α : Type*} {q k : ℕ} (S : ReducedChordSystem α q)
    (hk : 1 ≤ k) (hkq : k ≤ q) {τ : Fin k → ZMod 2} {H : Set α}
    (hHcyc : S.N.IsCycle H) (hHsub : H ⊆ S.C₁ ∪ S.C₂)
    (huni : ∀ (I : Finset (Fin q)) (hI : I.card = k),
      ∃ I₁ I₂ : Finset (Fin q),
        S.IsITriple I I₁ I₂ H ∧
        I.min' (Finset.card_pos.mp (by omega)) ∈ I₁ ∧
        tauVec k I I₁ hI = τ) :
    UniformBlockSignature S k (varsigma τ) H := by
  obtain ⟨I₀, -, hI₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
    (by simpa using hkq)
  obtain ⟨I₀₁, I₀₂, hT₀, hmin₀, hτ₀⟩ := huni I₀ hI₀
  have hT₀unp := S.isITriple_iff.mp hT₀
  have h0 : τ ⟨0, by omega⟩ = 1 := hτ₀ ▸ tauVec_zero_eq_one hI₀ (by omega) hmin₀
  have h1 : ∃ j : Fin k, τ j = 0 := hτ₀ ▸ exists_tauVec_eq_zero hI₀ hT₀unp.1
    (hT₀unp.2.1 ▸ Finset.subset_union_right) hT₀unp.2.2.2.1
  refine ⟨two_le_length_varsigma h0 h1, one_le_getElem_varsigma τ, varsigma_sum τ,
    hHcyc, hHsub, fun Q hQlt hQcard ↦ ?_⟩
  have hQdj : Pairwise fun i j : Fin (varsigma τ).length ↦ Disjoint (Q i) (Q j) := fun i j hij ↦
    (lt_or_gt_of_ne hij).elim (fun h ↦ (hQlt i j h).disjoint) (fun h ↦ (hQlt j i h).disjoint.symm)
  have hIcard : (Finset.univ.biUnion Q).card = k := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hQdj hij)]
    simp only [hQcard]; rw [fin_sum_getElem_eq_sum, varsigma_sum]
  obtain ⟨I₁, I₂, hTI, -, hτI⟩ := huni (Finset.univ.biUnion Q) hIcard
  have hTIunp := S.isITriple_iff.mp hTI
  obtain ⟨hI₁eq, hI₂eq⟩ := tauVec_alternating_blocks hIcard hTIunp.1 hTIunp.2.1 hτI h0
  have hslice := sliceBlock_eq_of_finsetLt (varsigma_sum τ) hQlt hQcard hIcard
  have hR₁ : I₁ = evenBlocksUnion Q :=
    hI₁eq.trans (Finset.biUnion_congr rfl fun r _ ↦ by rw [hslice r])
  have hR₂ : I₂ = oddBlocksUnion Q :=
    hI₂eq.trans (Finset.biUnion_congr rfl fun r _ ↦ by rw [hslice r])
  rwa [evenBlocksUnion_union_oddBlocksUnion, ← hR₁, ← hR₂]

end SameSignature

/-! ### 3. Parity-Preserving Block Expansion -/

section ParityBlockExpansion

private lemma symmDiff_three_inserts {β : Type*} [DecidableEq β] (B : Finset β)
    {x₀ x₁ x₂ : β} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    (hx₀ : x₀ ∉ B) (hx₁ : x₁ ∉ B) (hx₂ : x₂ ∉ B) :
    symmDiff (symmDiff (insert x₀ B) (insert x₁ B)) (insert x₂ B) =
      insert x₀ (insert x₁ (insert x₂ B)) := by
  ext y; simp only [Finset.mem_symmDiff, Finset.mem_insert]
  rcases eq_or_ne y x₀ with rfl | hy0; · simp [h01, h02, hx₀]
  rcases eq_or_ne y x₁ with rfl | hy1; · simp [Ne.symm h01, h12, hx₁]
  rcases eq_or_ne y x₂ with rfl | hy2; · simp [Ne.symm h02, Ne.symm h12, hx₂]
  by_cases hyB : y ∈ B <;> simp [hy0, hy1, hy2, hyB]

private lemma isITriple_three_left {α : Type*} {q : ℕ} (S : ReducedChordSystem α q)
    {B R₂ : Finset (Fin q)} {H : Set α} {x₀ x₁ x₂ : Fin q}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    (hx₀B : x₀ ∉ B) (hx₁B : x₁ ∉ B) (hx₂B : x₂ ∉ B)
    (hx₀R : x₀ ∉ R₂) (hx₁R : x₁ ∉ R₂) (hx₂R : x₂ ∉ R₂) (hdjB : Disjoint B R₂)
    (hT₀ : S.IsITriple (insert x₀ B ∪ R₂) (insert x₀ B) R₂ H)
    (hT₁ : S.IsITriple (insert x₁ B ∪ R₂) (insert x₁ B) R₂ H)
    (hT₂ : S.IsITriple (insert x₂ B ∪ R₂) (insert x₂ B) R₂ H) :
    S.IsITriple (insert x₀ (insert x₁ (insert x₂ B)) ∪ R₂)
      (insert x₀ (insert x₁ (insert x₂ B))) R₂ H := by
  set R₁ := insert x₀ (insert x₁ (insert x₂ B))
  obtain ⟨hdj₀, -, -, hR₂ne, hHcyc, hHsub, G₁₀, G₂₀, hG₁₀, hG₂₀, hGdj₀, hGu₀, _, hGX₂₀, hGH₀⟩ :=
    S.isITriple_iff.mp hT₀
  obtain ⟨hdj₁, -, -, -, -, -, G₁₁, G₂₁, hG₁₁, _, hGdj₁, hGu₁, _, _, hGH₁⟩ :=
    S.isITriple_iff.mp hT₁
  obtain ⟨hdj₂, -, -, -, -, -, G₁₂, G₂₂, hG₁₂, _, hGdj₂, hGu₂, _, _, hGH₂⟩ :=
    S.isITriple_iff.mp hT₂
  have hG₁₀_eq : G₁₀ = symmDiff (S.cycleD (insert x₀ B)) H := by
    rw [← hGH₀, symmDiff_symmDiff_cancel_left]
  have hG₁₁_eq : G₁₁ = symmDiff (S.cycleD (insert x₁ B)) H := by
    rw [← hGH₁, symmDiff_symmDiff_cancel_left]
  have hG₁₂_eq : G₁₂ = symmDiff (S.cycleD (insert x₂ B)) H := by
    rw [← hGH₂, symmDiff_symmDiff_cancel_left]
  have partner_eq : ∀ {A : Finset (Fin q)} {G₁ G₂ : Set α},
      Disjoint A R₂ → Disjoint G₁ G₂ → G₁ ∪ G₂ = symmDiff (S.cycleD (A ∪ R₂)) S.C₁ →
      G₁ = symmDiff (S.cycleD A) H → G₂ = symmDiff (S.cycleD R₂) (symmDiff H S.C₁) := by
    intro A G₁ G₂ hAd hGd hGu hG₁
    have hsd : symmDiff G₁ G₂ = symmDiff (symmDiff (S.cycleD A) (S.cycleD R₂)) S.C₁ := by
      rw [hGd.symmDiff_eq_sup, hGu, S.cycleD_union_disjoint hAd]
    have h2 : G₂ = symmDiff G₁ (symmDiff (symmDiff (S.cycleD A) (S.cycleD R₂)) S.C₁) := by
      rw [← hsd, symmDiff_symmDiff_cancel_left]
    rw [h2, hG₁]; ext e
    by_cases hA : e ∈ S.cycleD A <;> by_cases hR : e ∈ S.cycleD R₂ <;>
      by_cases hH : e ∈ H <;> by_cases hC : e ∈ S.C₁ <;> simp [mem_symmDiff, hA, hR, hH, hC]
  have hG₂₀_eq := partner_eq hdj₀ hGdj₀ hGu₀ hG₁₀_eq
  have hG₂₁_eq := partner_eq hdj₁ hGdj₁ hGu₁ hG₁₁_eq
  have hG₂₂_eq := partner_eq hdj₂ hGdj₂ hGu₂ hG₁₂_eq
  let G₁ := symmDiff (symmDiff G₁₀ G₁₁) G₁₂
  have hG₁cyc : S.N.IsCycle G₁ := (hG₁₀.symmDiff hG₁₁ S.isBinary).symmDiff hG₁₂ S.isBinary
  have hGdj : Disjoint G₁ G₂₀ := Set.disjoint_left.mpr fun e heG₁ heG₂₀ ↦ by
    have hn0 : e ∉ G₁₀ := Disjoint.notMem_of_mem_right hGdj₀ heG₂₀
    have hn1 : e ∉ G₁₁ := Disjoint.notMem_of_mem_right hGdj₁ (hG₂₁_eq.trans hG₂₀_eq.symm ▸ heG₂₀)
    have hn2 : e ∉ G₁₂ := Disjoint.notMem_of_mem_right hGdj₂ (hG₂₂_eq.trans hG₂₀_eq.symm ▸ heG₂₀)
    simp only [G₁, mem_symmDiff, hn0, hn1, hn2] at heG₁; tauto
  have hDR₁ : S.cycleD R₁ = symmDiff (symmDiff (S.cycleD (insert x₀ B)) (S.cycleD (insert x₁ B)))
      (S.cycleD (insert x₂ B)) := by
    rw [← S.cycleD_symmDiff, ← S.cycleD_symmDiff,
      symmDiff_three_inserts B h01 h02 h12 hx₀B hx₁B hx₂B]
  have hG₁_eq : G₁ = symmDiff (S.cycleD R₁) H := by
    dsimp only [G₁]; rw [hG₁₀_eq, hG₁₁_eq, hG₁₂_eq, hDR₁]; ext e
    by_cases d0 : e ∈ S.cycleD (insert x₀ B) <;> by_cases d1 : e ∈ S.cycleD (insert x₁ B) <;>
      by_cases d2 : e ∈ S.cycleD (insert x₂ B) <;> by_cases hH : e ∈ H <;>
      simp [mem_symmDiff, d0, d1, d2, hH]
  have hR₁dj : Disjoint R₁ R₂ := by
    simp only [R₁, Finset.disjoint_insert_left]; exact ⟨hx₀R, hx₁R, hx₂R, hdjB⟩
  have hGu : G₁ ∪ G₂₀ = symmDiff (S.cycleD (R₁ ∪ R₂)) S.C₁ := by
    rw [← hGdj.symmDiff_eq_sup, hG₁_eq, hG₂₀_eq, S.cycleD_union_disjoint hR₁dj]; ext e
    by_cases d1 : e ∈ S.cycleD R₁ <;> by_cases d2 : e ∈ S.cycleD R₂ <;>
      by_cases hH : e ∈ H <;> by_cases hC : e ∈ S.C₁ <;> simp [mem_symmDiff, d1, d2, hH, hC]
  have hHdjX : Disjoint H S.setX := S.setX_def ▸ S.disjoint_X.mono_left hHsub
  have hGX₁ : G₁ ∩ S.setX = S.cycleD R₁ ∩ S.setX := by
    rw [hG₁_eq]; ext e; simp only [mem_inter_iff, mem_symmDiff]
    exact ⟨fun ⟨h, heX⟩ ↦ ⟨h.elim And.left fun ⟨heH, _⟩ ↦ (hHdjX.le_bot ⟨heH, heX⟩).elim, heX⟩,
      fun ⟨heD, heX⟩ ↦ ⟨Or.inl ⟨heD, fun heH ↦ hHdjX.le_bot ⟨heH, heX⟩⟩, heX⟩⟩
  exact S.isITriple_iff.mpr ⟨hR₁dj, rfl, ⟨x₀, Finset.mem_insert_self _ _⟩, hR₂ne, hHcyc, hHsub,
    G₁, G₂₀, hG₁cyc, hG₂₀, hGdj, hGu, hGX₁, hGX₂₀, by rw [hG₁_eq, symmDiff_symmDiff_cancel_left]⟩

private lemma biUnion_ite_update_insert {ℓ q : ℕ} (P : Fin ℓ → Prop) [DecidablePred P]
    (Q : Fin ℓ → Finset (Fin q)) {r₀ : Fin ℓ} (hr₀ : P r₀) (x : Fin q) (A : Finset (Fin q)) :
    (Finset.univ.biUnion fun r : Fin ℓ ↦
        if P r then Function.update Q r₀ (insert x A) r else ∅) =
      insert x (Finset.univ.biUnion fun r : Fin ℓ ↦
        if P r then Function.update Q r₀ A r else ∅) := by
  ext y; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
  refine ⟨fun ⟨r, hy⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_ne r r₀ with rfl | hr
    · simp only [hr₀, ↓reduceIte, Function.update_self, Finset.mem_insert] at hy
      exact hy.imp id fun hyA ↦ ⟨r, by simp [hr₀, hyA]⟩
    · exact Or.inr ⟨r, by simpa [hr] using hy⟩
  · rcases h with rfl | ⟨r, hy⟩
    · exact ⟨r₀, by simp [hr₀]⟩
    · rcases eq_or_ne r r₀ with rfl | hr
      · simp only [hr₀, ↓reduceIte, Function.update_self] at hy; exact ⟨r, by simp [hr₀, hy]⟩
      · exact ⟨r, by simpa [hr] using hy⟩

private lemma biUnion_ite_update_of_not {ℓ q : ℕ} (P : Fin ℓ → Prop) [DecidablePred P]
    (Q : Fin ℓ → Finset (Fin q)) {r₀ : Fin ℓ} (hr₀ : ¬ P r₀) (A : Finset (Fin q)) :
    (Finset.univ.biUnion fun r : Fin ℓ ↦ if P r then Function.update Q r₀ A r else ∅) =
      Finset.univ.biUnion fun r : Fin ℓ ↦ if P r then Q r else ∅ :=
  Finset.biUnion_congr rfl fun r _ ↦ by
    rcases eq_or_ne r r₀ with rfl | hr
    · simp [hr₀]
    · simp [hr]

private lemma notMem_biUnion_ite_update {ℓ q : ℕ} (P : Fin ℓ → Prop) [DecidablePred P]
    (Q : Fin ℓ → Finset (Fin q)) {r₀ : Fin ℓ} {Qbase : Finset (Fin q)}
    (hQdj : ∀ r ≠ r₀, Disjoint (Q r₀) (Q r)) {x : Fin q} (hxQ : x ∈ Q r₀) (hxnb : x ∉ Qbase) :
    x ∉ Finset.univ.biUnion fun r : Fin ℓ ↦
      if P r then Function.update Q r₀ Qbase r else ∅ := by
  rw [Finset.mem_biUnion]; rintro ⟨r, -, hxr⟩
  by_cases hP : P r <;> simp only [hP, ↓reduceIte, Finset.notMem_empty] at hxr
  rcases eq_or_ne r r₀ with rfl | hr
  · simp only [Function.update_self] at hxr; exact hxnb hxr
  · simp only [Function.update_of_ne hr] at hxr
    exact Finset.disjoint_left.mp (hQdj r hr) hxQ hxr

private lemma notMem_biUnion_ite_of_not {ℓ q : ℕ} (P : Fin ℓ → Prop) [DecidablePred P]
    (Q : Fin ℓ → Finset (Fin q)) {r₀ : Fin ℓ} (hr₀ : ¬ P r₀)
    (hQdj : ∀ r ≠ r₀, Disjoint (Q r₀) (Q r)) {x : Fin q} (hxQ : x ∈ Q r₀) :
    x ∉ Finset.univ.biUnion fun r : Fin ℓ ↦ if P r then Q r else ∅ := by
  rw [Finset.mem_biUnion]; rintro ⟨r, -, hxr⟩
  by_cases hP : P r <;> simp only [hP, ↓reduceIte, Finset.notMem_empty] at hxr
  exact Finset.disjoint_left.mp (hQdj r fun h ↦ hr₀ (h ▸ hP)) hxQ hxr

/-- Parity-preserving block-expansion theorem: under `UniformBlockSignature S k s H`, any
`FinsetLt`-ordered tuple `(Q₀, …, Q_{ℓ-1})` of subsets of `Fin q` satisfying `s[r] ≤ (Q r).card`
and `(Q r).card % 2 = s[r.1] % 2` yields an `(evenBlocksUnion Q ∪ oddBlocksUnion Q)`-triple
`(evenBlocksUnion Q, oddBlocksUnion Q, H)`. -/
theorem lemma_parity_block_triple {α : Type*} {q k : ℕ} {S : ReducedChordSystem α q}
    {s : List ℕ} {H : Set α} (hubs : UniformBlockSignature S k s H)
    (Q : Fin s.length → Finset (Fin q))
    (hQlt : ∀ i j : Fin s.length, i < j → FinsetLt (Q i) (Q j))
    (hQge : ∀ r : Fin s.length, s[r.1] ≤ (Q r).card)
    (hQpar : ∀ r : Fin s.length, (Q r).card % 2 = s[r.1] % 2) :
    S.IsITriple (evenBlocksUnion Q ∪ oddBlocksUnion Q)
      (evenBlocksUnion Q) (oddBlocksUnion Q) H := by
  suffices hmain : ∀ (M : ℕ) (Q : Fin s.length → Finset (Fin q)),
      (∑ r : Fin s.length, ((Q r).card - s[r.1])) = M →
      (∀ i j : Fin s.length, i < j → FinsetLt (Q i) (Q j)) →
      (∀ r : Fin s.length, s[r.1] ≤ (Q r).card) →
      (∀ r : Fin s.length, (Q r).card % 2 = s[r.1] % 2) →
      S.IsITriple (evenBlocksUnion Q ∪ oddBlocksUnion Q)
        (evenBlocksUnion Q) (oddBlocksUnion Q) H from
    hmain _ Q rfl hQlt hQge hQpar
  intro M; induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro Q hM hlt hge hpar
    obtain ⟨-, hpos, -, -, -, hbase⟩ := uniformBlockSignature_iff.mp hubs
    by_cases hM0 : M = 0
    · subst hM0
      have heq_zero := Finset.sum_eq_zero_iff.mp hM
      exact hbase Q hlt fun r ↦ by have := heq_zero r (Finset.mem_univ r); have := hge r; omega
    · have hex : ∃ r₀ : Fin s.length, 0 < (Q r₀).card - s[r₀.1] := by
        by_contra! hle0
        exact hM0 (hM.symm.trans (Finset.sum_eq_zero fun r _ ↦ Nat.eq_zero_of_le_zero (hle0 r)))
      obtain ⟨r₀, hr₀⟩ := hex
      have hspos := hpos r₀; have hpar₀ := hpar r₀
      let emb := (Q r₀).orderEmbOfFin rfl
      let x₀ : Fin q := emb ⟨0, by omega⟩
      let x₁ : Fin q := emb ⟨1, by omega⟩
      let x₂ : Fin q := emb ⟨2, by omega⟩
      have hx₀Q : x₀ ∈ Q r₀ := Finset.orderEmbOfFin_mem _ _ _
      have hx₁Q : x₁ ∈ Q r₀ := Finset.orderEmbOfFin_mem _ _ _
      have hx₂Q : x₂ ∈ Q r₀ := Finset.orderEmbOfFin_mem _ _ _
      have h01 : x₀ ≠ x₁ := emb.injective.ne (Fin.ne_of_val_ne (by simp))
      have h02 : x₀ ≠ x₂ := emb.injective.ne (Fin.ne_of_val_ne (by simp))
      have h12 : x₁ ≠ x₂ := emb.injective.ne (Fin.ne_of_val_ne (by simp))
      let Qbase : Finset (Fin q) := (((Q r₀).erase x₂).erase x₁).erase x₀
      have hx₀nb : x₀ ∉ Qbase := Finset.notMem_erase _ _
      have hx₁nb : x₁ ∉ Qbase := fun h ↦ Finset.notMem_erase x₁ _ (Finset.mem_of_mem_erase h)
      have hx₂nb : x₂ ∉ Qbase := fun h ↦
        Finset.notMem_erase x₂ _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hQr₀_eq : Q r₀ = insert x₀ (insert x₁ (insert x₂ Qbase)) := by
        ext y; simp only [Qbase, Finset.mem_insert, Finset.mem_erase]
        rcases eq_or_ne y x₀ with rfl | hy0; · simp [hx₀Q]
        rcases eq_or_ne y x₁ with rfl | hy1; · simp [hy0, hx₁Q]
        by_cases hy2 : y = x₂ <;> simp [hy0, hy1, hy2, hx₂Q]
      have hQbase_sub : Qbase ⊆ Q r₀ :=
        (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have hQbase_card : Qbase.card + 3 = (Q r₀).card := by
        rw [hQr₀_eq, Finset.card_insert_of_notMem (by simp [h01, h02, hx₀nb]),
          Finset.card_insert_of_notMem (by simp [h12, hx₁nb]), Finset.card_insert_of_notMem hx₂nb]
      have hstep : ∀ x ∈ Q r₀, x ∉ Qbase →
          let Q' := Function.update Q r₀ (insert x Qbase)
          S.IsITriple (evenBlocksUnion Q' ∪ oddBlocksUnion Q')
            (evenBlocksUnion Q') (oddBlocksUnion Q') H := by
        intro x hxQ hxnb
        let Q' := Function.update Q r₀ (insert x Qbase)
        have hci : (insert x Qbase).card = (Q r₀).card - 2 := by
          rw [Finset.card_insert_of_notMem hxnb]; omega
        have hsub' : ∀ r, Q' r ⊆ Q r := fun r ↦ by
          by_cases hr : r = r₀
          · rw [hr]; simp [Q', Finset.insert_subset_iff, hxQ, hQbase_sub]
          · simp [Q', hr]
        have hge' : ∀ r, s[r.1] ≤ (Q' r).card := fun r ↦ by
          by_cases hr : r = r₀
          · rw [hr]; simp only [Q', Function.update_self, hci]; have := hge r₀; omega
          · simp only [Q', Function.update_of_ne hr]; exact hge r
        have hpar' : ∀ r, (Q' r).card % 2 = s[r.1] % 2 := fun r ↦ by
          by_cases hr : r = r₀
          · rw [hr]; simp only [Q', Function.update_self, hci]; omega
          · simp only [Q', Function.update_of_ne hr]; exact hpar r
        refine ih _ ?_ Q' rfl (fun i j hij ↦ (hlt i j hij).mono (hsub' i) (hsub' j)) hge' hpar'
        rw [← hM]; refine Finset.sum_lt_sum (fun r _ ↦ ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
        · by_cases hr : r = r₀
          · rw [hr]; simp only [Q', Function.update_self, hci]; omega
          · simp only [Q', Function.update_of_ne hr]; exact le_rfl
        · simp only [Q', Function.update_self, hci]; omega
      have hall_dj : Pairwise fun i j : Fin s.length ↦ Disjoint (Q i) (Q j) := fun i j hij ↦
        (lt_or_gt_of_ne hij).elim (fun h ↦ (hlt i j h).disjoint)
          (fun h ↦ (hlt j i h).disjoint.symm)
      have hQdj : ∀ r ≠ r₀, Disjoint (Q r₀) (Q r) := fun r hne ↦ hall_dj hne.symm
      let Qb := Function.update Q r₀ Qbase
      have hQb_sub : ∀ r, Qb r ⊆ Q r := fun r ↦ by
        by_cases hr : r = r₀
        · rw [hr]; simpa [Qb] using hQbase_sub
        · simp [Qb, hr]
      have hdj_eo_Qb : Disjoint (evenBlocksUnion Qb) (oddBlocksUnion Qb) := by
        rw [evenBlocksUnion_def, oddBlocksUnion_def, Finset.disjoint_biUnion_left]
        intro i _; rw [Finset.disjoint_biUnion_right]; intro j _
        by_cases hi : Even i.1 <;> by_cases hj : Odd j.1 <;> simp only [hi, hj, ↓reduceIte]
        · exact (hall_dj fun h ↦ (Nat.not_even_iff_odd.mpr hj) (congrArg Fin.val h ▸ hi)).mono
            (hQb_sub i) (hQb_sub j)
        all_goals simp
      rcases Nat.even_or_odd r₀.1 with hev | hod
      · have hev_upd : ∀ x A, evenBlocksUnion (Function.update Q r₀ (insert x A)) =
            insert x (evenBlocksUnion (Function.update Q r₀ A)) :=
          fun x A ↦ biUnion_ite_update_insert (fun r ↦ Even r.1) Q hev x A
        have hod_upd : ∀ A, oddBlocksUnion (Function.update Q r₀ A) = oddBlocksUnion Q :=
          fun A ↦ biUnion_ite_update_of_not (fun r ↦ Odd r.1) Q (Nat.not_odd_iff_even.mpr hev) A
        have hev_Q : evenBlocksUnion Q =
            insert x₀ (insert x₁ (insert x₂ (evenBlocksUnion Qb))) := by
          conv_lhs => rw [← Function.update_eq_self r₀ Q, hQr₀_eq]
          rw [hev_upd, hev_upd, hev_upd]
        have hT0 := hstep x₀ hx₀Q hx₀nb; have hT1 := hstep x₁ hx₁Q hx₁nb
        have hT2 := hstep x₂ hx₂Q hx₂nb
        simp only [hev_upd, hod_upd] at hT0 hT1 hT2
        rw [hev_Q]
        exact isITriple_three_left S (B := evenBlocksUnion Qb) (R₂ := oddBlocksUnion Q) h01 h02 h12
          (notMem_biUnion_ite_update (fun r ↦ Even r.1) Q hQdj hx₀Q hx₀nb)
          (notMem_biUnion_ite_update (fun r ↦ Even r.1) Q hQdj hx₁Q hx₁nb)
          (notMem_biUnion_ite_update (fun r ↦ Even r.1) Q hQdj hx₂Q hx₂nb)
          (notMem_biUnion_ite_of_not (fun r ↦ Odd r.1) Q (Nat.not_odd_iff_even.mpr hev) hQdj hx₀Q)
          (notMem_biUnion_ite_of_not (fun r ↦ Odd r.1) Q (Nat.not_odd_iff_even.mpr hev) hQdj hx₁Q)
          (notMem_biUnion_ite_of_not (fun r ↦ Odd r.1) Q (Nat.not_odd_iff_even.mpr hev) hQdj hx₂Q)
          (by simpa [Qb, hod_upd Qbase] using hdj_eo_Qb) hT0 hT1 hT2
      · have hod_upd : ∀ x A, oddBlocksUnion (Function.update Q r₀ (insert x A)) =
            insert x (oddBlocksUnion (Function.update Q r₀ A)) :=
          fun x A ↦ biUnion_ite_update_insert (fun r ↦ Odd r.1) Q hod x A
        have hev_upd : ∀ A, evenBlocksUnion (Function.update Q r₀ A) = evenBlocksUnion Q :=
          fun A ↦ biUnion_ite_update_of_not (fun r ↦ Even r.1) Q (Nat.not_even_iff_odd.mpr hod) A
        have hod_Q : oddBlocksUnion Q =
            insert x₀ (insert x₁ (insert x₂ (oddBlocksUnion Qb))) := by
          conv_lhs => rw [← Function.update_eq_self r₀ Q, hQr₀_eq]
          rw [hod_upd, hod_upd, hod_upd]
        have hT0 := (hstep x₀ hx₀Q hx₀nb).symm; have hT1 := (hstep x₁ hx₁Q hx₁nb).symm
        have hT2 := (hstep x₂ hx₂Q hx₂nb).symm
        simp only [hev_upd, hod_upd] at hT0 hT1 hT2
        rw [Finset.union_comm] at hT0 hT1 hT2
        have hcomb := isITriple_three_left S (B := oddBlocksUnion Qb) (R₂ := evenBlocksUnion Q)
          h01 h02 h12
          (notMem_biUnion_ite_update (fun r ↦ Odd r.1) Q hQdj hx₀Q hx₀nb)
          (notMem_biUnion_ite_update (fun r ↦ Odd r.1) Q hQdj hx₁Q hx₁nb)
          (notMem_biUnion_ite_update (fun r ↦ Odd r.1) Q hQdj hx₂Q hx₂nb)
          (notMem_biUnion_ite_of_not (fun r ↦ Even r.1) Q (Nat.not_even_iff_odd.mpr hod) hQdj hx₀Q)
          (notMem_biUnion_ite_of_not (fun r ↦ Even r.1) Q (Nat.not_even_iff_odd.mpr hod) hQdj hx₁Q)
          (notMem_biUnion_ite_of_not (fun r ↦ Even r.1) Q (Nat.not_even_iff_odd.mpr hod) hQdj hx₂Q)
          (by simpa [Qb, hev_upd Qbase] using hdj_eo_Qb.symm) hT0 hT1 hT2
        have hres := hcomb.symm
        rw [symmDiff_symmDiff_cancel_right, Finset.union_comm] at hres
        rwa [hod_Q]

end ParityBlockExpansion

/-! ### 4. Balanced Sequences and Canonical Block Sizes -/

section BalancedSequences

/-- Alternating sum $b_m - b_{m-1} + \cdots + (-1)^{m+1} b_1$ of a finite integer list
`b = [b_1, …, b_m]`. -/
def altSum (b : List ℤ) : ℤ :=
  ∑ j : Fin b.length, (-1 : ℤ) ^ (b.length - 1 - j.1) * b[j.1]

/-- Unfolded definition of `altSum`. -/
lemma altSum_def (b : List ℤ) :
    altSum b = ∑ j : Fin b.length, (-1 : ℤ) ^ (b.length - 1 - j.1) * b[j.1] := by rfl

@[simp]
lemma altSum_nil : altSum [] = 0 := by
  simp [altSum_def]

lemma altSum_append_singleton (l : List ℤ) (x : ℤ) :
    altSum (l ++ [x]) = x - altSum l := by
  rw [altSum_def, altSum_def]
  have hlen : (l ++ [x]).length = l.length + 1 := by simp
  let e : Fin (l.length + 1) ≃ Fin (l ++ [x]).length := finCongr hlen.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  have hlast : (-1 : ℤ) ^ ((l ++ [x]).length - 1 - (e (Fin.last l.length)).1) *
      (l ++ [x])[(e (Fin.last l.length)).1] = x := by simp [e, hlen]
  have hinit : (∑ i : Fin l.length, (-1 : ℤ) ^ ((l ++ [x]).length - 1 - (e i.castSucc).1) *
      (l ++ [x])[(e i.castSucc).1]) =
        - ∑ j : Fin l.length, (-1 : ℤ) ^ (l.length - 1 - j.1) * l[j.1] := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_val : (e j.castSucc).1 = j.1 := rfl
    simp only [hj_val, hlen, Nat.add_sub_cancel, List.getElem_append_left j.2]
    rw [show l.length - j.1 = (l.length - 1 - j.1) + 1 by omega, pow_succ]; ring
  rw [hinit, hlast]; ring

/-- Balanced integer sequence predicate:
- (B1) `altSum b = 0`, and
- (B2) for all `1 ≤ i < b.length`, `0 ≤ altSum (b.take i)`. -/
def IsBalancedSeq (b : List ℤ) : Prop :=
  altSum b = 0 ∧ ∀ i : ℕ, 1 ≤ i → i < b.length → 0 ≤ altSum (b.take i)

/-- Unfolded definition of `IsBalancedSeq`. -/
lemma isBalancedSeq_def (b : List ℤ) :
    IsBalancedSeq b ↔
      (altSum b = 0 ∧ ∀ i : ℕ, 1 ≤ i → i < b.length → 0 ≤ altSum (b.take i)) := Iff.rfl

/-- Logical characterization of `IsBalancedSeq`. -/
lemma isBalancedSeq_iff {b : List ℤ} :
    IsBalancedSeq b ↔
      altSum b = 0 ∧ ∀ i : ℕ, 1 ≤ i → i < b.length → 0 ≤ altSum (b.take i) := Iff.rfl

/-- Auxiliary boundary-vanishing nonnegative sequence $\mu_0, \mu_1, \dots, \mu_\ell$ associated to
a block-length list `s`: $\mu_0 = \mu_\ell = 0$ and $\mu_j = 2 \sum s + (\sum_{i < j} s_i \bmod 2)$
for $1 \le j \le \ell - 1$. -/
def muSeq (s : List ℕ) (j : Fin (s.length + 1)) : ℕ :=
  if j.1 = 0 ∨ j.1 = s.length then 0 else 2 * s.sum + (s.take j.1).sum % 2

/-- Unfolded definition of `muSeq`. -/
lemma muSeq_def (s : List ℕ) (j : Fin (s.length + 1)) :
    muSeq s j =
      if j.1 = 0 ∨ j.1 = s.length then 0 else 2 * s.sum + (s.take j.1).sum % 2 := by rfl

@[simp]
lemma muSeq_zero (s : List ℕ) : muSeq s 0 = 0 := by simp [muSeq_def]

@[simp]
lemma muSeq_last (s : List ℕ) : muSeq s (Fin.last s.length) = 0 := by simp [muSeq_def]

/-- Balanced positive block-size sequence $t_r = \mu_r + \mu_{r+1}$. -/
def tSeq (s : List ℕ) (r : Fin s.length) : ℕ :=
  muSeq s r.castSucc + muSeq s r.succ

/-- Unfolded definition of `tSeq`. -/
lemma tSeq_def (s : List ℕ) (r : Fin s.length) :
    tSeq s r = muSeq s r.castSucc + muSeq s r.succ := by rfl

private lemma altSum_take_ofFn_tSeq (s : List ℕ) :
    ∀ (i : ℕ) (hi : i ≤ s.length),
      altSum ((List.ofFn fun r : Fin s.length ↦ (tSeq s r : ℤ)).take i) =
        (muSeq s ⟨i, Nat.lt_succ_of_le hi⟩ : ℤ)
  | 0, _ => by simp
  | i + 1, hi => by
    have hi_lt : i < s.length := hi
    have htake : (List.ofFn fun r : Fin s.length ↦ (tSeq s r : ℤ)).take (i + 1) =
        (List.ofFn fun r : Fin s.length ↦ (tSeq s r : ℤ)).take i ++ [(tSeq s ⟨i, hi_lt⟩ : ℤ)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hi_lt]), Option.toList_some,
        List.getElem_ofFn]
    rw [htake, altSum_append_singleton, altSum_take_ofFn_tSeq s i (Nat.le_of_lt hi_lt)]
    simp only [tSeq_def, Fin.castSucc_mk, Fin.succ_mk, Nat.cast_add]; ring

/-- The integer sequence `[tSeq s 0, …, tSeq s (ℓ - 1)]` is balanced. -/
theorem isBalancedSeq_tSeq (s : List ℕ) :
    IsBalancedSeq (List.ofFn fun r : Fin s.length ↦ (tSeq s r : ℤ)) := by
  rw [isBalancedSeq_iff]; refine ⟨?_, fun i _ hi ↦ ?_⟩
  · have h := altSum_take_ofFn_tSeq s s.length le_rfl
    rw [List.take_of_length_le (by simp)] at h; simpa [muSeq_def] using h
  · rw [List.length_ofFn] at hi
    rw [altSum_take_ofFn_tSeq s i (Nat.le_of_lt hi)]; exact Int.natCast_nonneg _

/-- When `2 ≤ s.length`, every `tSeq s r` dominates `s[r]`. -/
theorem getElem_le_tSeq {s : List ℕ} (h2 : 2 ≤ s.length) (r : Fin s.length) :
    s[r.1] ≤ tSeq s r := by
  have hmem_le : s[r.1] ≤ s.sum := List.le_sum_of_mem (List.getElem_mem r.2)
  rw [tSeq_def, muSeq_def, muSeq_def]; simp only [Fin.val_castSucc, Fin.val_succ]
  by_cases hr0 : r.1 = 0
  · have h1 : ¬ (r.1 + 1 = 0 ∨ r.1 + 1 = s.length) := by omega
    simp only [h1, ↓reduceIte]; omega
  · have h0 : ¬ (r.1 = 0 ∨ r.1 = s.length) := by omega
    simp only [h0, ↓reduceIte]; omega

/-- When `Even s.sum`, every `tSeq s r` has the same parity as `s[r]`. -/
theorem tSeq_mod_two_eq {s : List ℕ} (heven : Even s.sum) (r : Fin s.length) :
    tSeq s r % 2 = s[r.1] % 2 := by
  have hmu_mod : ∀ j : Fin (s.length + 1), muSeq s j % 2 = (s.take j.1).sum % 2 := fun j ↦ by
    rw [muSeq_def]
    by_cases hj : j.1 = 0 ∨ j.1 = s.length
    · rcases hj with hj0 | hjl
      · simp [hj0]
      · simp only [hjl, or_true, ↓reduceIte, List.take_length]; exact (Nat.even_iff.mp heven).symm
    · simp only [hj, ↓reduceIte]; omega
  rw [tSeq_def, Nat.add_mod, hmu_mod r.castSucc, hmu_mod r.succ]
  simp only [Fin.val_castSucc, Fin.val_succ]; rw [take_succ_sum_eq]; omega

/-- Balanced block-size triple corollary: under `UniformBlockSignature S k s H` with `Even k`, any
`FinsetLt`-ordered tuple `Q` with `(Q r).card = tSeq s r` forms an
`(evenBlocksUnion Q ∪ oddBlocksUnion Q)`-triple. -/
theorem obs_balanced_triple {α : Type*} {q k : ℕ} {S : ReducedChordSystem α q}
    {s : List ℕ} {H : Set α} (hk : Even k) (hubs : UniformBlockSignature S k s H)
    (Q : Fin s.length → Finset (Fin q))
    (hQlt : ∀ i j : Fin s.length, i < j → FinsetLt (Q i) (Q j))
    (hQcard : ∀ r : Fin s.length, (Q r).card = tSeq s r) :
    S.IsITriple (evenBlocksUnion Q ∪ oddBlocksUnion Q)
      (evenBlocksUnion Q) (oddBlocksUnion Q) H := by
  obtain ⟨h2, -, hsum, -⟩ := uniformBlockSignature_iff.mp hubs
  exact lemma_parity_block_triple hubs Q hQlt
    (fun r ↦ hQcard r ▸ getElem_le_tSeq h2 r)
    (fun r ↦ hQcard r ▸ tSeq_mod_two_eq (hsum.symm ▸ hk) r)

end BalancedSequences

/-! ### 5. Four Pairwise Disjoint Triples -/

section DisjointTriples

/-- Explicit chord-count threshold `12 * k ^ 2 + 12 * k` sufficient to embed all `3 * ℓ` blocks of
the four-set construction into `Fin q`. -/
def disjointTriplesBound (k : ℕ) : ℕ :=
  12 * k ^ 2 + 12 * k

/-- Unfolded definition of `disjointTriplesBound`. -/
lemma disjointTriplesBound_def (k : ℕ) :
    disjointTriplesBound k = 12 * k ^ 2 + 12 * k := by rfl

private def finInterval (q lo len : ℕ) : Finset (Fin q) :=
  Finset.univ.filter fun x : Fin q ↦ lo ≤ x.1 ∧ x.1 < lo + len

@[simp]
private lemma mem_finInterval {q lo len : ℕ} {x : Fin q} :
    x ∈ finInterval q lo len ↔ lo ≤ x.1 ∧ x.1 < lo + len := by simp [finInterval]

private lemma card_finInterval {q lo len : ℕ} (h : lo + len ≤ q) :
    (finInterval q lo len).card = len := by
  have heq : finInterval q lo len = (Finset.univ : Finset (Fin len)).map
      ⟨fun m ↦ ⟨lo + m.1, by omega⟩,
        fun _ _ hab ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val hab))⟩ := by
    ext x; simp only [mem_finInterval, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨⟨x.1 - lo, by omega⟩, Fin.ext (Nat.add_sub_of_le hlo)⟩,
      fun ⟨m, hm⟩ ↦ hm ▸ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left m.2 _⟩⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma sum_le_length_mul : ∀ (L : List ℕ) (M : ℕ), (∀ x ∈ L, x ≤ M) → L.sum ≤ L.length * M
  | [], _, _ => by simp
  | a :: rest, M, h => by
    simp only [List.sum_cons, List.length_cons]
    calc a + rest.sum
      _ ≤ M + rest.length * M := Nat.add_le_add (h a List.mem_cons_self)
          (sum_le_length_mul rest M fun x hx ↦ h x (List.mem_cons_of_mem a hx))
      _ = (rest.length + 1) * M := by ring

private lemma length_le_sum_of_one_le : ∀ (s : List ℕ), (∀ x ∈ s, 1 ≤ x) → s.length ≤ s.sum
  | [], _ => by simp
  | a :: rest, h => by
    simp only [List.length_cons, List.sum_cons]
    have := h a List.mem_cons_self
    have := length_le_sum_of_one_le rest fun x hx ↦ h x (List.mem_cons_of_mem a hx); omega

private lemma finsetLt_of_consecutive {ℓ q : ℕ} {Q : Fin ℓ → Finset (Fin q)}
    (hne : ∀ r : Fin ℓ, (Q r).Nonempty)
    (hstep : ∀ (r : ℕ) (hr : r + 1 < ℓ), FinsetLt (Q ⟨r, by omega⟩) (Q ⟨r + 1, hr⟩)) :
    ∀ i j : Fin ℓ, i < j → FinsetLt (Q i) (Q j) := by
  suffices h : ∀ (d : ℕ) (i j : Fin ℓ), j.1 - i.1 = d → i < j → FinsetLt (Q i) (Q j) from
    fun i j hij ↦ h (j.1 - i.1) i j rfl hij
  intro d; induction d with
  | zero => intro i j hd hij; exfalso; have : i.1 < j.1 := hij; omega
  | succ d ih =>
    intro i j hd hij; have hij_val : i.1 < j.1 := hij
    by_cases hd0 : d = 0
    · subst hd0; have hj_eq : j = ⟨i.1 + 1, by omega⟩ := by ext; simp; omega
      exact hj_eq ▸ hstep i.1 (by omega)
    · let mid : Fin ℓ := ⟨j.1 - 1, by omega⟩
      have h1 := ih i mid (by simp [mid]; omega) (by change i.1 < j.1 - 1; omega)
      have hj_eq : j = ⟨mid.1 + 1, by simp [mid]; omega⟩ := by ext; simp [mid]; omega
      exact h1.trans_nonempty (hj_eq ▸ hstep mid.1 (by simp [mid]; omega)) (hne mid)

private def blockStep (s : List ℕ) : List ℕ :=
  List.ofFn fun r : Fin s.length ↦ tSeq s r + 2 * muSeq s r.succ

private def blockOff (s : List ℕ) (n : ℕ) : ℕ :=
  ((blockStep s).take n).sum

private lemma blockOff_succ (s : List ℕ) (r : Fin s.length) :
    blockOff s (r.1 + 1) = blockOff s r.1 + (tSeq s r + 2 * muSeq s r.succ) := by
  dsimp only [blockOff]
  rw [take_succ_sum_eq (blockStep s) ⟨r.1, by simp [blockStep, r.2]⟩]; simp [blockStep]

private lemma blockOff_mono (s : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    blockOff s a ≤ blockOff s b := take_sum_mono (blockStep s) hab

private lemma blockOff_le_q {s : List ℕ} {k q : ℕ}
    (hpos : ∀ r : Fin s.length, 1 ≤ s[r.1]) (hsum : s.sum = k)
    (hq : disjointTriplesBound k ≤ q) {n : ℕ} (hn : n ≤ s.length) :
    blockOff s n ≤ q := by
  have hmu_le : ∀ j : Fin (s.length + 1), muSeq s j ≤ 2 * k + 1 := fun j ↦ by
    rw [muSeq_def]; split_ifs
    · omega
    · have := Nat.mod_lt (s.take j.1).sum (by omega : 0 < 2); omega
  have hstep_le : ∀ x ∈ blockStep s, x ≤ 12 * k + 12 := by
    intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have := hmu_le i.castSucc; have := hmu_le i.succ; rw [tSeq_def]; omega
  have hlen_le_k : s.length ≤ k := hsum ▸ length_le_sum_of_one_le s fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact hpos ⟨i, hi⟩
  calc blockOff s n ≤ blockOff s s.length := blockOff_mono s hn
    _ = (blockStep s).sum := by rw [blockOff, List.take_of_length_le (by simp [blockStep])]
    _ ≤ (blockStep s).length * (12 * k + 12) := sum_le_length_mul _ _ hstep_le
    _ = s.length * (12 * k + 12) := by simp [blockStep]
    _ ≤ k * (12 * k + 12) := Nat.mul_le_mul_right _ hlen_le_k
    _ = disjointTriplesBound k := by rw [disjointTriplesBound_def]; ring
    _ ≤ q := hq

private def blockA (q : ℕ) (s : List ℕ) (r : Fin s.length) : Finset (Fin q) :=
  finInterval q (blockOff s r.1) (tSeq s r)

private def blockM (q : ℕ) (s : List ℕ) (b : Bool) (r : Fin s.length) : Finset (Fin q) :=
  finInterval q
    (if decide (Even r.1) = b then blockOff s r.1 + tSeq s r
      else blockOff s r.1 + tSeq s r + muSeq s r.succ)
    (muSeq s r.succ)

private lemma mem_blockA_bounds {q : ℕ} {s : List ℕ} (r : Fin s.length) {x : Fin q}
    (hx : x ∈ blockA q s r) :
    blockOff s r.1 ≤ x.1 ∧ x.1 < blockOff s r.1 + tSeq s r ∧
      x.1 < blockOff s (r.1 + 1) := by
  rw [blockA, mem_finInterval] at hx; have := blockOff_succ s r; exact ⟨hx.1, hx.2, by omega⟩

private lemma mem_blockM_bounds {q : ℕ} {s : List ℕ} (b : Bool) (r : Fin s.length) {x : Fin q}
    (hx : x ∈ blockM q s b r) :
    blockOff s r.1 + tSeq s r ≤ x.1 ∧ x.1 < blockOff s (r.1 + 1) ∧ r.1 + 1 < s.length := by
  rw [blockM, mem_finInterval] at hx; have hs := blockOff_succ s r
  have hlt_l : r.1 + 1 < s.length := by
    by_contra hge_l
    have heq_l : r.succ = Fin.last s.length := by ext; simp; omega
    rw [heq_l, muSeq_last] at hx; split_ifs at hx <;> omega
  split_ifs at hx <;> exact ⟨by omega, by omega, hlt_l⟩

private lemma disjoint_blockA_blockM (q : ℕ) (s : List ℕ) (b : Bool) (r₁ r₂ : Fin s.length) :
    Disjoint (blockA q s r₁) (blockM q s b r₂) := by
  rw [Finset.disjoint_left]; intro x hxA hxM
  obtain ⟨ha1, ha2, ha3⟩ := mem_blockA_bounds r₁ hxA
  obtain ⟨hm1, hm2, _⟩ := mem_blockM_bounds b r₂ hxM
  rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
  · have := blockOff_mono s (by omega : r₁.1 + 1 ≤ r₂.1); omega
  · have hr : r₁ = r₂ := Fin.ext heq; subst hr; omega
  · have := blockOff_mono s (by omega : r₂.1 + 1 ≤ r₁.1); omega

private lemma disjoint_blockM_true_false (q : ℕ) (s : List ℕ) (r₁ r₂ : Fin s.length) :
    Disjoint (blockM q s true r₁) (blockM q s false r₂) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
  · have := (mem_blockM_bounds true r₁ hx1).2.1; have := (mem_blockM_bounds false r₂ hx2).1
    have := blockOff_mono s (by omega : r₁.1 + 1 ≤ r₂.1); omega
  · have hr : r₁ = r₂ := Fin.ext heq; subst hr
    simp only [blockM, mem_finInterval] at hx1 hx2
    cases hd : decide (Even r₁.1) <;>
      simp only [hd, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at hx1 hx2 <;> omega
  · have := (mem_blockM_bounds true r₁ hx1).1; have := (mem_blockM_bounds false r₂ hx2).2.1
    have := blockOff_mono s (by omega : r₂.1 + 1 ≤ r₁.1); omega

private def disjointSetU (q : ℕ) (s : List ℕ) : Fin 4 → Finset (Fin q)
  | 0 => evenBlocksUnion (blockA q s)
  | 1 => Finset.univ.biUnion (blockM q s true)
  | 2 => Finset.univ.biUnion (blockM q s false)
  | 3 => oddBlocksUnion (blockA q s)

private lemma disjoint_disjointSetU (q : ℕ) (s : List ℕ) {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (disjointSetU q s i) (disjointSetU q s j) := by
  have h03 : Disjoint (disjointSetU q s 0) (disjointSetU q s 3) := by
    rw [disjointSetU, disjointSetU, evenBlocksUnion_def, oddBlocksUnion_def,
      Finset.disjoint_biUnion_left]
    intro r₁ _; rw [Finset.disjoint_biUnion_right]; intro r₂ _
    by_cases h1 : Even r₁.1 <;> by_cases h2 : Odd r₂.1 <;> simp only [h1, h2, ↓reduceIte]
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      have hne : r₁.1 ≠ r₂.1 := fun h ↦ (Nat.not_even_iff_odd.mpr h2) (h ▸ h1)
      obtain ⟨a1, _, a3⟩ := mem_blockA_bounds r₁ hx1; obtain ⟨b1, _, b3⟩ := mem_blockA_bounds r₂ hx2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := blockOff_mono s (by omega : r₁.1 + 1 ≤ r₂.1); omega
      · have := blockOff_mono s (by omega : r₂.1 + 1 ≤ r₁.1); omega
    all_goals simp
  have h0m : ∀ b, Disjoint (evenBlocksUnion (blockA q s)) (Finset.univ.biUnion (blockM q s b)) :=
    fun b ↦ by
      rw [evenBlocksUnion_def, Finset.disjoint_biUnion_left]; intro r₁ _
      rw [Finset.disjoint_biUnion_right]; intro r₂ _
      by_cases h1 : Even r₁.1 <;> simp [h1, disjoint_blockA_blockM q s b r₁ r₂]
  have hm3 : ∀ b, Disjoint (Finset.univ.biUnion (blockM q s b)) (oddBlocksUnion (blockA q s)) :=
    fun b ↦ by
      rw [oddBlocksUnion_def, Finset.disjoint_biUnion_left]; intro r₁ _
      rw [Finset.disjoint_biUnion_right]; intro r₂ _
      by_cases h2 : Odd r₂.1 <;> simp [h2, (disjoint_blockA_blockM q s b r₂ r₁).symm]
  have h12 : Disjoint (disjointSetU q s 1) (disjointSetU q s 2) := by
    rw [disjointSetU, disjointSetU, Finset.disjoint_biUnion_left]; intro r₁ _
    rw [Finset.disjoint_biUnion_right]; intro r₂ _; exact disjoint_blockM_true_false q s r₁ r₂
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  exacts [h0m true, h0m false, h03, (h0m true).symm, h12, hm3 true,
    (h0m false).symm, h12.symm, hm3 false, h03.symm, (hm3 true).symm, (hm3 false).symm]

private def shiftPair (q : ℕ) (s : List ℕ) (b : Bool) (r : Fin s.length) : Finset (Fin q) :=
  (if hr : 0 < r.1 then blockM q s b ⟨r.1 - 1, by omega⟩ else ∅) ∪ blockM q s b r

private lemma card_shiftPair {q k : ℕ} {s : List ℕ}
    (hpos : ∀ r : Fin s.length, 1 ≤ s[r.1]) (hsum : s.sum = k)
    (hq : disjointTriplesBound k ≤ q) (b : Bool) (r : Fin s.length) :
    (shiftPair q s b r).card = tSeq s r := by
  have hMc : ∀ i : Fin s.length, (blockM q s b i).card = muSeq s i.succ := fun i ↦
    card_finInterval (by
      have := blockOff_succ s i
      have := blockOff_le_q hpos hsum hq (n := i.1 + 1) i.2; split_ifs <;> omega)
  rw [shiftPair]; by_cases hr : 0 < r.1
  · simp only [hr, ↓reduceDIte]
    have hdj : Disjoint (blockM q s b ⟨r.1 - 1, by omega⟩) (blockM q s b r) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        have ub := (mem_blockM_bounds b ⟨r.1 - 1, by omega⟩ hx1).2.1
        have lb := (mem_blockM_bounds b r hx2).1
        dsimp only at ub; rw [Nat.sub_add_cancel hr] at ub; omega
    rw [Finset.card_union_of_disjoint hdj, hMc, hMc, tSeq_def]
    congr 2; ext; simp; omega
  · simp only [hr, ↓reduceDIte, Finset.empty_union, hMc, tSeq_def]
    rw [show r.castSucc = 0 by ext; simp; omega, muSeq_zero, zero_add]

private lemma biUnion_ite_shiftPair (q : ℕ) (s : List ℕ) (b : Bool)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n, ¬ P n → P (n + 1)) :
    (Finset.univ.biUnion fun r : Fin s.length ↦ if P r.1 then shiftPair q s b r else ∅) =
      Finset.univ.biUnion (blockM q s b) := by
  ext x; simp only [shiftPair, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨r, hx⟩ ↦ ?_, fun ⟨i, hxi⟩ ↦ ?_⟩
  · by_cases hp : P r.1 <;> simp only [hp, ↓reduceIte, Finset.mem_union, Finset.notMem_empty] at hx
    rcases hx with hx1 | hx2
    · by_cases hr : 0 < r.1 <;> simp only [hr, ↓reduceDIte, Finset.notMem_empty] at hx1
      exact ⟨⟨r.1 - 1, by omega⟩, hx1⟩
    · exact ⟨r, hx2⟩
  · by_cases hpi : P i.1
    · exact ⟨i, by simp [hpi, hxi]⟩
    · exact ⟨⟨i.1 + 1, (mem_blockM_bounds b i hxi).2.2⟩,
        by simp [hP i.1 hpi, Nat.succ_pos i.1, hxi]⟩

private lemma mem_shiftPair_lt {q : ℕ} {s : List ℕ} (b : Bool) (r : Fin s.length) {x : Fin q}
    (hx : x ∈ shiftPair q s b r) : x.1 < blockOff s (r.1 + 1) := by
  rcases Finset.mem_union.mp hx with hx1 | hx2
  · by_cases hr : 0 < r.1 <;> simp only [hr, ↓reduceDIte, Finset.notMem_empty] at hx1
    have ub := (mem_blockM_bounds b ⟨r.1 - 1, by omega⟩ hx1).2.1
    dsimp only at ub; rw [Nat.sub_add_cancel hr] at ub
    have := blockOff_mono s (by omega : r.1 ≤ r.1 + 1); omega
  · exact (mem_blockM_bounds b r hx2).2.1

private lemma mem_shiftPair_succ_ge {q : ℕ} {s : List ℕ} (b : Bool) (r : ℕ)
    (hr : r + 1 < s.length) {x : Fin q} (hx : x ∈ shiftPair q s b ⟨r + 1, hr⟩) :
    blockOff s r + tSeq s ⟨r, by omega⟩ ≤ x.1 := by
  have hp : 0 < (⟨r + 1, hr⟩ : Fin s.length).1 := Nat.succ_pos r
  simp only [shiftPair, hp, ↓reduceDIte, Finset.mem_union] at hx
  rcases hx with hx1 | hx2
  · rw [show (⟨(⟨r + 1, hr⟩ : Fin s.length).1 - 1, by omega⟩ : Fin s.length) = ⟨r, by omega⟩ by
      ext; simp] at hx1
    exact (mem_blockM_bounds b ⟨r, by omega⟩ hx1).1
  · have lb := (mem_blockM_bounds b ⟨r + 1, hr⟩ hx2).1
    have hs := blockOff_succ s ⟨r, by omega⟩; dsimp only at lb hs; omega

private lemma finsetLt_shiftPair_pair {q : ℕ} {s : List ℕ} (b₁ b₂ : Bool) (r : ℕ)
    (hr : r + 1 < s.length) (hb1 : decide (Even r) = b₁) (hb2 : decide (Even r) ≠ b₂) :
    FinsetLt (shiftPair q s b₁ ⟨r, by omega⟩) (shiftPair q s b₂ ⟨r + 1, hr⟩) := by
  rw [finsetLt_iff]; intro u hu v hv
  have hu_lt : u.1 < blockOff s r + tSeq s ⟨r, by omega⟩ +
      muSeq s (⟨r, by omega⟩ : Fin s.length).succ := by
    simp only [shiftPair, Finset.mem_union] at hu
    rcases hu with hu1 | hu2
    · by_cases hr0 : 0 < r
      · simp only [hr0, ↓reduceDIte] at hu1
        have ub := (mem_blockM_bounds b₁ ⟨r - 1, by omega⟩ hu1).2.1
        dsimp only at ub; rw [Nat.sub_add_cancel hr0] at ub; omega
      · simp [hr0] at hu1
    · simp only [blockM, mem_finInterval, hb1, ↓reduceIte] at hu2; exact hu2.2
  have hv_ge : blockOff s r + tSeq s ⟨r, by omega⟩ +
      muSeq s (⟨r, by omega⟩ : Fin s.length).succ ≤ v.1 := by
    simp only [shiftPair, Nat.succ_pos r, ↓reduceDIte, Finset.mem_union] at hv
    rcases hv with hv1 | hv2
    · have heqF : (⟨r + 1 - 1, by omega⟩ : Fin s.length) = ⟨r, by omega⟩ := by ext; simp
      rw [heqF] at hv1
      simp only [blockM, mem_finInterval, hb2, ↓reduceIte] at hv1; exact hv1.1
    · have lb := (mem_blockM_bounds b₂ ⟨r + 1, hr⟩ hv2).1
      have hs := blockOff_succ s ⟨r, by omega⟩; dsimp only at lb hs; omega
  exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le hu_lt hv_ge)

private lemma blocksUnion_ite_even {ℓ q : ℕ} (X Y : Fin ℓ → Finset (Fin q)) :
    evenBlocksUnion (fun n ↦ if Even n.1 then X n else Y n) = evenBlocksUnion X ∧
      oddBlocksUnion (fun n ↦ if Even n.1 then X n else Y n) = oddBlocksUnion Y :=
  ⟨Finset.biUnion_congr rfl fun n _ ↦ by by_cases h : Even n.1 <;> simp [h],
    Finset.biUnion_congr rfl fun n _ ↦ by
      by_cases h : Odd n.1 <;> simp [h, Nat.not_even_iff_odd.mpr]⟩

/-- Existence of four pairwise disjoint subsets `U 0, U 1, U 2, U 3 ⊆ Fin q` such that for every
`i < j` in `Fin 4`, `(U i, U j, H)` is a `(U i ∪ U j)`-triple with `k ≤ (U i ∪ U j).card`. -/
theorem lemma_disjoint_triples {α : Type*} {q k : ℕ} {S : ReducedChordSystem α q}
    {s : List ℕ} {H : Set α} (hk : Even k) (hq : disjointTriplesBound k ≤ q)
    (hubs : UniformBlockSignature S k s H) :
    ∃ U : Fin 4 → Finset (Fin q),
      (∀ i j : Fin 4, i ≠ j → Disjoint (U i) (U j)) ∧
      (∀ i j : Fin 4, i < j → S.IsITriple (U i ∪ U j) (U i) (U j) H) ∧
      (∀ i j : Fin 4, i < j → k ≤ (U i ∪ U j).card) := by
  obtain ⟨h2len, hpos, hsum, -⟩ := uniformBlockSignature_iff.mp hubs
  have hA_card : ∀ r, (blockA q s r).card = tSeq s r := fun r ↦
    card_finInterval (by
      have := blockOff_succ s r; have := blockOff_le_q hpos hsum hq (n := r.1 + 1) r.2; omega)
  have hsp_card : ∀ b r, (shiftPair q s b r).card = tSeq s r := card_shiftPair hpos hsum hq
  have hsp_ev : ∀ b, evenBlocksUnion (shiftPair q s b) = Finset.univ.biUnion (blockM q s b) :=
    fun b ↦ biUnion_ite_shiftPair q s b Even fun _ h ↦ Odd.add_one (Nat.not_even_iff_odd.mp h)
  have hsp_od : ∀ b, oddBlocksUnion (shiftPair q s b) = Finset.univ.biUnion (blockM q s b) :=
    fun b ↦ biUnion_ite_shiftPair q s b Odd fun _ h ↦ Even.add_one (Nat.not_odd_iff_even.mp h)
  let U := disjointSetU q s
  have apply_cfg : ∀ (i j : Fin 4) (Q : Fin s.length → Finset (Fin q)),
      evenBlocksUnion Q = U i → oddBlocksUnion Q = U j → (∀ r, (Q r).card = tSeq s r) →
      (∀ (r : ℕ) (hr : r + 1 < s.length), FinsetLt (Q ⟨r, by omega⟩) (Q ⟨r + 1, hr⟩)) →
      S.IsITriple (U i ∪ U j) (U i) (U j) H ∧ k ≤ (U i ∪ U j).card := by
    intro i j Q hevQ hodQ hQc hQstep
    have hQlt := finsetLt_of_consecutive
      (fun r ↦ Finset.card_pos.mp (hQc r ▸ (hpos r).trans (getElem_le_tSeq h2len r))) hQstep
    have hQdj : Pairwise fun a b ↦ Disjoint (Q a) (Q b) := fun a b hab ↦
      (lt_or_gt_of_ne hab).elim (fun h ↦ (hQlt a b h).disjoint)
        (fun h ↦ (hQlt b a h).disjoint.symm)
    have hcard_eq : (U i ∪ U j).card = ∑ r : Fin s.length, tSeq s r := by
      rw [← hevQ, ← hodQ, evenBlocksUnion_union_oddBlocksUnion,
        Finset.card_biUnion (fun a _ b _ hab ↦ hQdj hab)]
      exact Finset.sum_congr rfl fun r _ ↦ hQc r
    refine ⟨hevQ ▸ hodQ ▸ obs_balanced_triple hk hubs Q hQlt hQc, hcard_eq ▸ ?_⟩
    rw [← hsum, ← fin_sum_getElem_eq_sum]
    exact Finset.sum_le_sum fun r _ ↦ getElem_le_tSeq h2len r
  have h03 := apply_cfg 0 3 (blockA q s) rfl rfl hA_card fun r hr ↦
    finsetLt_iff.mpr fun u hu v hv ↦ Fin.mk_lt_mk.mpr
      (lt_of_lt_of_le (mem_blockA_bounds ⟨r, by omega⟩ hu).2.2 (mem_blockA_bounds ⟨r + 1, hr⟩ hv).1)
  have cfg0m : ∀ (b : Bool) (j : Fin 4), U j = Finset.univ.biUnion (blockM q s b) →
      S.IsITriple (U 0 ∪ U j) (U 0) (U j) H ∧ k ≤ (U 0 ∪ U j).card := fun b j hUj ↦
    apply_cfg 0 j (fun n ↦ if Even n.1 then blockA q s n else shiftPair q s b n)
      (blocksUnion_ite_even _ _).1 ((blocksUnion_ite_even _ _).2.trans ((hsp_od b).trans hUj.symm))
      (fun n ↦ by by_cases hev : Even n.1 <;> simp [hev, hA_card, hsp_card])
      (fun r hr ↦ finsetLt_iff.mpr fun u hu v hv ↦ by
        rcases Nat.even_or_odd r with hev | hod
        · simp only [hev, Nat.not_even_iff_odd.mpr (Even.add_one hev), ↓reduceIte] at hu hv
          exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le (mem_blockA_bounds ⟨r, by omega⟩ hu).2.1
            (mem_shiftPair_succ_ge b r hr hv))
        · simp only [Nat.not_even_iff_odd.mpr hod, Odd.add_one hod, ↓reduceIte] at hu hv
          exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le (mem_shiftPair_lt b ⟨r, by omega⟩ hu)
            (mem_blockA_bounds ⟨r + 1, hr⟩ hv).1))
  have cfgm3 : ∀ (b : Bool) (i : Fin 4), U i = Finset.univ.biUnion (blockM q s b) →
      S.IsITriple (U i ∪ U 3) (U i) (U 3) H ∧ k ≤ (U i ∪ U 3).card := fun b i hUi ↦
    apply_cfg i 3 (fun n ↦ if Even n.1 then shiftPair q s b n else blockA q s n)
      ((blocksUnion_ite_even _ _).1.trans ((hsp_ev b).trans hUi.symm)) (blocksUnion_ite_even _ _).2
      (fun n ↦ by by_cases hev : Even n.1 <;> simp [hev, hA_card, hsp_card])
      (fun r hr ↦ finsetLt_iff.mpr fun u hu v hv ↦ by
        rcases Nat.even_or_odd r with hev | hod
        · simp only [hev, Nat.not_even_iff_odd.mpr (Even.add_one hev), ↓reduceIte] at hu hv
          exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le (mem_shiftPair_lt b ⟨r, by omega⟩ hu)
            (mem_blockA_bounds ⟨r + 1, hr⟩ hv).1)
        · simp only [Nat.not_even_iff_odd.mpr hod, Odd.add_one hod, ↓reduceIte] at hu hv
          exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le (mem_blockA_bounds ⟨r, by omega⟩ hu).2.1
            (mem_shiftPair_succ_ge b r hr hv)))
  have h12 := apply_cfg 1 2
    (fun n ↦ if Even n.1 then shiftPair q s true n else shiftPair q s false n)
    ((blocksUnion_ite_even _ _).1.trans (hsp_ev true))
    ((blocksUnion_ite_even _ _).2.trans (hsp_od false))
    (fun n ↦ by by_cases hev : Even n.1 <;> simp [hev, hsp_card])
    (fun r hr ↦ by
      rcases Nat.even_or_odd r with hev | hod
      · simpa [hev, Nat.not_even_iff_odd.mpr (Even.add_one hev)] using
          finsetLt_shiftPair_pair true false r hr (by simp [hev]) (by simp [hev])
      · simpa [Nat.not_even_iff_odd.mpr hod, Odd.add_one hod] using
          finsetLt_shiftPair_pair false true r hr
            (by simp [Nat.not_even_iff_odd.mpr hod]) (by simp [Nat.not_even_iff_odd.mpr hod]))
  have h01 := cfg0m true 1 rfl; have h02 := cfg0m false 2 rfl
  have h13 := cfgm3 true 1 rfl; have h23 := cfgm3 false 2 rfl
  refine ⟨U, fun _ _ ↦ disjoint_disjointSetU q s, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    exacts [h01.1, h02.1, h03.1, h12.1, h13.1, h23.1]
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    exacts [h01.2, h02.2, h03.2, h12.2, h13.2, h23.2]

end DisjointTriples

end Papers.arxiv_2406_13861

