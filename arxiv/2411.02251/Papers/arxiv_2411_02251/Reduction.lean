module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Minevich, Gabe Cunningham, Aditya
   Karan, Joshua V. Gyllinsky, "Parks: A Doubly Infinite Family of NP-Complete Puzzles and
   Generalizations of A002464", arXiv:2411.02251, https://arxiv.org/abs/2411.02251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
public import Papers.arxiv_2411_02251.InNP

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Reduction from Exact 3-SAT to Contiguous $(c, r)$-Tree Parks

Formalizes the polynomial-time Karp reduction of Sections 5 and 6 of `arXiv:2411.02251` for
every pair of positive integers `(c, r)`:
given a `CNF ℕ` formula `φ`, `reduceExactThreeSAT c r φ` constructs a well-formed,
grid-contiguous `ParksInstance` using variable parks, IFF gates, OR gates with polarity-swapped
columns, gray and brick $1 \times (2r - 1)$ filler parks, and a $4c \times 4r$ Shuriken-capped
white border park.

## Main definitions

- `Papers.arxiv_2411_02251.firstVars`, `Papers.arxiv_2411_02251.varList`,
  `Papers.arxiv_2411_02251.occBlock`, `Papers.arxiv_2411_02251.clauseSpec`: formula
  preprocessing mapping each literal occurrence to a unique variable-park column block.
- `Papers.arxiv_2411_02251.reduceExactThreeSAT`: the polynomial-time reduction function
  `CNF ℕ → ParksInstance` for fixed `(c, r)`.

## Main results

- `Papers.arxiv_2411_02251.reduceExactThreeSAT_isWellFormed`: every reduced instance is
  well-formed for `0 < c, 0 < r`.
- `Papers.arxiv_2411_02251.reduceExactThreeSAT_isContiguous`: every park (including the
  white border park) of every reduced instance is grid-contiguous.
-/

public section

namespace Papers.arxiv_2411_02251

open Cslib.Logic.PL

/-! ### Formula Preprocessing: Distinct Variables and Occurrence Blocks -/

/-- Deduplicate a list of variable indices in order of first appearance, using only
polynomial-time list operations. -/
@[expose] def firstVars (l : List ℕ) : List ℕ :=
  (l.zipIdx.filter fun p ↦ decide (l.idxOf p.1 = p.2)).map Prod.fst

/-- Distinct variables appearing in `φ`, in order of first occurrence. -/
@[expose] def varList (φ : CNF ℕ) : List ℕ := firstVars φ.vars

/-- Number of literal occurrences of variable `v` in `φ`. -/
@[expose] def varCount (φ : CNF ℕ) (v : ℕ) : ℕ := φ.vars.count v

/-- Starting block index (each block has width `2 * r`) of the IFF gate for variable index `vi`. -/
@[expose] def gateBlockStart (φ : CNF ℕ) (vi : ℕ) : ℕ :=
  (((varList φ).take vi).map fun v ↦ varCount φ v + 2).sum

/-- Total number of `2 * r`-wide column blocks across all IFF gates. -/
@[expose] def totalIFFBlocks (φ : CNF ℕ) : ℕ :=
  ((varList φ).map fun v ↦ varCount φ v + 2).sum

/-- Block index assigned to literal occurrence `(q, t)` of an exact-3 CNF formula `φ`. -/
@[expose] def occBlock (φ : CNF ℕ) (q t : ℕ) : ℕ :=
  let lit := (φ.getD q []).getD t (0, false)
  let vi := (varList φ).idxOf lit.1
  let k := (φ.vars.take (3 * q + t)).count lit.1
  gateBlockStart φ vi + 1 + k

/-- Sort three `(blockIdx, polarity)` pairs by ascending `blockIdx`. -/
@[expose] def sortTriple (a b d : ℕ × Bool) : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) :=
  let xy := if a.1 ≤ b.1 then (a, b) else (b, a)
  let yz := if xy.2.1 ≤ d.1 then (xy.2, d) else (d, xy.2)
  let xy' := if xy.1.1 ≤ yz.1.1 then (xy.1, yz.1) else (yz.1, xy.1)
  (xy'.1, xy'.2, yz.2)

/-- Sorted `(blockIdx, polarity)` triple for clause `q` of `φ`. -/
@[expose] def clauseSpec (φ : CNF ℕ) (q : ℕ) : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) :=
  let cl := φ.getD q []
  let l0 := cl.getD 0 (0, false)
  let l1 := cl.getD 1 (0, false)
  let l2 := cl.getD 2 (0, false)
  sortTriple (occBlock φ q 0, l0.2) (occBlock φ q 1, l1.2) (occBlock φ q 2, l2.2)

/-- Exact-3 syntax check: every clause has length 3. -/
@[expose] def exact3SyntaxCheck (φ : CNF ℕ) : Bool :=
  φ.all fun cl ↦ decide (cl.length = 3)

/-! ### Basic Properties of Formula Preprocessing -/

private lemma mem_zipIdx_iff {α : Type*} {l : List α} {x : α} {i k : ℕ} :
    (x, i) ∈ l.zipIdx k ↔ k ≤ i ∧ ∃ h : i - k < l.length, l[i - k] = x := by
  induction l generalizing k with
  | nil => simp
  | cons a as ih =>
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hk, hlt, hget⟩)
      · exact ⟨le_rfl, ⟨by simp, by simp⟩⟩
      · refine ⟨by omega, ⟨by simp; omega, ?_⟩⟩
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        simp [hsub, hget]
    · rintro ⟨hk, hlt, hget⟩
      by_cases hik : i = k
      · subst hik; left; simp at hget; exact ⟨hget.symm, rfl⟩
      · right
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        simp only [hsub, List.getElem_cons_succ] at hget
        exact ⟨by omega, by simp at hlt; omega, hget⟩

private lemma nodup_zipIdx_aux {α : Type*} (l : List α) (k : ℕ) : (l.zipIdx k).Nodup := by
  induction l generalizing k with
  | nil => simp
  | cons a as ih =>
    rw [List.zipIdx_cons, List.nodup_cons]
    refine ⟨fun h ↦ ?_, ih (k + 1)⟩
    have := (mem_zipIdx_iff.mp h).1; omega

lemma mem_firstVars_iff {l : List ℕ} {v : ℕ} : v ∈ firstVars l ↔ v ∈ l := by
  simp only [firstVars, List.mem_map, List.mem_filter, Prod.exists, decide_eq_true_eq]
  constructor
  · rintro ⟨x, i, ⟨hmem, _⟩, rfl⟩
    rcases mem_zipIdx_iff.mp hmem with ⟨_, hlt, hget⟩
    rw [← hget]; exact List.getElem_mem hlt
  · intro hv
    have hi : l.idxOf v < l.length := List.idxOf_lt_length_iff.mpr hv
    refine ⟨v, l.idxOf v, ⟨mem_zipIdx_iff.mpr ⟨Nat.zero_le _, ?_⟩, rfl⟩, rfl⟩
    exact ⟨by simpa using hi, by simp [List.getElem_idxOf hi]⟩

lemma nodup_firstVars (l : List ℕ) : (firstVars l).Nodup := by
  have hnodup_f : (l.zipIdx.filter fun p ↦ decide (l.idxOf p.1 = p.2)).Nodup :=
    (nodup_zipIdx_aux l 0).filter _
  rw [firstVars, List.nodup_map_iff_inj_on hnodup_f]
  rintro ⟨v1, i1⟩ h1 ⟨v2, i2⟩ h2 hv
  simp only [List.mem_filter, decide_eq_true_eq] at h1 h2
  dsimp at hv; subst hv
  exact Prod.ext rfl (h1.2.symm.trans h2.2)

lemma varCount_pos_of_mem {φ : CNF ℕ} {v : ℕ} (hv : v ∈ varList φ) : 0 < varCount φ v := by
  exact List.count_pos_iff.mpr (mem_firstVars_iff.mp hv)

lemma sum_varCount_eq_length (φ : CNF ℕ) :
    ((varList φ).map (varCount φ)).sum = φ.vars.length := by
  -- Every element `v ∈ φ.vars` is counted in `varList φ` once because `varList φ` is nodup and
  -- contains all elements of `φ.vars`.
  have aux : ∀ (u l : List ℕ), u.Nodup → (∀ v ∈ l, v ∈ u) →
      (u.map fun v ↦ l.count v).sum = l.length := by
    intro u
    induction u with
    | nil =>
      intro l _ hall
      cases l with
      | nil => simp
      | cons x xs => exact absurd (hall x (by simp)) (by simp)
    | cons a u ih =>
      intro l hnd hall
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      have hfilt : (u.map fun v ↦ (l.filter (· != a)).count v).sum =
          (l.filter (· != a)).length := by
        refine ih (l.filter (· != a)) hnd.2 fun v hv ↦ ?_
        rw [List.mem_filter] at hv
        rcases List.mem_cons.mp (hall v hv.1) with rfl | hmem
        · simp at hv
        · exact hmem
      have hcnt : ∀ v ∈ u, (l.filter (· != a)).count v = l.count v := by
        intro v hv
        have hva : v ≠ a := fun h ↦ hnd.1 (h ▸ hv)
        simp [List.count_filter, hva]
      have hmap : u.map (fun v ↦ l.count v) = u.map (fun v ↦ (l.filter (· != a)).count v) :=
        List.map_congr_left fun v hv ↦ (hcnt v hv).symm
      rw [hmap, hfilt]
      have hpart : l.length =
          (l.filter (· == a)).length + (l.filter (fun x ↦ !(x == a))).length :=
        List.length_eq_length_filter_add (fun x ↦ x == a)
      have hca : l.count a = (l.filter (· == a)).length := by
        rw [List.count_eq_countP, List.countP_eq_length_filter]
      have hne_f : (l.filter (· != a)).length = (l.filter (fun x ↦ !(x == a))).length := rfl
      omega
  exact aux (varList φ) φ.vars (nodup_firstVars _) (fun v hv ↦ mem_firstVars_iff.mpr hv)

lemma length_vars_of_exact3 {φ : CNF ℕ} (h : ∀ cl ∈ φ, cl.length = 3) :
    φ.vars.length = 3 * φ.length := by
  rw [CNF.length_vars]
  have hm : φ.map List.length = List.replicate φ.length 3 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map, List.getElem_replicate]
    exact h _ (List.getElem_mem (by simpa using hi))
  rw [hm, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

lemma totalIFFBlocks_eq {φ : CNF ℕ} (h : ∀ cl ∈ φ, cl.length = 3) :
    totalIFFBlocks φ = 3 * φ.length + 2 * (varList φ).length := by
  unfold totalIFFBlocks
  have hadd : ∀ l : List ℕ, (l.map fun v ↦ varCount φ v + 2).sum =
      (l.map (varCount φ)).sum + 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]; omega
  rw [hadd, sum_varCount_eq_length, length_vars_of_exact3 h]

lemma gateBlockStart_add_le {φ : CNF ℕ} {vi : ℕ} (hvi : vi < (varList φ).length) :
    gateBlockStart φ vi + (varCount φ ((varList φ)[vi]) + 2) ≤ totalIFFBlocks φ := by
  unfold gateBlockStart totalIFFBlocks
  have htake : (varList φ).take (vi + 1) = (varList φ).take vi ++ [(varList φ)[vi]] :=
    List.take_succ_eq_append_getElem hvi
  have hsplit : (varList φ) = (varList φ).take (vi + 1) ++ (varList φ).drop (vi + 1) :=
    (List.take_append_drop _ _).symm
  conv_rhs => rw [hsplit, List.map_append, List.sum_append, htake, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]
  omega

lemma vars_getElem_of_exact3 {φ : CNF ℕ} (h : ∀ cl ∈ φ, cl.length = 3)
    {q t : ℕ} (hq : q < φ.length) (ht : t < 3) :
    φ.vars[3 * q + t]'(by rw [length_vars_of_exact3 h]; omega) =
      ((φ[q]).getD t (0, false)).1 := by
  have hget : ∀ (ψ : CNF ℕ) (hψ : ∀ cl ∈ ψ, cl.length = 3) (q' t' : ℕ)
      (hq' : q' < ψ.length) (ht' : t' < 3),
      ψ.vars[3 * q' + t']'(by rw [length_vars_of_exact3 hψ]; omega) =
        ((ψ[q']'hq').getD t' (0, false)).1 := by
    intro ψ
    induction ψ with
    | nil => intro _ q' _ hq'; simp at hq'
    | cons cl ψ ih =>
      intro hall q' t' hq' ht'
      have hcl : cl.length = 3 := hall cl (by simp)
      have hψ : ∀ c ∈ ψ, c.length = 3 := fun c hc ↦ hall c (by simp [hc])
      have hvars : CNF.vars (cl :: ψ) = cl.map Prod.fst ++ CNF.vars ψ := by
        simp [CNF.vars]
      cases q' with
      | zero =>
        simp only [Nat.mul_zero, zero_add, List.getElem_cons_zero]
        have hlen_cl : (cl.map Prod.fst).length = 3 := by simp [hcl]
        simp only [hvars]
        rw [List.getElem_append_left (by omega), List.getElem_map,
          List.getD_eq_getElem _ _ (by omega)]
      | succ q' =>
        simp only [List.getElem_cons_succ]
        have hlen_cl : (cl.map Prod.fst).length = 3 := by simp [hcl]
        simp only [hvars]
        rw [List.getElem_append_right (by omega)]
        simp only [hlen_cl, show 3 * (q' + 1) + t' - 3 = 3 * q' + t' by omega]
        exact ih hψ q' t' (by simpa using hq') ht'
  exact hget φ h q t hq ht

lemma occBlock_injective {φ : CNF ℕ} (h : ∀ cl ∈ φ, cl.length = 3)
    {q₁ t₁ q₂ t₂ : ℕ} (hq₁ : q₁ < φ.length) (ht₁ : t₁ < 3)
    (hq₂ : q₂ < φ.length) (ht₂ : t₂ < 3)
    (heq : occBlock φ q₁ t₁ = occBlock φ q₂ t₂) : q₁ = q₂ ∧ t₁ = t₂ := by
  have hlt_v : ∀ q t, q < φ.length → t < 3 →
      let lit := (φ.getD q []).getD t (0, false)
      (varList φ).idxOf lit.1 < (varList φ).length ∧
      (φ.vars.take (3 * q + t)).count lit.1 < varCount φ lit.1 := by
    intro q t hq ht
    have hidx_len : 3 * q + t < φ.vars.length := by rw [length_vars_of_exact3 h]; omega
    have hv_eq : φ.vars[3 * q + t] = ((φ.getD q []).getD t (0, false)).1 := by
      rw [List.getD_eq_getElem _ _ hq]; exact vars_getElem_of_exact3 h hq ht
    have hv_mem : ((φ.getD q []).getD t (0, false)).1 ∈ φ.vars := by
      rw [← hv_eq]; exact List.getElem_mem hidx_len
    refine ⟨List.idxOf_lt_length_iff.mpr (mem_firstVars_iff.mpr hv_mem), ?_⟩
    unfold varCount
    have hsplit := (List.take_append_drop (3 * q + t) φ.vars).symm
    conv_rhs => rw [hsplit, List.count_append]
    have hpos : 0 < (φ.vars.drop (3 * q + t)).count ((φ.getD q []).getD t (0, false)).1 := by
      rw [List.count_pos_iff, List.mem_iff_getElem]
      exact ⟨0, by simp [hidx_len], by simp [hv_eq]⟩
    omega
  have h1 := hlt_v q₁ t₁ hq₁ ht₁
  have h2 := hlt_v q₂ t₂ hq₂ ht₂
  set vi₁ := (varList φ).idxOf ((φ.getD q₁ []).getD t₁ (0, false)).1
  set vi₂ := (varList φ).idxOf ((φ.getD q₂ []).getD t₂ (0, false)).1
  set k₁ := (φ.vars.take (3 * q₁ + t₁)).count ((φ.getD q₁ []).getD t₁ (0, false)).1
  set k₂ := (φ.vars.take (3 * q₂ + t₂)).count ((φ.getD q₂ []).getD t₂ (0, false)).1
  have hvi_eq : vi₁ = vi₂ := by
    by_contra hne
    have hlt_or : vi₁ < vi₂ ∨ vi₂ < vi₁ := by omega
    rcases hlt_or with hlt | hlt
    · have hgap : gateBlockStart φ vi₁ + (varCount φ ((varList φ)[vi₁]) + 2) ≤
          gateBlockStart φ vi₂ := by
        unfold gateBlockStart
        have htake1 : (varList φ).take (vi₁ + 1) = (varList φ).take vi₁ ++ [(varList φ)[vi₁]] :=
          List.take_succ_eq_append_getElem h1.1
        have hpre : (varList φ).take (vi₁ + 1) <+: (varList φ).take vi₂ :=
          List.take_prefix_take_left (by omega : vi₁ + 1 ≤ vi₂)
        rcases hpre with ⟨rest, hrest⟩
        rw [← hrest, htake1, List.map_append, List.sum_append, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton]
        omega
      have hv1 : (varList φ)[vi₁]'h1.1 = ((φ.getD q₁ []).getD t₁ (0, false)).1 :=
        List.getElem_idxOf h1.1
      rw [hv1] at hgap
      change gateBlockStart φ vi₁ + 1 + k₁ = gateBlockStart φ vi₂ + 1 + k₂ at heq
      omega
    · have hgap : gateBlockStart φ vi₂ + (varCount φ ((varList φ)[vi₂]) + 2) ≤
          gateBlockStart φ vi₁ := by
        unfold gateBlockStart
        have htake2 : (varList φ).take (vi₂ + 1) = (varList φ).take vi₂ ++ [(varList φ)[vi₂]] :=
          List.take_succ_eq_append_getElem h2.1
        have hpre : (varList φ).take (vi₂ + 1) <+: (varList φ).take vi₁ :=
          List.take_prefix_take_left (by omega : vi₂ + 1 ≤ vi₁)
        rcases hpre with ⟨rest, hrest⟩
        rw [← hrest, htake2, List.map_append, List.sum_append, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton]
        omega
      have hv2 : (varList φ)[vi₂]'h2.1 = ((φ.getD q₂ []).getD t₂ (0, false)).1 :=
        List.getElem_idxOf h2.1
      rw [hv2] at hgap
      change gateBlockStart φ vi₁ + 1 + k₁ = gateBlockStart φ vi₂ + 1 + k₂ at heq
      omega
  have hv_same : ((φ.getD q₁ []).getD t₁ (0, false)).1 = ((φ.getD q₂ []).getD t₂ (0, false)).1 := by
    have hv1 : (varList φ)[vi₁]'h1.1 = ((φ.getD q₁ []).getD t₁ (0, false)).1 :=
      List.getElem_idxOf h1.1
    have hv2 : (varList φ)[vi₂]'h2.1 = ((φ.getD q₂ []).getD t₂ (0, false)).1 :=
      List.getElem_idxOf h2.1
    rw [← hv1, ← hv2]; simp only [hvi_eq]
  have hk_eq : k₁ = k₂ := by
    change gateBlockStart φ vi₁ + 1 + k₁ = gateBlockStart φ vi₂ + 1 + k₂ at heq
    rw [hvi_eq] at heq; omega
  have hflat : 3 * q₁ + t₁ = 3 * q₂ + t₂ := by
    by_contra hne
    have hidx1 : 3 * q₁ + t₁ < φ.vars.length := by rw [length_vars_of_exact3 h]; omega
    have hidx2 : 3 * q₂ + t₂ < φ.vars.length := by rw [length_vars_of_exact3 h]; omega
    have hv1 : φ.vars[3 * q₁ + t₁] = ((φ.getD q₁ []).getD t₁ (0, false)).1 := by
      rw [List.getD_eq_getElem _ _ hq₁]; exact vars_getElem_of_exact3 h hq₁ ht₁
    have hv2 : φ.vars[3 * q₂ + t₂] = ((φ.getD q₂ []).getD t₂ (0, false)).1 := by
      rw [List.getD_eq_getElem _ _ hq₂]; exact vars_getElem_of_exact3 h hq₂ ht₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hlt_k : k₁ < k₂ := by
        dsimp only [k₁, k₂]; rw [← hv_same]
        have htake : φ.vars.take (3 * q₂ + t₂) =
            φ.vars.take (3 * q₁ + t₁) ++ (φ.vars.drop (3 * q₁ + t₁)).take (3 * q₂ + t₂ - (3 * q₁ +
              t₁)) := by
          rw [← List.take_append_drop (3 * q₁ + t₁) (φ.vars.take (3 * q₂ + t₂)),
            List.take_take, Nat.min_eq_left (by omega), List.drop_take]
        rw [htake, List.count_append]
        have hpos : 0 < ((φ.vars.drop (3 * q₁ + t₁)).take (3 * q₂ + t₂ - (3 * q₁ + t₁))).count
            ((φ.getD q₁ []).getD t₁ (0, false)).1 := by
          rw [List.count_pos_iff, List.mem_iff_getElem]
          exact ⟨0, by simp; omega, by simp [hv1]⟩
        omega
      omega
    · have hlt_k : k₂ < k₁ := by
        dsimp only [k₁, k₂]; rw [hv_same]
        have htake : φ.vars.take (3 * q₁ + t₁) =
            φ.vars.take (3 * q₂ + t₂) ++ (φ.vars.drop (3 * q₂ + t₂)).take (3 * q₁ + t₁ - (3 * q₂ +
              t₂)) := by
          rw [← List.take_append_drop (3 * q₂ + t₂) (φ.vars.take (3 * q₁ + t₁)),
            List.take_take, Nat.min_eq_left (by omega), List.drop_take]
        rw [htake, List.count_append]
        have hpos : 0 < ((φ.vars.drop (3 * q₂ + t₂)).take (3 * q₁ + t₁ - (3 * q₂ + t₂))).count
            ((φ.getD q₂ []).getD t₂ (0, false)).1 := by
          rw [List.count_pos_iff, List.mem_iff_getElem]
          exact ⟨0, by simp; omega, by simp [hv2]⟩
        omega
      omega
  omega

/-! ### Row-Major Construction of the Reduced $(c, r)$-Tree Parks Puzzle -/

/-- Test whether column `j` lies inside block `b` of width `2 * r`. -/
@[expose] def inBlock (r b j : ℕ) : Bool :=
  decide (2 * r * b ≤ j ∧ j < 2 * r * (b + 1))

/-- Test whether column `j` is one of the `r` teeth of block `b` with parity `odd`. -/
@[expose] def inTooth (r b : ℕ) (odd : Bool) (j : ℕ) : Bool :=
  (List.range r).any fun s ↦ decide (j = 2 * r * b + 2 * s + if odd then 1 else 0)

/-- Build the `9` rows of OR gate `q` (each of length `C`), with base park index `baseOR`. -/
@[expose] def buildORGateRows (r C cIFF baseOR q : ℕ)
    (spec : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) : List (List ℕ) :=
  let b0 := spec.1.1; let p0 := spec.1.2
  let b1 := spec.2.1.1; let p1 := spec.2.1.2
  let b2 := spec.2.2.1; let p2 := spec.2.2.2
  let gcol := cIFF + 6 * r * q
  let cols := List.range C
  [ cols.map (fun j ↦ if inBlock r b0 j || inTooth r b1 (!p1) j then baseOR else 0),
    cols.map (fun j ↦ if decide (2 * r * b0 ≤ j ∧ j < 2 * r * (b1 + 1)) then baseOR
      else if decide (gcol ≤ j ∧ j < gcol + (2 * r - 1)) then baseOR + 3 else 0),
    cols.map (fun j ↦ if decide (gcol + 2 * r ≤ j ∧ j < gcol + 2 * r + (2 * r - 1))
      then baseOR + 4 else 0),
    cols.map (fun j ↦ if inBlock r b1 j || inTooth r b2 (!p2) j then baseOR + 1 else 0),
    cols.map (fun j ↦ if decide (2 * r * b1 ≤ j ∧ j < 2 * r * (b2 + 1)) then baseOR + 1
      else if decide (gcol + 4 * r ≤ j ∧ j < gcol + 4 * r + (2 * r - 1)) then baseOR + 5 else 0),
    cols.map (fun j ↦ if decide (gcol + 1 ≤ j ∧ j < gcol + 2 * r) then baseOR + 6 else 0),
    cols.map (fun j ↦ if inTooth r b0 p0 j || inTooth r b1 p1 j || inTooth r b2 p2 j
      then baseOR + 2 else 0),
    cols.map (fun j ↦ if decide (2 * r * b0 ≤ j ∧ j < 2 * r * (b2 + 1)) then baseOR + 2
      else if decide (gcol + 2 * r + 1 ≤ j ∧ j < gcol + 4 * r) then baseOR + 7 else 0),
    cols.map (fun j ↦ if decide (gcol + 4 * r + 1 ≤ j ∧ j < gcol + 6 * r) then baseOR + 8 else 0) ]

/-- Build the `6` gray-filler rows for one `(d, q)` layer of OR gate `q`. -/
@[expose] def buildGrayFillerRows (r C cIFF baseGF q : ℕ) : List (List ℕ) :=
  let gcol := cIFF + 6 * r * q
  let cols := List.range C
  [ cols.map (fun j ↦ if decide (gcol + 2 * r + 1 ≤ j ∧ j < gcol + 4 * r) then baseGF else 0),
    cols.map (fun j ↦ if decide (gcol + 4 * r + 1 ≤ j ∧ j < gcol + 6 * r) then baseGF + 1 else 0),
    cols.map (fun j ↦ if decide (gcol ≤ j ∧ j < gcol + (2 * r - 1)) then baseGF + 2 else 0),
    cols.map (fun j ↦ if decide (gcol + 2 * r ≤ j ∧ j < gcol + 2 * r + (2 * r - 1))
      then baseGF + 3 else 0),
    cols.map (fun j ↦ if decide (gcol + 4 * r ≤ j ∧ j < gcol + 4 * r + (2 * r - 1))
      then baseGF + 4 else 0),
    cols.map (fun j ↦ if decide (gcol + 1 ≤ j ∧ j < gcol + 2 * r) then baseGF + 5 else 0) ]

/-- Build the `a + 4 + 2 * (c - 1) * (a + 2)` rows of IFF gate `vi` (with `a` variable parks,
starting block `bs`, and base park index `baseIFF`). -/
@[expose] def buildIFFGateRows (c r C bs a baseIFF : ℕ) : List (List ℕ) :=
  let gcol := 2 * r * bs
  let cols := List.range C
  let core : List (List ℕ) :=
    [ cols.map (fun j ↦ if decide (j = gcol + (2 * r - 1)) then baseIFF
        else if decide (gcol + 2 * r * (a + 1) ≤ j ∧ j < gcol + 2 * r * (a + 2))
        then baseIFF + 1 else 0),
      cols.map (fun j ↦ if decide (gcol + 1 ≤ j ∧ j < gcol + 2 * r) then baseIFF
        else if decide (j = gcol + 2 * r * (a + 2) - 1) then baseIFF + 1 else 0) ] ++
    ((List.range a).map fun t ↦
      cols.map (fun j ↦ if decide (gcol + 2 * r * (t + 1) ≤ j ∧ j < gcol + 2 * r * (t + 2))
        then baseIFF + 2 + t else 0)) ++
    [ cols.map (fun j ↦ if decide (gcol + 2 * r * (a + 1) ≤ j ∧ j < gcol + 2 * r * (a + 2))
        then baseIFF + a + 2 else 0),
      cols.map (fun j ↦ if decide (gcol ≤ j ∧ j < gcol + (2 * r - 1))
        then baseIFF + a + 3 else 0) ]
  let fillers : List (List ℕ) :=
    (List.range (c - 1)).flatMap fun d ↦
      let b0 := baseIFF + (a + 4) + d * (2 * (a + 2))
      ((List.range (a + 1)).map fun t ↦
        cols.map (fun j ↦ if decide (gcol + 2 * r * (t + 1) + 1 ≤ j ∧ j < gcol + 2 * r * (t + 2))
          then b0 + t else 0)) ++
      ((List.range (a + 2)).map fun t ↦
        cols.map (fun j ↦ if decide (gcol + 2 * r * t ≤ j ∧ j < gcol + 2 * r * t + (2 * r - 1))
          then b0 + (a + 1) + t else 0)) ++
      [ cols.map (fun j ↦ if decide (gcol + 1 ≤ j ∧ j < gcol + 2 * r)
          then b0 + 2 * a + 3 else 0) ]
  core ++ fillers

/-- Number of rows (and non-white parks) in IFF gate for variable count `a`. -/
@[expose] def iffGateRowCount (c a : ℕ) : ℕ :=
  (a + 4) + (c - 1) * (2 * (a + 2))

/-- Base row/color index of IFF gate `vi`. -/
@[expose] def iffBaseRow (c : ℕ) (φ : CNF ℕ) (vi : ℕ) : ℕ :=
  let N := φ.length
  4 * c + 9 * N + 6 * (c - 1) * N +
    (((varList φ).take vi).map fun v ↦ iffGateRowCount c (varCount φ v)).sum

/-- Build the complete reduced `ParksInstance` for a nonempty well-formed exact-3 CNF `φ`. -/
@[expose] def buildNonemptyReduced (c r : ℕ) (φ : CNF ℕ) : ParksInstance :=
  let N := φ.length
  let M := (varList φ).length
  let cIFF := 2 * r * (3 * N + 2 * M)
  let c0 := cIFF + 6 * r * N
  let R := 4 * c * (3 * N + M + 1)
  let C := 4 * r * (3 * N + M + 1)
  let cols := List.range C
  let band0 : List (List ℕ) :=
    (List.range (4 * c)).map fun i ↦
      if decide (i = 0) then cols.map (fun _ ↦ 0)
      else cols.map (fun j ↦ if decide (c0 ≤ j) then i else 0)
  let band1 : List (List ℕ) :=
    (List.range N).flatMap fun q ↦
      buildORGateRows r C cIFF (4 * c + 9 * q) q (clauseSpec φ q)
  let band2 : List (List ℕ) :=
    (List.range (c - 1)).flatMap fun d ↦
      (List.range N).flatMap fun q ↦
        buildGrayFillerRows r C cIFF (4 * c + 9 * N + 6 * (d * N + q)) q
  let band3 : List (List ℕ) :=
    ((varList φ).zipIdx).flatMap fun p ↦
      buildIFFGateRows c r C (gateBlockStart φ p.2) (varCount φ p.1) (iffBaseRow c φ p.2)
  ⟨R, C, (band0 ++ band1 ++ band2 ++ band3).flatten⟩

/-- Fixed unsatisfiable contiguous `2 × 2` Parks puzzle (used for malformed syntax inputs). -/
@[expose] def unsatParksInstance : ParksInstance := ⟨2, 2, [0, 0, 1, 1]⟩

/-- Fixed satisfiable contiguous `4c × 4r` Parks puzzle with horizontal stripes
(used for `φ = []`). -/
@[expose] def emptySatParksInstance (c r : ℕ) : ParksInstance :=
  ⟨4 * c, 4 * r, (List.range (4 * c)).flatMap fun i ↦ (List.range (4 * r)).map fun _ ↦ i⟩

/-- **Polynomial-time reduction** from `ExactThreeSAT` to `(c, r)`-tree Parks puzzles
(Sections 5–6 of `arXiv:2411.02251`). -/
@[expose] def reduceExactThreeSAT (c r : ℕ) (φ : CNF ℕ) : ParksInstance :=
  if exact3SyntaxCheck φ then
    if φ.isEmpty then emptySatParksInstance c r
    else buildNonemptyReduced c r φ
  else unsatParksInstance

/-! ### Semantic Characterization Lemmas for Reduction Builders -/

lemma firstVars_eq (l : List ℕ) :
    firstVars l = (l.zipIdx.filter fun p ↦ decide (l.idxOf p.1 = p.2)).map Prod.fst := rfl

lemma varCount_eq (φ : CNF ℕ) (v : ℕ) : varCount φ v = φ.vars.count v := rfl

lemma gateBlockStart_eq (φ : CNF ℕ) (vi : ℕ) :
    gateBlockStart φ vi = (((varList φ).take vi).map fun v ↦ varCount φ v + 2).sum := rfl

lemma totalIFFBlocks_eq_sum (φ : CNF ℕ) :
    totalIFFBlocks φ = ((varList φ).map fun v ↦ varCount φ v + 2).sum := rfl

lemma occBlock_eq (φ : CNF ℕ) (q t : ℕ) :
    occBlock φ q t =
      let lit := (φ.getD q []).getD t (0, false)
      gateBlockStart φ ((varList φ).idxOf lit.1) + 1 + (φ.vars.take (3 * q + t)).count lit.1 :=
  rfl

lemma sortTriple_eq (a b d : ℕ × Bool) :
    sortTriple a b d =
      let xy := if a.1 ≤ b.1 then (a, b) else (b, a)
      let yz := if xy.2.1 ≤ d.1 then (xy.2, d) else (d, xy.2)
      let xy' := if xy.1.1 ≤ yz.1.1 then (xy.1, yz.1) else (yz.1, xy.1)
      (xy'.1, xy'.2, yz.2) := rfl

lemma clauseSpec_eq (φ : CNF ℕ) (q : ℕ) :
    clauseSpec φ q =
      let cl := φ.getD q []
      sortTriple (occBlock φ q 0, (cl.getD 0 (0, false)).2)
        (occBlock φ q 1, (cl.getD 1 (0, false)).2)
        (occBlock φ q 2, (cl.getD 2 (0, false)).2) := rfl

lemma exact3SyntaxCheck_eq (φ : CNF ℕ) :
    exact3SyntaxCheck φ = φ.all fun cl ↦ decide (cl.length = 3) := rfl

lemma inBlock_eq (r b j : ℕ) :
    inBlock r b j = decide (2 * r * b ≤ j ∧ j < 2 * r * (b + 1)) := rfl

lemma inTooth_eq (r b : ℕ) (odd : Bool) (j : ℕ) :
    inTooth r b odd j =
      (List.range r).any fun s ↦ decide (j = 2 * r * b + 2 * s + if odd then 1 else 0) := rfl

lemma buildORGateRows_eq (r C cIFF baseOR q : ℕ)
    (spec : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    buildORGateRows r C cIFF baseOR q spec =
      let b0 := spec.1.1; let p0 := spec.1.2
      let b1 := spec.2.1.1; let p1 := spec.2.1.2
      let b2 := spec.2.2.1; let p2 := spec.2.2.2
      let gcol := cIFF + 6 * r * q
      let cols := List.range C
      [ cols.map (fun j ↦ if inBlock r b0 j || inTooth r b1 (!p1) j then baseOR else 0),
        cols.map (fun j ↦ if decide (2 * r * b0 ≤ j ∧ j < 2 * r * (b1 + 1)) then baseOR
          else if decide (gcol ≤ j ∧ j < gcol + (2 * r - 1)) then baseOR + 3 else 0),
        cols.map (fun j ↦ if decide (gcol + 2 * r ≤ j ∧ j < gcol + 2 * r + (2 * r - 1))
          then baseOR + 4 else 0),
        cols.map (fun j ↦ if inBlock r b1 j || inTooth r b2 (!p2) j then baseOR + 1 else 0),
        cols.map (fun j ↦ if decide (2 * r * b1 ≤ j ∧ j < 2 * r * (b2 + 1)) then baseOR + 1
          else if decide (gcol + 4 * r ≤ j ∧ j < gcol + 4 * r + (2 * r - 1)) then baseOR + 5
          else 0),
        cols.map (fun j ↦ if decide (gcol + 1 ≤ j ∧ j < gcol + 2 * r) then baseOR + 6 else 0),
        cols.map (fun j ↦ if inTooth r b0 p0 j || inTooth r b1 p1 j || inTooth r b2 p2 j
          then baseOR + 2 else 0),
        cols.map (fun j ↦ if decide (2 * r * b0 ≤ j ∧ j < 2 * r * (b2 + 1)) then baseOR + 2
          else if decide (gcol + 2 * r + 1 ≤ j ∧ j < gcol + 4 * r) then baseOR + 7 else 0),
        cols.map (fun j ↦ if decide (gcol + 4 * r + 1 ≤ j ∧ j < gcol + 6 * r) then baseOR + 8
          else 0) ] := rfl

lemma buildGrayFillerRows_eq (r C cIFF baseGF q : ℕ) :
    buildGrayFillerRows r C cIFF baseGF q =
      let gcol := cIFF + 6 * r * q
      let cols := List.range C
      [ cols.map (fun j ↦ if decide (gcol + 2 * r + 1 ≤ j ∧ j < gcol + 4 * r) then baseGF
          else 0),
        cols.map (fun j ↦ if decide (gcol + 4 * r + 1 ≤ j ∧ j < gcol + 6 * r) then baseGF + 1
          else 0),
        cols.map (fun j ↦ if decide (gcol ≤ j ∧ j < gcol + (2 * r - 1)) then baseGF + 2 else 0),
        cols.map (fun j ↦ if decide (gcol + 2 * r ≤ j ∧ j < gcol + 2 * r + (2 * r - 1))
          then baseGF + 3 else 0),
        cols.map (fun j ↦ if decide (gcol + 4 * r ≤ j ∧ j < gcol + 4 * r + (2 * r - 1))
          then baseGF + 4 else 0),
        cols.map (fun j ↦ if decide (gcol + 1 ≤ j ∧ j < gcol + 2 * r) then baseGF + 5 else 0) ] :=
  rfl

lemma buildIFFGateRows_eq (c r C bs a baseIFF : ℕ) :
    buildIFFGateRows c r C bs a baseIFF =
      let gcol := 2 * r * bs
      let cols := List.range C
      ([ cols.map (fun j ↦ if decide (j = gcol + (2 * r - 1)) then baseIFF
            else if decide (gcol + 2 * r * (a + 1) ≤ j ∧ j < gcol + 2 * r * (a + 2))
            then baseIFF + 1 else 0),
          cols.map (fun j ↦ if decide (gcol + 1 ≤ j ∧ j < gcol + 2 * r) then baseIFF
            else if decide (j = gcol + 2 * r * (a + 2) - 1) then baseIFF + 1 else 0) ] ++
        ((List.range a).map fun t ↦
          cols.map (fun j ↦ if decide (gcol + 2 * r * (t + 1) ≤ j ∧ j < gcol + 2 * r * (t + 2))
            then baseIFF + 2 + t else 0)) ++
        [ cols.map (fun j ↦ if decide (gcol + 2 * r * (a + 1) ≤ j ∧ j < gcol + 2 * r * (a + 2))
            then baseIFF + a + 2 else 0),
          cols.map (fun j ↦ if decide (gcol ≤ j ∧ j < gcol + (2 * r - 1))
            then baseIFF + a + 3 else 0) ]) ++
      ((List.range (c - 1)).flatMap fun d ↦
        let b0 := baseIFF + (a + 4) + d * (2 * (a + 2))
        ((List.range (a + 1)).map fun t ↦
          cols.map (fun j ↦ if decide (gcol + 2 * r * (t + 1) + 1 ≤ j ∧ j < gcol + 2 * r * (t + 2))
            then b0 + t else 0)) ++
        ((List.range (a + 2)).map fun t ↦
          cols.map (fun j ↦ if decide (gcol + 2 * r * t ≤ j ∧ j < gcol + 2 * r * t + (2 * r - 1))
            then b0 + (a + 1) + t else 0)) ++
        [ cols.map (fun j ↦ if decide (gcol + 1 ≤ j ∧ j < gcol + 2 * r)
            then b0 + 2 * a + 3 else 0) ]) := rfl

lemma iffGateRowCount_eq (c a : ℕ) :
    iffGateRowCount c a = (a + 4) + (c - 1) * (2 * (a + 2)) := rfl

lemma iffBaseRow_eq (c : ℕ) (φ : CNF ℕ) (vi : ℕ) :
    iffBaseRow c φ vi =
      4 * c + 9 * φ.length + 6 * (c - 1) * φ.length +
        (((varList φ).take vi).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := rfl

lemma buildNonemptyReduced_eq (c r : ℕ) (φ : CNF ℕ) :
    buildNonemptyReduced c r φ =
      let N := φ.length
      let M := (varList φ).length
      let cIFF := 2 * r * (3 * N + 2 * M)
      let c0 := cIFF + 6 * r * N
      let R := 4 * c * (3 * N + M + 1)
      let C := 4 * r * (3 * N + M + 1)
      let cols := List.range C
      ⟨R, C,
        (((List.range (4 * c)).map fun i ↦
            if decide (i = 0) then cols.map (fun _ ↦ 0)
            else cols.map (fun j ↦ if decide (c0 ≤ j) then i else 0)) ++
          ((List.range N).flatMap fun q ↦
            buildORGateRows r C cIFF (4 * c + 9 * q) q (clauseSpec φ q)) ++
          ((List.range (c - 1)).flatMap fun d ↦
            (List.range N).flatMap fun q ↦
              buildGrayFillerRows r C cIFF (4 * c + 9 * N + 6 * (d * N + q)) q) ++
          (((varList φ).zipIdx).flatMap fun p ↦
            buildIFFGateRows c r C (gateBlockStart φ p.2) (varCount φ p.1)
              (iffBaseRow c φ p.2))).flatten⟩ := rfl

lemma unsatParksInstance_eq : unsatParksInstance = ⟨2, 2, [0, 0, 1, 1]⟩ := rfl

lemma emptySatParksInstance_eq (c r : ℕ) :
    emptySatParksInstance c r =
      ⟨4 * c, 4 * r, (List.range (4 * c)).flatMap fun i ↦ (List.range (4 * r)).map fun _ ↦ i⟩ :=
  rfl

lemma reduceExactThreeSAT_eq (c r : ℕ) (φ : CNF ℕ) :
    reduceExactThreeSAT c r φ =
      if exact3SyntaxCheck φ then
        if φ.isEmpty then emptySatParksInstance c r
        else buildNonemptyReduced c r φ
      else unsatParksInstance := rfl

/-! ### Well-Formedness of `reduceExactThreeSAT` -/

lemma length_buildORGateRows (r C cIFF baseOR q : ℕ)
    (spec : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    (buildORGateRows r C cIFF baseOR q spec).length = 9 ∧
    ∀ row ∈ buildORGateRows r C cIFF baseOR q spec, row.length = C := by
  simp [buildORGateRows]

lemma length_buildGrayFillerRows (r C cIFF baseGF q : ℕ) :
    (buildGrayFillerRows r C cIFF baseGF q).length = 6 ∧
    ∀ row ∈ buildGrayFillerRows r C cIFF baseGF q, row.length = C := by
  simp [buildGrayFillerRows]

lemma length_buildIFFGateRows (c r C bs a baseIFF : ℕ) :
    (buildIFFGateRows c r C bs a baseIFF).length = iffGateRowCount c a ∧
    ∀ row ∈ buildIFFGateRows c r C bs a baseIFF, row.length = C := by
  constructor
  · simp [buildIFFGateRows, iffGateRowCount, List.length_flatMap]
    ring
  · intro row hrow
    simp only [buildIFFGateRows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap] at hrow
    rcases hrow with (((rfl | rfl) | ⟨t, _, rfl⟩) | (rfl | rfl)) | ⟨d, _, ((⟨t, _, rfl⟩ | ⟨t, _,
      rfl⟩) | rfl)⟩ <;>
      simp

lemma sum_iffGateRowCount {c : ℕ} (_hc : 0 < c) {φ : CNF ℕ} (h : ∀ cl ∈ φ, cl.length = 3) :
    ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum =
      (3 * φ.length + 4 * (varList φ).length) +
        2 * (c - 1) * (3 * φ.length + 2 * (varList φ).length) := by
  have aux : ∀ l : List ℕ, (l.map fun v ↦ iffGateRowCount c (varCount φ v)).sum =
      (l.map (varCount φ)).sum + 4 * l.length +
        2 * (c - 1) * ((l.map (varCount φ)).sum + 2 * l.length) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      unfold iffGateRowCount
      ring
  rw [aux, sum_varCount_eq_length, length_vars_of_exact3 h]

/-- Every output of `reduceExactThreeSAT c r` is well-formed for `0 < c, 0 < r`. -/
theorem reduceExactThreeSAT_isWellFormed {c r : ℕ} (hc : 0 < c) (hr : 0 < r) (φ : CNF ℕ) :
    (reduceExactThreeSAT c r φ).IsWellFormed := by
  unfold reduceExactThreeSAT
  split_ifs with hsyn hemp
  · refine ⟨by dsimp [emptySatParksInstance]; omega, by dsimp [emptySatParksInstance]; omega, ?_,
      ?_⟩
    · simp [emptySatParksInstance, List.length_flatMap]
    · intro k hk
      simp only [emptySatParksInstance, List.mem_flatMap, List.mem_range, List.mem_map] at hk
      rcases hk with ⟨i, hi, _, _, rfl⟩; exact hi
  · -- Nonempty well-formed exact-3 CNF!
    have h3 : ∀ cl ∈ φ, cl.length = 3 := by
      simpa [exact3SyntaxCheck, List.all_eq_true] using hsyn
    have hN : 0 < φ.length := by
      cases φ with
      | nil => simp at hemp
      | cons _ _ => exact Nat.succ_pos _
    set N := φ.length
    set M := (varList φ).length
    set R := 4 * c * (3 * N + M + 1)
    set C := 4 * r * (3 * N + M + 1)
    have hc1 : 1 ≤ c := hc
    have hR_eq : R = 4 * c + 9 * N + 6 * (c - 1) * N +
        ((3 * N + 4 * M) + 2 * (c - 1) * (3 * N + 2 * M)) := by
      dsimp only [R]; zify [hc1]; ring
    have hrows_len : ((buildNonemptyReduced c r φ).colors).length = R * C := by
      -- Sum of row lengths across all 4 bands equals `R * C`!
      simp only [buildNonemptyReduced, List.length_flatten]
      -- Each row has length `C`, and total number of rows is `R`!
      have hlen_each : ∀ row ∈
          (((List.range (4 * c)).map fun i ↦
              if decide (i = 0) then (List.range C).map (fun _ ↦ 0)
              else (List.range C).map fun j ↦
                if decide (2 * r * (3 * N + 2 * M) + 6 * r * N ≤ j) then i else 0) ++
            ((List.range N).flatMap fun q ↦
              buildORGateRows r C (2 * r * (3 * N + 2 * M)) (4 * c + 9 * q) q (clauseSpec φ q)) ++
            ((List.range (c - 1)).flatMap fun d ↦
              (List.range N).flatMap fun q ↦
                buildGrayFillerRows r C (2 * r * (3 * N + 2 * M))
                  (4 * c + 9 * N + 6 * (d * N + q)) q) ++
            (((varList φ).zipIdx).flatMap fun p ↦
              buildIFFGateRows c r C (gateBlockStart φ p.2) (varCount φ p.1) (iffBaseRow c φ p.2))),
          row.length = C := by
        intro row hrow
        simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hrow
        rcases hrow with (((⟨i, _, rfl⟩ | ⟨q, _, hq⟩) | ⟨d, _, q, _, hq⟩) | ⟨p, _, hp⟩)
        · split_ifs <;> simp
        · exact (length_buildORGateRows ..).2 row hq
        · exact (length_buildGrayFillerRows ..).2 row hq
        · exact (length_buildIFFGateRows ..).2 row hp
      have hmap_len : ∀ (L : List (List ℕ)), (∀ row ∈ L, row.length = C) →
          (L.map List.length).sum = L.length * C := by
        intro L hL
        have hm : L.map List.length = List.replicate L.length C := by
          apply List.ext_getElem (by simp)
          intro i hi _; simp only [List.getElem_map, List.getElem_replicate]
          exact hL _ (List.getElem_mem (by simpa using hi))
        rw [hm, List.sum_replicate, smul_eq_mul]
      rw [hmap_len _ hlen_each]
      congr 1
      simp only [List.length_append, List.length_map, List.length_range, List.length_flatMap]
      have h1 : ((List.range N).map fun q ↦
          (buildORGateRows r C (2 * r * (3 * N + 2 * M)) (4 * c +
            9 * q) q (clauseSpec φ q)).length).sum =
          9 * N := by
        simp only [(length_buildORGateRows ..).1, List.map_const', List.sum_replicate,
          List.length_range, smul_eq_mul]; ring
      have h2 : ((List.range (c - 1)).map fun d ↦
          ((List.range N).map fun q ↦
            (buildGrayFillerRows r C (2 * r * (3 * N + 2 * M))
              (4 * c + 9 * N + 6 * (d * N + q)) q).length).sum).sum = 6 * (c - 1) * N := by
        simp only [(length_buildGrayFillerRows ..).1, List.map_const', List.sum_replicate,
          List.length_range, smul_eq_mul]; ring
      have h3_sum : (((varList φ).zipIdx).map fun p ↦
          (buildIFFGateRows c r C (gateBlockStart φ p.2) (varCount φ p.1)
            (iffBaseRow c φ p.2)).length).sum =
          ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
        simp only [(length_buildIFFGateRows ..).1]
        have hmap_zip : ∀ (l : List ℕ) (k : ℕ),
            ((l.zipIdx k).map fun p ↦ iffGateRowCount c (varCount φ p.1)) =
            l.map fun v ↦ iffGateRowCount c (varCount φ v) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons a l ih => intro k; simp [List.zipIdx_cons, ih]
        rw [hmap_zip]
      rw [h1, h2, h3_sum, sum_iffGateRowCount hc h3]
      change 4 * c + 9 * N + 6 * (c - 1) * N +
          ((3 * N + 4 * M) + 2 * (c - 1) * (3 * N + 2 * M)) = R
      exact hR_eq.symm
    refine ⟨by exact Nat.mul_pos (by omega) (by omega),
      by exact Nat.mul_pos (by omega) (by omega), hrows_len, ?_⟩
    -- Every color index produced in all 4 bands is strictly less than `R`!
    intro k hk
    change k < R
    dsimp only [buildNonemptyReduced] at hk
    rw [List.mem_flatten] at hk
    rcases hk with ⟨row, hrow, hk_row⟩
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hrow
    rcases hrow with (((⟨i, hi, rfl⟩ | ⟨q, hq, hrow_or⟩) | ⟨d, hd, q, hq, hrow_gf⟩) | ⟨⟨v, vi⟩, hvi,
      hrow_iff⟩)
    · split_ifs at hk_row
      · simp only [List.mem_map, List.mem_range] at hk_row
        rcases hk_row with ⟨_, _, rfl⟩; omega
      · simp only [List.mem_map, List.mem_range] at hk_row
        rcases hk_row with ⟨_, _, rfl⟩
        split_ifs <;> omega
    · simp only [buildORGateRows, List.mem_cons, List.not_mem_nil, or_false] at hrow_or
      rcases hrow_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.mem_map, List.mem_range] at hk_row;
         rcases hk_row with ⟨_, _, rfl⟩;
         split_ifs <;> omega)
    · simp only [buildGrayFillerRows, List.mem_cons, List.not_mem_nil, or_false] at hrow_gf
      have hle_dq : 6 * (d * φ.length + q) + 6 ≤ 6 * (c - 1) * N := by
        have hlt : d * N + q < (c - 1) * N := by
          calc d * N + q < d * N + N := Nat.add_lt_add_left hq _
            _ = (d + 1) * N := by rw [Nat.succ_mul]
            _ ≤ (c - 1) * N := Nat.mul_le_mul_right _ hd
        have h6 : 6 * (d * N + q) + 6 ≤ 6 * ((c - 1) * N) := by omega
        rwa [← Nat.mul_assoc] at h6
      rcases hrow_gf with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.mem_map, List.mem_range] at hk_row;
         rcases hk_row with ⟨_, _, rfl⟩;
         split_ifs <;> omega)
    · -- IFF gate `vi`: `iffBaseRow c φ vi + iffGateRowCount c (varCount φ v) ≤ R`!
      have hvi_lt : vi < M := by
        have hmem := mem_zipIdx_iff.mp hvi
        simpa [M] using hmem.2.1
      have hv_eq : (varList φ)[vi]'hvi_lt = v := by
        have hmem := mem_zipIdx_iff.mp hvi
        simpa using hmem.2.2
      have hsum_le : iffBaseRow c φ vi + iffGateRowCount c (varCount φ v) ≤ R := by
        unfold iffBaseRow
        have htake : (varList φ).take (vi + 1) = (varList φ).take vi ++ [v] := by
          rw [List.take_succ_eq_append_getElem hvi_lt, hv_eq]
        have hsplit : varList φ = (varList φ).take (vi + 1) ++ (varList φ).drop (vi + 1) :=
          (List.take_append_drop _ _).symm
        have hle_tot : (((varList φ).take vi).map fun w ↦ iffGateRowCount c (varCount φ w)).sum +
            iffGateRowCount c (varCount φ v) ≤
            ((varList φ).map fun w ↦ iffGateRowCount c (varCount φ w)).sum := by
          conv_rhs => rw [hsplit, List.map_append, List.sum_append, htake, List.map_append,
            List.sum_append, List.map_singleton, List.sum_singleton]
          omega
        rw [sum_iffGateRowCount hc h3] at hle_tot
        change 4 * c + 9 * N + 6 * (c - 1) * N +
            (((varList φ).take vi).map fun w ↦ iffGateRowCount c (varCount φ w)).sum +
            iffGateRowCount c (varCount φ v) ≤ R
        change _ ≤ (3 * N + 4 * M) + 2 * (c - 1) * (3 * N + 2 * M) at hle_tot
        omega
      simp only [buildIFFGateRows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_flatMap, List.mem_range] at hrow_iff
      have ha_pos : 0 < varCount φ v := varCount_pos_of_mem (hv_eq ▸ List.getElem_mem hvi_lt)
      unfold iffGateRowCount at hsum_le
      have hdm_le (d : ℕ) (hd : d < c - 1) :
          d * (2 * (varCount φ v + 2)) + 2 * (varCount φ v + 2) ≤
            (c - 1) * (2 * (varCount φ v + 2)) := by
        calc d * (2 * (varCount φ v + 2)) + 2 * (varCount φ v + 2)
            = (d + 1) * (2 * (varCount φ v + 2)) := by ring
          _ ≤ (c - 1) * (2 * (varCount φ v + 2)) := Nat.mul_le_mul_right _ hd
      rcases hrow_iff with (((rfl | rfl) | ⟨t, ht, rfl⟩) | (rfl | rfl)) |
          ⟨d, hd, ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | rfl)⟩ <;>
        (simp only [List.mem_map, List.mem_range] at hk_row; rcases hk_row with ⟨_, _, rfl⟩)
      · split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega
      · have := hdm_le d hd; split_ifs <;> omega
      · have := hdm_le d hd; split_ifs <;> omega
      · have := hdm_le d hd; split_ifs <;> omega
  · -- `unsatParksInstance` (`2 × 2`)
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro k hk; simp [unsatParksInstance] at hk; dsimp [unsatParksInstance]; omega

end Papers.arxiv_2411_02251
