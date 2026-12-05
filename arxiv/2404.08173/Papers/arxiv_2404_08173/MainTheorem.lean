module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "Anarchy in the APSP:
   Algorithm and Hardness for Incorrect Implementation of Floyd-Warshall", arXiv:2404.08173,
   https://arxiv.org/abs/2404.08173, DOI: https://doi.org/10.4230/LIPIcs.FUN.2024.19. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08173.Defs
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Main Characterization Theorem, Corollaries 2.3 and 3.2, and Observation 4.1

This module proves the central structural characterization of the IJK variant of Floyd–Warshall
from Jaehyun Koo, *Anarchy in the APSP: Algorithm and Hardness for Incorrect Implementation of
Floyd-Warshall* (`arXiv:2404.08173`, Sections 1, 2, 3, and 4).

## Main definitions

* `ijkPairs`, `ijkBlock`, `ijkSeqBefore`, `ijkSeqUpTo`: lexicographic prefixes `T_{ijk}(n, i, j)`
  of `ijkSeq n`.
* `introExampleMatrix`: the 4×4 directed weighted graph from Section 1 (`main.tex:427-447`).

## Main results

* `realized_ijkSeq_iff`: **Theorem 3.1** (`thm:main`) — a nonempty simple path is realized by
  `T_{ijk}(n)` iff it satisfies `IsIjkPattern`.
* `ijkMatrix_isGLB_realized`: **Corollary 2.3** (`def:obvrel_ijk`) — `ijkMatrix W i j` is the
  minimum weight of simple paths from `i` to `j` realized by `T_{ijk}(n)`.
* `ijkMatrix_diag`, `ijkMatrix_isGLB_properInc`, `ijkMatrix_isGLB_decProper`: **Corollary 3.2**
  (`cor:main`, repaired with `p_x ≥ p_k` in the `i > j` branch), together with
  `cor_main_literal_counterexample` refuting the literal `p_x ≥ p_0` condition at `main.tex:567`.
* `realized_ijkSeq_reverse_iff` and `ijkMatrix_transpose`: **Observation 4.1** (`obs:reverse`)
  and transpose symmetry of `ijkMatrix`.
* `ijkMatrix_introExample_ne_kijMatrix`: verification of the 4×4 separating example
  (`main.tex:427-447`).
-/

public section

open MinTropical Cslib.Algorithms.ShortestPaths

namespace Papers.arxiv_2404_08173

/-! ### Lexicographic prefixes of `ijkSeq n` -/

/-- All ordered pairs `(i, j)` in lexicographic order. -/
@[expose] def ijkPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)

/-- The block of all `n` triples `(i, j, k)` for a fixed pair `(i, j)`. -/
@[expose] def ijkBlock (n : ℕ) (i j : Fin n) : List (Fin n × Fin n × Fin n) :=
  (List.finRange n).map fun k => (i, j, k)

/-- Prefix of `ijkSeq n` strictly preceding the `(i, j, *)` block. -/
@[expose] def ijkSeqBefore (n : ℕ) (i j : Fin n) : List (Fin n × Fin n × Fin n) :=
  ((ijkPairs n).take ((i : ℕ) * n + (j : ℕ))).flatMap fun p => ijkBlock n p.1 p.2

/-- Prefix `T_{ijk}(n, i, j)` of `ijkSeq n` up to and including `(i, j, n - 1)`. -/
@[expose] def ijkSeqUpTo (n : ℕ) (i j : Fin n) : List (Fin n × Fin n × Fin n) :=
  ((ijkPairs n).take ((i : ℕ) * n + (j : ℕ) + 1)).flatMap fun p => ijkBlock n p.1 p.2

theorem mem_ijkBlock {n : ℕ} (i j k : Fin n) : (i, j, k) ∈ ijkBlock n i j := by
  simp [ijkBlock]

theorem ijkSeq_eq_flatMap_pairs (n : ℕ) :
    ijkSeq n = (ijkPairs n).flatMap fun p => ijkBlock n p.1 p.2 := by
  rw [ijkSeq_eq_flatMap]
  simp [ijkPairs, ijkBlock, List.flatMap_assoc, List.flatMap_map]

private theorem length_ijkPairs (n : ℕ) : (ijkPairs n).length = n * n := by
  simp [ijkPairs, List.length_flatMap, List.map_const', List.sum_replicate]

private theorem getElem_ijkPairs {n : ℕ} (i j : Fin n) :
    (ijkPairs n)[(i : ℕ) * n + (j : ℕ)]'(by
      rw [length_ijkPairs]
      have hi := i.isLt
      have hj := j.isLt
      nlinarith) = (i, j) := by
  have hlen : ∀ (m : ℕ) (f : Fin m → List (Fin n × Fin n)) (hf : ∀ a, (f a).length = n)
      (a : Fin m) (b : Fin n),
        ((List.finRange m).flatMap f)[(a : ℕ) * n + (b : ℕ)]'(by
          rw [List.length_flatMap]
          have : (List.finRange m).map (fun x => (f x).length) = List.replicate m n := by
            apply List.ext_getElem
            · simp
            · intro idx h1 _
              simp [hf]
          rw [this, List.sum_replicate, smul_eq_mul]
          nlinarith [a.isLt, b.isLt]) =
        (f a)[(b : ℕ)]'(by rw [hf]; exact b.isLt) := by
    intro m f hf a b
    have hsplit : List.finRange m =
        (List.finRange m).take (a : ℕ) ++ a :: (List.finRange m).drop ((a : ℕ) + 1) := by
      have ha : (a : ℕ) < (List.finRange m).length := by simp [a.isLt]
      have hget : (List.finRange m)[(a : ℕ)]'ha = a := by simp
      conv_lhs => rw [← List.take_append_drop (a : ℕ) (List.finRange m)]
      rw [List.drop_eq_getElem_cons ha, hget]
    have hpref_len : (((List.finRange m).take (a : ℕ)).flatMap f).length = (a : ℕ) * n := by
      rw [List.length_flatMap]
      have : ((List.finRange m).take (a : ℕ)).map (fun x => (f x).length) =
          List.replicate (a : ℕ) n := by
        apply List.ext_getElem
        · simp
        · intro idx h1 _
          simp [hf]
      rw [this, List.sum_replicate, smul_eq_mul]
    have hcongr : (List.finRange m).flatMap f =
        ((List.finRange m).take (a : ℕ)).flatMap f ++
          (f a ++ ((List.finRange m).drop ((a : ℕ) + 1)).flatMap f) := by
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons]
    have hidx_eq : ((List.finRange m).flatMap f)[(a : ℕ) * n + (b : ℕ)]'(by
        rw [hcongr, List.length_append, List.length_append, hpref_len, hf a]
        omega) =
        (f a ++ ((List.finRange m).drop ((a : ℕ) + 1)).flatMap f)[(b : ℕ)]'(by
          rw [List.length_append, hf a]; omega) := by
      simp only [hcongr]
      rw [List.getElem_append_right (by omega)]
      congr 1
      omega
    rw [hidx_eq, List.getElem_append_left (by rw [hf a]; exact b.isLt)]
  have h := hlen n (fun i => (List.finRange n).map fun j => (i, j)) (by simp) i j
  simpa [ijkPairs] using h

theorem ijkSeqUpTo_eq_append {n : ℕ} (i j : Fin n) :
    ijkSeqUpTo n i j = ijkSeqBefore n i j ++ ijkBlock n i j := by
  unfold ijkSeqUpTo ijkSeqBefore
  have hlt : (i : ℕ) * n + (j : ℕ) < (ijkPairs n).length := by
    rw [length_ijkPairs]
    nlinarith [i.isLt, j.isLt]
  rw [List.take_add_one, List.getElem?_eq_getElem hlt, getElem_ijkPairs]
  simp

theorem ijkSeqUpTo_prefix_ijkSeq {n : ℕ} (i j : Fin n) :
    ijkSeqUpTo n i j <+: ijkSeq n := by
  rw [ijkSeq_eq_flatMap_pairs]
  unfold ijkSeqUpTo
  obtain ⟨rest, hrest⟩ := List.take_prefix ((i : ℕ) * n + (j : ℕ) + 1) (ijkPairs n)
  exact ⟨rest.flatMap fun p => ijkBlock n p.1 p.2, by rw [← List.flatMap_append, hrest]⟩

theorem ijkSeqUpTo_prefix_ijkSeqBefore {n : ℕ} {a b i j : Fin n}
    (hlt : (a : ℕ) * n + (b : ℕ) < (i : ℕ) * n + (j : ℕ)) :
    ijkSeqUpTo n a b <+: ijkSeqBefore n i j := by
  unfold ijkSeqUpTo ijkSeqBefore
  have hle : (a : ℕ) * n + (b : ℕ) + 1 ≤ (i : ℕ) * n + (j : ℕ) := hlt
  have hpref : (ijkPairs n).take ((a : ℕ) * n + (b : ℕ) + 1) <+:
      (ijkPairs n).take ((i : ℕ) * n + (j : ℕ)) := by
    have htake : ((ijkPairs n).take ((i : ℕ) * n + (j : ℕ))).take ((a : ℕ) * n + (b : ℕ) + 1) =
        (ijkPairs n).take ((a : ℕ) * n + (b : ℕ) + 1) := by
      rw [List.take_take, Nat.min_eq_left hle]
    rw [← htake]
    exact List.take_prefix _ _
  obtain ⟨rest, hrest⟩ := hpref
  exact ⟨rest.flatMap fun p => ijkBlock n p.1 p.2, by rw [← List.flatMap_append, hrest]⟩

private theorem lex_lt_of_fst_lt {n : ℕ} {a b i j : Fin n} (h : a < i) :
    (a : ℕ) * n + (b : ℕ) < (i : ℕ) * n + (j : ℕ) := by
  have hb := b.isLt
  have ha : (a : ℕ) + 1 ≤ (i : ℕ) := h
  nlinarith

private theorem lex_lt_of_eq_snd_lt {n : ℕ} {i b j : Fin n} (h : b < j) :
    (i : ℕ) * n + (b : ℕ) < (i : ℕ) * n + (j : ℕ) := by
  have : (b : ℕ) < (j : ℕ) := h
  omega

/-- `ijkSeq n` is non-decreasing in the lexicographic key `i * n + j`. -/
private theorem pairwise_lex_ijkSeq (n : ℕ) :
    (ijkSeq n).Pairwise (fun x y => (x.1 : ℕ) * n + (x.2.1 : ℕ) ≤ (y.1 : ℕ) * n + (y.2.1 : ℕ)) := by
  rw [ijkSeq_eq_flatMap_pairs]
  have hpair : (ijkPairs n).Pairwise (fun p q => (p.1 : ℕ) * n + (p.2 : ℕ) ≤
      (q.1 : ℕ) * n + (q.2 : ℕ)) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    rw [length_ijkPairs] at ha hb
    have hdiv : ∀ idx (hidx : idx < n * n),
        ((ijkPairs n)[idx]'(by rw [length_ijkPairs]; exact hidx)).1.val * n +
          ((ijkPairs n)[idx]'(by rw [length_ijkPairs]; exact hidx)).2.val = idx := by
      intro idx hidx
      have hn : 0 < n := by
        by_contra h0
        have : n = 0 := by omega
        subst this
        omega
      let i' : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let j' : Fin n := ⟨idx % n, Nat.mod_lt idx hn⟩
      have hidx_eq : (i' : ℕ) * n + (j' : ℕ) = idx := by
        simpa [i', j', mul_comm] using Nat.div_add_mod idx n
      have hget := getElem_ijkPairs i' j'
      simp only [hidx_eq] at hget
      rw [hget]
      exact hidx_eq
    rw [hdiv a ha, hdiv b hb]
    exact hab.le
  rw [List.pairwise_flatMap]
  refine ⟨fun p _ => ?_, ?_⟩
  · rw [ijkBlock, List.pairwise_map]
    exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => le_rfl
  · refine hpair.imp fun {p q} hpq x hx y hy => ?_
    simp only [ijkBlock, List.mem_map, List.mem_finRange, true_and] at hx hy
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, rfl⟩ := hy
    exact hpq

/-- If no triple `(a, b, *)` appears in `T`, then any path from `a` to `b` realized by `T` has
length at most `1`. -/
private theorem length_le_one_of_realized_no_triple {n : ℕ}
    {T : List (Fin n × Fin n × Fin n)} {a : Fin n} {l : List (Fin n)}
    (hno : ∀ k : Fin n, (a, l.getLastD a, k) ∉ T)
    (hr : Realized T a l) : l.length ≤ 1 := by
  cases hr with
  | short _ _ _ hl => exact hl
  | @split _ _ l₁ l₂ d hd _ _ ht _ _ =>
    exfalso
    have hmem : T[d] ∈ T := List.getElem_mem hd
    rw [ht] at hmem
    exact hno (l₁.getLastD a) hmem

/-! ### Proof of Theorem 3.1 (`←` direction) -/

/-- Every simple proper path from `i` to `j` is realized by `T_{ijk}(n, i, j)`
(`main.tex:598`). -/
theorem realized_ijkSeqUpTo_of_proper {n : ℕ} {i j : Fin n} {l : List (Fin n)}
    (hnd : (i :: l).Nodup) (hlast : l.getLastD i = j) (hprop : IsProperPath i l) :
    Realized (ijkSeqUpTo n i j) i l := by
  induction hlex : (i : ℕ) * n + (j : ℕ) using Nat.strong_induction_on generalizing i j l with
  | _ m ih =>
    by_cases hlen : l.length ≤ 1
    · exact .short _ _ _ hlen
    · by_cases hsmall : ∃ v ∈ l.dropLast, v < min i j
      · -- Pick the maximum interior vertex `v₀ < min i j`.
        have hv₀_ex : ∃ v₀ ∈ l.dropLast, v₀ < min i j ∧
            ∀ v ∈ l.dropLast, v < min i j → v ≤ v₀ := by
          let S : Finset (Fin n) := (l.dropLast.filter (fun v => decide (v < min i j))).toFinset
          have hS_ne : S.Nonempty := by
            obtain ⟨v, hv, hvlt⟩ := hsmall
            exact ⟨v, by simp [S, hv, lt_min_iff.mp hvlt]⟩
          refine ⟨S.max' hS_ne, ?_, ?_, ?_⟩
          · exact ((by simpa [S] using Finset.max'_mem S hS_ne) :
              S.max' hS_ne ∈ l.dropLast ∧ S.max' hS_ne < i ∧ S.max' hS_ne < j).1
          · have h := ((by simpa [S] using Finset.max'_mem S hS_ne) :
              S.max' hS_ne ∈ l.dropLast ∧ S.max' hS_ne < i ∧ S.max' hS_ne < j).2
            exact lt_min h.1 h.2
          · intro v hv hvlt
            exact Finset.le_max' S v (by simp [S, hv, lt_min_iff.mp hvlt])
        obtain ⟨v₀, hv₀_drop, hv₀_lt, hv₀_max⟩ := hv₀_ex
        have hv₀_prop : v₀ ∈ l.dropLast ∧ v₀ < min i j := ⟨hv₀_drop, hv₀_lt⟩
        have hv₀_l : v₀ ∈ l := List.dropLast_subset _ hv₀_prop.1
        obtain ⟨s, u, rfl⟩ := List.append_of_mem hv₀_l
        have hu_ne : u ≠ [] := by
          rintro rfl
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_singleton, List.append_nil] at hv₀_prop
          have hnd_l := (List.nodup_cons.mp hnd).2
          rw [List.nodup_append] at hnd_l
          exact hnd_l.2.2 v₀ hv₀_prop.1 v₀ List.mem_cons_self rfl
        have hsplit : s ++ v₀ :: u = (s ++ [v₀]) ++ u := by simp
        have hlast₁ : (s ++ [v₀]).getLastD i = v₀ := by simp
        have hlast₂ : u.getLastD v₀ = j := by
          rw [hsplit, List.getLastD_append, hlast₁] at hlast
          exact hlast
        have hnd₁ : (i :: (s ++ [v₀])).Nodup := hnd.sublist (by simp)
        have hnd₂ : (v₀ :: u).Nodup := hnd.sublist (by
          exact List.sublist_cons_of_sublist _ (List.sublist_append_right s (v₀ :: u)))
        -- Helper: any interior vertex of `s ++ v₀ :: u` that is `> v₀` must be `> min i j`.
        have hgt_lift : ∀ w ∈ (s ++ v₀ :: u).dropLast, v₀ < w → min i j < w := by
          intro w hw hvw
          have hw_ne_i : w ≠ i := fun he =>
            (List.nodup_cons.mp hnd).1 (he ▸ List.dropLast_subset _ hw)
          have hw_ne_j : w ≠ j := by
            intro he
            rcases (s ++ v₀ :: u).eq_nil_or_concat with hnil | ⟨pref, lastv, hcat⟩
            · simp [hnil] at hw
            · rw [hcat, List.concat_eq_append] at hnd hlast hw
              rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil] at hlast
              rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
                List.dropLast_singleton, List.append_nil] at hw
              have hnd_l := (List.nodup_cons.mp hnd).2
              rw [List.nodup_append] at hnd_l
              exact hnd_l.2.2 w hw lastv List.mem_cons_self (he.trans hlast.symm)
          by_contra hle
          push Not at hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact not_le_of_gt hvw (hv₀_max w hw hlt)
          · rcases min_choice i j with hmin | hmin
            · exact hw_ne_i (heq.trans hmin)
            · exact hw_ne_j (heq.trans hmin)
        -- Both halves are proper.
        have hprop₁ : IsProperPath i (s ++ [v₀]) := by
          rw [isProperPath_iff] at hprop ⊢
          rw [hlast] at hprop
          rw [hlast₁, min_eq_right (le_of_lt (lt_of_lt_of_le hv₀_prop.2 (min_le_left i j)))]
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_singleton, List.append_nil]
          have hsub : NoAdjBoth (fun v => min i j < v) s := by
            rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at hprop
            exact hprop.prefix
          have hmem_s : ∀ w ∈ s, w ∈ (s ++ v₀ :: u).dropLast := fun w hw => by
            rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
            exact List.mem_append_left _ hw
          have hlift : ∀ xs : List (Fin n), NoAdjBoth (fun v => min i j < v) xs →
              (∀ w ∈ xs, w ∈ (s ++ v₀ :: u).dropLast) → NoAdjBoth (fun v => v₀ < v) xs := by
            intro xs hxs hmem
            induction xs with
            | nil => exact trivial
            | cons a t ihs =>
              cases t with
              | nil => exact trivial
              | cons b t' =>
                rw [noAdjBoth_cons_cons] at hxs ⊢
                refine ⟨fun ⟨ha, hb⟩ => hxs.1 ⟨hgt_lift a (hmem a List.mem_cons_self) ha,
                    hgt_lift b (hmem b (List.mem_cons_of_mem _ List.mem_cons_self)) hb⟩,
                  ihs hxs.2 (fun w hw => hmem w (List.mem_cons_of_mem _ hw))⟩
          exact hlift s hsub hmem_s
        have hprop₂ : IsProperPath v₀ u := by
          rw [isProperPath_iff] at hprop ⊢
          rw [hlast] at hprop
          rw [hlast₂, min_eq_left (le_of_lt (lt_of_lt_of_le hv₀_prop.2 (min_le_right i j)))]
          have hsub : NoAdjBoth (fun v => min i j < v) u.dropLast := by
            rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
              List.dropLast_cons_of_ne_nil hu_ne] at hprop
            exact hprop.suffix.tail
          have hmem_u : ∀ w ∈ u.dropLast, w ∈ (s ++ v₀ :: u).dropLast := fun w hw => by
            rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
              List.dropLast_cons_of_ne_nil hu_ne]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ hw)
          have hlift : ∀ xs : List (Fin n), NoAdjBoth (fun v => min i j < v) xs →
              (∀ w ∈ xs, w ∈ (s ++ v₀ :: u).dropLast) → NoAdjBoth (fun v => v₀ < v) xs := by
            intro xs hxs hmem
            induction xs with
            | nil => exact trivial
            | cons a t ihu =>
              cases t with
              | nil => exact trivial
              | cons b t' =>
                rw [noAdjBoth_cons_cons] at hxs ⊢
                refine ⟨fun ⟨ha, hb⟩ => hxs.1 ⟨hgt_lift a (hmem a List.mem_cons_self) ha,
                    hgt_lift b (hmem b (List.mem_cons_of_mem _ List.mem_cons_self)) hb⟩,
                  ihu hxs.2 (fun w hw => hmem w (List.mem_cons_of_mem _ hw))⟩
          exact hlift u.dropLast hsub hmem_u
        have hlt₁ : (i : ℕ) * n + (v₀ : ℕ) < (i : ℕ) * n + (j : ℕ) :=
          lex_lt_of_eq_snd_lt (lt_of_lt_of_le hv₀_prop.2 (min_le_right i j))
        have hlt₂ : (v₀ : ℕ) * n + (j : ℕ) < (i : ℕ) * n + (j : ℕ) :=
          lex_lt_of_fst_lt (lt_of_lt_of_le hv₀_prop.2 (min_le_left i j))
        have hr₁ : Realized (ijkSeqBefore n i j) i (s ++ [v₀]) :=
          (ih _ (hlex ▸ hlt₁) hnd₁ hlast₁ hprop₁ rfl).mono_prefix
            (ijkSeqUpTo_prefix_ijkSeqBefore hlt₁)
        have hr₂ : Realized (ijkSeqBefore n i j) v₀ u :=
          (ih _ (hlex ▸ hlt₂) hnd₂ hlast₂ hprop₂ rfl).mono_prefix
            (ijkSeqUpTo_prefix_ijkSeqBefore hlt₂)
        rw [ijkSeqUpTo_eq_append, hsplit]
        have hmem_blk : (i, ((s ++ [v₀]) ++ u).getLastD i, v₀) ∈ ijkBlock n i j := by
          have hlast_full : ((s ++ [v₀]) ++ u).getLastD i = j := by rw [← hsplit, hlast]
          rw [hlast_full]
          simp [ijkBlock]
        obtain ⟨b₁, b₂, hblk⟩ := List.append_of_mem hmem_blk
        rw [hblk, ← List.append_assoc]
        simpa only [hlast₁] using
          realized_of_split_mem (T₁ := ijkSeqBefore n i j ++ b₁) (T₂ := b₂)
            (p₀ := i) (l₁ := s ++ [v₀]) (l₂ := u) (by simp) hu_ne
            hr₁.mono_append (hlast₁.symm ▸ hr₂.mono_append)
      · -- No interior vertex is `< min i j`. By `Nodup`, every interior vertex is `> min i j`,
        -- so properness forces `l.dropLast.length ≤ 1`, i.e., `l.length = 2`.
        push Not at hsmall
        have hall_gt : ∀ v ∈ l.dropLast, min i j < v := by
          intro v hv
          have hv_ge : min i j ≤ v := hsmall v hv
          have hv_ne_i : v ≠ i := fun he =>
            (List.nodup_cons.mp hnd).1 (he ▸ List.dropLast_subset _ hv)
          have hv_ne_j : v ≠ j := by
            intro he
            rcases l.eq_nil_or_concat with rfl | ⟨pref, lastv, rfl⟩
            · simp at hv
            · rw [List.concat_eq_append] at hnd hlast hv
              rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil] at hlast
              rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
                List.dropLast_singleton, List.append_nil] at hv
              have hnd_l := (List.nodup_cons.mp hnd).2
              rw [List.nodup_append] at hnd_l
              exact hnd_l.2.2 v hv lastv List.mem_cons_self (he.trans hlast.symm)
          rcases lt_or_eq_of_le hv_ge with hlt | heq
          · exact hlt
          · rcases min_choice i j with hmin | hmin
            · exact absurd (heq.symm.trans hmin) hv_ne_i
            · exact absurd (heq.symm.trans hmin) hv_ne_j
        have hdrop_le : l.dropLast.length ≤ 1 := by
          rw [isProperPath_iff] at hprop
          rw [hlast] at hprop
          exact hprop.length_le_one_of_forall hall_gt
        have hlen2 : l.length = 2 := by
          rw [List.length_dropLast] at hdrop_le
          omega
        obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen2
        have hbj : b = j := by simpa using hlast
        subst hbj
        rw [ijkSeqUpTo_eq_append]
        have hmem_blk : (i, ([a] ++ [b]).getLastD i, ([a] : List (Fin n)).getLastD i) ∈
            ijkBlock n i b := by
          simp [ijkBlock]
        obtain ⟨b₁, b₂, hblk⟩ := List.append_of_mem hmem_blk
        rw [hblk, ← List.append_assoc]
        change Realized (ijkSeqBefore n i b ++ b₁ ++ (i, ([a] ++ [b]).getLastD i,
          ([a] : List (Fin n)).getLastD i) :: b₂) i ([a] ++ [b])
        exact realized_of_split_mem (by simp) (by simp)
          (.short _ _ _ (by simp)) (.short _ _ _ (by simp))

/-- Appending an increasing suffix preserves realization in `ijkSeqUpTo` (`main.tex:600`). -/
theorem realized_ijkSeqUpTo_append_increasing {n : ℕ} {p₀ : Fin n} {l₁ l₂ : List (Fin n)}
    (hr₁ : Realized (ijkSeqUpTo n p₀ (l₁.getLastD p₀)) p₀ l₁)
    (hinc : IsIncreasingPath (l₁.getLastD p₀) l₂) :
    Realized (ijkSeqUpTo n p₀ ((l₁ ++ l₂).getLastD p₀)) p₀ (l₁ ++ l₂) := by
  induction l₂ using List.reverseRecOn with
  | nil => simpa using hr₁
  | append_singleton m y ih =>
    have hsplit_inc := hinc.split_append
    have hr_m := ih hsplit_inc.1
    rw [← List.append_assoc]
    by_cases hne : l₁ ++ m = []
    · rw [hne, List.nil_append]
      exact .short _ _ _ (by simp)
    · have hz_lt : (l₁ ++ m).getLastD p₀ < y := by
        have h1 := hsplit_inc.2
        rw [isIncreasingPath_cons] at h1
        simpa [List.getLastD_append] using h1.1
      have hlex : (p₀ : ℕ) * n + ((l₁ ++ m).getLastD p₀ : ℕ) < (p₀ : ℕ) * n + (y : ℕ) :=
        lex_lt_of_eq_snd_lt hz_lt
      have hr_before : Realized (ijkSeqBefore n p₀ y) p₀ (l₁ ++ m) :=
        hr_m.mono_prefix (ijkSeqUpTo_prefix_ijkSeqBefore hlex)
      have hlast_full : ((l₁ ++ m) ++ [y]).getLastD p₀ = y := by simp
      rw [hlast_full, ijkSeqUpTo_eq_append]
      have hmem_blk : (p₀, ((l₁ ++ m) ++ [y]).getLastD p₀, (l₁ ++ m).getLastD p₀) ∈
          ijkBlock n p₀ y := by
        rw [hlast_full]
        simp [ijkBlock]
      obtain ⟨b₁, b₂, hblk⟩ := List.append_of_mem hmem_blk
      rw [hblk, ← List.append_assoc]
      exact realized_of_split_mem hne (by simp) hr_before.mono_append (.short _ _ _ (by simp))

/-- Prepending a decreasing prefix preserves realization in `ijkSeqUpTo` (`main.tex:600`). -/
theorem realized_ijkSeqUpTo_prepend_decreasing {n : ℕ} {p₀ : Fin n} {l₁ l₂ : List (Fin n)}
    (hdec : IsDecreasingPath p₀ l₁)
    (hr₂ : Realized (ijkSeqUpTo n (l₁.getLastD p₀) (l₂.getLastD (l₁.getLastD p₀)))
      (l₁.getLastD p₀) l₂) :
    Realized (ijkSeqUpTo n p₀ ((l₁ ++ l₂).getLastD p₀)) p₀ (l₁ ++ l₂) := by
  induction l₁ generalizing p₀ with
  | nil => simpa using hr₂
  | cons a t ih =>
    rw [isDecreasingPath_cons] at hdec
    have hr₂' : Realized (ijkSeqUpTo n (t.getLastD a) (l₂.getLastD (t.getLastD a)))
        (t.getLastD a) l₂ := by
      rwa [List.getLastD_cons] at hr₂
    have hr_tail : Realized (ijkSeqUpTo n a ((t ++ l₂).getLastD a)) a (t ++ l₂) :=
      ih hdec.2 hr₂'
    by_cases hne : t ++ l₂ = []
    · have hcons : (a :: t) ++ l₂ = [a] := by simp [hne]
      rw [hcons]
      exact .short _ _ _ (by simp)
    · have hlex : (a : ℕ) * n + ((t ++ l₂).getLastD a : ℕ) <
          (p₀ : ℕ) * n + ((t ++ l₂).getLastD a : ℕ) :=
        lex_lt_of_fst_lt hdec.1
      have hr_before : Realized (ijkSeqBefore n p₀ ((t ++ l₂).getLastD a)) a (t ++ l₂) :=
        hr_tail.mono_prefix (ijkSeqUpTo_prefix_ijkSeqBefore hlex)
      have hlast_eq : ((a :: t) ++ l₂).getLastD p₀ = (t ++ l₂).getLastD a := by
        rw [List.cons_append, List.getLastD_cons]
      rw [hlast_eq, ijkSeqUpTo_eq_append]
      have hcons : (a :: t) ++ l₂ = [a] ++ (t ++ l₂) := rfl
      rw [hcons]
      have hmem_blk : (p₀, ([a] ++ (t ++ l₂)).getLastD p₀, ([a] : List (Fin n)).getLastD p₀) ∈
          ijkBlock n p₀ ((t ++ l₂).getLastD a) := by
        have h1 : ([a] ++ (t ++ l₂)).getLastD p₀ = (t ++ l₂).getLastD a := by
          rw [List.singleton_append, List.getLastD_cons]
        rw [h1]
        simp [ijkBlock]
      obtain ⟨b₁, b₂, hblk⟩ := List.append_of_mem hmem_blk
      rw [hblk, ← List.append_assoc]
      have ha_last : ([a] : List (Fin n)).getLastD p₀ = a := by
        rw [List.getLastD_cons, List.getLastD_nil]
      exact realized_of_split_mem (by simp) hne (.short _ _ _ (by simp))
        (ha_last.symm ▸ hr_before.mono_append)

/-- Every simple path satisfying `IsIjkPattern` is realized by `ijkSeq n` (`thm:main`, `←`). -/
theorem realized_ijkSeq_of_pattern {n : ℕ} {p₀ : Fin n} {l : List (Fin n)}
    (hnd : (p₀ :: l).Nodup) (hpat : IsIjkPattern p₀ l) :
    Realized (ijkSeq n) p₀ l := by
  rcases hpat with ⟨_, l₁, l₂, rfl, hprop, hinc, _⟩ | ⟨_, l₁, l₂, rfl, hdec, hprop, _⟩
  · have hnd₁ : (p₀ :: l₁).Nodup := hnd.sublist (by simp)
    have hr₁ := realized_ijkSeqUpTo_of_proper hnd₁ rfl hprop
    exact (realized_ijkSeqUpTo_append_increasing hr₁ hinc).mono_prefix
      (ijkSeqUpTo_prefix_ijkSeq _ _)
  · have hnd₂ : (l₁.getLastD p₀ :: l₂).Nodup := by
      rcases l₁.eq_nil_or_concat with rfl | ⟨m, b, rfl⟩
      · simpa using hnd
      · rw [List.concat_eq_append] at hnd ⊢
        rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil]
        exact hnd.sublist (by simp [List.append_assoc])
    have hr₂ := realized_ijkSeqUpTo_of_proper hnd₂ rfl hprop
    exact (realized_ijkSeqUpTo_prepend_decreasing hdec hr₂).mono_prefix
      (ijkSeqUpTo_prefix_ijkSeq _ _)

/-! ### Proof of Theorem 3.1 (`→` direction) -/

/-- Split an increasing path `a :: l` ending at `≥ i` at its first vertex `z ≥ i`. -/
private theorem split_increasing_first_ge {n : ℕ} {a i : Fin n} {l : List (Fin n)}
    (hinc : IsIncreasingPath a l) (hend : i ≤ l.getLastD a) :
    ∃ u v : List (Fin n), l = u ++ v ∧
      i ≤ u.getLastD a ∧
      (∀ w ∈ (a :: u).dropLast, w < i) ∧
      IsIncreasingPath (u.getLastD a) v := by
  induction l generalizing a with
  | nil =>
    exact ⟨[], [], rfl, hend, by simp, isIncreasingPath_nil a⟩
  | cons b t ih =>
    by_cases hai : i ≤ a
    · exact ⟨[], b :: t, rfl, hai, by simp, hinc⟩
    · push Not at hai
      rw [isIncreasingPath_cons] at hinc
      rw [List.getLastD_cons] at hend
      obtain ⟨u, v, rfl, hge, hlt, hv_inc⟩ := ih hinc.2 hend
      refine ⟨b :: u, v, rfl, by rw [List.getLastD_cons]; exact hge, ?_,
        by rw [List.getLastD_cons]; exact hv_inc⟩
      intro w hw
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)] at hw
      rcases List.mem_cons.mp hw with rfl | hwu
      · exact hai
      · exact hlt w hwu

/-- Split a decreasing path `a :: l` starting at `a ≥ j` at its last vertex `z ≥ j`. -/
private theorem split_decreasing_last_ge {n : ℕ} {a j : Fin n} {l : List (Fin n)}
    (hdec : IsDecreasingPath a l) (hstart : j ≤ a) :
    ∃ u v : List (Fin n), l = u ++ v ∧
      j ≤ u.getLastD a ∧
      IsDecreasingPath a u ∧
      (∀ w ∈ v, w < j) := by
  induction l generalizing a with
  | nil =>
    exact ⟨[], [], rfl, hstart, isDecreasingPath_nil a, by simp⟩
  | cons b t ih =>
    rw [isDecreasingPath_cons] at hdec
    by_cases hbj : j ≤ b
    · obtain ⟨u, v, rfl, hge, hu_dec, hv_lt⟩ := ih hdec.2 hbj
      refine ⟨b :: u, v, rfl, by rw [List.getLastD_cons]; exact hge, ?_, hv_lt⟩
      exact List.isChain_cons_cons.mpr ⟨hdec.1, hu_dec⟩
    · push Not at hbj
      refine ⟨[], b :: t, rfl, hstart, isDecreasingPath_nil a, ?_⟩
      intro w hw
      have hle := IsDecreasingPath.forall_le_start hdec.2 w hw
      exact lt_of_le_of_lt hle hbj

/-- Core lemma for Case 1 (`i < j`, `k < i`): gluing `dec(i → x₁) ++ prop(x₁ → k)` and
`prop(k → x₂) ++ inc(x₂ → j)` produces an `IsProperIncPath` from `i` to `j`. -/
private theorem glue_case1_properInc {n : ℕ} {i j k : Fin n}
    (hij : i < j) (hki : k < i)
    {l₁ l₂ : List (Fin n)}
    (hl₁_last : l₁.getLastD i = k) (hl₂_last : l₂.getLastD k = j)
    (hdp₁ : IsDecProperPath i l₁) (hpi₂ : IsProperIncPath k l₂) :
    IsProperIncPath i (l₁ ++ l₂) := by
  obtain ⟨d₁, p₁, rfl, hdec₁, hprop₁, hle₁⟩ := hdp₁
  obtain ⟨p₂, inc₂, rfl, hprop₂, hinc₂, hle₂⟩ := hpi₂
  have hinc₂_end : i ≤ inc₂.getLastD (p₂.getLastD k) := by
    rw [List.getLastD_append] at hl₂_last
    rw [hl₂_last]
    exact hij.le
  obtain ⟨u, v, rfl, huz, hlt_u, hv_inc⟩ := split_increasing_first_ge hinc₂ hinc₂_end
  set pref := d₁ ++ p₁ ++ p₂ ++ u
  have hpref_last : pref.getLastD i = u.getLastD (p₂.getLastD k) := by
    simp only [pref, List.getLastD_append]
    rw [List.getLastD_append] at hl₁_last
    rw [hl₁_last]
  refine ⟨pref, v, by simp [pref, List.append_assoc], ?_, hpref_last.symm ▸ hv_inc,
    hpref_last.symm ▸ huz⟩
  -- Prove `IsProperPath i pref`: since `i ≤ pref.getLastD i`, threshold is `i`.
  rw [isProperPath_iff, hpref_last, min_eq_left huz]
  -- Helper: `NoAdjBoth (i < ·) (d₁ ++ p₁)`.
  have hdp_no : NoAdjBoth (fun w => i < w) (d₁ ++ p₁) := by
    -- Check `d₁` (all `≤ i`), `p₁.dropLast` (proper with min `k < i`), and `p₁.getLast` (`= k`).
    have hd₁_le : ∀ w ∈ d₁, ¬(i < w) := fun w hw =>
      not_lt.mpr (hdec₁.forall_le_start w (List.mem_cons_of_mem _ hw))
    have hx₁_le : d₁.getLastD i ≤ i := hdec₁.last_le
    have hp₁_last : p₁.getLastD (d₁.getLastD i) = k := by
      simpa [List.getLastD_append] using hl₁_last
    have hp₁_drop : NoAdjBoth (fun w => i < w) p₁.dropLast := by
      rw [isProperPath_iff, hp₁_last] at hprop₁
      exact hprop₁.mono fun w hw => lt_of_le_of_lt (min_le_right _ _) (lt_trans hki hw)
    have hp₁_full : NoAdjBoth (fun w => i < w) p₁ := by
      rcases p₁.eq_nil_or_concat with rfl | ⟨m, b, rfl⟩
      · exact trivial
      · rw [List.concat_eq_append] at hp₁_last hp₁_drop ⊢
        rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil] at hp₁_last
        subst hp₁_last
        rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
          List.dropLast_singleton, List.append_nil] at hp₁_drop
        rw [noAdjBoth_append]
        exact ⟨hp₁_drop, trivial, fun _ _ _ hb ⟨_, hbi⟩ => by
          simp only [List.head?_cons, Option.some.injEq] at hb
          subst hb
          exact not_lt.mpr hki.le hbi⟩
    rw [noAdjBoth_append]
    refine ⟨noAdjBoth_of_forall_not hd₁_le, hp₁_full, fun a _ ha _ ⟨hai, _⟩ => ?_⟩
    exact hd₁_le a (List.mem_of_getLast? ha) hai
  -- Also note `(d₁ ++ p₁).getLastD i = k < i`.
  have hdp_last_lt : ∀ a, (d₁ ++ p₁).getLast? = some a → ¬(i < a) := by
    intro a ha
    have ha_eq : a = k := by
      have hget : ∀ (xs : List (Fin n)) (d : Fin n), xs.getLast? = some a → xs.getLastD d = a := by
        intro xs
        induction xs with
        | nil => intro _ h; simp at h
        | cons x t ihx =>
          intro d h
          cases t with
          | nil => simpa using h
          | cons y t' =>
            rw [List.getLast?_cons_cons] at h
            rw [List.getLastD_cons]
            exact ihx x h
      exact (hget (d₁ ++ p₁) i ha).symm.trans hl₁_last
    subst ha_eq
    exact not_lt.mpr hki.le
  -- Now consider whether `u = []` or `u ≠ []`.
  cases u with
  | nil =>
    simp only [pref, List.append_nil]
    cases p₂ with
    | nil =>
      rw [List.append_nil]
      exact hdp_no.dropLast
    | cons a t =>
      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil a t), noAdjBoth_append]
      have hp₂_drop : NoAdjBoth (fun w => i < w) (a :: t).dropLast := by
        rw [isProperPath_iff] at hprop₂
        exact hprop₂.mono fun w hw => lt_of_le_of_lt (min_le_left _ _) (lt_trans hki hw)
      exact ⟨hdp_no, hp₂_drop, fun x _ hx _ ⟨hxi, _⟩ => hdp_last_lt x hx hxi⟩
  | cons a t =>
    -- Every element of `(p₂.getLastD k :: a :: t).dropLast` is `< i`!
    -- In particular, `p₂.getLastD k < i` AND every element of `(a :: t).dropLast` is `< i`!
    have hx₂_lt : p₂.getLastD k < i := by
      apply hlt_u (p₂.getLastD k)
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil a t)]
      exact List.mem_cons_self
    have hu_drop_lt : ∀ w ∈ (a :: t).dropLast, ¬(i < w) := fun w hw => by
      have hmem : w ∈ (p₂.getLastD k :: a :: t).dropLast := by
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil a t)]
        exact List.mem_cons_of_mem _ hw
      exact not_lt.mpr (hlt_u w hmem).le
    have hp₂_full : NoAdjBoth (fun w => i < w) p₂ := by
      rcases p₂.eq_nil_or_concat with rfl | ⟨m, b, rfl⟩
      · exact trivial
      · rw [List.concat_eq_append] at hprop₂ hx₂_lt ⊢
        rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil] at hx₂_lt
        have hp₂_drop : NoAdjBoth (fun w => i < w) m := by
          rw [isProperPath_iff] at hprop₂
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_singleton, List.append_nil] at hprop₂
          exact hprop₂.mono fun w hw => lt_of_le_of_lt (min_le_left _ _) (lt_trans hki hw)
        rw [noAdjBoth_append]
        exact ⟨hp₂_drop, trivial, fun _ _ _ hb ⟨_, hbi⟩ => by
          simp only [List.head?_cons, Option.some.injEq] at hb
          subst hb
          exact not_lt.mpr hx₂_lt.le hbi⟩
    simp only [pref]
    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil a t), noAdjBoth_append, noAdjBoth_append]
    refine ⟨⟨hdp_no, hp₂_full, fun x _ hx _ ⟨hxi, _⟩ => hdp_last_lt x hx hxi⟩,
      noAdjBoth_of_forall_not hu_drop_lt, fun _ y _ hy ⟨_, hyi⟩ => ?_⟩
    exact hu_drop_lt y (List.mem_of_head? hy) hyi

/-- Core lemma for Case 4 (`j < i`, `k < j`): symmetric to Case 1. -/
private theorem glue_case4_decProper {n : ℕ} {i j k : Fin n}
    (hji : j < i) (hkj : k < j)
    {l₁ l₂ : List (Fin n)}
    (hl₁_last : l₁.getLastD i = k) (hl₂_last : l₂.getLastD k = j)
    (hdp₁ : IsDecProperPath i l₁) (hpi₂ : IsProperIncPath k l₂) :
    IsDecProperPath i (l₁ ++ l₂) := by
  -- Reverse to Case 1: `rev(l₁ ++ l₂) = rev(l₂) ++ rev(l₁)` goes from `j` to `i` (`j < i`)
  -- via `k < j`!
  have hrev_dp : IsDecProperPath j (revTail k l₂) := by
    have := isDecProperPath_rev_of_properInc hpi₂
    rwa [revStart_eq_getLastD, hl₂_last] at this
  have hrev_pi : IsProperIncPath k (revTail i l₁) := by
    have := isProperIncPath_rev_of_decProper hdp₁
    rwa [revStart_eq_getLastD, hl₁_last] at this
  have hlast_r2 : (revTail k l₂).getLastD j = k := by
    have := revTail_getLastD k l₂
    rwa [revStart_eq_getLastD, hl₂_last] at this
  have hlast_r1 : (revTail i l₁).getLastD k = i := by
    have := revTail_getLastD i l₁
    rwa [revStart_eq_getLastD, hl₁_last] at this
  have hcase1 : IsProperIncPath j (revTail k l₂ ++ revTail i l₁) :=
    glue_case1_properInc hji hkj hlast_r2 hlast_r1 hrev_dp hrev_pi
  have hrev_eq : revTail i (l₁ ++ l₂) = revTail k l₂ ++ revTail i l₁ := by
    rw [revTail_append, hl₁_last]
  have hs_eq : revStart i (l₁ ++ l₂) = j := by
    rw [revStart_eq_getLastD, List.getLastD_append, hl₁_last, hl₂_last]
  have hrev_pi_full : IsProperIncPath (revStart i (l₁ ++ l₂)) (revTail i (l₁ ++ l₂)) := by
    rw [hs_eq, hrev_eq]
    exact hcase1
  have hback := isDecProperPath_rev_of_properInc hrev_pi_full
  have hrs : revStart (revStart i (l₁ ++ l₂)) (revTail i (l₁ ++ l₂)) = i := revTail_getLastD _ _
  have hrt : revTail (revStart i (l₁ ++ l₂)) (revTail i (l₁ ++ l₂)) = l₁ ++ l₂ := by
    have heq : i :: revTail (revStart i (l₁ ++ l₂)) (revTail i (l₁ ++ l₂)) = i :: (l₁ ++ l₂) :=
      calc i :: revTail (revStart i (l₁ ++ l₂)) (revTail i (l₁ ++ l₂))
          = revStart (revStart i (l₁ ++ l₂)) (revTail i (l₁ ++ l₂)) ::
              revTail (revStart i (l₁ ++ l₂)) (revTail i (l₁ ++ l₂)) := by rw [hrs]
        _ = (revStart i (l₁ ++ l₂) :: revTail i (l₁ ++ l₂)).reverse := revStart_cons_revTail _ _
        _ = (i :: (l₁ ++ l₂)).reverse.reverse := by rw [revStart_cons_revTail]
        _ = i :: (l₁ ++ l₂) := List.reverse_reverse _
    exact (List.cons.inj heq).2
  rwa [hrs, hrt] at hback

/-- **Strong `→` direction of Theorem 3.1**: every walk (not necessarily simple) with distinct
endpoints realized by a prefix of `distinctTriples (ijkSeq n)` satisfies `IsIjkPattern`. -/
theorem isIjkPattern_of_realized_distinctPrefix {n : ℕ}
    {P : List (Fin n × Fin n × Fin n)} (hP : P <+: distinctTriples (ijkSeq n))
    {p₀ : Fin n} {l : List (Fin n)}
    (hr : Realized P p₀ l) (hne : p₀ ≠ l.getLastD p₀) :
    IsIjkPattern p₀ l := by
  induction P using List.reverseRecOn generalizing p₀ l with
  | nil =>
    cases hr with
    | short _ _ _ hl =>
      cases l with
      | nil => exact absurd rfl hne
      | cons b t =>
        cases t with
        | nil =>
          simp only [List.getLastD_cons, List.getLastD_nil] at hne ⊢
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨hlt, [b], [], by simp, isProperPath_singleton p₀ b,
              isIncreasingPath_nil b, by simpa using hlt.le⟩
          · exact Or.inr ⟨hgt, [], [b], rfl, isDecreasingPath_nil p₀,
              isProperPath_singleton p₀ b, hgt.le⟩
        | cons _ _ => simp at hl
    | split d hd => simp at hd
  | append_singleton T t ih =>
    obtain ⟨i, j, k⟩ := t
    have hT_pref : T <+: distinctTriples (ijkSeq n) :=
      (List.prefix_append T [(i, j, k)]).trans hP
    rw [realized_append_singleton_iff] at hr
    rcases hr with hr_prev | ⟨rfl, hj, l₁, l₂, rfl, hl₁_ne, hl₂_ne, hl₁_last, hr₁, hr₂⟩
    · exact ih hT_pref hr_prev hne
    · -- Extract distinctness of `i, j, k` and lexicographic ordering of `T` vs `(i, j, k)`.
      have hmem_dist : (i, j, k) ∈ distinctTriples (ijkSeq n) :=
        hP.subset (by simp)
      have hdist : i ≠ j ∧ i ≠ k ∧ j ≠ k := mem_distinctTriples_ne hmem_dist
      have hpair_T : ∀ x ∈ T, (x.1 : ℕ) * n + (x.2.1 : ℕ) ≤ (i : ℕ) * n + (j : ℕ) := by
        have hpw_all : (distinctTriples (ijkSeq n)).Pairwise
            (fun x y => (x.1 : ℕ) * n + (x.2.1 : ℕ) ≤ (y.1 : ℕ) * n + (y.2.1 : ℕ)) :=
          (pairwise_lex_ijkSeq n).filter _
        have hpw_P := hpw_all.sublist hP.sublist
        rw [List.pairwise_append] at hpw_P
        intro x hx
        exact hpw_P.2.2 x hx (i, j, k) List.mem_cons_self
      have hshort_of_gt : ∀ {a : Fin n} {xs : List (Fin n)},
          (i : ℕ) * n + (j : ℕ) < (a : ℕ) * n + (xs.getLastD a : ℕ) →
          Realized T a xs → xs ≠ [] → xs = [xs.getLastD a] := by
        intro a xs hlt hrx hxs_ne
        have hno : ∀ c : Fin n, (a, xs.getLastD a, c) ∉ T := fun c hc =>
          not_le_of_gt hlt (hpair_T (a, xs.getLastD a, c) hc)
        have hlen := length_le_one_of_realized_no_triple hno hrx
        cases xs with
        | nil => exact absurd rfl hxs_ne
        | cons b rest =>
          cases rest with
          | nil => simp
          | cons _ _ => simp at hlen
      have hl₂_last : l₂.getLastD k = j := by
        rw [List.getLastD_append, hl₁_last] at hj
        exact hj.symm
      have hpat₁ : IsIjkPattern i l₁ := ih hT_pref hr₁ (hl₁_last ▸ hdist.2.1)
      have hpat₂ : IsIjkPattern k l₂ := ih hT_pref hr₂ (hl₂_last ▸ hdist.2.2.symm)
      -- Split into the 6 cases of `main.tex:606-613`.
      rcases lt_or_gt_of_ne hdist.1 with hij | hji
      · -- `i < j`: Cases 1, 2, 3.
        left
        refine ⟨hj ▸ hij, ?_⟩
        rcases lt_or_gt_of_ne hdist.2.1.symm with hki | hik
        · -- Case 1: `k < i < j`.
          have hdp₁ : IsDecProperPath i l₁ := by
            rcases hpat₁ with ⟨hlt, _⟩ | ⟨_, hdp⟩
            · rw [hl₁_last] at hlt; exact absurd hlt (not_lt.mpr hki.le)
            · exact hdp
          have hpi₂ : IsProperIncPath k l₂ := by
            rcases hpat₂ with ⟨_, hpi⟩ | ⟨hlt, _⟩
            · exact hpi
            · rw [hl₂_last] at hlt; exact absurd hlt (not_lt.mpr (lt_trans hki hij).le)
          exact glue_case1_properInc hij hki hl₁_last hl₂_last hdp₁ hpi₂
        · rcases lt_or_gt_of_ne hdist.2.2.symm with hkj | hjk
          · -- Case 2: `i < k < j`. Then `(k, j) >_lex (i, j)`, so `l₂ = [j]`.
            have hl₂_eq : l₂ = [j] := by
              have hlex : (i : ℕ) * n + (j : ℕ) < (k : ℕ) * n + (l₂.getLastD k : ℕ) :=
                lex_lt_of_fst_lt hik
              have h := hshort_of_gt hlex hr₂ hl₂_ne
              rwa [hl₂_last] at h
            have hpi₁ : IsProperIncPath i l₁ := by
              rcases hpat₁ with ⟨_, hpi⟩ | ⟨hlt, _⟩
              · exact hpi
              · rw [hl₁_last] at hlt; exact absurd hlt (not_lt.mpr hik.le)
            obtain ⟨a, b, rfl, hprop_a, hinc_b, hle_a⟩ := hpi₁
            rw [hl₂_eq]
            refine ⟨a, b ++ [j], by simp [List.append_assoc], hprop_a, ?_, hle_a⟩
            refine hinc_b.append_singleton ?_
            rw [List.getLastD_append] at hl₁_last
            rwa [hl₁_last]
          · -- Case 3: `i < j < k`. Both `(i, k)` and `(k, j)` are `>_lex (i, j)`, so `l = [k, j]`.
            have hl₁_eq : l₁ = [k] := by
              have hlex : (i : ℕ) * n + (j : ℕ) < (i : ℕ) * n + (l₁.getLastD i : ℕ) :=
                lex_lt_of_eq_snd_lt (hl₁_last ▸ hjk)
              have h := hshort_of_gt hlex hr₁ hl₁_ne
              rwa [hl₁_last] at h
            have hl₂_eq : l₂ = [j] := by
              have hlex : (i : ℕ) * n + (j : ℕ) < (k : ℕ) * n + (l₂.getLastD k : ℕ) :=
                lex_lt_of_fst_lt hik
              have h := hshort_of_gt hlex hr₂ hl₂_ne
              rwa [hl₂_last] at h
            rw [hl₁_eq, hl₂_eq]
            exact ⟨[k, j], [], by simp, isProperPath_pair i k j, isIncreasingPath_nil _,
              by simpa using hij.le⟩
      · -- `j < i`: Cases 4, 5, 6.
        right
        refine ⟨hj ▸ hji, ?_⟩
        rcases lt_or_gt_of_ne hdist.2.2.symm with hkj | hjk
        · -- Case 4: `k < j < i`.
          have hdp₁ : IsDecProperPath i l₁ := by
            rcases hpat₁ with ⟨hlt, _⟩ | ⟨_, hdp⟩
            · rw [hl₁_last] at hlt; exact absurd hlt (not_lt.mpr (lt_trans hkj hji).le)
            · exact hdp
          have hpi₂ : IsProperIncPath k l₂ := by
            rcases hpat₂ with ⟨_, hpi⟩ | ⟨hlt, _⟩
            · exact hpi
            · rw [hl₂_last] at hlt; exact absurd hlt (not_lt.mpr hkj.le)
          exact glue_case4_decProper hji hkj hl₁_last hl₂_last hdp₁ hpi₂
        · rcases lt_or_gt_of_ne hdist.2.1.symm with hki | hik
          · -- Case 5: `j < k < i`. Then `(i, k) >_lex (i, j)`, so `l₁ = [k]`.
            have hl₁_eq : l₁ = [k] := by
              have hlex : (i : ℕ) * n + (j : ℕ) < (i : ℕ) * n + (l₁.getLastD i : ℕ) :=
                lex_lt_of_eq_snd_lt (hl₁_last ▸ hjk)
              have h := hshort_of_gt hlex hr₁ hl₁_ne
              rwa [hl₁_last] at h
            have hdp₂ : IsDecProperPath k l₂ := by
              rcases hpat₂ with ⟨hlt, _⟩ | ⟨_, hdp⟩
              · rw [hl₂_last] at hlt; exact absurd hlt (not_lt.mpr hjk.le)
              · exact hdp
            obtain ⟨a, b, rfl, hdec_a, hprop_b, hle_b⟩ := hdp₂
            rw [hl₁_eq]
            refine ⟨k :: a, b, rfl, hdec_a.cons hki, by rw [List.getLastD_cons]; exact hprop_b, ?_⟩
            rw [List.singleton_append, List.getLastD_cons, List.getLastD_cons]
            exact hle_b
          · -- Case 6: `j < i < k`. Both `(i, k)` and `(k, j)` are `>_lex (i, j)`, so `l = [k, j]`.
            have hl₁_eq : l₁ = [k] := by
              have hlex : (i : ℕ) * n + (j : ℕ) < (i : ℕ) * n + (l₁.getLastD i : ℕ) :=
                lex_lt_of_eq_snd_lt (hl₁_last ▸ lt_trans hji hik)
              have h := hshort_of_gt hlex hr₁ hl₁_ne
              rwa [hl₁_last] at h
            have hl₂_eq : l₂ = [j] := by
              have hlex : (i : ℕ) * n + (j : ℕ) < (k : ℕ) * n + (l₂.getLastD k : ℕ) :=
                lex_lt_of_fst_lt hik
              have h := hshort_of_gt hlex hr₂ hl₂_ne
              rwa [hl₂_last] at h
            rw [hl₁_eq, hl₂_eq]
            exact ⟨[], [k, j], rfl, isDecreasingPath_nil i, isProperPath_pair i k j,
              by simpa using hji.le⟩

/-- **Theorem 3.1** (`thm:main`): in an `n`-vertex graph, a nonempty simple path `p₀ :: l` is
realized by `T_{ijk}(n)` if and only if it satisfies `IsIjkPattern p₀ l`. -/
theorem realized_ijkSeq_iff {n : ℕ} {p₀ : Fin n} {l : List (Fin n)}
    (hl : l ≠ []) (hnd : (p₀ :: l).Nodup) :
    Realized (ijkSeq n) p₀ l ↔ IsIjkPattern p₀ l := by
  constructor
  · intro hr
    have hne : p₀ ≠ l.getLastD p₀ := by
      cases l with
      | nil => exact absurd rfl hl
      | cons a t =>
        rw [List.getLastD_cons]
        intro he
        exact (List.nodup_cons.mp hnd).1 (he ▸ List.getLastD_mem_cons (l := t) (a := a))
    exact isIjkPattern_of_realized_distinctPrefix List.prefix_rfl
      ((realized_distinctTriples_iff (ijkSeq n) hnd).mpr hr) hne
  · exact realized_ijkSeq_of_pattern hnd

/-! ### Corollary 2.3 (`def:obvrel_ijk`) and Corollary 3.2 (`cor:main`) -/

/-- **Corollary 2.3** (`def:obvrel_ijk`): under `NoNegCycle W`, `ijkMatrix W i j` is the
greatest lower bound of weights of all simple paths from `i` to `j` realized by `T_{ijk}(n)`. -/
theorem ijkMatrix_isGLB_realized {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) (i j : Fin n) :
    IsGLB {x | ∃ l : List (Fin n), (i :: l).Nodup ∧ l.getLastD i = j ∧
      Realized (ijkSeq n) i l ∧ walkWeight W i l = x} (ijkMatrix W i j) := by
  rw [ijkMatrix_eq_runSeq]
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨l, _, rfl, hr, rfl⟩
    exact runSeq_le_walkWeight_of_realized hW hr
  · rw [← runSeq_distinctTriples hW (ijkSeq n)]
    rcases exists_realized_walk_of_runSeq W (distinctTriples (ijkSeq n)) i j with
      h0 | ⟨l, hl, hr, hw⟩
    · exact h0 ▸ le_zero b
    · by_cases hij : i = j
      · subst hij
        have hdiag : runSeq W (distinctTriples (ijkSeq n)) i i = 1 :=
          runSeq_diag_eq_one hW _ i
        rw [hdiag]
        exact hb ⟨[], List.nodup_singleton i, rfl, .short _ _ _ (by simp), rfl⟩
      · have hpat : IsIjkPattern i l :=
          isIjkPattern_of_realized_distinctPrefix List.prefix_rfl hr (hl.symm ▸ hij)
        rcases hpat with ⟨hlt, hpi⟩ | ⟨hlt, hdp⟩
        · obtain ⟨l', hnd', hlast', hpi', hle'⟩ := exists_nodup_properInc hW i l hpi
          have hr' : Realized (ijkSeq n) i l' :=
            realized_ijkSeq_of_pattern hnd' (Or.inl ⟨hlast'.symm ▸ hlt, hpi'⟩)
          have hge' : runSeq W (distinctTriples (ijkSeq n)) i j ≤ walkWeight W i l' := by
            rw [runSeq_distinctTriples hW (ijkSeq n)]
            have := runSeq_le_walkWeight_of_realized hW hr'
            rwa [hlast', hl] at this
          have heq' : walkWeight W i l' = runSeq W (distinctTriples (ijkSeq n)) i j :=
            le_antisymm (hle'.trans_eq hw) hge'
          exact heq' ▸ hb ⟨l', hnd', hlast'.trans hl, hr', rfl⟩
        · obtain ⟨l', hnd', hlast', hdp', hle'⟩ := exists_nodup_decProper hW i l hdp
          have hr' : Realized (ijkSeq n) i l' :=
            realized_ijkSeq_of_pattern hnd' (Or.inr ⟨hlast'.symm ▸ hlt, hdp'⟩)
          have hge' : runSeq W (distinctTriples (ijkSeq n)) i j ≤ walkWeight W i l' := by
            rw [runSeq_distinctTriples hW (ijkSeq n)]
            have := runSeq_le_walkWeight_of_realized hW hr'
            rwa [hlast', hl] at this
          have heq' : walkWeight W i l' = runSeq W (distinctTriples (ijkSeq n)) i j :=
            le_antisymm (hle'.trans_eq hw) hge'
          exact heq' ▸ hb ⟨l', hnd', hlast'.trans hl, hr', rfl⟩

/-- **Corollary 3.2 (diagonal case, `cor:main`)**: under `NoNegCycle W`, `ijkMatrix W i i = 1`
(weight `0`). -/
theorem ijkMatrix_diag {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) (i : Fin n) :
    ijkMatrix W i i = 1 :=
  runSeq_diag_eq_one hW (ijkSeq n) i

/-- **Corollary 3.2 (`i < j` case, `cor:main`)**: under `NoNegCycle W`, for `i < j`,
`ijkMatrix W i j` is the greatest lower bound of weights of all walks (and all simple paths)
from `i` to `j` satisfying `IsProperIncPath`. -/
theorem ijkMatrix_isGLB_properInc {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) {i j : Fin n} (hij : i < j) :
    IsGLB {x | ∃ l : List (Fin n), l.getLastD i = j ∧ IsProperIncPath i l ∧
      walkWeight W i l = x} (ijkMatrix W i j) := by
  have hreal := ijkMatrix_isGLB_realized hW i j
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨l, hl, hpi, rfl⟩
    obtain ⟨l', hnd', hlast', hpi', hle'⟩ := exists_nodup_properInc hW i l hpi
    have hr' : Realized (ijkSeq n) i l' :=
      realized_ijkSeq_of_pattern hnd' (Or.inl ⟨by rw [hlast', hl]; exact hij, hpi'⟩)
    exact (hreal.1 ⟨l', hnd', hlast'.trans hl, hr', rfl⟩).trans hle'
  · refine hreal.2 fun x hx => ?_
    rcases hx with ⟨l, hnd, hl, hr, rfl⟩
    have hl_ne : l ≠ [] := by
      rintro rfl
      rw [List.getLastD_nil] at hl
      exact ne_of_lt hij hl
    have hpat := (realized_ijkSeq_iff hl_ne hnd).mp hr
    rcases hpat with ⟨_, hpi⟩ | ⟨hlt, _⟩
    · exact hb ⟨l, hl, hpi, rfl⟩
    · rw [hl] at hlt
      exact absurd hlt (not_lt.mpr hij.le)

/-- **Corollary 3.2 (`j < i` case, repaired `cor:main`)**: under `NoNegCycle W`, for `j < i`,
`ijkMatrix W i j` is the greatest lower bound of weights of all walks from `i` to `j` satisfying
`IsDecProperPath` (with `p_x ≥ p_k`, matching Theorem 3.1 rather than the literal `p_x ≥ p_0`
typo at `main.tex:567`). -/
theorem ijkMatrix_isGLB_decProper {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) {i j : Fin n} (hji : j < i) :
    IsGLB {x | ∃ l : List (Fin n), l.getLastD i = j ∧ IsDecProperPath i l ∧
      walkWeight W i l = x} (ijkMatrix W i j) := by
  have hreal := ijkMatrix_isGLB_realized hW i j
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨l, hl, hdp, rfl⟩
    obtain ⟨l', hnd', hlast', hdp', hle'⟩ := exists_nodup_decProper hW i l hdp
    have hr' : Realized (ijkSeq n) i l' :=
      realized_ijkSeq_of_pattern hnd' (Or.inr ⟨by rw [hlast', hl]; exact hji, hdp'⟩)
    exact (hreal.1 ⟨l', hnd', hlast'.trans hl, hr', rfl⟩).trans hle'
  · refine hreal.2 fun x hx => ?_
    rcases hx with ⟨l, hnd, hl, hr, rfl⟩
    have hl_ne : l ≠ [] := by
      rintro rfl
      rw [List.getLastD_nil] at hl
      exact ne_of_gt hji hl
    have hpat := (realized_ijkSeq_iff hl_ne hnd).mp hr
    rcases hpat with ⟨hlt, _⟩ | ⟨_, hdp⟩
    · rw [hl] at hlt
      exact absurd hlt (not_lt.mpr hji.le)
    · exact hb ⟨l, hl, hdp, rfl⟩

/-! ### Observation 4.1 (`obs:reverse`) and transpose symmetry -/

/-- **Observation 4.1** (`obs:reverse`): a simple path `p₀ :: l` is realized by `T_{ijk}(n)` if
and only if its reversal `rev(p₀ :: l)` is realized by `T_{ijk}(n)`. -/
theorem realized_ijkSeq_reverse_iff {n : ℕ} {p₀ : Fin n} {l : List (Fin n)}
    (hnd : (p₀ :: l).Nodup) :
    Realized (ijkSeq n) (revStart p₀ l) (revTail p₀ l) ↔ Realized (ijkSeq n) p₀ l := by
  by_cases hl : l = []
  · subst hl
    rw [revStart_eq_getLastD, List.getLastD_nil, revTail_nil]
  · have hrev_ne : revTail p₀ l ≠ [] := revTail_ne_nil_iff.mpr hl
    have hrev_nd : (revStart p₀ l :: revTail p₀ l).Nodup := (rev_nodup_iff p₀ l).mpr hnd
    rw [realized_ijkSeq_iff hrev_ne hrev_nd, realized_ijkSeq_iff hl hnd, isIjkPattern_rev_iff]

/-- Transpose symmetry of `ijkMatrix`: under `NoNegCycle W`, running Algorithm 2 on `Wᵀ` yields
`(ijkMatrix W)ᵀ` (`main.tex:629`). -/
theorem ijkMatrix_transpose {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) :
    ijkMatrix W.transpose = (ijkMatrix W).transpose := by
  ext i j
  rw [Matrix.transpose_apply]
  have h1 := ijkMatrix_isGLB_realized (noNegCycle_transpose hW) i j
  have h2 := ijkMatrix_isGLB_realized hW j i
  have hset :
      {x | ∃ l : List (Fin n), (i :: l).Nodup ∧ l.getLastD i = j ∧
        Realized (ijkSeq n) i l ∧ walkWeight W.transpose i l = x} =
      {x | ∃ l : List (Fin n), (j :: l).Nodup ∧ l.getLastD j = i ∧
        Realized (ijkSeq n) j l ∧ walkWeight W j l = x} := by
    ext x
    constructor
    · rintro ⟨l, hnd, hl, hr, rfl⟩
      have hs : revStart i l = j := hl
      refine ⟨revTail i l, ?_, ?_, ?_, ?_⟩
      · have := (rev_nodup_iff i l).mpr hnd
        rwa [hs] at this
      · have := revTail_getLastD i l
        rwa [hs] at this
      · have := (realized_ijkSeq_reverse_iff hnd).mpr hr
        rwa [hs] at this
      · have hw := walkWeight_transpose_rev W.transpose i l
        rw [Matrix.transpose_transpose, hs] at hw
        exact hw
    · rintro ⟨l, hnd, hl, hr, rfl⟩
      have hs : revStart j l = i := hl
      refine ⟨revTail j l, ?_, ?_, ?_, ?_⟩
      · have := (rev_nodup_iff j l).mpr hnd
        rwa [hs] at this
      · have := revTail_getLastD j l
        rwa [hs] at this
      · have := (realized_ijkSeq_reverse_iff hnd).mpr hr
        rwa [hs] at this
      · have hw := walkWeight_transpose_rev W j l
        rwa [hs] at hw
  rw [hset] at h1
  exact h1.unique h2

/-! ### Section 1 4×4 separating example and Corollary 3.2 counterexample -/

/-- The 4×4 weighted graph from Section 1 (`main.tex:429-447`), 0-indexed: edges `1 → 3`, `2 → 0`,
`3 → 2` of weight `1`. -/
@[expose] def introExampleMatrix : Matrix (Fin 4) (Fin 4) (MinTropical (WithTop ℤ)) :=
  Matrix.of fun i j =>
    if (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 2) then trop (1 : WithTop ℤ) else 0

/-- Every edge of `introExampleMatrix` has weight `≥ 1` (i.e. nonnegative), so it has no negative
cycles. -/
theorem noNegCycle_introExampleMatrix : NoNegCycle introExampleMatrix := by
  have hge : ∀ a b : Fin 4, (1 : MinTropical (WithTop ℤ)) ≤ introExampleMatrix a b := by
    intro a b
    unfold introExampleMatrix
    simp only [Matrix.of_apply]
    split_ifs
    · change (trop (0 : WithTop ℤ)) ≤ trop (1 : WithTop ℤ)
      rw [← untrop_le_iff]
      decide
    · exact le_zero 1
  have hall : ∀ (i : Fin 4) (l : List (Fin 4)), 1 ≤ walkWeight introExampleMatrix i l := by
    intro i l
    induction l generalizing i with
    | nil => exact le_rfl
    | cons v t ih =>
      rw [walkWeight_cons]
      exact one_le_mul (hge i v) (ih v)
  exact fun i l _ => hall i l

/-- On `introExampleMatrix`, Algorithm 1 (KIJ) computes distance `3` from vertex `1` to `0`
(`M₁[2, 1] = 3` in 1-based indexing). -/
theorem kijMatrix_introExample_1_0 :
    kijMatrix introExampleMatrix 1 0 = trop (3 : WithTop ℤ) := by
  decide

/-- On `introExampleMatrix`, Algorithm 2 (IJK) computes `∞` (`0`) from vertex `1` to `0`
(`M₂[2, 1] = ∞` in 1-based indexing). -/
theorem ijkMatrix_introExample_1_0 :
    ijkMatrix introExampleMatrix 1 0 = 0 := by
  decide

/-- Algorithm 2 disagrees with Floyd–Warshall on `introExampleMatrix` (`main.tex:427-447`). -/
theorem ijkMatrix_introExample_ne_kijMatrix :
    ijkMatrix introExampleMatrix ≠ kijMatrix introExampleMatrix := by
  intro heq
  have h := congrFun (congrFun heq 1) 0
  rw [ijkMatrix_introExample_1_0, kijMatrix_introExample_1_0] at h
  exact absurd h (by decide)

/-- 4-vertex decreasing chain `3 → 2 → 1 → 0` (edge weights `1`) witnessing the typo `p_x ≥ p_0`
in Corollary 3.2 (`main.tex:567`). -/
@[expose] def corMainCounterexampleMatrix : Matrix (Fin 4) (Fin 4) (MinTropical (WithTop ℤ)) :=
  Matrix.of fun i j =>
    if (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then trop (1 : WithTop ℤ) else 0

theorem noNegCycle_corMainCounterexampleMatrix : NoNegCycle corMainCounterexampleMatrix := by
  have hge : ∀ a b : Fin 4, (1 : MinTropical (WithTop ℤ)) ≤ corMainCounterexampleMatrix a b := by
    intro a b
    unfold corMainCounterexampleMatrix
    simp only [Matrix.of_apply]
    split_ifs
    · change (trop (0 : WithTop ℤ)) ≤ trop (1 : WithTop ℤ)
      rw [← untrop_le_iff]
      decide
    · exact le_zero 1
  have hall : ∀ (i : Fin 4) (l : List (Fin 4)), 1 ≤ walkWeight corMainCounterexampleMatrix i l := by
    intro i l
    induction l generalizing i with
    | nil => exact le_rfl
    | cons v t ih =>
      rw [walkWeight_cons]
      exact one_le_mul (hge i v) (ih v)
  exact fun i l _ => hall i l

/-- Every finite-weight walk from `3` to `0` in `corMainCounterexampleMatrix` is `[2, 1, 0]`. -/
private theorem corMainCounterexample_walk_unique {l : List (Fin 4)}
    (hl : l.getLastD 3 = 0) (hne0 : walkWeight corMainCounterexampleMatrix 3 l ≠ 0) :
    l = [2, 1, 0] := by
  have hedge : ∀ u v : Fin 4, corMainCounterexampleMatrix u v ≠ 0 →
      (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
    intro u v huv
    unfold corMainCounterexampleMatrix at huv
    simp only [Matrix.of_apply] at huv
    split_ifs at huv with hc
    · exact hc
    · exact absurd rfl huv
  cases l with
  | nil => simp at hl
  | cons v₁ r₁ =>
    rw [walkWeight_cons] at hne0
    have he1 := hedge 3 v₁ (fun h => hne0 (by rw [h, zero_mul]))
    have hv1 : v₁ = 2 := by rcases he1 with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | rfl | cases h
    subst hv1
    cases r₁ with
    | nil => simp at hl
    | cons v₂ r₂ =>
      rw [walkWeight_cons] at hne0
      have he2 := hedge 2 v₂ (fun h => hne0 (by rw [h, zero_mul, mul_zero]))
      have hv2 : v₂ = 1 := by rcases he2 with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;> first | rfl | cases h
      subst hv2
      cases r₂ with
      | nil => simp at hl
      | cons v₃ r₃ =>
        rw [walkWeight_cons] at hne0
        have he3 := hedge 1 v₃ (fun h => hne0 (by rw [h, zero_mul, mul_zero, mul_zero]))
        have hv3 : v₃ = 0 := by
          rcases he3 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> first | rfl | cases h
        subst hv3
        cases r₃ with
        | nil => rfl
        | cons v₄ r₄ =>
          rw [walkWeight_cons] at hne0
          have he4 := hedge 0 v₄ (fun h => hne0 (by rw [h, zero_mul, mul_zero, mul_zero, mul_zero]))
          rcases he4 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

/-- **Counterexample to the literal `p_x ≥ p_0` clause in Corollary 3.2 (`main.tex:567`)**:
on the 4-vertex DAG `3 → 2 → 1 → 0`, `NoNegCycle` holds and `ijkMatrix W 3 0 = 3`, yet NO walk
from `3` to `0` of finite weight satisfies the literal condition `p_x ≥ p_0 = 3` (since decreasing
from `3` with `p_x ≥ 3` forces `x = 0`, requiring the entire path `3 → 2 → 1 → 0` to be proper,
which fails at adjacent interior vertices `2 > 0` and `1 > 0`). -/
theorem cor_main_literal_counterexample :
    NoNegCycle corMainCounterexampleMatrix ∧
    ijkMatrix corMainCounterexampleMatrix 3 0 = trop (3 : WithTop ℤ) ∧
    ∀ l : List (Fin 4), l.getLastD 3 = 0 →
      (∃ l₁ l₂ : List (Fin 4), l = l₁ ++ l₂ ∧ IsDecreasingPath 3 l₁ ∧
        IsProperPath (l₁.getLastD 3) l₂ ∧ (3 : Fin 4) ≤ l₁.getLastD 3) →
      walkWeight corMainCounterexampleMatrix 3 l = 0 := by
  have hwt : walkWeight corMainCounterexampleMatrix 3 [2, 1, 0] = trop (3 : WithTop ℤ) := by
    decide
  have hval : ijkMatrix corMainCounterexampleMatrix 3 0 = trop (3 : WithTop ℤ) := by
    have hglb := ijkMatrix_isGLB_decProper noNegCycle_corMainCounterexampleMatrix
      (show (0 : Fin 4) < 3 by decide)
    apply le_antisymm
    · rw [← hwt]
      refine hglb.1 ⟨[2, 1, 0], rfl, ?_, rfl⟩
      refine ⟨[2, 1, 0], [], by simp, ?_, isProperPath_nil 0, le_rfl⟩
      rw [isDecreasingPath_cons, isDecreasingPath_cons, isDecreasingPath_cons]
      exact ⟨by decide, by decide, by decide, isDecreasingPath_nil 0⟩
    · refine hglb.2 ?_
      rintro _ ⟨l, hl, _, rfl⟩
      by_cases h0 : walkWeight corMainCounterexampleMatrix 3 l = 0
      · exact h0 ▸ le_zero _
      · rw [corMainCounterexample_walk_unique hl h0, hwt]
  refine ⟨noNegCycle_corMainCounterexampleMatrix, hval, ?_⟩
  rintro l hl ⟨l₁, l₂, rfl, hdec, hprop, hge3⟩
  have hl₁_nil : l₁ = [] := by
    cases l₁ with
    | nil => rfl
    | cons a t =>
      rw [isDecreasingPath_cons] at hdec
      have hle : (a :: t).getLastD 3 ≤ a := by
        rw [List.getLastD_cons]
        exact IsDecreasingPath.last_le hdec.2
      have hlt : (a :: t).getLastD 3 < (3 : Fin 4) := lt_of_le_of_lt hle hdec.1
      exact absurd hge3 (not_le_of_gt hlt)
  subst hl₁_nil
  simp only [List.nil_append, List.getLastD_nil] at hl hprop ⊢
  by_contra hne0
  have hl₂_eq := corMainCounterexample_walk_unique hl hne0
  subst hl₂_eq
  rw [isProperPath_iff] at hprop
  have hbad : ¬((0 : Fin 4) < 2 ∧ (0 : Fin 4) < 1) := by
    simpa [noAdjBoth_cons_cons] using hprop.1
  exact hbad ⟨by decide, by decide⟩

end Papers.arxiv_2404_08173
