module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Friedetzky, David C. Kutner, George B.
   Mertzios, Iain A. Stewart, Amitabh Trehan, "Payment Scheduling in the Interval Debt Model",
   arXiv:2403.02198, https://arxiv.org/abs/2403.02198, DOI:
   https://doi.org/10.1016/j.tcs.2024.115028. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2403_02198.ThreePartitionSound

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong NP-Hardness of Unary 3-Partition

Completes the polynomial-time reduction `ThreeDM ≤_p ThreePartition` under unary encoding
(`encThreePartUnary`), establishing `threePartitionUnary_npHard` for Theorem 6(b).
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime

private lemma threeDMToThreePart_complete {I : ThreeDMInstance} (hI : I.IsValid)
    (hmem : I ∈ ThreeDM) : threeDMToThreePart I ∈ ThreePartition := by
  set q := I.numElts
  set K := I.triples.length
  set P := threeDMToThreePart I
  have hKpos : 1 ≤ K := by
    have h0 := (hI.2.2 0 hI.1).1
    have hle := List.length_filter_le (fun t : ℕ × ℕ × ℕ => decide (t.1 = 0)) I.triples
    omega
  obtain ⟨hPlen, hPbounds⟩ := threeDMToThreePart_len_and_bounds hI
  rcases hmem with ⟨_, S, hW, hX, hY⟩
  refine ⟨4 * K, by omega, by rw [hPlen]; omega, hPbounds, ?_⟩
  -- Build the exact `4K` triples (as a list `bins` of `4K` triples of ℕ) whose flattened
  -- multiset is a `List.Perm` of `P.items`!
  let mkBin (r : Fin K) : List (ℕ × ℕ × ℕ) :=
    let t := I.triples[r]
    let b : ℕ := if r ∈ S then 1 else 0
    let c : ℕ := 1 - b
    [ (pack3Part q K 342 (2 * K * K) (2 * K) (q + t.1) (2 - b),
       pack3Part q K 312 (2 * K * K - r.1 * r.1) (2 * K - r.1) (q - t.1) 2,
       pack3Part q K 315 (2 * K * K + r.1 * r.1) (2 * K + r.1) q (2 + b)),
      (pack3Part q K 308 (2 * K * K) (2 * K) (q + t.2.1) (2 - b),
       pack3Part q K 343 (2 * K * K - r.1 * r.1) (2 * K - r.1) (q - t.2.1) 2,
       pack3Part q K 318 (2 * K * K + r.1 * r.1) (2 * K + r.1) q (2 + b)),
      (pack3Part q K 330 (2 * K * K) (2 * K) (q + t.2.2) (2 + 2 * b),
       pack3Part q K 303 (2 * K * K + 2 * r.1 * r.1) (2 * K + 2 * r.1) (q - t.2.2) 2,
       pack3Part q K 336 (2 * K * K - 2 * r.1 * r.1) (2 * K - 2 * r.1) q (2 - 2 * b)),
      (pack3Part q K 315 (2 * K * K + r.1 * r.1) (2 * K + r.1) q (2 + c),
       pack3Part q K 318 (2 * K * K + r.1 * r.1) (2 * K + r.1) q (2 + c),
       pack3Part q K 336 (2 * K * K - 2 * r.1 * r.1) (2 * K - 2 * r.1) q (2 - 2 * c)) ]
  let bins : List (ℕ × ℕ × ℕ) := (List.finRange K).flatMap mkBin
  have hbins_len : bins.length = 4 * K := by
    have hflat : ∀ l : List (Fin K), (l.flatMap mkBin).length = 4 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
        have h4 : (mkBin a).length = 4 := rfl
        simp only [List.flatMap_cons, List.length_append, List.length_cons, h4, ih]
        omega
    simp [bins, hflat]
  have hbins_sum : ∀ b ∈ bins, b.1 + b.2.1 + b.2.2 = P.target := by
    intro b hb
    simp only [bins, List.mem_flatMap, List.mem_finRange, true_and] at hb
    rcases hb with ⟨r, hr⟩
    have htr := hI.2.1 _ (List.getElem_mem r.2)
    have hq1 : 1 ≤ q := hI.1
    have hrK : r.1 < K := r.2
    have htr1 : I.triples[r].1 < q := htr.1
    have htr2 : I.triples[r].2.1 < q := htr.2.1
    have htr3 : I.triples[r].2.2 < q := htr.2.2
    set KK := K * K
    set rr := r.1 * r.1
    have hrr : rr ≤ KK := Nat.mul_le_mul hrK.le hrK.le
    have h2K : 2 * K * K = 2 * KK := by ring
    have h6K : 6 * K * K = 6 * KK := by ring
    have h2r : 2 * r.1 * r.1 = 2 * rr := by ring
    have h16K : 16 * K * K = 16 * KK := by ring
    simp only [mkBin, List.mem_cons, List.not_mem_nil, or_false] at hr
    change b.1 + b.2.1 + b.2.2 = pack3Part q K 969 (6 * K * K) (6 * K) (3 * q) 6
    rcases hr with rfl | rfl | rfl | rfl
    · by_cases hrS : r ∈ S <;> simp only [hrS, ↓reduceIte] <;>
      exact (pack3Part_add3_eq_iff (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by rw [h2K, h16K]; omega) (by rw [h6K, h16K]; omega)).mpr
        ⟨by omega, by rw [h2K, h6K]; omega, by omega, by omega, by omega⟩
    · by_cases hrS : r ∈ S <;> simp only [hrS, ↓reduceIte] <;>
      exact (pack3Part_add3_eq_iff (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by rw [h2K, h16K]; omega) (by rw [h6K, h16K]; omega)).mpr
        ⟨by omega, by rw [h2K, h6K]; omega, by omega, by omega, by omega⟩
    · by_cases hrS : r ∈ S <;> simp only [hrS, ↓reduceIte] <;>
      exact (pack3Part_add3_eq_iff (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by rw [h2K, h2r, h16K]; omega) (by rw [h6K, h16K]; omega)).mpr
        ⟨by omega, by rw [h2K, h2r, h6K]; omega, by omega, by omega, by omega⟩
    · by_cases hrS : r ∈ S <;> simp only [hrS, ↓reduceIte] <;>
      exact (pack3Part_add3_eq_iff (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by rw [h2K, h2r, h16K]; omega) (by rw [h6K, h16K]; omega)).mpr
        ⟨by omega, by rw [h2K, h2r, h6K]; omega, by omega, by omega, by omega⟩
  let flatBins : List ℕ := bins.flatMap fun b => [b.1, b.2.1, b.2.2]
  have hperm : flatBins.Perm P.items := by
    rw [List.perm_iff_count]
    intro x
    have hcnt_fmap : ∀ {α : Type} (l : List α) (f : α → List ℕ),
        (l.flatMap f).count x = (l.map fun a => (f a).count x).sum := by
      intro α l f; induction l with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, List.count_append, ih]
    have hflat_eq : flatBins.count x =
        ∑ r : Fin K,
          (([pack3Part q K 342 (2 * K * K) (2 * K) (q +
            I.triples[r].1) (2 - if r ∈ S then 1 else 0),
             pack3Part q K 308 (2 * K * K) (2 * K) (q +
               I.triples[r].2.1) (2 - if r ∈ S then 1 else 0),
             pack3Part q K 330 (2 * K * K) (2 * K) (q + I.triples[r].2.2) (2 +
               2 * if r ∈ S then 1 else 0)] : List ℕ).count x +
           ([pack3Part q K 312 (2 * K * K - r.1 * r.1) (2 * K - r.1) (q - I.triples[r].1) 2,
             pack3Part q K 343 (2 * K * K - r.1 * r.1) (2 * K - r.1) (q - I.triples[r].2.1) 2,
             pack3Part q K 303 (2 * K * K + 2 * r.1 * r.1) (2 * K +
               2 * r.1) (q - I.triples[r].2.2) 2,
             pack3Part q K 315 (2 * K * K + r.1 * r.1) (2 * K + r.1) q 2,
             pack3Part q K 315 (2 * K * K + r.1 * r.1) (2 * K + r.1) q 3,
             pack3Part q K 318 (2 * K * K + r.1 * r.1) (2 * K + r.1) q 2,
             pack3Part q K 318 (2 * K * K + r.1 * r.1) (2 * K + r.1) q 3,
             pack3Part q K 336 (2 * K * K - 2 * r.1 * r.1) (2 * K - 2 * r.1) q 2,
             pack3Part q K 336 (2 * K * K - 2 * r.1 * r.1) (2 * K -
               2 * r.1) q 0] : List ℕ).count x) := by
      dsimp only [flatBins, bins]
      rw [List.flatMap_assoc, hcnt_fmap (List.finRange K)]
      have hsum_fin : ∀ f : Fin K → ℕ,
          ((List.finRange K).map f).sum = ∑ r : Fin K, f r := by
        intro f; rw [Fin.sum_univ_def]
      rw [hsum_fin]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hrS : r ∈ S
      · simp only [mkBin, hrS, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.cons_append, List.nil_append, List.count_cons, List.count_nil,
          show 2 - 2 * (1 - 1) = 2 by decide, show 2 + (1 - 1) = 2 by decide,
          show 2 - 2 * 1 = 0 by decide, show 2 + 1 = 3 by decide]; omega
      · simp only [mkBin, hrS, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.cons_append, List.nil_append, List.count_cons, List.count_nil,
          show 2 - 2 * (1 - 0) = 0 by decide, show 2 + (1 - 0) = 3 by decide,
          show 2 - 2 * 0 = 2 by decide, show 2 + 0 = 2 by decide]; omega
    rw [hflat_eq, Finset.sum_add_distrib]
    simp only [P, threeDMToThreePart_eq, List.count_append]
    rw [hcnt_fmap (List.range I.numElts), hcnt_fmap (List.range I.triples.length)]
    congr 1
    · -- Sum of E-item counts over `r : Fin K` equals sum over `i < q`!
      have hsum_range : ∀ (n : ℕ) (g : ℕ → ℕ),
          ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
        intro n g; induction n with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, ih, Finset.sum_range_succ]
      rw [hsum_range I.numElts]
      have hpart : ∀ (f : Fin K → ℕ) (g0 g1 : ℕ → ℕ),
          (∀ r : Fin K, f r < q) →
          (∀ i < q, (S.filter fun r => f r = i).card = 1) →
          (∀ i < q, (I.triples.filter fun t => decide (t.1 = i)).length ≥ 1) →
          (∑ r : Fin K, if r ∈ S then g1 (f r) else g0 (f r)) =
          ∑ i ∈ Finset.range q, (g1 i + ((Finset.univ.filter fun r : Fin K => f r =
            i).card - 1) * g0 i) := by
        intro f g0 g1 hflt hS1 _
        have hfiber : (∑ r : Fin K, if r ∈ S then g1 (f r) else g0 (f r)) =
            ∑ i ∈ Finset.range q, ∑ r ∈ Finset.univ.filter (fun r : Fin K => f r = i),
              if r ∈ S then g1 i else g0 i := by
          have hinner : ∀ i ∈ Finset.range q,
              (∑ r ∈ Finset.univ.filter (fun r : Fin K => f r = i),
                if r ∈ S then g1 i else g0 i) =
              ∑ r ∈ Finset.univ.filter (fun r : Fin K => f r = i),
                if r ∈ S then g1 (f r) else g0 (f r) := fun i _ =>
            Finset.sum_congr rfl fun r hr => by
              have hfr : f r = i := (Finset.mem_filter.mp hr).2
              rw [hfr]
          rw [Finset.sum_congr rfl hinner, ← Finset.sum_biUnion]
          · apply Finset.sum_congr
            · ext r; simp [hflt r]
            · intro r _; rfl
          · intro a _ b _ hab
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro r h1 h2
            simp only [Finset.mem_filter] at h1 h2; exact hab (h1.2.symm.trans h2.2)
        rw [hfiber]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        have hsub1 : (Finset.univ.filter fun r : Fin K => f r = i).filter (· ∈ S) =
            S.filter (fun r => f r = i) := by ext r; simp [and_comm]
        have hsub2 : (Finset.univ.filter fun r : Fin K => f r = i).filter (· ∉ S) =
            (Finset.univ.filter fun r : Fin K => f r = i) \ (S.filter fun r => f r = i) := by
          ext r; simp; tauto
        have hss : S.filter (fun r => f r = i) ⊆
            Finset.univ.filter (fun r : Fin K => f r = i) := by
          intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2
        rw [hsub1, hsub2, Finset.card_sdiff_of_subset hss, hS1 i hi', one_mul]
      have hcard_filter : ∀ (proj : ℕ × ℕ × ℕ → ℕ) (i : ℕ),
          (Finset.univ.filter fun r : Fin K => proj I.triples[r] = i).card =
          (I.triples.filter fun t => decide (proj t = i)).length := by
        intro proj i
        have hnd : ((List.finRange K).filter fun r => decide (proj I.triples[r] = i)).Nodup :=
          List.Nodup.filter _ (List.nodup_finRange K)
        have h1 : (Finset.univ.filter fun r : Fin K => proj I.triples[r] = i).card =
            ((List.finRange K).filter fun r => decide (proj I.triples[r] = i)).length := by
          rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext r; simp
        rw [h1]
        have hmap : (List.finRange K).map (fun r => I.triples[r]) = I.triples :=
          List.map_getElem_finRange I.triples
        conv_rhs => rw [← hmap, List.filter_map, List.length_map]
        rfl
      have hLHS_split :
          (∑ r : Fin K, ([pack3Part q K 342 (2 * K * K) (2 * K) (q +
            I.triples[r].1) (2 - if r ∈ S then 1 else 0),
             pack3Part q K 308 (2 * K * K) (2 * K) (q +
               I.triples[r].2.1) (2 - if r ∈ S then 1 else 0),
             pack3Part q K 330 (2 * K * K) (2 * K) (q + I.triples[r].2.2) (2 +
               2 * if r ∈ S then 1 else 0)] : List ℕ).count x) =
          (∑ r : Fin K, if r ∈ S then (if pack3Part q K 342 (2 * K * K) (2 * K) (q +
            I.triples[r].1) 1 = x then 1 else 0)
            else (if pack3Part q K 342 (2 * K * K) (2 * K) (q + I.triples[r].1) 2 =
              x then 1 else 0)) +
          (∑ r : Fin K, if r ∈ S then (if pack3Part q K 308 (2 * K * K) (2 * K) (q +
            I.triples[r].2.1) 1 = x then 1 else 0)
            else (if pack3Part q K 308 (2 * K * K) (2 * K) (q + I.triples[r].2.1) 2 =
              x then 1 else 0)) +
          (∑ r : Fin K, if r ∈ S then (if pack3Part q K 330 (2 * K * K) (2 * K) (q +
            I.triples[r].2.2) 4 = x then 1 else 0)
            else (if pack3Part q K 330 (2 * K * K) (2 * K) (q + I.triples[r].2.2) 2 =
              x then 1 else 0)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _
        by_cases hrS : r ∈ S <;> simp [hrS, List.count_cons, beq_iff_eq] <;> omega
      rw [hLHS_split]
      rw [hpart (fun r => I.triples[r].1)
            (fun i => if pack3Part q K 342 (2 * K * K) (2 * K) (q + i) 2 = x then 1 else 0)
            (fun i => if pack3Part q K 342 (2 * K * K) (2 * K) (q + i) 1 = x then 1 else 0)
            (fun r => (hI.2.1 _ (List.getElem_mem r.2)).1) hW (fun i hi => (hI.2.2 i hi).1),
          hpart (fun r => I.triples[r].2.1)
            (fun i => if pack3Part q K 308 (2 * K * K) (2 * K) (q + i) 2 = x then 1 else 0)
            (fun i => if pack3Part q K 308 (2 * K * K) (2 * K) (q + i) 1 = x then 1 else 0)
            (fun r => (hI.2.1 _ (List.getElem_mem r.2)).2.1) hX (fun i hi => (hI.2.2 i hi).1),
          hpart (fun r => I.triples[r].2.2)
            (fun i => if pack3Part q K 330 (2 * K * K) (2 * K) (q + i) 2 = x then 1 else 0)
            (fun i => if pack3Part q K 330 (2 * K * K) (2 * K) (q + i) 4 = x then 1 else 0)
            (fun r => (hI.2.1 _ (List.getElem_mem r.2)).2.2) hY (fun i hi => (hI.2.2 i hi).1)]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hcard_filter Prod.fst i, hcard_filter (fun t => t.2.1) i, hcard_filter (fun t => t.2.2) i]
      simp only [List.count_append, List.count_cons, List.count_replicate, beq_iff_eq]
      split_ifs <;> omega
    · -- Sum of O + SW counts over `r : Fin K` matches `tripleItems` directly!
      have hsum_range : ∀ (n : ℕ) (g : ℕ →
        ℕ), ((List.range n).map g).sum = ∑ r ∈ Finset.range n, g r := by
        intro n g; induction n with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, ih, Finset.sum_range_succ]
      rw [hsum_range I.triples.length, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro r _
      rw [List.getD_eq_getElem _ _ r.2]; rfl
  -- Convert `flatBins.Perm P.items` into `assign : Fin P.items.length → Fin (4 * K)`!
  have hflat_len : flatBins.length = P.items.length := hperm.length_eq
  have hfl : ∀ l : List (ℕ × ℕ × ℕ),
      (l.flatMap fun t => [t.1, t.2.1, t.2.2]).length = 3 * l.length := by
    intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
  have hflat_len3 : flatBins.length = 3 * bins.length := hfl bins
  have hflat_get : ∀ (b : Fin (4 * K)) (j : Fin 3),
      flatBins[3 * b.1 + j.1]'(by omega) =
        match j.1 with
        | 0 => (bins[b.1]'(by omega)).1
        | 1 => (bins[b.1]'(by omega)).2.1
        | _ => (bins[b.1]'(by omega)).2.2 := by
    suffices ∀ (l : List (ℕ × ℕ × ℕ)) (b : ℕ) (hb : b < l.length) (j : Fin 3),
        (l.flatMap fun t => [t.1, t.2.1, t.2.2])[3 * b + j.1]'(by have := hfl l; omega) =
          match j.1 with | 0 => l[b].1 | 1 => l[b].2.1 | _ => l[b].2.2 from
      fun b j => this bins b.1 (by omega) j
    intro l
    induction l with
    | nil => intro b hb; simp at hb
    | cons a as ih =>
      intro b hb j
      cases b with
      | zero => fin_cases j <;> simp [List.flatMap_cons]
      | succ b' =>
        have hb' : b' < as.length := by simp at hb; omega
        have hstep : ((a :: as).flatMap fun t => [t.1, t.2.1, t.2.2])[3 * (b' + 1) + j.1]'(by
            have := hfl (a :: as); omega) =
            (as.flatMap fun t => [t.1, t.2.1, t.2.2])[3 * b' + j.1]'(by
            have := hfl as; omega) := by
          simp only [List.flatMap_cons, List.cons_append, List.nil_append]
          have : 3 * (b' + 1) + j.1 = (3 * b' + j.1) + 1 + 1 + 1 := by omega
          simp only [this, List.getElem_cons_succ]
        rw [hstep, ih b' hb' j]
        rfl
  have hex_equiv : ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ →
      ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₁[i] = l₂[σ i] := by
    intro l₁ l₂ hp
    induction hp with
    | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
    | @cons x l₁ l₂ _ ih =>
      obtain ⟨σ, hσ⟩ := ih
      refine ⟨(finSuccEquiv _).trans ((Equiv.optionCongr σ).trans (finSuccEquiv _).symm),
        fun i => ?_⟩
      cases i using Fin.cases with
      | zero => simp
      | succ j => simpa using hσ j
    | @swap x y l =>
      let e0 : Fin (y :: x :: l).length := ⟨0, by simp⟩
      let e1 : Fin (y :: x :: l).length := ⟨1, by simp⟩
      refine ⟨Equiv.swap e0 e1, fun i => ?_⟩
      cases i using Fin.cases with
      | zero =>
        change y = (x :: y :: l)[(Equiv.swap e0 e1 e0).1]
        rw [Equiv.swap_apply_left]; rfl
      | succ j =>
        cases j using Fin.cases with
        | zero =>
          change x = (x :: y :: l)[(Equiv.swap e0 e1 e1).1]
          rw [Equiv.swap_apply_right]; rfl
        | succ k =>
          have h0 : Fin.succ (Fin.succ k) ≠ e0 := by
            intro h; have := congrArg Fin.val h; simp [e0] at this
          have h1 : Fin.succ (Fin.succ k) ≠ e1 := by
            intro h; have := congrArg Fin.val h; simp [e1] at this
          have hsw : Equiv.swap e0 e1 (Fin.succ (Fin.succ k)) = Fin.succ (Fin.succ k) :=
            Equiv.swap_apply_of_ne_of_ne h0 h1
          simp only [hsw]; rfl
    | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
      obtain ⟨σ₁, h₁⟩ := ih₁; obtain ⟨σ₂, h₂⟩ := ih₂
      exact ⟨σ₁.trans σ₂, fun i => (h₁ i).trans (h₂ (σ₁ i))⟩
  obtain ⟨σ, hσ⟩ := hex_equiv hperm.symm
  refine ⟨fun i => ⟨(σ i).1 / 3, by have := (σ i).2; omega⟩, fun b => ?_⟩
  have hfilt : Finset.univ.filter (fun i : Fin P.items.length =>
      (⟨(σ i).1 / 3, by have := (σ i).2; omega⟩ : Fin (4 * K)) = b) =
      {σ.symm ⟨3 * b.1, by omega⟩, σ.symm ⟨3 * b.1 + 1, by omega⟩,
       σ.symm ⟨3 * b.1 + 2, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hdiv
      have hdiv' : (σ i).1 / 3 = b.1 := congrArg Fin.val hdiv
      have hrem : (σ i).1 = 3 * b.1 ∨ (σ i).1 = 3 * b.1 + 1 ∨
          (σ i).1 = 3 * b.1 + 2 := by omega
      rcases hrem with h | h | h
      · left; apply σ.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h
      · right; left; apply σ.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h
      · right; right; apply σ.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h
    · rintro (rfl | rfl | rfl) <;> apply Fin.ext <;> simp [Equiv.apply_symm_apply] <;> omega
  have h01 : σ.symm ⟨3 * b.1, by omega⟩ ≠ σ.symm ⟨3 * b.1 + 1, by omega⟩ := by
    intro h; have := σ.symm.injective h; simp [Fin.ext_iff] at this
  have h02 : σ.symm ⟨3 * b.1, by omega⟩ ≠ σ.symm ⟨3 * b.1 + 2, by omega⟩ := by
    intro h; have := σ.symm.injective h; simp [Fin.ext_iff] at this
  have h12 : σ.symm ⟨3 * b.1 + 1, by omega⟩ ≠ σ.symm ⟨3 * b.1 + 2, by omega⟩ := by
    intro h; have := σ.symm.injective h; simp [Fin.ext_iff] at this
  rw [hfilt]
  constructor
  · rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    have h0 : P.items[σ.symm ⟨3 * b.1, by omega⟩] = (bins[b.1]'(by omega)).1 := by
      rw [hσ]; simp only [Equiv.apply_symm_apply]; exact hflat_get b ⟨0, by omega⟩
    have h1 : P.items[σ.symm ⟨3 * b.1 + 1, by omega⟩] = (bins[b.1]'(by omega)).2.1 := by
      rw [hσ]; simp only [Equiv.apply_symm_apply]; exact hflat_get b ⟨1, by omega⟩
    have h2 : P.items[σ.symm ⟨3 * b.1 + 2, by omega⟩] = (bins[b.1]'(by omega)).2.2 := by
      rw [hσ]; simp only [Equiv.apply_symm_apply]; exact hflat_get b ⟨2, by omega⟩
    rw [h0, h1, h2, ← add_assoc]
    exact hbins_sum (bins[b.1]'(by omega)) (List.getElem_mem _)


theorem threeDMToThreePart_mem_iff {I : ThreeDMInstance} (hI : I.IsValid) :
    threeDMToThreePart I ∈ ThreePartition ↔ I ∈ ThreeDM :=
  ⟨threeDMToThreePart_sound hI, threeDMToThreePart_complete hI⟩

private lemma threeDMToThreePartTotal_mem_iff (I : ThreeDMInstance) :
    threeDMToThreePartTotal I ∈ ThreePartition ↔ I ∈ ThreeDM := by
  have hno : (⟨[4, 4, 5], 12⟩ : ThreePartitionInstance) ∉ ThreePartition := by
    rintro ⟨m, hm1, hlen, _, assign, hassign⟩
    have hm : m = 1 := by simp at hlen; omega
    subst hm
    have h := (hassign ⟨0, by omega⟩).2
    dsimp only at h
    have hall : Finset.univ.filter (fun i : Fin ([4, 4, 5] : List ℕ).length =>
        assign i = ⟨0, by omega⟩) = Finset.univ := by
      ext i; simp [Fin.eq_zero (assign i)]
    rw [hall] at h
    norm_num [Fin.sum_univ_three] at h
  by_cases hval : I.IsValid
  · have hcond :
        (decide (I.numElts = 0) ||
          !(I.triples.all fun t =>
            decide (t.1 < I.numElts ∧ t.2.1 < I.numElts ∧ t.2.2 < I.numElts)) ||
          !((List.range I.numElts).all fun i =>
            decide (1 ≤ (I.triples.filter fun t => decide (t.1 = i)).length ∧
              1 ≤ (I.triples.filter fun t => decide (t.2.1 = i)).length ∧
              1 ≤ (I.triples.filter fun t => decide (t.2.2 = i)).length))) = false := by
      rcases hval with ⟨h1, hlt, hocc⟩
      have b1 : decide (I.numElts = 0) = false := by simp; omega
      have b2 : (I.triples.all fun t =>
          decide (t.1 < I.numElts ∧ t.2.1 < I.numElts ∧ t.2.2 < I.numElts)) = true := by
        rw [List.all_eq_true]; intro t ht; exact decide_eq_true (hlt t ht)
      have b3 : ((List.range I.numElts).all fun i =>
          decide (1 ≤ (I.triples.filter fun t => decide (t.1 = i)).length ∧
            1 ≤ (I.triples.filter fun t => decide (t.2.1 = i)).length ∧
            1 ≤ (I.triples.filter fun t => decide (t.2.2 = i)).length)) = true := by
        rw [List.all_eq_true]; intro i hi; exact decide_eq_true (hocc i (List.mem_range.mp hi))
      rw [b1, b2, b3]
      rfl
    dsimp only [threeDMToThreePartTotal_eq]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact threeDMToThreePart_mem_iff hval
  · have hcond :
        (decide (I.numElts = 0) ||
          !(I.triples.all fun t =>
            decide (t.1 < I.numElts ∧ t.2.1 < I.numElts ∧ t.2.2 < I.numElts)) ||
          !((List.range I.numElts).all fun i =>
            decide (1 ≤ (I.triples.filter fun t => decide (t.1 = i)).length ∧
              1 ≤ (I.triples.filter fun t => decide (t.2.1 = i)).length ∧
              1 ≤ (I.triples.filter fun t => decide (t.2.2 = i)).length))) = true := by
      by_contra hne
      rw [Bool.not_eq_true] at hne
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
        List.all_eq_true, decide_eq_true_eq, List.mem_range] at hne
      exact hval ⟨by omega, hne.1.2, hne.2⟩
    dsimp only [threeDMToThreePartTotal_eq]
    rw [hcond]
    simp [hno, ThreeDM_eq, hval]


theorem computableInPolyTime_threeDMToThreePartTotal :
    ComputableInPolyTime threeDMToThreePartTotal encThreeDM encThreePartUnary := by
  have hcond : ComputableInPolyTime
      (fun I : ThreeDMInstance =>
        decide (I.numElts = 0) ||
        !(I.triples.all fun t =>
          decide (t.1 < I.numElts ∧ t.2.1 < I.numElts ∧ t.2.2 < I.numElts)) ||
        !((List.range I.numElts).all fun i =>
          decide (1 ≤ (I.triples.filter fun t => decide (t.1 = i)).length ∧
            1 ≤ (I.triples.filter fun t => decide (t.2.1 = i)).length ∧
            1 ≤ (I.triples.filter fun t => decide (t.2.2 = i)).length)))
      encThreeDM encBool := by
    have hb2 : ComputableInPolyTime
        (fun I : ThreeDMInstance => I.triples.all fun t =>
          decide (t.1 < I.numElts ∧ t.2.1 < I.numElts ∧ t.2.2 < I.numElts))
        encThreeDM encBool := by
      refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
      fun_prop
    have hb3 : ComputableInPolyTime
        (fun I : ThreeDMInstance => (List.range I.numElts).all fun i =>
          decide (1 ≤ (I.triples.filter fun t => decide (t.1 = i)).length ∧
            1 ≤ (I.triples.filter fun t => decide (t.2.1 = i)).length ∧
            1 ≤ (I.triples.filter fun t => decide (t.2.2 = i)).length))
        encThreeDM encBool := by
      refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
      have hf1 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ => p.1.triples.filter fun t => decide (t.1 = p.2))
          (encPair encThreeDM encUnary)
          (encList (encPair encUnary (encPair encUnary encUnary))) := by
        refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_; fun_prop
      have hf2 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ => p.1.triples.filter fun t => decide (t.2.1 = p.2))
          (encPair encThreeDM encUnary)
          (encList (encPair encUnary (encPair encUnary encUnary))) := by
        refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_; fun_prop
      have hf3 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ => p.1.triples.filter fun t => decide (t.2.2 = p.2))
          (encPair encThreeDM encUnary)
          (encList (encPair encUnary (encPair encUnary encUnary))) := by
        refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_; fun_prop
      fun_prop
    fun_prop
  have hmain : ComputableInPolyTime threeDMToThreePart encThreeDM encThreePartUnary := by
    have hpack : ∀ {α : Type} {encIn : α ↪ List Bool}
        {q K tag rsq rlin elem bit : α → ℕ},
        ComputableInPolyTime q encIn encUnary →
        ComputableInPolyTime K encIn encUnary →
        ComputableInPolyTime tag encIn encUnary →
        ComputableInPolyTime rsq encIn encUnary →
        ComputableInPolyTime rlin encIn encUnary →
        ComputableInPolyTime elem encIn encUnary →
        ComputableInPolyTime bit encIn encUnary →
        ComputableInPolyTime
          (fun a => pack3Part (q a) (K a) (tag a) (rsq a) (rlin a) (elem a) (bit a))
          encIn encUnary := by
      intro α encIn q K tag rsq rlin elem bit hq hK htag hrsq hrlin helem hbit
      dsimp only [pack3Part_eq]; fun_prop
    have helem : ComputableInPolyTime
        (fun I : ThreeDMInstance =>
          let q := I.numElts
          let K := I.triples.length
          (List.range q).flatMap fun i =>
            let nW := (I.triples.filter fun t => decide (t.1 = i)).length
            let nX := (I.triples.filter fun t => decide (t.2.1 = i)).length
            let nY := (I.triples.filter fun t => decide (t.2.2 = i)).length
            (pack3Part q K 342 (2 * K * K) (2 * K) (q + i) 1 ::
              List.replicate (nW - 1) (pack3Part q K 342 (2 * K * K) (2 * K) (q + i) 2)) ++
            (pack3Part q K 308 (2 * K * K) (2 * K) (q + i) 1 ::
              List.replicate (nX - 1) (pack3Part q K 308 (2 * K * K) (2 * K) (q + i) 2)) ++
            (pack3Part q K 330 (2 * K * K) (2 * K) (q + i) 4 ::
              List.replicate (nY - 1) (pack3Part q K 330 (2 * K * K) (2 * K) (q + i) 2)))
        encThreeDM (encList encUnary) := by
      refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
      have hf1 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ => p.1.triples.filter fun t => decide (t.1 = p.2))
          (encPair encThreeDM encUnary)
          (encList (encPair encUnary (encPair encUnary encUnary))) := by
        refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_; fun_prop
      have hf2 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ => p.1.triples.filter fun t => decide (t.2.1 = p.2))
          (encPair encThreeDM encUnary)
          (encList (encPair encUnary (encPair encUnary encUnary))) := by
        refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_; fun_prop
      have hf3 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ => p.1.triples.filter fun t => decide (t.2.2 = p.2))
          (encPair encThreeDM encUnary)
          (encList (encPair encUnary (encPair encUnary encUnary))) := by
        refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_; fun_prop
      have hq : ComputableInPolyTime (fun p : ThreeDMInstance × ℕ => p.1.numElts)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have hK : ComputableInPolyTime (fun p : ThreeDMInstance × ℕ => p.1.triples.length)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have h2K2 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ => 2 * p.1.triples.length * p.1.triples.length)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have h2K : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ => 2 * p.1.triples.length)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have hqi : ComputableInPolyTime (fun p : ThreeDMInstance × ℕ => p.1.numElts + p.2)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have hc : ∀ c : ℕ, ComputableInPolyTime (fun _ : ThreeDMInstance × ℕ => c)
          (encPair encThreeDM encUnary) encUnary := fun c => ComputableInPolyTime.const c
      have hp1 := hpack hq hK (hc 342) h2K2 h2K hqi (hc 1)
      have hp2 := hpack hq hK (hc 342) h2K2 h2K hqi (hc 2)
      have hp3 := hpack hq hK (hc 308) h2K2 h2K hqi (hc 1)
      have hp4 := hpack hq hK (hc 308) h2K2 h2K hqi (hc 2)
      have hp5 := hpack hq hK (hc 330) h2K2 h2K hqi (hc 4)
      have hp6 := hpack hq hK (hc 330) h2K2 h2K hqi (hc 2)
      fun_prop
    have htri : ComputableInPolyTime
        (fun I : ThreeDMInstance =>
          let q := I.numElts
          let K := I.triples.length
          (List.range K).flatMap fun r =>
            let t := I.triples.getD r (0, 0, 0)
            [ pack3Part q K 312 (2 * K * K - r * r) (2 * K - r) (q - t.1) 2,
              pack3Part q K 343 (2 * K * K - r * r) (2 * K - r) (q - t.2.1) 2,
              pack3Part q K 303 (2 * K * K + 2 * r * r) (2 * K + 2 * r) (q - t.2.2) 2,
              pack3Part q K 315 (2 * K * K + r * r) (2 * K + r) q 2,
              pack3Part q K 315 (2 * K * K + r * r) (2 * K + r) q 3,
              pack3Part q K 318 (2 * K * K + r * r) (2 * K + r) q 2,
              pack3Part q K 318 (2 * K * K + r * r) (2 * K + r) q 3,
              pack3Part q K 336 (2 * K * K - 2 * r * r) (2 * K - 2 * r) q 2,
              pack3Part q K 336 (2 * K * K - 2 * r * r) (2 * K - 2 * r) q 0 ])
        encThreeDM (encList encUnary) := by
      refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
      have hq : ComputableInPolyTime (fun p : ThreeDMInstance × ℕ => p.1.numElts)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have hK : ComputableInPolyTime (fun p : ThreeDMInstance × ℕ => p.1.triples.length)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have hm2 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ =>
            2 * p.1.triples.length * p.1.triples.length - p.2 * p.2)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have hm1 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ => 2 * p.1.triples.length - p.2)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have hp22 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ =>
            2 * p.1.triples.length * p.1.triples.length + 2 * p.2 * p.2)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have hp21 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ => 2 * p.1.triples.length + 2 * p.2)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have hp12 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ =>
            2 * p.1.triples.length * p.1.triples.length + p.2 * p.2)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have hp11 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ => 2 * p.1.triples.length + p.2)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have hm22 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ =>
            2 * p.1.triples.length * p.1.triples.length - 2 * p.2 * p.2)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have hm21 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ => 2 * p.1.triples.length - 2 * p.2)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have ht1 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ => p.1.numElts - (p.1.triples.getD p.2 (0, 0, 0)).1)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have ht2 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ => p.1.numElts - (p.1.triples.getD p.2 (0, 0, 0)).2.1)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have ht3 : ComputableInPolyTime
          (fun p : ThreeDMInstance × ℕ => p.1.numElts - (p.1.triples.getD p.2 (0, 0, 0)).2.2)
          (encPair encThreeDM encUnary) encUnary := by fun_prop
      have hc : ∀ c : ℕ, ComputableInPolyTime (fun _ : ThreeDMInstance × ℕ => c)
          (encPair encThreeDM encUnary) encUnary := fun c => ComputableInPolyTime.const c
      have hp1 := hpack hq hK (hc 312) hm2 hm1 ht1 (hc 2)
      have hp2 := hpack hq hK (hc 343) hm2 hm1 ht2 (hc 2)
      have hp3 := hpack hq hK (hc 303) hp22 hp21 ht3 (hc 2)
      have hp4 := hpack hq hK (hc 315) hp12 hp11 hq (hc 2)
      have hp5 := hpack hq hK (hc 315) hp12 hp11 hq (hc 3)
      have hp6 := hpack hq hK (hc 318) hp12 hp11 hq (hc 2)
      have hp7 := hpack hq hK (hc 318) hp12 hp11 hq (hc 3)
      have hp8 := hpack hq hK (hc 336) hm22 hm21 hq (hc 2)
      have hp9 := hpack hq hK (hc 336) hm22 hm21 hq (hc 0)
      fun_prop
    have htarget : ComputableInPolyTime
        (fun I : ThreeDMInstance =>
          pack3Part I.numElts I.triples.length 969
            (6 * I.triples.length * I.triples.length) (6 * I.triples.length) (3 * I.numElts) 6)
        encThreeDM encUnary := by
      have hq : ComputableInPolyTime (fun I : ThreeDMInstance => I.numElts)
          encThreeDM encUnary := by fun_prop
      have hK : ComputableInPolyTime (fun I : ThreeDMInstance => I.triples.length)
          encThreeDM encUnary := by fun_prop
      have h6K2 : ComputableInPolyTime
          (fun I : ThreeDMInstance => 6 * I.triples.length * I.triples.length)
          encThreeDM encUnary := by fun_prop
      have h6K : ComputableInPolyTime
          (fun I : ThreeDMInstance => 6 * I.triples.length)
          encThreeDM encUnary := by fun_prop
      have h3q : ComputableInPolyTime (fun I : ThreeDMInstance => 3 * I.numElts)
          encThreeDM encUnary := by fun_prop
      have hc : ∀ c : ℕ, ComputableInPolyTime (fun _ : ThreeDMInstance => c)
          encThreeDM encUnary := fun c => ComputableInPolyTime.const c
      exact hpack hq hK (hc 969) h6K2 h6K h3q (hc 6)
    change ComputableInPolyTime (fun I => threeDMToThreePart I) encThreeDM encThreePartUnary
    dsimp only [threeDMToThreePart_eq]
    exact encThreePartUnary_mk_polyTime (by fun_prop) htarget
  change ComputableInPolyTime (fun I => threeDMToThreePartTotal I) encThreeDM encThreePartUnary
  dsimp only [threeDMToThreePartTotal_eq]
  fun_prop

/-- **Strong NP-Hardness of 3-Partition** (unary encoding `encThreePartUnary`). -/
theorem threePartitionUnary_npHard : NPHard encThreePartUnary ThreePartition :=
  threeDM_npHard.trans
    ⟨threeDMToThreePartTotal, computableInPolyTime_threeDMToThreePartTotal,
      fun I => (threeDMToThreePartTotal_mem_iff I).symm⟩

end Papers.arxiv_2403_02198
