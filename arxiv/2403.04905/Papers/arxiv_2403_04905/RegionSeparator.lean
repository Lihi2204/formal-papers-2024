module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04905.RegionFlowDuality
public import Papers.arxiv_2403_04905.RegionL1Embed

import Mathlib.Data.Finset.Sort

/-!
# Lee's $O(\sqrt{m})$ Balanced Separator Theorem for Planar Region Intersection Graphs

Combines degree-weighted convex flow–metric duality (`RegionFlowDuality.lean`) and weighted KPR
$L^1$ non-expansive embeddings (`RegionKPR.lean`) with finite-breakpoint sweep-cut averaging and
component peeling to prove Lee's $O(\sqrt{m})$ balanced separator theorem unconditionally under
standard Lean axioms.

## Main results

- `leeSeparatorConst`, `leeSeparatorConst_pos`: explicit universal constant `300000000`.
- `exists_balanced_separator_planar_regionIntersectionGraph_of_ne_one`: for any finite planar
  region intersection graph `G` with `Fintype.card V ≠ 1`, there exists a $2/3$-balanced separator
  `S : Finset V` of size at most `leeSeparatorConst * Real.sqrt (G.edgeSet.ncard : ℝ)`.
- `exists_balanced_separator_planar_regionIntersectionGraph`: unconditional version for all finite
  `V` with size bound `leeSeparatorConst * Real.sqrt (G.edgeSet.ncard : ℝ) + 1`.

## References

- J. R. Lee, *Separators in region intersection graphs*, ITCS 2017, arXiv:1602.07642.
-/

public section

namespace Papers.arxiv_2403_04905

open SimpleGraph Finset
open scoped BigOperators

/-! ### Finite-Breakpoint Sweep-Cut and Peeling for Lee's $O(\sqrt{m})$ Separator -/

section SweepCutAndPeeling

variable {V V₀ : Type*} [DecidableEq V₀]

/-- Universal constant `300000000` in Lee's $O(\sqrt{m})$ balanced separator theorem for planar
region intersection graphs. -/
noncomputable def leeSeparatorConst : ℝ := 300000000

/-- Positivity of `leeSeparatorConst`. -/
theorem leeSeparatorConst_pos : 0 < leeSeparatorConst := by
  unfold leeSeparatorConst; positivity

/-- Finite-breakpoint sweep-cut identity: given `a ≤ b` in a sorted list `ts` containing `a` and
`b`, summing interval lengths `(ts[i+1] - ts[i])` over intervals whose midpoint lies in `(a, b)`
equals `b - a`. -/
private lemma sum_interval_length_midpoint_in {ts : List ℝ} (hsort : ts.Pairwise (· < ·))
    {a b : ℝ} (ha : a ∈ ts) (hb : b ∈ ts) (hab : a ≤ b) :
    (∑ i : Fin (ts.length - 1),
      if a < (ts[i.1]'(by omega) + ts[i.1 + 1]'(by omega)) / 2 ∧
          (ts[i.1]'(by omega) + ts[i.1 + 1]'(by omega)) / 2 < b
      then ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega) else 0) = b - a := by
  have hget_lt : ∀ {i j : ℕ} (hi : i < ts.length) (hj : j < ts.length), i < j →
      ts[i]'hi < ts[j]'hj := fun {i j} hi hj hij ↦ List.pairwise_iff_getElem.mp hsort i j hi hj hij
  have hget_le : ∀ {i j : ℕ} (hi : i < ts.length) (hj : j < ts.length), i ≤ j →
      ts[i]'hi ≤ ts[j]'hj := fun {i j} hi hj hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hget_lt hi hj hlt).le
  obtain ⟨ia, hia, htsa⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨ib, hib, htsb⟩ := List.mem_iff_getElem.mp hb
  have hiab : ia ≤ ib := by
    by_contra hlt; push Not at hlt
    have := hget_lt hib hia hlt
    linarith
  have hcond : ∀ i : Fin (ts.length - 1),
      (a < (ts[i.1]'(by omega) + ts[i.1 + 1]'(by omega)) / 2 ∧
        (ts[i.1]'(by omega) + ts[i.1 + 1]'(by omega)) / 2 < b) ↔
      ia ≤ i.1 ∧ i.1 < ib := fun i ↦ by
    have hlt_i : ts[i.1]'(by omega) < ts[i.1 + 1]'(by omega) := hget_lt _ _ (Nat.lt_succ_self _)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        have hle := hget_le (i := i.1 + 1) (j := ia) (by omega) hia (by omega)
        linarith
      · by_contra hge; push Not at hge
        have hle := hget_le (i := ib) (j := i.1) hib (by omega) hge
        linarith
    · rintro ⟨h1, h2⟩
      have hle1 := hget_le hia (by omega : i.1 < ts.length) h1
      have hle2 := hget_le (by omega : i.1 + 1 < ts.length) hib (by omega)
      exact ⟨by linarith, by linarith⟩
  simp_rw [hcond]
  -- Telescope `∑_{ia ≤ i < ib} (ts[i+1] - ts[i]) = ts[ib] - ts[ia]`!
  have htele : ∀ (m : ℕ) (hm : ia + m < ts.length),
      (∑ i : Fin (ts.length - 1),
        if ia ≤ i.1 ∧ i.1 < ia + m then ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega) else 0) =
        ts[ia + m]'hm - ts[ia]'hia := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.add_zero, sub_self]
      exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    | succ m ih =>
      intro hm
      have hm' : ia + m < ts.length := by omega
      let i_last : Fin (ts.length - 1) := ⟨ia + m, by omega⟩
      have hsplit :
          (∑ i : Fin (ts.length - 1),
            if ia ≤ i.1 ∧ i.1 < ia + (m + 1) then ts[i.1 +
              1]'(by omega) - ts[i.1]'(by omega) else 0) =
          (∑ i : Fin (ts.length - 1),
            if ia ≤ i.1 ∧ i.1 < ia + m then ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega) else 0) +
          (ts[ia + m + 1]'hm - ts[ia + m]'hm') := by
        have h1 : ∀ i : Fin (ts.length - 1),
            (if ia ≤ i.1 ∧
              i.1 < ia + (m + 1) then ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega) else 0) =
            (if ia ≤ i.1 ∧ i.1 < ia + m then ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega) else 0) +
            (if i = i_last then ts[ia + m + 1]'hm - ts[ia + m]'hm' else 0) := fun i ↦ by
          by_cases heq : i = i_last
          · subst heq; simp [i_last]
          · have hne : i.1 ≠ ia + m := fun h ↦ heq (Fin.ext h)
            have hiff : (ia ≤ i.1 ∧ i.1 < ia + (m + 1)) ↔ (ia ≤ i.1 ∧ i.1 < ia + m) := by omega
            simp [heq, hiff]
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hidx : ts[ia + m + 1]'hm = ts[ia + (m + 1)]'hm := rfl
      rw [hsplit, ih hm', hidx]; ring
  have hsub := htele (ib - ia) (by omega)
  have hget_eq : ts[ia + (ib - ia)]'(by omega) = ts[ib]'hib := by congr 1; omega
  have hsum_eq :
      (∑ i : Fin (ts.length - 1),
        if ia ≤ i.1 ∧ i.1 < ib then ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega) else 0) =
      (∑ i : Fin (ts.length - 1),
        if ia ≤ i.1 ∧ i.1 < ia + (ib - ia) then
          ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega) else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [show ia + (ib - ia) = ib by omega]
  rw [hsum_eq, hsub, hget_eq, htsa, htsb]

/-- **Sparse vertex cut step**: for any connected planar region intersection graph `H` on `U`
(`|U| ≥ 2`), EITHER `|U| ≤ 96000000 * √|E(H)|`, OR there exists a vertex partition
`U = A ⊔ S ⊔ B` with no edges between `A` and `B`, `1 ≤ |A| ≤ |B|`, and
`|S| ≤ 96000000 * (√|E(H)| / |U|) * |A|`. -/
private lemma exists_sparse_vertex_cut {U : Type*} [Fintype U] [DecidableEq U]
    {H : SimpleGraph U}
    {G₀ : SimpleGraph V₀} {R : U → Finset V₀}
    (hR : IsRegionIntersectionGraph H G₀ R) (hConn : H.Connected)
    (hPlan : G₀.IsTopologicallyPlanar) (hcard : 2 ≤ Fintype.card U) :
    (Fintype.card U : ℝ) ≤ 96000000 * Real.sqrt (H.edgeSet.ncard : ℝ) ∨
      ∃ A S B : Finset U,
        Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧ A ∪ B ∪ S = Finset.univ ∧
        (∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) ∧
        1 ≤ A.card ∧ A.card ≤ B.card ∧
        (S.card : ℝ) ≤
          96000000 * (Real.sqrt (H.edgeSet.ncard : ℝ) / (Fintype.card U : ℝ)) * (A.card : ℝ) := by
  classical
  let k : ℝ := Fintype.card U
  have hk_pos : 0 < k := Nat.cast_pos.mpr (by omega)
  let m : ℝ := H.edgeSet.ncard
  have hm_nn : 0 ≤ m := Nat.cast_nonneg _
  by_cases hsmall : k ≤ 96000000 * Real.sqrt m
  · exact Or.inl hsmall
  push Not at hsmall
  right
  obtain ⟨s, hs_nn, hs_sum, hdist_sum⟩ := exists_weight_sum_le_and_dist_ge hR hConn hPlan hcard
  obtain ⟨f, hf_nonexp, hf_sum⟩ :=
    exists_nonExpansive_sum_abs_ge_of_planar_regionIntersectionGraph hR hConn hPlan hs_nn
  -- Collect all breakpoints `{f u - s u, f u + s u, f u | u ∈ U}` into a strictly sorted list `ts`.
  let pts : Finset ℝ :=
    Finset.univ.biUnion fun u : U ↦ {f u - s u, f u + s u, f u}
  let ts : List ℝ := pts.sort (· ≤ ·)
  have hts_sort : ts.Pairwise (· < ·) :=
    ((pts.pairwise_sort (· ≤ ·)).and (pts.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have hmem_ts : ∀ u : U, f u - s u ∈ ts ∧ f u + s u ∈ ts ∧ f u ∈ ts := fun u ↦ by
    have hiff : ∀ x, x ∈ ts ↔ x ∈ pts := fun x ↦ Finset.mem_sort (· ≤ ·)
    rw [hiff, hiff, hiff]
    exact ⟨Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, by simp⟩,
      Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, by simp⟩,
      Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, by simp⟩⟩
  let mid : Fin (ts.length - 1) → ℝ := fun i ↦ (ts[i.1]'(by omega) + ts[i.1 + 1]'(by omega)) / 2
  let len : Fin (ts.length - 1) → ℝ := fun i ↦ ts[i.1 + 1]'(by omega) - ts[i.1]'(by omega)
  have hlen_pos : ∀ i : Fin (ts.length - 1), 0 < len i := fun i ↦
    sub_pos.mpr (List.pairwise_iff_getElem.mp hts_sort i.1 (i.1 + 1) (by omega) (by omega)
      (Nat.lt_succ_self _))
  -- For any threshold `t : ℝ`, define the 3-way sweep cut `A_t, S_t, B_t`!
  let A_t : ℝ → Finset U := fun t ↦ Finset.univ.filter fun u ↦ f u < t - s u
  let B_t : ℝ → Finset U := fun t ↦ Finset.univ.filter fun u ↦ t + s u < f u
  let S_t : ℝ → Finset U := fun t ↦ Finset.univ.filter fun u ↦ t - s u ≤ f u ∧ f u ≤ t + s u
  let L_t : ℝ → Finset U := fun t ↦ Finset.univ.filter fun u ↦ f u < t
  let R_t : ℝ → Finset U := fun t ↦ Finset.univ.filter fun u ↦ t < f u
  -- Check that `S_t t` separates `A_t t` and `B_t t`!
  have hsep_t : ∀ t : ℝ, ∀ a ∈ A_t t, ∀ b ∈ B_t t, ¬ H.Adj a b := fun t a ha b hb hadj ↦ by
    have h1 : f a < t - s a := (Finset.mem_filter.mp ha).2
    have h2 : t + s b < f b := (Finset.mem_filter.mp hb).2
    have h3 : |f a - f b| ≤ H.vertexWeightDist s a b := hf_nonexp a b
    have h4 : H.vertexWeightDist s a b ≤ s a + s b := H.vertexWeightDist_le_of_adj hs_nn hadj
    have h5 := neg_le_abs (f a - f b)
    linarith
  -- Integral of `|S_t(mid i)|` equals `2 * ∑ u, s u`!
  have hsum_S : (∑ i : Fin (ts.length - 1), len i * (#(S_t (mid i)) : ℝ)) = 2 * ∑ u : U, s u := by
    have h1 : ∀ i : Fin (ts.length - 1),
        len i * (#(S_t (mid i)) : ℝ) =
        ∑ u : U, if f u - s u < mid i ∧ mid i < f u + s u then len i else 0 := fun i ↦ by
      have hmid_ne : ∀ u : U, mid i ≠ f u - s u ∧ mid i ≠ f u + s u := fun u ↦ by
        have hnot : mid i ∉ ts := by
          intro hmem
          obtain ⟨j, hj, htsj⟩ := List.mem_iff_getElem.mp hmem
          have hlt := List.pairwise_iff_getElem.mp hts_sort i.1 (i.1 + 1) (by omega) (by omega)
            (Nat.lt_succ_self _)
          rcases lt_trichotomy j i.1 with h1 | rfl | h2
          · have := List.pairwise_iff_getElem.mp hts_sort j i.1 hj (by omega) h1
            dsimp [mid] at htsj; linarith
          · dsimp [mid] at htsj; linarith
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h2) with rfl | h3
            · dsimp [mid] at htsj; linarith
            · have := List.pairwise_iff_getElem.mp hts_sort (i.1 + 1) j (by omega) hj h3
              dsimp [mid] at htsj; linarith
        exact ⟨fun h ↦ hnot (h ▸ (hmem_ts u).1), fun h ↦ hnot (h ▸ (hmem_ts u).2.1)⟩
      have hcard_eq : (#(S_t (mid i)) : ℝ) =
          ∑ u : U, if f u - s u < mid i ∧ mid i < f u + s u then (1 : ℝ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hne := hmid_ne u
        have hiff : (mid i - s u ≤ f u ∧ f u ≤ mid i + s u) ↔
            (f u - s u < mid i ∧ mid i < f u + s u) :=
          ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne (by linarith) hne.1.symm,
              lt_of_le_of_ne (by linarith) hne.2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
        simp only [hiff, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hcard_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    calc ∑ u : U, ∑ i : Fin (ts.length - 1),
            (if f u - s u < mid i ∧ mid i < f u + s u then len i else 0)
        = ∑ u : U, ((f u + s u) - (f u - s u)) :=
          Finset.sum_congr rfl fun u _ ↦
            sum_interval_length_midpoint_in hts_sort (hmem_ts u).1 (hmem_ts u).2.1
              (by linarith [hs_nn u])
      _ = 2 * ∑ u : U, s u := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  -- Integral of `|L_t(mid i)| * |R_t(mid i)|` equals `(1 / 2) * ∑ a, ∑ b, |f a - f b|`!
  have hsum_LR : (∑ i : Fin (ts.length -
    1), len i * ((#(L_t (mid i)) : ℝ) * (#(R_t (mid i)) : ℝ))) =
      (1 / 2 : ℝ) * ∑ a : U, ∑ b : U, |f a - f b| := by
    have h1 : ∀ i : Fin (ts.length - 1),
        len i * ((#(L_t (mid i)) : ℝ) * (#(R_t (mid i)) : ℝ)) =
        ∑ a : U, ∑ b : U, if f a < mid i ∧ mid i < f b then len i else 0 := fun i ↦ by
      have hL : (#(L_t (mid i)) : ℝ) = ∑ a : U, if f a < mid i then (1 : ℝ) else 0 := by
        simp [L_t, Finset.sum_boole]
      have hR' : (#(R_t (mid i)) : ℝ) = ∑ b : U, if mid i < f b then (1 : ℝ) else 0 := by
        simp [R_t, Finset.sum_boole]
      rw [hL, hR', Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp_all
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hswap : (∑ a : U, ∑ i : Fin (ts.length - 1), ∑ b : U,
        if f a < mid i ∧ mid i < f b then len i else 0) =
        ∑ a : U, ∑ b : U, ∑ i : Fin (ts.length - 1),
          if f a < mid i ∧ mid i < f b then len i else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    have hinner : ∀ a b : U,
        (∑ i : Fin (ts.length - 1), if f a < mid i ∧ mid i < f b then len i else 0) =
          max 0 (f b - f a) := fun a b ↦ by
      by_cases hab : f a ≤ f b
      · rw [sum_interval_length_midpoint_in hts_sort (hmem_ts a).2.2 (hmem_ts b).2.2 hab,
          max_eq_right (sub_nonneg.mpr hab)]
      · push Not at hab
        rw [max_eq_left (by linarith)]
        exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ by linarith
    simp_rw [hinner]
    have hsym : (∑ a : U, ∑ b : U, max 0 (f b - f a)) +
        (∑ a : U, ∑ b : U, max 0 (f a - f b)) = ∑ a : U, ∑ b : U, |f a - f b| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rcases le_total (f a) (f b) with h | h
      · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
        ring
      · rw [max_eq_left (by linarith), max_eq_right (sub_nonneg.mpr h), abs_of_nonneg (by linarith)]
        ring
    have heq_swap : (∑ a : U, ∑ b : U, max 0 (f a - f b)) = ∑ a : U, ∑ b : U, max 0 (f b - f a) :=
      Finset.sum_comm
    linarith
  -- Compare `min(|A_t|, |B_t|) + |S_t|` with `(|L_t| * |R_t|) / k`!
  have hmin_ge : ∀ t : ℝ,
      (#(L_t t) : ℝ) * (#(R_t t) : ℝ) / k ≤
        min (#(A_t t) : ℝ) (#(B_t t) : ℝ) + (#(S_t t) : ℝ) := fun t ↦ by
    have hLA : L_t t ⊆ A_t t ∪ S_t t := fun u hu ↦ by
      have hfu : f u < t := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hlt : f u < t - s u
      · exact Or.inl ⟨Finset.mem_univ _, hlt⟩
      · push Not at hlt; exact Or.inr ⟨Finset.mem_univ _, hlt, by linarith [hs_nn u]⟩
    have hRB : R_t t ⊆ B_t t ∪ S_t t := fun u hu ↦ by
      have hfu : t < f u := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hgt : t + s u < f u
      · exact Or.inl ⟨Finset.mem_univ _, hgt⟩
      · push Not at hgt; exact Or.inr ⟨Finset.mem_univ _, by linarith [hs_nn u], hgt⟩
    have hL_le : (#(L_t t) : ℝ) ≤ (#(A_t t) : ℝ) + (#(S_t t) : ℝ) := by
      have := (Finset.card_le_card hLA).trans (Finset.card_union_le _ _)
      exact_mod_cast this
    have hR_le : (#(R_t t) : ℝ) ≤ (#(B_t t) : ℝ) + (#(S_t t) : ℝ) := by
      have := (Finset.card_le_card hRB).trans (Finset.card_union_le _ _)
      exact_mod_cast this
    have hL_k : (#(L_t t) : ℝ) ≤ k := by
      dsimp only [k]; exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ
    have hR_k : (#(R_t t) : ℝ) ≤ k := by
      dsimp only [k]; exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ
    rw [div_le_iff₀ hk_pos]
    rcases le_total (#(A_t t) : ℝ) (#(B_t t) : ℝ) with hAB | hBA
    · rw [min_eq_left hAB]
      exact mul_le_mul hL_le hR_k (Nat.cast_nonneg _) (by positivity)
    · rw [min_eq_right hBA]
      rw [mul_comm]
      exact mul_le_mul hR_le hL_k (Nat.cast_nonneg _) (by positivity)
  -- Sum over `i : Fin (ts.length - 1)` to get `∑ len i * min(|A|, |B|) ≥ (1 / 24000000) * k`!
  have hsum_min_ge : k / 24000000 ≤
      ∑ i : Fin (ts.length - 1), len i * min (#(A_t (mid i)) : ℝ) (#(B_t (mid i)) : ℝ) := by
    have h1 : (∑ i : Fin (ts.length -
      1), len i * ((#(L_t (mid i)) : ℝ) * (#(R_t (mid i)) : ℝ) / k)) ≤
        (∑ i : Fin (ts.length - 1), len i * min (#(A_t (mid i)) : ℝ) (#(B_t (mid i)) : ℝ)) +
        (∑ i : Fin (ts.length - 1), len i * (#(S_t (mid i)) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hmin_ge (mid i)) (hlen_pos i).le
    have h2 : (∑ i : Fin (ts.length -
      1), len i * ((#(L_t (mid i)) : ℝ) * (#(R_t (mid i)) : ℝ) / k)) =
        ((1 / 2 : ℝ) * ∑ a : U, ∑ b : U, |f a - f b|) / k := by
      rw [← hsum_LR, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h3 : k / 12000000 ≤ ((1 / 2 : ℝ) * ∑ a : U, ∑ b : U, |f a - f b|) / k := by
      rw [le_div_iff₀ hk_pos]
      have hprod : kprEmbedConst * (k ^ 2 / 15) = k ^ 2 / 6000000 := by
        rw [kprEmbedConst_eq]; ring
      have h4 : k ^ 2 / 6000000 ≤ ∑ a : U, ∑ b : U, |f a - f b| :=
        hprod ▸ (mul_le_mul_of_nonneg_left hdist_sum kprEmbedConst_pos.le).trans hf_sum
      linarith
    have h4 : (∑ i : Fin (ts.length - 1), len i * (#(S_t (mid i)) : ℝ)) ≤ 4 * Real.sqrt m := by
      rw [hsum_S]; linarith
    have h5 : 4 * Real.sqrt m < k / 24000000 := by linarith
    linarith
  -- By averaging, find `i*` where `len i* * |S| ≤ 96000000 * (√m / k) * (len i* * min(|A|, |B|))`
  -- AND `min(|A|, |B|) ≥ 1`!
  let c : ℝ := 96000000 * (Real.sqrt m / k)
  have hc_nn : 0 ≤ c := by positivity
  have hex_i : ∃ i : Fin (ts.length - 1),
      0 < min (#(A_t (mid i)) : ℝ) (#(B_t (mid i)) : ℝ) ∧
      (#(S_t (mid i)) : ℝ) ≤ c * min (#(A_t (mid i)) : ℝ) (#(B_t (mid i)) : ℝ) := by
    by_contra hall; push Not at hall
    have hgt_or_zero : ∀ i : Fin (ts.length - 1),
        c * (len i * min (#(A_t (mid i)) : ℝ) (#(B_t (mid i)) : ℝ)) ≤
          len i * (#(S_t (mid i)) : ℝ) := fun i ↦ by
      by_cases hpos : 0 < min (#(A_t (mid i)) : ℝ) (#(B_t (mid i)) : ℝ)
      · have hlt := hall i hpos
        have := mul_le_mul_of_nonneg_left hlt.le (hlen_pos i).le
        linarith
      · have hzero : min (#(A_t (mid i)) : ℝ) (#(B_t (mid i)) : ℝ) = 0 :=
          le_antisymm (not_lt.mp hpos) (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        rw [hzero, mul_zero, mul_zero]
        exact mul_nonneg (hlen_pos i).le (Nat.cast_nonneg _)
    -- Strictly greater on at least one `i` where `min > 0`!
    have hex_pos : ∃ i : Fin (ts.length - 1),
        0 < min (#(A_t (mid i)) : ℝ) (#(B_t (mid i)) : ℝ) := by
      by_contra h0; push Not at h0
      have hzero_sum : (∑ i : Fin (ts.length - 1),
          len i * min (#(A_t (mid i)) : ℝ) (#(B_t (mid i)) : ℝ)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hz : min (#(A_t (mid i)) : ℝ) (#(B_t (mid i)) : ℝ) = 0 :=
            le_antisymm (h0 i) (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          rw [hz, mul_zero]
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_pos
    have hstrict : c * (∑ i : Fin (ts.length - 1),
        len i * min (#(A_t (mid i)) : ℝ) (#(B_t (mid i)) : ℝ)) <
        ∑ i : Fin (ts.length - 1), len i * (#(S_t (mid i)) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_lt_sum (fun i _ ↦ hgt_or_zero i) ⟨i₀, Finset.mem_univ _, ?_⟩
      have hlt := hall i₀ hi₀
      have := mul_lt_mul_of_pos_left hlt (hlen_pos i₀)
      linarith
    have hcm : c * (k / 24000000) = 4 * Real.sqrt m := by
      dsimp only [c]; field_simp [hk_pos.ne']; ring
    have h1 := mul_le_mul_of_nonneg_left hsum_min_ge hc_nn
    rw [hsum_S] at hstrict
    linarith
  obtain ⟨i₀, hi₀_pos, hi₀_le⟩ := hex_i
  let t₀ := mid i₀
  have hpart_t : Disjoint (A_t t₀) (B_t t₀) ∧ Disjoint (A_t t₀) (S_t t₀) ∧
      Disjoint (B_t t₀) (S_t t₀) ∧ A_t t₀ ∪ B_t t₀ ∪ S_t t₀ = Finset.univ := by
    refine ⟨Finset.disjoint_left.mpr fun u h1 h2 ↦ ?_,
      Finset.disjoint_left.mpr fun u h1 h2 ↦ ?_,
      Finset.disjoint_left.mpr fun u h1 h2 ↦ ?_, ?_⟩
    · have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
      linarith [hs_nn u]
    · have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; linarith
    · have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; linarith
    · ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        A_t, B_t, S_t]
      by_cases h1 : f u < t₀ - s u
      · exact Or.inl (Or.inl h1)
      · push Not at h1
        by_cases h2 : t₀ + s u < f u
        · exact Or.inl (Or.inr h2)
        · push Not at h2; exact Or.inr ⟨h1, h2⟩
  rcases le_total (A_t t₀).card (B_t t₀).card with hAB | hBA
  · have hmin_eq : min (#(A_t t₀) : ℝ) (#(B_t t₀) : ℝ) = (#(A_t t₀) : ℝ) :=
      min_eq_left (Nat.cast_le.mpr hAB)
    rw [hmin_eq] at hi₀_pos hi₀_le
    refine ⟨A_t t₀, S_t t₀, B_t t₀, hpart_t.1, hpart_t.2.1, hpart_t.2.2.1, hpart_t.2.2.2,
      hsep_t t₀, ?_, hAB, hi₀_le⟩
    exact_mod_cast (show (0 : ℕ) < (A_t t₀).card by exact_mod_cast hi₀_pos)
  · have hmin_eq : min (#(A_t t₀) : ℝ) (#(B_t t₀) : ℝ) = (#(B_t t₀) : ℝ) :=
      min_eq_right (Nat.cast_le.mpr hBA)
    rw [hmin_eq] at hi₀_pos hi₀_le
    refine ⟨B_t t₀, S_t t₀, A_t t₀, hpart_t.1.symm, hpart_t.2.2.1, hpart_t.2.1,
      by rw [Finset.union_comm (B_t t₀) (A_t t₀)]; exact hpart_t.2.2.2,
      fun b hb a ha hadj ↦ hsep_t t₀ a ha b hb hadj.symm, ?_, hBA, hi₀_le⟩
    exact_mod_cast (show (0 : ℕ) < (B_t t₀).card by exact_mod_cast hi₀_pos)

/-- **Lee's $O(\sqrt{m})$ Balanced Separator Theorem for Planar Region Intersection Graphs**
(sharp form for `Fintype.card V ≠ 1`): every finite region intersection graph `G` on `V`
(`Fintype.card V ≠ 1`) over a topologically planar host graph `G₀` admits a $2/3$-balanced
separator `S : Finset V` of size at most `leeSeparatorConst * Real.sqrt (G.edgeSet.ncard : ℝ)`. -/
theorem exists_balanced_separator_planar_regionIntersectionGraph_of_ne_one
    [Fintype V] {G : SimpleGraph V} {G₀ : SimpleGraph V₀} {R : V → Finset V₀}
    (hR : IsRegionIntersectionGraph G G₀ R) (hPlan : G₀.IsTopologicallyPlanar)
    (hne1 : Fintype.card V ≠ 1) :
    ∃ S : Finset V, IsBalancedSeparator G (S : Set V) ∧
      (S.card : ℝ) ≤ leeSeparatorConst * Real.sqrt (G.edgeSet.ncard : ℝ) := by
  classical
  let n : ℕ := Fintype.card V
  let m : ℝ := G.edgeSet.ncard
  have hm_nn : 0 ≤ m := Nat.cast_nonneg _
  by_cases hn0 : n = 0
  · refine ⟨∅, ?_, ?_⟩
    · intro C
      obtain ⟨⟨v, _⟩, _⟩ := C.nonempty_supp
      have : 0 < n := Fintype.card_pos_iff.mpr ⟨v⟩
      omega
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg leeSeparatorConst_pos.le (Real.sqrt_nonneg _)
  have hn2 : 2 ≤ n := by
    have : n ≠ 1 := hne1
    omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  -- Helper: if `G[U]` has a component `C` with `|C| > 2n/3`, we can peel from `C`!
  suffices hpeel : ∀ (k : ℕ) (U : Finset V), U.card ≤ k →
      ∃ S : Finset V, S ⊆ U ∧
        (∀ C : (G.induce ((U \ S : Finset V) : Set V)).ConnectedComponent,
          ((Subtype.val '' C.supp).ncard : ℝ) ≤ 2 * (n : ℝ) / 3) ∧
        (S.card : ℝ) ≤ 144000000 * (Real.sqrt m / (n : ℝ)) * (U.card : ℝ) +
          96000000 * Real.sqrt m by
    obtain ⟨S, _, hbal, hcardS⟩ := hpeel n Finset.univ (by simp [n])
    refine ⟨S, ?_, ?_⟩
    · intro C
      rw [Nat.card_eq_fintype_card]
      let eqv : G.induce (S : Set V)ᶜ ≃g G.induce ((Finset.univ \ S : Finset V) : Set V) :=
        { toEquiv := Equiv.subtypeEquivRight fun v ↦ by simp
          map_rel_iff' := Iff.rfl }
      let C' := C.map eqv.toHom
      have hmap_symm : ∀ C₁ : (G.induce (S : Set V)ᶜ).ConnectedComponent,
          (C₁.map eqv.toHom).map eqv.symm.toHom = C₁ := fun C₁ ↦
        C₁.ind fun x ↦ by simp [ConnectedComponent.map_mk]
      have hsupp : Subtype.val '' C.supp = Subtype.val '' C'.supp := by
        ext v
        simp only [Set.mem_image, ConnectedComponent.mem_supp_iff, Subtype.exists]
        constructor
        · rintro ⟨w, hw, hC, rfl⟩
          refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩, ?_, rfl⟩
          change (G.induce _).connectedComponentMk (eqv ⟨w, hw⟩) = C.map eqv.toHom
          rw [← hC]; rfl
        · rintro ⟨w, hw, hC', rfl⟩
          have hw' : w ∉ (S : Set V) := (Finset.mem_sdiff.mp hw).2
          refine ⟨w, hw', ?_, rfl⟩
          have h1 : ((G.induce _).connectedComponentMk ⟨w, hw'⟩).map eqv.toHom = C.map eqv.toHom :=
            hC'
          have h2 := congrArg (ConnectedComponent.map eqv.symm.toHom) h1
          rwa [hmap_symm, hmap_symm] at h2
      rw [hsupp]
      exact hbal C'
    · have hU : (Finset.univ : Finset V).card = n := Finset.card_univ
      rw [hU] at hcardS
      have hmul : 144000000 * (Real.sqrt m / (n : ℝ)) * (n : ℝ) = 144000000 * Real.sqrt m := by
        field_simp [hn_pos.ne']
      rw [hmul] at hcardS
      have h300 : 240000000 * Real.sqrt m ≤ leeSeparatorConst * Real.sqrt m := by
        unfold leeSeparatorConst; nlinarith [Real.sqrt_nonneg m]
      linarith
  intro k
  induction k with
  | zero =>
    intro U hU
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    subst hU0
    refine ⟨∅, Subset.rfl, fun C ↦ ?_, by simp only [Finset.card_empty, Nat.cast_zero]; positivity⟩
    obtain ⟨⟨_, hv⟩, _⟩ := C.nonempty_supp
    simp at hv
  | succ k ih =>
    intro U hU
    -- Check if there is a connected component `C₀` of `G.induce U` with `|C₀| > 2n/3`!
    by_cases hheavy : ∃ C₀ : (G.induce (U : Set V)).ConnectedComponent,
        2 * (n : ℝ) / 3 < ((Subtype.val '' C₀.supp).ncard : ℝ)
    · obtain ⟨C₀, hC₀_big⟩ := hheavy
      let W : Finset V := U.filter fun v ↦
        ∃ hv : v ∈ U, (G.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩ = C₀
      have hW_sub : W ⊆ U := Finset.filter_subset _ _
      have hW_eq : (W : Set V) = Subtype.val '' C₀.supp := by
        ext v
        simp only [Finset.mem_coe, W, Finset.mem_filter, Set.mem_image,
          ConnectedComponent.mem_supp_iff, Subtype.exists]
        exact ⟨fun ⟨hv, _, h⟩ ↦ ⟨v, hv, h, rfl⟩, fun ⟨_, hv, h, rfl⟩ ↦ ⟨hv, hv, h⟩⟩
      have hW_card : (W.card : ℝ) = ((Subtype.val '' C₀.supp).ncard : ℝ) := by
        rw [← Set.ncard_coe_finset, hW_eq]
      have hW_big : 2 * (n : ℝ) / 3 < (W.card : ℝ) := hW_card ▸ hC₀_big
      -- Notice every OTHER component of `G.induce U` already has size `< n / 3 ≤ 2n/3`!
      -- Moreover `G.induce W` is connected and is a planar region intersection graph!
      have hW_conn : (G.induce (W : Set V)).Connected := by
        obtain ⟨⟨v₀, hv₀U⟩, hv₀C⟩ := C₀.nonempty_supp
        have hv₀W : v₀ ∈ W := Finset.mem_filter.mpr ⟨hv₀U, hv₀U, hv₀C⟩
        have hreach : ∀ x : (W : Set V), (G.induce (W : Set V)).Reachable ⟨v₀, hv₀W⟩ x := by
          intro ⟨x, hxW⟩
          obtain ⟨hxU, _, hxC⟩ := Finset.mem_filter.mp hxW
          obtain ⟨p⟩ := ConnectedComponent.exact (hv₀C.trans hxC.symm)
          have hstay : ∀ z ∈ p.support, z.1 ∈ W := fun z hz ↦ by
            refine Finset.mem_filter.mpr ⟨z.2, z.2, ?_⟩
            exact (ConnectedComponent.eq.mpr ⟨(p.takeUntil z hz).reverse⟩).trans hv₀C
          let f : (G.induce (U : Set V)).induce {z : (U : Set V) | z.1 ∈ W} →g
              G.induce (W : Set V) := { toFun := fun z ↦ ⟨z.1.1, z.2⟩, map_rel' := fun h ↦ h }
          exact ⟨(p.induce {z : (U : Set V) | z.1 ∈ W} hstay).map f⟩
        have hpre : (G.induce (W : Set V)).Preconnected :=
          fun a b ↦ (hreach a).symm.trans (hreach b)
        exact @SimpleGraph.Connected.mk _ _ hpre ⟨⟨v₀, hv₀W⟩⟩
      -- Since `2 ≤ n` and `2n/3 < W.card`, we automatically have `2 ≤ W.card`!
      have hW2 : 2 ≤ W.card := by
        have h2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hW1 : (1 : ℝ) < (W.card : ℝ) := by linarith
        have hW1' : 1 < W.card := by exact_mod_cast hW1
        omega
      have hW_edges : ((G.induce (W : Set V)).edgeSet.ncard : ℝ) ≤ m := by
        have hsub : (G.induce (W : Set V)).edgeSet.ncard ≤ G.edgeSet.ncard := by
          let emb : (G.induce (W : Set V)).edgeSet → G.edgeSet :=
            fun ⟨e, he⟩ ↦ ⟨Sym2.map Subtype.val e, by
              induction e using Sym2.ind with | _ a b => exact he⟩
          have hinj : Function.Injective emb := fun ⟨e₁, _⟩ ⟨e₂, _⟩ heq ↦ by
            apply Subtype.ext
            have hval : Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e₂ :=
              congrArg Subtype.val heq
            exact Sym2.map.injective Subtype.val_injective hval
          rw [Set.ncard_def, Set.ncard_def]
          exact Nat.card_le_card_of_injective emb hinj
        dsimp only [m]; exact_mod_cast hsub
      have hsqrt_le : Real.sqrt ((G.induce (W : Set V)).edgeSet.ncard : ℝ) ≤ Real.sqrt m :=
        Real.sqrt_le_sqrt hW_edges
      have hW_fcard : Fintype.card (W : Set V) = W.card :=
        (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_coe W)
      rcases exists_sparse_vertex_cut (hR.induce (W : Set V)) hW_conn hPlan
          (by rw [hW_fcard]; exact hW2) with hW_small | hcut
      · -- `|W| ≤ 96000000 * √m`: put ALL of `W` into the separator `S`!
        -- Every component of `U \ W` is a component of `G.induce U` distinct from `C₀`, hence
        -- has size `≤ n - |W| < n / 3 ≤ 2n / 3`!
        refine ⟨W, hW_sub, fun C ↦ ?_, ?_⟩
        · have hsub_compl : Subtype.val '' C.supp ⊆ (Finset.univ \ W : Finset V) := by
            rintro v ⟨⟨w, hw⟩, _, rfl⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hw).2⟩
          have hle_nc : (Subtype.val '' C.supp).ncard ≤ n - W.card := by
            have h1 := Set.ncard_le_ncard hsub_compl (Set.toFinite _)
            rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ] at h1
            exact h1
          have hle_r : ((Subtype.val '' C.supp).ncard : ℝ) ≤ (n : ℝ) - (W.card : ℝ) := by
            have hWn : W.card ≤ n := (Finset.card_le_univ W).trans_eq Finset.card_univ
            have : ((Subtype.val '' C.supp).ncard : ℝ) ≤ ((n - W.card : ℕ) : ℝ) :=
              Nat.cast_le.mpr hle_nc
            rwa [Nat.cast_sub hWn] at this
          linarith
        · rw [hW_fcard] at hW_small
          have h1 : (W.card : ℝ) ≤ 96000000 * Real.sqrt m := by nlinarith
          have h2 : 0 ≤ 144000000 * (Real.sqrt m / (n : ℝ)) * (U.card : ℝ) := by positivity
          linarith
      · -- Sparse cut `(A', S', B')` on `W` with `1 ≤ |A'| ≤ |B'|` and sparse `|S'|`!
        obtain ⟨A', S', B', hAB', hAS', hBS', hcov', hno', hA1', hABle', hS'le⟩ := hcut
        let A : Finset V := A'.image Subtype.val
        let S₁ : Finset V := S'.image Subtype.val
        let B : Finset V := B'.image Subtype.val
        have hA_card : A.card = A'.card := Finset.card_image_of_injective _ Subtype.val_injective
        have hS₁_card : S₁.card = S'.card := Finset.card_image_of_injective _ Subtype.val_injective
        have hB_card : B.card = B'.card := Finset.card_image_of_injective _ Subtype.val_injective
        have hAS₁_sub : A ∪ S₁ ⊆ W := Finset.union_subset
          (fun v hv ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact x.2)
          (fun v hv ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact x.2)
        -- Remove `A ∪ S₁` from `U` to get `U' = U \ (A ∪ S₁)` with `U'.card < U.card`!
        let U' : Finset V := U \ (A ∪ S₁)
        have hA_sub_U : A ⊆ U := (Finset.subset_union_left.trans hAS₁_sub).trans hW_sub
        have hS₁_sub_U : S₁ ⊆ U := (Finset.subset_union_right.trans hAS₁_sub).trans hW_sub
        have hAS₁_disj : Disjoint A S₁ := Finset.disjoint_left.mpr fun v hvA hvS ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hvA
          obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hvS
          exact Finset.disjoint_left.mp hAS' hx (Subtype.ext heq.symm ▸ hy)
        have hU'_card : U'.card + A.card + S₁.card = U.card := by
          rw [Finset.card_sdiff_of_subset (Finset.union_subset hA_sub_U hS₁_sub_U),
            Finset.card_union_of_disjoint hAS₁_disj]
          have hle : A.card + S₁.card ≤ U.card := by
            rw [← Finset.card_union_of_disjoint hAS₁_disj]
            exact Finset.card_le_card (Finset.union_subset hA_sub_U hS₁_sub_U)
          omega
        have hU'_le_k : U'.card ≤ k := by omega
        obtain ⟨S₂, hS₂_sub, hS₂_bal, hS₂_card⟩ := ih U' hU'_le_k
        let S : Finset V := S₁ ∪ S₂
        have hS_sub : S ⊆ U :=
          Finset.union_subset hS₁_sub_U (hS₂_sub.trans Finset.sdiff_subset)
        -- Check that NO edges go between `A` and `U \ (A ∪ S₁)` (since `A ⊆ W` is separated from
        -- `B` by `S₁`, and `W` is a connected component of `G[U]` so has NO edges to `U \ W`!)!
        have hno_A_U' : ∀ a ∈ A, ∀ b ∈ U', ¬ G.Adj a b := fun a ha b hb hadj ↦ by
          have haW : a ∈ W := hAS₁_sub (Finset.mem_union_left _ ha)
          have hbU : b ∈ U := (Finset.mem_sdiff.mp hb).1
          have hbW : b ∈ W := by
            obtain ⟨haU, _, haC⟩ := Finset.mem_filter.mp haW
            refine Finset.mem_filter.mpr ⟨hbU, hbU, ?_⟩
            have hadjU : (G.induce (U : Set V)).Adj ⟨a, haU⟩ ⟨b, hbU⟩ := hadj
            exact (ConnectedComponent.eq.mpr hadjU.symm.reachable).trans haC
          obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp ha
          have hb_cov : (⟨b, hbW⟩ : W) ∈ A' ∪ B' ∪ S' := hcov' ▸ Finset.mem_univ _
          rcases Finset.mem_union.mp hb_cov with hABm | hSm
          · rcases Finset.mem_union.mp hABm with hAm | hBm
            · exact (Finset.mem_sdiff.mp hb).2
                (Finset.mem_union_left _ (Finset.mem_image_of_mem Subtype.val hAm))
            · exact hno' xa hxa ⟨b, hbW⟩ hBm hadj
          · exact (Finset.mem_sdiff.mp hb).2
              (Finset.mem_union_right _ (Finset.mem_image_of_mem Subtype.val hSm))
        -- Every component of `G.induce (U \ S)` stays either inside `A` (size `≤ |W|/2 ≤ n/2 ≤
        -- 2n/3`)
        -- or inside `U' \ S₂` (size `≤ 2n/3` by IH)!
        refine ⟨S, hS_sub, fun C ↦ ?_, ?_⟩
        · obtain ⟨⟨v₀, hv₀⟩, hv₀C⟩ := C.nonempty_supp
          have hv₀U : v₀ ∈ U := (Finset.mem_sdiff.mp hv₀).1
          have hv₀S : v₀ ∉ S := (Finset.mem_sdiff.mp hv₀).2
          by_cases hv₀A : v₀ ∈ A
          · have hsub_A : Subtype.val '' C.supp ⊆ (A : Set V) := by
              rintro v ⟨⟨w, hw⟩, hwC, rfl⟩
              obtain ⟨p⟩ := ConnectedComponent.exact (hv₀C.trans hwC.symm)
              have hstay : ∀ {x y : ((U \ S : Finset V) : Set V)}
                  (q : (G.induce ((U \ S : Finset V) : Set V)).Walk x y),
                  x.1 ∈ A → y.1 ∈ A := by
                intro x y q
                induction q with
                | nil => exact id
                | @cons x₁ x₂ x₃ hadj q ihq =>
                  intro hx₁
                  have hx₂A : x₂.1 ∈ A := by
                    by_contra hnotA
                    have hx₂U' : x₂.1 ∈ U' := Finset.mem_sdiff.mpr
                      ⟨(Finset.mem_sdiff.mp x₂.2).1, fun h ↦
                        (Finset.mem_union.mp h).elim hnotA fun hS1 ↦
                          (Finset.mem_sdiff.mp x₂.2).2 (Finset.mem_union_left _ hS1)⟩
                    exact hno_A_U' x₁.1 hx₁ x₂.1 hx₂U' hadj
                  exact ihq hx₂A
              exact hstay p hv₀A
            have hle_A : (Subtype.val '' C.supp).ncard ≤ A.card := by
              simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub_A (Set.toFinite _)
            have h2A : 2 * A.card ≤ n := by
              have hAB_disj' : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hvA
                obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hvB
                exact Finset.disjoint_left.mp hAB' hx (Subtype.ext heq.symm ▸ hy)
              have hle_n : A.card + B.card ≤ n := by
                rw [← Finset.card_union_of_disjoint hAB_disj']
                exact (Finset.card_le_univ _).trans_eq Finset.card_univ
              omega
            have hle_r : ((Subtype.val '' C.supp).ncard : ℝ) ≤ (A.card : ℝ) :=
              Nat.cast_le.mpr hle_A
            have h2Ar : 2 * (A.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2A
            linarith
          · have hv₀U' : v₀ ∈ U' \ S₂ := Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hv₀U, fun h ↦
                (Finset.mem_union.mp h).elim hv₀A fun hS1 ↦ hv₀S (Finset.mem_union_left _ hS1)⟩,
                fun hS2 ↦ hv₀S (Finset.mem_union_right _ hS2)⟩
            let C' := (G.induce ((U' \ S₂ : Finset V) : Set V)).connectedComponentMk ⟨v₀, hv₀U'⟩
            have hsub_C' : Subtype.val '' C.supp ⊆ Subtype.val '' C'.supp := by
              rintro v ⟨⟨w, hw⟩, hwC, rfl⟩
              obtain ⟨p⟩ := ConnectedComponent.exact (hv₀C.trans hwC.symm)
              have hstay : ∀ {x y : ((U \ S : Finset V) : Set V)}
                  (q : (G.induce ((U \ S : Finset V) : Set V)).Walk x y),
                  x.1 ∈ U' \ S₂ → ∀ z ∈ q.support, z.1 ∈ U' \ S₂ := by
                intro x y q
                induction q with
                | nil =>
                  intro hx z hz
                  rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
                  subst hz; exact hx
                | @cons x₁ x₂ x₃ hadj q ihq =>
                  intro hx₁ z hz
                  have hx₂U' : x₂.1 ∈ U' \ S₂ := by
                    have hx₂U : x₂.1 ∈ U := (Finset.mem_sdiff.mp x₂.2).1
                    have hx₂S : x₂.1 ∉ S := (Finset.mem_sdiff.mp x₂.2).2
                    have hx₂notA : x₂.1 ∉ A := fun hx₂A ↦
                      hno_A_U' x₂.1 hx₂A x₁.1 (Finset.mem_sdiff.mp hx₁).1 hadj.symm
                    exact Finset.mem_sdiff.mpr
                      ⟨Finset.mem_sdiff.mpr ⟨hx₂U, fun h ↦
                        (Finset.mem_union.mp h).elim hx₂notA fun hS1 ↦
                          hx₂S (Finset.mem_union_left _ hS1)⟩,
                        fun hS2 ↦ hx₂S (Finset.mem_union_right _ hS2)⟩
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact hx₁
                  · exact ihq hx₂U' z hz'
              have hwU' : w ∈ U' \ S₂ := hstay p hv₀U' ⟨w, hw⟩ p.end_mem_support
              refine ⟨⟨w, hwU'⟩, ?_, rfl⟩
              change (G.induce _).connectedComponentMk ⟨w, hwU'⟩ = C'
              let f : (G.induce ((U \ S : Finset V) : Set V)).induce
                  {z : ((U \ S : Finset V) : Set V) | z.1 ∈ U' \ S₂} →g
                  G.induce ((U' \ S₂ : Finset V) : Set V) :=
                { toFun := fun z ↦ ⟨z.1.1, z.2⟩, map_rel' := fun h ↦ h }
              exact ConnectedComponent.eq.mpr
                ⟨((p.induce {z | z.1 ∈ U' \ S₂} (hstay p hv₀U')).map f).reverse⟩
            exact (Nat.cast_le.mpr (Set.ncard_le_ncard hsub_C' (Set.toFinite _))).trans (hS₂_bal C')
        · -- Bound `|S| ≤ |S₁| + |S₂|` using `|W| > 2n/3` and `|U'| + |A| ≤ |U|`.
          have hS_le : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
            exact_mod_cast Finset.card_union_le S₁ S₂
          have hS₁_bound : (S₁.card : ℝ) ≤ 144000000 * (Real.sqrt m / (n : ℝ)) * (A.card : ℝ) := by
            rw [hS₁_card, hA_card]
            rw [hW_fcard] at hS'le
            have hW_pos : (0 : ℝ) < (W.card : ℝ) := by positivity
            have hdiv_le : Real.sqrt ((G.induce (W : Set V)).edgeSet.ncard : ℝ) / (W.card : ℝ) ≤
                (3 / 2 : ℝ) * (Real.sqrt m / (n : ℝ)) := by
              rw [div_le_iff₀ hW_pos]
              have h1 : Real.sqrt m / (n : ℝ) * (2 * (n : ℝ) / 3) = (2 / 3 : ℝ) * Real.sqrt m := by
                field_simp [hn_pos.ne']
              have h2 : (3 / 2 : ℝ) * (Real.sqrt m / (n : ℝ)) * (2 * (n : ℝ) / 3) =
                Real.sqrt m := by
                field_simp [hn_pos.ne']
              have h3 : (3 / 2 : ℝ) * (Real.sqrt m / (n : ℝ)) * (2 * (n : ℝ) / 3) ≤
                  (3 / 2 : ℝ) * (Real.sqrt m / (n : ℝ)) * (W.card : ℝ) :=
                mul_le_mul_of_nonneg_left hW_big.le (by positivity)
              linarith
            calc (S'.card : ℝ)
                ≤ 96000000 * (Real.sqrt ((G.induce (W : Set V)).edgeSet.ncard : ℝ) / (W.card : ℝ)) *
                    (A'.card : ℝ) := hS'le
              _ ≤ 96000000 * ((3 / 2 : ℝ) * (Real.sqrt m / (n : ℝ))) * (A'.card : ℝ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hdiv_le (by norm_num)) (Nat.cast_nonneg _)
              _ = 144000000 * (Real.sqrt m / (n : ℝ)) * (A'.card : ℝ) := by ring
          have hUA : (U'.card : ℝ) + (A.card : ℝ) ≤ (U.card : ℝ) := by
            have : U'.card + A.card ≤ U.card := by omega
            exact_mod_cast this
          nlinarith [show 0 ≤ 144000000 * (Real.sqrt m / (n : ℝ)) by positivity]
    · -- No component of `G.induce U` exceeds `2n/3`: `S = ∅` works!
      push Not at hheavy
      refine ⟨∅, Finset.empty_subset U, ?_, ?_⟩
      · intro C
        let eqv : G.induce ((U \ ∅ : Finset V) : Set V) ≃g G.induce (U : Set V) :=
          { toEquiv := Equiv.subtypeEquivRight fun v ↦ by simp
            map_rel_iff' := Iff.rfl }
        let C' := C.map eqv.toHom
        have hmap_symm : ∀ C₁ : (G.induce ((U \ ∅ : Finset V) : Set V)).ConnectedComponent,
            (C₁.map eqv.toHom).map eqv.symm.toHom = C₁ := fun C₁ ↦
          C₁.ind fun x ↦ by simp [ConnectedComponent.map_mk]
        have hsupp : Subtype.val '' C.supp = Subtype.val '' C'.supp := by
          ext v
          simp only [Set.mem_image, ConnectedComponent.mem_supp_iff, Subtype.exists]
          constructor
          · rintro ⟨w, hw, hC, rfl⟩
            refine ⟨w, by simpa using hw, ?_, rfl⟩
            change (G.induce _).connectedComponentMk (eqv ⟨w, hw⟩) = C.map eqv.toHom
            rw [← hC]; rfl
          · rintro ⟨w, hw, hC', rfl⟩
            have hw' : w ∈ U \ ∅ := by simpa using hw
            refine ⟨w, hw', ?_, rfl⟩
            have h1 :
                ((G.induce _).connectedComponentMk ⟨w, hw'⟩).map eqv.toHom = C.map eqv.toHom := hC'
            have h2 := congrArg (ConnectedComponent.map eqv.symm.toHom) h1
            rwa [hmap_symm, hmap_symm] at h2
        rw [hsupp]
        exact hheavy C'
      · simp only [Finset.card_empty, Nat.cast_zero]; positivity

/-- **Lee's $O(\sqrt{m})$ Balanced Separator Theorem for Planar Region Intersection Graphs**
(unconditional form for all finite `V`, including `|V| = 1`): every finite region intersection
graph `G` on `V` over a topologically planar host graph `G₀` admits a $2/3$-balanced separator
`S : Finset V` of size at most `leeSeparatorConst * Real.sqrt (G.edgeSet.ncard : ℝ) + 1`. -/
theorem exists_balanced_separator_planar_regionIntersectionGraph
    [Finite V] {G : SimpleGraph V} {G₀ : SimpleGraph V₀} {R : V → Finset V₀}
    (hR : IsRegionIntersectionGraph G G₀ R) (hPlan : G₀.IsTopologicallyPlanar) :
    ∃ S : Finset V, IsBalancedSeparator G (S : Set V) ∧
      (S.card : ℝ) ≤ leeSeparatorConst * Real.sqrt (G.edgeSet.ncard : ℝ) + 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  by_cases h1 : Fintype.card V = 1
  · refine ⟨Finset.univ, fun C ↦ ?_, ?_⟩
    · obtain ⟨⟨v, hv⟩, _⟩ := C.nonempty_supp
      simp at hv
    · rw [Finset.card_univ, h1, Nat.cast_one]
      have hnn : 0 ≤ leeSeparatorConst * Real.sqrt (G.edgeSet.ncard : ℝ) :=
        mul_nonneg leeSeparatorConst_pos.le (Real.sqrt_nonneg _)
      linarith
  · obtain ⟨S, hbal, hcard⟩ :=
      exists_balanced_separator_planar_regionIntersectionGraph_of_ne_one hR hPlan h1
    exact ⟨S, hbal, by linarith⟩

end SweepCutAndPeeling

end Papers.arxiv_2403_04905

end
