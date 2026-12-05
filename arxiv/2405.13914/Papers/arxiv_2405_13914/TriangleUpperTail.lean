module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifei Yan, "The chromatic number of very
   dense random graphs", arXiv:2405.13914 (v1), https://arxiv.org/abs/2405.13914v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13914.Asymptotics

/-!
# Spanning Clique Graphs and Exponential Upper-Tail Bounds for Triangle Counts

This module constructs spanning clique subgraphs `cliqueGraph` and proves the exponential
upper-tail concentration inequality for the number of triangles in `G(Fin n, q)` under standard
Lean axioms:

1. **Spanning clique subgraphs (`cliqueGraph`)**:
   adjacencies, subgraph characterization `cliqueGraph t ≤ G ↔ G.IsClique t`, injectivity on sets
   of size `≥ 2`, and exact edge count `(#t).choose 2`.
2. **Deterministic extremal triangle-edge inequality**:
   for every finite simple graph `F`, `(#(F.cliqueFinset 3)) ^ 2 ≤ 8 * (#F.edgeFinset) ^ 3`, plus
   a four-part overlap bound on `∑ t, q ^ |(cliqueGraph t).edgeSet \ F.edgeSet|`.
3. **Triangle upper-tail inequality in `G(Fin n, q)`**:
   unconditional moment proof of `exists_triangleCount_upper_tail_lt_exp`, establishing that for
   every `δ > 0` there exists `c > 0` such that whenever `n⁻¹ log n < q`,
   `ℙ(X > (1 + δ) 𝔼[X]) < exp (-c n² q²)`.

## Main declarations

- `Papers.«arxiv-2405.13914».cliqueGraph`, `Papers.«arxiv-2405.13914».cliqueGraph_le_iff`,
  `Papers.«arxiv-2405.13914».cliqueGraph_eq_iff`,
  `Papers.«arxiv-2405.13914».ncard_edgeSet_cliqueGraph`
- `Papers.«arxiv-2405.13914».exists_triangleCount_upper_tail_lt_exp`

## Source correspondence

Corresponds to Appendix A of `arXiv:2405.13914v1`:
- Appendix A (`\label{KVJOR}`): `exists_triangleCount_upper_tail_lt_exp`.
-/

public section

namespace Papers.arxiv_2405_13914

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Spanning clique subgraphs -/

/-- Spanning simple graph on `V` whose edges connect all distinct vertices in `t : Finset V`. -/
def cliqueGraph {V : Type*} (t : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ∈ t ∧ v ∈ t
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem cliqueGraph_adj {V : Type*} {t : Finset V} {u v : V} :
    (cliqueGraph t).Adj u v ↔ u ≠ v ∧ u ∈ t ∧ v ∈ t := Iff.rfl

/-- `cliqueGraph t ≤ G` if and only if `t` is a clique in `G`. -/
theorem cliqueGraph_le_iff {V : Type*} {G : SimpleGraph V} {t : Finset V} :
    cliqueGraph t ≤ G ↔ G.IsClique (t : Set V) :=
  ⟨fun h _ hu _ hv huv ↦ h ⟨huv, Finset.mem_coe.mp hu, Finset.mem_coe.mp hv⟩,
    fun h _ _ ⟨huv, hu, hv⟩ ↦ h (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv⟩

/-- On subsets of cardinality at least `2`, `cliqueGraph` is injective. -/
theorem cliqueGraph_eq_iff {V : Type*} {s t : Finset V} (hs : 2 ≤ #s) (ht : 2 ≤ #t) :
    cliqueGraph s = cliqueGraph t ↔ s = t := by
  refine ⟨fun h ↦ Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_), fun h ↦ h ▸ rfl⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #s)
    by_cases hxa : x = a
    · subst hxa
      have hadj : (cliqueGraph t).Adj x b := h ▸ ⟨hab, ha, hb⟩
      exact hadj.2.1
    · have hadj : (cliqueGraph t).Adj x a := h ▸ ⟨hxa, hx, ha⟩
      exact hadj.2.1
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #t)
    by_cases hxa : x = a
    · subst hxa
      have hadj : (cliqueGraph s).Adj x b := h.symm ▸ ⟨hab, ha, hb⟩
      exact hadj.2.1
    · have hadj : (cliqueGraph s).Adj x a := h.symm ▸ ⟨hxa, hx, ha⟩
      exact hadj.2.1

/-- The edge count of `cliqueGraph t` equals `(#t).choose 2`. -/
theorem ncard_edgeSet_cliqueGraph {V : Type*} (t : Finset V) :
    (cliqueGraph t).edgeSet.ncard = (#t).choose 2 := by
  classical
  let emb : Sym2 t ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have heq : (cliqueGraph t).edgeSet = emb '' {e : Sym2 t | ¬ e.IsDiag} := by
    ext e
    induction e using Sym2.ind with | _ u v
    simp only [mem_edgeSet, cliqueGraph_adj, Set.mem_image, Set.mem_ofPred_eq, Sym2.exists,
      Subtype.exists, Sym2.mk_isDiag_iff, emb, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨huv, hu, hv⟩ ↦ ⟨u, hu, v, hv, Subtype.coe_ne_coe.mp huv, rfl⟩, ?_⟩
    rintro ⟨a, ha, b, hb, hab, heq'⟩
    change (s(a, b) : Sym2 V) = s(u, v) at heq'
    have habV : a ≠ b := Subtype.coe_ne_coe.mpr hab
    rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨habV, ha, hb⟩
    · exact ⟨habV.symm, hb, ha⟩
  rw [heq, Set.ncard_image_of_injective _ emb.injective]
  have hfin : {e : Sym2 t | ¬ e.IsDiag} =
      ((Finset.univ.filter fun e : Sym2 t ↦ ¬ e.IsDiag) : Set _) := by ext e; simp
  rw [hfin, Set.ncard_coe_finset,
    ← Fintype.card_of_subtype ((Finset.univ : Finset (Sym2 t)).filter (¬ ·.IsDiag))
      (p := fun x ↦ ¬ x.IsDiag) (fun x ↦ by simp),
    Sym2.card_subtype_not_diag, Fintype.card_coe]

/-! ### 2. Deterministic triangle-overlap inequalities and moment bounds -/

private lemma ncard_edgeSet_finsetSup_le {V ι : Type*} (J : Finset ι)
    (f : ι → SimpleGraph V) :
    (J.sup f).edgeSet.ncard ≤ ∑ i ∈ J, (f i).edgeSet.ncard := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, edgeSet_sup, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma integral_sum_ind_binomialRandom {V ι : Type*} [Finite V]
    (q : unitInterval) (U : Finset ι) (P : ι → Set (SimpleGraph V)) :
    ∫ G : SimpleGraph V,
        (∑ i ∈ U, (P i).indicator (1 : SimpleGraph V → ℝ) G) ∂G(V, q) =
      ∑ i ∈ U, (G(V, q)).real (P i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun G : SimpleGraph V ↦
        ∑ i ∈ insert a s, (P i).indicator (1 : SimpleGraph V → ℝ) G) =
      (fun G ↦ (P a).indicator (1 : SimpleGraph V → ℝ) G +
        ∑ i ∈ s, (P i).indicator (1 : SimpleGraph V → ℝ) G) :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum, integral_add (integrable_binomialRandom_of_finite _ q)
      (integrable_binomialRandom_of_finite _ q),
      integral_indicator_one (Set.toFinite _).measurableSet, ih, Finset.sum_insert ha]

private lemma sq_card_cliqueFinset_three_le {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] :
    (#(F.cliqueFinset 3)) ^ 2 ≤ 8 * (#F.edgeFinset) ^ 3 := by
  set m := #F.edgeFinset
  set B := Nat.sqrt (2 * m)
  have hB_sq : B * B ≤ 2 * m := Nat.sqrt_le (2 * m)
  have hB_lt : 2 * m < (B + 1) * (B + 1) := Nat.lt_succ_sqrt (2 * m)
  have hdeg_sum : ∑ v : V, F.degree v = 2 * m := F.sum_degrees_eq_twice_card_edges
  let H : Finset V := Finset.univ.filter fun v ↦ B < F.degree v
  let L : Finset V := Finset.univ.filter fun v ↦ F.degree v ≤ B
  have hH_card : #H ≤ B := by
    have h1 : #H * (B + 1) ≤ ∑ v ∈ H, F.degree v := by
      calc
        #H * (B + 1) = ∑ _ ∈ H, (B + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ H, F.degree v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
    have h2 : ∑ v ∈ H, F.degree v ≤ 2 * m :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hdeg_sum.le
    nlinarith
  have hsub_cliques : F.cliqueFinset 3 ⊆
      H.powersetCard 3 ∪ L.biUnion (fun u ↦
        ((F.neighborFinset u).powersetCard 2).image (insert u)) := by
    intro t ht
    obtain ⟨ht_cl, ht_card⟩ := F.mem_cliqueFinset_iff.mp ht
    rw [Finset.mem_union]
    by_cases htH : t ⊆ H
    · exact Or.inl (Finset.mem_powersetCard.mpr ⟨htH, ht_card⟩)
    · refine Or.inr ?_
      obtain ⟨u, hut, huH⟩ := Finset.not_subset.mp htH
      have huL : u ∈ L := by
        simp only [H, L, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at huH ⊢
        exact huH
      refine Finset.mem_biUnion.mpr ⟨u, huL, Finset.mem_image.mpr ⟨t.erase u, ?_,
        Finset.insert_erase hut⟩⟩
      refine Finset.mem_powersetCard.mpr ⟨fun v hv ↦ ?_,
        by rw [Finset.card_erase_of_mem hut, ht_card]⟩
      obtain ⟨hvu, hvt⟩ := Finset.mem_erase.mp hv
      exact (F.mem_neighborFinset u v).mpr (ht_cl hut hvt hvu.symm)
  have hH_cliques : #(H.powersetCard 3) ≤ m * B := by
    rw [Finset.card_powersetCard]
    have h6 : 6 * (#H).choose 3 ≤ (#H) ^ 3 := by
      have hd : (#H).descFactorial 3 = 6 * (#H).choose 3 := by
        have hfac := Nat.descFactorial_eq_factorial_mul_choose #H 3
        have hf3 : (3 : ℕ).factorial = 6 := by decide
        rwa [hf3] at hfac
      calc
        6 * (#H).choose 3 = (#H).descFactorial 3 := hd.symm
        _ ≤ (#H) ^ 3 := Nat.descFactorial_le_pow #H 3
    have hcube : (#H) ^ 3 ≤ B * (2 * m) := by
      calc
        (#H) ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hH_card 3
        _ = B * (B * B) := by ring
        _ ≤ B * (2 * m) := Nat.mul_le_mul_left B hB_sq
    nlinarith
  have hL_cliques : #(L.biUnion fun u ↦
      ((F.neighborFinset u).powersetCard 2).image (insert u)) ≤ m * B := by
    have h1 : #(L.biUnion fun u ↦ ((F.neighborFinset u).powersetCard 2).image (insert u)) ≤
        ∑ u ∈ L, (F.degree u).choose 2 := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ ↦ ?_)
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_powersetCard, F.card_neighborFinset_eq_degree]
    have h2 : 2 * ∑ u ∈ L, (F.degree u).choose 2 ≤ 2 * m * B := by
      rw [Finset.mul_sum]
      have hterm : ∀ u ∈ L, 2 * (F.degree u).choose 2 ≤ F.degree u * B := by
        intro u hu
        have huB : F.degree u ≤ B := (Finset.mem_filter.mp hu).2
        have hch : 2 * (F.degree u).choose 2 = F.degree u * (F.degree u - 1) := by
          have hfac := Nat.descFactorial_eq_factorial_mul_choose (F.degree u) 2
          have hf2 : (2 : ℕ).factorial = 2 := by decide
          rw [hf2] at hfac
          have hd2 : (F.degree u).descFactorial 2 = F.degree u * (F.degree u - 1) := by
            simp [Nat.descFactorial_succ, mul_comm]
          omega
        have hsub1 : F.degree u - 1 ≤ B := by omega
        calc
          2 * (F.degree u).choose 2 = F.degree u * (F.degree u - 1) := hch
          _ ≤ F.degree u * B := Nat.mul_le_mul_left (F.degree u) hsub1
      calc
        ∑ u ∈ L, 2 * (F.degree u).choose 2
          ≤ ∑ u ∈ L, F.degree u * B := Finset.sum_le_sum hterm
        _ = (∑ u ∈ L, F.degree u) * B := (Finset.sum_mul L (fun u ↦ F.degree u) B).symm
        _ ≤ (2 * m) * B := Nat.mul_le_mul_right B
            ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hdeg_sum.le)
    nlinarith
  have htot : #(F.cliqueFinset 3) ≤ 2 * m * B := by
    calc
      #(F.cliqueFinset 3)
        ≤ #(H.powersetCard 3 ∪ L.biUnion fun u ↦
            ((F.neighborFinset u).powersetCard 2).image (insert u)) :=
          Finset.card_le_card hsub_cliques
      _ ≤ #(H.powersetCard 3) + #(L.biUnion fun u ↦
            ((F.neighborFinset u).powersetCard 2).image (insert u)) := Finset.card_union_le _ _
      _ ≤ m * B + m * B := Nat.add_le_add hH_cliques hL_cliques
      _ = 2 * m * B := by ring
  calc
    (#(F.cliqueFinset 3)) ^ 2 ≤ (2 * m * B) ^ 2 := Nat.pow_le_pow_left htot 2
    _ = 4 * m ^ 2 * (B * B) := by ring
    _ ≤ 4 * m ^ 2 * (2 * m) := Nat.mul_le_mul_left _ hB_sq
    _ = 8 * m ^ 3 := by ring

private lemma sum_pow_sdiff_cliqueGraph_three_le {n : ℕ} (F : SimpleGraph (Fin n))
    (q : unitInterval) :
    ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
        (q : ℝ) ^ ((cliqueGraph t).edgeSet \ F.edgeSet).ncard ≤
      (n.choose 3 : ℝ) * (q : ℝ) ^ 3 +
        (F.edgeSet.ncard : ℝ) * (n : ℝ) * (q : ℝ) +
        (cliqueNum 3 F : ℝ) := by
  classical
  let U := (Finset.univ : Finset (Fin n)).powersetCard 3
  let sh : Finset (Fin n) → ℕ := fun t ↦ #((cliqueGraph t).edgeFinset ∩ F.edgeFinset)
  have hsh_le : ∀ t ∈ U, sh t ≤ 3 ∧ ((cliqueGraph t).edgeSet \ F.edgeSet).ncard = 3 - sh t := by
    intro t ht
    have ht3 : #t = 3 := (Finset.mem_powersetCard.mp ht).2
    have hcard_cl : #(cliqueGraph t).edgeFinset = 3 := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset, ncard_edgeSet_cliqueGraph, ht3]; decide
    have hle : sh t ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans hcard_cl.le
    have hsdiff_eq : (cliqueGraph t).edgeSet \ F.edgeSet =
        (((cliqueGraph t).edgeFinset \ F.edgeFinset : Finset _) : Set _) := by
      rw [Finset.coe_sdiff, coe_edgeFinset, coe_edgeFinset]
    rw [hsdiff_eq, Set.ncard_coe_finset]
    have hpart : #((cliqueGraph t).edgeFinset \ F.edgeFinset) + sh t =
        #(cliqueGraph t).edgeFinset :=
      Finset.card_sdiff_add_card_inter (cliqueGraph t).edgeFinset F.edgeFinset
    exact ⟨hle, by omega⟩
  let A0 := U.filter fun t ↦ sh t = 0
  let A12 := U.filter fun t ↦ sh t = 1 ∨ sh t = 2
  let A3 := U.filter fun t ↦ sh t = 3
  have hpart_eq : A0 ∪ A12 ∪ A3 = U := by
    ext t
    simp only [A0, A12, A3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) <;> exact ht
    · intro ht
      have hle := (hsh_le t ht).1
      rcases (by omega : sh t = 0 ∨ (sh t = 1 ∨ sh t = 2) ∨ sh t = 3) with h0 | h12 | h3
      · exact Or.inl (Or.inl ⟨ht, h0⟩)
      · exact Or.inl (Or.inr ⟨ht, h12⟩)
      · exact Or.inr ⟨ht, h3⟩
  have hdisj012 : Disjoint A0 A12 := Finset.disjoint_left.mpr fun t h0 h12 ↦ by
    have ha := (Finset.mem_filter.mp h0).2
    have hb := (Finset.mem_filter.mp h12).2
    omega
  have hdisj3 : Disjoint (A0 ∪ A12) A3 := Finset.disjoint_left.mpr fun t h012 h3 ↦ by
    have hc := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h012 with h0 | h12
    · have ha := (Finset.mem_filter.mp h0).2; omega
    · have hb := (Finset.mem_filter.mp h12).2; omega
  have hsum_split : ∑ t ∈ U, (q : ℝ) ^ ((cliqueGraph t).edgeSet \ F.edgeSet).ncard =
      (∑ t ∈ A0, (q : ℝ) ^ ((cliqueGraph t).edgeSet \ F.edgeSet).ncard) +
      (∑ t ∈ A12, (q : ℝ) ^ ((cliqueGraph t).edgeSet \ F.edgeSet).ncard) +
      (∑ t ∈ A3, (q : ℝ) ^ ((cliqueGraph t).edgeSet \ F.edgeSet).ncard) := by
    rw [← hpart_eq, Finset.sum_union hdisj3, Finset.sum_union hdisj012]
  have hA0 : ∑ t ∈ A0, (q : ℝ) ^ ((cliqueGraph t).edgeSet \ F.edgeSet).ncard ≤
      (n.choose 3 : ℝ) * (q : ℝ) ^ 3 := by
    have hcongr : ∑ t ∈ A0, (q : ℝ) ^ ((cliqueGraph t).edgeSet \ F.edgeSet).ncard =
        ∑ _ ∈ A0, (q : ℝ) ^ 3 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      obtain ⟨htU, h0⟩ := Finset.mem_filter.mp ht
      rw [(hsh_le t htU).2, h0]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hc : (#A0 : ℝ) ≤ (n.choose 3 : ℝ) := by
      have hnat : #A0 ≤ n.choose 3 :=
        (Finset.card_filter_le _ _).trans (by simp [U])
      exact_mod_cast hnat
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg q.2.1 3)
  have hA12 : ∑ t ∈ A12, (q : ℝ) ^ ((cliqueGraph t).edgeSet \ F.edgeSet).ncard ≤
      (F.edgeSet.ncard : ℝ) * (n : ℝ) * (q : ℝ) := by
    have hterm : ∀ t ∈ A12,
        (q : ℝ) ^ ((cliqueGraph t).edgeSet \ F.edgeSet).ncard ≤ (q : ℝ) := by
      intro t ht
      obtain ⟨htU, h12⟩ := Finset.mem_filter.mp ht
      rw [(hsh_le t htU).2]
      rcases h12 with h1 | h2
      · rw [h1]
        simpa [sq] using mul_le_of_le_one_right q.2.1 q.2.2
      · rw [h2]; simp
    have hsub12 : A12 ⊆ (F.edgeFinset ×ˢ (Finset.univ : Finset (Fin n))).image
        (fun p ↦ insert p.2 p.1.toFinset) := by
      intro t ht
      obtain ⟨htU, h12⟩ := Finset.mem_filter.mp ht
      have ht3 : #t = 3 := (Finset.mem_powersetCard.mp htU).2
      have hpos : 0 < sh t := by omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      obtain ⟨he_cl, he_F⟩ := Finset.mem_inter.mp he
      induction e using Sym2.ind with | _ a b
      obtain ⟨hab, hat, hbt⟩ := cliqueGraph_adj.mp (mem_edgeFinset.mp he_cl)
      have het : (s(a, b) : Sym2 (Fin n)).toFinset = {a, b} := by ext x; simp [Sym2.mem_iff]
      have hsub_ab : ({a, b} : Finset (Fin n)) ⊆ t := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hat
        · exact (Finset.mem_singleton.mp hx') ▸ hbt
      have hcard_sd : #(t \ {a, b}) = 1 := by
        rw [Finset.card_sdiff_of_subset hsub_ab, ht3, Finset.card_pair hab]
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard_sd
      have ht_eq : insert c (s(a, b) : Sym2 (Fin n)).toFinset = t := by
        rw [het]
        ext x
        by_cases hxa : x = a
        · subst hxa; simp [hat]
        · by_cases hxb : x = b
          · subst hxb; simp [hbt]
          · have hx_iff : x ∈ t ↔ x ∈ t \ {a, b} := by simp [hxa, hxb]
            rw [hx_iff, hc]; simp [hxa, hxb]
      exact Finset.mem_image.mpr ⟨(s(a, b), c),
        Finset.mem_product.mpr ⟨he_F, Finset.mem_univ c⟩, ht_eq⟩
    have hcard12 : #A12 ≤ F.edgeSet.ncard * n := by
      calc
        #A12 ≤ #((F.edgeFinset ×ˢ (Finset.univ : Finset (Fin n))).image
            (fun p ↦ insert p.2 p.1.toFinset)) := Finset.card_le_card hsub12
        _ ≤ #(F.edgeFinset ×ˢ (Finset.univ : Finset (Fin n))) := Finset.card_image_le
        _ = F.edgeSet.ncard * n := by
            rw [Finset.card_product, Finset.card_fin,
              ← Set.ncard_coe_finset F.edgeFinset, coe_edgeFinset]
    calc
      ∑ t ∈ A12, (q : ℝ) ^ ((cliqueGraph t).edgeSet \ F.edgeSet).ncard
        ≤ ∑ _ ∈ A12, (q : ℝ) := Finset.sum_le_sum hterm
      _ = (#A12 : ℝ) * (q : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((F.edgeSet.ncard * n : ℕ) : ℝ) * (q : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard12) q.2.1
      _ = (F.edgeSet.ncard : ℝ) * (n : ℝ) * (q : ℝ) := by push_cast; ring
  have hA3 : ∑ t ∈ A3, (q : ℝ) ^ ((cliqueGraph t).edgeSet \ F.edgeSet).ncard ≤
      (cliqueNum 3 F : ℝ) := by
    have hcongr : ∑ t ∈ A3, (q : ℝ) ^ ((cliqueGraph t).edgeSet \ F.edgeSet).ncard =
        ∑ _ ∈ A3, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      obtain ⟨htU, h3⟩ := Finset.mem_filter.mp ht
      rw [(hsh_le t htU).2, h3]; simp
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, cliqueNum_def]
    have hsub3 : A3 ⊆ F.cliqueFinset 3 := by
      intro t ht
      obtain ⟨htU, h3⟩ := Finset.mem_filter.mp ht
      have ht3 : #t = 3 := (Finset.mem_powersetCard.mp htU).2
      have hcard_cl : #(cliqueGraph t).edgeFinset = 3 := by
        rw [← Set.ncard_coe_finset, coe_edgeFinset, ncard_edgeSet_cliqueGraph, ht3]; decide
      have hsh3 : #((cliqueGraph t).edgeFinset ∩ F.edgeFinset) = 3 := h3
      have heq_inter : (cliqueGraph t).edgeFinset ∩ F.edgeFinset = (cliqueGraph t).edgeFinset :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hle_F : cliqueGraph t ≤ F := by
        rw [← edgeFinset_subset_edgeFinset, ← heq_inter]
        exact Finset.inter_subset_right
      exact F.mem_cliqueFinset_iff.mpr ⟨cliqueGraph_le_iff.mp hle_F, ht3⟩
    exact_mod_cast Finset.card_le_card hsub3
  linarith

private lemma cube_le_twenty_seven_mul_choose_three {n : ℕ} (hn : 3 ≤ n) :
    n ^ 3 ≤ 27 * n.choose 3 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hch : 6 * (3 + d).choose 3 = (3 + d) * (2 + d) * (1 + d) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (3 + d) 3
    have hf3 : (3 : ℕ).factorial = 6 := by decide
    rw [hf3] at h1
    have hd3 : (3 + d).descFactorial 3 = (3 + d) * (2 + d) * (1 + d) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one]
      have s1 : 3 + d - 1 = 2 + d := by omega
      have s2 : 3 + d - 2 = 1 + d := by omega
      rw [s1, s2, Nat.sub_zero]
      ring
    omega
  have hreal : ((3 + d : ℕ) : ℝ) ^ 3 ≤ 27 * (((3 + d).choose 3 : ℕ) : ℝ) := by
    have hch_r : 6 * (((3 + d).choose 3 : ℕ) : ℝ) = (3 + (d : ℝ)) * (2 + d) * (1 + d) := by
      exact_mod_cast hch
    have hdiff : 27 * (((3 + d).choose 3 : ℕ) : ℝ) - ((3 + d : ℕ) : ℝ) ^ 3 =
        (7 * (d : ℝ) ^ 3 + 36 * (d : ℝ) ^ 2 + 45 * (d : ℝ)) / 2 := by
      push_cast
      linarith
    have hpos : 0 ≤ (7 * (d : ℝ) ^ 3 + 36 * (d : ℝ) ^ 2 + 45 * (d : ℝ)) / 2 := by positivity
    linarith
  exact_mod_cast hreal

private lemma integral_pow_cliqueNum_three_eq {n : ℕ} (q : unitInterval) (j : ℕ) :
    ∫ G : SimpleGraph (Fin n), (cliqueNum 3 G : ℝ) ^ j ∂G(Fin n, q) =
      ∑ w : Fin j → (Finset.univ : Finset (Fin n)).powersetCard 3,
        (q : ℝ) ^ ((Finset.univ : Finset (Fin j)).sup
          fun i ↦ cliqueGraph (w i).1).edgeSet.ncard := by
  classical
  let U := (Finset.univ : Finset (Fin n)).powersetCard 3
  have hfun : (fun G : SimpleGraph (Fin n) ↦ (cliqueNum 3 G : ℝ) ^ j) =
      fun G ↦ ∑ w : Fin j → U,
        ({G' : SimpleGraph (Fin n) |
          ((Finset.univ : Finset (Fin j)).sup fun i ↦ cliqueGraph (w i).1) ≤ G'} : Set _).indicator
            (1 : SimpleGraph (Fin n) → ℝ) G := by
    ext G
    have h1 : (cliqueNum 3 G : ℝ) =
        ∑ t : U, ({G' : SimpleGraph (Fin n) | cliqueGraph t.1 ≤ G'} : Set _).indicator
          (1 : SimpleGraph (Fin n) → ℝ) G := by
      rw [cliqueNum_def]
      have hfilt : U.filter (fun t ↦ cliqueGraph t ≤ G) = G.cliqueFinset 3 := by
        ext t
        simp [U, Finset.mem_powersetCard, isNClique_iff, cliqueGraph_le_iff, and_comm]
      rw [← hfilt, Finset.card_filter, Nat.cast_sum, ← Finset.sum_coe_sort U]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : cliqueGraph t.1 ≤ G <;> simp [ht]
    rw [h1, Fintype.sum_pow]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : ((Finset.univ : Finset (Fin j)).sup fun i ↦ cliqueGraph (w i).1) ≤ G
    · rw [Set.indicator_of_mem hw, Pi.one_apply]
      exact Finset.prod_eq_one fun i _ ↦ by
        simp [(Finset.le_sup (f := fun i' ↦ cliqueGraph (w i').1) (Finset.mem_univ i)).trans hw]
    · rw [Set.indicator_of_notMem hw]
      rw [Finset.sup_le_iff] at hw
      push Not at hw
      obtain ⟨i, _, hi⟩ := hw
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [hfun, integral_sum_ind_binomialRandom]
  exact Finset.sum_congr rfl fun w _ ↦ binomialRandom_real_le q (Set.toFinite _)

/-! ### 3. Exponential upper-tail inequality for triangle counts -/

/-- Exponential upper-tail inequality for the number of triangles in `G(Fin n, q)`: for every
`δ > 0`, there exists `c > 0` such that whenever `n⁻¹ log n < q`,
`ℙ(X > (1 + δ) 𝔼[X]) < exp (-c n² q²)`. -/
theorem exists_triangleCount_upper_tail_lt_exp {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (q : unitInterval),
      (n : ℝ)⁻¹ * Real.log (n : ℝ) < (q : ℝ) →
      (G(Fin n, q)).real {G : SimpleGraph (Fin n) |
        (1 + δ) * (∫ G', (cliqueNum 3 G' : ℝ) ∂G(Fin n, q)) < (cliqueNum 3 G : ℝ)} <
        Real.exp (-c * (n : ℝ) ^ 2 * (q : ℝ) ^ 2) := by
  classical
  let c₀ : ℝ := min 1 (min (δ / 324) ((δ / 1728) ^ 2))
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le_one : c₀ ≤ 1 := min_le_left _ _
  have hc₀_le1 : c₀ ≤ δ / 324 := (min_le_right _ _).trans (min_le_left _ _)
  have hc₀_le2 : c₀ ≤ (δ / 1728) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hlog1 : 0 < Real.log ((1 + δ) / (1 + δ / 2)) :=
    Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  have hlog2 : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  let c : ℝ := min ((c₀ / 2) * Real.log ((1 + δ) / (1 + δ / 2))) ((c₀ / 4) * Real.log (1 + δ))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hc_le1 : c ≤ (c₀ / 2) * Real.log ((1 + δ) / (1 + δ / 2)) := min_le_left _ _
  have hc_le2 : c ≤ (c₀ / 4) * Real.log (1 + δ) := min_le_right _ _
  refine ⟨c, hc_pos, fun n q hq_gt ↦ ?_⟩
  by_cases hn : n < 3
  · have hzero : ∀ G : SimpleGraph (Fin n), cliqueNum 3 G = 0 := by
      intro G
      rw [cliqueNum_eq_zero_iff]
      intro t ht
      have hcard := ht.card_eq
      have hle : #t ≤ n := (Finset.card_le_univ t).trans (by simp)
      omega
    have hempty : {G : SimpleGraph (Fin n) |
        (1 + δ) * (∫ G', (cliqueNum 3 G' : ℝ) ∂G(Fin n, q)) < (cliqueNum 3 G : ℝ)} = ∅ := by
      ext G; simp [hzero]
    rw [hempty, measureReal_empty]
    exact Real.exp_pos _
  · push Not at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hq_pos : 0 < (q : ℝ) := lt_trans (by positivity) hq_gt
    set μ : ℝ := ∫ G', (cliqueNum 3 G' : ℝ) ∂G(Fin n, q)
    have hμ_eq : μ = (n.choose 3 : ℝ) * (q : ℝ) ^ 3 := by
      have h32 : (3 : ℕ).choose 2 = 3 := by decide
      simpa [μ, h32] using integral_card_cliqueFinset_binomialRandom n 3 q
    have hμ_pos : 0 < μ := by
      rw [hμ_eq]
      have hch_pos : (0 : ℝ) < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos hn
      positivity
    have hn3_le : (n : ℝ) ^ 3 * (q : ℝ) ^ 3 ≤ 27 * μ := by
      rw [hμ_eq]
      have hc : (n : ℝ) ^ 3 ≤ 27 * (n.choose 3 : ℝ) := by
        exact_mod_cast cube_le_twenty_seven_mul_choose_three hn
      nlinarith [pow_pos hq_pos 3]
    let U := (Finset.univ : Finset (Fin n)).powersetCard 3
    have hstep_sum : ∀ (k : ℕ), (k : ℝ) ≤ c₀ * (n : ℝ) ^ 2 * (q : ℝ) ^ 2 →
        ∀ F : SimpleGraph (Fin n), F.edgeSet.ncard ≤ 3 * k →
          ∑ t ∈ U, (q : ℝ) ^ ((cliqueGraph t).edgeSet \ F.edgeSet).ncard ≤
            (1 + δ / 2) * μ := by
      intro k hk F hFm
      have hm_le : (F.edgeSet.ncard : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hFm
      have h1 : (F.edgeSet.ncard : ℝ) * (n : ℝ) * (q : ℝ) ≤ (δ / 4) * μ := by
        calc
          (F.edgeSet.ncard : ℝ) * (n : ℝ) * (q : ℝ)
            ≤ 3 * (k : ℝ) * (n : ℝ) * (q : ℝ) := by gcongr
          _ ≤ 3 * (c₀ * (n : ℝ) ^ 2 * (q : ℝ) ^ 2) * (n : ℝ) * (q : ℝ) := by gcongr
          _ = 3 * c₀ * ((n : ℝ) ^ 3 * (q : ℝ) ^ 3) := by ring
          _ ≤ 3 * c₀ * (27 * μ) := by gcongr
          _ = 81 * c₀ * μ := by ring
          _ ≤ 81 * (δ / 324) * μ := by gcongr
          _ = (δ / 4) * μ := by ring
      have h2 : (cliqueNum 3 F : ℝ) ≤ (δ / 4) * μ := by
        have hsq_nat : (cliqueNum 3 F) ^ 2 ≤ 8 * F.edgeSet.ncard ^ 3 := by
          have hfe : F.edgeSet.ncard = #F.edgeFinset := by
            rw [← coe_edgeFinset, Set.ncard_coe_finset]
          rw [cliqueNum_def, hfe]
          exact sq_card_cliqueFinset_three_le F
        have hsq_real : (cliqueNum 3 F : ℝ) ^ 2 ≤ 8 * (F.edgeSet.ncard : ℝ) ^ 3 := by
          exact_mod_cast hsq_nat
        have hc₀_cube : c₀ ^ 3 ≤ c₀ := pow_le_of_le_one hc₀_pos.le hc₀_le_one (by decide)
        have hsq_bound : (cliqueNum 3 F : ℝ) ^ 2 ≤ ((δ / 4) * μ) ^ 2 := by
          calc
            (cliqueNum 3 F : ℝ) ^ 2
              ≤ 8 * (F.edgeSet.ncard : ℝ) ^ 3 := hsq_real
            _ ≤ 8 * (3 * (k : ℝ)) ^ 3 := by gcongr
            _ = 216 * (k : ℝ) ^ 3 := by ring
            _ ≤ 216 * (c₀ * (n : ℝ) ^ 2 * (q : ℝ) ^ 2) ^ 3 := by gcongr
            _ = 216 * c₀ ^ 3 * ((n : ℝ) ^ 3 * (q : ℝ) ^ 3) ^ 2 := by ring
            _ ≤ 256 * c₀ * (27 * μ) ^ 2 := by
                have h216 : 216 * c₀ ^ 3 ≤ 256 * c₀ := by linarith
                have hnn : 0 ≤ (n : ℝ) ^ 3 * (q : ℝ) ^ 3 := by positivity
                exact mul_le_mul h216 (pow_le_pow_left₀ hnn hn3_le 2) (by positivity)
                  (by positivity)
            _ ≤ 256 * (δ / 1728) ^ 2 * (27 * μ) ^ 2 := by gcongr
            _ = ((δ / 4) * μ) ^ 2 := by ring
        nlinarith [Nat.cast_nonneg (α := ℝ) (cliqueNum 3 F),
          mul_pos (by positivity : 0 < δ / 4) hμ_pos]
      have hbase := sum_pow_sdiff_cliqueGraph_three_le F q
      rw [← hμ_eq] at hbase
      linarith
    have hmoment : ∀ (k : ℕ), (k : ℝ) ≤ c₀ * (n : ℝ) ^ 2 * (q : ℝ) ^ 2 →
        ∀ j ≤ k, ∫ G : SimpleGraph (Fin n), (cliqueNum 3 G : ℝ) ^ j ∂G(Fin n, q) ≤
          ((1 + δ / 2) * μ) ^ j := by
      intro k hk j hjk
      rw [integral_pow_cliqueNum_three_eq]
      induction j with
      | zero => simp
      | succ j ih =>
        let consU : U → (Fin j → U) → Fin (j + 1) → U := Fin.cons (α := fun _ ↦ U)
        let e : (U × (Fin j → U)) ≃ (Fin (j + 1) → U) :=
          { toFun := fun p ↦ consU p.1 p.2
            invFun := fun w ↦ (w 0, Fin.tail w)
            left_inv := fun ⟨x, w⟩ ↦ Prod.ext (by simp [consU]) (by simp [consU])
            right_inv := fun w ↦ Fin.cons_self_tail w }
        rw [← Equiv.sum_comp e]
        dsimp only [e, Equiv.coe_fn_mk]
        rw [Fintype.sum_prod_type_right]
        have hcons_sup : ∀ (x : U) (w : Fin j → U),
            ((Finset.univ : Finset (Fin (j + 1))).sup fun i ↦ cliqueGraph (consU x w i).1) =
              cliqueGraph x.1 ⊔ (Finset.univ : Finset (Fin j)).sup fun i ↦ cliqueGraph (w i).1 := by
          intro x w
          refine le_antisymm (Finset.sup_le fun i _ ↦ ?_)
            (sup_le ?_ (Finset.sup_le fun k' _ ↦ ?_))
          · refine Fin.cases ?_ (fun k' ↦ ?_) i
            · simp [consU]
            · simpa [consU] using le_sup_of_le_right
                (Finset.le_sup (f := fun i' ↦ cliqueGraph (w i').1) (Finset.mem_univ k'))
          · simpa [consU] using Finset.le_sup
              (f := fun i ↦ cliqueGraph (consU x w i).1) (Finset.mem_univ (0 : Fin (j + 1)))
          · simpa [consU] using Finset.le_sup
              (f := fun i ↦ cliqueGraph (consU x w i).1) (Finset.mem_univ k'.succ)
        have hinner : ∀ w : Fin j → U,
            (∑ x : U, (q : ℝ) ^
              ((Finset.univ : Finset (Fin (j + 1))).sup fun i ↦
                cliqueGraph (consU x w i).1).edgeSet.ncard) ≤
              (q : ℝ) ^ ((Finset.univ : Finset (Fin j)).sup fun i ↦
                cliqueGraph (w i).1).edgeSet.ncard * ((1 + δ / 2) * μ) := by
          intro w
          let Fw := (Finset.univ : Finset (Fin j)).sup fun i ↦ cliqueGraph (w i).1
          have hnc_Fw : Fw.edgeSet.ncard ≤ 3 * k := by
            calc
              Fw.edgeSet.ncard ≤ ∑ i : Fin j, (cliqueGraph (w i).1).edgeSet.ncard :=
                ncard_edgeSet_finsetSup_le Finset.univ _
              _ = ∑ _ : Fin j, 3 := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [ncard_edgeSet_cliqueGraph, (Finset.mem_powersetCard.mp (w i).2).2]
                  decide
              _ = 3 * j := by simp [mul_comm]
              _ ≤ 3 * k := by omega
          have hsplit : ∀ x : U,
              ((Finset.univ : Finset (Fin (j + 1))).sup fun i ↦
                cliqueGraph (consU x w i).1).edgeSet.ncard =
                Fw.edgeSet.ncard + ((cliqueGraph x.1).edgeSet \ Fw.edgeSet).ncard := by
            intro x
            rw [hcons_sup, edgeSet_sup]
            have hun : (cliqueGraph x.1).edgeSet ∪ Fw.edgeSet =
                Fw.edgeSet ∪ ((cliqueGraph x.1).edgeSet \ Fw.edgeSet) := by
              ext z; by_cases hz : z ∈ Fw.edgeSet <;> simp [hz]
            rw [hun, Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite _)
              (Set.toFinite _)]
          simp_rw [hsplit, pow_add, ← Finset.mul_sum]
          have hcoe_sum : (∑ x : U, (q : ℝ) ^ ((cliqueGraph x.1).edgeSet \ Fw.edgeSet).ncard) =
              ∑ t ∈ U, (q : ℝ) ^ ((cliqueGraph t).edgeSet \ Fw.edgeSet).ncard :=
            Finset.sum_coe_sort U fun t ↦ (q : ℝ) ^ ((cliqueGraph t).edgeSet \ Fw.edgeSet).ncard
          rw [hcoe_sum]
          exact mul_le_mul_of_nonneg_left (hstep_sum k hk Fw hnc_Fw) (pow_nonneg q.2.1 _)
        calc
          ∑ w : Fin j → U, ∑ x : U,
              (q : ℝ) ^ ((Finset.univ : Finset (Fin (j + 1))).sup fun i ↦
                cliqueGraph (consU x w i).1).edgeSet.ncard
            ≤ ∑ w : Fin j → U,
                (q : ℝ) ^ ((Finset.univ : Finset (Fin j)).sup fun i ↦
                  cliqueGraph (w i).1).edgeSet.ncard * ((1 + δ / 2) * μ) :=
              Finset.sum_le_sum fun w _ ↦ hinner w
          _ = (∑ w : Fin j → U,
                (q : ℝ) ^ ((Finset.univ : Finset (Fin j)).sup fun i ↦
                  cliqueGraph (w i).1).edgeSet.ncard) * ((1 + δ / 2) * μ) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ ((1 + δ / 2) * μ) ^ j * ((1 + δ / 2) * μ) :=
              mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
          _ = ((1 + δ / 2) * μ) ^ (j + 1) := (pow_succ _ _).symm
    let Bad : Set (SimpleGraph (Fin n)) :=
      {G : SimpleGraph (Fin n) | (1 + δ) * μ < (cliqueNum 3 G : ℝ)}
    have hmarkov_pow : ∀ j : ℕ,
        ((1 + δ) * μ) ^ j * (G(Fin n, q)).real Bad ≤
          ∫ G : SimpleGraph (Fin n), (cliqueNum 3 G : ℝ) ^ j ∂G(Fin n, q) := by
      intro j
      have hind : ∀ G : SimpleGraph (Fin n),
          Bad.indicator (fun _ ↦ ((1 + δ) * μ) ^ j) G ≤ (cliqueNum 3 G : ℝ) ^ j := by
        intro G
        by_cases hG : G ∈ Bad
        · rw [Set.indicator_of_mem hG]
          exact pow_le_pow_left₀ (by positivity) (le_of_lt hG) j
        · rw [Set.indicator_of_notMem hG]
          positivity
      have hint := integral_mono (integrable_binomialRandom_of_finite _ q)
        (integrable_binomialRandom_of_finite _ q) hind
      rw [integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_comm] at hint
      exact hint
    by_cases hregime : 2 / c₀ < (n : ℝ) ^ 2 * (q : ℝ) ^ 2
    · set k : ℕ := ⌊c₀ * (n : ℝ) ^ 2 * (q : ℝ) ^ 2⌋₊
      have hx_gt : 2 < c₀ * (n : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
        have h := (div_lt_iff₀ hc₀_pos).mp hregime
        linarith
      have hk_le : (k : ℝ) ≤ c₀ * (n : ℝ) ^ 2 * (q : ℝ) ^ 2 :=
        Nat.floor_le (by positivity)
      have hk_gt : (c₀ / 2) * (n : ℝ) ^ 2 * (q : ℝ) ^ 2 < (k : ℝ) := by
        have hfl := Nat.sub_one_lt_floor (c₀ * (n : ℝ) ^ 2 * (q : ℝ) ^ 2)
        linarith
      have hm1 := (hmarkov_pow k).trans (hmoment k hk_le k le_rfl)
      have hP_le : (G(Fin n, q)).real Bad ≤ ((1 + δ / 2) / (1 + δ)) ^ k := by
        have hpos_pow : 0 < ((1 + δ) * μ) ^ k := pow_pos (by positivity) k
        have hle : (G(Fin n, q)).real Bad ≤ ((1 + δ / 2) * μ) ^ k / ((1 + δ) * μ) ^ k :=
          (le_div_iff₀ hpos_pow).mpr (by rw [mul_comm]; exact hm1)
        have hrat : ((1 + δ / 2) * μ) ^ k / ((1 + δ) * μ) ^ k =
            ((1 + δ / 2) / (1 + δ)) ^ k := by
          rw [← div_pow]
          congr 1
          exact mul_div_mul_right _ _ hμ_pos.ne'
        rwa [hrat] at hle
      have hpow_eq : ((1 + δ / 2) / (1 + δ)) ^ k =
          Real.exp (-(k : ℝ) * Real.log ((1 + δ) / (1 + δ / 2))) := by
        have hpos_r : 0 < (1 + δ / 2) / (1 + δ) := by positivity
        have hlog_inv : Real.log ((1 + δ / 2) / (1 + δ)) =
            -Real.log ((1 + δ) / (1 + δ / 2)) := by
          rw [← Real.log_inv, inv_div]
        rw [← Real.exp_log hpos_r, ← Real.exp_nat_mul, hlog_inv]
        congr 1
        ring
      have hexp_lt : -c * (n : ℝ) ^ 2 * (q : ℝ) ^ 2 >
          -(k : ℝ) * Real.log ((1 + δ) / (1 + δ / 2)) := by
        have h1 : c * ((n : ℝ) ^ 2 * (q : ℝ) ^ 2) ≤
            (c₀ / 2) * Real.log ((1 + δ) / (1 + δ / 2)) * ((n : ℝ) ^ 2 * (q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hc_le1 (by positivity)
        have h2 : (c₀ / 2) * ((n : ℝ) ^ 2 * (q : ℝ) ^ 2) * Real.log ((1 + δ) / (1 + δ / 2)) <
            (k : ℝ) * Real.log ((1 + δ) / (1 + δ / 2)) :=
          mul_lt_mul_of_pos_right (by linarith) hlog1
        linarith
      exact (hP_le.trans_eq hpow_eq).trans_lt (Real.exp_lt_exp.mpr hexp_lt)
    · push Not at hregime
      have hm1 : ((1 + δ) * μ) * (G(Fin n, q)).real Bad ≤ μ := by
        simpa using hmarkov_pow 1
      have hP_le : (G(Fin n, q)).real Bad ≤ 1 / (1 + δ) := by
        have hle : (G(Fin n, q)).real Bad ≤ μ / ((1 + δ) * μ) :=
          (le_div_iff₀ (by positivity : 0 < (1 + δ) * μ)).mpr (by rw [mul_comm]; exact hm1)
        have hrat : μ / ((1 + δ) * μ) = 1 / (1 + δ) := by field_simp [hμ_pos.ne']
        rwa [hrat] at hle
      have hinv_eq : 1 / (1 + δ) = Real.exp (-Real.log (1 + δ)) := by
        rw [Real.exp_neg, Real.exp_log (by linarith), one_div]
      have hexp_lt : -Real.log (1 + δ) < -c * (n : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
        have h1 : c * ((n : ℝ) ^ 2 * (q : ℝ) ^ 2) ≤ c * (2 / c₀) :=
          mul_le_mul_of_nonneg_left hregime hc_pos.le
        have h2 : c * (2 / c₀) ≤ ((c₀ / 4) * Real.log (1 + δ)) * (2 / c₀) :=
          mul_le_mul_of_nonneg_right hc_le2 (by positivity)
        have h3 : ((c₀ / 4) * Real.log (1 + δ)) * (2 / c₀) = (1 / 2) * Real.log (1 + δ) := by
          field_simp [hc₀_pos.ne']; ring
        linarith
      exact (hP_le.trans_eq hinv_eq).trans_lt (Real.exp_lt_exp.mpr hexp_lt)

end Papers.arxiv_2405_13914
