module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: EERO RÄTY, ISTVÁN TOMON, "Large cuts in
   hypergraphs via energy", arXiv:2410.01682, https://arxiv.org/abs/2410.01682, DOI:
   https://doi.org/10.1017/s0305004125000362. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MaxCutUniform

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Disjoint Induced Surplus Superadditivity and Underlying Hypergraph Cuts

This module formalizes the first part of Section 2.1 (*Basics of cuts*, lines 252–272) of
Eero Räty and István Tomon, *Large Cuts in Hypergraphs via Energy* (`arXiv:2410.01682`), under
standard Lean axioms on `MultiHypergraph V E`:

1. Disjoint induced `2`-cut surplus superadditivity (`surplus_sum_induce_le`, `surplus_induce_le`).
2. Underlying `(r - 1)`-multigraph cut and surplus relations (`kCutCard_underlying_pred_eq_two_mul`,
   `maxKCut_underlying_pred_eq_two_mul`, `surplus_underlying_pred_eq_two_mul_surplus`,
   `surplus_underlying_le_two_mul_surplus`, `surplus_r_sub_one_le_two_mul_r_mul_surplus_r`,
   `underlying_surplus_chain`, `surplus_underlying_le_four_mul_r_mul_surplus`).
3. Compiling counterexample `not_lemma_underlying_second_ineq_unrepaired` on `K_3^{(3)}`
   (`MultiHypergraph.completeTripleFin3`) witnessing the factor-`2` inversion in the second
   inequality of `\label{lemma:underlying}` (`sp_{r-1}(H') = 2 sp_{r-1}(H)`).

## Main declarations

- `Papers.arxiv_2410_01682.surplus_sum_induce_le`, `Papers.arxiv_2410_01682.surplus_induce_le`
- `Papers.arxiv_2410_01682.kCutCard_underlying_pred_eq_two_mul`,
  `Papers.arxiv_2410_01682.maxKCut_underlying_pred_eq_two_mul`,
  `Papers.arxiv_2410_01682.surplus_underlying_pred_eq_two_mul_surplus`,
  `Papers.arxiv_2410_01682.surplus_underlying_le_two_mul_surplus`,
  `Papers.arxiv_2410_01682.surplus_r_sub_one_le_two_mul_r_mul_surplus_r`,
  `Papers.arxiv_2410_01682.underlying_surplus_chain`,
  `Papers.arxiv_2410_01682.surplus_underlying_le_four_mul_r_mul_surplus`
- `Papers.arxiv_2410_01682.completeTripleFin3_surplus_values`,
  `Papers.arxiv_2410_01682.not_lemma_underlying_second_ineq_unrepaired`

## Source correspondence

- `main.tex`, Section 2.1 (lines 252–272):
  - `\label{lemma:surplus_sum}`: `surplus_sum_induce_le`, `surplus_induce_le`.
  - `\label{lemma:underlying}`: `surplus_r_sub_one_le_two_mul_r_mul_surplus_r`,
    `surplus_underlying_pred_eq_two_mul_surplus`, `surplus_underlying_le_two_mul_surplus`,
    `underlying_surplus_chain`, `surplus_underlying_le_four_mul_r_mul_surplus`,
    `not_lemma_underlying_second_ineq_unrepaired`.

## Formalization Notes

- In `main.tex` line 261 and lines
  269–271, the second inequality is stated as `\surp_{r-1}(H) \geq 2\surp_{r-1}(H')` from the
  claim `e_H(V_1,\dots,V_{r-1}) = 2 e_{H'}(V_1,\dots,V_{r-1})`. In fact every `(r-1)`-cut edge of
  `H` contains `2` cut `(r-1)`-edges of `H' = H.underlying (r - 1)`, so
  `e_{H'}(V_1,\dots,V_{r-1}) = 2 e_H(V_1,\dots,V_{r-1})` and
  `\surp_{r-1}(H') = 2\surp_{r-1}(H)` (`surplus_underlying_pred_eq_two_mul_surplus`). On
  `K_3^{(3)}`, `sp_2(H) = 1/4` whereas `sp_2(H') = 1/2`
  (`not_lemma_underlying_second_ineq_unrepaired`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2410_01682

/-! ### Shared Finite Cut Counting Helpers -/

section CutHelpers

lemma kCutCard_eq_sum_ite {V E : Type*} [DecidableEq E] (H : MultiHypergraph V E)
    (k : ℕ) (c : V → Fin k) :
    H.kCutCard k c = ∑ e ∈ H.edges, if e ∈ H.kCutEdges k c then 1 else 0 := by
  rw [MultiHypergraph.kCutCard_def, ← Finset.inter_eq_right.mpr (H.kCutEdges_subset_edges k c),
    ← Finset.filter_mem_eq_inter, Finset.card_filter]
  exact Finset.sum_congr rfl fun e he ↦ by simp [he]

lemma sum_kCutCard_eq_sum_filter {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) (k m : ℕ) (f : (H.verts → Fin m) → V → Fin k) :
    ∑ ω : H.verts → Fin m, H.kCutCard k (f ω) =
      ∑ e ∈ H.edges, #{ω : H.verts → Fin m | e ∈ H.kCutEdges k (f ω)} := by
  simp_rw [kCutCard_eq_sum_ite H k]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm

lemma sum_kCutCard_le_pow_mul_maxKCut {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (k m : ℕ) (f : (H.verts → Fin m) → V → Fin k) :
    ∑ ω : H.verts → Fin m, H.kCutCard k (f ω) ≤ m ^ #H.verts * H.maxKCut k :=
  (Finset.sum_le_sum fun ω _ ↦ H.kCutCard_le_maxKCut k (f ω)).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      smul_eq_mul])

lemma mem_kCutEdges_congr_inc {V E : Type*} {H : MultiHypergraph V E} {k : ℕ}
    {c₁ c₂ : V → Fin k} {e : E} (h : ∀ w ∈ H.inc e, c₁ w = c₂ w) :
    e ∈ H.kCutEdges k c₁ ↔ e ∈ H.kCutEdges k c₂ := by
  simp only [MultiHypergraph.mem_kCutEdges_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ exists_congr fun w ↦
    and_congr_right fun hw ↦ by rw [h w hw]

lemma card_verts_subtype_filter {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E)
    {T : Finset V} (hT : T ⊆ H.verts) : #{u : H.verts | u.1 ∈ T} = #T :=
  Finset.card_bij (fun u _ ↦ u.1) (fun _ hu ↦ (Finset.mem_filter.mp hu).2)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun v hv ↦
      ⟨⟨v, hT hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩

end CutHelpers

/-! ### Disjoint Induced `2`-Cut Surplus Superadditivity -/

section DisjointInduce

/-- For any `2`-uniform multi-hypergraph `G` and pairwise disjoint vertex subsets `S i ⊆ G.verts`
(`i ∈ s`), the `2`-cut surplus of `G` is at least the sum of the `2`-cut surpluses of the induced
subgraphs `G.induce (S i)`. -/
theorem surplus_sum_induce_le {ι V E : Type*} {G : MultiHypergraph V E} (hG : G.IsUniform 2)
    (s : Finset ι) (S : ι → Finset V) (hdisj : (s : Set ι).PairwiseDisjoint S)
    (hS : ∀ i ∈ s, S i ⊆ G.verts) :
    ∑ i ∈ s, (G.induce (S i)).surplus 2 2 ≤ G.surplus 2 2 :=
  MultiHypergraph.surplus_sum_induce_le hG s S hdisj hS

/-- Inducing a `2`-uniform multi-hypergraph `G` on `S ⊆ G.verts` does not increase `2`-surplus. -/
theorem surplus_induce_le {V E : Type*} {G : MultiHypergraph V E} (hG : G.IsUniform 2)
    {S : Finset V} (hS : S ⊆ G.verts) :
    (G.induce S).surplus 2 2 ≤ G.surplus 2 2 := by
  simpa using surplus_sum_induce_le hG ({()} : Finset Unit) (fun _ ↦ S)
    (fun _ _ _ _ h ↦ absurd (Subsingleton.elim _ _) h) (fun _ _ ↦ hS)

end DisjointInduce

/-! ### Underlying `(r - 1)`-Multigraphs & Erratum Counterexample -/

section Underlying

private lemma two_mul_stirlingSecond_pred {r : ℕ} (hr : 1 ≤ r) :
    2 * r.stirlingSecond (r - 1) = r * (r - 1) := by
  induction r with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m; · simp
    simp only [Nat.add_sub_cancel]
    rw [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_self, mul_one, mul_add,
      show 2 * (m + 1).stirlingSecond m = (m + 1) * m by simpa using ih (by omega)]
    ring

/-- Pigeonhole decomposition of an `r`-element vertex set mapped surjectively onto `Fin (r - 1)`. -/
private lemma exists_doubleton_fiber_of_surj {V : Type*} {s : Finset V} {r : ℕ}
    (hr : 2 ≤ r) (hs : #s = r) {c : V → Fin (r - 1)}
    (hsurj : ∀ i : Fin (r - 1), ∃ v ∈ s, c v = i) :
    ∃ i₀ : Fin (r - 1), #(s.filter fun v ↦ c v = i₀) = 2 ∧
      ∀ i : Fin (r - 1), i ≠ i₀ → #(s.filter fun v ↦ c v = i) = 1 := by
  classical
  let F : Fin (r - 1) → Finset V := fun i ↦ s.filter fun v ↦ c v = i
  have hpos : ∀ i, 1 ≤ #(F i) := fun i ↦ Finset.card_pos.mpr <|
    let ⟨v, hv, hcv⟩ := hsurj i; ⟨v, Finset.mem_filter.mpr ⟨hv, hcv⟩⟩
  have hsum : ∑ i : Fin (r - 1), #(F i) = r := by
    have hdisj : ((Finset.univ : Finset (Fin (r - 1))) : Set (Fin (r - 1))).PairwiseDisjoint F :=
      fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hvi hvj ↦
        hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
    rw [← Finset.card_biUnion hdisj, show Finset.univ.biUnion F = s by
      ext v; simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨c v, hv, rfl⟩⟩, hs]
  have hsub : ∑ i : Fin (r - 1), (#(F i) - 1) = 1 := by
    have hadd : ∑ i : Fin (r - 1), ((#(F i) - 1) + 1) = r := by
      rw [Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hpos i), hsum]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hadd; omega
  obtain ⟨i₀, _, hi₀_ne⟩ : ∃ i₀ ∈ (Finset.univ : Finset (Fin (r - 1))), #(F i₀) - 1 ≠ 0 := by
    by_contra! hall; have := Finset.sum_eq_zero hall; omega
  have hzero : ∀ i : Fin (r - 1), i ≠ i₀ → #(F i) - 1 = 0 := fun i hi ↦ by_contra fun hne ↦ by
    have := (Finset.sum_pair (f := fun j ↦ #(F j) - 1) hi.symm).symm.trans_le
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _)); omega
  refine ⟨i₀, ?_, fun i hi ↦ by have h1 := hpos i; have h2 := hzero i hi; change #(F i) = 1; omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.ne_of_mem_erase hi), add_zero] at hsub
  have hp0 := hpos i₀; change #(F i₀) = 2; omega

/-- Every `(r - 1)`-cut hyperedge of an `r`-uniform multi-hypergraph `H` (`r ≥ 2`) contains
exactly `2` edges of `H.underlying (r - 1)` cut by the same `(r - 1)`-coloring, while non-cut
hyperedges contain `0`. -/
theorem kCutCard_underlying_pred_eq_two_mul {V E : Type*} {H : MultiHypergraph V E} {r : ℕ}
    (hr : 2 ≤ r) (hH : H.IsUniform r) (c : V → Fin (r - 1)) :
    (H.underlying (r - 1)).kCutCard (r - 1) c = 2 * H.kCutCard (r - 1) c := by
  classical
  let H' := H.underlying (r - 1)
  let fib (e : E) : Finset (Finset V) :=
    ((H.inc e).powersetCard (r - 1)).filter fun f ↦ ∀ i : Fin (r - 1), ∃ v ∈ f, c v = i
  have hpart : H'.kCutEdges (r - 1) c = (H.kCutEdges (r - 1) c).biUnion fun e ↦
      (fib e).map ⟨fun f ↦ (e, f), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨e, f⟩
    simp only [H', fib, MultiHypergraph.mem_kCutEdges_iff, MultiHypergraph.mem_underlying_edges_iff,
      Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨fun ⟨⟨he, hfsub, hfcard⟩, hcut⟩ ↦ ?_,
      fun ⟨e', ⟨he', _⟩, f', ⟨⟨hfsub, hfcard⟩, hfcut⟩, hEq⟩ ↦ ?_⟩
    · have hp : (e, f) ∈ H'.edges :=
        MultiHypergraph.mem_underlying_edges_iff.mpr ⟨he, hfsub, hfcard⟩
      have hfcut : ∀ i : Fin (r - 1), ∃ v ∈ f, c v = i := by
        simpa only [H', MultiHypergraph.underlying_inc_of_mem hp] using hcut
      exact ⟨e, ⟨he, fun i ↦ let ⟨v, hv, hcv⟩ := hfcut i; ⟨v, hfsub hv, hcv⟩⟩,
        f, ⟨⟨hfsub, hfcard⟩, hfcut⟩, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact ⟨⟨he', hfsub, hfcard⟩, by
        rwa [MultiHypergraph.underlying_inc_of_mem
          (MultiHypergraph.mem_underlying_edges_iff.mpr ⟨he', hfsub, hfcard⟩)]⟩
  have hdisj : (H.kCutEdges (r - 1) c : Set E).PairwiseDisjoint fun e ↦
      (fib e).map ⟨fun f ↦ (e, f), fun _ _ h ↦ (Prod.mk.inj h).2⟩ :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
      rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨_, _, hEq⟩; exact hne (Prod.mk.inj hEq).1.symm
  have htwo : ∀ e ∈ H.kCutEdges (r - 1) c, #(fib e) = 2 := fun e he ↦ by
    obtain ⟨heH, hsurj⟩ := MultiHypergraph.mem_kCutEdges_iff.mp he
    have hcard_e := hH e heH
    obtain ⟨i₀, hi₀, hrest⟩ := exists_doubleton_fiber_of_surj hr hcard_e hsurj
    let F₀ := (H.inc e).filter fun v ↦ c v = i₀
    have hbij : #F₀ = #(fib e) := Finset.card_bij (fun u _ ↦ (H.inc e).erase u)
      (fun u hu ↦ by
        obtain ⟨hu_mem, hu_col⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hu_mem, hcard_e]⟩, fun i ↦ ?_⟩
        by_cases hi : i = i₀
        · subst hi
          obtain ⟨w, hw⟩ := Finset.card_pos.mp
            (show 0 < #(F₀.erase u) by rw [Finset.card_erase_of_mem hu, hi₀]; decide)
          obtain ⟨hwu, hwF⟩ := Finset.mem_erase.mp hw
          exact ⟨w, Finset.mem_erase.mpr ⟨hwu, (Finset.mem_filter.mp hwF).1⟩,
            (Finset.mem_filter.mp hwF).2⟩
        · obtain ⟨w, hw, hcw⟩ := hsurj i
          exact ⟨w, Finset.mem_erase.mpr ⟨fun hEq ↦ hi (hcw ▸ hEq ▸ hu_col), hw⟩, hcw⟩)
      (fun u₁ hu₁ _ _ hEq ↦ by_contra fun hne ↦
        (Finset.mem_erase.mp (hEq ▸ Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hu₁).1⟩)).1
          rfl)
      (fun f hf ↦ by
        obtain ⟨hfpow, hfcut⟩ := Finset.mem_filter.mp hf
        obtain ⟨hfsub, hfcard⟩ := Finset.mem_powersetCard.mp hfpow
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (show #(H.inc e \ f) = 1 by
          rw [Finset.card_sdiff_of_subset hfsub, hcard_e, hfcard]; omega)
        obtain ⟨hu_inc, hu_notf⟩ := Finset.mem_sdiff.mp (hu_eq ▸ Finset.mem_singleton_self u)
        refine ⟨u, Finset.mem_filter.mpr ⟨hu_inc, by_contra fun hci ↦ ?_⟩, by
          ext x; simp only [Finset.mem_erase]
          exact ⟨fun ⟨hxu, hx⟩ ↦ by_contra fun hnf ↦
              hxu (Finset.mem_singleton.mp (hu_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hnf⟩)),
            fun hxf ↦ ⟨fun hEq ↦ hu_notf (hEq ▸ hxf), hfsub hxf⟩⟩⟩
        obtain ⟨w, hwf, hcw⟩ := hfcut (c u)
        have hle1 := hrest (c u) hci
        have h2 : 2 ≤ #((H.inc e).filter fun v ↦ c v = c u) :=
          (Finset.card_pair (fun hEq : w = u ↦ hu_notf (hEq ▸ hwf))).symm.trans_le
            (Finset.card_le_card (Finset.insert_subset_iff.mpr
              ⟨Finset.mem_filter.mpr ⟨hfsub hwf, hcw⟩,
               Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hu_inc, rfl⟩)⟩))
        omega)
    rw [← hbij, hi₀]
  rw [MultiHypergraph.kCutCard_def, MultiHypergraph.kCutCard_def, hpart, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun e he ↦ (Finset.card_map _).trans (htwo e he),
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- Exact Max-`(r - 1)`-Cut identity for `H.underlying (r - 1)` (`r ≥ 2`). -/
theorem maxKCut_underlying_pred_eq_two_mul {V E : Type*} {H : MultiHypergraph V E} {r : ℕ}
    (hr : 2 ≤ r) (hH : H.IsUniform r) :
    (H.underlying (r - 1)).maxKCut (r - 1) = 2 * H.maxKCut (r - 1) := by
  have hk : 0 < r - 1 := by omega
  refine le_antisymm ((H.underlying (r - 1)).maxKCut_le_iff hk |>.mpr fun c ↦ ?_) ?_
  · rw [kCutCard_underlying_pred_eq_two_mul hr hH c]
    exact Nat.mul_le_mul_left 2 (H.kCutCard_le_maxKCut (r - 1) c)
  · obtain ⟨c, hc⟩ := H.exists_kCutCard_eq_maxKCut (k := r - 1) hk
    rw [← hc, ← kCutCard_underlying_pred_eq_two_mul hr hH c]
    exact (H.underlying (r - 1)).kCutCard_le_maxKCut (r - 1) c

/-- Exact `(r - 1)`-cut surplus identity `(H.underlying (r - 1)).surplus (r - 1) (r - 1) =
2 * H.surplus r (r - 1)` (`r ≥ 2`). -/
theorem surplus_underlying_pred_eq_two_mul_surplus {V E : Type*} {H : MultiHypergraph V E}
    {r : ℕ} (hr : 2 ≤ r) (hH : H.IsUniform r) :
    (H.underlying (r - 1)).surplus (r - 1) (r - 1) = 2 * H.surplus r (r - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  simp only [show m + 2 - 1 = m + 1 by omega]
  have hmax : ((H.underlying (m + 1)).maxKCut (m + 1) : ℝ) = 2 * (H.maxKCut (m + 1) : ℝ) := by
    exact_mod_cast maxKCut_underlying_pred_eq_two_mul (by omega) hH
  have hedges : (#(H.underlying (m + 1)).edges : ℝ) = ((m + 2 : ℕ) : ℝ) * (#H.edges : ℝ) := by
    have h1 := MultiHypergraph.card_edges_underlying_of_isUniform hH (m + 1)
    rw [Nat.choose_succ_self_right (m + 1)] at h1; exact_mod_cast h1
  set s : ℝ := ((m + 2).stirlingSecond (m + 1) : ℝ)
  have hstirl : 2 * s = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    dsimp only [s]; exact_mod_cast two_mul_stirlingSecond_pred (r := m + 2) (by omega)
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [MultiHypergraph.surplus_def, MultiHypergraph.surplus_def, hmax, hedges,
    Nat.stirlingSecond_self, Nat.cast_one, one_mul, pow_succ ((m + 1 : ℕ) : ℝ) (m + 1)]
  have hcoef : 2 * (s * ((m + 1).factorial : ℝ) /
        (((m + 1 : ℕ) : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ))) =
      (((m + 1).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1)) * ((m + 2 : ℕ) : ℝ) := by
    rw [show 2 * (s * ((m + 1).factorial : ℝ) / (((m + 1 : ℕ) : ℝ) ^ (m + 1) *
        ((m + 1 : ℕ) : ℝ))) = (2 * s) * ((m + 1).factorial : ℝ) /
        (((m + 1 : ℕ) : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)) by ring, hstirl]
    field_simp [hm1_ne, pow_ne_zero (m + 1) hm1_ne]
  linarith [congrArg (· * (#H.edges : ℝ)) hcoef]

/-- Repaired second inequality `(H.underlying (r - 1)).surplus (r - 1) (r - 1) ≤
2 * H.surplus r (r - 1)` for `r ≥ 3` and `r`-uniform `H`. -/
theorem surplus_underlying_le_two_mul_surplus {V E : Type*} {H : MultiHypergraph V E} {r : ℕ}
    (hr : 3 ≤ r) (hH : H.IsUniform r) :
    (H.underlying (r - 1)).surplus (r - 1) (r - 1) ≤ 2 * H.surplus r (r - 1) :=
  (surplus_underlying_pred_eq_two_mul_surplus (by omega) hH).le

private lemma pow_pred_le_four_mul_sub_one_pow {r : ℕ} (hr : 2 ≤ r) :
    (r : ℝ) ^ (r - 1) ≤ 4 * ((r - 1 : ℕ) : ℝ) ^ (r - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  simp only [show m + 2 - 1 = m + 1 by omega]
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_eq : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) = (1 : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 := by
    rw [show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    field_simp [hm_pos.ne']; ring
  have hstep1 : (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤ Real.exp 1 := by
    calc (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)
        = ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) + 1) ^ (m + 1) := by rw [hdiv_eq]
      _ ≤ (Real.exp ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) :=
            pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp [hm_pos.ne']
  rw [div_pow] at hstep1
  exact (div_le_iff₀ (pow_pos hm_pos _)).mp
    (hstep1.trans (le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))))

/-- Random color-splitting bound `H.surplus r (r - 1) ≤ 2 * (r : ℝ) * H.surplus r r` (`r ≥ 3`). -/
theorem surplus_r_sub_one_le_two_mul_r_mul_surplus_r {V E : Type*} {H : MultiHypergraph V E}
    {r : ℕ} (hr : 3 ≤ r) (hH : H.IsUniform r) :
    H.surplus r (r - 1) ≤ 2 * (r : ℝ) * H.surplus r r := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq E := Classical.decEq E
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  simp only [show m + 3 - 1 = m + 2 by omega]
  by_cases hEdges : #H.edges = 0
  · simp [MultiHypergraph.surplus_def, hEdges,
      Nat.eq_zero_of_le_zero ((H.maxKCut_le_card_edges (m + 2)).trans_eq hEdges),
      Nat.eq_zero_of_le_zero ((H.maxKCut_le_card_edges (m + 3)).trans_eq hEdges)]
  obtain ⟨c₀, hc₀⟩ := H.exists_kCutCard_eq_maxKCut (k := m + 2) (by omega)
  let col : (H.verts → Fin (m + 3)) → V → Fin (m + 3) := fun b v ↦
    if hv : v ∈ H.verts then
      (if b ⟨v, hv⟩ = 0 then Fin.last (m + 2) else (c₀ v).castSucc)
    else 0
  have hcol_cast : ∀ {b : H.verts → Fin (m + 3)} {v : V} (hvV : v ∈ H.verts) {i : Fin (m + 2)},
      col b v = i.castSucc ↔ b ⟨v, hvV⟩ ≠ 0 ∧ c₀ v = i := fun {b v} hvV {i} ↦ by
    dsimp only [col]; simp only [hvV, ↓reduceDIte]
    by_cases hz : b ⟨v, hvV⟩ = 0 <;> simp [hz, (Fin.castSucc_ne_last i).symm, Fin.castSucc_inj]
  have hcol_last : ∀ {b : H.verts → Fin (m + 3)} {v : V} (hvV : v ∈ H.verts),
      col b v = Fin.last (m + 2) ↔ b ⟨v, hvV⟩ = 0 := fun {b v} hvV ↦ by
    dsimp only [col]; simp only [hvV, ↓reduceDIte]
    by_cases hz : b ⟨v, hvV⟩ = 0 <;> simp [hz, Fin.castSucc_ne_last]
  have hcount : ∀ e ∈ H.edges, #{b : H.verts → Fin (m + 3) | e ∈ H.kCutEdges (m + 3) (col b)} =
      if e ∈ H.kCutEdges (m + 2) c₀ then 2 * (m + 2) ^ (m + 2) * (m + 3) ^ (#H.verts - (m + 3))
      else 0 := fun e he ↦ by
    by_cases he_cut : e ∈ H.kCutEdges (m + 2) c₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd he_cut h]
      obtain ⟨_, hsurj⟩ := MultiHypergraph.mem_kCutEdges_iff.mp he_cut
      have hcard_e := hH e he
      obtain ⟨i₀, hi₀, hrest⟩ :=
        exists_doubleton_fiber_of_surj (r := m + 3) (by omega) hcard_e hsurj
      let S : Finset H.verts := Finset.univ.filter fun u ↦ u.1 ∈ H.inc e
      have hScard : #S = m + 3 :=
        (card_verts_subtype_filter H (H.inc_subset_verts he)).trans hcard_e
      let F₀S : Finset H.verts := S.filter fun u ↦ c₀ u.1 = i₀
      have hF₀S_card : #F₀S = 2 := by
        have hF_eq : F₀S = Finset.univ.filter fun u : H.verts ↦
            u.1 ∈ (H.inc e).filter (fun v ↦ c₀ v = i₀) := by ext u; simp [F₀S, S]
        exact (congrArg Finset.card hF_eq).trans ((card_verts_subtype_filter H
          ((Finset.filter_subset _ _).trans (H.inc_subset_verts he))).trans hi₀)
      obtain ⟨x₁, x₂, hx12, hF₀S_eq⟩ := Finset.card_eq_two.mp hF₀S_card
      have hx₁F : x₁ ∈ F₀S := hF₀S_eq ▸ Finset.mem_insert_self x₁ {x₂}
      have hx₂F : x₂ ∈ F₀S := hF₀S_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)
      let NZ : Finset (Fin (m + 3)) := Finset.univ.erase 0
      let box (x₀ : H.verts) : Finset (H.verts → Fin (m + 3)) :=
        Fintype.piFinset fun u ↦ if u = x₀ then {0} else if u ∈ S then NZ else Finset.univ
      have hbox_card : ∀ x₀ ∈ S,
          #(box x₀) = (m + 2) ^ (m + 2) * (m + 3) ^ (#H.verts - (m + 3)) := fun x₀ hx₀ ↦ by
        have hNZ : #NZ = m + 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        have hterm : ∀ u : H.verts,
            #(if u = x₀ then ({0} : Finset (Fin (m + 3))) else if u ∈ S then NZ else Finset.univ) =
              if u ∈ S then (if u = x₀ then 1 else m + 2) else m + 3 := fun u ↦ by
          by_cases hu : u = x₀; · subst hu; simp [hx₀]
          by_cases huS : u ∈ S <;> simp [hu, huS, hNZ]
        have hprodS : (∏ u ∈ S, if u = x₀ then 1 else m + 2) = (m + 2) ^ (m + 2) := by
          rw [← Finset.mul_prod_erase S _ hx₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul,
            Finset.prod_congr rfl fun u hu ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hu).1,
            Finset.prod_const, Finset.card_erase_of_mem hx₀, hScard,
            show m + 3 - 1 = m + 2 by omega]
        rw [Fintype.card_piFinset, Finset.prod_congr rfl fun u _ ↦ hterm u, Finset.prod_ite,
          Finset.filter_not, show (Finset.univ.filter fun u : H.verts ↦ u ∈ S) = S by ext u; simp,
          hprodS, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S),
          Finset.card_univ, Fintype.card_coe, hScard]
      have hdisj_b : Disjoint (box x₁) (box x₂) := Finset.disjoint_left.mpr fun b hb1 hb2 ↦ by
        have h1 : b x₁ = 0 := by simpa [box] using Fintype.mem_piFinset.mp hb1 x₁
        have h2 : b x₁ ∈ NZ := by
          simpa [box, hx12, (Finset.mem_filter.mp hx₁F).1] using Fintype.mem_piFinset.mp hb2 x₁
        exact (Finset.mem_erase.mp h2).1 h1
      have hset_eq : (Finset.univ.filter fun b : H.verts → Fin (m + 3) ↦
          e ∈ H.kCutEdges (m + 3) (col b)) = box x₁ ∪ box x₂ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, box,
          Fintype.mem_piFinset, MultiHypergraph.mem_kCutEdges_iff]
        refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun hbox ↦ ⟨he, fun j ↦ ?_⟩⟩
        · have hnotF₀ : ∀ u ∈ S, u ∉ F₀S → b u ≠ 0 := fun u huS huF h0 ↦ by
            obtain ⟨v, hv, hcv⟩ := hall (c₀ u.1).castSucc
            obtain ⟨hv_nz, hcv_eq⟩ := (hcol_cast (H.inc_subset_verts he hv)).mp hcv
            obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (hrest (c₀ u.1)
              (fun hc ↦ huF (Finset.mem_filter.mpr ⟨huS, hc⟩)))
            have h1 : v ∈ (H.inc e).filter (c₀ · = c₀ u.1) := Finset.mem_filter.mpr ⟨hv, hcv_eq⟩
            have h2 : u.1 ∈ (H.inc e).filter (c₀ · = c₀ u.1) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huS).2, rfl⟩
            rw [hw_eq, Finset.mem_singleton] at h1 h2
            exact hv_nz ((congrArg b (Subtype.ext (h1.trans h2.symm))).trans h0)
          obtain ⟨vL, hvL, hcvL⟩ := hall (Fin.last (m + 2))
          have hvLV := H.inc_subset_verts he hvL
          have hz₀_0 : b ⟨vL, hvLV⟩ = 0 := (hcol_last hvLV).mp hcvL
          have hz₀F : (⟨vL, hvLV⟩ : H.verts) ∈ F₀S := by_contra fun hnf ↦
            hnotF₀ ⟨vL, hvLV⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvL⟩) hnf hz₀_0
          obtain ⟨vi, hvi, hcvi⟩ := hall i₀.castSucc
          have hviV := H.inc_subset_verts he hvi
          obtain ⟨hy₀_nz, hcvi_eq⟩ := (hcol_cast hviV).mp hcvi
          have hy₀F : (⟨vi, hviV⟩ : H.verts) ∈ F₀S := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩, hcvi_eq⟩
          rw [hF₀S_eq, Finset.mem_insert, Finset.mem_singleton] at hz₀F hy₀F
          have hbox_mem : ∀ a c : H.verts, F₀S = {a, c} → b a = 0 → b c ≠ 0 →
              ∀ u : H.verts, b u ∈ if u = a then {0} else if u ∈ S then NZ else Finset.univ :=
            fun a c hFac ha0 hcnz u ↦ by
              by_cases hua : u = a; · subst hua; simp [ha0]
              by_cases huS : u ∈ S
              · simp only [hua, huS, ↓reduceIte, NZ, Finset.mem_erase, Finset.mem_univ, and_true]
                by_cases huF : u ∈ F₀S
                · rw [hFac, Finset.mem_insert, Finset.mem_singleton] at huF
                  rcases huF with rfl | rfl; · exact absurd rfl hua
                  exact hcnz
                · exact hnotF₀ u huS huF
              · simp [hua, huS]
          rcases hz₀F with hz | hz <;> rcases hy₀F with hy | hy
          · exact absurd (by rw [hy, ← hz]; exact hz₀_0) hy₀_nz
          · exact Or.inl (hbox_mem x₁ x₂ hF₀S_eq (hz ▸ hz₀_0) (hy ▸ hy₀_nz))
          · exact Or.inr (hbox_mem x₂ x₁ (Finset.pair_comm x₁ x₂ ▸ hF₀S_eq) (hz ▸ hz₀_0)
              (hy ▸ hy₀_nz))
          · exact absurd (by rw [hy, ← hz]; exact hz₀_0) hy₀_nz
        · have hwlog : ∀ x₀ y₀ : H.verts, x₀ ≠ y₀ → x₀ ∈ F₀S → y₀ ∈ F₀S →
              (∀ u, b u ∈ if u = x₀ then {0} else if u ∈ S then NZ else Finset.univ) →
              ∃ v ∈ H.inc e, col b v = j := fun x₀ y₀ hxy hxF hyF hb ↦ by
            have hbx₀ : b x₀ = 0 := Finset.mem_singleton.mp (by simpa using hb x₀)
            have hyS : y₀ ∈ S := (Finset.mem_filter.mp hyF).1
            have hby₀ : b y₀ ≠ 0 := by simpa [hxy.symm, hyS, NZ] using hb y₀
            refine Fin.lastCases ⟨x₀.1, (Finset.mem_filter.mp (Finset.mem_filter.mp hxF).1).2,
              (hcol_last x₀.2).mpr hbx₀⟩ (fun i ↦ ?_) j
            by_cases hi : i = i₀
            · subst hi
              exact ⟨y₀.1, (Finset.mem_filter.mp hyS).2,
                (hcol_cast y₀.2).mpr ⟨hby₀, (Finset.mem_filter.mp hyF).2⟩⟩
            · obtain ⟨v, hv, hcv⟩ := hsurj i; have hvV := H.inc_subset_verts he hv
              have hux : (⟨v, hvV⟩ : H.verts) ≠ x₀ := fun hEq ↦ hi (hcv.symm.trans
                ((congrArg (fun z : H.verts ↦ c₀ z.1) hEq).trans (Finset.mem_filter.mp hxF).2))
              exact ⟨v, hv, (hcol_cast hvV).mpr ⟨by
                simpa [hux, show (⟨v, hvV⟩ : H.verts) ∈ S from
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, NZ] using hb ⟨v, hvV⟩, hcv⟩⟩
          exact hbox.elim (hwlog x₁ x₂ hx12 hx₁F hx₂F) (hwlog x₂ x₁ hx12.symm hx₂F hx₁F)
      rw [hset_eq, Finset.card_union_of_disjoint hdisj_b,
        hbox_card x₁ (Finset.mem_filter.mp hx₁F).1, hbox_card x₂ (Finset.mem_filter.mp hx₂F).1]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he_cut, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro b hb; rw [Finset.mem_filter, MultiHypergraph.mem_kCutEdges_iff] at hb
      refine he_cut (MultiHypergraph.mem_kCutEdges_iff.mpr ⟨he, fun i ↦ ?_⟩)
      obtain ⟨v, hv, hcv⟩ := hb.2.2 i.castSucc
      exact ⟨v, hv, ((hcol_cast (H.inc_subset_verts he hv)).mp hcv).2⟩
  have hle_max_nat : 2 * (m + 2) ^ (m + 2) * (m + 3) ^ (#H.verts - (m + 3)) * H.maxKCut (m + 2) ≤
      (m + 3) ^ #H.verts * H.maxKCut (m + 3) := by
    rw [← show ∑ b : H.verts → Fin (m + 3), H.kCutCard (m + 3) (col b) =
        2 * (m + 2) ^ (m + 2) * (m + 3) ^ (#H.verts - (m + 3)) * H.maxKCut (m + 2) by
      rw [sum_kCutCard_eq_sum_filter H (m + 3) (m + 3) col, Finset.sum_congr rfl hcount,
        ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (H.kCutEdges_subset_edges (m + 2) c₀),
        ← MultiHypergraph.kCutCard_def, hc₀, mul_comm]]
    exact sum_kCutCard_le_pow_mul_maxKCut H (m + 3) (m + 3) col
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hEdges)
  have hr_le_n : m + 3 ≤ #H.verts := by
    rw [← hH e₀ he₀]; exact Finset.card_le_card (H.inc_subset_verts he₀)
  have hle_real : (2 : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (m + 2) *
      ((m + 3 : ℕ) : ℝ) ^ (#H.verts - (m + 3)) * (H.maxKCut (m + 2) : ℝ) ≤
      ((m + 3 : ℕ) : ℝ) ^ #H.verts * (H.maxKCut (m + 3) : ℝ) := by exact_mod_cast hle_max_nat
  have hpow_split : ((m + 3 : ℕ) : ℝ) ^ #H.verts =
      ((m + 3 : ℕ) : ℝ) ^ (#H.verts - (m + 3)) * ((m + 3 : ℕ) : ℝ) ^ (m + 3) := by
    rw [← pow_add, Nat.sub_add_cancel hr_le_n]
  have hr_pow_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) ^ (m + 3) := by positivity
  have hcut_scaled : (2 : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (m + 2) * (H.maxKCut (m + 2) : ℝ) ≤
      ((m + 3 : ℕ) : ℝ) ^ (m + 3) * (H.maxKCut (m + 3) : ℝ) := by
    nlinarith [hle_real, hpow_split, show (0 : ℝ) < ((m + 3 : ℕ) : ℝ) ^ (#H.verts - (m + 3)) by
      positivity]
  have hstirl : 2 * ((m + 3).stirlingSecond (m + 2) : ℝ) =
      ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_stirlingSecond_pred (r := m + 3) (by omega)
  have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp_match : (2 : ℝ) * (((m + 2 : ℕ) : ℝ) ^ (m + 2) *
      ((((m + 3).stirlingSecond (m + 2) : ℝ) * ((m + 2).factorial : ℝ) /
        ((m + 2 : ℕ) : ℝ) ^ (m + 3)) * (#H.edges : ℝ))) =
      ((m + 3 : ℕ) : ℝ) ^ (m + 3) * ((((m + 3).stirlingSecond (m + 3) : ℝ) *
        ((m + 3).factorial : ℝ) / ((m + 3 : ℕ) : ℝ) ^ (m + 3)) * (#H.edges : ℝ)) := by
    rw [Nat.stirlingSecond_self, Nat.cast_one, one_mul, pow_succ ((m + 2 : ℕ) : ℝ) (m + 2),
      Nat.factorial_succ (m + 2), Nat.cast_mul,
      show (2 : ℝ) * (((m + 2 : ℕ) : ℝ) ^ (m + 2) * ((((m + 3).stirlingSecond (m + 2) : ℝ) *
        ((m + 2).factorial : ℝ) / (((m + 2 : ℕ) : ℝ) ^ (m + 2) * ((m + 2 : ℕ) : ℝ))) *
        (#H.edges : ℝ))) = (2 * ((m + 3).stirlingSecond (m + 2) : ℝ)) *
        ((m + 2).factorial : ℝ) * (#H.edges : ℝ) / ((m + 2 : ℕ) : ℝ) by
          field_simp [hm2_ne, pow_ne_zero (m + 2) hm2_ne], hstirl]
    field_simp [hm2_ne, hr_pow_pos.ne']
  have hsurp_cr : (2 : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (m + 2) * H.surplus (m + 3) (m + 2) ≤
      ((m + 3 : ℕ) : ℝ) ^ (m + 3) * H.surplus (m + 3) (m + 3) := by
    rw [MultiHypergraph.surplus_def, MultiHypergraph.surplus_def]
    linarith [hcut_scaled, hexp_match]
  have hpow4 : ((m + 3 : ℕ) : ℝ) ^ (m + 2) ≤ 4 * ((m + 2 : ℕ) : ℝ) ^ (m + 2) := by
    simpa using pow_pred_le_four_mul_sub_one_pow (r := m + 3) (by omega)
  have hstep : ((m + 3 : ℕ) : ℝ) ^ (m + 2) * H.surplus (m + 3) (m + 2) ≤
      2 * ((m + 3 : ℕ) : ℝ) ^ (m + 3) * H.surplus (m + 3) (m + 3) := by
    nlinarith [mul_le_mul_of_nonneg_right hpow4
      (MultiHypergraph.surplus_nonneg (k := m + 2) hH (by omega)), hsurp_cr]
  rw [pow_succ ((m + 3 : ℕ) : ℝ) (m + 2)] at hstep
  nlinarith [hstep, show (0 : ℝ) < ((m + 3 : ℕ) : ℝ) ^ (m + 2) by positivity]

/-- Combined repaired surplus chain for `r ≥ 3` and `r`-uniform `H`. -/
theorem underlying_surplus_chain {V E : Type*} {H : MultiHypergraph V E} {r : ℕ}
    (hr : 3 ≤ r) (hH : H.IsUniform r) :
    H.surplus r (r - 1) ≤ 2 * (r : ℝ) * H.surplus r r ∧
      (H.underlying (r - 1)).surplus (r - 1) (r - 1) ≤ 2 * H.surplus r (r - 1) :=
  ⟨surplus_r_sub_one_le_two_mul_r_mul_surplus_r hr hH,
    surplus_underlying_le_two_mul_surplus hr hH⟩

/-- Direct step `(H.underlying (r - 1)).surplus (r - 1) (r - 1) ≤ 4 * (r : ℝ) * H.surplus r r`
(`r ≥ 3`). -/
theorem surplus_underlying_le_four_mul_r_mul_surplus {V E : Type*} {H : MultiHypergraph V E}
    {r : ℕ} (hr : 3 ≤ r) (hH : H.IsUniform r) :
    (H.underlying (r - 1)).surplus (r - 1) (r - 1) ≤ 4 * (r : ℝ) * H.surplus r r := by
  have ⟨h1, h2⟩ := underlying_surplus_chain hr hH; linarith

/-- Every `r`-uniform multi-hypergraph (`r ≥ 1`) has at most as many edges as its `(r - 1)`-shadow.
-/
lemma card_edges_le_underlying_pred {V E : Type*} {H : MultiHypergraph V E} {r : ℕ}
    (hr : 1 ≤ r) (hH : H.IsUniform r) : #H.edges ≤ #(H.underlying (r - 1)).edges := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hc := MultiHypergraph.card_edges_underlying_of_isUniform hH m
  rw [Nat.add_sub_cancel, hc, Nat.choose_succ_self_right m]
  exact Nat.le_mul_of_pos_left _ (by omega)

/-- Explicit witness values on `H := MultiHypergraph.completeTripleFin3` (`K_3^{(3)}`, `r = 3`). -/
theorem completeTripleFin3_surplus_values :
    MultiHypergraph.completeTripleFin3.IsUniform 3 ∧
      MultiHypergraph.completeTripleFin3.surplus 3 2 = 1 / 4 ∧
      (MultiHypergraph.completeTripleFin3.underlying 2).surplus 2 2 = 1 / 2 :=
  ⟨TauCeti.UniformHypergraph.isUniform_toMultiHypergraph _,
    MultiHypergraph.exists_maxCut_witnesses.2.2.2.2.2.1,
    MultiHypergraph.exists_maxCut_witnesses.2.2.2.2.2.2.2.2.2.2.1⟩

/-- On `K_3^{(3)}` (`MultiHypergraph.completeTripleFin3`, `r = 3`), `H.surplus 3 2 = 1 / 4` whereas
`(H.underlying 2).surplus 2 2 = 1 / 2`, refuting `2 * H'.surplus 2 2 ≤ H.surplus 3 2`. -/
theorem not_lemma_underlying_second_ineq_unrepaired :
    ¬ (2 * (MultiHypergraph.completeTripleFin3.underlying 2).surplus 2 2 ≤
        MultiHypergraph.completeTripleFin3.surplus 3 2) := by
  obtain ⟨_, h1, h2⟩ := completeTripleFin3_surplus_values; rw [h1, h2]; norm_num

end Underlying

end Papers.arxiv_2410_01682
