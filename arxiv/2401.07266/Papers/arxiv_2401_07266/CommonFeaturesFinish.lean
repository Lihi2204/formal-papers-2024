module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07266.CommonFeaturesDegree

/-!
# Common Features of Spectral Extremal Graphs: `E = ∅` and Proposition 2.2

Final part of Section 2.2 of Byrne, Desai, and Tait (`arXiv:2401.07266`, `main2.tex`,
lines 241–242 and 372–402): `CommonCaseSetup`, `joinInduceComplIso`, `rewireSet`, Lemma 2.12
(`exceptional_set_empty`), Proposition 2.2 (`exists_common_spex_partition`,
`completeBipartiteGraph_isContained_of_isGraphInSPEX`, `eventually_spexFamily_exists_left_part`,
`eventually_spexFamily_contains_completeBipartite`), and Theorem 1.1 Case (a) (`spexFamily_case_a`).
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Unified Case Setup for Theorem 1.1 (a)–(f) and Join Decomposition -/

/-- Unified case disjunction covering branches (a)–(f) of Theorem 1.1 (`\label{Thm big ex spex}`,
`main2.tex` lines 112–119) for Section 2.2 (`\label{common result}`). -/
def CommonCaseSetup (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (k : ℕ) : Prop :=
  (∀ᶠ n in Filter.atTop, IsGraphInEXContains
      (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
      (completeBipartiteGraph (Fin k) (Fin (n - k)))) ∨
  (∀ᶠ n in Filter.atTop, IsGraphInEXContains
      (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
      ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∨
  (∀ᶠ n in Filter.atTop, IsGraphInEXContains
      (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
      (joinTopEdgeBot k (n - k))) ∨
  (ℱ.Finite ∧ ∀ᶠ n in Filter.atTop,
      FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (n - k))))

theorem commonCaseSetup_def (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (k : ℕ) :
    CommonCaseSetup ℱ k =
      ((∀ᶠ n in Filter.atTop, IsGraphInEXContains
          (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
          (completeBipartiteGraph (Fin k) (Fin (n - k)))) ∨
      (∀ᶠ n in Filter.atTop, IsGraphInEXContains
          (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
          ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∨
      (∀ᶠ n in Filter.atTop, IsGraphInEXContains
          (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
          (joinTopEdgeBot k (n - k))) ∨
      (ℱ.Finite ∧ ∀ᶠ n in Filter.atTop,
          FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (n - k))))) := by rfl

/-- Cases (d), (e), and (f) of Theorem 1.1 (`ℱ.Finite` and `K_k + X_n ∈ EX^{K_{k, n - k}}(n, ℱ)`
eventually) satisfy `CommonCaseSetup ℱ k`. -/
theorem CommonCaseSetup.of_join_finite {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ}
    (hfin : ℱ.Finite) (X : ∀ n : ℕ, SimpleGraph (Fin (n - k)))
    (hex : ∀ᶠ n in Filter.atTop, IsGraphInEXContains
      (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
      ((⊤ : SimpleGraph (Fin k)).join (X n))) : CommonCaseSetup ℱ k := by
  classical
  exact Or.inr (Or.inr (Or.inr ⟨hfin, hex.mono fun n hn ↦
    (isGraphInEXContains_iff.mp hn).2.1.of_le (completeBipartiteGraph_le_join_top k (X n))⟩))

/-- Every branch of `CommonCaseSetup ℱ k` implies eventual `ℱ`-freeness of `K_{k, n - k}`. -/
theorem CommonCaseSetup.eventually_familyFree_completeBipartite
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (h : CommonCaseSetup ℱ k) :
    ∀ᶠ n in Filter.atTop, FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (n - k))) := by
  classical
  rcases h with ha | hb | hc | ⟨_, hdef⟩
  · exact ha.mono fun _ hn ↦ (isGraphInEXContains_iff.mp hn).2.1
  · exact hb.mono fun _ hn ↦
      (isGraphInEXContains_iff.mp hn).2.1.of_le (completeBipartiteGraph_le_join_top k ⊥)
  · exact hc.mono fun _ hn ↦ (isGraphInEXContains_iff.mp hn).2.1.of_le
      (completeBipartiteGraph_le_join_top k (edgePlusBot (_ - k)))
  · exact hdef

/-- When every vertex in `L'` is adjacent to every vertex outside `L'`, `G` is canonically
isomorphic to `(G.induce L').join (G.induce (Finset.univ \ L'))`. -/
def joinInduceComplIso {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L' : Finset V) (hadj : ∀ u ∈ L', ∀ w ∉ L', G.Adj u w) :
    (G.induce (L' : Set V)).join (G.induce ((Finset.univ \ L' : Finset V) : Set V)) ≃g G where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v := if hv : v ∈ L' then .inl ⟨v, hv⟩
    else .inr ⟨v, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)⟩
  left_inv x := by
    rcases x with u | w
    · simp [Finset.mem_coe.mp u.2]
    · simp [(Finset.mem_sdiff.mp (Finset.mem_coe.mp w.2)).2]
  right_inv v := by by_cases hv : v ∈ L' <;> simp [hv]
  map_rel_iff' := by
    rintro (u | w) (u' | w')
    · rfl
    · simp [hadj u.1 (Finset.mem_coe.mp u.2) w'.1 (Finset.mem_sdiff.mp (Finset.mem_coe.mp w'.2)).2]
    · simp [(hadj u'.1 (Finset.mem_coe.mp u'.2) w.1
        (Finset.mem_sdiff.mp (Finset.mem_coe.mp w.2)).2).symm]
    · rfl

private def induceUnionJoinIso {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {A B : Finset V} (hdisj : Disjoint A B) (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    (G.induce (A : Set V)).join (G.induce (B : Set V)) ≃g
      G.induce ((A ∪ B : Finset V) : Set V) where
  toFun := Sum.elim (fun a ↦ ⟨a.1, Finset.mem_coe.mpr (Finset.mem_union_left B a.2)⟩)
    (fun b ↦ ⟨b.1, Finset.mem_coe.mpr (Finset.mem_union_right A b.2)⟩)
  invFun x := if hx : x.1 ∈ A then .inl ⟨x.1, hx⟩ else .inr ⟨x.1, by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp x.2) with hA | hB
    · exact absurd hA hx
    · exact hB⟩
  left_inv x := by
    rcases x with a | b
    · simp [Finset.mem_coe.mp a.2]
    · simp [Finset.disjoint_right.mp hdisj (Finset.mem_coe.mp b.2)]
  right_inv x := by by_cases hx : x.1 ∈ A <;> simp [hx]
  map_rel_iff' := by
    rintro (a | b) (a' | b')
    · rfl
    · simp [hadj a.1 a.2 b'.1 b'.2]
    · simp [(hadj a'.1 a'.2 b.1 b.2).symm]
    · rfl

private def joinIsoCongr {A₁ B₁ A₂ B₂ : Type*} {G₁ : SimpleGraph A₁} {H₁ : SimpleGraph B₁}
    {G₂ : SimpleGraph A₂} {H₂ : SimpleGraph B₂} (eA : G₁ ≃g G₂) (eB : H₁ ≃g H₂) :
    G₁.join H₁ ≃g G₂.join H₂ where
  toEquiv := eA.toEquiv.sumCongr eB.toEquiv
  map_rel_iff' := by
    rintro (a | b) (a' | b')
    · exact eA.map_rel_iff
    · simp
    · simp
    · exact eB.map_rel_iff

/-! ### 2. Vertex-Set Rewiring and Rayleigh Strict Inequality -/

/-- Rewiring of `S ⊆ V` toward `L'`: vertices in `S` become an independent set adjacent to all of
`L' \ S` and to nothing outside `L'`, while adjacencies outside `S` remain those of `G`. -/
def rewireSet {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L' S : Finset V) :
    SimpleGraph V where
  Adj a b :=
    if a ∈ S then b ∉ S ∧ b ∈ L'
    else if b ∈ S then a ∈ L'
    else G.Adj a b
  symm.symm a b h := by
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp_all [G.adj_comm]
  loopless.irrefl a h := by by_cases ha : a ∈ S <;> simp_all

theorem rewireSet_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L' S : Finset V)
    (a b : V) : (rewireSet G L' S).Adj a b =
      (if a ∈ S then b ∉ S ∧ b ∈ L' else if b ∈ S then a ∈ L' else G.Adj a b) := by rfl

instance instDecidableRelRewireSetAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L' S : Finset V) : DecidableRel (rewireSet G L' S).Adj :=
  fun a b ↦ decidable_of_iff
    (if a ∈ S then b ∉ S ∧ b ∈ L' else if b ∈ S then a ∈ L' else G.Adj a b)
    (iff_of_eq (rewireSet_def G L' S a b).symm)

private lemma rewireSet_empty {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L' : Finset V) :
    rewireSet G L' ∅ = G := by ext a b; simp [rewireSet_def]

private lemma rewireSet_insert {V : Type*} [DecidableEq V] (G : SimpleGraph V) {L' S : Finset V}
    {v : V} (_hv_not_L' : v ∉ L') (hdisj : Disjoint S L') :
    rewireSet G L' (insert v S) = rewireSet (rewireSet G L' S) L' {v} := by
  ext a b
  have hnot_S : ∀ {x}, x ∈ L' → x ∉ S := fun hx hxS ↦ Finset.disjoint_left.mp hdisj hxS hx
  have hnot_L' : ∀ {x}, x ∈ S → x ∉ L' := fun hxS hxL ↦ Finset.disjoint_left.mp hdisj hxS hxL
  by_cases hav : a = v <;> by_cases hbv : b = v
  · subst hav hbv; simp
  · subst hav
    simp only [rewireSet_def, Finset.mem_insert_self, ↓reduceIte, Finset.mem_singleton, hbv,
      not_false_eq_true, true_and, Finset.mem_insert, false_or]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hnot_S h, h⟩⟩
  · subst hbv
    by_cases haS : a ∈ S
    · simp [rewireSet_def, hav, haS, hnot_L' haS]
    · simp [rewireSet_def, hav, haS]
  · simp [rewireSet_def, hav, hbv]

private lemma quad_sub_rewire_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {L' : Finset V} {v : V} (hv_not_L' : v ∉ L')
    (x : V → ℝ) :
    x ⬝ᵥ (((rewireSet H L' {v}).adjMatrix ℝ - H.adjMatrix ℝ) *ᵥ x) =
      2 * x v * ((∑ w ∈ L' \ H.neighborFinset v, x w) -
        ∑ u ∈ H.neighborFinset v ∩ (Finset.univ \ L'), x u) := by
  set H' := rewireSet H L' {v}
  let d : V → V → ℝ := fun a b ↦
    ((if H'.Adj a b then (1 : ℝ) else 0) - (if H.Adj a b then 1 else 0)) * (x a * x b)
  rw [dotProduct_adjMatrix_sub_mulVec H H' x x]
  change ∑ a : V, ∑ b : V, d a b = _
  have hsym : ∀ a b, d a b = d b a := fun a b ↦ by
    simp only [d, H'.adj_comm, H.adj_comm, mul_comm (x a) (x b)]
  have hzero : ∀ {a b}, a ≠ v → b ≠ v → d a b = 0 := fun {a b} ha hb ↦ by
    have hadj : H'.Adj a b ↔ H.Adj a b := by simp [H', rewireSet_def, ha, hb]
    simp [d, hadj]
  have hrow_ne : ∀ a ∈ Finset.univ.erase v, ∑ b : V, d a b = d v a := fun a ha ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), Finset.sum_eq_zero fun b hb ↦
      hzero (Finset.ne_of_mem_erase ha) (Finset.ne_of_mem_erase hb), add_zero, hsym]
  have hrow_v : ∑ b : V, d v b = ∑ b ∈ Finset.univ.erase v, d v b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), show d v v = 0 by simp [d], zero_add]
  have h2sum : (∑ a : V, ∑ b : V, d a b) = 2 * ∑ b ∈ Finset.univ.erase v, d v b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hrow_v, Finset.sum_congr rfl hrow_ne]; ring
  have hL'_sub : L' ⊆ Finset.univ.erase v := fun b hb ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hv_not_L' (h ▸ hb), Finset.mem_univ b⟩
  have hpart : ∑ b ∈ Finset.univ.erase v, d v b =
      (∑ b ∈ L', d v b) + ∑ b ∈ Finset.univ.erase v \ L', d v b := by
    rw [← Finset.sum_sdiff hL'_sub, add_comm]
  have hsum_L' : ∑ b ∈ L', d v b = x v * ∑ w ∈ L' \ H.neighborFinset v, x w := by
    have h1 : ∀ b ∈ L', d v b = if b ∈ H.neighborFinset v then 0 else x v * x b := fun b hb ↦ by
      have hbv : b ≠ v := fun h ↦ hv_not_L' (h ▸ hb)
      have hH' : H'.Adj v b := by simp [H', rewireSet_def, hbv, hb]
      by_cases hH : H.Adj v b <;> simp [d, hH', hH]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := L')
      (s₂ := H.neighborFinset v))]
    have hz : ∑ b ∈ L' ∩ H.neighborFinset v,
        (if b ∈ H.neighborFinset v then (0 : ℝ) else x v * x b) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by simp [(Finset.mem_inter.mp hb).2]
    have hnz : ∑ b ∈ L' \ H.neighborFinset v,
        (if b ∈ H.neighborFinset v then (0 : ℝ) else x v * x b) =
        x v * ∑ w ∈ L' \ H.neighborFinset v, x w := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb ↦ by simp [(Finset.mem_sdiff.mp hb).2]
    rw [Finset.sdiff_inter_self_left, hz, hnz, add_zero]
  have hsum_out : ∑ b ∈ Finset.univ.erase v \ L', d v b =
      -(x v * ∑ u ∈ H.neighborFinset v ∩ (Finset.univ \ L'), x u) := by
    have heq_set : (Finset.univ.erase v \ L').filter (fun b ↦ H.Adj v b) =
        H.neighborFinset v ∩ (Finset.univ \ L') := by
      ext b; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ,
        and_true, true_and, Finset.mem_inter, mem_neighborFinset]
      exact ⟨fun ⟨⟨_, hbL⟩, hvb⟩ ↦ ⟨hvb, hbL⟩, fun ⟨hvb, hbL⟩ ↦ ⟨⟨hvb.ne', hbL⟩, hvb⟩⟩
    have h1 : ∀ b ∈ Finset.univ.erase v \ L', d v b = if H.Adj v b then -(x v * x b) else 0 :=
      fun b hb ↦ by
        obtain ⟨hb_er, hbL⟩ := Finset.mem_sdiff.mp hb
        have hH' : ¬ H'.Adj v b := by simp [H', rewireSet_def, Finset.ne_of_mem_erase hb_er, hbL]
        by_cases hH : H.Adj v b <;> simp [d, hH', hH]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, heq_set, Finset.sum_neg_distrib,
      Finset.mul_sum]
  rw [h2sum, hpart, hsum_L', hsum_out]; ring

private lemma quad_sub_rewire_singleton_ge {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {L' : Finset V} {v : V} (hv_not_L' : v ∉ L')
    (hmiss : ∃ w ∈ L', ¬ H.Adj v w) {x : V → ℝ} (hx_nn : ∀ u, 0 ≤ x u) {a_lb η B : ℝ}
    (hη_nn : 0 ≤ η) (hL'_lb : ∀ w ∈ L', a_lb ≤ x w) (hout_ub : ∀ u, u ∉ L' → x u ≤ η)
    (hdeg_ub : ((H.neighborFinset v ∩ (Finset.univ \ L')).card : ℝ) ≤ B) :
    2 * x v * (a_lb - B * η) ≤
      x ⬝ᵥ (((rewireSet H L' {v}).adjMatrix ℝ - H.adjMatrix ℝ) *ᵥ x) := by
  rw [quad_sub_rewire_singleton H hv_not_L' x]
  obtain ⟨w₀, hw₀L, hw₀_nadj⟩ := hmiss
  have hadd : a_lb ≤ ∑ w ∈ L' \ H.neighborFinset v, x w :=
    (hL'_lb w₀ hw₀L).trans (Finset.single_le_sum (fun w _ ↦ hx_nn w)
      (Finset.mem_sdiff.mpr ⟨hw₀L, fun h ↦ hw₀_nadj ((mem_neighborFinset H v w₀).mp h)⟩))
  have hdel : ∑ u ∈ H.neighborFinset v ∩ (Finset.univ \ L'), x u ≤ B * η :=
    ((Finset.sum_le_sum fun u hu ↦ hout_ub u (Finset.mem_sdiff.mp
      (Finset.mem_inter.mp hu).2).2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      (mul_le_mul_of_nonneg_right hdeg_ub hη_nn)
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg zero_le_two (hx_nn v))

private lemma adjSpectralRadius_lt_rewireSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L' S : Finset V} (hS_ne : S.Nonempty)
    (hdisj : Disjoint S L') {x : V → ℝ} {z : V} (hx_nn : ∀ u, 0 ≤ x u) (hxz : x z = 1)
    (hz_L' : z ∈ L') (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) {δ : ℝ} (hδ : 0 < δ)
    (hquad : 2 * (∑ v ∈ S, x v) * δ ≤
      x ⬝ᵥ (((rewireSet G L' S).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x)) :
    G.adjSpectralRadius < (rewireSet G L' S).adjSpectralRadius := by
  set H := rewireSet G L' S
  have hx_ne : x ≠ 0 := fun h ↦ by have hz0 : x z = 0 := congrFun h z; linarith
  by_cases hpos_S : ∃ v ∈ S, 0 < x v
  · obtain ⟨v, hvS, hv_pos⟩ := hpos_S
    have hsum_pos : 0 < ∑ u ∈ S, x u :=
      lt_of_lt_of_le hv_pos (Finset.single_le_sum (fun u _ ↦ hx_nn u) hvS)
    exact adjSpectralRadius_lt_of_quad_sub_pos hx_ne heig (lt_of_lt_of_le (by positivity) hquad)
  · push Not at hpos_S
    obtain ⟨v₀, hv₀S⟩ := hS_ne
    have hxv₀ : x v₀ = 0 := le_antisymm (hpos_S v₀ hv₀S) (hx_nn v₀)
    have hsum_nn : 0 ≤ ∑ u ∈ S, x u := Finset.sum_nonneg fun u _ ↦ hx_nn u
    have hquad_nn : 0 ≤ x ⬝ᵥ ((H.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) :=
      (mul_nonneg (mul_nonneg zero_le_two hsum_nn) hδ.le).trans hquad
    by_contra! hle
    have : Nonempty V := ⟨z⟩
    have hxx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (x u)
    have hlb : G.adjSpectralRadius * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, heig, dotProduct_smul, smul_eq_mul] at hquad_nn
      linarith
    have hmax_le : (H.isSymm_adjMatrix (α := ℝ)).maxEigenvalue ≤ G.adjSpectralRadius := by
      rwa [← H.adjSpectralRadius_eq_maxEigenvalue]
    have heq_ray : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) =
        (H.isSymm_adjMatrix (α := ℝ)).maxEigenvalue * (x ⬝ᵥ x) :=
      le_antisymm (by rw [← H.adjSpectralRadius_eq_maxEigenvalue]
                      exact H.adjSpectralRadius_dotProduct_mulVec_le x)
        ((mul_le_mul_of_nonneg_right hmax_le hxx_nn).trans hlb)
    have heig_H := (H.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct heq_ray
    have hrow_v₀ := sum_neighborFinset_eq_mul_of_eigenvector heig_H v₀
    rw [hxv₀, mul_zero] at hrow_v₀
    have hz_not_S : z ∉ S := fun hzS ↦ Finset.disjoint_left.mp hdisj hzS hz_L'
    have hz_nb : z ∈ H.neighborFinset v₀ :=
      (mem_neighborFinset H v₀ z).mpr (by simp [H, rewireSet_def, hv₀S, hz_not_S, hz_L'])
    linarith [hxz.symm.trans_le (Finset.single_le_sum (fun u _ ↦ hx_nn u) hz_nb)]

/-! ### 3. Stepwise Rewiring Bound and Subcases (a), (b), (c) Helpers -/

private lemma exists_low_deg_and_iterated_rewire {V : Type*} [Fintype V] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG_free : FamilyFree ℱ G) {C : ℝ} (hC_ex : ∀ r : ℕ, (exFamily r ℱ : ℝ) ≤ C * (r : ℝ))
    {m : ℕ} {L' R E : Finset V} (hE_def : E = (Finset.univ \ L') \ R)
    (hR_sub : R ⊆ Finset.univ \ L') (hdeg_R : ∀ u ∈ E, (G.neighborFinset u ∩ R).card ≤ m)
    (hmiss_E : ∀ u ∈ E, ∃ w ∈ L', ¬ G.Adj u w)
    {x : V → ℝ} (hx_nn : ∀ u, 0 ≤ x u) {a_lb η : ℝ} (hη_nn : 0 ≤ η)
    (hL'_lb : ∀ w ∈ L', a_lb ≤ x w) (hout_ub : ∀ u, u ∉ L' → x u ≤ η) :
    (E.Nonempty → ∃ v ∈ E, 2 * x v * (a_lb - (2 * C + (m : ℝ)) * η) ≤
      x ⬝ᵥ (((rewireSet G L' {v}).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x)) ∧
    (2 * (∑ v ∈ E, x v) * (a_lb - (2 * C + (m : ℝ)) * η) ≤
      x ⬝ᵥ (((rewireSet G L' E).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x)) := by
  have hE_not_L' : ∀ u ∈ E, u ∉ L' := fun u hu ↦ by
    rw [hE_def] at hu; exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).2
  have hpart_compl : R ∪ E = Finset.univ \ L' := by
    rw [hE_def, Finset.union_comm, Finset.sdiff_union_of_subset hR_sub]
  have hfind : ∀ S : Finset V, (E \ S).Nonempty → ∃ v ∈ E \ S,
      (((rewireSet G L' S).neighborFinset v ∩ (Finset.univ \ L')).card : ℝ) ≤ 2 * C + (m : ℝ) := by
    intro S hne
    set E' := E \ S; set G_S := rewireSet G L' S
    have hnb_sub : ∀ u ∈ E', G_S.neighborFinset u ∩ (Finset.univ \ L') ⊆
        (G.neighborFinset u ∩ E') ∪ (G.neighborFinset u ∩ R) := fun u hu w hw ↦ by
      obtain ⟨hw_gs, hw_out⟩ := Finset.mem_inter.mp hw
      have hu_not_S : u ∉ S := (Finset.mem_sdiff.mp hu).2
      have hw_gs' : G_S.Adj u w := (mem_neighborFinset G_S u w).mp hw_gs
      have hw_not_S : w ∉ S := fun hwS ↦ by
        simp [G_S, rewireSet_def, hu_not_S, hwS, hE_not_L' u (Finset.mem_sdiff.mp hu).1] at hw_gs'
      have hadj_G : G.Adj u w := by simpa [G_S, rewireSet_def, hu_not_S, hw_not_S] using hw_gs'
      rw [← hpart_compl] at hw_out
      rcases Finset.mem_union.mp hw_out with hwR | hwE
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨(mem_neighborFinset G u w).mpr hadj_G, hwR⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨(mem_neighborFinset G u w).mpr hadj_G, Finset.mem_sdiff.mpr ⟨hwE, hw_not_S⟩⟩)
    have h1 : ∀ u ∈ E', (G_S.neighborFinset u ∩ (Finset.univ \ L')).card ≤
        (G.neighborFinset u ∩ E').card + m := fun u hu ↦ by
      have hc := (Finset.card_le_card (hnb_sub u hu)).trans (Finset.card_union_le _ _)
      have hm_u := hdeg_R u (Finset.mem_sdiff.mp hu).1; omega
    have hsum_nat : ∑ u ∈ E', (G_S.neighborFinset u ∩ (Finset.univ \ L')).card ≤
        (G.interedges E' E').card + E'.card * m := by
      refine (Finset.sum_le_sum h1).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, interedges_def,
        Finset.card_filter, Finset.sum_product]
      congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.card_filter]; congr 1; ext w
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter]; exact and_comm
    have hcast : ∑ u ∈ E', ((G_S.neighborFinset u ∩ (Finset.univ \ L')).card : ℝ) ≤
        ((G.interedges E' E').card : ℝ) + (E'.card : ℝ) * (m : ℝ) := by exact_mod_cast hsum_nat
    exact Finset.exists_le_of_sum_le hne (by
      rw [Finset.sum_const, nsmul_eq_mul]
      linarith [card_interedges_self_le_two_mul_linear hG_free hC_ex E'])
  have hstep : ∀ S : Finset V, S ⊆ E → ∀ v ∈ E \ S,
      (((rewireSet G L' S).neighborFinset v ∩ (Finset.univ \ L')).card : ℝ) ≤ 2 * C + (m : ℝ) →
      2 * x v * (a_lb - (2 * C + (m : ℝ)) * η) ≤
        x ⬝ᵥ (((rewireSet G L' (insert v S)).adjMatrix ℝ -
          (rewireSet G L' S).adjMatrix ℝ) *ᵥ x) := by
    intro S hSE v hv hdeg
    obtain ⟨hvE, hv_not_S⟩ := Finset.mem_sdiff.mp hv
    have hdisj : Disjoint S L' := Finset.disjoint_left.mpr fun u huS huL ↦
      hE_not_L' u (hSE huS) huL
    have hv_not_L' : v ∉ L' := hE_not_L' v hvE
    obtain ⟨w₀, hw₀L, hw₀_nadj⟩ := hmiss_E v hvE
    have hw₀_not_S : w₀ ∉ S := fun hwS ↦ hE_not_L' w₀ (hSE hwS) hw₀L
    have hmiss_gs : ∃ w ∈ L', ¬ (rewireSet G L' S).Adj v w :=
      ⟨w₀, hw₀L, by simpa [rewireSet_def, hv_not_S, hw₀_not_S] using hw₀_nadj⟩
    have hq := quad_sub_rewire_singleton_ge (rewireSet G L' S) hv_not_L' hmiss_gs hx_nn hη_nn
      hL'_lb hout_ub hdeg
    rwa [show (rewireSet G L' (insert v S)).adjMatrix ℝ =
      (rewireSet (rewireSet G L' S) L' {v}).adjMatrix ℝ by
        ext i j; simp [adjMatrix_apply, rewireSet_insert G hv_not_L' hdisj]]
  have hind : ∀ k_rem : ℕ, ∀ S : Finset V, S ⊆ E → (E \ S).card = k_rem →
      2 * (∑ u ∈ S, x u) * (a_lb - (2 * C + (m : ℝ)) * η) ≤
        x ⬝ᵥ (((rewireSet G L' S).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) →
      2 * (∑ u ∈ E, x u) * (a_lb - (2 * C + (m : ℝ)) * η) ≤
        x ⬝ᵥ (((rewireSet G L' E).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) := by
    intro k_rem; induction k_rem with
    | zero =>
      intro S hSE hcard hbase
      obtain rfl : E = S := Finset.Subset.antisymm
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)) hSE
      exact hbase
    | succ k' ih =>
      intro S hSE hcard hbase
      obtain ⟨v, hv, hdeg⟩ := hfind S (Finset.card_pos.mp (by omega))
      obtain ⟨hvE, hv_not_S⟩ := Finset.mem_sdiff.mp hv
      have hs := hstep S hSE v hv hdeg
      refine ih (insert v S) (Finset.insert_subset hvE hSE)
        (by rw [Finset.sdiff_insert, Finset.card_erase_of_mem hv, hcard]; rfl) ?_
      rw [Finset.sum_insert hv_not_S]
      have htel : x ⬝ᵥ (((rewireSet G L' (insert v S)).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
          x ⬝ᵥ (((rewireSet G L' (insert v S)).adjMatrix ℝ -
            (rewireSet G L' S).adjMatrix ℝ) *ᵥ x) +
          x ⬝ᵥ (((rewireSet G L' S).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) := by
        simp only [Matrix.sub_mulVec, dotProduct_sub]; ring
      linarith
  have hmat0 : (rewireSet G L' ∅).adjMatrix ℝ = G.adjMatrix ℝ := by
    ext i j; simp [adjMatrix_apply, rewireSet_empty]
  refine ⟨fun hne ↦ ?_, hind E.card ∅ (Finset.empty_subset E) (by simp) (by simp [hmat0])⟩
  obtain ⟨v, hv, hdeg⟩ := hfind ∅ (by simpa using hne)
  have hs := hstep ∅ (Finset.empty_subset E) v hv hdeg
  rw [Finset.insert_empty, hmat0] at hs
  exact ⟨v, (Finset.mem_sdiff.mp hv).1, hs⟩

private lemma rewireSet_adj_sdiff_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L' R E : Finset V} (hE_def : E = (Finset.univ \ L') \ R) {a b : V}
    (ha : a ∈ Finset.univ \ L') (hb : b ∈ Finset.univ \ L') :
    (rewireSet G L' E).Adj a b ↔ a ∈ R ∧ b ∈ R ∧ G.Adj a b := by
  have haL : a ∉ L' := (Finset.mem_sdiff.mp ha).2
  have hbL : b ∉ L' := (Finset.mem_sdiff.mp hb).2
  by_cases haE : a ∈ E
  · have haR : a ∉ R := by rw [hE_def] at haE; exact (Finset.mem_sdiff.mp haE).2
    simp [rewireSet_def, haE, hbL, haR]
  · by_cases hbE : b ∈ E
    · have hbR : b ∉ R := by rw [hE_def] at hbE; exact (Finset.mem_sdiff.mp hbE).2
      simp [rewireSet_def, haE, hbE, haL, hbR]
    · have haR : a ∈ R := by
        by_contra h; exact haE (by rw [hE_def]; exact Finset.mem_sdiff.mpr ⟨ha, h⟩)
      have hbR : b ∈ R := by
        by_contra h; exact hbE (by rw [hE_def]; exact Finset.mem_sdiff.mpr ⟨hb, h⟩)
      simp [rewireSet_def, haE, hbE, haR, hbR]

private lemma induce_union_edges_le_exContains {V : Type*} [Fintype V] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG_free : FamilyFree ℱ G) {L' R : Finset V} (hR_sub : R ⊆ Finset.univ \ L')
    (hR_adj : ∀ u ∈ R, ∀ w ∈ L', G.Adj u w) {k : ℕ} (hL'_card : L'.card = k) :
    (G.induce (L' : Set V)).edgeFinset.card + (G.induce (R : Set V)).edgeFinset.card +
      k * R.card ≤ exContains (k + R.card) (completeBipartiteGraph (Fin k) (Fin R.card)) ℱ := by
  classical
  let LR : Finset V := L' ∪ R
  have hdisj : Disjoint L' R := Finset.disjoint_left.mpr fun u huL huR ↦
    (Finset.mem_sdiff.mp (hR_sub huR)).2 huL
  have hcL : Fintype.card (L' : Set V) = k := (Fintype.card_coe L').trans hL'_card
  have hcR : Fintype.card (R : Set V) = R.card := Fintype.card_coe R
  have hLR_card : Fintype.card (LR : Set V) = k + R.card :=
    (Fintype.card_coe LR).trans (by rw [Finset.card_union_of_disjoint hdisj, hL'_card])
  let iso := induceUnionJoinIso G hdisj fun a ha b hb ↦ (hR_adj b hb a ha).symm
  let eL : Fin k ≃ (L' : Set V) := (L'.equivFinOfCardEq hL'_card).symm
  let eR : Fin R.card ≃ (R : Set V) := (R.equivFinOfCardEq rfl).symm
  have hbip : completeBipartiteGraph (Fin k) (Fin R.card) ⊑ G.induce (LR : Set V) := by
    refine ⟨⟨⟨fun x ↦ iso (Sum.map eL eR x), fun {x y} hxy ↦ ?_⟩,
      iso.injective.comp (eL.injective.sumMap eR.injective)⟩⟩
    rw [iso.map_rel_iff]
    rcases x with i | j <;> rcases y with i' | j' <;> simp at hxy ⊢
  have hub := card_edgeFinset_le_exContains_of_fintype hbip (hG_free.induce _)
  rwa [hLR_card, ← iso.card_edgeFinset_eq, card_edgeFinset_join, hcL, hcR] at hub

private lemma card_edgeFinset_bot_any {W : Type*} {inst : Fintype (⊥ : SimpleGraph W).edgeSet} :
    (@edgeFinset _ (⊥ : SimpleGraph W) inst).card = 0 :=
  Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem
    (Sym2.ind fun a b h ↦ by
      simpa [mem_edgeSet] using (@mem_edgeFinset W (⊥ : SimpleGraph W) _ inst).mp h))

private lemma card_edgeFinset_completeBipartite_fin (k r : ℕ)
    {inst : Fintype (completeBipartiteGraph (Fin k) (Fin r)).edgeSet} :
    (@edgeFinset _ (completeBipartiteGraph (Fin k) (Fin r)) inst).card = k * r := by
  classical
  let e : (⊥ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin r)) ≃g
      completeBipartiteGraph (Fin k) (Fin r) :=
    { toEquiv := Equiv.refl _, map_rel_iff' := by rintro (a | b) (a' | b') <;> simp }
  have h := e.card_edgeFinset_eq.symm
  rw [card_edgeFinset_join, Fintype.card_fin, Fintype.card_fin, card_edgeFinset_bot_any,
    card_edgeFinset_bot_any, zero_add, zero_add] at h
  convert h

private def completeLeftWithRight {V : Type*} [DecidableEq V] (L' : Finset V)
    (P : V → V → Prop) (hPsym : ∀ a b, P a b → P b a) (hPirr : ∀ a, ¬ P a a) :
    SimpleGraph V where
  Adj a b :=
    if a ∈ L' then (if b ∈ L' then a ≠ b else True)
    else (if b ∈ L' then True else P a b)
  symm.symm a b h := by
    by_cases ha : a ∈ L' <;> by_cases hb : b ∈ L'
    · simp_all [ne_comm]
    · simp_all
    · simp_all
    · simp only [ha, hb, ↓reduceIte] at h ⊢; exact hPsym a b h
  loopless.irrefl a h := by
    by_cases ha : a ∈ L'
    · simp [ha] at h
    · simp only [ha, ↓reduceIte] at h; exact hPirr a h

private instance instDecidableRelCompleteLeftWithRight {V : Type*} [DecidableEq V]
    (L' : Finset V) (P : V → V → Prop) [DecidableRel P]
    (hPsym : ∀ a b, P a b → P b a) (hPirr : ∀ a, ¬ P a a) :
    DecidableRel (completeLeftWithRight L' P hPsym hPirr).Adj :=
  fun a b ↦ decidable_of_iff
    (if a ∈ L' then (if b ∈ L' then a ≠ b else True) else (if b ∈ L' then True else P a b)) Iff.rfl

private lemma quad_sub_completeLeftWithRight_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L' R E : Finset V}
    (hR_sub : R ⊆ Finset.univ \ L') (hR_adj : ∀ u ∈ R, ∀ w ∈ L', G.Adj u w)
    (hE_def : E = (Finset.univ \ L') \ R) {k : ℕ} (hL'_card : L'.card = k)
    (P : V → V → Prop) [DecidableRel P] (hPsym : ∀ a b, P a b → P b a) (hPirr : ∀ a, ¬ P a a)
    (hP_sub : ∀ a b, P a b → a ∈ R ∧ b ∈ R ∧ G.Adj a b) {c₀ : ℕ}
    (hP_card : (((Finset.univ \ L') ×ˢ (Finset.univ \ L')).filter fun p ↦ P p.1 p.2).card = 2 * c₀)
    (hsum_edges : (G.induce (L' : Set V)).edgeFinset.card +
      (G.induce (R : Set V)).edgeFinset.card ≤ k.choose 2 + c₀)
    (hR_edges : c₀ + 1 ≤ (G.induce (R : Set V)).edgeFinset.card)
    {x : V → ℝ} {η : ℝ} (hx_nn : ∀ u, 0 ≤ x u) (hη_nn : 0 ≤ η) (hη_half : η ≤ 1 / 2)
    (hL'_lb : ∀ w ∈ L', (3 / 4 : ℝ) ≤ x w) (hout_ub : ∀ u, u ∉ L' → x u ≤ η) :
    0 < x ⬝ᵥ (((completeLeftWithRight L' P hPsym hPirr).adjMatrix ℝ -
      (rewireSet G L' E).adjMatrix ℝ) *ᵥ x) := by
  classical
  set Gstar := rewireSet G L' E
  set G2 := completeLeftWithRight L' P hPsym hPirr
  set U := Finset.univ \ L'
  have hE_not_L' : ∀ u ∈ E, u ∉ L' := fun u hu ↦ by
    rw [hE_def] at hu; exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).2
  have hdisj_LU : Disjoint L' U := Finset.disjoint_sdiff
  have hunion_LU : L' ∪ U = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ L')
  have hcross : ∀ a ∈ L', ∀ b ∈ U, Gstar.Adj a b ∧ G2.Adj a b := fun a ha b hb ↦ by
    have hbL : b ∉ L' := (Finset.mem_sdiff.mp hb).2
    have haE : a ∉ E := fun h ↦ hE_not_L' a h ha
    have hgs : Gstar.Adj a b := by
      by_cases hbE : b ∈ E
      · simp [Gstar, rewireSet_def, haE, hbE, ha]
      · have hbR : b ∈ R := by
          by_contra hnotR; exact hbE (by rw [hE_def]; exact Finset.mem_sdiff.mpr ⟨hb, hnotR⟩)
        simpa [Gstar, rewireSet_def, haE, hbE] using (hR_adj b hbR a ha).symm
    exact ⟨hgs, by simp [G2, completeLeftWithRight, ha, hbL]⟩
  let d : V → V → ℝ := fun a b ↦
    ((if G2.Adj a b then (1 : ℝ) else 0) - (if Gstar.Adj a b then 1 else 0)) * (x a * x b)
  rw [dotProduct_adjMatrix_sub_mulVec Gstar G2 x x]
  change 0 < ∑ a : V, ∑ b : V, d a b
  have hsplit_all : (∑ a : V, ∑ b : V, d a b) =
      (∑ p ∈ L' ×ˢ L', d p.1 p.2) + (∑ p ∈ U ×ˢ U, d p.1 p.2) := by
    have hrow : ∀ a : V, ∑ b : V, d a b = (∑ b ∈ L', d a b) + ∑ b ∈ U, d a b := fun _ ↦ by
      rw [← hunion_LU, Finset.sum_union hdisj_LU]
    simp_rw [hrow, Finset.sum_add_distrib]
    rw [← hunion_LU, Finset.sum_union hdisj_LU, Finset.sum_union hdisj_LU]
    have hc1 : ∑ a ∈ L', ∑ b ∈ U, d a b = 0 := Finset.sum_eq_zero fun a ha ↦
      Finset.sum_eq_zero fun b hb ↦ by simp [d, (hcross a ha b hb).1, (hcross a ha b hb).2]
    have hc2 : ∑ a ∈ U, ∑ b ∈ L', d a b = 0 := Finset.sum_eq_zero fun a ha ↦
      Finset.sum_eq_zero fun b hb ↦ by
        simp [d, (hcross b hb a ha).1.symm, (hcross b hb a ha).2.symm]
    rw [hc1, hc2, Finset.sum_product, Finset.sum_product]; ring
  let AddL : Finset (V × V) := (L' ×ˢ L').filter fun p ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2
  have hAddL_card : AddL.card = 2 * (k.choose 2 - (G.induce (L' : Set V)).edgeFinset.card) := by
    have hpart : AddL ∪ G.interedges L' L' = L'.offDiag := by
      ext ⟨a, b⟩
      simp only [AddL, interedges_def, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_offDiag]
      by_cases hab : a ∈ L' ∧ b ∈ L'
      · simp only [hab, true_and]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) fun h2 ↦ h2.ne,
          fun hne ↦ if hadj : G.Adj a b then Or.inr hadj else Or.inl ⟨hne, hadj⟩⟩
      · tauto
    have hdisj_p : Disjoint AddL (G.interedges L' L') := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
      (Finset.mem_filter.mp hp1).2.2 (G.mem_interedges_iff.mp hp2).2.2
    have hcu := (congrArg Finset.card hpart).symm.trans (Finset.card_union_of_disjoint hdisj_p)
    have h2ch : 2 * k.choose 2 = k * k - k := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd,
        Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [Finset.offDiag_card, hL'_card, card_interedges_self_eq_two_mul_induce G L'] at hcu
    omega
  have hsum_L : (2 * ((k.choose 2 - (G.induce (L' : Set V)).edgeFinset.card : ℕ) : ℝ)) *
      (9 / 16) ≤ ∑ p ∈ L' ×ˢ L', d p.1 p.2 := by
    have hd_L : ∀ p ∈ L' ×ˢ L', (if p ∈ AddL then (9 / 16 : ℝ) else 0) ≤ d p.1 p.2 := by
      rintro ⟨a, b⟩ hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      have haE : a ∉ E := fun h ↦ hE_not_L' a h ha
      have hbE : b ∉ E := fun h ↦ hE_not_L' b h hb
      have hgs : Gstar.Adj a b ↔ G.Adj a b := by simp [Gstar, rewireSet_def, haE, hbE]
      by_cases hne : a = b
      · subst hne; simp [AddL, d, G2, completeLeftWithRight, ha]
      · by_cases hadj : G.Adj a b
        · simp [AddL, hp, hne, hadj, d, G2, completeLeftWithRight, ha, hb, hgs]
        · have hmem : (a, b) ∈ AddL := Finset.mem_filter.mpr ⟨hp, hne, hadj⟩
          have hg2 : G2.Adj a b := by simp [G2, completeLeftWithRight, ha, hb, hne]
          simp only [hmem, ↓reduceIte, d, hg2, hgs, hadj, sub_zero, one_mul]
          calc (9 / 16 : ℝ) = (3 / 4) * (3 / 4) := by norm_num
            _ ≤ x a * x b := mul_le_mul (hL'_lb a ha) (hL'_lb b hb) (by norm_num) (hx_nn _)
    have hAddL_r : (AddL.card : ℝ) =
        2 * ((k.choose 2 - (G.induce (L' : Set V)).edgeFinset.card : ℕ) : ℝ) := by
      exact_mod_cast hAddL_card
    rw [← hAddL_r]
    calc (AddL.card : ℝ) * (9 / 16) = ∑ p ∈ L' ×ˢ L', if p ∈ AddL then (9 / 16 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ L' ×ˢ L', d p.1 p.2 := Finset.sum_le_sum hd_L
  let DelU : Finset (V × V) := (U ×ˢ U).filter fun p ↦ Gstar.Adj p.1 p.2 ∧ ¬ P p.1 p.2
  have hDelU_card : DelU.card = 2 * ((G.induce (R : Set V)).edgeFinset.card - c₀) := by
    have hgs_eq_R : ((U ×ˢ U).filter fun p ↦ Gstar.Adj p.1 p.2) = G.interedges R R := by
      ext ⟨a, b⟩; simp only [interedges_def, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨haU, hbU⟩, hgs⟩ ↦ by
          have h := (rewireSet_adj_sdiff_iff (G := G) hE_def haU hbU).mp hgs
          exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩,
        fun ⟨⟨haR, hbR⟩, hadj⟩ ↦ ⟨⟨hR_sub haR, hR_sub hbR⟩,
          (rewireSet_adj_sdiff_iff (G := G) hE_def (hR_sub haR) (hR_sub hbR)).mpr
            ⟨haR, hbR, hadj⟩⟩⟩
    have hpart : DelU ∪ ((U ×ˢ U).filter fun p ↦ P p.1 p.2) =
        (U ×ˢ U).filter fun p ↦ Gstar.Adj p.1 p.2 := by
      ext ⟨a, b⟩; simp only [DelU, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      by_cases hab : a ∈ U ∧ b ∈ U
      · simp only [hab, true_and]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) fun hP ↦
            (rewireSet_adj_sdiff_iff (G := G) hE_def hab.1 hab.2).mpr (hP_sub a b hP),
          fun hgs ↦ if hP : P a b then Or.inr hP else Or.inl ⟨hgs, hP⟩⟩
      · simp [hab]
    have hdisj_p : Disjoint DelU ((U ×ˢ U).filter fun p ↦ P p.1 p.2) :=
      Finset.disjoint_left.mpr fun p hp1 hp2 ↦ (Finset.mem_filter.mp hp1).2.2
        (Finset.mem_filter.mp hp2).2
    have hcu := (congrArg Finset.card hpart).symm.trans (Finset.card_union_of_disjoint hdisj_p)
    rw [hgs_eq_R, card_interedges_self_eq_two_mul_induce G R, hP_card] at hcu; omega
  have hsum_U : -(2 * (((G.induce (R : Set V)).edgeFinset.card - c₀ : ℕ) : ℝ) * (1 / 4)) ≤
      ∑ p ∈ U ×ˢ U, d p.1 p.2 := by
    have hd_U : ∀ p ∈ U ×ˢ U, (if p ∈ DelU then -(1 / 4 : ℝ) else 0) ≤ d p.1 p.2 := by
      rintro ⟨a, b⟩ hp
      obtain ⟨haU, hbU⟩ := Finset.mem_product.mp hp
      have haL : a ∉ L' := (Finset.mem_sdiff.mp haU).2
      have hbL : b ∉ L' := (Finset.mem_sdiff.mp hbU).2
      have hg2 : G2.Adj a b ↔ P a b := by simp [G2, completeLeftWithRight, haL, hbL]
      by_cases hP : P a b
      · have hgs : Gstar.Adj a b :=
          (rewireSet_adj_sdiff_iff (G := G) hE_def haU hbU).mpr (hP_sub a b hP)
        simp [DelU, hP, d, hg2, hgs]
      · by_cases hgs : Gstar.Adj a b
        · have hmem : (a, b) ∈ DelU := Finset.mem_filter.mpr ⟨hp, hgs, hP⟩
          simp only [hmem, ↓reduceIte, d, hg2, hP, hgs, zero_sub, neg_one_mul, neg_le_neg_iff]
          exact (mul_le_mul (hout_ub a haL) (hout_ub b hbL) (hx_nn _) hη_nn).trans
            ((mul_le_mul hη_half hη_half hη_nn (by norm_num)).trans_eq (by norm_num))
        · simp [DelU, hgs, d, hg2, hP]
    have hDelU_r : (DelU.card : ℝ) =
        2 * (((G.induce (R : Set V)).edgeFinset.card - c₀ : ℕ) : ℝ) := by
      exact_mod_cast hDelU_card
    rw [← hDelU_r]
    calc -((DelU.card : ℝ) * (1 / 4))
        = ∑ p ∈ U ×ˢ U, if p ∈ DelU then -(1 / 4 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ p ∈ U ×ˢ U, d p.1 p.2 := Finset.sum_le_sum hd_U
  set s : ℕ := (G.induce (R : Set V)).edgeFinset.card - c₀
  set t : ℕ := k.choose 2 - (G.induce (L' : Set V)).edgeFinset.card
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  have hst : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : s ≤ t)
  linarith [hsplit_all, hsum_L, hsum_U]

private lemma isContained_join_top_of_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {L' : Finset V} {k : ℕ} (hL'_card : L'.card = k)
    {H_right : SimpleGraph (Fin (Fintype.card V - k))}
    (eU : ((Finset.univ \ L' : Finset V) : Set V) ≃ Fin (Fintype.card V - k))
    (heU : ∀ a b : ((Finset.univ \ L' : Finset V) : Set V),
      H.Adj a.1 b.1 → H_right.Adj (eU a) (eU b)) :
    H ⊑ (⊤ : SimpleGraph (Fin k)).join H_right := by
  let eL : (L' : Set V) ≃ Fin k := L'.equivFinOfCardEq hL'_card
  let emb : V → Fin k ⊕ Fin (Fintype.card V - k) := fun v ↦
    if hv : v ∈ L' then .inl (eL ⟨v, hv⟩)
    else .inr (eU ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
  have hemb_inj : Function.Injective emb := fun a b hab ↦ by
    by_cases ha : a ∈ L' <;> by_cases hb : b ∈ L'
    · simpa [emb, ha, hb] using hab
    · simp [emb, ha, hb] at hab
    · simp [emb, ha, hb] at hab
    · simpa [emb, ha, hb] using hab
  refine ⟨⟨⟨emb, fun {a b} hab ↦ ?_⟩, hemb_inj⟩⟩
  have hne : a ≠ b := hab.ne; dsimp only [emb]
  by_cases ha : a ∈ L' <;> by_cases hb : b ∈ L'
  · simpa [ha, hb] using hne
  · simp [ha, hb]
  · simp [ha, hb]
  · simpa [ha, hb] using heU ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩
      ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩ hab

private noncomputable def completeLeftWithRightIsoJoin {V : Type*} [Fintype V] [DecidableEq V]
    {L' : Finset V} {k : ℕ} (hL'_card : L'.card = k) {P : V → V → Prop}
    {hPsym : ∀ a b, P a b → P b a} {hPirr : ∀ a, ¬ P a a}
    {H_right : SimpleGraph (Fin (Fintype.card V - k))}
    (eGU : (completeLeftWithRight L' P hPsym hPirr).induce
      ((Finset.univ \ L' : Finset V) : Set V) ≃g H_right) :
    completeLeftWithRight L' P hPsym hPirr ≃g (⊤ : SimpleGraph (Fin k)).join H_right := by
  let G2 := completeLeftWithRight L' P hPsym hPirr
  have hcross : ∀ u ∈ L', ∀ w ∉ L', G2.Adj u w := fun u hu w hw ↦ by
    simp [G2, completeLeftWithRight, hu, hw]
  let ev := L'.equivFinOfCardEq hL'_card
  let eGL : G2.induce (L' : Set V) ≃g (⊤ : SimpleGraph (Fin k)) :=
    { toEquiv := ev
      map_rel_iff' := fun {a b} ↦ by
        change ev a ≠ ev b ↔ G2.Adj a.1 b.1
        simp only [G2, completeLeftWithRight, Finset.mem_coe.mp a.2, Finset.mem_coe.mp b.2,
          ↓reduceIte, ne_eq, EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff] }
  exact (joinInduceComplIso G2 L' hcross).symm.trans (joinIsoCongr eGL eGU)

private lemma single_edge_equiv_edgePlusBot {W : Type*} [Fintype W] {u₀ u₁ : W} (hne : u₀ ≠ u₁) :
    2 ≤ Fintype.card W ∧ ∃ e : W ≃ Fin (Fintype.card W), (e u₀).val = 0 ∧ (e u₁).val = 1 := by
  classical
  have hm2 : 2 ≤ Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨u₀, u₁, hne⟩
  let f0 : Fin (Fintype.card W) := ⟨0, by omega⟩
  let f1 : Fin (Fintype.card W) := ⟨1, by omega⟩
  let e0 : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let e1 : W ≃ Fin (Fintype.card W) := e0.trans (Equiv.swap (e0 u₀) f0)
  have he1_u₀ : e1 u₀ = f0 := by simp [e1]
  have he1_ne : e1 u₁ ≠ f0 := fun h ↦ hne (e1.injective (he1_u₀.trans h.symm))
  have hf1_ne : f1 ≠ f0 := Fin.ne_of_val_ne (by simp [f0, f1])
  let e2 : W ≃ Fin (Fintype.card W) := e1.trans (Equiv.swap (e1 u₁) f1)
  have h20 : e2 u₀ = f0 := by
    simp only [e2, Equiv.trans_apply, he1_u₀]
    exact Equiv.swap_apply_of_ne_of_ne he1_ne.symm hf1_ne.symm
  have h21 : e2 u₁ = f1 := by simp [e2]
  exact ⟨hm2, e2, by simp [h20, f0], by simp [h21, f1]⟩

/-! ### 4. Lemma 2.12 (`\label{lemma proof of common result}`): `E = ∅` -/

/-- **Lemma 2.12 (`\label{lemma proof of common result}`, `main2.tex` lines 374–399)**: under
`CommonCaseSetup ℱ k`, for sufficiently large `n = Fintype.card V` and `IsGraphInSPEX ℱ G`, the
exceptional set `E = (Finset.univ \ L') \ R` is empty, i.e. every `u ∉ L'` is adjacent to all of
`L'`. -/
theorem exceptional_set_empty {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (hk : 1 ≤ k)
    {C : ℝ} (hC : 0 < C) (hC_ex : ∀ r : ℕ, (exFamily r ℱ : ℝ) ≤ C * (r : ℝ))
    {F : Σ m : ℕ, SimpleGraph (Fin m)} (hF : F ∈ ℱ) {m : ℕ} (hm : 1 ≤ m)
    (hF_sub : F.2 ⊑ completeBipartiteGraph (Fin (k + 1)) (Fin m))
    {η ε σ β : ℝ} (hη : 0 < η) (hε : 0 < ε) (hσ : 0 < σ) (hβ : 0 < β)
    (hi : β < (k : ℝ) / (2 * C)) (hii : 10 * C * σ < ε ^ 2)
    (hiv : σ < ε ^ 2 / (30 * (k : ℝ))) (hv_ineq : (8 * (k : ℝ) ^ 3 + 2) * ε < η)
    (hvi : ε < (2 / 5 - 1 / 4) / (k : ℝ) ^ 3) (hvii : ((k : ℝ) + ε) * η + ε ^ 2 / 2 < 1 / 2)
    (hviii : (2 * C + (m : ℝ)) * η < 1 - 1 / (4 * (k : ℝ) ^ 3))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ))
    (hcase : CommonCaseSetup ℱ k) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → IsGraphInSPEX ℱ G →
      ∀ {x : V → ℝ} {z : V}, (∀ u, 0 ≤ x u) → (∀ u, x u ≤ 1) → x z = 1 →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        let L' : Finset V := Finset.univ.filter fun v ↦ η ≤ x v
        let R : Finset V := (Finset.univ \ L').filter fun u ↦ ∀ w ∈ L', G.Adj u w
        (Finset.univ \ L') \ R = ∅ := by
  obtain ⟨N_bip, hN_bip⟩ := Filter.eventually_atTop.mp
    hcase.eventually_familyFree_completeBipartite
  obtain ⟨N_lw, hN_lw⟩ := large_weight_eigenweight_and_degree hk hC hε hσ hβ hi hii hiv hv_ineq
    hvi hvii hC_ex hnot_bip
  obtain ⟨N_card, hN_card⟩ := card_large_weight_eq hk hC hη hε hσ hβ hi hii hiv hv_ineq hvi hvii
    hC_ex hnot_bip
  have hex_cs : ∃ N_cs : ℕ,
      (∀ r ≥ N_cs, IsGraphInEXContains (completeBipartiteGraph (Fin k) (Fin (r - k))) ℱ
          (completeBipartiteGraph (Fin k) (Fin (r - k)))) ∨
      (∀ r ≥ N_cs, IsGraphInEXContains (completeBipartiteGraph (Fin k) (Fin (r - k))) ℱ
          ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (r - k))))) ∨
      (∀ r ≥ N_cs, IsGraphInEXContains (completeBipartiteGraph (Fin k) (Fin (r - k))) ℱ
          (joinTopEdgeBot k (r - k))) ∨
      (∃ hfin : ℱ.Finite, familyMaxOrder ℱ hfin < N_cs) := by
    rcases hcase with ha | hb | hc | ⟨hfin, _⟩
    · obtain ⟨Na, hNa⟩ := Filter.eventually_atTop.mp ha; exact ⟨Na, Or.inl hNa⟩
    · obtain ⟨Nb, hNb⟩ := Filter.eventually_atTop.mp hb; exact ⟨Nb, Or.inr (Or.inl hNb)⟩
    · obtain ⟨Nc, hNc⟩ := Filter.eventually_atTop.mp hc; exact ⟨Nc, Or.inr (Or.inr (Or.inl hNc))⟩
    · exact ⟨familyMaxOrder ℱ hfin + 1, Or.inr (Or.inr (Or.inr ⟨hfin, Nat.lt_succ_self _⟩))⟩
  obtain ⟨N_cs, hcs⟩ := hex_cs
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hη_half : η ≤ 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (k : ℝ) + ε) hη.le, sq_nonneg ε]
  have h34_lb : (3 / 4 : ℝ) ≤ 1 - 1 / (4 * (k : ℝ) ^ 3) := by
    linarith [div_le_div_of_nonneg_left zero_le_one (by positivity : (0 : ℝ) < 4)
      (by linarith [one_le_pow₀ hk_r (n := 3)] : (4 : ℝ) ≤ 4 * (k : ℝ) ^ 3)]
  obtain ⟨N_R, hN_R⟩ := exists_nat_gt ((5 / 3 : ℝ) * ((N_cs : ℝ) + (k : ℝ) + 3))
  refine ⟨max N_bip (max N_lw (max N_card (max N_cs (N_R + k + 2)))),
    fun {V} _ _ G _ hn hG {x z} hx_nn hx_le hxz heig ↦ ?_⟩
  set n := Fintype.card V
  have hfree_bip : FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (n - k))) :=
    hN_bip n ((le_max_left _ _).trans hn)
  have hG_free : FamilyFree ℱ G := (isGraphInSPEX_iff.mp hG).1
  have hn_lw : N_lw ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_card : N_card ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn_cs : N_cs ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hn_NR : N_R + k + 2 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  intro L' R
  set E := (Finset.univ \ L') \ R
  by_contra hE_ne_empty
  have hE_ne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE_ne_empty
  have hL'_card : L'.card = k := hN_card G hn_card hfree_bip hG hx_nn hx_le hxz heig
  have hz_L' : z ∈ L' := Finset.mem_filter.mpr ⟨Finset.mem_univ z, by linarith [hxz]⟩
  have hL'_lb : ∀ w ∈ L', 1 - 1 / (4 * (k : ℝ) ^ 3) ≤ x w := fun w hw ↦
    (hN_lw G hn_lw hfree_bip hG hx_nn hx_le hxz heig w (Finset.mem_filter.mp hw).2).1
  have hout_ub : ∀ u, u ∉ L' → x u ≤ η := fun u hu ↦ by
    simp only [L', Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu; exact hu.le
  have hR_sub : R ⊆ Finset.univ \ L' := Finset.filter_subset _ _
  have hR_adj : ∀ u ∈ R, ∀ w ∈ L', G.Adj u w := fun u hu ↦ (Finset.mem_filter.mp hu).2
  have hmiss_E : ∀ u ∈ E, ∃ w ∈ L', ¬ G.Adj u w := fun u hu ↦ by
    obtain ⟨hu_out, hu_notR⟩ := Finset.mem_sdiff.mp hu
    contrapose! hu_notR; exact Finset.mem_filter.mpr ⟨hu_out, hu_notR⟩
  have hdeg_R_out : ∀ u, u ∉ L' → (G.neighborFinset u ∩ R).card ≤ m - 1 := fun u hu_out ↦ by
    by_contra! hgt
    obtain ⟨B, hB_sub, hB_card⟩ :=
      Finset.exists_subset_card_eq (by omega : m ≤ (G.neighborFinset u ∩ R).card)
    have hcard_ins : (insert u L').card = k + 1 := by
      rw [Finset.card_insert_of_notMem hu_out, hL'_card]
    have hdisj : Disjoint (insert u L') B := Finset.disjoint_left.mpr fun a ha hb ↦ by
      obtain ⟨hb_nb, hbR⟩ := Finset.mem_inter.mp (hB_sub hb)
      rcases Finset.mem_insert.mp ha with rfl | haL
      · exact G.notMem_neighborFinset_self a hb_nb
      · exact (Finset.mem_sdiff.mp (hR_sub hbR)).2 haL
    have hadj : ∀ a ∈ insert u L', ∀ b ∈ B, G.Adj a b := fun a ha b hb ↦ by
      obtain ⟨hb_nb, hbR⟩ := Finset.mem_inter.mp (hB_sub hb)
      rcases Finset.mem_insert.mp ha with rfl | haL
      · exact (mem_neighborFinset G a b).mp hb_nb
      · exact (hR_adj b hbR a haL).symm
    exact hG_free F hF (hF_sub.trans
      (completeBipartiteGraph_isContained_of_disjoint hdisj hcard_ins hB_card hadj))
  have hdeg_R : ∀ u ∈ E, (G.neighborFinset u ∩ R).card ≤ m := fun u hu ↦
    (hdeg_R_out u (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).2).trans (Nat.sub_le m 1)
  have hR_large : N_cs + 2 ≤ R.card := by
    let nonNbr : V → Finset V := fun w ↦ Finset.univ \ G.neighborFinset w
    have hE_bi : E ⊆ L'.biUnion nonNbr := fun u hu ↦ by
      obtain ⟨w, hwL, hnw⟩ := hmiss_E u hu
      exact Finset.mem_biUnion.mpr ⟨w, hwL, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u,
        fun h ↦ hnw ((mem_neighborFinset G w u).mp h).symm⟩⟩
    have hnon_ub : ∀ w ∈ L', ((nonNbr w).card : ℝ) ≤ (2 / (5 * (k : ℝ) ^ 3)) * (n : ℝ) :=
      fun w hw ↦ by
        have hdw := (hN_lw G hn_lw hfree_bip hG hx_nn hx_le hxz heig w
          (Finset.mem_filter.mp hw).2).2
        have hcard : (nonNbr w).card + G.degree w = n := by
          dsimp only [n]; rw [← G.card_neighborFinset_eq_degree w, ← Finset.card_univ (α := V)]
          exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
        have hcast : ((nonNbr w).card : ℝ) + (G.degree w : ℝ) = (n : ℝ) := by exact_mod_cast hcard
        linarith
    have hc1 : (E.card : ℝ) ≤ ∑ w ∈ L', ((nonNbr w).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hE_bi).trans Finset.card_biUnion_le
    have hc2 := (Finset.sum_le_sum hnon_ub).trans_eq
      (by rw [Finset.sum_const, hL'_card, nsmul_eq_mul])
    have hfrac : (k : ℝ) * (2 / (5 * (k : ℝ) ^ 3)) ≤ 2 / 5 :=
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ hk_r (n := 2))) (by positivity)).trans_eq (by field_simp)
    have hE_ub : (E.card : ℝ) ≤ (2 / 5) * (n : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg (α := ℝ) n)]
    have hpart_n : E.card + R.card + k = n := by
      have h1 := Finset.card_sdiff_add_card_eq_card hR_sub
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L')
      dsimp only [E, n]; rw [Finset.card_univ, hL'_card] at h2; omega
    have hpart_r : (E.card : ℝ) + (R.card : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast hpart_n
    have hn_gt_NR : (N_R : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N_R < n)
    exact_mod_cast (by linarith [hN_R] : (N_cs : ℝ) + 2 < (R.card : ℝ)).le
  have hδ : 0 < (1 - 1 / (4 * (k : ℝ) ^ 3)) - (2 * C + (m : ℝ)) * η := sub_pos.mpr hviii
  obtain ⟨hone, hall_E⟩ := exists_low_deg_and_iterated_rewire hG_free hC_ex rfl hR_sub hdeg_R
    hmiss_E hx_nn hη.le hL'_lb hout_ub
  set Gstar := rewireSet G L' E
  have hdisj_EL : Disjoint E L' := Finset.disjoint_left.mpr fun u huE huL ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp huE).1).2 huL
  have hlt_sp := adjSpectralRadius_lt_rewireSet G hE_ne hdisj_EL hx_nn hxz hz_L' heig hδ hall_E
  have hnot_free_star : ¬ FamilyFree ℱ Gstar := fun hfree ↦
    hlt_sp.not_ge ((isGraphInSPEX_iff_forall_le.mp hG).2 hfree)
  have hcompl_card : (Finset.univ \ L').card = n - k := by
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L')
    dsimp only [n]; rw [Finset.card_univ, hL'_card] at h2; omega
  have hx_ne : x ≠ 0 := fun h ↦ by have hz0 : x z = 0 := congrFun h z; linarith
  have hall_nn : 0 ≤ x ⬝ᵥ ((Gstar.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) :=
    (mul_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun v _ ↦ hx_nn v)) hδ.le).trans hall_E
  rcases hcs with ha_cs | hb_cs | hc_cs | ⟨hfin, hmax_lt⟩
  · -- Case 2, Subcase (a): EX^{K_{k, r-k}} ∋ K_{k, r-k}
    classical
    have hLR_ub := induce_union_edges_le_exContains hG_free hR_sub hR_adj hL'_card
    have hm'_ex : IsGraphInEXContains (completeBipartiteGraph (Fin k) (Fin R.card)) ℱ
        (completeBipartiteGraph (Fin k) (Fin R.card)) :=
      Nat.add_sub_cancel_left k R.card ▸ ha_cs (k + R.card) (by omega)
    have hex_eq := (isGraphInEXContains_iff.mp hm'_ex).2.2
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      card_edgeFinset_completeBipartite_fin] at hex_eq
    have hGL0 : (G.induce (L' : Set V)).edgeFinset.card = 0 := by omega
    have hGR0 : (G.induce (R : Set V)).edgeFinset.card = 0 := by omega
    have hGL_bot : Gstar.induce (L' : Set V) = ⊥ := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      have haE : a ∉ E := fun h ↦ Finset.disjoint_left.mp hdisj_EL h ha
      have hbE : b ∉ E := fun h ↦ Finset.disjoint_left.mp hdisj_EL h hb
      simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
      rw [show Gstar.Adj a b ↔ G.Adj a b by simp [Gstar, rewireSet_def, haE, hbE]]
      exact fun hadj ↦ by
        have := Finset.card_pos.mpr ⟨_, G.mk_mem_interedges_iff.mpr ⟨ha, hb, hadj⟩⟩
        have := card_interedges_self_eq_two_mul_induce G L'; omega
    have hGU_bot : Gstar.induce ((Finset.univ \ L' : Finset V) : Set V) = ⊥ := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
      intro hadj
      obtain ⟨haR, hbR, hadjG⟩ := (rewireSet_adj_sdiff_iff (G := G) rfl ha hb).mp hadj
      have := Finset.card_pos.mpr ⟨_, G.mk_mem_interedges_iff.mpr ⟨haR, hbR, hadjG⟩⟩
      have := card_interedges_self_eq_two_mul_induce G R; omega
    have hstar_cross : ∀ u ∈ L', ∀ w ∉ L', Gstar.Adj u w := fun u hu w hw ↦ by
      have huE : u ∉ E := fun h ↦ Finset.disjoint_left.mp hdisj_EL h hu
      by_cases hwE : w ∈ E
      · simp [Gstar, rewireSet_def, huE, hwE, hu]
      · have hwR : w ∈ R := by
          by_contra h; exact hwE (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ w, hw⟩, h⟩)
        simpa [Gstar, rewireSet_def, huE, hwE] using (hR_adj w hwR u hu).symm
    let eGL : Gstar.induce (L' : Set V) ≃g (⊥ : SimpleGraph (Fin k)) :=
      { toEquiv := L'.equivFinOfCardEq hL'_card, map_rel_iff' := by simp [hGL_bot] }
    let eGU : Gstar.induce ((Finset.univ \ L' : Finset V) : Set V) ≃g
        (⊥ : SimpleGraph (Fin (n - k))) :=
      { toEquiv := (Finset.univ \ L').equivFinOfCardEq hcompl_card
        map_rel_iff' := by simp [hGU_bot] }
    have eJoin : (⊥ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))) =
        completeBipartiteGraph (Fin k) (Fin (n - k)) := by ext (a | b) (a' | b') <;> simp
    let eStar : Gstar ≃g completeBipartiteGraph (Fin k) (Fin (n - k)) :=
      (joinInduceComplIso Gstar L' hstar_cross).symm.trans (eJoin ▸ joinIsoCongr eGL eGU)
    exact hnot_free_star (eStar.familyFree_iff.mpr hfree_bip)
  · -- Case 2, Subcase (b): EX^{K_{k, r-k}} ∋ K_k + \overline{K_{r-k}}
    classical
    have hLR_ub := induce_union_edges_le_exContains hG_free hR_sub hR_adj hL'_card
    have hm'_ex : IsGraphInEXContains (completeBipartiteGraph (Fin k) (Fin R.card)) ℱ
        ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin R.card))) :=
      Nat.add_sub_cancel_left k R.card ▸ hb_cs (k + R.card) (by omega)
    have hex_eq := (isGraphInEXContains_iff.mp hm'_ex).2.2
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, card_edgeFinset_join_top_eq,
      card_edgeFinset_bot_any, add_zero] at hex_eq
    have hsum_le : (G.induce (L' : Set V)).edgeFinset.card +
        (G.induce (R : Set V)).edgeFinset.card ≤ k.choose 2 + 0 := by omega
    have hGR_pos : 0 + 1 ≤ (G.induce (R : Set V)).edgeFinset.card := by
      by_contra! h0
      have hcont := isContained_join_top_of_sdiff (H := Gstar) hL'_card (H_right := ⊥)
        ((Finset.univ \ L').equivFinOfCardEq hcompl_card) fun a b hab ↦ by
          obtain ⟨haR, hbR, hadjG⟩ := (rewireSet_adj_sdiff_iff (G := G) rfl a.2 b.2).mp hab
          have := Finset.card_pos.mpr ⟨_, G.mk_mem_interedges_iff.mpr ⟨haR, hbR, hadjG⟩⟩
          have := card_interedges_self_eq_two_mul_induce G R; omega
      exact hnot_free_star ((isGraphInEXContains_iff.mp (hb_cs n hn_cs)).2.1.of_isContained hcont)
    let G2 := completeLeftWithRight L' (fun _ _ : V ↦ False) (fun _ _ h ↦ h) (fun _ h ↦ h)
    have hpos_G2 := quad_sub_completeLeftWithRight_pos G hR_sub hR_adj rfl hL'_card
      (fun _ _ ↦ False) (fun _ _ h ↦ h) (fun _ h ↦ h) (fun _ _ h ↦ h.elim) (c₀ := 0) (by simp)
      hsum_le hGR_pos hx_nn hη.le hη_half (fun w hw ↦ h34_lb.trans (hL'_lb w hw)) hout_ub
    have htel : x ⬝ᵥ ((G2.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
        x ⬝ᵥ ((G2.adjMatrix ℝ - Gstar.adjMatrix ℝ) *ᵥ x) +
          x ⬝ᵥ ((Gstar.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) := by
      simp only [Matrix.sub_mulVec, dotProduct_sub]; ring
    have hlt_G2 : G.adjSpectralRadius < G2.adjSpectralRadius :=
      adjSpectralRadius_lt_of_quad_sub_pos hx_ne heig (by linarith)
    let eGU : G2.induce ((Finset.univ \ L' : Finset V) : Set V) ≃g
        (⊥ : SimpleGraph (Fin (n - k))) :=
      { toEquiv := (Finset.univ \ L').equivFinOfCardEq hcompl_card
        map_rel_iff' := fun {a b} ↦ by
          simp [G2, completeLeftWithRight, (Finset.mem_sdiff.mp a.2).2,
            (Finset.mem_sdiff.mp b.2).2] }
    have hG2_free := (completeLeftWithRightIsoJoin hL'_card eGU).familyFree_iff.mpr
      (isGraphInEXContains_iff.mp (hb_cs n hn_cs)).2.1
    exact hlt_G2.not_ge ((isGraphInSPEX_iff_forall_le.mp hG).2 hG2_free)
  · -- Case 2, Subcase (c): EX^{K_{k, r-k}} ∋ joinTopEdgeBot k (r - k)
    classical
    have hLR_ub := induce_union_edges_le_exContains hG_free hR_sub hR_adj hL'_card
    have hm'_ex : IsGraphInEXContains (completeBipartiteGraph (Fin k) (Fin R.card)) ℱ
        (joinTopEdgeBot k R.card) :=
      Nat.add_sub_cancel_left k R.card ▸ hc_cs (k + R.card) (by omega)
    have hex_eq := (isGraphInEXContains_iff.mp hm'_ex).2.2
    have hR2 : 2 ≤ R.card := by omega
    have hite : (if 2 ≤ R.card then 1 else 0) = 1 := by simp [hR2]
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, card_edgeFinset_joinTopEdgeBot,
      hite] at hex_eq
    have hsum_le : (G.induce (L' : Set V)).edgeFinset.card +
        (G.induce (R : Set V)).edgeFinset.card ≤ k.choose 2 + 1 := by omega
    set U := Finset.univ \ L'
    have hGR_ge2 : 1 + 1 ≤ (G.induce (R : Set V)).edgeFinset.card := by
      by_contra! hle1
      have hex_U_emb : ∃ eU : (U : Set V) ≃ Fin (n - k),
          ∀ a b : (U : Set V), Gstar.Adj a.1 b.1 → (edgePlusBot (n - k)).Adj (eU a) (eU b) := by
        by_cases hex_e : ∃ a b : (U : Set V), Gstar.Adj a.1 b.1
        · obtain ⟨a₀, b₀, hab₀⟩ := hex_e
          have hne₀ : a₀ ≠ b₀ := fun h ↦ Gstar.loopless.irrefl a₀.1 (congrArg Subtype.val h ▸ hab₀)
          obtain ⟨_, eU', he₀, he₁⟩ := single_edge_equiv_edgePlusBot hne₀
          let eU : (U : Set V) ≃ Fin (n - k) :=
            eU'.trans (finCongr ((Fintype.card_coe U).trans hcompl_card))
          refine ⟨eU, fun a b hab ↦ ?_⟩
          obtain ⟨ha₀R, hb₀R, hadj₀⟩ := (rewireSet_adj_sdiff_iff (G := G) rfl a₀.2 b₀.2).mp hab₀
          obtain ⟨haR, hbR, hadjG⟩ := (rewireSet_adj_sdiff_iff (G := G) rfl a.2 b.2).mp hab
          have hcard2 := card_interedges_self_eq_two_mul_induce G R
          have hpair_sub : {(a₀.1, b₀.1), (b₀.1, a₀.1)} ⊆ G.interedges R R := fun p hp ↦ by
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · exact G.mk_mem_interedges_iff.mpr ⟨ha₀R, hb₀R, hadj₀⟩
            · rw [Finset.mem_singleton.mp hp']
              exact G.mk_mem_interedges_iff.mpr ⟨hb₀R, ha₀R, hadj₀.symm⟩
          have hP_eq : {(a₀.1, b₀.1), (b₀.1, a₀.1)} = G.interedges R R :=
            Finset.eq_of_subset_of_card_le hpair_sub (by
              rw [Finset.card_pair fun h ↦ hadj₀.ne (Prod.mk.inj h).1]; omega)
          have hmemP : (a.1, b.1) ∈ ({(a₀.1, b₀.1), (b₀.1, a₀.1)} : Finset (V × V)) :=
            hP_eq.symm ▸ G.mk_mem_interedges_iff.mpr ⟨haR, hbR, hadjG⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemP
          rcases hmemP with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
          · obtain rfl : a = a₀ := Subtype.ext ha_eq; obtain rfl : b = b₀ := Subtype.ext hb_eq
            simp [edgePlusBot_adj, eU, he₀, he₁]
          · obtain rfl : a = b₀ := Subtype.ext ha_eq; obtain rfl : b = a₀ := Subtype.ext hb_eq
            simp [edgePlusBot_adj, eU, he₀, he₁]
        · push Not at hex_e
          exact ⟨U.equivFinOfCardEq hcompl_card, fun a b hab ↦ (hex_e a b hab).elim⟩
      obtain ⟨eU, heU⟩ := hex_U_emb
      have hcont := isContained_join_top_of_sdiff hL'_card eU heU
      exact hnot_free_star ((isGraphInEXContains_iff.mp (hc_cs n hn_cs)).2.1.of_isContained hcont)
    obtain ⟨⟨u₀, u₁⟩, hp⟩ := Finset.card_pos.mp (by
      rw [card_interedges_self_eq_two_mul_induce G R]; omega : 0 < (G.interedges R R).card)
    obtain ⟨hu₀R, hu₁R, hu₀₁⟩ := G.mk_mem_interedges_iff.mp hp
    have hu_ne : u₀ ≠ u₁ := hu₀₁.ne
    let P : V → V → Prop := fun a b ↦ (a = u₀ ∧ b = u₁) ∨ (a = u₁ ∧ b = u₀)
    have hPsym : ∀ a b, P a b → P b a := fun _ _ h ↦ h.symm.imp And.symm And.symm
    have hPirr : ∀ a, ¬ P a a := fun _ h ↦ by
      rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact hu_ne h2
      · exact hu_ne h2.symm
    have hP_sub : ∀ a b, P a b → a ∈ R ∧ b ∈ R ∧ G.Adj a b := fun _ _ h ↦ by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hu₀R, hu₁R, hu₀₁⟩
      · exact ⟨hu₁R, hu₀R, hu₀₁.symm⟩
    have hP_card : ((U ×ˢ U).filter fun p ↦ P p.1 p.2).card = 2 * 1 := by
      have hset : ((U ×ˢ U).filter fun p ↦ P p.1 p.2) = {(u₀, u₁), (u₁, u₀)} := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, P]
        refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨hR_sub ‹_›, hR_sub ‹_›⟩
      rw [hset, Finset.card_pair fun h ↦ hu_ne (Prod.mk.inj h).1]
    let G2 := completeLeftWithRight L' P hPsym hPirr
    have hpos_G2 := quad_sub_completeLeftWithRight_pos G hR_sub hR_adj rfl hL'_card P hPsym hPirr
      hP_sub hP_card hsum_le hGR_ge2 hx_nn hη.le hη_half
      (fun w hw ↦ h34_lb.trans (hL'_lb w hw)) hout_ub
    have htel : x ⬝ᵥ ((G2.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
        x ⬝ᵥ ((G2.adjMatrix ℝ - Gstar.adjMatrix ℝ) *ᵥ x) +
          x ⬝ᵥ ((Gstar.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) := by
      simp only [Matrix.sub_mulVec, dotProduct_sub]; ring
    have hlt_G2 : G.adjSpectralRadius < G2.adjSpectralRadius :=
      adjSpectralRadius_lt_of_quad_sub_pos hx_ne heig (by linarith)
    let u₀U : (U : Set V) := ⟨u₀, hR_sub hu₀R⟩; let u₁U : (U : Set V) := ⟨u₁, hR_sub hu₁R⟩
    obtain ⟨_, eU', he₀, he₁⟩ := single_edge_equiv_edgePlusBot
      (show u₀U ≠ u₁U from fun h ↦ hu_ne (congrArg Subtype.val h))
    let eU : (U : Set V) ≃ Fin (n - k) :=
      eU'.trans (finCongr ((Fintype.card_coe U).trans hcompl_card))
    have hval_iff : ∀ (w : (U : Set V)) {u_t : (U : Set V)} {c : ℕ},
        (eU' u_t).val = c → ((eU' w).val = c ↔ w.1 = u_t.1) := fun w {u_t c} hc ↦
      ⟨fun h ↦ congrArg Subtype.val (eU'.injective (Fin.ext (h.trans hc.symm))),
       fun h ↦ by obtain rfl : w = u_t := Subtype.ext h; exact hc⟩
    let eGU : G2.induce (U : Set V) ≃g edgePlusBot (n - k) :=
      { toEquiv := eU
        map_rel_iff' := fun {a b} ↦ by
          change (edgePlusBot (n - k)).Adj (eU a) (eU b) ↔ G2.Adj a.1 b.1
          simp only [G2, completeLeftWithRight, (Finset.mem_sdiff.mp a.2).2,
            (Finset.mem_sdiff.mp b.2).2, ↓reduceIte, P, edgePlusBot_adj, eU, Equiv.trans_apply,
            finCongr_apply, Fin.val_cast, hval_iff a he₀, hval_iff b he₁, hval_iff a he₁,
            hval_iff b he₀, u₀U, u₁U] }
    have hG2_free := (completeLeftWithRightIsoJoin hL'_card eGU).familyFree_iff.mpr
      (isGraphInEXContains_iff.mp (hc_cs n hn_cs)).2.1
    exact hlt_G2.not_ge ((isGraphInSPEX_iff_forall_le.mp hG).2 hG2_free)
  · -- Case 1: ℱ.Finite (single-vertex replacement argument)
    obtain ⟨v, hvE, hv_quad⟩ := hone hE_ne
    have hv_not_L' : v ∉ L' := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvE).1).2
    set G' := rewireSet G L' {v}
    have hlt_G' := adjSpectralRadius_lt_rewireSet G (Finset.singleton_nonempty v)
      (Finset.disjoint_singleton_left.mpr hv_not_L') hx_nn hxz hz_L' heig hδ
      (by simpa using hv_quad)
    have hnot_free_G' : ¬ FamilyFree ℱ G' := fun hfree ↦
      hlt_G'.not_ge ((isGraphInSPEX_iff_forall_le.mp hG).2 hfree)
    rw [familyFree_iff] at hnot_free_G'; push Not at hnot_free_G'
    obtain ⟨F₀, hF₀, ⟨f⟩⟩ := hnot_free_G'
    have hF₀_le : F₀.1 ≤ familyMaxOrder ℱ hfin := fst_le_familyMaxOrder hfin hF₀
    have himg_lt : (Finset.univ.image f).card < R.card :=
      Finset.card_image_le.trans_lt (by rw [Finset.card_fin]; omega)
    obtain ⟨u₀, hu₀_mem⟩ := Finset.nonempty_of_ne_empty fun hemp ↦
      himg_lt.not_ge (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    obtain ⟨hu₀R, hu₀_nimg⟩ := Finset.mem_sdiff.mp hu₀_mem
    have hu₀_ne_f : ∀ i : Fin F₀.1, f i ≠ u₀ := fun i hi ↦
      hu₀_nimg (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    let g : Fin F₀.1 → V := fun i ↦ if f i = v then u₀ else f i
    have hg_inj : Function.Injective g := fun i j hij ↦ by
      dsimp only [g] at hij
      by_cases hi : f i = v <;> by_cases hj : f j = v
      · exact f.injective (hi.trans hj.symm)
      · simp only [hi, hj, ↓reduceIte] at hij; exact (hu₀_ne_f j hij.symm).elim
      · simp only [hi, hj, ↓reduceIte] at hij; exact (hu₀_ne_f i hij).elim
      · simp only [hi, hj, ↓reduceIte] at hij; exact f.injective hij
    refine hG_free F₀ hF₀ ⟨⟨⟨g, fun {i j} hij ↦ ?_⟩, hg_inj⟩⟩
    have hadj' : G'.Adj (f i) (f j) := f.toHom.map_adj hij
    dsimp only [g]
    by_cases hi : f i = v <;> by_cases hj : f j = v
    · exact (hadj'.ne (hi.trans hj.symm)).elim
    · simp only [hi, hj, ↓reduceIte]
      exact hR_adj u₀ hu₀R (f j) (by rw [hi] at hadj'; simpa [G', rewireSet_def, hj] using hadj')
    · simp only [hi, hj, ↓reduceIte]
      exact (hR_adj u₀ hu₀R (f i)
        (by rw [hj] at hadj'; simpa [G', rewireSet_def, hi] using hadj')).symm
    · simp only [hi, hj, ↓reduceIte]; simpa [G', rewireSet_def, hi, hj] using hadj'

/-! ### 5. Proposition 2.2 (`\label{common result}`) and Theorem 1.1 Case (a) -/

/-- **Proposition 2.2 — full structural partition (`\label{common result}`, `main2.tex` lines
241–242 and 405)**: under any case (a)–(f) of Theorem 1.1, there exists `m ≥ 1` such that for
sufficiently large `n = Fintype.card V`, every `G` with `IsGraphInSPEX ℱ G` and every max-normalized
Perron vector `x` (`0 ≤ x u ≤ 1`, `x z = 1`) admit a `k`-vertex set `L'` (`z ∈ L'`) with
`x w ≥ 1 - 1 / (4 k³)` on `L'`, all cross edges between `L'` and `Finset.univ \ L'` present, and
every vertex outside `L'` having at most `m - 1` neighbors in `Finset.univ \ L'`. -/
theorem exists_common_spex_partition {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ}
    (hk : 1 ≤ k) (hex : (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ))
    (hcase : CommonCaseSetup ℱ k) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ N₀ : ℕ,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V → IsGraphInSPEX ℱ G →
        ∀ {x : V → ℝ} {z : V}, (∀ u, 0 ≤ x u) → (∀ u, x u ≤ 1) → x z = 1 →
          G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
          ∃ L' : Finset V, L'.card = k ∧ z ∈ L' ∧
            (∀ w ∈ L', 1 - 1 / (4 * (k : ℝ) ^ 3) ≤ x w) ∧
            (∀ u ∈ L', ∀ w ∉ L', G.Adj u w) ∧
            (∀ v ∉ L', (G.neighborFinset v ∩ (Finset.univ \ L')).card ≤ m - 1) := by
  obtain ⟨C, hC, hC_ex⟩ := (isBigO_exFamily_iff ℱ).mp hex
  obtain ⟨F, hF, m, hm, hF_sub⟩ :=
    exists_isContained_completeBipartite_fin_of_not_familyFree_infinite hnot_bip
  obtain ⟨η, ε, σ, β, hη, hε, hσ, hβ, hi, hii, _, _, hiv, hv_ineq, hvi, hvii, hviii⟩ :=
    exists_common_constants hk hC m
  obtain ⟨N_bip, hN_bip⟩ := Filter.eventually_atTop.mp
    hcase.eventually_familyFree_completeBipartite
  obtain ⟨N_lw, hN_lw⟩ := large_weight_eigenweight_and_degree hk hC hε hσ hβ hi hii hiv hv_ineq
    hvi hvii hC_ex hnot_bip
  obtain ⟨N_card, hN_card⟩ := card_large_weight_eq hk hC hη hε hσ hβ hi hii hiv hv_ineq hvi hvii
    hC_ex hnot_bip
  obtain ⟨N_E, hN_E⟩ := exceptional_set_empty hk hC hC_ex hF hm hF_sub hη hε hσ hβ hi hii hiv
    hv_ineq hvi hvii hviii hnot_bip hcase
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hη_le_1 : η ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (k : ℝ) + ε) hη.le, sq_nonneg ε]
  refine ⟨m, hm, max N_bip (max N_lw (max N_card N_E)),
    fun {V} _ _ G _ hn hG {x z} hx_nn hx_le hxz heig ↦ ?_⟩
  have hfree_bip := hN_bip (Fintype.card V) ((le_max_left _ _).trans hn)
  have hG_free : FamilyFree ℱ G := (isGraphInSPEX_iff.mp hG).1
  let L' : Finset V := Finset.univ.filter fun v ↦ η ≤ x v
  have hL'_card : L'.card = k := hN_card G
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    hfree_bip hG hx_nn hx_le hxz heig
  have hE_emp := hN_E G ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hn))) hG hx_nn hx_le hxz heig
  have hadj_cross : ∀ u ∈ L', ∀ w ∉ L', G.Adj u w := fun u hu w hw ↦
    ((Finset.mem_filter.mp (Finset.sdiff_eq_empty_iff_subset.mp hE_emp
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩))).2 u hu).symm
  refine ⟨L', hL'_card, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hxz.symm ▸ hη_le_1⟩,
    fun w hw ↦ (hN_lw G ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
      hfree_bip hG hx_nn hx_le hxz heig w (Finset.mem_filter.mp hw).2).1,
    hadj_cross, fun v hv_out ↦ ?_⟩
  by_contra! hgt
  obtain ⟨B, hB_sub, hB_card⟩ :=
    Finset.exists_subset_card_eq (by omega : m ≤ (G.neighborFinset v ∩ (Finset.univ \ L')).card)
  have hcard_ins : (insert v L').card = k + 1 := by
    rw [Finset.card_insert_of_notMem hv_out, hL'_card]
  have hdisj : Disjoint (insert v L') B := Finset.disjoint_left.mpr fun a ha hb ↦ by
    obtain ⟨hb_nb, hb_out⟩ := Finset.mem_inter.mp (hB_sub hb)
    rcases Finset.mem_insert.mp ha with rfl | haL
    · exact G.notMem_neighborFinset_self a hb_nb
    · exact (Finset.mem_sdiff.mp hb_out).2 haL
  have hadj : ∀ a ∈ insert v L', ∀ b ∈ B, G.Adj a b := fun a ha b hb ↦ by
    obtain ⟨hb_nb, hb_out⟩ := Finset.mem_inter.mp (hB_sub hb)
    rcases Finset.mem_insert.mp ha with rfl | haL
    · exact (mem_neighborFinset G a b).mp hb_nb
    · exact hadj_cross a haL b (Finset.mem_sdiff.mp hb_out).2
  exact hG_free F hF (hF_sub.trans
    (completeBipartiteGraph_isContained_of_disjoint hdisj hcard_ins hB_card hadj))

/-- **Proposition 2.2 (`\label{common result}`, `main2.tex` lines 241–242)**: on an arbitrary
finite vertex type `V`, under any case (a)–(f) of Theorem 1.1, for sufficiently large
`n = Fintype.card V`, every `G` with `IsGraphInSPEX ℱ G` contains `K_{k, n - k}`. -/
theorem completeBipartiteGraph_isContained_of_isGraphInSPEX
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (hk : 1 ≤ k)
    (hex : (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ))
    (hcase : CommonCaseSetup ℱ k) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      N₀ ≤ Fintype.card V → IsGraphInSPEX ℱ G →
        completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k)) ⊑ G := by
  obtain ⟨_, _, N₀, hN₀⟩ := exists_common_spex_partition hk hex hnot_bip hcase
  refine ⟨max k (max 1 N₀), fun {V} _ G hn hG ↦ ?_⟩
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
  obtain ⟨x, z, hx_nn, hx_le, hxz, heig⟩ := exists_maxNorm_eigenvector_adjSpectralRadius G
  obtain ⟨L', hL'_card, _, _, hadj, _⟩ := hN₀ G
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) hG hx_nn hx_le hxz heig
  have hcompl_card : (Finset.univ \ L').card = Fintype.card V - k := by
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L')
    rw [Finset.card_univ, hL'_card] at h2; omega
  exact completeBipartiteGraph_isContained_of_disjoint Finset.disjoint_sdiff hL'_card hcompl_card
    fun u hu w hw ↦ hadj u hu w (Finset.mem_sdiff.mp hw).2

/-- Eventual `SPEXFamily n ℱ` dominating-part form of Proposition 2.2 (`\label{common result}`). -/
theorem eventually_spexFamily_exists_left_part {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ}
    (hk : 1 ≤ k) (hex : (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ))
    (hcase : CommonCaseSetup ℱ k) :
    ∀ᶠ n in Filter.atTop, ∀ G ∈ SPEXFamily n ℱ,
      ∃ L' : Finset (Fin n), L'.card = k ∧ ∀ u ∈ L', ∀ w ∉ L', G.Adj u w := by
  obtain ⟨_, _, N₀, hN₀⟩ := exists_common_spex_partition hk hex hnot_bip hcase
  refine Filter.eventually_atTop.mpr ⟨max 1 N₀, fun n hn G hG ↦ ?_⟩
  classical
  have : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)⟩⟩
  obtain ⟨x, z, hx_nn, hx_le, hxz, heig⟩ := exists_maxNorm_eigenvector_adjSpectralRadius G
  obtain ⟨L', hL'_card, _, _, hadj, _⟩ := hN₀ G (by simpa using (le_max_right _ _).trans hn)
    (isGraphInSPEX_fin_iff.mpr hG) hx_nn hx_le hxz heig
  exact ⟨L', hL'_card, hadj⟩

/-- **Proposition 2.2 (`\label{common result}`, `main2.tex` lines 241–242)**: under any case
(a)–(f) of Theorem 1.1, for all sufficiently large `n`, every `G ∈ SPEXFamily n ℱ` contains
`completeBipartiteGraph (Fin k) (Fin (n - k))`. -/
theorem eventually_spexFamily_contains_completeBipartite {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {k : ℕ} (hk : 1 ≤ k)
    (hex : (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ))
    (hcase : CommonCaseSetup ℱ k) :
    ∀ᶠ n in Filter.atTop, ∀ G ∈ SPEXFamily n ℱ,
      completeBipartiteGraph (Fin k) (Fin (n - k)) ⊑ G := by
  refine (eventually_spexFamily_exists_left_part hk hex hnot_bip hcase).mono fun n hn G hG ↦ ?_
  obtain ⟨L', hL'_card, hadj⟩ := hn G hG
  have hcompl_card : (Finset.univ \ L').card = n - k := by
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L')
    rw [Finset.card_fin, hL'_card] at h2; omega
  exact completeBipartiteGraph_isContained_of_disjoint Finset.disjoint_sdiff hL'_card hcompl_card
    fun u hu w hw ↦ hadj u hu w (Finset.mem_sdiff.mp hw).2

/-- **Theorem 1.1 Case (a) (`\label{Thm big ex spex}`, `main2.tex` line 120 & line 434)**: if
`ex(n, ℱ) = O(n)`, `K_{k+1, ∞}` is not `ℱ`-free, and `K_{k, n - k} ∈ EX^{K_{k, n - k}}(n, ℱ)`
eventually, then eventually `G ∈ SPEXFamily n ℱ ↔ Nonempty (G ≃g K_{k, n - k})`. -/
theorem spexFamily_case_a {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (hk : 1 ≤ k)
    (hex : (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ))
    (ha : ∀ᶠ n in Filter.atTop, IsGraphInEXContains
      (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
      (completeBipartiteGraph (Fin k) (Fin (n - k)))) :
    ∀ᶠ n in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      G ∈ SPEXFamily n ℱ ↔ Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin (n - k))) := by
  have hev_cont := eventually_spexFamily_contains_completeBipartite hk hex hnot_bip (Or.inl ha)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ha.and hev_cont)
  refine Filter.eventually_atTop.mpr ⟨max k N₁, fun n hn G ↦ ?_⟩
  classical
  have hkn : k ≤ n := (le_max_left _ _).trans hn
  obtain ⟨ha_n, hcont_n⟩ := hN₁ n ((le_max_right _ _).trans hn)
  set H₀ := completeBipartiteGraph (Fin k) (Fin (n - k))
  have ha_iff := isGraphInEXContains_iff.mp ha_n
  have hcard_H₀ : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hex_eq : H₀.edgeFinset.card = exContains n H₀ ℱ := by rw [ha_iff.2.2, hcard_H₀]
  have hspex_iso : ∀ K ∈ SPEXFamily n ℱ, Nonempty (K ≃g H₀) := fun K hK ↦ by
    obtain ⟨f⟩ := hcont_n K hK
    let e : Fin k ⊕ Fin (n - k) ≃ Fin n := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨f.injective, hcard_H₀.trans (Fintype.card_fin n).symm⟩)
    let K' : SimpleGraph (Fin k ⊕ Fin (n - k)) := K.comap e
    let ψ : K' ≃g K := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hK_ub := card_edgeFinset_le_exContains_of_fintype (hcont_n K hK)
      (isGraphInSPEX_iff.mp (isGraphInSPEX_fin_iff.mpr hK)).1
    rw [Fintype.card_fin, ← hex_eq, ← ψ.card_edgeFinset_eq] at hK_ub
    have heq : H₀.edgeFinset = K'.edgeFinset :=
      Finset.eq_of_subset_of_card_le (edgeFinset_mono fun x y hxy ↦ f.toHom.map_adj hxy) hK_ub
    have hH₀_eq : H₀ = K' := by
      ext x y; rw [← mem_edgeSet, ← mem_edgeFinset, heq, mem_edgeFinset, mem_edgeSet]
    exact ⟨(hH₀_eq ▸ ψ).symm⟩
  refine ⟨hspex_iso G, fun ⟨e_iso⟩ ↦ ?_⟩
  let eFin : Fin k ⊕ Fin (n - k) ≃ Fin n := Fintype.equivOfCardEq
    (hcard_H₀.trans (Fintype.card_fin n).symm)
  let H_fin : SimpleGraph (Fin n) := H₀.comap eFin.symm
  let ψ_fin : H_fin ≃g H₀ := { toEquiv := eFin.symm, map_rel_iff' := Iff.rfl }
  let S_free : Finset (SimpleGraph (Fin n)) := Finset.univ.filter (FamilyFree ℱ)
  have hS_ne : S_free.Nonempty :=
    ⟨H_fin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ψ_fin.familyFree_iff.mpr ha_iff.2.1⟩⟩
  obtain ⟨G₀, hG₀_mem, hG₀_max⟩ := Finset.exists_mem_eq_sup' hS_ne fun K ↦ K.adjSpectralRadius
  have hG₀_spex : G₀ ∈ SPEXFamily n ℱ := by
    rw [← isGraphInSPEX_fin_iff, isGraphInSPEX_iff_forall_le]
    refine ⟨(Finset.mem_filter.mp hG₀_mem).2, fun K _ hK ↦ ?_⟩
    convert (Finset.le_sup' (s := S_free) (fun M : SimpleGraph (Fin n) ↦ M.adjSpectralRadius)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK⟩)).trans_eq hG₀_max
  obtain ⟨e₀⟩ := hspex_iso G₀ hG₀_spex
  exact isGraphInSPEX_fin_iff.mp
    ((isGraphInSPEX_iso_iff (e₀.trans e_iso.symm)).mp (isGraphInSPEX_fin_iff.mpr hG₀_spex))

end Papers.arxiv_2401_07266
