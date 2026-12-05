module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary, K. V. Krishna,
   "Word-Representability of Graphs with respect to Split Recomposition", arXiv:2401.01954 (v1),
   https://arxiv.org/abs/2401.01954. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01954.ComparabilityPrimeGraphs

/-!
# Prime Extension Sub-case: Uniform-Plus-Twin Elimination

This module proves the uniform-plus-twin sub-case of the Schmerl–Trotter prime extension lemma:
when an outside vertex `z` is uniform on `U \ {u}` with value `G.Adj z x` and simultaneously a
twin of `w₂ ∈ U \ {u}` on `((U \ {u}) ∪ {y}) \ {w₂}`, a prime extension of cardinality `|U| + 1`
or `|U| + 2` necessarily exists.

## Main declarations

- `Papers.arxiv_2401_01954.prime_extension_unif_plus_twin`: uniform-plus-twin case of prime
  extension.

## Source correspondence

- Supporting order-theoretic ingredient for Section 2 (`paper.tex`,
  line 94) and Section 4.2 (`paper.tex`, line 341): $\mathcal{R}^p(G) = k \iff \dim(P_G) = k$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section PrimeExtensionStep

/-- A module `M` of an induced subgraph on `S` containing a prime subset `P ⊆ S` either meets `P`
in at most one vertex or contains `P` entirely. -/
lemma module_inter_primeSet_le_one_or_subset {W : Type*} [Fintype W] {G : SimpleGraph W}
    {S P M : Set W} [DecidablePred (· ∈ M ∩ P)] (hPS : P ⊆ S) (hP : IsPrimeSet G P)
    (hM : ∀ z ∈ S, z ∉ M → (∀ x ∈ M, G.Adj z x) ∨ (∀ x ∈ M, ¬ G.Adj z x)) :
    (Finset.univ.filter (· ∈ M ∩ P)).card ≤ 1 ∨ P ⊆ M := by
  classical
  by_cases hle1 : (Finset.univ.filter (· ∈ M ∩ P)).card ≤ 1
  · exact Or.inl hle1
  · right
    have hsub : IsModule (G.induce P) {x : P | x.1 ∈ M} := by
      intro ⟨z, hzP⟩ hzM
      rcases hM z (hPS hzP) hzM with hall | hnone
      · left; intro v hvM; exact hall v.1 hvM
      · right; intro v hvM; exact hnone v.1 hvM
    have hne : Subsingleton {x : P | x.1 ∈ M} → False := by
      intro hsub'
      have h1 : 1 < (Finset.univ.filter (· ∈ M ∩ P)).card := by omega
      rw [Finset.one_lt_card] at h1
      obtain ⟨a, ha, b, hb, hab⟩ := h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff] at ha hb
      exact hab (congrArg Subtype.val (congrArg Subtype.val
        (@Subsingleton.elim _ hsub' ⟨⟨a, ha.2⟩, ha.1⟩ ⟨⟨b, hb.2⟩, hb.1⟩)))
    have huniv := hP {x : P | x.1 ∈ M} hsub (not_subsingleton_iff_nontrivial.mp hne)
    intro x hxP
    have hxmem : (⟨x, hxP⟩ : P) ∈ ({y : P | y.1 ∈ M} : Set P) := by rw [huniv]; trivial
    exact hxmem

private lemma adj_eq_xy_of_twin_in_swap {W : Type*} (G : SimpleGraph W)
    {U U_qxw₂ : Set W} {u q s x y : W}
    (hqU : q ∈ U) (hqu : q ≠ u) (hsU : s ∈ U) (hsy : s ≠ y)
    (hxU : x ∉ U) (hxU_qxw₂ : x ∈ U_qxw₂) (hyU_qxw₂ : y ∈ U_qxw₂)
    (hx_agrees : ∀ v ∈ U, v ≠ u → (G.Adj x v ↔ G.Adj u v))
    (hy_agrees : ∀ v ∈ U, v ≠ u → (G.Adj y v ↔ G.Adj u v))
    (htws : ∀ v ∈ U_qxw₂, v ≠ s → (G.Adj q v ↔ G.Adj s v)) :
    G.Adj x s ↔ G.Adj y s := by
  have hxs_q : G.Adj x s ↔ G.Adj q x :=
    (G.adj_comm x s).trans (htws x hxU_qxw₂ (fun h ↦ hxU (h ▸ hsU))).symm
  have hys_q : G.Adj y s ↔ G.Adj q y :=
    (G.adj_comm y s).trans (htws y hyU_qxw₂ hsy.symm).symm
  have hqx_y : G.Adj q x ↔ G.Adj q y := by
    calc G.Adj q x ↔ G.Adj x q := G.adj_comm q x
      _ ↔ G.Adj u q := hx_agrees q hqU hqu
      _ ↔ G.Adj y q := (hy_agrees q hqU hqu).symm
      _ ↔ G.Adj q y := G.adj_comm y q
  exact hxs_q.trans (hqx_y.trans hys_q.symm)

/-- In a swapped prime set `U_qs = (U_prev \ {s}) ∪ {q}` where `r` is a twin of `t ∈ U_qs`,
the twin relation extends to the swapped-out vertex `s`: `G.Adj r s ↔ G.Adj s t`. -/
lemma twin_in_swap_extends_to_swapped_vertex {W : Type*} [Fintype W] (G : SimpleGraph W)
    {U U_qs : Set W} [DecidablePred (· ∈ U)] [DecidablePred (· ∈ U_qs)]
    (hU_qs_prime : IsPrimeSet G U_qs) (h3_qs : 3 ≤ U_qs.ncard)
    (hncard_W : ∀ (S : Set W) [DecidablePred (· ∈ S)],
      S.ncard = (Finset.univ.filter (· ∈ S)).card)
    (hcard_congr : ∀ {S₁ S₂ : Set W} {_ : DecidablePred (· ∈ S₁)}
      {_ : DecidablePred (· ∈ S₂)},
      S₁ = S₂ → (Finset.univ.filter (· ∈ S₁)).card = (Finset.univ.filter (· ∈ S₂)).card)
    (hcard_ins : ∀ (S : Set W) [DecidablePred (· ∈ S)], ∀ (v : W)
      [DecidablePred (· ∈ S ∪ {v})], v ∉ S →
      (Finset.univ.filter (· ∈ S ∪ {v})).card = (Finset.univ.filter (· ∈ S)).card + 1)
    (hU_qs_card : (Finset.univ.filter (· ∈ U_qs)).card = (Finset.univ.filter (· ∈ U)).card)
    (hno_ext2_ncard : ∀ U' : Set W, U'.ncard = U.ncard + 2 → ¬ IsPrimeSet G U')
    {r s t x z q : W} (hrs : r ≠ s) (hrU_qs : r ∉ U_qs) (hsU_qs : s ∉ U_qs)
    (ht_in_qs : t ∈ U_qs) (hqU_qs : q ∈ U_qs) (hxU_qs : x ∈ U_qs) (hzU_qs : z ∈ U_qs)
    (hqt : q ≠ t)
    (hrz_eq : G.Adj r z ↔ G.Adj z x)
    (hrx_opp : ¬ (G.Adj r x ↔ G.Adj z x))
    (htwt : ∀ v ∈ U_qs, v ≠ t → (G.Adj r v ↔ G.Adj t v))
    (htws : ∀ v ∈ U_qs, v ≠ q → (G.Adj q v ↔ G.Adj s v)) :
    G.Adj r s ↔ G.Adj s t := by
  classical
  by_contra hneq
  let U_qrs : Set W := U_qs ∪ {r, s}
  have hr_not_qrs1 : r ∉ U_qs ∪ {s} := by
    rintro (hr1 | hr2)
    · exact hrU_qs hr1
    · exact hrs (Set.mem_singleton_iff.mp hr2)
  have hU_qrs_ncard : U_qrs.ncard = U.ncard + 2 := by
    have hU_qrs_eq : U_qrs = (U_qs ∪ {s}) ∪ {r} := by
      change U_qs ∪ ({r} ∪ {s}) = (U_qs ∪ {s}) ∪ {r}
      rw [Set.union_comm ({r} : Set W) {s}, Set.union_assoc]
    rw [hU_qrs_eq]
    have h1 : (U_qs ∪ {s}).ncard = U_qs.ncard + 1 := by
      rw [hncard_W, hncard_W]
      exact (hcard_congr rfl).trans (hcard_ins U_qs s hsU_qs)
    have h2 : ((U_qs ∪ {s}) ∪ {r}).ncard = (U_qs ∪ {s}).ncard + 1 := by
      rw [hncard_W, hncard_W]
      exact (hcard_congr rfl).trans (hcard_ins (U_qs ∪ {s}) r hr_not_qrs1)
    have h3 : U_qs.ncard = U.ncard := by
      rw [hncard_W, hncard_W]; exact hU_qs_card
    omega
  refine hno_ext2_ncard U_qrs hU_qrs_ncard fun M hM hM_nt ↦ ?_
  by_contra hM_neq_univ
  suffices False from False.elim this
  let M' : Set W := Set.image (Subtype.val : U_qrs → W) M
  have hM'_mod : ∀ v ∈ U_qrs, v ∉ M' →
      (∀ w ∈ M', G.Adj v w) ∨ (∀ w ∈ M', ¬ G.Adj v w) := by
    intro v hvU hvM'
    have hvM : (⟨v, hvU⟩ : U_qrs) ∉ M := fun hv ↦ hvM' ⟨⟨v, hvU⟩, hv, rfl⟩
    rcases hM ⟨v, hvU⟩ hvM with hallM | hnoneM
    · left; rintro _ ⟨w, hwM, rfl⟩; exact hallM w hwM
    · right; rintro _ ⟨w, hwM, rfl⟩; exact hnoneM w hwM
  have hU_qs_sub : U_qs ⊆ U_qrs := Set.subset_union_left
  rcases module_inter_primeSet_le_one_or_subset hU_qs_sub hU_qs_prime hM'_mod with
    hle1 | hsub_qs
  · have hM'_le1 : ∀ a ∈ M', a ∈ U_qs → ∀ b ∈ M', b ∈ U_qs → a = b := by
      intro a haM haU b hbM hbU
      by_contra hab
      have hsub2 : ({a, b} : Finset W) ⊆ Finset.univ.filter (· ∈ M' ∩ U_qs) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨haM, haU⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hbM, hbU⟩⟩
      have := (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub2)
      omega
    have h_no_other_twin_t : ∀ w₀ ∈ U_qs, w₀ ≠ t → w₀ ∈ M' → r ∈ M' → False := by
      intro w₀ hw₀_qs hw₀_ne_t hw₀M' hrM'
      exact not_twins_in_primeSet h3_qs hU_qs_prime hw₀_qs ht_in_qs hw₀_ne_t
        fun w hw_qs hww₀ hwt ↦ by
          have hw_not_M' : w ∉ M' := fun hwM' ↦ hww₀ (hM'_le1 w hwM' hw_qs w₀ hw₀M' hw₀_qs)
          have hw_unif := hM'_mod w (Or.inl hw_qs) hw_not_M'
          have hww₀_wr : G.Adj w w₀ ↔ G.Adj w r :=
            hw_unif.elim (fun h ↦ iff_of_true (h w₀ hw₀M') (h r hrM'))
              (fun h ↦ iff_of_false (h w₀ hw₀M') (h r hrM'))
          exact hww₀_wr.trans ((G.adj_comm w r).trans
            ((htwt w hw_qs hwt).trans (G.adj_comm t w)))
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := hM_nt
    have hab_val : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext (Subtype.ext h))
    by_cases hsM' : s ∈ M'
    · have h_not_only_t : ¬ (∀ w ∈ U_qs, w ≠ t → w ∉ M') := by
        intro h_only_t
        exact not_twins_in_primeSet h3_qs hU_qs_prime hqU_qs ht_in_qs hqt
          fun w hw_qs hwq hwt ↦ by
            have hw_not_M' : w ∉ M' := h_only_t w hw_qs hwt
            have hw_unif := hM'_mod w (Or.inl hw_qs) hw_not_M'
            have hwt_ws : G.Adj w t ↔ G.Adj w s := by
              by_cases htM' : t ∈ M'
              · exact hw_unif.elim (fun h ↦ iff_of_true (h t htM') (h s hsM'))
                  (fun h ↦ iff_of_false (h t htM') (h s hsM'))
              · have hrM' : r ∈ M' := by
                  by_contra hr_not
                  have ha_s : a.1 = s := by
                    rcases a.2 with h1 | h2 | h3
                    · by_cases hat : a.1 = t
                      · exact absurd (hat ▸ (⟨a, ha, rfl⟩ : a.1 ∈ M')) htM'
                      · exact absurd ⟨a, ha, rfl⟩ (h_only_t a.1 h1 hat)
                    · exact absurd
                        ((Set.mem_singleton_iff.mp h2) ▸ (⟨a, ha, rfl⟩ : a.1 ∈ M')) hr_not
                    · exact Set.mem_singleton_iff.mp h3
                  have hb_s : b.1 = s := by
                    rcases b.2 with h1 | h2 | h3
                    · by_cases hbt : b.1 = t
                      · exact absurd (hbt ▸ (⟨b, hb, rfl⟩ : b.1 ∈ M')) htM'
                      · exact absurd ⟨b, hb, rfl⟩ (h_only_t b.1 h1 hbt)
                    · exact absurd
                        ((Set.mem_singleton_iff.mp h2) ▸ (⟨b, hb, rfl⟩ : b.1 ∈ M')) hr_not
                    · exact Set.mem_singleton_iff.mp h3
                  exact hab_val (ha_s.trans hb_s.symm)
                have hwr_ws : G.Adj w r ↔ G.Adj w s :=
                  hw_unif.elim (fun h ↦ iff_of_true (h r hrM') (h s hsM'))
                    (fun h ↦ iff_of_false (h r hrM') (h s hsM'))
                exact ((G.adj_comm w t).trans
                  ((htwt w hw_qs hwt).symm.trans (G.adj_comm r w))).trans hwr_ws
            exact (G.adj_comm w q).trans ((htws w hw_qs hwq).trans
              ((G.adj_comm s w).trans hwt_ws.symm))
      push Not at h_not_only_t
      obtain ⟨w₀, hw₀_qs, hw₀_ne_t, hw₀M'⟩ := h_not_only_t
      by_cases hrM' : r ∈ M'
      · exact h_no_other_twin_t w₀ hw₀_qs hw₀_ne_t hw₀M' hrM'
      · have ht_not_M' : t ∉ M' := fun htM' ↦ hw₀_ne_t (hM'_le1 w₀ hw₀M' hw₀_qs t htM' ht_in_qs)
        have hr_unif := hM'_mod r (Or.inr (Or.inl rfl)) hrM'
        have ht_unif := hM'_mod t (Or.inl ht_in_qs) ht_not_M'
        have hrw₀_rs : G.Adj r w₀ ↔ G.Adj r s :=
          hr_unif.elim (fun h ↦ iff_of_true (h w₀ hw₀M') (h s hsM'))
            (fun h ↦ iff_of_false (h w₀ hw₀M') (h s hsM'))
        have htw₀_ts : G.Adj t w₀ ↔ G.Adj t s :=
          ht_unif.elim (fun h ↦ iff_of_true (h w₀ hw₀M') (h s hsM'))
            (fun h ↦ iff_of_false (h w₀ hw₀M') (h s hsM'))
        exact hneq (hrw₀_rs.symm.trans ((htwt w₀ hw₀_qs hw₀_ne_t).trans
          (htw₀_ts.trans (G.adj_comm t s))))
    · obtain ⟨v, hvM', hvr_ne⟩ : ∃ v ∈ M', v ≠ r := by
        by_cases har : a.1 = r
        · exact ⟨b.1, ⟨b, hb, rfl⟩, fun h ↦ hab_val (har.trans h.symm)⟩
        · exact ⟨a.1, ⟨a, ha, rfl⟩, har⟩
      have hv_qs : v ∈ U_qs := by
        obtain ⟨w_sub, hwM, hv_eq⟩ := hvM'
        rcases w_sub.2 with h1 | h2 | h3
        · exact hv_eq ▸ h1
        · exact absurd (hv_eq.symm.trans (Set.mem_singleton_iff.mp h2)) hvr_ne
        · exact absurd ((hv_eq.symm.trans (Set.mem_singleton_iff.mp h3)) ▸ ⟨w_sub, hwM, hv_eq⟩) hsM'
      have hrM' : r ∈ M' := by
        by_contra hr_not
        have ha_qs : a.1 ∈ U_qs := by
          rcases a.2 with h1 | h2 | h3
          · exact h1
          · exact absurd ((Set.mem_singleton_iff.mp h2) ▸ (⟨a, ha, rfl⟩ : a.1 ∈ M')) hr_not
          · exact absurd ((Set.mem_singleton_iff.mp h3) ▸ (⟨a, ha, rfl⟩ : a.1 ∈ M')) hsM'
        have hb_qs : b.1 ∈ U_qs := by
          rcases b.2 with h1 | h2 | h3
          · exact h1
          · exact absurd ((Set.mem_singleton_iff.mp h2) ▸ (⟨b, hb, rfl⟩ : b.1 ∈ M')) hr_not
          · exact absurd ((Set.mem_singleton_iff.mp h3) ▸ (⟨b, hb, rfl⟩ : b.1 ∈ M')) hsM'
        exact hab_val (hM'_le1 a.1 ⟨a, ha, rfl⟩ ha_qs b.1 ⟨b, hb, rfl⟩ hb_qs)
      by_cases hvt : v = t
      · have htM' : t ∈ M' := hvt ▸ hvM'
        have hs_unif := hM'_mod s (Or.inr (Or.inr rfl)) hsM'
        exact hneq ((G.adj_comm r s).trans (hs_unif.elim
          (fun h ↦ iff_of_true (h r hrM') (h t htM'))
          (fun h ↦ iff_of_false (h r hrM') (h t htM'))))
      · exact h_no_other_twin_t v hv_qs hvt hvM' hrM'
  · by_cases hrM' : r ∈ M'
    · have hs_not : s ∉ M' := by
        intro hsM'
        apply hM_neq_univ
        ext w
        simp only [Set.mem_univ, iff_true]
        rcases w with ⟨w, hw⟩
        rcases hw with hw1 | hw2 | hw3
        · obtain ⟨m, hm, hmeq⟩ := hsub_qs hw1
          exact (Subtype.ext hmeq : m = ⟨w, Or.inl hw1⟩) ▸ hm
        · obtain ⟨m, hm, hmeq⟩ := hrM'
          exact (Subtype.ext (hmeq.trans hw2.symm) : m = ⟨w, Or.inr (Or.inl hw2)⟩) ▸ hm
        · obtain ⟨m, hm, hmeq⟩ := hsM'
          exact (Subtype.ext (hmeq.trans hw3.symm) : m = ⟨w, Or.inr (Or.inr hw3)⟩) ▸ hm
      have hs_unif := hM'_mod s (Or.inr (Or.inr rfl)) hs_not
      exact hneq ((G.adj_comm r s).trans (hs_unif.elim
        (fun h ↦ iff_of_true (h r hrM') (h t (hsub_qs ht_in_qs)))
        (fun h ↦ iff_of_false (h r hrM') (h t (hsub_qs ht_in_qs)))))
    · have hr_unif := hM'_mod r (Or.inr (Or.inl rfl)) hrM'
      exact hrx_opp ((hr_unif.elim
        (fun h ↦ iff_of_true (h x (hsub_qs hxU_qs)) (h z (hsub_qs hzU_qs)))
        (fun h ↦ iff_of_false (h x (hsub_qs hxU_qs)) (h z (hsub_qs hzU_qs)))).trans hrz_eq)

/-- Uniform-plus-twin case in the proof of `exists_prime_extension`. -/
lemma prime_extension_unif_plus_twin {W : Type*} [Finite W] (G : SimpleGraph W)
    (U : Set W)
    (hU4 : 4 ≤ U.ncard)
    (hU : IsPrimeSet G U)
    (hno_ext : ∀ U' : Set W, U'.ncard = U.ncard + 1 → ¬ IsPrimeSet G U')
    (hno_ext2 : ∀ U' : Set W, U'.ncard = U.ncard + 2 → ¬ IsPrimeSet G U')
    (u : U) (z : W) (hzU : z ∉ U)
    (x y : W) (Uy : Set W)
    (hUy_def : Uy = (U \ {u.1}) ∪ {y})
    (hUy_card : Uy.ncard = U.ncard)
    (hUy_prime : IsPrimeSet G Uy)
    (hzUy : z ∉ Uy)
    (hxU : x ∉ U) (hz_ne_x : z ≠ x) (hz_ne_y : z ≠ y) (hxy : x ≠ y)
    (hndiff : ¬ (G.Adj z x ↔ G.Adj z y))
    (hx_agrees : ∀ v ∈ U, v ≠ u.1 → (G.Adj x v ↔ G.Adj u.1 v))
    (hy_agrees : ∀ v ∈ U, v ≠ u.1 → (G.Adj y v ↔ G.Adj u.1 v))
    (hy_eq_or_not : y = u.1 ∨ y ∉ U)
    (w₂ : W) (hw₂U : w₂ ∈ U) (hw₂u : w₂ ≠ u.1)
    (hzunif : ∀ v ∈ U, v ≠ u.1 → (G.Adj z v ↔ G.Adj z x))
    (hztw₂ : ∀ v ∈ Uy, v ≠ w₂ → (G.Adj z v ↔ G.Adj w₂ v)) : False := by
  let : Fintype W := Fintype.ofFinite W
  classical
  have hncard_W : ∀ S : Set W, S.ncard = (Finset.univ.filter (· ∈ S)).card := fun S ↦ by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext w; simp
  have hU4_fin : 4 ≤ (Finset.univ.filter (· ∈ U)).card := by rw [← hncard_W]; exact hU4
  have hno_ext_ncard : ∀ U' : Set W, U'.ncard = U.ncard + 1 → ¬ IsPrimeSet G U' := hno_ext
  have hno_ext2_ncard : ∀ U' : Set W, U'.ncard = U.ncard + 2 → ¬ IsPrimeSet G U' := hno_ext2
  have hno_ext : ∀ U' : Set W,
      (Finset.univ.filter (· ∈ U')).card = (Finset.univ.filter (· ∈ U)).card + 1 →
      ¬ IsPrimeSet G U' := fun U' hc ↦ hno_ext_ncard U' (by rw [hncard_W, hncard_W]; exact hc)
  have hno_ext2 : ∀ U' : Set W,
      (Finset.univ.filter (· ∈ U')).card = (Finset.univ.filter (· ∈ U)).card + 2 →
      ¬ IsPrimeSet G U' := fun U' hc ↦ hno_ext2_ncard U' (by rw [hncard_W, hncard_W]; exact hc)
  have hUy_card : (Finset.univ.filter (· ∈ Uy)).card = (Finset.univ.filter (· ∈ U)).card := by
    rw [← hncard_W, ← hncard_W]; exact hUy_card
  have hcard_congr : ∀ {S₁ S₂ : Set W} {inst1 : DecidablePred (· ∈ S₁)} {inst2 : DecidablePred
    (· ∈ S₂)},
      S₁ = S₂ →
      @Finset.card W (@Finset.filter W (· ∈ S₁) inst1 Finset.univ) =
      @Finset.card W (@Finset.filter W (· ∈ S₂) inst2 Finset.univ) := by
    intro S₁ S₂ inst1 inst2 h; subst h; congr 1; ext w; simp
  have hcard_ins : ∀ (S : Set W) (v : W), v ∉ S →
      (Finset.univ.filter (· ∈ (S ∪ {v} : Set W))).card = (Finset.univ.filter (· ∈ S)).card + 1 :=
        by
    intro S v hvS
    have heq : Finset.univ.filter (· ∈ (S ∪ {v} : Set W)) = insert v (Finset.univ.filter (· ∈ S)) :=
      by
      ext w; simp
    rw [heq, Finset.card_insert_of_notMem (by simp [hvS])]
  have hcard_swap : ∀ (S : Set W) (a b : W), a ∈ S → b ∉ S →
      (Finset.univ.filter (· ∈ ((S \ {a}) ∪ {b} : Set W))).card = (Finset.univ.filter
        (· ∈ S)).card := by
    intro S a b haS hbS
    have heq : Finset.univ.filter (· ∈ ((S \ {a}) ∪ {b} : Set W)) =
        insert b ((Finset.univ.filter (· ∈ S)).erase a) := by
      ext w; simp [and_comm]
    rw [heq, Finset.card_insert_of_notMem (by simp [hbS]),
      Finset.card_erase_of_mem (s := Finset.univ.filter (· ∈ S))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, haS⟩)]
    have hpos : 0 < (Finset.univ.filter (· ∈ S)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, haS⟩⟩
    omega
  subst hUy_def
  have hw₂_unif_rest : ∀ v ∈ U, v ≠ u.1 → v ≠ w₂ → (G.Adj w₂ v ↔ G.Adj z x) := by
    intro v hvU hvu hvw₂
    exact (hztw₂ v (Or.inl ⟨hvU, hvu⟩) hvw₂).symm.trans (hzunif v hvU hvu)
  have hw₂_u_opp : ¬ (G.Adj w₂ u.1 ↔ G.Adj z x) := by
    intro heq
    have hyUy : y ∈ (U \ {u.1}) ∪ {y} := Or.inr rfl
    have hyw₂ : y ≠ w₂ := fun h ↦
      hy_eq_or_not.elim (fun hyu ↦ hw₂u (h.symm.trans hyu)) (fun hyU ↦ hyU (h ▸ hw₂U))
    have hzy : G.Adj z y ↔ G.Adj z x := by
      calc G.Adj z y ↔ G.Adj w₂ y := hztw₂ y hyUy hyw₂
        _ ↔ G.Adj w₂ u.1 := by simpa [adj_comm] using hy_agrees w₂ hw₂U hw₂u
        _ ↔ G.Adj z x := heq
    exact hndiff hzy.symm
  have hw₂Uy : w₂ ∈ (U \ {u.1}) ∪ {y} := Or.inl ⟨hw₂U, hw₂u⟩
  let U' : Set W := (((U \ {u.1}) ∪ {y}) \ {w₂}) ∪ {z}
  have hU'_prime : IsPrimeSet G U' := isPrimeSet_swap_vertex hUy_prime hw₂Uy hzUy hztw₂
  have hU'_card : (Finset.univ.filter (· ∈ U')).card = (Finset.univ.filter (· ∈ U)).card :=
    ((hcard_congr rfl).trans (hcard_swap ((U \ {u.1}) ∪ {y}) w₂ z hw₂Uy hzUy)).trans
      ((hcard_congr rfl).trans hUy_card)
  have hxU' : x ∉ U' := by
    rintro (⟨⟨hxU'', _⟩ | rfl, _⟩ | rfl)
    · exact hxU hxU''
    · exact hndiff Iff.rfl
    · exact hz_ne_x rfl
  have hnot_U'x : ¬ IsPrimeSet G (insert x U') := by
    rw [← Set.union_singleton]
    exact hno_ext (U' ∪ {x})
      (((hcard_congr rfl).trans (hcard_ins U' x hxU')).trans
        (congrArg (· + 1) ((hcard_congr rfl).trans hU'_card)))
  rcases not_isPrimeSet_insert hU'_prime hxU' hnot_U'x with hall | hnone | ⟨q, hqU', htwq⟩
  · have hzx_t : G.Adj z x := (hall z (Or.inr rfl)).symm
    have hu_all_rest : ∀ v ∈ U, v ≠ u.1 → v ≠ w₂ → G.Adj u.1 v := by
      intro v hvU hvu hvw₂
      have hvU' : v ∈ U' := Or.inl ⟨Or.inl ⟨hvU, hvu⟩, hvw₂⟩
      exact (hx_agrees v hvU hvu).mp (hall v hvU')
    exact not_twins_in_primeSet (by rw [hncard_W]; omega) hU u.2 hw₂U hw₂u.symm
      fun v hvU hvu hvw₂ ↦
        iff_of_true (hu_all_rest v hvU hvu hvw₂).symm
          ((hw₂_unif_rest v hvU hvu hvw₂).mpr hzx_t).symm
  · have hzx_f : ¬ G.Adj z x := fun h ↦ hnone z (Or.inr rfl) h.symm
    have hu_none_rest : ∀ v ∈ U, v ≠ u.1 → v ≠ w₂ → ¬ G.Adj u.1 v := by
      intro v hvU hvu hvw₂
      have hvU' : v ∈ U' := Or.inl ⟨Or.inl ⟨hvU, hvu⟩, hvw₂⟩
      exact fun h ↦ hnone v hvU' ((hx_agrees v hvU hvu).mpr h)
    exact not_twins_in_primeSet (by rw [hncard_W]; omega) hU u.2 hw₂U hw₂u.symm
      fun v hvU hvu hvw₂ ↦
        iff_of_false (fun h ↦ hu_none_rest v hvU hvu hvw₂ h.symm)
          (fun h ↦ hzx_f ((hw₂_unif_rest v hvU hvu hvw₂).mp h.symm))
  · have hqU'_mem : q ∈ ((U \ {u.1} ∪ ({y} : Set W)) \ ({w₂} : Set W)) ∪ ({z} : Set W) := hqU'
    rcases hqU'_mem with ⟨⟨hqU, hqu⟩ | hqy_eq, hqw₂⟩ | hqz_eq
    · have hqU' : q ∈ U' := Or.inl ⟨Or.inl ⟨hqU, hqu⟩, hqw₂⟩
      let U_qx : Set W := (U' \ {q}) ∪ {x}
      have hU_qx_prime : IsPrimeSet G U_qx := isPrimeSet_swap_vertex hU'_prime hqU' hxU' htwq
      have hU_qx_card : (Finset.univ.filter (· ∈ U_qx)).card = (Finset.univ.filter (· ∈ U)).card :=
        ((hcard_congr rfl).trans (hcard_swap U' q x hqU' hxU')).trans
          ((hcard_congr rfl).trans hU'_card)
      have hw₂U_qx : w₂ ∉ U_qx := by
        rintro (⟨⟨⟨_, _⟩ | hw₂y_eq, hne⟩ | hw₂z_eq, _⟩ | hw₂x_eq)
        · exact hne rfl
        · have hw₂y := Set.mem_singleton_iff.mp hw₂y_eq
          exact hy_eq_or_not.elim
            (fun hyu ↦ hw₂u (hw₂y.trans hyu)) (fun hyU ↦ hyU (hw₂y ▸ hw₂U))
        · exact hzU ((Set.mem_singleton_iff.mp hw₂z_eq) ▸ hw₂U)
        · exact hxU ((Set.mem_singleton_iff.mp hw₂x_eq) ▸ hw₂U)
      have hnot_U_qx_w₂ : ¬ IsPrimeSet G (insert w₂ U_qx) := by
        rw [← Set.union_singleton]
        exact hno_ext (U_qx ∪ {w₂})
          (((hcard_congr rfl).trans (hcard_ins U_qx w₂ hw₂U_qx)).trans
            (congrArg (· + 1) ((hcard_congr rfl).trans hU_qx_card)))
      have hyw₂_ne : y ≠ w₂ := fun h ↦
        hy_eq_or_not.elim (fun hyu ↦ hw₂u (h.symm.trans hyu)) (fun hyU ↦ hyU (h ▸ hw₂U))
      have hyU' : y ∈ U' := Or.inl ⟨Or.inr rfl, hyw₂_ne⟩
      have hyq : y ≠ q := fun h ↦
        hy_eq_or_not.elim (fun hyu ↦ hqu (h.symm.trans hyu)) (fun hyU ↦ hyU (h ▸ hqU))
      have hzU' : z ∈ U' := Or.inr rfl
      have hzq : z ≠ q := fun h ↦ hzU (h ▸ hqU)
      have hqz : G.Adj q z ↔ G.Adj z x := (htwq z hzU' hzq).symm.trans (G.adj_comm x z)
      have hw₂q : G.Adj w₂ q ↔ G.Adj z x := hw₂_unif_rest q hqU hqu hqw₂
      have hw₂y : ¬ (G.Adj w₂ y ↔ G.Adj z x) := fun h ↦
        hw₂_u_opp
          ((by simpa [adj_comm] using hy_agrees w₂ hw₂U hw₂u : G.Adj w₂ y ↔ G.Adj w₂
            u.1).symm.trans h)
      have hw₂x : ¬ (G.Adj w₂ x ↔ G.Adj z x) := fun h ↦
        hw₂_u_opp
          ((by simpa [adj_comm] using hx_agrees w₂ hw₂U hw₂u : G.Adj w₂ x ↔ G.Adj w₂
            u.1).symm.trans h)
      have hw₂z : G.Adj w₂ z ↔ G.Adj z x := (G.adj_comm w₂ z).trans (hzunif w₂ hw₂U hw₂u)
      rcases not_isPrimeSet_insert hU_qx_prime hw₂U_qx hnot_U_qx_w₂ with
        hall2 | hnone2 | ⟨r, hrU_qx, htwr⟩
      · exact hw₂x (iff_of_true (hall2 x (Or.inr rfl)) (hw₂z.mp (hall2 z (Or.inl ⟨hzU', hzq⟩))))
      · exact hw₂x (iff_of_false (hnone2 x (Or.inr rfl))
          (fun h ↦ hnone2 z (Or.inl ⟨hzU', hzq⟩) (hw₂z.mpr h)))
      · have hrU_qx_mem : r ∈ ((((U \ {u.1} ∪ ({y} : Set W)) \ ({w₂} : Set W)) ∪
        ({z} : Set W)) \ ({q} : Set W)) ∪ ({x} : Set W) := hrU_qx
        rcases hrU_qx_mem with ⟨⟨⟨hrU, hru⟩ | hry_eq, hrw₂⟩ | hrz_eq, hrq⟩ | hrx_eq
        · have hrU' : r ∈ U' := Or.inl ⟨Or.inl ⟨hrU, hru⟩, hrw₂⟩
          have hrU_qx' : r ∈ U_qx := Or.inl ⟨hrU', hrq⟩
          let U_qxw₂ : Set W := (U_qx \ {r}) ∪ {w₂}
          have hU_qxw₂_prime : IsPrimeSet G U_qxw₂ :=
            isPrimeSet_swap_vertex hU_qx_prime hrU_qx' hw₂U_qx htwr
          have hU_qxw₂_card : (Finset.univ.filter (· ∈ U_qxw₂)).card = (Finset.univ.filter
            (· ∈ U)).card :=
            ((hcard_congr rfl).trans (hcard_swap U_qx r w₂ hrU_qx' hw₂U_qx)).trans
              ((hcard_congr rfl).trans hU_qx_card)
          have hqU_qxw₂ : q ∉ U_qxw₂ := by
            rintro (⟨⟨hmem, hneq⟩ | hqx_eq, _⟩ | hqw₂_eq)
            · exact hneq rfl
            · exact hxU ((Set.mem_singleton_iff.mp hqx_eq) ▸ hqU)
            · exact hqw₂ hqw₂_eq
          have hnot_fin : ¬ IsPrimeSet G (insert q U_qxw₂) := by
            rw [← Set.union_singleton]
            exact hno_ext (U_qxw₂ ∪ {q})
              (((hcard_congr rfl).trans (hcard_ins U_qxw₂ q hqU_qxw₂)).trans
                (congrArg (· + 1) ((hcard_congr rfl).trans hU_qxw₂_card)))
          have hyr_ne : y ≠ r := fun h ↦
            hy_eq_or_not.elim (fun hyu ↦ hru (h.symm.trans hyu)) (fun hyU ↦ hyU (h ▸ hrU))
          have hyU_qxw₂ : y ∈ U_qxw₂ :=
            Or.inl ⟨Or.inl ⟨hyU', hyq⟩, fun h ↦ hyr_ne (Set.mem_singleton_iff.mp h)⟩
          have hzU_qxw₂ : z ∈ U_qxw₂ := Or.inl ⟨Or.inl ⟨hzU', hzq⟩, fun h ↦ hzU (h ▸ hrU)⟩
          have hxU_qxw₂ : x ∈ U_qxw₂ := Or.inl ⟨Or.inr rfl, fun h ↦ hxU (h ▸ hrU)⟩
          have hw₂U_qxw₂ : w₂ ∈ U_qxw₂ := Or.inr rfl
          obtain ⟨U_qxw₂_abs, hU_qxw₂_abs⟩ : ∃ S, S = U_qxw₂ := ⟨U_qxw₂, rfl⟩
          have hU_qxw₂_abs_prime : IsPrimeSet G U_qxw₂_abs := hU_qxw₂_abs ▸ hU_qxw₂_prime
          have hqU_qxw₂_abs : q ∉ U_qxw₂_abs := hU_qxw₂_abs ▸ hqU_qxw₂
          have hyU_qxw₂_abs : y ∈ U_qxw₂_abs := hU_qxw₂_abs ▸ hyU_qxw₂
          have hzU_qxw₂_abs : z ∈ U_qxw₂_abs := hU_qxw₂_abs ▸ hzU_qxw₂
          have hxU_qxw₂_abs : x ∈ U_qxw₂_abs := hU_qxw₂_abs ▸ hxU_qxw₂
          have hw₂U_qxw₂_abs : w₂ ∈ U_qxw₂_abs := hU_qxw₂_abs ▸ hw₂U_qxw₂
          have hnot_fin_abs : ¬ IsPrimeSet G (insert q U_qxw₂_abs) := hU_qxw₂_abs ▸ hnot_fin
          have hqx_eq : G.Adj q x ↔ G.Adj q u.1 :=
            (G.adj_comm q x).trans ((hx_agrees q hqU hqu).trans (G.adj_comm u.1 q))
          have hru_opp : ¬ (G.Adj r u.1 ↔ G.Adj z x) := by
            have hrx : G.Adj r x ↔ G.Adj w₂ x :=
              (htwr x (Or.inr rfl) (fun h ↦ hxU (h ▸ hrU))).symm
            have hru_rx : G.Adj r x ↔ G.Adj r u.1 := by simpa [adj_comm] using hx_agrees r hrU hru
            exact fun h ↦ hw₂x (hrx.symm.trans (hru_rx.trans h))
          have hrq_opp : ¬ (G.Adj r q ↔ G.Adj z x) := by
            have hrx : G.Adj r x ↔ G.Adj r q :=
              (G.adj_comm r x).trans ((htwq r hrU' hrq).trans (G.adj_comm q r))
            have hru_rx : G.Adj r x ↔ G.Adj r u.1 := by simpa [adj_comm] using hx_agrees r hrU hru
            exact fun h ↦ hru_opp (hru_rx.symm.trans (hrx.trans h))
          rcases not_isPrimeSet_insert hU_qxw₂_abs_prime hqU_qxw₂_abs hnot_fin_abs with
            hall3 | hnone3 | ⟨s, hsU_qxw₂_abs, htws⟩
          · have hzx_true : G.Adj z x := hqz.mp (hall3 z hzU_qxw₂_abs)
            have hqr_false : ¬ G.Adj q r :=
              fun h ↦ hrq_opp (iff_of_true ((G.adj_comm q r).mp h) hzx_true)
            have hxr_false : ¬ G.Adj x r := fun h ↦ hqr_false ((htwq r hrU' hrq).mp h)
            have hrz_true : G.Adj r z :=
              (htwr z (Or.inl ⟨hzU', hzq⟩) (fun h ↦ hzU (h ▸ hrU))).mp (hw₂z.mpr hzx_true)
            have hrU_qxw₂ : r ∉ U_qxw₂ := by
              rintro (⟨_, hrr⟩ | hrw₂_eq)
              · exact hrr (Set.mem_singleton r)
              · exact hrw₂ hrw₂_eq
            let U_qr : Set W := (U_qxw₂ ∪ {q}) ∪ {r}
            have hr_not_Uqr1 : r ∉ U_qxw₂ ∪ {q} := by
              rintro (hr1 | hr2)
              · exact hrU_qxw₂ hr1
              · exact hrq hr2
            have hU_qxw₂_ncard : U_qxw₂.ncard = U.ncard := by
              rw [hncard_W, hncard_W]; exact (hcard_congr rfl).trans hU_qxw₂_card
            have hU_qr_ncard : U_qr.ncard = U.ncard + 2 := by
              have h1 : (U_qxw₂ ∪ {q}).ncard = U_qxw₂.ncard + 1 := by
                rw [hncard_W, hncard_W]; exact (hcard_congr rfl).trans (hcard_ins U_qxw₂ q hqU_qxw₂)
              have h2 : U_qr.ncard = (U_qxw₂ ∪ {q}).ncard + 1 := by
                rw [hncard_W, hncard_W];
                  exact (hcard_congr rfl).trans (hcard_ins (U_qxw₂ ∪ {q}) r hr_not_Uqr1)
              omega
            refine hno_ext2_ncard U_qr hU_qr_ncard fun M hM hM_nt ↦ ?_
            let M' : Set W := Subtype.val '' M
            have hM'_mod : ∀ v ∈ U_qr, v ∉ M' →
                (∀ w ∈ M', G.Adj v w) ∨ (∀ w ∈ M', ¬ G.Adj v w) := by
              intro v hvUqr hvM'
              have hvM : (⟨v, hvUqr⟩ : U_qr) ∉ M := fun hv ↦ hvM' ⟨⟨v, hvUqr⟩, hv, rfl⟩
              rcases hM ⟨v, hvUqr⟩ hvM with hallM | hnoneM
              · left; rintro _ ⟨w, hwM, rfl⟩; exact hallM w hwM
              · right; rintro _ ⟨w, hwM, rfl⟩; exact hnoneM w hwM
            have hsub_abs_qr : U_qxw₂_abs ⊆ U_qr :=
              hU_qxw₂_abs ▸ (Set.subset_union_left.trans Set.subset_union_left)
            rcases module_inter_primeSet_le_one_or_subset
                hsub_abs_qr hU_qxw₂_abs_prime hM'_mod with
                hle1 | hsub_U
            · exfalso
              have hM'_le1 : ∀ a ∈ M', a ∈ U_qxw₂ → ∀ b ∈ M', b ∈ U_qxw₂ → a = b := by
                intro a haM haU b hbM hbU
                by_contra hab
                have hsub : ({a, b} : Finset W) ⊆ Finset.univ.filter (· ∈ M' ∩ U_qxw₂) := by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff]
                  rcases hw with rfl | rfl
                  · exact ⟨haM, haU⟩
                  · exact ⟨hbM, hbU⟩
                have h2 : 2 ≤ (Finset.univ.filter (· ∈ M' ∩ U_qxw₂)).card :=
                  (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub)
                have hle1' : (Finset.univ.filter (· ∈ M' ∩ U_qxw₂)).card ≤ 1 :=
                  (hcard_congr (congrArg (M' ∩ ·) hU_qxw₂_abs.symm)).trans_le hle1
                exact Nat.not_le.mpr h2 hle1'
              have hnot_vU_q : ∀ v₀ ∈ U_qxw₂, ¬ (v₀ ∈ M' ∧ q ∈ M') := by
                rintro v₀ hv₀U ⟨hv₀M, hqM⟩
                have hv₀_abs : v₀ ∈ U_qxw₂_abs := hU_qxw₂_abs ▸ hv₀U
                have h3_abs : 3 ≤ U_qxw₂_abs.ncard := by
                  rw [hncard_W]
                  have hcard_eq : (Finset.univ.filter (· ∈ U_qxw₂_abs)).card =
                      (Finset.univ.filter (· ∈ U)).card :=
                    (hcard_congr hU_qxw₂_abs).trans hU_qxw₂_card
                  omega
                obtain ⟨w, hwU_abs, hwv₀, hnwv₀⟩ :=
                  (not_uniform_in_primeSet h3_abs hU_qxw₂_abs_prime hv₀_abs).2
                have hwU : w ∈ U_qxw₂ := hU_qxw₂_abs ▸ hwU_abs
                have hwM' : w ∉ M' := fun hwM ↦ hwv₀ (hM'_le1 w hwM hwU v₀ hv₀M hv₀U)
                rcases hM'_mod w (Or.inl (Or.inl hwU)) hwM' with hallw | hnonew
                · exact hnwv₀ ((G.adj_comm w v₀).mp (hallw v₀ hv₀M))
                · exact hnonew q hqM ((G.adj_comm q w).mp (hall3 w hwU_abs))
              have hnot_qr : ¬ (q ∈ M' ∧ r ∈ M') := by
                rintro ⟨hqM, hrM⟩
                have hxM' : x ∉ M' := fun hxM ↦ hnot_vU_q x hxU_qxw₂ ⟨hxM, hqM⟩
                rcases hM'_mod x (Or.inl (Or.inl hxU_qxw₂)) hxM' with hallx | hnonex
                · exact hxr_false (hallx r hrM)
                · exact hnonex q hqM ((G.adj_comm q x).mp (hall3 x hxU_qxw₂_abs))
              have hnot_vU_r : ∀ v₀ ∈ U_qxw₂, ¬ (v₀ ∈ M' ∧ r ∈ M') := by
                rintro v₀ hv₀U ⟨hv₀M, hrM⟩
                have hqM' : q ∉ M' := fun hqM ↦ hnot_vU_q v₀ hv₀U ⟨hv₀M, hqM⟩
                rcases hM'_mod q (Or.inl (Or.inr rfl)) hqM' with hallq | hnoneq
                · exact hqr_false (hallq r hrM)
                · exact hnoneq v₀ hv₀M (hall3 v₀ (hU_qxw₂_abs ▸ hv₀U))
              obtain ⟨⟨⟨a, haUqr⟩, haM⟩, ⟨⟨b, hbUqr⟩, hbM⟩, hab⟩ := hM_nt
              have haM' : a ∈ M' := ⟨⟨a, haUqr⟩, haM, rfl⟩
              have hbM' : b ∈ M' := ⟨⟨b, hbUqr⟩, hbM, rfl⟩
              have hab' : a ≠ b := fun h ↦ hab (Subtype.ext (Subtype.ext h))
              rcases haUqr with (haU | haq) | har
              · rcases hbUqr with (hbU | hbq) | hbr
                · exact hab' (hM'_le1 a haM' haU b hbM' hbU)
                · rw [Set.mem_singleton_iff] at hbq; subst b
                  exact hnot_vU_q a haU ⟨haM', hbM'⟩
                · rw [Set.mem_singleton_iff] at hbr; subst b
                  exact hnot_vU_r a haU ⟨haM', hbM'⟩
              · rw [Set.mem_singleton_iff] at haq; subst a
                rcases hbUqr with (hbU | hbq) | hbr
                · exact hnot_vU_q b hbU ⟨hbM', haM'⟩
                · exact hab' (Set.mem_singleton_iff.mp hbq).symm
                · rw [Set.mem_singleton_iff] at hbr; subst b
                  exact hnot_qr ⟨haM', hbM'⟩
              · rw [Set.mem_singleton_iff] at har; subst a
                rcases hbUqr with (hbU | hbq) | hbr
                · exact hnot_vU_r b hbU ⟨hbM', haM'⟩
                · rw [Set.mem_singleton_iff] at hbq; subst b
                  exact hnot_qr ⟨hbM', haM'⟩
                · exact hab' (Set.mem_singleton_iff.mp hbr).symm
            · ext ⟨v, hvUqr⟩
              simp only [Set.mem_univ, iff_true]
              have hrM' : r ∈ M' := by
                by_contra hrM
                rcases hM'_mod r (Or.inr rfl) hrM with hallr | hnoner
                · exact hxr_false ((G.adj_comm r x).mp (hallr x (hsub_U hxU_qxw₂_abs)))
                · exact hnoner z (hsub_U hzU_qxw₂_abs) hrz_true
              have hqM' : q ∈ M' := by
                by_contra hqM
                rcases hM'_mod q (Or.inl (Or.inr rfl)) hqM with hallq | hnoneq
                · exact hqr_false (hallq r hrM')
                · exact hnoneq z (hsub_U hzU_qxw₂_abs) (hall3 z hzU_qxw₂_abs)
              rcases hvUqr with (hvU | hvq) | hvr
              · obtain ⟨w, hwM, hweq⟩ := hsub_U (hU_qxw₂_abs ▸ hvU); exact hweq ▸ hwM
              · obtain ⟨w, hwM, hweq⟩ :=
                hqM'; exact hweq.trans (Set.mem_singleton_iff.mp hvq).symm ▸ hwM
              · obtain ⟨w, hwM, hweq⟩ :=
                hrM'; exact hweq.trans (Set.mem_singleton_iff.mp hvr).symm ▸ hwM
          · have hzx_false : ¬ G.Adj z x := fun h ↦ hnone3 z hzU_qxw₂_abs (hqz.mpr h)
            have hqr_true : G.Adj q r := by
              by_contra h
              exact hrq_opp (iff_of_false (fun h' ↦ h ((G.adj_comm r q).mp h')) hzx_false)
            have hxr_true : G.Adj x r := (htwq r hrU' hrq).mpr hqr_true
            have hrz_false : ¬ G.Adj r z := fun h ↦
              hzx_false (hw₂z.mp ((htwr z (Or.inl ⟨hzU', hzq⟩) (fun h' ↦ hzU (h' ▸ hrU))).mpr h))
            have hrU_qxw₂ : r ∉ U_qxw₂ := by
              rintro (⟨_, hrr⟩ | hrw₂_eq)
              · exact hrr (Set.mem_singleton r)
              · exact hrw₂ hrw₂_eq
            let U_qr : Set W := (U_qxw₂ ∪ {q}) ∪ {r}
            have hr_not_Uqr1 : r ∉ U_qxw₂ ∪ {q} := by
              rintro (hr1 | hr2)
              · exact hrU_qxw₂ hr1
              · exact hrq hr2
            have hU_qxw₂_ncard : U_qxw₂.ncard = U.ncard := by
              rw [hncard_W, hncard_W]; exact (hcard_congr rfl).trans hU_qxw₂_card
            have hU_qr_ncard : U_qr.ncard = U.ncard + 2 := by
              have h1 : (U_qxw₂ ∪ {q}).ncard = U_qxw₂.ncard + 1 := by
                rw [hncard_W, hncard_W]; exact (hcard_congr rfl).trans (hcard_ins U_qxw₂ q hqU_qxw₂)
              have h2 : U_qr.ncard = (U_qxw₂ ∪ {q}).ncard + 1 := by
                rw [hncard_W, hncard_W];
                  exact (hcard_congr rfl).trans (hcard_ins (U_qxw₂ ∪ {q}) r hr_not_Uqr1)
              omega
            refine hno_ext2_ncard U_qr hU_qr_ncard fun M hM hM_nt ↦ ?_
            let M' : Set W := Subtype.val '' M
            have hM'_mod : ∀ v ∈ U_qr, v ∉ M' →
                (∀ w ∈ M', G.Adj v w) ∨ (∀ w ∈ M', ¬ G.Adj v w) := by
              intro v hvUqr hvM'
              have hvM : (⟨v, hvUqr⟩ : U_qr) ∉ M := fun hv ↦ hvM' ⟨⟨v, hvUqr⟩, hv, rfl⟩
              rcases hM ⟨v, hvUqr⟩ hvM with hallM | hnoneM
              · left; rintro _ ⟨w, hwM, rfl⟩; exact hallM w hwM
              · right; rintro _ ⟨w, hwM, rfl⟩; exact hnoneM w hwM
            have hsub_abs_qr : U_qxw₂_abs ⊆ U_qr :=
              hU_qxw₂_abs ▸ (Set.subset_union_left.trans Set.subset_union_left)
            rcases module_inter_primeSet_le_one_or_subset
                hsub_abs_qr hU_qxw₂_abs_prime hM'_mod with
                hle1 | hsub_U
            · exfalso
              have hM'_le1 : ∀ a ∈ M', a ∈ U_qxw₂ → ∀ b ∈ M', b ∈ U_qxw₂ → a = b := by
                intro a haM haU b hbM hbU
                by_contra hab
                have hsub : ({a, b} : Finset W) ⊆ Finset.univ.filter (· ∈ M' ∩ U_qxw₂) := by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff]
                  rcases hw with rfl | rfl
                  · exact ⟨haM, haU⟩
                  · exact ⟨hbM, hbU⟩
                have h2 : 2 ≤ (Finset.univ.filter (· ∈ M' ∩ U_qxw₂)).card :=
                  (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub)
                have hle1' : (Finset.univ.filter (· ∈ M' ∩ U_qxw₂)).card ≤ 1 :=
                  (hcard_congr (congrArg (M' ∩ ·) hU_qxw₂_abs.symm)).trans_le hle1
                exact Nat.not_le.mpr h2 hle1'
              have hnot_vU_q : ∀ v₀ ∈ U_qxw₂, ¬ (v₀ ∈ M' ∧ q ∈ M') := by
                rintro v₀ hv₀U ⟨hv₀M, hqM⟩
                have hv₀_abs : v₀ ∈ U_qxw₂_abs := hU_qxw₂_abs ▸ hv₀U
                have h3_abs : 3 ≤ U_qxw₂_abs.ncard := by
                  rw [hncard_W]
                  have hcard_eq : (Finset.univ.filter (· ∈ U_qxw₂_abs)).card =
                      (Finset.univ.filter (· ∈ U)).card :=
                    (hcard_congr hU_qxw₂_abs).trans hU_qxw₂_card
                  omega
                obtain ⟨w, hwU_abs, hwv₀, hwv₀_adj⟩ :=
                  (not_uniform_in_primeSet h3_abs hU_qxw₂_abs_prime hv₀_abs).1
                have hwU : w ∈ U_qxw₂ := hU_qxw₂_abs ▸ hwU_abs
                have hwM' : w ∉ M' := fun hwM ↦ hwv₀ (hM'_le1 w hwM hwU v₀ hv₀M hv₀U)
                rcases hM'_mod w (Or.inl (Or.inl hwU)) hwM' with hallw | hnonew
                · exact hnone3 w hwU_abs ((G.adj_comm w q).mp (hallw q hqM))
                · exact hnonew v₀ hv₀M ((G.adj_comm v₀ w).mp hwv₀_adj)
              have hnot_qr : ¬ (q ∈ M' ∧ r ∈ M') := by
                rintro ⟨hqM, hrM⟩
                have hxM' : x ∉ M' := fun hxM ↦ hnot_vU_q x hxU_qxw₂ ⟨hxM, hqM⟩
                rcases hM'_mod x (Or.inl (Or.inl hxU_qxw₂)) hxM' with hallx | hnonex
                · exact hnone3 x hxU_qxw₂_abs ((G.adj_comm x q).mp (hallx q hqM))
                · exact hnonex r hrM hxr_true
              have hnot_vU_r : ∀ v₀ ∈ U_qxw₂, ¬ (v₀ ∈ M' ∧ r ∈ M') := by
                rintro v₀ hv₀U ⟨hv₀M, hrM⟩
                have hqM' : q ∉ M' := fun hqM ↦ hnot_vU_q v₀ hv₀U ⟨hv₀M, hqM⟩
                rcases hM'_mod q (Or.inl (Or.inr rfl)) hqM' with hallq | hnoneq
                · exact hnone3 v₀ (hU_qxw₂_abs ▸ hv₀U) (hallq v₀ hv₀M)
                · exact hnoneq r hrM hqr_true
              obtain ⟨⟨⟨a, haUqr⟩, haM⟩, ⟨⟨b, hbUqr⟩, hbM⟩, hab⟩ := hM_nt
              have haM' : a ∈ M' := ⟨⟨a, haUqr⟩, haM, rfl⟩
              have hbM' : b ∈ M' := ⟨⟨b, hbUqr⟩, hbM, rfl⟩
              have hab' : a ≠ b := fun h ↦ hab (Subtype.ext (Subtype.ext h))
              rcases haUqr with (haU | haq) | har
              · rcases hbUqr with (hbU | hbq) | hbr
                · exact hab' (hM'_le1 a haM' haU b hbM' hbU)
                · rw [Set.mem_singleton_iff] at hbq; subst b
                  exact hnot_vU_q a haU ⟨haM', hbM'⟩
                · rw [Set.mem_singleton_iff] at hbr; subst b
                  exact hnot_vU_r a haU ⟨haM', hbM'⟩
              · rw [Set.mem_singleton_iff] at haq; subst a
                rcases hbUqr with (hbU | hbq) | hbr
                · exact hnot_vU_q b hbU ⟨hbM', haM'⟩
                · exact hab' (Set.mem_singleton_iff.mp hbq).symm
                · rw [Set.mem_singleton_iff] at hbr; subst b
                  exact hnot_qr ⟨haM', hbM'⟩
              · rw [Set.mem_singleton_iff] at har; subst a
                rcases hbUqr with (hbU | hbq) | hbr
                · exact hnot_vU_r b hbU ⟨hbM', haM'⟩
                · rw [Set.mem_singleton_iff] at hbq; subst b
                  exact hnot_qr ⟨hbM', haM'⟩
                · exact hab' (Set.mem_singleton_iff.mp hbr).symm
            · ext ⟨v, hvUqr⟩
              simp only [Set.mem_univ, iff_true]
              have hrM' : r ∈ M' := by
                by_contra hrM
                rcases hM'_mod r (Or.inr rfl) hrM with hallr | hnoner
                · exact hrz_false (hallr z (hsub_U hzU_qxw₂_abs))
                · exact hnoner x (hsub_U hxU_qxw₂_abs) ((G.adj_comm r x).mpr hxr_true)
              have hqM' : q ∈ M' := by
                by_contra hqM
                rcases hM'_mod q (Or.inl (Or.inr rfl)) hqM with hallq | hnoneq
                · exact hnone3 z hzU_qxw₂_abs (hallq z (hsub_U hzU_qxw₂_abs))
                · exact hnoneq r hrM' hqr_true
              rcases hvUqr with (hvU | hvq) | hvr
              · obtain ⟨w, hwM, hweq⟩ := hsub_U (hU_qxw₂_abs ▸ hvU); exact hweq ▸ hwM
              · obtain ⟨w, hwM, hweq⟩ :=
                hqM'; exact hweq.trans (Set.mem_singleton_iff.mp hvq).symm ▸ hwM
              · obtain ⟨w, hwM, hweq⟩ :=
                hrM'; exact hweq.trans (Set.mem_singleton_iff.mp hvr).symm ▸ hwM
          · have hsU_qxw₂ : s ∈ U_qxw₂ := hU_qxw₂_abs ▸ hsU_qxw₂_abs
            rw [hU_qxw₂_abs] at htws
            have hsU_qxw₂_mem : s ∈ (((((U \ {u.1} ∪ ({y} : Set W)) \ ({w₂} : Set W)) ∪
              ({z} : Set W)) \ ({q} : Set W)) ∪ ({x} : Set W)) \ ({r} : Set W) ∨
                s ∈ ({w₂} : Set W) := hsU_qxw₂
            rcases hsU_qxw₂_mem with
              ⟨⟨⟨⟨hsU, hsu⟩ | hsy_eq, hsw₂⟩ | hsz_eq, hsq⟩ | hsx_eq, hsr⟩ | hsw₂_eq
            · have hsU' : s ∈ U' := Or.inl ⟨Or.inl ⟨hsU, hsu⟩, hsw₂⟩
              have hsU_qx : s ∈ U_qx := Or.inl ⟨hsU', hsq⟩
              have hsU_qxw₂' : s ∈ U_qxw₂ := Or.inl ⟨hsU_qx, hsr⟩
              have hqs : q ≠ s := fun h ↦ hqU_qxw₂ (h ▸ hsU_qxw₂')
              have hrs : r ≠ s := fun h ↦ hsr (Set.mem_singleton_iff.mpr h.symm)
              let U_qs : Set W := (U_qxw₂ \ {s}) ∪ {q}
              have hU_qs_prime : IsPrimeSet G U_qs :=
                isPrimeSet_swap_vertex hU_qxw₂_prime hsU_qxw₂' hqU_qxw₂ htws
              have hU_qs_card : (Finset.univ.filter (· ∈ U_qs)).card =
                  (Finset.univ.filter (· ∈ U)).card :=
                ((hcard_congr rfl).trans (hcard_swap U_qxw₂ s q hsU_qxw₂' hqU_qxw₂)).trans
                  ((hcard_congr rfl).trans hU_qxw₂_card)
              have hrU_qs : r ∉ U_qs := by
                rintro (⟨⟨_, hrr⟩ | hrw₂_eq, _⟩ | hrq_eq)
                · exact hrr (Set.mem_singleton r)
                · exact hrw₂ hrw₂_eq
                · exact hrq hrq_eq
              have hnot_U_qs_r : ¬ IsPrimeSet G (insert r U_qs) := by
                rw [← Set.union_singleton]
                exact hno_ext (U_qs ∪ {r})
                  (((hcard_congr rfl).trans (hcard_ins U_qs r hrU_qs)).trans
                    (congrArg (· + 1) ((hcard_congr rfl).trans hU_qs_card)))
              have hqU_qs : q ∈ U_qs := Or.inr rfl
              have hsw₂_ne : s ≠ w₂ := fun h ↦ hsw₂ (Set.mem_singleton_iff.mpr h)
              have hw₂U_qs : w₂ ∈ U_qs := Or.inl ⟨hw₂U_qxw₂, hsw₂_ne.symm⟩
              have hzU_qs : z ∈ U_qs := Or.inl ⟨hzU_qxw₂, fun h ↦ hzU (h ▸ hsU)⟩
              have hxU_qs : x ∈ U_qs := Or.inl ⟨hxU_qxw₂, fun h ↦ hxU (h ▸ hsU)⟩
              have hyU_qs : y ∈ U_qs := Or.inl ⟨hyU_qxw₂, fun h ↦
                hy_eq_or_not.elim
                  (fun hyu ↦ hsu (Set.mem_singleton_iff.mpr (h.symm.trans hyu)))
                  (fun hyU ↦ hyU (h ▸ hsU))⟩
              obtain ⟨U_qs_abs, hU_qs_abs⟩ : ∃ S, S = U_qs := ⟨U_qs, rfl⟩
              have hU_qs_abs_card : (Finset.univ.filter (· ∈ U_qs_abs)).card =
                (Finset.univ.filter (· ∈ U)).card := (hcard_congr hU_qs_abs).trans hU_qs_card
              rw [← hU_qs_abs] at hU_qs_prime hrU_qs hnot_U_qs_r hqU_qs hw₂U_qs hzU_qs hxU_qs hyU_qs
              have hrx_opp : ¬ (G.Adj r x ↔ G.Adj z x) := fun h ↦
                hw₂x ((htwr x (Or.inr rfl) (fun h' ↦ hxU (h' ▸ hrU))).trans h)
              have hw₂x_y : G.Adj w₂ x ↔ G.Adj w₂ y :=
                ⟨fun hx ↦ by
                  by_contra hy
                  exact hw₂y (iff_of_false hy (fun h ↦ hw₂x (iff_of_true hx h))),
                 fun hy ↦ by
                  by_contra hx
                  exact hw₂x (iff_of_false hx (fun h ↦ hw₂y (iff_of_true hy h)))⟩
              rcases not_isPrimeSet_insert hU_qs_prime hrU_qs hnot_U_qs_r with
                hall5 | hnone5 | ⟨t, htU_qs, htwt⟩
              · exact hrq_opp (iff_of_true (hall5 q hqU_qs)
                  ((hzunif r hrU hru).mp ((G.adj_comm r z).mp (hall5 z hzU_qs))))
              · exact hrq_opp (iff_of_false (fun h ↦ hnone5 q hqU_qs h)
                  (fun h ↦ hnone5 z hzU_qs ((G.adj_comm z r).mp ((hzunif r hrU hru).mpr h))))
              · rw [hU_qs_abs] at htU_qs htwt hqU_qs hw₂U_qs hzU_qs hxU_qs hyU_qs
                rcases htU_qs with
                  ⟨⟨⟨⟨⟨htU, htu⟩ | hty_eq, htw₂⟩ | htz_eq, htq⟩ | htx_eq, htr⟩ | htw₂_eq, hts⟩ |
                    htq_eq
                · have hrt : r ≠ t := fun h ↦ htr (Set.mem_singleton_iff.mpr h.symm)
                  have htU' : t ∈ U' := Or.inl ⟨Or.inl ⟨htU, htu⟩, htw₂⟩
                  have htU_qx : t ∈ U_qx := Or.inl ⟨htU', htq⟩
                  have htU_qxw₂ : t ∈ U_qxw₂ := Or.inl ⟨htU_qx, htr⟩
                  have htq_ne : t ≠ q := fun h ↦ htq (Set.mem_singleton_iff.mpr h)
                  have hts_ne : t ≠ s := fun h ↦ hts (Set.mem_singleton_iff.mpr h)
                  have hty_ne : t ≠ y := fun h ↦
                    hy_eq_or_not.elim
                      (fun hyu ↦ htu (Set.mem_singleton_iff.mpr (h.trans hyu)))
                      (fun hyU ↦ hyU (h ▸ htU))
                  exact not_twins_in_primeSet (by omega) hU hrU htU hrt
                    fun v hvU hvr hvt ↦ by
                      by_cases hvw₂ : v = w₂
                      · subst v
                        exact (hw₂_unif_rest r hrU hru hrw₂).trans
                          (hw₂_unif_rest t htU htu htw₂).symm
                      · by_cases hvu : v = u.1
                        · subst v
                          have hru_rx : G.Adj r u.1 ↔ G.Adj r x := by
                            simpa [adj_comm] using (hx_agrees r hrU hru).symm
                          have htu_ty : G.Adj t u.1 ↔ G.Adj t y := by
                            simpa [adj_comm] using (hy_agrees t htU htu).symm
                          have hru_t : G.Adj r u.1 ↔ G.Adj t u.1 := by
                            calc G.Adj r u.1 ↔ G.Adj r x := hru_rx
                              _ ↔ G.Adj w₂ x := (htwr x (Or.inr rfl) (fun h ↦ hxU (h ▸ hrU))).symm
                              _ ↔ G.Adj w₂ y := hw₂x_y
                              _ ↔ G.Adj r y := htwr y (Or.inl ⟨hyU', hyq⟩) hyr_ne
                              _ ↔ G.Adj t y := htwt y hyU_qs hty_ne.symm
                              _ ↔ G.Adj t u.1 := htu_ty.symm
                          exact (G.adj_comm u.1 r).trans (hru_t.trans (G.adj_comm t u.1))
                        · by_cases hvq : v = q
                          · subst v
                            exact (G.adj_comm q r).trans
                              ((htwt q hqU_qs htq_ne.symm).trans (G.adj_comm t q))
                          · by_cases hvs : v = s
                            · subst v
                              have h3_qs_abs : 3 ≤ U_qs_abs.ncard := by
                                rw [hncard_W]; omega
                              have hsU_qs : s ∉ U_qs_abs := by
                                rw [hU_qs_abs]
                                rintro (⟨_, hss⟩ | hsq_eq)
                                · exact hss (Set.mem_singleton s)
                                · exact hqs (Set.mem_singleton_iff.mp hsq_eq).symm
                              have ht_in_qs : t ∈ U_qs_abs := by
                                rw [hU_qs_abs]
                                exact Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl
                                  ⟨htU, htu⟩, htw₂⟩, htq⟩, htr⟩, hts⟩
                              have hrz_eq : G.Adj r z ↔ G.Adj z x :=
                                (G.adj_comm r z).trans (hzunif r hrU hru)
                              have htws_qs : ∀ v ∈ U_qs_abs, v ≠ q → (G.Adj q v ↔ G.Adj s v) := by
                                intro v hv hvq
                                rw [hU_qs_abs] at hv
                                rcases hv with ⟨hv_qxw₂, hvs⟩ | hvq_eq
                                · exact htws v hv_qxw₂ (fun h ↦ hvs (Set.mem_singleton_iff.mpr h))
                                · exact absurd (Set.mem_singleton_iff.mp hvq_eq) hvq
                              have hrs_t : G.Adj r s ↔ G.Adj s t :=
                                twin_in_swap_extends_to_swapped_vertex G hU_qs_prime h3_qs_abs
                                  (fun S _ ↦ by convert hncard_W S)
                                  (fun {S₁ S₂} _ _ h ↦ by convert hcard_congr h)
                                  (fun S _ v _ hv ↦ by convert hcard_ins S v hv) hU_qs_abs_card
                                  hno_ext2_ncard hrs hrU_qs hsU_qs ht_in_qs
                                  (hU_qs_abs ▸ hqU_qs) (hU_qs_abs ▸ hxU_qs) (hU_qs_abs ▸ hzU_qs)
                                  htq_ne.symm hrz_eq hrx_opp (hU_qs_abs ▸ htwt) htws_qs
                              exact (G.adj_comm s r).trans hrs_t
                            · have hvU_qs : v ∈ U_qs :=
                                Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl
                                  ⟨hvU, hvu⟩, hvw₂⟩, hvq⟩, hvr⟩, hvs⟩
                              exact (G.adj_comm v r).trans
                                ((htwt v hvU_qs hvt).trans (G.adj_comm t v))
                · rw [Set.mem_singleton_iff] at hty_eq; subst t
                  exact hndiff ((((htwr z (Or.inl ⟨hzU', hzq⟩) (fun h ↦ hzU (h ▸ hrU))).symm).trans
                    hw₂z).symm.trans ((htwt z hzU_qs hz_ne_y).trans (G.adj_comm y z)))
                · rw [Set.mem_singleton_iff] at htz_eq; subst t
                  exact hrx_opp (htwt x hxU_qs hz_ne_x.symm)
                · rw [Set.mem_singleton_iff] at htx_eq; subst t
                  have hw₂q_ne : w₂ ≠ q := fun h ↦ hqw₂ (Set.mem_singleton_iff.mpr h.symm)
                  exact not_twins_in_primeSet (by omega) hU hw₂U hqU hw₂q_ne
                    fun v hvU hvw₂ hvq ↦ by
                      by_cases hvu : v = u.1
                      · subst v
                        have huw₂_x : G.Adj u.1 w₂ ↔ G.Adj x w₂ := by
                          simpa [adj_comm] using (hx_agrees w₂ hw₂U hw₂u).symm
                        have huq_x : G.Adj u.1 q ↔ G.Adj x q := by
                          simpa [adj_comm] using (hx_agrees q hqU hqu).symm
                        have hxw₂_rx : G.Adj x w₂ ↔ G.Adj r x := by
                          simpa [adj_comm] using htwr x (Or.inr rfl) (fun h ↦ hxU (h ▸ hrU))
                        calc G.Adj u.1 w₂ ↔ G.Adj x w₂ := huw₂_x
                          _ ↔ G.Adj r x := hxw₂_rx
                          _ ↔ G.Adj x r := G.adj_comm r x
                          _ ↔ G.Adj q r := htwq r hrU' hrq
                          _ ↔ G.Adj r q := G.adj_comm q r
                          _ ↔ G.Adj x q := htwt q hqU_qs (fun h ↦ hxU (h ▸ hqU))
                          _ ↔ G.Adj u.1 q := huq_x.symm
                      · by_cases hvr : v = r
                        · subst v
                          have hrw₂_rx : G.Adj r w₂ ↔ G.Adj r x :=
                            (htwt w₂ hw₂U_qs (fun h ↦ hxU (h ▸ hw₂U))).trans
                              ((G.adj_comm x w₂).trans (htwr x (Or.inr rfl) (fun h ↦ hxU
                                (h ▸ hrU))))
                          calc G.Adj r w₂ ↔ G.Adj r x := hrw₂_rx
                            _ ↔ G.Adj x r := G.adj_comm r x
                            _ ↔ G.Adj q r := htwq r hrU' hrq
                            _ ↔ G.Adj r q := G.adj_comm q r
                        · by_cases hvs : v = s
                          · subst v
                            calc G.Adj s w₂ ↔ G.Adj q w₂ := (htws w₂ hw₂U_qxw₂ hsw₂_ne.symm).symm
                              _ ↔ G.Adj w₂ q := G.adj_comm q w₂
                              _ ↔ G.Adj z x := hw₂q
                              _ ↔ G.Adj w₂ r := (hw₂_unif_rest r hrU hru hrw₂).symm
                              _ ↔ G.Adj r w₂ := G.adj_comm w₂ r
                              _ ↔ G.Adj r x := (htwt w₂ hw₂U_qs (fun h ↦ hxU (h ▸ hw₂U))).trans
                                ((G.adj_comm x w₂).trans (htwr x (Or.inr rfl) (fun h ↦ hxU
                                  (h ▸ hrU))))
                              _ ↔ G.Adj x r := G.adj_comm r x
                              _ ↔ G.Adj q r := htwq r hrU' hrq
                              _ ↔ G.Adj r q := G.adj_comm q r
                              _ ↔ G.Adj x q := htwt q hqU_qs (fun h ↦ hxU (h ▸ hqU))
                              _ ↔ G.Adj q x := G.adj_comm x q
                              _ ↔ G.Adj s x := htws x hxU_qxw₂ (fun h ↦ hxU (h ▸ hsU))
                              _ ↔ G.Adj x s := G.adj_comm s x
                              _ ↔ G.Adj q s := htwq s hsU' hsq
                              _ ↔ G.Adj s q := G.adj_comm q s
                          · have hvU' : v ∈ U' := Or.inl ⟨Or.inl ⟨hvU, hvu⟩, hvw₂⟩
                            have hvU_qs : v ∈ U_qs :=
                              Or.inl ⟨Or.inl ⟨Or.inl ⟨hvU', hvq⟩, hvr⟩, hvs⟩
                            have hvx : v ≠ x := fun h ↦ hxU (h ▸ hvU)
                            calc G.Adj v w₂ ↔ G.Adj w₂ v := G.adj_comm v w₂
                              _ ↔ G.Adj r v := htwr v (Or.inl ⟨hvU', hvq⟩) hvr
                              _ ↔ G.Adj x v := htwt v hvU_qs hvx
                              _ ↔ G.Adj q v := htwq v hvU' hvq
                              _ ↔ G.Adj v q := G.adj_comm q v
                · rw [Set.mem_singleton_iff] at htw₂_eq; subst t
                  exact hrq_opp ((htwt q hqU_qs (fun h ↦ hqw₂
                    (Set.mem_singleton_iff.mpr h))).trans hw₂q)
                · rw [Set.mem_singleton_iff] at htq_eq; subst t
                  exact not_twins_in_primeSet (by omega) hU hrU hsU hrs
                    fun v hvU hvr hvs ↦ by
                      by_cases hvw₂ : v = w₂
                      · subst v
                        exact (hw₂_unif_rest r hrU hru hrw₂).trans
                          (hw₂_unif_rest s hsU hsu hsw₂).symm
                      · by_cases hvu : v = u.1
                        · subst v
                          have hru_rx : G.Adj r u.1 ↔ G.Adj r x := by
                            simpa [adj_comm] using (hx_agrees r hrU hru).symm
                          have hsu_sy : G.Adj s u.1 ↔ G.Adj s y := by
                            simpa [adj_comm] using (hy_agrees s hsU hsu).symm
                          have hsy_ne : s ≠ y := fun h ↦
                            hy_eq_or_not.elim (fun hyu ↦ hsu (h.trans hyu)) (fun hyU ↦ hyU
                              (h ▸ hsU))
                          have hru_s : G.Adj r u.1 ↔ G.Adj s u.1 := by
                            calc G.Adj r u.1 ↔ G.Adj r x := hru_rx
                              _ ↔ G.Adj w₂ x := (htwr x (Or.inr rfl) (fun h ↦ hxU (h ▸ hrU))).symm
                              _ ↔ G.Adj w₂ y := hw₂x_y
                              _ ↔ G.Adj r y := htwr y (Or.inl ⟨hyU', hyq⟩) hyr_ne
                              _ ↔ G.Adj q y := htwt y hyU_qs hyq
                              _ ↔ G.Adj s y := htws y hyU_qxw₂ hsy_ne.symm
                              _ ↔ G.Adj s u.1 := hsu_sy.symm
                          exact (G.adj_comm u.1 r).trans (hru_s.trans (G.adj_comm s u.1))
                        · by_cases hvq : v = q
                          · subst v
                            have hxq_ne : x ≠ q := fun h ↦ hxU (h ▸ hqU)
                            have hqr_qs : G.Adj r q ↔ G.Adj s q := by
                              calc G.Adj r q ↔ G.Adj q r := G.adj_comm r q
                                _ ↔ G.Adj x r := (htwq r hrU' hrq).symm
                                _ ↔ G.Adj r x := G.adj_comm x r
                                _ ↔ G.Adj q x := htwt x hxU_qs hxq_ne
                                _ ↔ G.Adj s x := htws x hxU_qxw₂ (fun h ↦ hxU (h ▸ hsU))
                                _ ↔ G.Adj x s := G.adj_comm s x
                                _ ↔ G.Adj q s := htwq s hsU' hsq
                                _ ↔ G.Adj s q := G.adj_comm q s
                            exact (G.adj_comm q r).trans (hqr_qs.trans (G.adj_comm s q))
                          · have hvU_qxw₂ : v ∈ U_qxw₂ :=
                              Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl ⟨hvU, hvu⟩, hvw₂⟩, hvq⟩, hvr⟩
                            have hvU_qs : v ∈ U_qs := Or.inl ⟨hvU_qxw₂, hvs⟩
                            exact (G.adj_comm v r).trans
                              ((htwt v hvU_qs hvq).trans ((htws v hvU_qxw₂ hvs).trans
                                (G.adj_comm s v)))
            · rw [Set.mem_singleton_iff] at hsy_eq; subst s
              exact hndiff (hqz.symm.trans ((htws z hzU_qxw₂ hz_ne_y).trans (G.adj_comm y z)))
            · rw [Set.mem_singleton_iff] at hsz_eq; subst s
              have hqy_u' : G.Adj q y ↔ G.Adj q u.1 :=
                (G.adj_comm q y).trans ((hy_agrees q hqU hqu).trans (G.adj_comm u.1 q))
              exact hndiff ((htws x hxU_qxw₂ hz_ne_x.symm).symm.trans
                (hqx_eq.trans (hqy_u'.symm.trans (htws y hyU_qxw₂ hz_ne_y.symm))))
            · rw [Set.mem_singleton_iff] at hsx_eq; subst s
              exact hw₂x ((G.adj_comm w₂ x).trans
                ((htws w₂ hw₂U_qxw₂ (fun h ↦ hxU (h ▸ hw₂U))).symm.trans
                  ((G.adj_comm q w₂).trans hw₂q)))
            · rw [Set.mem_singleton_iff] at hsw₂_eq; subst s
              let U_fin : Set W := (U_qxw₂ \ {w₂}) ∪ {q}
              have hU_fin_prime : IsPrimeSet G U_fin :=
                isPrimeSet_swap_vertex hU_qxw₂_prime hw₂U_qxw₂ hqU_qxw₂ htws
              have hU_fin_card : (Finset.univ.filter (· ∈ U_fin)).card =
                  (Finset.univ.filter (· ∈ U)).card :=
                ((hcard_congr rfl).trans (hcard_swap U_qxw₂ w₂ q hw₂U_qxw₂ hqU_qxw₂)).trans
                  ((hcard_congr rfl).trans hU_qxw₂_card)
              have hrU_fin : r ∉ U_fin := by
                rintro (⟨⟨⟨⟨⟨_, _⟩ | hry_eq, _⟩ | hrz_eq, _⟩ | hrx_eq, hrr⟩ | hrw₂_eq, _⟩ | hrq_eq)
                · exact hrr (Set.mem_singleton r)
                · exact hy_eq_or_not.elim
                    (fun hyu ↦ hru ((Set.mem_singleton_iff.mp hry_eq).trans hyu))
                    (fun hyU ↦ hyU ((Set.mem_singleton_iff.mp hry_eq) ▸ hrU))
                · exact hzU ((Set.mem_singleton_iff.mp hrz_eq) ▸ hrU)
                · exact hxU ((Set.mem_singleton_iff.mp hrx_eq) ▸ hrU)
                · exact hrw₂ hrw₂_eq
                · exact hrq hrq_eq
              have hnot_U_fin_r : ¬ IsPrimeSet G (insert r U_fin) := by
                rw [← Set.union_singleton]
                exact hno_ext (U_fin ∪ {r})
                  (((hcard_congr rfl).trans (hcard_ins U_fin r hrU_fin)).trans
                    (congrArg (· + 1) ((hcard_congr rfl).trans hU_fin_card)))
              have hqU_fin : q ∈ U_fin := Or.inr rfl
              have hzU_fin : z ∈ U_fin :=
                Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inr rfl, fun h ↦ hzU (h ▸ hqU)⟩,
                  fun h ↦ hzU (h ▸ hrU)⟩, fun h ↦ hzU (h ▸ hw₂U)⟩
              rcases not_isPrimeSet_insert hU_fin_prime hrU_fin hnot_U_fin_r with
                hall4 | hnone4 | ⟨t, htU_fin, htwt⟩
              · exact hrq_opp (iff_of_true (hall4 q hqU_fin)
                  ((hzunif r hrU hru).mp ((G.adj_comm r z).mp (hall4 z hzU_fin))))
              · exact hrq_opp (iff_of_false (fun h ↦ hnone4 q hqU_fin h)
                  (fun h ↦ hnone4 z hzU_fin ((G.adj_comm z r).mp ((hzunif r hrU hru).mpr h))))
              · have ht_U' : t ∈ U' \ {r} ∨ t = x := by
                  rcases htU_fin with
                    ⟨⟨⟨⟨⟨htU, htu⟩ | hty_eq, htw₂⟩ | htz_eq, htq⟩ | htx_eq, htr⟩ |
                      htw₂_eq, hnw₂⟩ | htq_eq
                  · exact Or.inl ⟨Or.inl ⟨Or.inl ⟨htU, htu⟩, htw₂⟩, htr⟩
                  · rw [Set.mem_singleton_iff] at hty_eq; subst t
                    exact Or.inl ⟨Or.inl ⟨Or.inr rfl, hyw₂_ne⟩,
                      fun h ↦ hyr_ne (Set.mem_singleton_iff.mp h)⟩
                  · rw [Set.mem_singleton_iff] at htz_eq; subst t
                    exact Or.inl ⟨Or.inr rfl, fun h ↦ hzU (h ▸ hrU)⟩
                  · rw [Set.mem_singleton_iff] at htx_eq; subst t
                    exact Or.inr rfl
                  · exact absurd htw₂_eq hnw₂
                  · rw [Set.mem_singleton_iff] at htq_eq; subst t
                    exact Or.inl ⟨hqU', fun h ↦ hrq (Set.mem_singleton_iff.mpr h.symm)⟩
                have hU'_ncard : U'.ncard = U.ncard := by
                  rw [hncard_W, hncard_W]; exact (hcard_congr rfl).trans hU'_card
                rcases ht_U' with ⟨htU', htr_ne⟩ | htx_eq
                · exact not_twins_in_primeSet (by omega)
                    hU'_prime hrU' htU' (fun h ↦ htr_ne (Set.mem_singleton_iff.mpr h.symm))
                    fun v hvU' hvr hvt ↦ by
                      have hvU_fin : v ∈ U_fin := by
                        by_cases hvq : v = q
                        · exact hvq ▸ hqU_fin
                        · rcases hvU' with ⟨⟨hvU, hvu⟩ | hvy_eq, hvw₂⟩ | hvz_eq
                          · exact Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl
                            ⟨hvU, hvu⟩, hvw₂⟩, hvq⟩, hvr⟩, hvw₂⟩
                          · rw [Set.mem_singleton_iff] at hvy_eq; subst v
                            exact Or.inl ⟨Or.inl ⟨Or.inl ⟨hyU', hvq⟩, hvr⟩, hyw₂_ne⟩
                          · rw [Set.mem_singleton_iff] at hvz_eq; subst v
                            exact hzU_fin
                      simpa [adj_comm] using (htwt v hvU_fin hvt)
                · subst t
                  exact not_twins_in_primeSet (by omega)
                    hU'_prime hrU' hqU' hrq
                    fun v hvU' hvr hvq ↦ by
                      have hvU_fin : v ∈ U_fin := by
                        rcases hvU' with ⟨⟨hvU, hvu⟩ | hvy_eq, hvw₂⟩ | hvz_eq
                        · exact Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl
                          ⟨hvU, hvu⟩, hvw₂⟩, hvq⟩, hvr⟩, hvw₂⟩
                        · rw [Set.mem_singleton_iff] at hvy_eq; subst v
                          exact Or.inl ⟨Or.inl ⟨Or.inl ⟨hyU', hvq⟩, hvr⟩, hyw₂_ne⟩
                        · rw [Set.mem_singleton_iff] at hvz_eq; subst v
                          exact hzU_fin
                      have hvx : v ≠ x := by
                        by_cases hvy : v = y
                        · subst v; exact fun h ↦ hxy h.symm
                        · exact fun h ↦ hxU (h ▸ (by
                            rcases hvU' with ⟨⟨hvU, _⟩ | hvy_eq, _⟩ | hvz_eq
                            · exact hvU
                            · exact absurd (Set.mem_singleton_iff.mp hvy_eq) hvy
                            · exact absurd (Set.mem_singleton_iff.mp hvz_eq)
                                (fun h' ↦ hz_ne_x (h'.symm.trans h))))
                      simpa [adj_comm] using (htwt v hvU_fin hvx).trans (htwq v hvU' hvq)
        · rw [Set.mem_singleton_iff] at hry_eq; subst r
          exact hndiff (hw₂z.symm.trans
            ((htwr z (Or.inl ⟨hzU', hzq⟩) hz_ne_y).trans (G.adj_comm y z)))
        · rw [Set.mem_singleton_iff] at hrz_eq; subst r
          exact hw₂x (htwr x (Or.inr rfl) hz_ne_x.symm)
        · rw [Set.mem_singleton_iff] at hrx_eq; subst r
          have hw₂q_ne : w₂ ≠ q := fun h ↦ hqw₂ (Set.mem_singleton_iff.mpr h.symm)
          exact not_twins_in_primeSet (by rw [hncard_W]; omega) hU hw₂U hqU hw₂q_ne
            fun v hvU hvw₂ hvq ↦ by
              by_cases hvu : v = u.1
              · subst hvu
                have hw₂y_eq : G.Adj w₂ y ↔ G.Adj w₂ u.1 := by
                  simpa [adj_comm] using hy_agrees w₂ hw₂U hw₂u
                have hqy_eq : G.Adj q y ↔ G.Adj q u.1 := by
                  simpa [adj_comm] using hy_agrees q hqU hqu
                simpa [adj_comm] using
                  hw₂y_eq.symm.trans ((htwr y (Or.inl ⟨hyU', hyq⟩) hxy.symm).trans
                    ((htwq y hyU' hyq).trans hqy_eq))
              · have hvU' : v ∈ U' := Or.inl ⟨Or.inl ⟨hvU, hvu⟩, hvw₂⟩
                have hvU_qx : v ∈ U_qx := Or.inl ⟨hvU', hvq⟩
                have hvx : v ≠ x := fun h ↦ hxU (h ▸ hvU)
                simpa [adj_comm] using (htwr v hvU_qx hvx).trans (htwq v hvU' hvq)
    · rw [Set.mem_singleton_iff] at hqy_eq; subst q
      exact hndiff ((G.adj_comm z x).trans ((htwq z (Or.inr rfl) hz_ne_y).trans (G.adj_comm y z)))
    · rw [Set.mem_singleton_iff] at hqz_eq; subst q
      exact not_twins_in_primeSet (by omega) hU u.2 hw₂U hw₂u.symm
        fun v hvU hvu hvw₂ ↦ by
          have hvU' : v ∈ U' := Or.inl ⟨Or.inl ⟨hvU, hvu⟩, hvw₂⟩
          have hvz : v ≠ z := fun h ↦ hzU (h ▸ hvU)
          calc G.Adj v u.1 ↔ G.Adj u.1 v := G.adj_comm v u.1
            _ ↔ G.Adj x v := (hx_agrees v hvU hvu).symm
            _ ↔ G.Adj z v := htwq v hvU' hvz
            _ ↔ G.Adj z x := hzunif v hvU hvu
            _ ↔ G.Adj w₂ v := (hw₂_unif_rest v hvU hvu hvw₂).symm
            _ ↔ G.Adj v w₂ := G.adj_comm w₂ v

end PrimeExtensionStep

end Papers.arxiv_2401_01954
