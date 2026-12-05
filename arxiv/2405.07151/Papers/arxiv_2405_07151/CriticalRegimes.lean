module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Eghbal, Badri N. Vellambi, Lawrence
   Ong, Parastoo Sadeghi, "Group Complete-$\{s\}$ Pliable Index Coding", arXiv:2405.07151 (v1),
   https://arxiv.org/abs/2405.07151v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07151.Achievability
public import Papers.arxiv_2405_07151.BinaryMatrix
public import Papers.arxiv_2405_07151.GraphTools
public import Papers.arxiv_2405_07151.IncrementMAIS

/-!
# Optimal Rate Characterizations for the Critical and Non-Critical Regimes

This module formalizes the MAIS converse bounds and exact optimal rate characterizations for
Theorems 2, 3, and 4 (`thm:lastcriticalpt`, `thm:belowlastcriticalpt`, `thm:abovelastcriticalpt`)
of `arXiv:2405.07151v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_07151.maisSize_le_mul_sub`: general upper bound
  `maisSize D ≤ g * (m - s)`.
- `Papers.arxiv_2405_07151.le_maisSize_of_le_mul_sub`: MAIS lower bound `s + t ≤ maisSize D`
  for `(g - 1) * (m - s) < t` and `s + t ≤ g * (m - s)`.
- `Papers.arxiv_2405_07151.le_maisSize_of_aboveLastCriticalPoint`: MAIS lower bound
  `g * (m - s) ≤ maisSize D` for `(g - 1) * (m - s) < t ≤ g * (m - s) < s + t`.
- `Papers.arxiv_2405_07151.theorem2_lastCriticalPoint`,
  `Papers.arxiv_2405_07151.theorem2_lastCriticalPoint_mul_sub`: Theorem 2 exact optimal rate
  $R^*(m,s,g,t) = s + t = g(m - s)$ at the last critical point.
- `Papers.arxiv_2405_07151.theorem3_belowLastCriticalPoint`: Theorem 3 exact optimal rate
  $R^*(m,s,g,t) = s + t$ below the last critical point.
- `Papers.arxiv_2405_07151.theorem4_aboveLastCriticalPoint`,
  `Papers.arxiv_2405_07151.theorem4_aboveLastCriticalPoint_div`: Theorem 4 exact optimal rate
  $R^*(m,s,g,t) = g(m - s)$ above the last critical point.

## Source correspondence

- `main.tex` (`arXiv:2405.07151v1`):
  - Theorem 2 (`\label{thm:lastcriticalpt}`, lines 343--349, Appendix lines 597--637).
  - Theorem 3 (`\label{thm:belowlastcriticalpt}`, lines 351--356, Appendix lines 639--691).
  - Theorem 4 (`\label{thm:abovelastcriticalpt}`, lines 357--362, Appendix lines 693--695).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Corollary 4 in `IncrementMAIS.lean`).
-/

public section

namespace Papers.arxiv_2405_07151

open Finset Function

/-! ### 1. Group-counting, pigeonhole, and sink-appending helpers -/

private theorem sum_card_groupMessages_inter {m g : ℕ} (S : Finset (Fin m))
    (M : Finset (Fin (m * g))) :
    ∑ q ∈ S, (groupMessages m g q ∩ M).card = (S.biUnion (groupMessages m g) ∩ M).card := by
  have heq : S.biUnion (groupMessages m g) ∩ M =
      S.biUnion fun q ↦ groupMessages m g q ∩ M := by
    ext j
    simp only [mem_inter, mem_biUnion]
    exact ⟨fun ⟨⟨q, hqS, hjq⟩, hjM⟩ ↦ ⟨q, hqS, hjq, hjM⟩,
      fun ⟨q, hqS, hjq, hjM⟩ ↦ ⟨⟨q, hqS, hjq⟩, hjM⟩⟩
  rw [heq, card_biUnion]
  intro q₁ _ q₂ _ hne
  exact (disjoint_groupMessages hne).mono inter_subset_left inter_subset_left

private theorem sum_compl_card_groupMessages_inter {m g : ℕ} {A : Finset (Fin m)}
    {M : Finset (Fin (m * g))} (hdisj : ∀ a ∈ A, Disjoint (groupMessages m g a) M) :
    ∑ q ∈ Aᶜ, (groupMessages m g q ∩ M).card = M.card := by
  rw [sum_card_groupMessages_inter]
  have hsub : M ⊆ Aᶜ.biUnion (groupMessages m g) := fun j hjM ↦ by
    refine mem_biUnion.mpr ⟨msgGroup j, mem_compl.mpr fun hA ↦ ?_, mem_groupMessages_iff.mpr rfl⟩
    exact disjoint_left.mp (hdisj _ hA) (mem_groupMessages_iff.mpr rfl) hjM
  rw [inter_eq_right.mpr hsub]

private theorem card_filter_msgGroup_eq {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)}
    (hG : IsDistinctLabelAcyclic D G) (p : Fin m) :
    (G.filter fun v ↦ msgGroup v.msg = p).card =
      (groupMessages m g p ∩ nodeMessages G).card := by
  rcases isDistinctLabelAcyclic_iff.mp hG with ⟨_, hG_inj⟩
  have himg : (G.filter fun v ↦ msgGroup v.msg = p).image NodeRep.msg =
      groupMessages m g p ∩ nodeMessages G := by
    ext j
    simp only [mem_image, mem_filter, mem_inter, mem_groupMessages_iff, mem_nodeMessages_iff]
    constructor
    · rintro ⟨v, ⟨hvG, hvp⟩, rfl⟩
      exact ⟨hvp, v, hvG, rfl⟩
    · rintro ⟨hjp, v, hvG, rfl⟩
      exact ⟨v, ⟨hvG, hjp⟩, rfl⟩
  rw [← himg]
  exact (card_image_of_injOn (hG_inj.mono (filter_subset _ _))).symm

private theorem exists_mul_le_of_sum_le {α : Type*} {S : Finset α} (hS : S.Nonempty)
    (f : α → ℕ) {w : ℕ} (hw : w ≤ ∑ x ∈ S, f x) :
    ∃ x ∈ S, w ≤ S.card * f x := by
  obtain ⟨x, hxS, hmax⟩ := Finset.exists_max_image S f hS
  refine ⟨x, hxS, hw.trans ?_⟩
  calc ∑ y ∈ S, f y ≤ ∑ _ ∈ S, f x := sum_le_sum fun y hy ↦ hmax y hy
    _ = S.card * f x := by rw [sum_const, smul_eq_mul]

private theorem card_add_le_maisSize_of_sinks {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))}
    (hD_disj : ∀ x : Receiver m s, Disjoint (D x) (sideInfoMessages g x))
    {G_del : Finset (NodeRep D)} (hG_del : IsDistinctLabelAcyclic D G_del)
    {r_hat : Receiver m s} {K : Finset (Fin (m * g))}
    (hK_clos : K ⊆ emulationClosure g D r_hat)
    (hK_disj_G : Disjoint K (nodeMessages G_del))
    (hG_disj_side : Disjoint (nodeMessages G_del) (sideInfoMessages g r_hat)) :
    G_del.card + K.card ≤ maisSize D := by
  classical
  rcases isDistinctLabelAcyclic_iff.mp hG_del with ⟨hG_acyc, hG_inj⟩
  let Dstar := emulationClosure g D
  have hsubD : ∀ x : Receiver m s, D x ⊆ Dstar x := fun x ↦ by
    simpa only [Dstar, emulationClosure_apply] using subset_emulatedDecoded (hD_disj x)
  let liftG : {v : NodeRep D // v ∈ G_del} → NodeRep Dstar :=
    fun v ↦ ⟨v.1.rcvr, v.1.msg, hsubD v.1.rcvr v.1.mem_choice⟩
  have hG_lift_inj : Injective liftG := fun a b h ↦ Subtype.ext <| NodeRep.ext
    (congrArg (NodeRep.rcvr (D := Dstar)) h) (congrArg (NodeRep.msg (D := Dstar)) h)
  let G_star : Finset (NodeRep Dstar) := G_del.attach.map ⟨liftG, hG_lift_inj⟩
  let liftK : {k : Fin (m * g) // k ∈ K} → NodeRep Dstar :=
    fun k ↦ ⟨r_hat, k.1, hK_clos k.2⟩
  have hK_lift_inj : Injective liftK := fun a b h ↦
    Subtype.ext (congrArg (NodeRep.msg (D := Dstar)) h)
  let K_star : Finset (NodeRep Dstar) := K.attach.map ⟨liftK, hK_lift_inj⟩
  have hmem_G : ∀ u ∈ G_star, ∃ v ∈ G_del, u.rcvr = v.rcvr ∧ u.msg = v.msg := by
    intro u hu
    simp only [G_star, mem_map, mem_attach, true_and, Subtype.exists, liftG] at hu
    rcases hu with ⟨v, hvG, rfl⟩
    exact ⟨v, hvG, rfl, rfl⟩
  have hmem_K : ∀ u ∈ K_star, u.rcvr = r_hat ∧ u.msg ∈ K := by
    intro u hu
    simp only [K_star, mem_map, mem_attach, true_and, Subtype.exists, liftK] at hu
    rcases hu with ⟨k, hkK, rfl⟩
    exact ⟨rfl, hkK⟩
  have hdisj_GK : Disjoint G_star K_star := by
    rw [disjoint_left]
    intro u huG huK
    rcases hmem_G u huG with ⟨v, hvG, _, hvm⟩
    have hK := (hmem_K u huK).2
    exact disjoint_left.mp hK_disj_G (hvm ▸ hK) (mem_nodeMessages_iff.mpr ⟨v, hvG, rfl⟩)
  let G_new : Finset (NodeRep Dstar) := G_star ∪ K_star
  have hG_new_card : G_new.card = G_del.card + K.card := by
    rw [card_union_of_disjoint hdisj_GK]
    simp [G_star, K_star]
  have hG_new_inj : (G_new : Set (NodeRep Dstar)).InjOn NodeRep.msg := by
    intro a ha b hb hab
    simp only [G_new, mem_coe, mem_union] at ha hb
    rcases ha with haG | haK <;> rcases hb with hbG | hbK
    · rcases hmem_G a haG with ⟨va, hva, har, ham⟩
      rcases hmem_G b hbG with ⟨vb, hvb, hbr, hbm⟩
      have hv_eq := hG_inj hva hvb (ham.symm.trans (hab.trans hbm))
      exact NodeRep.ext (har.trans ((congrArg NodeRep.rcvr hv_eq).trans hbr.symm)) hab
    · rcases hmem_G a haG with ⟨va, hva, _, ham⟩
      have hK := (hmem_K b hbK).2
      exact absurd (hab.symm ▸ ham ▸ mem_nodeMessages_iff.mpr ⟨va, hva, rfl⟩)
        (disjoint_left.mp hK_disj_G hK)
    · rcases hmem_G b hbG with ⟨vb, hvb, _, hbm⟩
      have hK := (hmem_K a haK).2
      exact absurd (hab ▸ hbm ▸ mem_nodeMessages_iff.mpr ⟨vb, hvb, rfl⟩)
        (disjoint_left.mp hK_disj_G hK)
    · exact NodeRep.ext ((hmem_K a haK).1.trans (hmem_K b hbK).1.symm) hab
  obtain ⟨σ, hσ⟩ := (Digraph.isAcyclic_iff_exists_equiv_fin
    (D := (picodDigraph D).induce (G_del : Set (NodeRep D)))).mp hG_acyc
  let rk : G_new → ℕ := fun x ↦
    if hx : ∃ v ∈ G_del, v.rcvr = x.1.rcvr ∧ v.msg = x.1.msg then
      (σ ⟨Classical.choose hx, (Classical.choose_spec hx).1⟩).1
    else G_del.card
  have hrk_G : ∀ (x : G_new) (v : NodeRep D) (hv : v ∈ G_del),
      v.rcvr = x.1.rcvr → v.msg = x.1.msg → rk x = (σ ⟨v, hv⟩).1 := by
    intro x v hv hr hm
    have hx : ∃ w ∈ G_del, w.rcvr = x.1.rcvr ∧ w.msg = x.1.msg := ⟨v, hv, hr, hm⟩
    simp only [rk, hx, ↓reduceDIte]
    have hspec := Classical.choose_spec hx
    have heq : (⟨Classical.choose hx, hspec.1⟩ : G_del) = ⟨v, hv⟩ :=
      Subtype.ext (NodeRep.ext (hspec.2.1.trans hr.symm) (hspec.2.2.trans hm.symm))
    rw [heq]
  have hrk_lt_card : ∀ x : G_new, x.1 ∈ G_star → rk x < G_del.card := by
    intro x hxG
    rcases hmem_G x.1 hxG with ⟨v, hvG, hvr, hvm⟩
    rw [hrk_G x v hvG hvr.symm hvm.symm]
    simpa [Fintype.card_coe] using (σ ⟨v, hvG⟩).2
  have hrk_K : ∀ x : G_new, x.1 ∈ K_star → rk x = G_del.card := by
    intro x hxK
    have hxnot : ¬∃ v ∈ G_del, v.rcvr = x.1.rcvr ∧ v.msg = x.1.msg := by
      rintro ⟨v, hvG, _, hvm⟩
      exact disjoint_left.mp hK_disj_G (hvm ▸ (hmem_K x.1 hxK).2)
        (mem_nodeMessages_iff.mpr ⟨v, hvG, rfl⟩)
    simp only [rk, hxnot, ↓reduceDIte]
  let φ : ((picodDigraph Dstar).induce (G_new : Set (NodeRep Dstar))).Hom
      ⟨fun a b : ℕ ↦ a < b⟩ :=
    ⟨rk, fun {a b} hadj ↦ by
      rw [Digraph.induce_adj, picodDigraph_adj] at hadj
      have ha_mem : a.1 ∈ G_star ∨ a.1 ∈ K_star := by
        simpa [G_new] using a.2
      have hb_mem : b.1 ∈ G_star ∨ b.1 ∈ K_star := by
        simpa [G_new] using b.2
      rcases ha_mem with haG | haK
      · rcases hb_mem with hbG | hbK
        · rcases hmem_G a.1 haG with ⟨va, hva, har, ham⟩
          rcases hmem_G b.1 hbG with ⟨vb, hvb, hbr, hbm⟩
          rw [hrk_G a va hva har.symm ham.symm, hrk_G b vb hvb hbr.symm hbm.symm]
          have hadjD : ((picodDigraph D).induce (G_del : Set (NodeRep D))).Adj
              ⟨va, hva⟩ ⟨vb, hvb⟩ := by
            rw [Digraph.induce_adj, picodDigraph_adj, hbm.symm, har.symm]
            exact hadj
          exact Fin.lt_def.mp (hσ hadjD)
        · rw [hrk_K b hbK]
          exact hrk_lt_card a haG
      · have hside : b.1.msg ∈ sideInfoMessages g r_hat :=
          (hmem_K a.1 haK).1 ▸ hadj
        rcases hb_mem with hbG | hbK
        · rcases hmem_G b.1 hbG with ⟨vb, hvb, _, hbm⟩
          exact absurd hside (hbm ▸ disjoint_left.mp hG_disj_side
            (mem_nodeMessages_iff.mpr ⟨vb, hvb, rfl⟩))
        · have hb_clos : b.1.msg ∈ emulationClosure g D r_hat := hK_clos (hmem_K b.1 hbK).2
          rw [emulationClosure_apply, emulatedDecoded_def, mem_sdiff] at hb_clos
          exact absurd hside hb_clos.2⟩
  have hG_new_acyc : ((picodDigraph Dstar).induce (G_new : Set (NodeRep Dstar))).IsAcyclic :=
    φ.isAcyclic_of_codomain
      (Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ h⟩)
  have hG_new_dla : IsDistinctLabelAcyclic Dstar G_new :=
    isDistinctLabelAcyclic_iff.mpr ⟨hG_new_acyc, hG_new_inj⟩
  have hle := hG_new_dla.card_le_maisSize
  rw [hG_new_card] at hle
  rwa [← maisSize_emulationClosure hD_disj]

/-! ### 2. Impossibility of `maisSize D = s + t - 1` and Theorems 2--3 MAIS lower bounds -/

private theorem not_maisSize_eq_pred_case_last {m s g t : ℕ}
    (hs : 1 ≤ s) (hg_pos : 1 ≤ g)
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D)
    {G : Finset (NodeRep D)} (hG_dla : IsDistinctLabelAcyclic D G)
    (hG_card_eq : G.card = s + t - 1) (hmais : maisSize D = s + t - 1)
    {r_sink : Receiver m s} (A : Finset (Fin m)) (hr_eq : r_sink.groups = A)
    (hr_sink : ∀ i ∈ A, Disjoint (groupMessages m g i) (nodeMessages G))
    (F_set Rest : Finset (Fin m)) (hRest_eq : Rest = Aᶜ \ F_set)
    (c : Fin m → ℕ) (hRest_sum : s * g + ∑ q ∈ Rest, c q = s + t - 1)
    (hc_eq : ∀ q : Fin m, c q = (groupMessages m g q ∩ nodeMessages G).card)
    (p₁ : Fin m) (hp₁_Rest : p₁ ∈ Rest) (hp₁_lt : c p₁ < g) (hp₁_notA : p₁ ∉ A)
    (a : Fin s → Fin m)
    (rowRcvr : Fin (s + 1) → Receiver m s)
    (hrow_last : rowRcvr (Fin.last s) = r_sink)
    (hrow_cast : ∀ i₀ : Fin s, (rowRcvr (Fin.castSucc i₀)).groups = insert p₁ (A.erase (a i₀)))
    (P : Finset (Fin (s + 1))) (hP_le : P.card ≤ s + 1) (hlast : Fin.last s ∈ P)
    (P_idx : Finset (Fin s)) (hP_idx : ∀ i₀ : Fin s, i₀ ∈ P_idx ↔ Fin.castSucc i₀ ∈ P)
    (P_A : Finset (Fin m)) (hP_A_eq_img : P_A = P_idx.image a) (hP_A_sub : P_A ⊆ A)
    (hP_A_card : P_A.card = P.card - 1)
    (rStar : Receiver m s)
    (hP_emul : ∀ i ∈ P, sideInfoMessages g rStar ⊆ emulatedKnown g D (rowRcvr i))
    (hED_F_le : ∑ q ∈ F_set, (groupMessages m g q ∩ emulatedDecoded g D rStar).card ≤
      (s + 1 - P.card) * (g - 1))
    (hED_AP_zero : ∀ q ∈ A \ P_A, (groupMessages m g q ∩ emulatedDecoded g D rStar).card = 0)
    (hpart_univ : (univ : Finset (Fin m)) = (A \ P_A) ∪ P_A ∪ F_set ∪ Rest)
    (hdisj_AF_Rest : Disjoint ((A \ P_A) ∪ P_A ∪ F_set) Rest)
    (hdisj_A_F : Disjoint ((A \ P_A) ∪ P_A) F_set)
    (hdisj_AP_PA : Disjoint (A \ P_A) P_A) : False := by
  classical
  have hDs := isDecodingChoice_iff.mp hD
  let ED := emulatedDecoded g D rStar
  change ∑ q ∈ F_set, (groupMessages m g q ∩ ED).card ≤ (s + 1 - P.card) * (g - 1) at hED_F_le
  change ∀ q ∈ A \ P_A, (groupMessages m g q ∩ ED).card = 0 at hED_AP_zero
  have ht_le_ED : t ≤ ED.card := by
    rw [← (hDs rStar).2]
    exact card_le_card (subset_emulatedDecoded (hDs rStar).1)
  let W_set : Finset (Fin (m * g)) := P_A.biUnion (groupMessages m g) ∩ ED
  have hW_sum : ∑ q ∈ P_A, (groupMessages m g q ∩ ED).card = W_set.card :=
    sum_card_groupMessages_inter P_A ED
  let Rest_out : Finset (Fin (m * g)) := (Rest.biUnion (groupMessages m g)) \ nodeMessages G
  let X_set : Finset (Fin (m * g)) := Rest_out ∩ ED
  have hRest_sum_ED : ∑ q ∈ Rest, (groupMessages m g q ∩ ED).card ≤
      (∑ q ∈ Rest, c q) + X_set.card := by
    have hstep : ∀ q ∈ Rest, (groupMessages m g q ∩ ED).card ≤
        c q + ((groupMessages m g q \ nodeMessages G) ∩ ED).card := fun q _ ↦ by
      rw [hc_eq q]
      have hsub : groupMessages m g q ∩ ED ⊆
          (groupMessages m g q ∩ nodeMessages G) ∪
            ((groupMessages m g q \ nodeMessages G) ∩ ED) := by
        intro k hk
        rcases mem_inter.mp hk with ⟨hkq, hkED⟩
        by_cases hkG : k ∈ nodeMessages G
        · exact mem_union_left _ (mem_inter.mpr ⟨hkq, hkG⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hkq, hkG⟩, hkED⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    calc ∑ q ∈ Rest, (groupMessages m g q ∩ ED).card
        ≤ ∑ q ∈ Rest, (c q + ((groupMessages m g q \ nodeMessages G) ∩ ED).card) :=
          sum_le_sum hstep
      _ = (∑ q ∈ Rest, c q) + ∑ q ∈ Rest, ((groupMessages m g q \ nodeMessages G) ∩ ED).card :=
          sum_add_distrib
      _ = (∑ q ∈ Rest, c q) + X_set.card := by
          congr 1
          have heq : X_set = Rest.biUnion fun q ↦ (groupMessages m g q \ nodeMessages G) ∩ ED := by
            ext k
            simp only [X_set, Rest_out, mem_inter, mem_sdiff, mem_biUnion]
            exact ⟨fun ⟨⟨⟨q, hqR, hkq⟩, hkG⟩, hkED⟩ ↦ ⟨q, hqR, ⟨hkq, hkG⟩, hkED⟩,
              fun ⟨q, hqR, ⟨hkq, hkG⟩, hkED⟩ ↦ ⟨⟨⟨q, hqR, hkq⟩, hkG⟩, hkED⟩⟩
          rw [heq, card_biUnion]
          intro q₁ _ q₂ _ hne
          exact (disjoint_groupMessages hne).mono
            (inter_subset_left.trans sdiff_subset) (inter_subset_left.trans sdiff_subset)
  have hED_total : ED.card = ∑ q : Fin m, (groupMessages m g q ∩ ED).card := by
    have heq := sum_compl_card_groupMessages_inter (A := (∅ : Finset (Fin m)))
      (M := ED) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    simpa using heq.symm
  have hED_split : ED.card =
      ∑ q ∈ F_set, (groupMessages m g q ∩ ED).card + W_set.card +
        ∑ q ∈ Rest, (groupMessages m g q ∩ ED).card := by
    rw [hED_total, hpart_univ, sum_union hdisj_AF_Rest, sum_union hdisj_A_F,
      sum_union hdisj_AP_PA, sum_eq_zero hED_AP_zero, zero_add, hW_sum]
    ring
  have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr ⟨Fin.last s, hlast⟩
  have hWX_pos : 1 + (P.card - 1) * (g - 1) ≤ X_set.card + W_set.card := by
    have hid : (s + 1 - P.card) * (g - 1) + (P.card - 1) * (g - 1) = s * (g - 1) := by
      rw [← add_mul]
      congr 1
      omega
    have hsg : s * (g - 1) + s = s * g := by
      calc s * (g - 1) + s = s * ((g - 1) + 1) := by ring
        _ = s * g := by rw [Nat.sub_add_cancel hg_pos]
    omega
  by_cases hX_ne : X_set.Nonempty
  · obtain ⟨j_hat, hj_hat⟩ := hX_ne
    have hj_Rest_out : j_hat ∈ Rest_out := (mem_inter.mp hj_hat).1
    have hj_ED : j_hat ∈ ED := (mem_inter.mp hj_hat).2
    have hj_notG : j_hat ∉ nodeMessages G := (mem_sdiff.mp hj_Rest_out).2
    have hj_grp_Rest : msgGroup j_hat ∈ Rest := by
      rcases mem_biUnion.mp (mem_sdiff.mp hj_Rest_out).1 with ⟨q, hqR, hkq⟩
      rwa [mem_groupMessages_iff.mp hkq]
    have hj_notA : msgGroup j_hat ∉ A := by
      rw [hRest_eq] at hj_grp_Rest
      exact mem_compl.mp (mem_sdiff.mp hj_grp_Rest).1
    have hj_notSide_sink : j_hat ∉ sideInfoMessages g r_sink := by
      rw [mem_sideInfoMessages_iff, hr_eq]
      exact hj_notA
    have hP_last := hP_emul (Fin.last s) hlast
    rw [hrow_last] at hP_last
    have hj_clos : j_hat ∈ emulationClosure g D r_sink := by
      rw [emulationClosure_apply]
      exact (emulatedDecoded_subset_of_sideInfo_subset hP_last).2
        (mem_sdiff.mpr ⟨hj_ED, hj_notSide_sink⟩)
    have hK_disj_G : Disjoint ({j_hat} : Finset (Fin (m * g))) (nodeMessages G) :=
      disjoint_singleton_left.mpr hj_notG
    have hG_disj_side : Disjoint (nodeMessages G) (sideInfoMessages g r_sink) := by
      rw [disjoint_left]
      intro j hjG hjside
      rw [mem_sideInfoMessages_iff, hr_eq] at hjside
      exact disjoint_left.mp (hr_sink (msgGroup j) hjside) (mem_groupMessages_iff.mpr rfl) hjG
    have hle := card_add_le_maisSize_of_sinks (fun x ↦ (hDs x).1) hG_dla
      (singleton_subset_iff.mpr hj_clos) hK_disj_G hG_disj_side
    rw [card_singleton, hG_card_eq, hmais] at hle
    omega
  · rw [not_nonempty_iff_eq_empty] at hX_ne
    have hX_zero : X_set.card = 0 := by rw [hX_ne, card_empty]
    have hPA_ne : P_A.Nonempty := by
      by_contra hPA_e
      rw [not_nonempty_iff_eq_empty] at hPA_e
      have hW_zero : W_set.card = 0 := by simp [W_set, hPA_e]
      omega
    have hW_sum_PA : ∑ q ∈ P_A, (groupMessages m g q ∩ ED).card = W_set.card :=
      sum_card_groupMessages_inter P_A ED
    obtain ⟨q_star, hq_star_mem, hq_star_le⟩ :=
      exists_mul_le_of_sum_le hPA_ne (fun q ↦ (groupMessages m g q ∩ ED).card)
        (le_of_eq hW_sum_PA.symm)
    have hfull_q : g ≤ (groupMessages m g q_star ∩ ED).card := by
      rw [hP_A_card] at hq_star_le
      have hP_A_pos : 1 ≤ P.card - 1 := by
        rw [← hP_A_card]
        exact Finset.card_pos.mpr hPA_ne
      by_contra hnot
      have hle' : (groupMessages m g q_star ∩ ED).card ≤ g - 1 := by omega
      have hmul_le := Nat.mul_le_mul_left (P.card - 1) hle'
      omega
    have hsub_q : groupMessages m g q_star ⊆ ED := by
      have heq : groupMessages m g q_star ∩ ED = groupMessages m g q_star :=
        eq_of_subset_of_card_le inter_subset_left (by rw [card_groupMessages]; exact hfull_q)
      rw [← heq]
      exact inter_subset_right
    have hq_star_A : q_star ∈ A := hP_A_sub hq_star_mem
    rw [hP_A_eq_img] at hq_star_mem
    rcases mem_image.mp hq_star_mem with ⟨i₀, hi₀_idx, hq_eq⟩
    have hi₀_P : Fin.castSucc i₀ ∈ P := (hP_idx i₀).mp hi₀_idx
    let r_hat : Receiver m s := rowRcvr (Fin.castSucc i₀)
    have hq_not_rhat : q_star ∉ r_hat.groups := by
      rw [hrow_cast i₀, mem_insert, mem_erase, not_or, not_and]
      refine ⟨?_, fun h _ ↦ h hq_eq.symm⟩
      intro heq
      exact hp₁_notA (heq ▸ hq_star_A)
    have hK_clos : groupMessages m g q_star ⊆ emulationClosure g D r_hat := fun k hk ↦ by
      rw [emulationClosure_apply]
      have hnotSide : k ∉ sideInfoMessages g r_hat := by
        rw [mem_sideInfoMessages_iff, mem_groupMessages_iff.mp hk]
        exact hq_not_rhat
      exact (emulatedDecoded_subset_of_sideInfo_subset
        (hP_emul (Fin.castSucc i₀) hi₀_P)).2 (mem_sdiff.mpr ⟨hsub_q hk, hnotSide⟩)
    let G_del : Finset (NodeRep D) := G.filter fun v ↦ msgGroup v.msg ≠ p₁
    have hG_del_card : G_del.card = s + t - 1 - c p₁ := by
      have hsplit : G_del ∪ G.filter (fun v ↦ msgGroup v.msg = p₁) = G := by
        ext v
        simp only [G_del, mem_union, mem_filter]
        tauto
      have hdisj : Disjoint G_del (G.filter fun v ↦ msgGroup v.msg = p₁) :=
        disjoint_left.mpr fun v hv1 hv2 ↦ (mem_filter.mp hv1).2 (mem_filter.mp hv2).2
      have hsum : G_del.card + (G.filter fun v ↦ msgGroup v.msg = p₁).card = G.card := by
        rw [← card_union_of_disjoint hdisj, hsplit]
      rw [card_filter_msgGroup_eq hG_dla p₁, ← hc_eq p₁, hG_card_eq] at hsum
      omega
    have hc_p1_le : c p₁ ≤ s + t - 1 := by
      have h1 := single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) hp₁_Rest
      omega
    have hK_disj_G : Disjoint (groupMessages m g q_star) (nodeMessages G_del) := by
      rw [disjoint_left]
      intro k hk hkG
      rcases mem_nodeMessages_iff.mp hkG with ⟨v, hvG, rfl⟩
      exact disjoint_left.mp (hr_sink q_star hq_star_A) hk
        (mem_nodeMessages_iff.mpr ⟨v, (mem_filter.mp hvG).1, rfl⟩)
    have hG_disj_side : Disjoint (nodeMessages G_del) (sideInfoMessages g r_hat) := by
      rw [disjoint_left]
      intro k hkG hkside
      rcases mem_nodeMessages_iff.mp hkG with ⟨v, hvG, rfl⟩
      have hv_mem := (mem_filter.mp hvG).1
      have hv_nep1 : msgGroup v.msg ≠ p₁ := (mem_filter.mp hvG).2
      rw [mem_sideInfoMessages_iff, hrow_cast i₀, mem_insert, mem_erase] at hkside
      rcases hkside with hp1 | ⟨_, hA⟩
      · exact hv_nep1 hp1
      · exact disjoint_left.mp (hr_sink (msgGroup v.msg) hA) (mem_groupMessages_iff.mpr rfl)
          (mem_nodeMessages_iff.mpr ⟨v, hv_mem, rfl⟩)
    have hle := card_add_le_maisSize_of_sinks (fun x ↦ (hDs x).1)
      (hG_dla.subset (filter_subset _ _)) hK_clos hK_disj_G hG_disj_side
    rw [hG_del_card, card_groupMessages, hmais] at hle
    omega

private theorem not_maisSize_eq_pred_case_notLast {m s g t : ℕ}
    (_hs : 1 ≤ s) (hg_pos : 1 ≤ g)
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D)
    {G : Finset (NodeRep D)} (hG_dla : IsDistinctLabelAcyclic D G)
    (hG_card_eq : G.card = s + t - 1) (hmais : maisSize D = s + t - 1)
    (A : Finset (Fin m)) (hA_card : A.card = s)
    (hr_sink : ∀ i ∈ A, Disjoint (groupMessages m g i) (nodeMessages G))
    (F_set Rest : Finset (Fin m)) (hRest_eq : Rest = Aᶜ \ F_set)
    (c : Fin m → ℕ) (hRest_sum : s * g + ∑ q ∈ Rest, c q = s + t - 1)
    (hc_eq : ∀ q : Fin m, c q = (groupMessages m g q ∩ nodeMessages G).card)
    (p₁ : Fin m) (hp₁_Rest : p₁ ∈ Rest) (hp₁_lt : c p₁ < g) (hp₁_notA : p₁ ∉ A)
    (a : Fin s → Fin m)
    (rowRcvr : Fin (s + 1) → Receiver m s)
    (hrow_cast : ∀ i₀ : Fin s, (rowRcvr (Fin.castSucc i₀)).groups = insert p₁ (A.erase (a i₀)))
    (P : Finset (Fin (s + 1))) (hP_ne : P.Nonempty)
    (P_idx : Finset (Fin s)) (hP_idx : ∀ i₀ : Fin s, i₀ ∈ P_idx ↔ Fin.castSucc i₀ ∈ P)
    (P_A : Finset (Fin m)) (hP_A_eq_img : P_A = P_idx.image a) (hP_A_sub : P_A ⊆ A)
    (hP_A_card : P_A.card = P.card)
    (rStar : Receiver m s) (hp1_rStar : p₁ ∈ rStar.groups)
    (hP_emul : ∀ i ∈ P, sideInfoMessages g rStar ⊆ emulatedKnown g D (rowRcvr i))
    (hED_F_le : ∑ q ∈ F_set, (groupMessages m g q ∩ emulatedDecoded g D rStar).card ≤
      (s + 1 - P.card) * (g - 1))
    (hED_AP_zero : ∀ q ∈ A \ P_A, (groupMessages m g q ∩ emulatedDecoded g D rStar).card = 0)
    (hpart_univ : (univ : Finset (Fin m)) = (A \ P_A) ∪ P_A ∪ F_set ∪ Rest)
    (hdisj_AF_Rest : Disjoint ((A \ P_A) ∪ P_A ∪ F_set) Rest)
    (hdisj_A_F : Disjoint ((A \ P_A) ∪ P_A) F_set)
    (hdisj_AP_PA : Disjoint (A \ P_A) P_A) : False := by
  classical
  have hDs := isDecodingChoice_iff.mp hD
  let ED := emulatedDecoded g D rStar
  change ∑ q ∈ F_set, (groupMessages m g q ∩ ED).card ≤ (s + 1 - P.card) * (g - 1) at hED_F_le
  change ∀ q ∈ A \ P_A, (groupMessages m g q ∩ ED).card = 0 at hED_AP_zero
  have ht_le_ED : t ≤ ED.card := by
    rw [← (hDs rStar).2]
    exact card_le_card (subset_emulatedDecoded (hDs rStar).1)
  let W_set : Finset (Fin (m * g)) := P_A.biUnion (groupMessages m g) ∩ ED
  have hW_sum : ∑ q ∈ P_A, (groupMessages m g q ∩ ED).card = W_set.card :=
    sum_card_groupMessages_inter P_A ED
  let Rest' : Finset (Fin m) := Rest.erase p₁
  let Rest'_out : Finset (Fin (m * g)) := (Rest'.biUnion (groupMessages m g)) \ nodeMessages G
  let X_set : Finset (Fin (m * g)) := Rest'_out ∩ ED
  have hED_p1_zero : (groupMessages m g p₁ ∩ ED).card = 0 := by
    have hdisj : Disjoint (groupMessages m g p₁) ED := disjoint_left.mpr fun k hk hkED ↦ by
      dsimp only [ED] at hkED
      rw [emulatedDecoded_def, mem_sdiff] at hkED
      exact hkED.2 (mem_sideInfoMessages_iff.mpr ((mem_groupMessages_iff.mp hk).symm ▸ hp1_rStar))
    rw [disjoint_iff_inter_eq_empty.mp hdisj, card_empty]
  have hRest_sum_ED : ∑ q ∈ Rest, (groupMessages m g q ∩ ED).card ≤
      (∑ q ∈ Rest', c q) + X_set.card := by
    have hsplit : ∑ q ∈ Rest, (groupMessages m g q ∩ ED).card =
        (groupMessages m g p₁ ∩ ED).card + ∑ q ∈ Rest', (groupMessages m g q ∩ ED).card :=
      (add_sum_erase _ _ hp₁_Rest).symm
    rw [hsplit, hED_p1_zero, zero_add]
    have hstep : ∀ q ∈ Rest', (groupMessages m g q ∩ ED).card ≤
        c q + ((groupMessages m g q \ nodeMessages G) ∩ ED).card := fun q _ ↦ by
      rw [hc_eq q]
      have hsub : groupMessages m g q ∩ ED ⊆
          (groupMessages m g q ∩ nodeMessages G) ∪
            ((groupMessages m g q \ nodeMessages G) ∩ ED) := by
        intro k hk
        rcases mem_inter.mp hk with ⟨hkq, hkED⟩
        by_cases hkG : k ∈ nodeMessages G
        · exact mem_union_left _ (mem_inter.mpr ⟨hkq, hkG⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hkq, hkG⟩, hkED⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    calc ∑ q ∈ Rest', (groupMessages m g q ∩ ED).card
        ≤ ∑ q ∈ Rest', (c q + ((groupMessages m g q \ nodeMessages G) ∩ ED).card) :=
          sum_le_sum hstep
      _ = (∑ q ∈ Rest', c q) +
            ∑ q ∈ Rest', ((groupMessages m g q \ nodeMessages G) ∩ ED).card := sum_add_distrib
      _ = (∑ q ∈ Rest', c q) + X_set.card := by
          congr 1
          have heq : X_set = Rest'.biUnion fun q ↦ (groupMessages m g q \ nodeMessages G) ∩ ED := by
            ext k
            simp only [X_set, Rest'_out, mem_inter, mem_sdiff, mem_biUnion]
            exact ⟨fun ⟨⟨⟨q, hqR, hkq⟩, hkG⟩, hkED⟩ ↦ ⟨q, hqR, ⟨hkq, hkG⟩, hkED⟩,
              fun ⟨q, hqR, ⟨hkq, hkG⟩, hkED⟩ ↦ ⟨⟨⟨q, hqR, hkq⟩, hkG⟩, hkED⟩⟩
          rw [heq, card_biUnion]
          intro q₁ _ q₂ _ hne
          exact (disjoint_groupMessages hne).mono
            (inter_subset_left.trans sdiff_subset) (inter_subset_left.trans sdiff_subset)
  have hRest'_sum : s * g + c p₁ + ∑ q ∈ Rest', c q = s + t - 1 := by
    have hsplit : c p₁ + ∑ q ∈ Rest', c q = ∑ q ∈ Rest, c q := add_sum_erase _ c hp₁_Rest
    omega
  have hED_split : ED.card =
      ∑ q ∈ F_set, (groupMessages m g q ∩ ED).card + W_set.card +
        ∑ q ∈ Rest, (groupMessages m g q ∩ ED).card := by
    rw [show ED.card = ∑ q : Fin m, (groupMessages m g q ∩ ED).card from by
      have heq := sum_compl_card_groupMessages_inter (A := (∅ : Finset (Fin m)))
        (M := ED) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
      simpa using heq.symm]
    rw [hpart_univ, sum_union hdisj_AF_Rest, sum_union hdisj_A_F,
      sum_union hdisj_AP_PA, sum_eq_zero hED_AP_zero, zero_add, hW_sum]
    ring
  have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr hP_ne
  have hPA_ne : P_A.Nonempty := Finset.card_pos.mp (by omega)
  have hW_sum_PA : ∑ q ∈ P_A, (groupMessages m g q ∩ ED).card = W_set.card :=
    sum_card_groupMessages_inter P_A ED
  obtain ⟨q_star, hq_star_mem, hq_star_le⟩ :=
    exists_mul_le_of_sum_le hPA_ne (fun q ↦ (groupMessages m g q ∩ ED).card)
      (le_of_eq hW_sum_PA.symm)
  let Z_set : Finset (Fin (m * g)) := groupMessages m g q_star ∩ ED
  have hZ_bound : c p₁ + 1 ≤ Z_set.card + X_set.card := by
    have hP_le : P.card ≤ s := by rw [← hP_A_card, ← hA_card]; exact card_le_card hP_A_sub
    have hW_le' : W_set.card ≤ P.card * Z_set.card := hP_A_card ▸ hq_star_le
    have h1 : (s + 1 - P.card) * (g - 1) + P.card * (g - 1) = (s + 1) * (g - 1) := by
      rw [← add_mul]
      congr 1
      omega
    have hsum_ineq : t + s * g + c p₁ + P.card * (g - 1) ≤
        (s + 1) * (g - 1) + (s + t - 1) + X_set.card + P.card * Z_set.card := by
      omega
    let u : ℕ := P.card - 1
    let v : ℕ := g - (c p₁ + 1)
    have hp_eq : P.card = u + 1 := (Nat.sub_add_cancel hP_pos).symm
    have hg_eq : g = v + c p₁ + 1 := by omega
    have hg1_eq : g - 1 = v + c p₁ := by omega
    have hsum_uv : t + s * (v + c p₁ + 1) + c p₁ + (u + 1) * (v + c p₁) ≤
        (s + 1) * (v + c p₁) + (s + t - 1) + X_set.card + (u + 1) * Z_set.card := by
      rw [← hp_eq, ← hg_eq, ← hg1_eq]
      exact hsum_ineq
    have hmul_lt : (u + 1) * c p₁ < (u + 1) * (Z_set.card + X_set.card) := by
      have hst_sub : s + t - 1 + 1 = s + t := by omega
      have hX_mul : X_set.card ≤ (u + 1) * X_set.card :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos u)
      nlinarith
    rw [← hp_eq] at hmul_lt
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hq_star_A : q_star ∈ A := hP_A_sub hq_star_mem
  rw [hP_A_eq_img] at hq_star_mem
  rcases mem_image.mp hq_star_mem with ⟨i₀, hi₀_idx, hq_eq⟩
  have hi₀_P : Fin.castSucc i₀ ∈ P := (hP_idx i₀).mp hi₀_idx
  let r_hat : Receiver m s := rowRcvr (Fin.castSucc i₀)
  have hq_not_rhat : q_star ∉ r_hat.groups := by
    rw [hrow_cast i₀, mem_insert, mem_erase, not_or, not_and]
    refine ⟨?_, fun h _ ↦ h hq_eq.symm⟩
    intro heq
    exact hp₁_notA (heq ▸ hq_star_A)
  have hdisj_ZX : Disjoint Z_set X_set := by
    rw [disjoint_left]
    intro k hkZ hkX
    have hkq : msgGroup k = q_star := mem_groupMessages_iff.mp (mem_inter.mp hkZ).1
    rcases mem_biUnion.mp (mem_sdiff.mp (mem_inter.mp hkX).1).1 with ⟨q', hq'R, hkq'⟩
    have hq'A : q' ∈ A := by
      rw [← mem_groupMessages_iff.mp hkq', hkq]
      exact hq_star_A
    have hq'Ac : q' ∈ Aᶜ := by
      have hq'R' : q' ∈ Rest := erase_subset _ _ hq'R
      rw [hRest_eq] at hq'R'
      exact (mem_sdiff.mp hq'R').1
    exact mem_compl.mp hq'Ac hq'A
  let K := Z_set ∪ X_set
  have hK_card : c p₁ + 1 ≤ K.card := by
    rw [card_union_of_disjoint hdisj_ZX]
    exact hZ_bound
  have hK_clos : K ⊆ emulationClosure g D r_hat := fun k hk ↦ by
    rw [emulationClosure_apply]
    have hkED : k ∈ ED := by
      rcases mem_union.mp hk with hkZ | hkX
      · exact (mem_inter.mp hkZ).2
      · exact (mem_inter.mp hkX).2
    have hnotSide : k ∉ sideInfoMessages g r_hat := by
      rw [mem_sideInfoMessages_iff]
      rcases mem_union.mp hk with hkZ | hkX
      · rw [mem_groupMessages_iff.mp (mem_inter.mp hkZ).1]
        exact hq_not_rhat
      · rcases mem_biUnion.mp (mem_sdiff.mp (mem_inter.mp hkX).1).1 with ⟨q', hq'R, hkq'⟩
        rw [mem_groupMessages_iff.mp hkq', hrow_cast i₀, mem_insert, mem_erase, not_or, not_and]
        refine ⟨ne_of_mem_erase hq'R, fun _ hA ↦ ?_⟩
        have hq'R' : q' ∈ Rest := erase_subset _ _ hq'R
        rw [hRest_eq] at hq'R'
        exact mem_compl.mp (mem_sdiff.mp hq'R').1 hA
    exact (emulatedDecoded_subset_of_sideInfo_subset
      (hP_emul (Fin.castSucc i₀) hi₀_P)).2 (mem_sdiff.mpr ⟨hkED, hnotSide⟩)
  let G_del : Finset (NodeRep D) := G.filter fun v ↦ msgGroup v.msg ≠ p₁
  have hG_del_card : G_del.card = s + t - 1 - c p₁ := by
    have hsplit : G_del ∪ G.filter (fun v ↦ msgGroup v.msg = p₁) = G := by
      ext v
      simp only [G_del, mem_union, mem_filter]
      tauto
    have hdisj : Disjoint G_del (G.filter fun v ↦ msgGroup v.msg = p₁) :=
      disjoint_left.mpr fun v hv1 hv2 ↦ (mem_filter.mp hv1).2 (mem_filter.mp hv2).2
    have hsum : G_del.card + (G.filter fun v ↦ msgGroup v.msg = p₁).card = G.card := by
      rw [← card_union_of_disjoint hdisj, hsplit]
    rw [card_filter_msgGroup_eq hG_dla p₁, ← hc_eq p₁, hG_card_eq] at hsum
    omega
  have hc_p1_le : c p₁ ≤ s + t - 1 := by
    have h1 := single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) hp₁_Rest
    omega
  have hK_disj_G : Disjoint K (nodeMessages G_del) := by
    rw [disjoint_left]
    intro k hk hkG
    rcases mem_nodeMessages_iff.mp hkG with ⟨v, hvG, rfl⟩
    have hv_mem := (mem_filter.mp hvG).1
    rcases mem_union.mp hk with hkZ | hkX
    · exact disjoint_left.mp (hr_sink q_star hq_star_A)
        (mem_inter.mp hkZ).1 (mem_nodeMessages_iff.mpr ⟨v, hv_mem, rfl⟩)
    · exact (mem_sdiff.mp (mem_inter.mp hkX).1).2 (mem_nodeMessages_iff.mpr ⟨v, hv_mem, rfl⟩)
  have hG_disj_side : Disjoint (nodeMessages G_del) (sideInfoMessages g r_hat) := by
    rw [disjoint_left]
    intro k hkG hkside
    rcases mem_nodeMessages_iff.mp hkG with ⟨v, hvG, rfl⟩
    have hv_mem := (mem_filter.mp hvG).1
    have hv_nep1 : msgGroup v.msg ≠ p₁ := (mem_filter.mp hvG).2
    rw [mem_sideInfoMessages_iff, hrow_cast i₀, mem_insert, mem_erase] at hkside
    rcases hkside with hp1 | ⟨_, hA⟩
    · exact hv_nep1 hp1
    · exact disjoint_left.mp (hr_sink (msgGroup v.msg) hA) (mem_groupMessages_iff.mpr rfl)
        (mem_nodeMessages_iff.mpr ⟨v, hv_mem, rfl⟩)
  have hle := card_add_le_maisSize_of_sinks (fun x ↦ (hDs x).1)
    (hG_dla.subset (filter_subset _ _)) hK_clos hK_disj_G hG_disj_side
  rw [hG_del_card, hmais] at hle
  omega

private theorem not_maisSize_eq_pred_aux
    (hMat : ∀ {s : ℕ} (B : Fin (s + 1) → Fin s → Bool),
      ∃ P : Finset (Fin (s + 1)), P.Nonempty ∧
        (Finset.univ.filter fun j : Fin s ↦ ∀ i ∈ P, B i j = true).card = P.card - 1)
    {m s g t : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m)
    (ht_gt : (g - 1) * (m - s) < t) (hst_le : s + t ≤ g * (m - s))
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D)
    (hmais : maisSize D = s + t - 1) : False := by
  classical
  have ht_pos : 1 ≤ t := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) ht_gt)
  have hg_pos : 1 ≤ g := by
    by_contra hg0
    have h0 : g = 0 := by omega
    rw [h0, zero_mul] at hst_le
    omega
  have hs_lt_sub : s < m - s := by
    have hsplit : g * (m - s) = (m - s) + (g - 1) * (m - s) := by
      calc g * (m - s) = (1 + (g - 1)) * (m - s) := by rw [Nat.add_sub_cancel' hg_pos]
        _ = (m - s) + (g - 1) * (m - s) := by rw [add_mul, one_mul]
    omega
  obtain ⟨G, hG⟩ := exists_isMAIS D
  rcases isMAIS_iff.mp hG with ⟨hG_dla, hG_card⟩
  have hG_card_eq : G.card = s + t - 1 := hG_card.trans hmais
  have hN_card_eq : (nodeMessages G).card = s + t - 1 :=
    hG_dla.card_nodeMessages.trans hG_card_eq
  obtain ⟨r_sink, hr_sink⟩ := exists_receiver_forall_disjoint_of_isMAIS ht_pos hsm hD hG
  let A : Finset (Fin m) := r_sink.groups
  have hA_card : A.card = s := r_sink.card_groups
  let c : Fin m → ℕ := fun q ↦ (groupMessages m g q ∩ nodeMessages G).card
  have hc_le : ∀ q : Fin m, c q ≤ g := fun q ↦
    (card_le_card inter_subset_left).trans_eq (card_groupMessages m g q)
  have hsum_Ac : ∑ q ∈ Aᶜ, c q = s + t - 1 :=
    (sum_compl_card_groupMessages_inter hr_sink).trans hN_card_eq
  let Full : Finset (Fin m) := Aᶜ.filter fun q ↦ c q = g
  have hs_le_Full : s ≤ Full.card := by
    have hsplit : ∑ q ∈ Aᶜ, c q = ∑ q ∈ Full, c q + ∑ q ∈ Aᶜ \ Full, c q := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (filter_subset _ _)]
    have hFull_sum : ∑ q ∈ Full, c q = Full.card * g := by
      rw [sum_congr rfl fun q hq ↦ (mem_filter.mp hq).2, sum_const, smul_eq_mul]
    have hNotFull_sum : ∑ q ∈ Aᶜ \ Full, c q ≤ (Aᶜ \ Full).card * (g - 1) := by
      refine (sum_le_sum fun q hq ↦ ?_).trans (by rw [sum_const, smul_eq_mul])
      have hq' := mem_sdiff.mp hq
      have hcne : c q ≠ g := fun h ↦ hq'.2 (mem_filter.mpr ⟨hq'.1, h⟩)
      have hcle := hc_le q
      omega
    have hAc_card : Aᶜ.card = m - s := by rw [Finset.card_compl, Fintype.card_fin, hA_card]
    have hFull_le : Full.card ≤ m - s := hAc_card ▸ card_le_card (filter_subset _ _)
    have hDiff_card : (Aᶜ \ Full).card = (m - s) - Full.card := by
      rw [card_sdiff_of_subset (filter_subset _ _), hAc_card]
    have hid : Full.card * g + ((m - s) - Full.card) * (g - 1) =
        (g - 1) * (m - s) + Full.card := by
      have h1 : Full.card * g = Full.card * (g - 1) + Full.card := by
        calc Full.card * g = Full.card * ((g - 1) + 1) := by rw [Nat.sub_add_cancel hg_pos]
          _ = Full.card * (g - 1) + Full.card := by ring
      have h2 : Full.card * (g - 1) + ((m - s) - Full.card) * (g - 1) =
          (m - s) * (g - 1) := by
        rw [← add_mul, Nat.add_sub_cancel' hFull_le]
      nlinarith
    have hsum_le : ∑ q ∈ Aᶜ, c q ≤ (g - 1) * (m - s) + Full.card := by
      calc ∑ q ∈ Aᶜ, c q = Full.card * g + ∑ q ∈ Aᶜ \ Full, c q := by rw [hsplit, hFull_sum]
        _ ≤ Full.card * g + ((m - s) - Full.card) * (g - 1) := by
            rw [← hDiff_card]; exact Nat.add_le_add_left hNotFull_sum _
        _ = (g - 1) * (m - s) + Full.card := hid
    omega
  obtain ⟨F_set, hF_sub_Full, hF_card⟩ := exists_subset_card_eq hs_le_Full
  have hF_sub_Ac : F_set ⊆ Aᶜ := hF_sub_Full.trans (filter_subset _ _)
  have hc_F : ∀ q ∈ F_set, c q = g := fun q hq ↦ (mem_filter.mp (hF_sub_Full hq)).2
  let Rest : Finset (Fin m) := Aᶜ \ F_set
  have hRest_sum : s * g + ∑ q ∈ Rest, c q = s + t - 1 := by
    have hsplit : ∑ q ∈ Aᶜ, c q = ∑ q ∈ F_set, c q + ∑ q ∈ Rest, c q := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hF_sub_Ac]
    have hF_sum : ∑ q ∈ F_set, c q = s * g := by
      rw [sum_congr rfl hc_F, sum_const, smul_eq_mul, hF_card]
    omega
  have hex_p1 : ∃ p₁ ∈ Rest, c p₁ < g := by
    by_contra hall
    push Not at hall
    have hc_Rest : ∀ q ∈ Rest, c q = g := fun q hq ↦ le_antisymm (hc_le q) (hall q hq)
    have hRest_card : Rest.card = m - s - s := by
      rw [card_sdiff_of_subset hF_sub_Ac, Finset.card_compl, Fintype.card_fin, hA_card, hF_card]
    have hRest_sum_eq : ∑ q ∈ Rest, c q = (m - s - s) * g := by
      rw [sum_congr rfl hc_Rest, sum_const, smul_eq_mul, hRest_card]
    have hmul : s * g + (m - s - s) * g = g * (m - s) := by
      rw [← add_mul, Nat.add_sub_cancel' hs_lt_sub.le, mul_comm]
    omega
  obtain ⟨p₁, hp₁_Rest, hp₁_lt⟩ := hex_p1
  have hp₁_notA : p₁ ∉ A := mem_compl.mp (mem_sdiff.mp hp₁_Rest).1
  have hp₁_notF : p₁ ∉ F_set := (mem_sdiff.mp hp₁_Rest).2
  let aOf : Fin s ≃ A := (Finset.equivFinOfCardEq hA_card).symm
  let fOf : Fin s ≃ F_set := (Finset.equivFinOfCardEq hF_card).symm
  let a : Fin s → Fin m := fun i ↦ (aOf i).1
  let f : Fin s → Fin m := fun j ↦ (fOf j).1
  have ha_inj : Injective a := Subtype.coe_injective.comp aOf.injective
  have hf_inj : Injective f := Subtype.coe_injective.comp fOf.injective
  have ha_mem : ∀ i : Fin s, a i ∈ A := fun i ↦ (aOf i).2
  have hf_mem : ∀ j : Fin s, f j ∈ F_set := fun j ↦ (fOf j).2
  let rowGroups : Fin (s + 1) → Finset (Fin m) :=
    Fin.lastCases A fun i₀ ↦ insert p₁ (A.erase (a i₀))
  have hrow_card : ∀ i : Fin (s + 1), (rowGroups i).card = s := fun i ↦ by
    refine Fin.lastCases ?_ ?_ i
    · simpa [rowGroups] using hA_card
    · intro i₀
      have hp₁_not_er : p₁ ∉ A.erase (a i₀) := fun h ↦ hp₁_notA (erase_subset _ _ h)
      simp only [rowGroups, Fin.lastCases_castSucc]
      rw [card_insert_of_notMem hp₁_not_er, card_erase_of_mem (ha_mem i₀), hA_card]
      omega
  let rowRcvr : Fin (s + 1) → Receiver m s := fun i ↦ ⟨rowGroups i, hrow_card i⟩
  let B : Fin (s + 1) → Fin s → Bool := fun i j ↦
    decide (groupMessages m g (f j) ⊆ emulatedKnown g D (rowRcvr i))
  obtain ⟨P, hP_ne, hJ_card⟩ := hMat B
  let J : Finset (Fin s) := Finset.univ.filter fun j : Fin s ↦ ∀ i ∈ P, B i j = true
  have hJ_card_eq : J.card = P.card - 1 := hJ_card
  let P_idx : Finset (Fin s) := Finset.univ.filter fun i₀ : Fin s ↦ Fin.castSucc i₀ ∈ P
  have hP_idx : ∀ i₀ : Fin s, i₀ ∈ P_idx ↔ Fin.castSucc i₀ ∈ P := by
    intro i₀; simp [P_idx]
  let P_A : Finset (Fin m) := P_idx.image a
  have hP_A_sub : P_A ⊆ A := fun q hq ↦ by
    rcases mem_image.mp hq with ⟨i₀, _, rfl⟩
    exact ha_mem i₀
  have hP_A_card : P_A.card = P_idx.card := card_image_of_injOn (fun _ _ _ _ h ↦ ha_inj h)
  let JF : Finset (Fin m) := J.image f
  have hJF_sub : JF ⊆ F_set := fun q hq ↦ by
    rcases mem_image.mp hq with ⟨j, _, rfl⟩
    exact hf_mem j
  have hJF_card : JF.card = J.card := card_image_of_injOn (fun _ _ _ _ h ↦ hf_inj h)
  have hdisj_AJF : Disjoint (A \ P_A) JF := disjoint_left.mpr fun q hq1 hq2 ↦
    mem_compl.mp (hF_sub_Ac (hJF_sub hq2)) (sdiff_subset hq1)
  have hP_decomp : P.filter (fun i ↦ i ≠ Fin.last s) = P_idx.image Fin.castSucc := by
    ext i
    simp only [P_idx, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hiP, hne⟩
      refine ⟨⟨i.1, ?_⟩, hiP, Fin.ext rfl⟩
      have hi_lt := i.2
      have hne' : i.1 ≠ s := fun h ↦ hne (Fin.ext h)
      omega
    · rintro ⟨i₀, hi₀, rfl⟩
      exact ⟨hi₀, Fin.castSucc_ne_last i₀⟩
  have hP_idx_card_last : Fin.last s ∈ P → P_idx.card = P.card - 1 := fun hlast ↦ by
    have hsplit : insert (Fin.last s) (P.filter fun i ↦ i ≠ Fin.last s) = P := by
      ext i
      simp only [mem_insert, mem_filter]
      exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ hlast) And.left,
        fun hiP ↦ by
          by_cases h : i = Fin.last s
          · exact Or.inl h
          · exact Or.inr ⟨hiP, h⟩⟩
    have hnot : Fin.last s ∉ P.filter (fun i ↦ i ≠ Fin.last s) := by simp
    have hcard_eq : (P.filter fun i ↦ i ≠ Fin.last s).card + 1 = P.card := by
      rw [← card_insert_of_notMem hnot, hsplit]
    rw [hP_decomp, card_image_of_injective _ (Fin.castSucc_injective s)] at hcard_eq
    omega
  have hP_idx_card_notLast : Fin.last s ∉ P → P_idx.card = P.card := fun hnlast ↦ by
    have hfilt : P.filter (fun i ↦ i ≠ Fin.last s) = P :=
      filter_true_of_mem fun i hiP heq ↦ hnlast (heq ▸ hiP)
    rw [hP_decomp] at hfilt
    rw [← hfilt, card_image_of_injective _ (Fin.castSucc_injective s)]
  let rStarGroups : Finset (Fin m) :=
    if Fin.last s ∈ P then (A \ P_A) ∪ JF else insert p₁ ((A \ P_A) ∪ JF)
  have hrStar_card : rStarGroups.card = s := by
    by_cases hlast : Fin.last s ∈ P
    · have hPA_eq : P_A.card = P.card - 1 := hP_A_card.trans (hP_idx_card_last hlast)
      have hPA_le : P.card - 1 ≤ s := by rw [← hPA_eq, ← hA_card]; exact card_le_card hP_A_sub
      simp only [rStarGroups, hlast, ↓reduceIte]
      rw [card_union_of_disjoint hdisj_AJF, card_sdiff_of_subset hP_A_sub, hA_card, hJF_card,
        hJ_card_eq, hPA_eq]
      omega
    · have hPA_eq : P_A.card = P.card := hP_A_card.trans (hP_idx_card_notLast hlast)
      have hPA_le : P.card ≤ s := by rw [← hPA_eq, ← hA_card]; exact card_le_card hP_A_sub
      have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr hP_ne
      have hp₁_notU : p₁ ∉ (A \ P_A) ∪ JF := by
        rw [mem_union, not_or]
        exact ⟨fun h ↦ hp₁_notA (sdiff_subset h), fun h ↦ hp₁_notF (hJF_sub h)⟩
      simp only [rStarGroups, hlast, ↓reduceIte]
      rw [card_insert_of_notMem hp₁_notU, card_union_of_disjoint hdisj_AJF,
        card_sdiff_of_subset hP_A_sub, hA_card, hJF_card, hJ_card_eq, hPA_eq]
      omega
  let rStar : Receiver m s := ⟨rStarGroups, hrStar_card⟩
  have hmem_grp : ∀ (x : Fin (s + 1)) (q : Fin m), q ∈ (rowRcvr x).groups →
      groupMessages m g q ⊆ emulatedKnown g D (rowRcvr x) := fun x q hq _ hx ↦
    sideInfoMessages_subset_emulatedKnown D (rowRcvr x)
      (mem_sideInfoMessages_iff.mpr ((mem_groupMessages_iff.mp hx).symm ▸ hq))
  have hP_emul : ∀ i ∈ P, sideInfoMessages g rStar ⊆ emulatedKnown g D (rowRcvr i) := by
    intro i hiP k hk
    rw [mem_sideInfoMessages_iff] at hk
    have hq_rStar : msgGroup k ∈ rStarGroups := hk
    have hmem_k : k ∈ groupMessages m g (msgGroup k) := mem_groupMessages_iff.mpr rfl
    have h_AP_or_JF : msgGroup k ∈ (A \ P_A) ∪ JF → k ∈ emulatedKnown g D (rowRcvr i) := by
      intro hmem
      rcases mem_union.mp hmem with hAP | hJF
      · rcases mem_sdiff.mp hAP with ⟨hqA, hqPA⟩
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
        · have hne : msgGroup k ≠ a i₀ := fun heq ↦
            hqPA (mem_image.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ _, hiP⟩, heq.symm⟩)
          have hq_row : msgGroup k ∈ (rowRcvr (Fin.castSucc i₀)).groups := by
            simp only [rowRcvr, rowGroups, Fin.lastCases_castSucc]
            exact mem_insert_of_mem (mem_erase.mpr ⟨hne, hqA⟩)
          exact hmem_grp (Fin.castSucc i₀) (msgGroup k) hq_row hmem_k
        · have hq_last : msgGroup k ∈ (rowRcvr (Fin.last s)).groups := by
            simpa [rowRcvr, rowGroups] using hqA
          exact hmem_grp (Fin.last s) (msgGroup k) hq_last hmem_k
      · rcases mem_image.mp hJF with ⟨j, hjJ, hfj⟩
        have hB : B i j = true := (mem_filter.mp hjJ).2 i hiP
        have hsub : groupMessages m g (f j) ⊆ emulatedKnown g D (rowRcvr i) := by
          simpa [B] using hB
        exact hsub (hfj ▸ hmem_k)
    by_cases hlast : Fin.last s ∈ P
    · simp only [rStarGroups, hlast, ↓reduceIte] at hq_rStar
      exact h_AP_or_JF hq_rStar
    · simp only [rStarGroups, hlast, ↓reduceIte, mem_insert] at hq_rStar
      rcases hq_rStar with hp₁_eq | hU
      · have hne : i ≠ Fin.last s := fun h ↦ hlast (h ▸ hiP)
        obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
        have hp₁_row : msgGroup k ∈ (rowRcvr (Fin.castSucc i₀)).groups := by
          simp only [rowRcvr, rowGroups, Fin.lastCases_castSucc]
          exact hp₁_eq ▸ mem_insert_self _ _
        exact hmem_grp (Fin.castSucc i₀) (msgGroup k) hp₁_row hmem_k
      · exact h_AP_or_JF hU
  let ED := emulatedDecoded g D rStar
  have hED_F_j : ∀ j : Fin s, j ∉ J → (groupMessages m g (f j) ∩ ED).card ≤ g - 1 := by
    intro j hjJ
    have hnot_sub : ¬ groupMessages m g (f j) ⊆ ED := fun hsub ↦ by
      apply hjJ
      refine mem_filter.mpr ⟨mem_univ _, fun i hiP ↦ ?_⟩
      simp only [B, decide_eq_true_eq]
      intro k hk
      have hkED : k ∈ ED := hsub hk
      dsimp only [ED] at hkED
      rw [emulatedDecoded_def, mem_sdiff] at hkED
      exact emulatedKnown_subset_of_sideInfo_subset (hP_emul i hiP) hkED.1
    have hlt : (groupMessages m g (f j) ∩ ED).card < (groupMessages m g (f j)).card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨inter_subset_left, fun heq ↦ hnot_sub (heq ▸ inter_subset_right)⟩)
    rw [card_groupMessages] at hlt
    omega
  have hED_F_le : ∑ q ∈ F_set, (groupMessages m g q ∩ ED).card ≤ (s + 1 - P.card) * (g - 1) := by
    have himg : (univ : Finset (Fin s)).image f = F_set := by
      ext q
      simp only [mem_image, mem_univ, true_and, f]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ hf_mem j, fun hq ↦ ⟨fOf.symm ⟨q, hq⟩, by simp⟩⟩
    have hsum_F : ∑ q ∈ F_set, (groupMessages m g q ∩ ED).card =
        ∑ j : Fin s, (groupMessages m g (f j) ∩ ED).card := by
      rw [← himg]
      exact sum_image fun x _ y _ h ↦ hf_inj h
    rw [hsum_F]
    have hsplitJ : ∑ j : Fin s, (groupMessages m g (f j) ∩ ED).card =
        ∑ j ∈ J, (groupMessages m g (f j) ∩ ED).card +
          ∑ j ∈ Jᶜ, (groupMessages m g (f j) ∩ ED).card := by
      rw [← sum_add_sum_compl J]
    have hJ_zero : ∑ j ∈ J, (groupMessages m g (f j) ∩ ED).card = 0 := by
      refine sum_eq_zero fun j hjJ ↦ ?_
      have hfj_rStar : f j ∈ rStarGroups := by
        have hmemJF : f j ∈ JF := mem_image.mpr ⟨j, hjJ, rfl⟩
        by_cases hlast : Fin.last s ∈ P
        · simp only [rStarGroups, hlast, ↓reduceIte]
          exact mem_union_right _ hmemJF
        · simp only [rStarGroups, hlast, ↓reduceIte]
          exact mem_insert_of_mem (mem_union_right _ hmemJF)
      have hdisj : Disjoint (groupMessages m g (f j)) ED := disjoint_left.mpr fun k hk hkED ↦ by
        dsimp only [ED] at hkED
        rw [emulatedDecoded_def, mem_sdiff] at hkED
        exact hkED.2 (mem_sideInfoMessages_iff.mpr ((mem_groupMessages_iff.mp hk).symm ▸ hfj_rStar))
      rw [disjoint_iff_inter_eq_empty.mp hdisj, card_empty]
    have hJc_card : Jᶜ.card = s + 1 - P.card := by
      have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr hP_ne
      have hP_le : P.card ≤ s + 1 := by simpa using card_le_univ P
      rw [Finset.card_compl, Fintype.card_fin, hJ_card_eq]
      omega
    have hJc_le : ∑ j ∈ Jᶜ, (groupMessages m g (f j) ∩ ED).card ≤
        (s + 1 - P.card) * (g - 1) := by
      calc ∑ j ∈ Jᶜ, (groupMessages m g (f j) ∩ ED).card
          ≤ ∑ _ ∈ Jᶜ, (g - 1) := sum_le_sum fun j hj ↦ hED_F_j j (mem_compl.mp hj)
        _ = (s + 1 - P.card) * (g - 1) := by rw [sum_const, smul_eq_mul, hJc_card]
    rw [hsplitJ, hJ_zero, zero_add]
    exact hJc_le
  have hED_AP_zero : ∀ q ∈ A \ P_A, (groupMessages m g q ∩ ED).card = 0 := fun q hq ↦ by
    have hqr : q ∈ rStarGroups := by
      by_cases hlast : Fin.last s ∈ P
      · simp only [rStarGroups, hlast, ↓reduceIte]
        exact mem_union_left _ hq
      · simp only [rStarGroups, hlast, ↓reduceIte]
        exact mem_insert_of_mem (mem_union_left _ hq)
    have hdisj : Disjoint (groupMessages m g q) ED := disjoint_left.mpr fun k hk hkED ↦ by
      dsimp only [ED] at hkED
      rw [emulatedDecoded_def, mem_sdiff] at hkED
      exact hkED.2 (mem_sideInfoMessages_iff.mpr ((mem_groupMessages_iff.mp hk).symm ▸ hqr))
    rw [disjoint_iff_inter_eq_empty.mp hdisj, card_empty]
  have hpart_univ : (univ : Finset (Fin m)) = (A \ P_A) ∪ P_A ∪ F_set ∪ Rest := by
    ext q
    simp only [Rest, mem_univ, mem_union, mem_sdiff, mem_compl, true_iff]
    by_cases hqA : q ∈ A
    · by_cases hqPA : q ∈ P_A
      · exact Or.inl (Or.inl (Or.inr hqPA))
      · exact Or.inl (Or.inl (Or.inl ⟨hqA, hqPA⟩))
    · by_cases hqF : q ∈ F_set
      · exact Or.inl (Or.inr hqF)
      · exact Or.inr ⟨hqA, hqF⟩
  have hdisj_AP_PA : Disjoint (A \ P_A) P_A := disjoint_sdiff_self_left
  have hdisj_A_F : Disjoint ((A \ P_A) ∪ P_A) F_set := by
    rw [sdiff_union_self_eq_union, union_eq_left.mpr hP_A_sub]
    exact disjoint_left.mpr fun q hqA hqF ↦ mem_compl.mp (hF_sub_Ac hqF) hqA
  have hdisj_AF_Rest : Disjoint ((A \ P_A) ∪ P_A ∪ F_set) Rest := by
    rw [sdiff_union_self_eq_union, union_eq_left.mpr hP_A_sub]
    exact disjoint_left.mpr fun q hqAF hqR ↦ by
      rcases mem_sdiff.mp hqR with ⟨hqAc, hqF⟩
      rcases mem_union.mp hqAF with hqA | hqF'
      · exact mem_compl.mp hqAc hqA
      · exact hqF hqF'
  have hP_le : P.card ≤ s + 1 := by simpa using card_le_univ P
  have hrow_last : rowRcvr (Fin.last s) = r_sink := Receiver.ext (by simp [rowRcvr, rowGroups, A])
  have hrow_cast : ∀ i₀ : Fin s,
      (rowRcvr (Fin.castSucc i₀)).groups = insert p₁ (A.erase (a i₀)) := fun i₀ ↦ by
    simp [rowRcvr, rowGroups]
  by_cases hlast : Fin.last s ∈ P
  · exact not_maisSize_eq_pred_case_last hs hg_pos hD hG_dla hG_card_eq hmais A rfl hr_sink
      F_set Rest rfl c hRest_sum (fun _ ↦ rfl) p₁ hp₁_Rest hp₁_lt hp₁_notA a
      rowRcvr hrow_last hrow_cast P hP_le hlast P_idx hP_idx P_A rfl hP_A_sub
      (hP_A_card.trans (hP_idx_card_last hlast)) rStar hP_emul hED_F_le hED_AP_zero hpart_univ
      hdisj_AF_Rest hdisj_A_F hdisj_AP_PA
  · have hp1_rStar : p₁ ∈ rStar.groups := by
      simp only [rStar, rStarGroups, hlast, ↓reduceIte, mem_insert, true_or]
    exact not_maisSize_eq_pred_case_notLast hs hg_pos hD hG_dla hG_card_eq hmais A hA_card hr_sink
      F_set Rest rfl c hRest_sum (fun _ ↦ rfl) p₁ hp₁_Rest hp₁_lt hp₁_notA a rowRcvr hrow_cast
      P hP_ne P_idx hP_idx P_A rfl hP_A_sub (hP_A_card.trans (hP_idx_card_notLast hlast))
      rStar hp1_rStar hP_emul hED_F_le hED_AP_zero hpart_univ hdisj_AF_Rest hdisj_A_F hdisj_AP_PA

/-! ### 3. General MAIS upper bound and Theorem 4 subproblem reduction -/

/-- General upper bound $|\mathrm{MAIS}(G_{\mathcal{D}})| \le g(m - s)$. -/
theorem maisSize_le_mul_sub {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g))) :
    maisSize D ≤ g * (m - s) := by
  obtain ⟨G, hG⟩ := exists_isMAIS D
  rcases isMAIS_iff.mp hG with ⟨hG_dla, hG_card⟩
  rw [← hG_card]
  by_cases hGe : G = ∅
  · simp [hGe]
  · have hG_ne : G.Nonempty := nonempty_iff_ne_empty.mpr hGe
    have _ : Nonempty (G : Set (NodeRep D)) := ⟨⟨hG_ne.choose, hG_ne.choose_spec⟩⟩
    obtain ⟨v, hv_sink⟩ := (isDistinctLabelAcyclic_iff.mp hG_dla).1.exists_isSink
    have hdisj := disjoint_nodeMessages_sideInfoMessages_of_isSink hv_sink
    have hsub : nodeMessages G ⊆ univ \ sideInfoMessages g v.1.rcvr :=
      subset_sdiff.mpr ⟨subset_univ _, hdisj⟩
    have hle := card_le_card hsub
    rw [card_compl_sideInfoMessages g v.1.rcvr, hG_dla.card_nodeMessages] at hle
    exact hle

private theorem maisSize_ge_of_aboveLastCriticalPoint_aux
    (hLast : ∀ {m' s' g' t' : ℕ}, s' ≤ m' → (g' - 1) * (m' - s') < t' →
      s' + t' = g' * (m' - s') → ∀ D' : Receiver m' s' → Finset (Fin (m' * g')),
      IsDecodingChoice m' s' g' t' D' → s' + t' ≤ maisSize D')
    {m s g t : ℕ} (hsm : s ≤ m) (ht_gt : (g - 1) * (m - s) < t) (ht_le : t ≤ g * (m - s))
    (hst_gt : g * (m - s) < s + t) {D : Receiver m s → Finset (Fin (m * g))}
    (hD : IsDecodingChoice m s g t D) :
    g * (m - s) ≤ maisSize D := by
  classical
  have hDs := isDecodingChoice_iff.mp hD
  let α : ℕ := s + t - g * (m - s)
  have hα_pos : 1 ≤ α := by omega
  have hα_le_s : α ≤ s := by omega
  have hα_le_m : α ≤ m := hα_le_s.trans hsm
  let m' : ℕ := m - α
  let s' : ℕ := s - α
  have hsm' : s' ≤ m' := Nat.sub_le_sub_right hsm α
  have hm's' : m' - s' = m - s := by omega
  have ht'_gt : (g - 1) * (m' - s') < t := hm's'.symm ▸ ht_gt
  have hst'_eq : s' + t = g * (m' - s') := by rw [hm's']; omega
  let prefixGroups : Finset (Fin m) := univ.filter fun k : Fin m ↦ k.1 < α
  have hprefix_card : prefixGroups.card = α := by
    have heq : prefixGroups = (univ : Finset (Fin α)).map (Fin.castLEEmb hα_le_m) := by
      ext k
      simp only [prefixGroups, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [heq, card_map, card_fin]
  let shiftGrp : Fin m' ↪ Fin m :=
    ⟨fun i ↦ ⟨α + i.1, by have := i.2; omega⟩, fun a b h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let shiftMsg : Fin (m' * g) ↪ Fin (m * g) :=
    ⟨fun j ↦ ⟨α * g + j.1, by
      have hmul : α * g + m' * g = m * g := by
        rw [← add_mul, show α + m' = m by omega]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 _) hmul.le⟩, fun a b h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hgrp_shift : ∀ j : Fin (m' * g), msgGroup (shiftMsg j) = shiftGrp (msgGroup j) := fun j ↦ by
    have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by
      have hj : j.1 < m' * 0 := h0 ▸ j.2
      omega
    ext
    rw [val_msgGroup]
    change (α * g + j.1) / g = α + (msgGroup j).1
    rw [val_msgGroup, mul_comm α g, Nat.mul_add_div hg_pos]
  let liftR : Receiver m' s' → Receiver m s := fun r' ↦
    ⟨prefixGroups ∪ r'.groups.map shiftGrp, by
      have hdisj : Disjoint prefixGroups (r'.groups.map shiftGrp) := by
        rw [disjoint_left]
        intro k hk1 hk2
        have hlt : k.1 < α := (mem_filter.mp hk1).2
        rcases mem_map.mp hk2 with ⟨i, _, rfl⟩
        change α + i.1 < α at hlt
        omega
      rw [card_union_of_disjoint hdisj, hprefix_card, card_map, r'.card_groups]
      omega⟩
  let D_sub : Receiver m' s' → Finset (Fin (m' * g)) := fun r' ↦
    univ.filter fun j : Fin (m' * g) ↦ shiftMsg j ∈ D (liftR r')
  have hD_sub : IsDecodingChoice m' s' g t D_sub := by
    rw [isDecodingChoice_iff]
    intro r'
    refine ⟨disjoint_left.mpr fun j hjD hjSide ↦ ?_, ?_⟩
    · have hj_D : shiftMsg j ∈ D (liftR r') := (mem_filter.mp hjD).2
      rw [mem_sideInfoMessages_iff] at hjSide
      have hj_side : shiftMsg j ∈ sideInfoMessages g (liftR r') := by
        rw [mem_sideInfoMessages_iff, hgrp_shift]
        exact mem_union_right _ (mem_map.mpr ⟨msgGroup j, hjSide, rfl⟩)
      exact disjoint_left.mp (hDs (liftR r')).1 hj_D hj_side
    · have himg : (D_sub r').image shiftMsg = D (liftR r') := by
        ext j₀
        simp only [D_sub, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact hj
        · intro hj₀
          have hj₀_ns : j₀ ∉ sideInfoMessages g (liftR r') :=
            disjoint_left.mp (hDs (liftR r')).1 hj₀
          rw [mem_sideInfoMessages_iff] at hj₀_ns
          have hα_le_grp : α ≤ (msgGroup j₀).1 := by
            by_contra hlt
            apply hj₀_ns
            exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by omega⟩)
          have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by
            have hj : j₀.1 < m * 0 := h0 ▸ j₀.2
            omega
          have hmul_le : α * g ≤ j₀.1 := by
            have h1 : α * g ≤ (j₀.1 / g) * g :=
              Nat.mul_le_mul_right g (by simpa [val_msgGroup] using hα_le_grp)
            exact h1.trans (Nat.div_mul_le_self j₀.1 g)
          have hj_lt : j₀.1 - α * g < m' * g := by
            have hmul : α * g + m' * g = m * g := by
              rw [← add_mul, show α + m' = m by omega]
            have := j₀.2
            omega
          have hshift_val :
              (shiftMsg ⟨j₀.1 - α * g, hj_lt⟩).1 = α * g + (j₀.1 - α * g) := rfl
          refine ⟨⟨j₀.1 - α * g, hj_lt⟩, ?_, Fin.ext (by rw [hshift_val]; omega)⟩
          have heq : shiftMsg ⟨j₀.1 - α * g, hj_lt⟩ = j₀ :=
            Fin.ext (by rw [hshift_val]; omega)
          rwa [heq]
      rw [← card_image_of_injective _ shiftMsg.injective, himg, (hDs (liftR r')).2]
  have hmais_le : maisSize D_sub ≤ maisSize D := by
    obtain ⟨G_sub, hG_sub⟩ := exists_isMAIS D_sub
    rcases isMAIS_iff.mp hG_sub with ⟨hGsub_dla, hGsub_card⟩
    rcases isDistinctLabelAcyclic_iff.mp hGsub_dla with ⟨hGsub_acyc, hGsub_inj⟩
    let liftNode : {v : NodeRep D_sub // v ∈ G_sub} → NodeRep D := fun v ↦
      ⟨liftR v.1.rcvr, shiftMsg v.1.msg, (mem_filter.mp v.1.mem_choice).2⟩
    have hlift_inj : Injective liftNode := fun a b h ↦ Subtype.ext <|
      hGsub_inj a.2 b.2 (shiftMsg.injective (congrArg NodeRep.msg h))
    let G_lift : Finset (NodeRep D) := G_sub.attach.map ⟨liftNode, hlift_inj⟩
    have hmem_lift : ∀ u ∈ G_lift, ∃ v ∈ G_sub,
        u.rcvr = liftR v.rcvr ∧ u.msg = shiftMsg v.msg := by
      intro u hu
      simp only [G_lift, mem_map, mem_attach, true_and, Subtype.exists, liftNode] at hu
      rcases hu with ⟨v, hvG, rfl⟩
      exact ⟨v, hvG, rfl, rfl⟩
    have hG_lift_inj : (G_lift : Set (NodeRep D)).InjOn NodeRep.msg := fun a ha b hb hab ↦ by
      rcases hmem_lift a ha with ⟨va, hva, har, ham⟩
      rcases hmem_lift b hb with ⟨vb, hvb, hbr, hbm⟩
      have hv_eq := hGsub_inj hva hvb (shiftMsg.injective (ham.symm.trans (hab.trans hbm)))
      exact NodeRep.ext (har.trans (congrArg (fun x : NodeRep D_sub ↦ liftR x.rcvr) hv_eq |>.trans
        hbr.symm)) hab
    have hinv_ex : ∀ x : G_lift, ∃ v : G_sub, liftNode v = x.1 := fun x ↦ by
      have hx := x.2
      simp only [G_lift, mem_map, mem_attach, true_and] at hx
      exact hx
    let φ : ((picodDigraph D).induce (G_lift : Set (NodeRep D))).Hom
        ((picodDigraph D_sub).induce (G_sub : Set (NodeRep D_sub))) :=
      ⟨fun x ↦ Classical.choose (hinv_ex x), fun {a b} hadj ↦ by
        rw [Digraph.induce_adj, picodDigraph_adj, mem_sideInfoMessages_iff] at hadj ⊢
        have ha_spec := Classical.choose_spec (hinv_ex a)
        have hb_spec := Classical.choose_spec (hinv_ex b)
        have har : a.1.rcvr = liftR (Classical.choose (hinv_ex a)).1.rcvr :=
          congrArg NodeRep.rcvr ha_spec.symm
        have hbm : b.1.msg = shiftMsg (Classical.choose (hinv_ex b)).1.msg :=
          congrArg NodeRep.msg hb_spec.symm
        rw [hbm, har, hgrp_shift] at hadj
        dsimp only [liftR] at hadj
        rcases mem_union.mp hadj with hpref | hmap
        · have hlt := (mem_filter.mp hpref).2
          change α + (msgGroup (Classical.choose (hinv_ex b)).1.msg).1 < α at hlt
          omega
        · rcases mem_map.mp hmap with ⟨i, hi, heq⟩
          rwa [← shiftGrp.injective heq]⟩
    have hG_lift_dla : IsDistinctLabelAcyclic D G_lift :=
      isDistinctLabelAcyclic_iff.mpr ⟨φ.isAcyclic_of_codomain hGsub_acyc, hG_lift_inj⟩
    have hcard_le := hG_lift_dla.card_le_maisSize
    simpa [G_lift, hGsub_card] using hcard_le
  have hbound := hLast hsm' ht'_gt hst'_eq D_sub hD_sub
  omega

/-! ### 4. Public MAIS lower bounds and Theorems 2, 3, and 4 -/

/-- Whenever `(g - 1) * (m - s) < t` and `s + t ≤ g * (m - s)`, every valid decoding choice `D`
satisfies `s + t ≤ maisSize D`. -/
theorem le_maisSize_of_le_mul_sub {m s g t : ℕ} (hsm : s ≤ m)
    (ht_gt : (g - 1) * (m - s) < t) (hst_le : s + t ≤ g * (m - s))
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D) :
    s + t ≤ maisSize D := by
  by_cases hs : s = 0
  · subst hs
    simpa using le_maisSize_of_isGenDecodingChoice hsm hD.isGenDecodingChoice
  · have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero hs
    by_contra hlt
    have hlt' : maisSize D < s + t := lt_of_not_ge hlt
    obtain ⟨D', hD', hmais'⟩ := exists_maisSize_eq_pred_of_lt hsm ht_gt hst_le hD hlt'
    refine not_maisSize_eq_pred_aux (fun {s'} B ↦ ?_) hs_pos hsm ht_gt hst_le hD' hmais'
    by_cases hs' : 1 ≤ s'
    · exact lemma6_binaryMatrix_subset hs' B
    · obtain rfl : s' = 0 := by omega
      exact ⟨{0}, singleton_nonempty 0, by simp⟩

/-- Above the last critical point, i.e., `(g - 1) * (m - s) < t ≤ g * (m - s) < s + t`, every
valid decoding choice `D` satisfies `g * (m - s) ≤ maisSize D`. -/
theorem le_maisSize_of_aboveLastCriticalPoint {m s g t : ℕ} (hsm : s ≤ m)
    (ht_gt : (g - 1) * (m - s) < t) (ht_le : t ≤ g * (m - s))
    (hst_gt : g * (m - s) < s + t)
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D) :
    g * (m - s) ≤ maisSize D :=
  maisSize_ge_of_aboveLastCriticalPoint_aux
    (fun hsm' ht'_gt hst'_eq _ hD' ↦ le_maisSize_of_le_mul_sub hsm' ht'_gt hst'_eq.le hD')
    hsm ht_gt ht_le hst_gt hD

/-- **Theorem 2 (Last Critical Point)** (`\label{thm:lastcriticalpt}`, `main.tex:343-349`):
whenever `s ≤ m`, `(g - 1) * (m - s) < t`, and `s + t = g * (m - s)`, the optimal pliable index
coding rate equals `s + t`. -/
theorem theorem2_lastCriticalPoint (F : Type*) [Field F] [Finite F]
    {m s g t : ℕ} (hsm : s ≤ m) (ht_gt : (g - 1) * (m - s) < t)
    (hst_eq : s + t = g * (m - s)) :
    optimalRate F m s g t = (s : ℝ) + t := by
  have ht_le : t ≤ g * (m - s) := by omega
  have hle : ((s + t : ℕ) : ℝ) ≤ optimalRate F m s g t :=
    le_optimalRate_of_forall_maisSize_ge F ht_le fun _ hD ↦
      le_maisSize_of_le_mul_sub hsm ht_gt hst_eq.le hD
  have hge : optimalRate F m s g t ≤ (s : ℝ) + t :=
    (theorem1_achievable F hsm ht_le).trans (min_le_left _ _)
  push_cast at hle
  exact le_antisymm hge hle

/-- Corollary of Theorem 2 (`thm:lastcriticalpt`): at the last critical point `s + t = g * (m - s)`,
`optimalRate F m s g t = g * (m - s)`. -/
theorem theorem2_lastCriticalPoint_mul_sub (F : Type*) [Field F] [Finite F]
    {m s g t : ℕ} (hsm : s ≤ m) (ht_gt : (g - 1) * (m - s) < t)
    (hst_eq : s + t = g * (m - s)) :
    optimalRate F m s g t = (g : ℝ) * ((m - s : ℕ) : ℝ) := by
  rw [theorem2_lastCriticalPoint F hsm ht_gt hst_eq]
  exact_mod_cast hst_eq

/-- **Theorem 3 (Below Last Critical Point)** (`\label{thm:belowlastcriticalpt}`,
`main.tex:351-356`): whenever `s ≤ m`, `(g - 1) * (m - s) < t`, and `s + t < g * (m - s)`, the
optimal pliable index coding rate equals `s + t`. -/
theorem theorem3_belowLastCriticalPoint (F : Type*) [Field F] [Finite F]
    {m s g t : ℕ} (hsm : s ≤ m) (ht_gt : (g - 1) * (m - s) < t)
    (hst_lt : s + t < g * (m - s)) :
    optimalRate F m s g t = (s : ℝ) + t := by
  have ht_le : t ≤ g * (m - s) := by omega
  have hle : ((s + t : ℕ) : ℝ) ≤ optimalRate F m s g t :=
    le_optimalRate_of_forall_maisSize_ge F ht_le fun _ hD ↦
      le_maisSize_of_le_mul_sub hsm ht_gt hst_lt.le hD
  have hge : optimalRate F m s g t ≤ (s : ℝ) + t :=
    (theorem1_achievable F hsm ht_le).trans (min_le_left _ _)
  push_cast at hle
  exact le_antisymm hge hle

/-- **Theorem 4 (Above Last Critical Point)** (`\label{thm:abovelastcriticalpt}`,
`main.tex:357-362`): whenever `s < m`, `(g - 1) * (m - s) < t ≤ g * (m - s)`, and
`g * (m - s) < s + t`, the optimal pliable index coding rate equals `g * (m - s)`. -/
theorem theorem4_aboveLastCriticalPoint (F : Type*) [Field F] [Finite F]
    {m s g t : ℕ} (hsm : s < m) (ht_gt : (g - 1) * (m - s) < t)
    (ht_le : t ≤ g * (m - s)) (hst_gt : g * (m - s) < s + t) :
    optimalRate F m s g t = (g : ℝ) * ((m - s : ℕ) : ℝ) := by
  have hd_pos : 0 < m - s := Nat.sub_pos_of_lt hsm
  have hd_posR : (0 : ℝ) < ((m - s : ℕ) : ℝ) := Nat.cast_pos.mpr hd_pos
  have ht_pos : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) ht_gt
  have hg_pos : 1 ≤ g := by
    by_contra hg0
    have h0 : g = 0 := by omega
    rw [h0, zero_mul] at ht_le
    omega
  have hle : ((g * (m - s) : ℕ) : ℝ) ≤ optimalRate F m s g t :=
    le_optimalRate_of_forall_maisSize_ge F ht_le fun _ hD ↦
      le_maisSize_of_aboveLastCriticalPoint hsm.le ht_gt ht_le hst_gt hD
  have hceil : ⌈(t : ℝ) / ((m - s : ℕ) : ℝ)⌉₊ = g := by
    rw [Nat.ceil_eq_iff (Nat.ne_of_gt hg_pos)]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hd_posR]
      exact_mod_cast ht_gt
    · rw [div_le_iff₀ hd_posR]
      exact_mod_cast ht_le
  have hge : optimalRate F m s g t ≤ (g : ℝ) * ((m - s : ℕ) : ℝ) := by
    have h1 := (theorem1_achievable F hsm.le ht_le).trans (min_le_right _ _)
    rw [hceil, ← Nat.cast_sub hsm.le] at h1
    exact h1
  rw [Nat.cast_mul] at hle
  exact le_antisymm hge hle

/-- Ratio-hypothesis form of Theorem 4 (`\label{thm:abovelastcriticalpt}`, `main.tex:357-362`):
for `s < m`, `g - 1 < t / (m - s) ≤ g`, and `g * (m - s) < s + t`,
`optimalRate F m s g t = g * (m - s)`. -/
theorem theorem4_aboveLastCriticalPoint_div (F : Type*) [Field F] [Finite F]
    {m s g t : ℕ} (hsm : s < m)
    (ht_gt : (g : ℝ) - 1 < (t : ℝ) / ((m - s : ℕ) : ℝ))
    (ht_le : (t : ℝ) / ((m - s : ℕ) : ℝ) ≤ g)
    (hst_gt : g * (m - s) < s + t) :
    optimalRate F m s g t = (g : ℝ) * ((m - s : ℕ) : ℝ) := by
  have hd_pos : 0 < m - s := Nat.sub_pos_of_lt hsm
  have hd_posR : (0 : ℝ) < ((m - s : ℕ) : ℝ) := Nat.cast_pos.mpr hd_pos
  have ht_le_mul : t ≤ g * (m - s) := by
    rw [div_le_iff₀ hd_posR] at ht_le
    exact_mod_cast ht_le
  by_cases hg0 : g = 0
  · subst hg0
    have ht0 : t = 0 := by omega
    subst ht0
    have hle : (0 : ℝ) ≤ optimalRate F m s 0 0 := by
      simpa using le_optimalRate_of_forall_maisSize_ge F (m := m) (s := s) (g := 0) (t := 0)
        (k := 0) (by omega) fun _ _ ↦ Nat.zero_le _
    have hge : optimalRate F m s 0 0 ≤ 0 := by
      have h1 := (theorem1_achievable F hsm.le (by omega)).trans (min_le_right _ _)
      simpa using h1
    simpa using le_antisymm hge hle
  · have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero hg0
    have ht_gt_mul : (g - 1) * (m - s) < t := by
      rw [lt_div_iff₀ hd_posR] at ht_gt
      have hcast : ((g : ℝ) - 1) * ((m - s : ℕ) : ℝ) =
          (((g - 1) * (m - s) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hg_pos, Nat.cast_one]
      rw [hcast] at ht_gt
      exact_mod_cast ht_gt
    exact theorem4_aboveLastCriticalPoint F hsm ht_gt_mul ht_le_mul hst_gt

end Papers.arxiv_2405_07151
