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

public import Papers.arxiv_2405_07151.Defs

/-!
# MAIS Increment Lemma and Absent-Group Bounds for Group Complete-`{s}` PICOD

Formalizes Lemma 5 (`lem:IncrementByOne`) and the sharp repairs and counterexamples for
Corollary 4 (`cor:sabsentgroups`) of `arXiv:2405.07151v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_07151.swapDecChoice`,
  `Papers.arxiv_2405_07151.isDecodingChoice_swapDecChoice`,
  `Papers.arxiv_2405_07151.maisSize_swapDecChoice_le_succ`
- `Papers.arxiv_2405_07151.lemma5_incrementByOne`,
  `Papers.arxiv_2405_07151.exists_maisSize_eq_pred_of_lt`
- `Papers.arxiv_2405_07151.exists_receiver_forall_disjoint_of_isMAIS`,
  `Papers.arxiv_2405_07151.le_absentGroupCount_of_isMAIS`,
  `Papers.arxiv_2405_07151.absentGroupCount_eq_of_isMAIS_of_gt`
- `Papers.arxiv_2405_07151.corollary4_counterexample_g1`,
  `Papers.arxiv_2405_07151.corollary4_counterexample_g2`

## Source correspondence

- `main.tex` (`arXiv:2405.07151v1`), Section III:
  `\label{lem:IncrementByOne}` (lines 330--336, 538--595) and `\label{cor:sabsentgroups}`
  (lines 337--340). Corollary 4 fails at `(4, 1, 1, 1)` and `(6, 1, 2, 6)` (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2405_07151

open Finset Function

/-! ### 1. Single-message swap perturbation -/

/-- Decoding choice obtained from `D` by replacing decoded message `j_old` with `j_new` at `r`. -/
def swapDecChoice {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (r : Receiver m s) (j_old j_new : Fin (m * g)) (x : Receiver m s) :
    Finset (Fin (m * g)) :=
  if x = r then insert j_new ((D x).erase j_old) else D x

/-- Definitional unfolding of `swapDecChoice`. -/
theorem swapDecChoice_def {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (r : Receiver m s) (j_old j_new : Fin (m * g)) (x : Receiver m s) :
    swapDecChoice D r j_old j_new x =
      if x = r then insert j_new ((D x).erase j_old) else D x := by
  unfold swapDecChoice; rfl

@[simp]
theorem swapDecChoice_self {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (r : Receiver m s) (j_old j_new : Fin (m * g)) :
    swapDecChoice D r j_old j_new r = insert j_new ((D r).erase j_old) := by
  simp [swapDecChoice_def]

@[simp]
theorem swapDecChoice_of_ne {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    {r x : Receiver m s} (j_old j_new : Fin (m * g)) (hx : x ≠ r) :
    swapDecChoice D r j_old j_new x = D x := by
  simp [swapDecChoice_def, hx]

/-- Replacing `j_old ∈ D r` with `j_new ∉ D r ∪ sideInfoMessages g r` preserves
`IsDecodingChoice`. -/
theorem isDecodingChoice_swapDecChoice {m s g t : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D)
    {r : Receiver m s} {j_old j_new : Fin (m * g)}
    (hold : j_old ∈ D r) (hnewD : j_new ∉ D r) (hnewSide : j_new ∉ sideInfoMessages g r) :
    IsDecodingChoice m s g t (swapDecChoice D r j_old j_new) := by
  have hDs := isDecodingChoice_iff.mp hD; rw [isDecodingChoice_iff]; intro x
  by_cases hx : x = r
  · subst hx; rw [swapDecChoice_self]
    refine ⟨disjoint_insert_left.mpr ⟨hnewSide, (hDs x).1.mono_left (erase_subset _ _)⟩, ?_⟩
    have hnot : j_new ∉ (D x).erase j_old := fun h ↦ hnewD (erase_subset _ _ h)
    rw [card_insert_of_notMem hnot, card_erase_of_mem hold, (hDs x).2]
    have hpos : 1 ≤ (D x).card := Finset.card_pos.mpr ⟨j_old, hold⟩
    rw [(hDs x).2] at hpos; omega
  · rw [swapDecChoice_of_ne D j_old j_new hx]; exact hDs x

private lemma lift_isDistinctLabelAcyclic {m s g : ℕ}
    {D₁ D₂ : Receiver m s → Finset (Fin (m * g))} {G₁ : Finset (NodeRep D₁)}
    (hG₁ : IsDistinctLabelAcyclic D₁ G₁) (hsub : ∀ v ∈ G₁, v.msg ∈ D₂ v.rcvr) :
    ∃ G₂ : Finset (NodeRep D₂), IsDistinctLabelAcyclic D₂ G₂ ∧ G₂.card = G₁.card ∧
      (∀ v' ∈ G₂, ∃ v ∈ G₁, v'.rcvr = v.rcvr ∧ v'.msg = v.msg) ∧
      (∀ v ∈ G₁, ∃ v' ∈ G₂, v'.rcvr = v.rcvr ∧ v'.msg = v.msg) := by
  classical
  rcases isDistinctLabelAcyclic_iff.mp hG₁ with ⟨hG₁_acyc, hG₁_inj⟩
  let lift : {v : NodeRep D₁ // v ∈ G₁} → NodeRep D₂ := fun v ↦ ⟨v.1.rcvr, v.1.msg, hsub v.1 v.2⟩
  let G₂ : Finset (NodeRep D₂) := G₁.attach.map ⟨lift, fun _ _ h ↦ Subtype.ext (NodeRep.ext
    (congrArg (NodeRep.rcvr (D := D₂)) h) (congrArg (NodeRep.msg (D := D₂)) h))⟩
  have hmem : ∀ v' ∈ G₂, ∃ v ∈ G₁, v'.rcvr = v.rcvr ∧ v'.msg = v.msg := fun v' hv' ↦ by
    simp only [G₂, mem_map, mem_attach, true_and, Subtype.exists] at hv'
    rcases hv' with ⟨v, hv₁, rfl⟩; exact ⟨v, hv₁, rfl, rfl⟩
  have hD₁ : ∀ {v' : NodeRep D₂}, v' ∈ G₂ → v'.msg ∈ D₁ v'.rcvr := fun {v'} hv' ↦ by
    rcases hmem v' hv' with ⟨v, _, hr, hm⟩; exact hr ▸ hm ▸ v.mem_choice
  have hG₁_mem : ∀ {v' : NodeRep D₂} (hv' : v' ∈ G₂),
      (⟨v'.rcvr, v'.msg, hD₁ hv'⟩ : NodeRep D₁) ∈ G₁ := fun {v'} hv' ↦ by
    rcases hmem v' hv' with ⟨v, hv₁, hr, hm⟩
    exact (NodeRep.ext hr hm : (⟨v'.rcvr, v'.msg, hD₁ hv'⟩ : NodeRep D₁) = v) ▸ hv₁
  let ψ : ((picodDigraph D₂).induce (G₂ : Set (NodeRep D₂))).Hom
      ((picodDigraph D₁).induce (G₁ : Set (NodeRep D₁))) :=
    ⟨fun v' ↦ ⟨⟨v'.1.rcvr, v'.1.msg, hD₁ v'.2⟩, hG₁_mem v'.2⟩,
      fun hab ↦ by rw [Digraph.induce_adj, picodDigraph_adj] at hab ⊢; exact hab⟩
  refine ⟨G₂, isDistinctLabelAcyclic_iff.mpr ⟨ψ.isAcyclic_of_codomain hG₁_acyc,
    fun a ha b hb hab ↦ ?_⟩, by simp [G₂], hmem, fun v hv ↦ ⟨lift ⟨v, hv⟩,
      mem_map.mpr ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩, rfl, rfl⟩⟩
  rcases hmem a ha with ⟨va, hva, har, ham⟩; rcases hmem b hb with ⟨vb, hvb, hbr, hbm⟩
  exact NodeRep.ext (har.trans ((congrArg NodeRep.rcvr
    (hG₁_inj hva hvb (ham.symm.trans (hab.trans hbm)))).trans hbr.symm)) hab

/-- Perturbing one message at one receiver increases `maisSize` by at most `1`. -/
theorem maisSize_swapDecChoice_le_succ {m s g : ℕ}
    (D : Receiver m s → Finset (Fin (m * g))) (r : Receiver m s)
    (j_old j_new : Fin (m * g)) :
    maisSize (swapDecChoice D r j_old j_new) ≤ maisSize D + 1 := by
  classical
  let D' := swapDecChoice D r j_old j_new
  obtain ⟨H, hH⟩ := exists_isMAIS D'; rcases isMAIS_iff.mp hH with ⟨hH_dla, hH_card⟩
  let H' := H.filter fun v ↦ ¬(v.rcvr = r ∧ v.msg = j_new)
  have hH_le : H.card ≤ H'.card + 1 := by
    let H_new := H.filter fun v ↦ v.rcvr = r ∧ v.msg = j_new
    have hu : H_new ∪ H' = H := by ext v; simp only [H_new, H', mem_union, mem_filter]; tauto
    have hdisj : Disjoint H_new H' := disjoint_left.mpr fun _ h1 h2 ↦
      (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have h1 : H_new.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ NodeRep.ext
      ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm)
      ((mem_filter.mp ha).2.2.trans (mem_filter.mp hb).2.2.symm)
    rw [← hu, card_union_of_disjoint hdisj]; omega
  have hmem_D : ∀ v ∈ H', v.msg ∈ D v.rcvr := fun v hv ↦ by
    have hv_mem : v.msg ∈ swapDecChoice D r j_old j_new v.rcvr := v.mem_choice
    by_cases hr : v.rcvr = r
    · rw [hr, swapDecChoice_self] at hv_mem
      rcases mem_insert.mp hv_mem with hm | hv_er
      · exact ((mem_filter.mp hv).2 ⟨hr, hm⟩).elim
      · exact hr ▸ erase_subset _ _ hv_er
    · rwa [swapDecChoice_of_ne D j_old j_new hr] at hv_mem
  obtain ⟨G_pre, hG_dla, hG_card, -⟩ :=
    lift_isDistinctLabelAcyclic (hH_dla.subset (filter_subset _ _)) hmem_D
  have hle : G_pre.card ≤ maisSize D := hG_dla.card_le_maisSize
  dsimp only [H'] at hH_le hG_card; change maisSize D' ≤ maisSize D + 1; omega

/-! ### 2. Acyclicity, sink, and receiver-counting helpers -/

private lemma exists_mem_notMem_of_card_lt {α : Type*} {A B : Finset α} (h : A.card < B.card) :
    ∃ b ∈ B, b ∉ A :=
  Finset.not_subset.mp fun hsub ↦ absurd (card_le_card hsub) (not_le_of_gt h)

private lemma isAcyclic_induce_insert_of_adj_subset_sinks {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G S : Finset (NodeRep D)} {w : NodeRep D}
    (hG : ((picodDigraph D).induce (G : Set (NodeRep D))).IsAcyclic)
    (hS_sink : ∀ u ∈ S, ∀ v ∈ G, ¬(picodDigraph D).Adj u v)
    (hw_self : ¬(picodDigraph D).Adj w w)
    (hw_out : ∀ v ∈ G, (picodDigraph D).Adj w v → v ∈ S)
    (hw_in : ∀ u ∈ S, ¬(picodDigraph D).Adj u w) :
    ((picodDigraph D).induce (↑(insert w G) : Set (NodeRep D))).IsAcyclic := by
  classical
  by_cases hwG : w ∈ G
  · rw [Finset.insert_eq_of_mem hwG]; exact hG
  obtain ⟨σ, hσ⟩ := (Digraph.isAcyclic_iff_exists_equiv_fin
    (D := (picodDigraph D).induce (G : Set (NodeRep D)))).mp hG
  let rk : (↑(insert w G) : Set (NodeRep D)) → ℕ := fun x ↦
    if x.1 ∈ S then G.card + 1 else if hx : x.1 ∈ G then (σ ⟨x.1, hx⟩).1 else G.card
  let φ : ((picodDigraph D).induce (↑(insert w G) : Set (NodeRep D))).Hom
      ⟨fun a b : ℕ ↦ a < b⟩ :=
    ⟨rk, fun {x y} hadj ↦ by
      rw [Digraph.induce_adj] at hadj
      have hx_notS : x.1 ∉ S := fun hxS ↦ by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp y.2) with hyw | hyG
        · rw [hyw] at hadj; exact hw_in _ hxS hadj
        · exact hS_sink _ hxS _ hyG hadj
      by_cases hxG : x.1 ∈ G
      · have hlt : (σ ⟨x.1, hxG⟩).1 < G.card := by simpa [Fintype.card_coe] using (σ ⟨x.1, hxG⟩).2
        by_cases hyS : y.1 ∈ S
        · simp only [rk, hx_notS, ↓reduceIte, hxG, ↓reduceDIte, hyS]; omega
        · by_cases hyG : y.1 ∈ G
          · simpa [rk, hx_notS, hxG, hyS, hyG] using hσ (Digraph.induce_adj.mpr hadj)
          · simp only [rk, hx_notS, ↓reduceIte, hxG, ↓reduceDIte, hyS, hyG]; exact hlt
      · have hxw := (Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_right hxG
        have hy_ne : y.1 ≠ w := fun hyw ↦ by rw [hxw, hyw] at hadj; exact hw_self hadj
        have hyG := (Finset.mem_insert.mp (Finset.mem_coe.mp y.2)).resolve_left hy_ne
        have hyS := hw_out y.1 hyG (by rw [hxw] at hadj; exact hadj)
        simp [rk, hx_notS, hxG, hyS]⟩
  exact φ.isAcyclic_of_codomain
    (Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ h⟩)

private lemma isAcyclic_induce_insert_of_twin {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)} {w u₀ : NodeRep D}
    (hG : ((picodDigraph D).induce (G : Set (NodeRep D))).IsAcyclic)
    (hu₀ : u₀ ∈ G) (hrcvr : w.rcvr = u₀.rcvr) (hgrp : msgGroup w.msg = msgGroup u₀.msg) :
    ((picodDigraph D).induce (↑(insert w G) : Set (NodeRep D))).IsAcyclic := by
  classical
  let col : (↑(insert w G) : Set (NodeRep D)) → (G : Set (NodeRep D)) :=
    fun x ↦ if hx : x.1 ∈ G then ⟨x.1, hx⟩ else ⟨u₀, hu₀⟩
  have hprop : ∀ x : (↑(insert w G) : Set (NodeRep D)),
      (col x).1.rcvr = x.1.rcvr ∧ msgGroup (col x).1.msg = msgGroup x.1.msg := fun x ↦ by
    by_cases hx : x.1 ∈ G
    · simp [col, hx]
    · have hxw := (Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_right hx
      simp only [col, hx, ↓reduceDIte]; rw [hxw, hrcvr, hgrp]; exact ⟨rfl, rfl⟩
  exact Digraph.Hom.isAcyclic_of_codomain ⟨col, fun {a b} hab ↦ by
    rw [Digraph.induce_adj, picodDigraph_adj, mem_sideInfoMessages_iff] at hab ⊢
    rw [(hprop a).1, (hprop b).2]; exact hab⟩ hG

private lemma exists_swap_of_insert_acyclic {m s g t : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D)
    {G : Finset (NodeRep D)} (hG : IsMAIS D G)
    {r₀ : Receiver m s} {j_old : Fin (m * g)} (hj_old : j_old ∈ D r₀)
    (hv₀ : (⟨r₀, j_old, hj_old⟩ : NodeRep D) ∉ G)
    {j_new : Fin (m * g)} (hj_side : j_new ∉ sideInfoMessages g r₀)
    (hj_msg : j_new ∉ nodeMessages G)
    (hacyc : ∀ (D₀ : Receiver m s → Finset (Fin (m * g))) (G₀ : Finset (NodeRep D₀))
      (w₀ : NodeRep D₀), w₀.rcvr = r₀ → w₀.msg = j_new →
      ((picodDigraph D₀).induce (G₀ : Set (NodeRep D₀))).IsAcyclic →
      (∀ v' ∈ G₀, ∃ v ∈ G, v'.rcvr = v.rcvr ∧ v'.msg = v.msg) →
      (∀ v ∈ G, ∃ v' ∈ G₀, v'.rcvr = v.rcvr ∧ v'.msg = v.msg) →
      ((picodDigraph D₀).induce (↑(insert w₀ G₀) : Set (NodeRep D₀))).IsAcyclic) :
    ∃ D' : Receiver m s → Finset (Fin (m * g)),
      IsDecodingChoice m s g t D' ∧ maisSize D' = G.card + 1 := by
  classical
  rcases isMAIS_iff.mp hG with ⟨hG_dla, hG_card⟩
  have h_ins_dla : ∀ (D₀ : Receiver m s → Finset (Fin (m * g))) (G₀ : Finset (NodeRep D₀))
      (w₀ : NodeRep D₀), IsDistinctLabelAcyclic D₀ G₀ → w₀.rcvr = r₀ → w₀.msg = j_new →
      (∀ v' ∈ G₀, ∃ v ∈ G, v'.rcvr = v.rcvr ∧ v'.msg = v.msg) →
      (∀ v ∈ G, ∃ v' ∈ G₀, v'.rcvr = v.rcvr ∧ v'.msg = v.msg) →
      IsDistinctLabelAcyclic D₀ (insert w₀ G₀) := by
    intro D₀ G₀ w₀ hG₀_dla hwr hwm hmem₁ hmem₂
    rcases isDistinctLabelAcyclic_iff.mp hG₀_dla with ⟨hG₀_acyc, hG₀_inj⟩
    refine isDistinctLabelAcyclic_iff.mpr ⟨hacyc D₀ G₀ w₀ hwr hwm hG₀_acyc hmem₁ hmem₂,
      fun a ha b hb hab ↦ ?_⟩
    have hne : ∀ u ∈ G₀, u.msg ≠ j_new := fun u hu hm ↦ by
      rcases hmem₁ u hu with ⟨v, hvG, _, hvm⟩
      exact hj_msg (mem_nodeMessages_iff.mpr ⟨v, hvG, hvm.symm.trans hm⟩)
    rcases Finset.mem_insert.mp ha with rfl | haG <;>
      rcases Finset.mem_insert.mp hb with rfl | hbG
    · rfl
    · exact (hne b hbG (hab.symm.trans hwm)).elim
    · exact (hne a haG (hab.trans hwm)).elim
    · exact hG₀_inj haG hbG hab
  have hj_new_notMem : j_new ∉ D r₀ := fun hmem ↦ by
    let w : NodeRep D := ⟨r₀, j_new, hmem⟩
    have hw_notMem : w ∉ G := fun hw ↦ hj_msg (mem_nodeMessages_iff.mpr ⟨w, hw, rfl⟩)
    have hle := (h_ins_dla D G w hG_dla rfl rfl (fun v hv ↦ ⟨v, hv, rfl, rfl⟩)
      (fun v hv ↦ ⟨v, hv, rfl, rfl⟩)).card_le_maisSize
    rw [card_insert_of_notMem hw_notMem, hG_card] at hle; omega
  let D' := swapDecChoice D r₀ j_old j_new
  have hmem_D' : ∀ v ∈ G, v.msg ∈ D' v.rcvr := fun v hv ↦ by
    by_cases hr : v.rcvr = r₀
    · rw [hr]; dsimp only [D']; rw [swapDecChoice_self]
      refine mem_insert_of_mem (mem_erase.mpr ⟨fun hmsg ↦ hv₀ ?_, hr ▸ v.mem_choice⟩)
      exact (NodeRep.ext hr.symm hmsg.symm : (⟨r₀, j_old, hj_old⟩ : NodeRep D) = v) ▸ hv
    · dsimp only [D']; rw [swapDecChoice_of_ne D j_old j_new hr]; exact v.mem_choice
  obtain ⟨G', hG'_dla, hG'_card, hmem₁, hmem₂⟩ := lift_isDistinctLabelAcyclic hG_dla hmem_D'
  let w' : NodeRep D' :=
    ⟨r₀, j_new, by dsimp only [D']; rw [swapDecChoice_self]; exact mem_insert_self _ _⟩
  have hw'_notMem : w' ∉ G' := fun hw' ↦ by
    rcases hmem₁ w' hw' with ⟨v, hvG, _, hm⟩
    exact hj_msg (mem_nodeMessages_iff.mpr ⟨v, hvG, hm.symm⟩)
  have h_ge : G.card + 1 ≤ maisSize D' := by
    have hle := (h_ins_dla D' G' w' hG'_dla rfl rfl hmem₁ hmem₂).card_le_maisSize
    rwa [card_insert_of_notMem hw'_notMem, hG'_card] at hle
  have h_le : maisSize D' ≤ G.card + 1 := by
    simpa [hG_card] using maisSize_swapDecChoice_le_succ D r₀ j_old j_new
  exact ⟨D', isDecodingChoice_swapDecChoice hD hj_old hj_new_notMem hj_side, le_antisymm h_le h_ge⟩

private lemma exists_swap_of_adj_subset_sinks {m s g t : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D)
    {G S : Finset (NodeRep D)} (hG : IsMAIS D G)
    (hS_sink : ∀ u ∈ S, ∀ v ∈ G, ¬(picodDigraph D).Adj u v)
    {r₀ : Receiver m s} {j_old : Fin (m * g)} (hj_old : j_old ∈ D r₀)
    (hv₀ : (⟨r₀, j_old, hj_old⟩ : NodeRep D) ∉ G)
    {j_new : Fin (m * g)} (hj_side : j_new ∉ sideInfoMessages g r₀)
    (hj_msg : j_new ∉ nodeMessages G)
    (h_out : ∀ v ∈ G, v.msg ∈ sideInfoMessages g r₀ → v ∈ S)
    (h_in : ∀ u ∈ S, j_new ∉ sideInfoMessages g u.rcvr) :
    ∃ D' : Receiver m s → Finset (Fin (m * g)),
      IsDecodingChoice m s g t D' ∧ maisSize D' = G.card + 1 := by
  classical
  refine exists_swap_of_insert_acyclic hD hG hj_old hv₀ hj_side hj_msg
    fun D₀ G₀ w₀ hwr hwm hG₀_acyc hmem₁ _ ↦ ?_
  let S₀ := G₀.filter fun v' ↦ ∃ v ∈ S, v'.rcvr = v.rcvr ∧ v'.msg = v.msg
  refine isAcyclic_induce_insert_of_adj_subset_sinks (S := S₀) hG₀_acyc
    (fun u' hu' v' hv' hadj ↦ by
      rcases (mem_filter.mp hu').2 with ⟨u, huS, hur, _⟩
      rcases hmem₁ v' hv' with ⟨v, hvG, _, hvm⟩; rw [picodDigraph_adj, hur] at hadj
      exact hS_sink u huS v hvG ((picodDigraph_adj u v).mpr (hvm ▸ hadj)))
    (by rw [picodDigraph_adj, hwr, hwm]; exact hj_side)
    (fun v' hv' hadj ↦ by
      rw [picodDigraph_adj, hwr] at hadj; rcases hmem₁ v' hv' with ⟨v, hvG, hvr, hvm⟩
      exact mem_filter.mpr ⟨hv', v, h_out v hvG (hvm ▸ hadj), hvr, hvm⟩)
    (fun u' hu' hadj ↦ by
      rcases (mem_filter.mp hu').2 with ⟨u, huS, hur, _⟩
      rw [picodDigraph_adj, hur, hwm] at hadj; exact h_in u huS hadj)

private lemma exists_swap_of_twin {m s g t : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D)
    {G : Finset (NodeRep D)} (hG : IsMAIS D G)
    {r₀ : Receiver m s} {j_old : Fin (m * g)} (hj_old : j_old ∈ D r₀)
    (hv₀ : (⟨r₀, j_old, hj_old⟩ : NodeRep D) ∉ G)
    {j_new : Fin (m * g)} (hj_side : j_new ∉ sideInfoMessages g r₀)
    (hj_msg : j_new ∉ nodeMessages G)
    {u₀ : NodeRep D} (hu₀ : u₀ ∈ G) (hrcvr : u₀.rcvr = r₀)
    (hgrp : msgGroup j_new = msgGroup u₀.msg) :
    ∃ D' : Receiver m s → Finset (Fin (m * g)),
      IsDecodingChoice m s g t D' ∧ maisSize D' = G.card + 1 :=
  exists_swap_of_insert_acyclic hD hG hj_old hv₀ hj_side hj_msg
    fun _ _ _ hwr hwm hG₀_acyc _ hmem₂ ↦
      let ⟨_, hu₀', hur, hum⟩ := hmem₂ u₀ hu₀
      isAcyclic_induce_insert_of_twin hG₀_acyc hu₀' (hwr.trans (hrcvr.symm.trans hur.symm))
        ((congrArg msgGroup hwm).trans (hgrp.trans (congrArg msgGroup hum.symm)))

private lemma exists_nodeRep_subset_notMem {m s g t : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D)
    {G : Finset (NodeRep D)} (hG_lt : G.card < (s + 1) * t)
    {A : Finset (Fin m)} (hA : A.card = s + 1) :
    ∃ v₀ : NodeRep D, v₀.rcvr.groups ⊆ A ∧ v₀ ∉ G := by
  classical
  have hDs := isDecodingChoice_iff.mp hD
  let R_A := (univ : Finset (Receiver m s)).filter fun r ↦ r.groups ⊆ A
  have hR_card : R_A.card = s + 1 := by
    have himg : R_A.image Receiver.groups = powersetCard s A := by
      ext B; simp only [R_A, mem_image, mem_filter, mem_univ, true_and, mem_powersetCard]
      exact ⟨fun ⟨r, hrA, h⟩ ↦ h ▸ ⟨hrA, r.card_groups⟩, fun ⟨hBA, hBc⟩ ↦ ⟨⟨B, hBc⟩, hBA, rfl⟩⟩
    rw [← card_image_of_injOn (fun _ _ _ _ h ↦ Receiver.ext h), himg, card_powersetCard, hA,
      ← Nat.choose_symm (Nat.le_succ s), show (s + 1) - s = 1 by omega, Nat.choose_one_right]
  let mkR : ∀ r : Receiver m s, {j : Fin (m * g) // j ∈ D r} ↪ NodeRep D := fun r ↦
    ⟨fun j ↦ ⟨r, j.1, j.2⟩, fun _ _ h ↦ Subtype.ext (congrArg NodeRep.msg h)⟩
  let N_A := (univ : Finset (NodeRep D)).filter fun v ↦ v.rcvr ∈ R_A
  have hN_card : N_A.card = (s + 1) * t := by
    have hN_eq : N_A = R_A.biUnion fun r ↦ (D r).attach.map (mkR r) := by
      ext v; simp only [N_A, mem_filter, mem_univ, true_and, mem_biUnion, mem_map, mem_attach,
        Subtype.exists, mkR]
      exact ⟨fun hv ↦ ⟨v.rcvr, hv, v.msg, v.mem_choice, NodeRep.ext rfl rfl⟩,
        fun ⟨r, hr, _, _, h⟩ ↦ (congrArg NodeRep.rcvr h).symm ▸ hr⟩
    rw [hN_eq, card_biUnion]
    · simp only [card_map, card_attach, (hDs _).2, sum_const, smul_eq_mul, hR_card]
    · intro r₁ _ r₂ _ hne; refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      simp only [mem_map, mem_attach, true_and, Subtype.exists, mkR] at hv₁ hv₂
      rcases hv₁ with ⟨_, _, h₁⟩; rcases hv₂ with ⟨_, _, h₂⟩
      exact hne ((congrArg NodeRep.rcvr h₁).trans (congrArg NodeRep.rcvr h₂).symm)
  obtain ⟨v₀, hv₀N, hv₀G⟩ := exists_mem_notMem_of_card_lt (hN_card.symm ▸ hG_lt)
  exact ⟨v₀, (mem_filter.mp (mem_filter.mp hv₀N).2).2, hv₀G⟩

private lemma exists_swap_of_disjoint_sideInfo {m s g t i : ℕ}
    (hsm : s ≤ m) (hst_le : s + t ≤ g * (m - s)) (ht_pos : 1 ≤ t) (hi : 0 < i)
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D)
    {G : Finset (NodeRep D)} (hG : IsMAIS D G) (hG_card : G.card = s + t - i)
    {r₀ : Receiver m s} {j_old : Fin (m * g)} (hj_old : j_old ∈ D r₀)
    (hv₀ : (⟨r₀, j_old, hj_old⟩ : NodeRep D) ∉ G)
    (hdisj : Disjoint (nodeMessages G) (sideInfoMessages g r₀)) :
    ∃ D' : Receiver m s → Finset (Fin (m * g)),
      IsDecodingChoice m s g t D' ∧ maisSize D' = G.card + 1 := by
  have hcard_union : (sideInfoMessages g r₀ ∪ nodeMessages G).card <
      (univ : Finset (Fin (m * g))).card := by
    have hle1 := card_union_le (sideInfoMessages g r₀) (nodeMessages G)
    rw [card_sideInfoMessages, (isMAIS_iff.mp hG).1.card_nodeMessages, hG_card] at hle1
    have hmul : s * g + g * (m - s) = m * g := by
      rw [mul_comm s g, ← mul_add, Nat.add_sub_cancel' hsm, mul_comm]
    rw [card_fin]; omega
  obtain ⟨j_new, _, hj_union⟩ := exists_mem_notMem_of_card_lt hcard_union
  rw [mem_union, not_or] at hj_union
  exact exists_swap_of_adj_subset_sinks (S := ∅) hD hG
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) hj_old hv₀ hj_union.1 hj_union.2
    (fun v hvG hvSide ↦ (disjoint_left.mp hdisj
      (mem_nodeMessages_iff.mpr ⟨v, hvG, rfl⟩) hvSide).elim)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim)

private lemma exists_isSink_of_isDistinctLabelAcyclic_nonempty {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)}
    (hG_dla : IsDistinctLabelAcyclic D G) (hG_ne : G.Nonempty) :
    ∃ v ∈ G, ∀ w ∈ G, ¬(picodDigraph D).Adj v w := by
  have _ : Nonempty (G : Set (NodeRep D)) := ⟨⟨hG_ne.choose, hG_ne.choose_spec⟩⟩
  obtain ⟨v, hv_sink⟩ := (isDistinctLabelAcyclic_iff.mp hG_dla).1.exists_isSink
  exact ⟨v.1, v.2, fun w hw hadj ↦
    (Digraph.isSink_iff.mp hv_sink ⟨w, hw⟩) (Digraph.induce_adj.mpr hadj)⟩

private lemma disjoint_nodeMessages_of_isSink {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)}
    {v : NodeRep D} (hv_sink : ∀ w ∈ G, ¬(picodDigraph D).Adj v w) :
    Disjoint (nodeMessages G) (sideInfoMessages g v.rcvr) := by
  rw [disjoint_left]; intro j hjG hjSide
  rcases mem_nodeMessages_iff.mp hjG with ⟨w, hwG, rfl⟩
  exact hv_sink w hwG ((picodDigraph_adj v w).mpr hjSide)

private lemma subset_absent_of_disjoint_sideInfo {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)}
    {r : Receiver m s} (hdisj : Disjoint (nodeMessages G) (sideInfoMessages g r)) :
    r.groups ⊆ univ.filter fun a : Fin m ↦ Disjoint (groupMessages m g a) (nodeMessages G) :=
  fun _ ha ↦ mem_filter.mpr ⟨mem_univ _, disjoint_left.mpr fun _ hjG hjN ↦ disjoint_left.mp hdisj
    hjN (mem_sideInfoMessages_iff.mpr ((mem_groupMessages_iff.mp hjG).symm ▸ ha))⟩

/-! ### 3. Lemma 5 (`lem:IncrementByOne`) and iterated reduction -/

/-- **Lemma 5** (`lem:IncrementByOne`, `main.tex` lines 330--336 and 538--595):
under $t > (g - 1)(m - s)$ and $s + t \le g(m - s)$, if `D` is a decoding choice with
`maisSize D = s + t - i` for some `i > 0`, then there exists a decoding choice `D'` with
`maisSize D' = s + t - i + 1`. -/
theorem lemma5_incrementByOne {m s g t i : ℕ}
    (hsm : s ≤ m) (ht_gt : (g - 1) * (m - s) < t) (hst_le : s + t ≤ g * (m - s))
    (hi : 0 < i)
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D)
    (hmais : maisSize D = s + t - i) :
    ∃ D' : Receiver m s → Finset (Fin (m * g)),
      IsDecodingChoice m s g t D' ∧ maisSize D' = s + t - i + 1 := by
  classical
  have hDs := isDecodingChoice_iff.mp hD
  have ht_pos : 1 ≤ t := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) ht_gt)
  have hg_pos : 1 ≤ g := by
    by_contra hg0; have h0 : g = 0 := by omega
    rw [h0, zero_mul] at hst_le; omega
  have ht_le_mais : t ≤ maisSize D := le_maisSize_of_isGenDecodingChoice hsm hD.isGenDecodingChoice
  have hs_pos : 1 ≤ s := by by_contra hs0; rw [hmais] at ht_le_mais; omega
  have hs_lt_sub : s < m - s := by
    have hsplit : g * (m - s) = (m - s) + (g - 1) * (m - s) := by
      calc g * (m - s) = (1 + (g - 1)) * (m - s) := by rw [Nat.add_sub_cancel' hg_pos]
        _ = (m - s) + (g - 1) * (m - s) := by rw [add_mul, one_mul]
    omega
  obtain ⟨G, hG⟩ := exists_isMAIS D; rcases isMAIS_iff.mp hG with ⟨hG_dla, hG_card⟩
  have hG_card_eq : G.card = s + t - i := hG_card.trans hmais
  have hG_lt_mul : G.card < (s + 1) * t := by
    have hle : s + t ≤ (s + 1) * t := by nlinarith
    omega
  let Sinks := G.filter fun v ↦ ∀ w ∈ G, ¬(picodDigraph D).Adj v w
  let Absent := univ.filter fun a : Fin m ↦ Disjoint (groupMessages m g a) (nodeMessages G)
  obtain ⟨v_sink, hv_sink_mem, hv_sink⟩ :=
    exists_isSink_of_isDistinctLabelAcyclic_nonempty hG_dla (Finset.card_pos.mp (by omega))
  have h_sink_sub_Absent : ∀ v ∈ Sinks, v.rcvr.groups ⊆ Absent := fun v hv ↦
    subset_absent_of_disjoint_sideInfo (disjoint_nodeMessages_of_isSink (mem_filter.mp hv).2)
  have hs_le_Absent : s ≤ Absent.card := by
    simpa [v_sink.rcvr.card_groups] using card_le_card
      (h_sink_sub_Absent v_sink (mem_filter.mpr ⟨hv_sink_mem, hv_sink⟩))
  by_cases hAbs_gt : s + 1 ≤ Absent.card
  · -- Branch 1 (`s + 1 ≤ Absent.card`): covers multiple sink receivers and no partial groups.
    obtain ⟨A, hA_sub, hA_card⟩ := exists_subset_card_eq hAbs_gt
    obtain ⟨v₀, hv₀_sub, hv₀_notMem⟩ := exists_nodeRep_subset_notMem hD hG_lt_mul hA_card
    have hdisj_r₀ : Disjoint (nodeMessages G) (sideInfoMessages g v₀.rcvr) :=
      disjoint_left.mpr fun _ hjG hjSide ↦ disjoint_left.mp (mem_filter.mp (hA_sub
        (hv₀_sub (mem_sideInfoMessages_iff.mp hjSide)))).2 (mem_groupMessages_iff.mpr rfl) hjG
    exact hG_card_eq ▸ exists_swap_of_disjoint_sideInfo hsm hst_le ht_pos hi hD hG
      hG_card_eq v₀.mem_choice hv₀_notMem hdisj_r₀
  · have hAbs_eq : Absent.card = s := by omega
    let r_sink := v_sink.rcvr
    have hr_sink_groups : r_sink.groups = Absent :=
      eq_of_subset_of_card_le (h_sink_sub_Absent v_sink (mem_filter.mpr ⟨hv_sink_mem, hv_sink⟩))
        (by rw [r_sink.card_groups, hAbs_eq])
    have hSinks_rcvr : ∀ v ∈ Sinks, v.rcvr = r_sink := fun v hv ↦ Receiver.ext
      ((eq_of_subset_of_card_le (h_sink_sub_Absent v hv)
        (by rw [v.rcvr.card_groups, hAbs_eq])).trans hr_sink_groups.symm)
    have hSinks_sub_G : Sinks ⊆ G := filter_subset _ _
    have hG_rcvr_eq_Sinks : G.filter (fun v ↦ v.rcvr = r_sink) = Sinks := by
      ext v; simp only [Sinks, mem_filter]
      refine ⟨fun ⟨hvG, hvr⟩ ↦ ⟨hvG, fun w hw hadj ↦ ?_⟩,
        fun ⟨hvG, hvs⟩ ↦ ⟨hvG, hSinks_rcvr v (mem_filter.mpr ⟨hvG, hvs⟩)⟩⟩
      rw [picodDigraph_adj, hvr] at hadj; exact hv_sink w hw ((picodDigraph_adj v_sink w).mpr hadj)
    by_cases hSinks_lt : Sinks.card < t
    · -- Branch 2 (`Absent.card = s` and `Sinks.card < t`): Case 2.
      have himg_lt : (Sinks.image NodeRep.msg).card < (D r_sink).card := by
        rw [(hDs r_sink).2]; exact lt_of_le_of_lt card_image_le hSinks_lt
      obtain ⟨j_old, hj_old, hj_notImg⟩ := exists_mem_notMem_of_card_lt himg_lt
      have hv₀_notMem : (⟨r_sink, j_old, hj_old⟩ : NodeRep D) ∉ G := fun hv_mem ↦ by
        have hm : (⟨r_sink, j_old, hj_old⟩ : NodeRep D) ∈ G.filter (fun v ↦ v.rcvr = r_sink) :=
          mem_filter.mpr ⟨hv_mem, rfl⟩
        rw [hG_rcvr_eq_Sinks] at hm; exact hj_notImg (mem_image.mpr ⟨_, hm, rfl⟩)
      exact hG_card_eq ▸ exists_swap_of_disjoint_sideInfo hsm hst_le ht_pos hi hD hG
        hG_card_eq hj_old hv₀_notMem (disjoint_nodeMessages_of_isSink hv_sink)
    · -- Branch 3 (`Absent.card = s` and `t ≤ Sinks.card`): Case 3 (`Sinks.card = t`).
      have himg_inj : (Sinks : Set (NodeRep D)).InjOn NodeRep.msg := fun a ha b hb hab ↦
        NodeRep.ext ((hSinks_rcvr a ha).trans (hSinks_rcvr b hb).symm) hab
      have hSinks_le : Sinks.card ≤ t := by
        rw [← (hDs r_sink).2, ← card_image_of_injOn himg_inj]
        exact card_le_card fun j hj ↦ by
          rcases mem_image.mp hj with ⟨v, hv, rfl⟩; exact hSinks_rcvr v hv ▸ v.mem_choice
      have hSinks_eq : Sinks.card = t := by omega
      have hex_partial : ∃ i_star ∈ univ \ Absent, ¬ groupMessages m g i_star ⊆ nodeMessages G := by
        by_contra hall; push Not at hall
        have hcard_bi : ((univ \ Absent).biUnion (groupMessages m g)).card = g * (m - s) := by
          rw [card_biUnion (fun _ _ _ _ hne ↦ disjoint_groupMessages hne)]
          simp [card_sdiff_of_subset (subset_univ _), hAbs_eq, mul_comm]
        have hle := card_le_card (biUnion_subset.mpr hall)
        rw [hcard_bi, hG_dla.card_nodeMessages, hG_card_eq] at hle; omega
      obtain ⟨i_star, hi_star_mem, hi_star_notSub⟩ := hex_partial
      have hi_star_notAbs : i_star ∉ Absent := (mem_sdiff.mp hi_star_mem).2
      obtain ⟨j₁, hj₁_grp, hj₁_node⟩ := Finset.not_disjoint_iff.mp fun hdisj ↦
        hi_star_notAbs (mem_filter.mpr ⟨mem_univ _, hdisj⟩)
      obtain ⟨j_new, hj_new_grp, hj_new_notNode⟩ := Finset.not_subset.mp hi_star_notSub
      have hg_ge2 : 2 ≤ g := by
        have h2 : 2 ≤ (groupMessages m g i_star).card := Finset.one_lt_card.mpr
          ⟨j₁, hj₁_grp, j_new, hj_new_grp, fun h ↦ hj_new_notNode (h ▸ hj₁_node)⟩
        rwa [card_groupMessages] at h2
      have hi_star_new : msgGroup j_new = i_star := mem_groupMessages_iff.mp hj_new_grp
      have hnonSink_card : (G \ Sinks).card = s - i := by
        rw [card_sdiff_of_subset hSinks_sub_G, hG_card_eq, hSinks_eq]; omega
      by_cases hex_nonsink : ∃ u₀ ∈ G, u₀ ∉ Sinks ∧ msgGroup u₀.msg = i_star
      · -- Subbranch 3b: a non-sink node has message label in `i_star`.
        obtain ⟨u₀, hu₀_G, hu₀_notSink, hu₀_grp⟩ := hex_nonsink; let r₀ := u₀.rcvr
        obtain ⟨w₀, hw₀_G, hw₀_adj⟩ : ∃ w₀ ∈ G, (picodDigraph D).Adj u₀ w₀ := by
          by_contra hnone; push Not at hnone; exact hu₀_notSink (mem_filter.mpr ⟨hu₀_G, hnone⟩)
        have hsub_nonSink : G.filter (fun v ↦ v.rcvr = r₀) ⊆ G \ Sinks := fun v hv ↦ by
          rcases mem_filter.mp hv with ⟨hvG, hvr⟩
          refine mem_sdiff.mpr ⟨hvG, fun hvSink ↦ (mem_filter.mp hvSink).2 w₀ hw₀_G ?_⟩
          rw [picodDigraph_adj, hvr]; exact (picodDigraph_adj u₀ w₀).mp hw₀_adj
        have hs_lt_t : s < t := by
          have : m - s ≤ (g - 1) * (m - s) := Nat.le_mul_of_pos_left (m - s) (by omega)
          omega
        have himg_lt : ((G.filter (fun v ↦ v.rcvr = r₀)).image NodeRep.msg).card < (D r₀).card := by
          rw [(hDs r₀).2]; have hle := card_le_card hsub_nonSink; rw [hnonSink_card] at hle
          exact lt_of_le_of_lt card_image_le (by omega)
        obtain ⟨j_old, hj_old, hj_notImg⟩ := exists_mem_notMem_of_card_lt himg_lt
        have hv₀_notMem : (⟨r₀, j_old, hj_old⟩ : NodeRep D) ∉ G := fun hv_mem ↦
          hj_notImg (mem_image.mpr ⟨_, mem_filter.mpr ⟨hv_mem, rfl⟩, rfl⟩)
        have hj_new_notSide : j_new ∉ sideInfoMessages g r₀ := fun hside ↦
          hD.notMem_sideInfoMessages u₀.mem_choice (mem_sideInfoMessages_iff.mpr
            (hu₀_grp.symm ▸ hi_star_new ▸ mem_sideInfoMessages_iff.mp hside))
        exact hG_card_eq ▸ exists_swap_of_twin hD hG hj_old hv₀_notMem
          hj_new_notSide hj_new_notNode hu₀_G rfl (hi_star_new.trans hu₀_grp.symm)
      · -- Subbranch 3c+3d: every node in `G` with message in `i_star` is a sink.
        push Not at hex_nonsink
        have hOther_card : (univ \ insert i_star Absent).card = m - (s + 1) := by
          rw [card_sdiff_of_subset (subset_univ _), card_fin,
            card_insert_of_notMem hi_star_notAbs, hAbs_eq]
        have hnonSink_img_lt : ((G \ Sinks).image fun v : NodeRep D ↦ msgGroup v.msg).card <
            (univ \ insert i_star Absent).card := by
          have := card_image_le (s := G \ Sinks) (f := fun v : NodeRep D ↦ msgGroup v.msg)
          rw [hOther_card]; omega
        obtain ⟨i_tilde, hi_tilde_mem, hi_tilde_notImg⟩ :=
          exists_mem_notMem_of_card_lt hnonSink_img_lt
        have hi_tilde_notIn : i_tilde ∉ insert i_star Absent := (mem_sdiff.mp hi_tilde_mem).2
        have hi_tilde_ne : i_tilde ≠ i_star := fun h ↦ hi_tilde_notIn (h ▸ mem_insert_self _ _)
        have hi_tilde_notAbs : i_tilde ∉ Absent := fun h ↦ hi_tilde_notIn (mem_insert_of_mem h)
        have hi_tilde_sink : ∀ v ∈ G, msgGroup v.msg = i_tilde → v ∈ Sinks := fun v hvG hvgrp ↦ by
          by_contra hv_notSink
          exact hi_tilde_notImg (mem_image.mpr ⟨v, mem_sdiff.mpr ⟨hvG, hv_notSink⟩, hvgrp⟩)
        have hB_card : (insert i_tilde Absent).card = s + 1 := by
          rw [card_insert_of_notMem hi_tilde_notAbs, hAbs_eq]
        obtain ⟨v₀, hv₀_sub, hv₀_notMem⟩ := exists_nodeRep_subset_notMem hD hG_lt_mul hB_card
        have hi_star_notB : i_star ∉ insert i_tilde Absent := by
          rw [mem_insert, not_or]; exact ⟨hi_tilde_ne.symm, hi_star_notAbs⟩
        have hj_new_notSide : j_new ∉ sideInfoMessages g v₀.rcvr := fun hside ↦
          hi_star_notB (hv₀_sub (hi_star_new ▸ mem_sideInfoMessages_iff.mp hside))
        exact hG_card_eq ▸ exists_swap_of_adj_subset_sinks (S := Sinks) hD hG
          (fun u hu v hv hadj ↦ (mem_filter.mp hu).2 v hv hadj)
          v₀.mem_choice hv₀_notMem hj_new_notSide hj_new_notNode
          (fun v hvG hvSide ↦ by
            rcases mem_insert.mp (hv₀_sub (mem_sideInfoMessages_iff.mp hvSide)) with h_t | h_a
            · exact hi_tilde_sink v hvG h_t
            · exact (disjoint_left.mp (mem_filter.mp h_a).2 (mem_groupMessages_iff.mpr rfl)
                (mem_nodeMessages_iff.mpr ⟨v, hvG, rfl⟩)).elim)
          (fun u hu hside ↦ by
            have hu_groups : u.rcvr.groups = Absent :=
              eq_of_subset_of_card_le (h_sink_sub_Absent u hu) (by rw [u.rcvr.card_groups, hAbs_eq])
            exact hi_star_notAbs (hu_groups ▸ hi_star_new ▸ mem_sideInfoMessages_iff.mp hside))

/-- Iterated consequence of Lemma 5 (`main.tex` lines 599 and 640): whenever
`maisSize D < s + t` under the hypotheses of Lemma 5, there exists a valid decoding choice `D'`
with `maisSize D' = s + t - 1`. -/
theorem exists_maisSize_eq_pred_of_lt {m s g t : ℕ}
    (hsm : s ≤ m) (ht_gt : (g - 1) * (m - s) < t) (hst_le : s + t ≤ g * (m - s))
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D)
    (hlt : maisSize D < s + t) :
    ∃ D' : Receiver m s → Finset (Fin (m * g)),
      IsDecodingChoice m s g t D' ∧ maisSize D' = s + t - 1 := by
  obtain ⟨k, hk⟩ : ∃ k, s + t - maisSize D - 1 = k := ⟨_, rfl⟩
  induction k generalizing D with
  | zero => exact ⟨D, hD, by omega⟩
  | succ k ih =>
    obtain ⟨D₁, hD₁, _⟩ :=
      lemma5_incrementByOne hsm ht_gt hst_le (Nat.succ_pos (k + 1)) hD (by omega)
    exact ih hD₁ (by omega) (by omega)

/-! ### 4. Absent-group bounds and Corollary 4 repairs / counterexamples -/

/-- Any sink receiver of an `IsMAIS` subgraph `G` has all `s` of its side-information groups
disjoint from `nodeMessages G`. -/
theorem exists_receiver_forall_disjoint_of_isMAIS {m s g t : ℕ}
    (ht : 1 ≤ t) (hsm : s ≤ m)
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D)
    {G : Finset (NodeRep D)} (hG : IsMAIS D G) :
    ∃ r : Receiver m s, ∀ i ∈ r.groups, Disjoint (groupMessages m g i) (nodeMessages G) := by
  rcases isMAIS_iff.mp hG with ⟨hG_dla, hG_card⟩
  have hle : t ≤ G.card := hG_card ▸ le_maisSize_of_isGenDecodingChoice hsm hD.isGenDecodingChoice
  obtain ⟨v, _, hv_sink⟩ := exists_isSink_of_isDistinctLabelAcyclic_nonempty hG_dla
    (Finset.card_pos.mp (by omega))
  exact ⟨v.rcvr, fun i hi ↦ (mem_filter.mp (subset_absent_of_disjoint_sideInfo
    (disjoint_nodeMessages_of_isSink hv_sink) hi)).2⟩

/-- Unconditional lower bound for Corollary 4: every `IsMAIS` subgraph `G` omits at least `s`
groups whenever `1 ≤ t` and `s ≤ m`. -/
theorem le_absentGroupCount_of_isMAIS {m s g t : ℕ}
    (ht : 1 ≤ t) (hsm : s ≤ m)
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D)
    {G : Finset (NodeRep D)} (hG : IsMAIS D G) :
    s ≤ absentGroupCount G := by
  obtain ⟨r, hr⟩ := exists_receiver_forall_disjoint_of_isMAIS ht hsm hD hG
  rw [absentGroupCount_def]
  simpa [r.card_groups] using card_le_card fun i hi ↦ mem_filter.mpr ⟨mem_univ _, hr i hi⟩

/-- Sharp repair of Corollary 4 (`\label{cor:sabsentgroups}`, `main.tex` lines 337--340):
whenever `1 ≤ t`, `s ≤ m`, `IsMAIS D G`, and `g * (m - s - 1) < G.card`, precisely `s` groups
are absent from `G`. -/
theorem absentGroupCount_eq_of_isMAIS_of_gt {m s g t : ℕ}
    (ht : 1 ≤ t) (hsm : s ≤ m)
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D)
    {G : Finset (NodeRep D)} (hG : IsMAIS D G)
    (hgt : g * (m - s - 1) < G.card) :
    absentGroupCount G = s := by
  refine le_antisymm ?_ (le_absentGroupCount_of_isMAIS ht hsm hD hG)
  by_contra hgt_s
  let Absent := univ.filter fun i : Fin m ↦ Disjoint (groupMessages m g i) (nodeMessages G)
  have hAbs_ge : s + 1 ≤ Absent.card := by rw [← absentGroupCount_def G]; omega
  have hsub : nodeMessages G ⊆ (univ \ Absent).biUnion (groupMessages m g) := fun j hj ↦
    mem_biUnion.mpr ⟨msgGroup j, mem_sdiff.mpr ⟨mem_univ _, fun hmem ↦
      disjoint_left.mp (mem_filter.mp hmem).2 (mem_groupMessages_iff.mpr rfl) hj⟩,
      mem_groupMessages_iff.mpr rfl⟩
  have hbi_card : ((univ \ Absent).biUnion (groupMessages m g)).card = g * (m - Absent.card) := by
    rw [card_biUnion (fun _ _ _ _ hne ↦ disjoint_groupMessages hne)]
    simp [card_sdiff_of_subset (subset_univ _), mul_comm]
  have h1 := card_le_card hsub
  rw [(isMAIS_iff.mp hG).1.card_nodeMessages, hbi_card] at h1
  have hmul_le : g * (m - Absent.card) ≤ g * (m - s - 1) := Nat.mul_le_mul_left g (by omega)
  omega

/-- Ungrouped (`g = 1`) counterexample to the unadjusted equality in Corollary 4
(`main.tex` lines 337--340): at `(m, s, g, t) = (4, 1, 1, 1)`, all hypotheses hold and `D`
attains `maisSize D = 2 = s + t`, yet every `IsMAIS D G` omits `2` groups (`≠ 1`). -/
theorem corollary4_counterexample_g1 :
    1 ∈ Icc 1 ((4 * 1 - 1) / 1) ∧ (1 - 1) * (4 - 1) < 1 ∧ 1 + 1 ≤ 1 * (4 - 1) ∧
    ∃ D : Receiver 4 1 → Finset (Fin (4 * 1)),
      IsDecodingChoice 4 1 1 1 D ∧ maisSize D = 2 ∧
      ∀ G : Finset (NodeRep D), IsMAIS D G →
        absentGroupCount G = 2 ∧ absentGroupCount G ≠ 1 := by
  classical
  refine ⟨mem_Icc.mpr (by decide), by decide, by decide, ?_⟩
  let m0 : Fin (4 * 1) := ⟨0, by decide⟩; let m1 : Fin (4 * 1) := ⟨1, by decide⟩
  let g0 : Fin 4 := ⟨0, by decide⟩; let g1 : Fin 4 := ⟨1, by decide⟩
  let g2 : Fin 4 := ⟨2, by decide⟩; let g3 : Fin 4 := ⟨3, by decide⟩
  have hmsg0 : msgGroup m0 = g0 := Fin.ext (by simp [val_msgGroup, m0, g0])
  have hmsg1 : msgGroup m1 = g1 := Fin.ext (by simp [val_msgGroup, m1, g1])
  let D : Receiver 4 1 → Finset (Fin (4 * 1)) := fun r ↦ if g0 ∈ r.groups then {m1} else {m0}
  have hD : IsDecodingChoice 4 1 1 1 D := by
    rw [isDecodingChoice_iff]; intro r; by_cases hr0 : g0 ∈ r.groups
    · have hr_eq : r.groups = {g0} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hr0) (by simp)).symm
      have hm1_ns : m1 ∉ sideInfoMessages 1 r := by
        rw [mem_sideInfoMessages_iff, hr_eq, mem_singleton, hmsg1]; decide
      simp [D, hr0, hm1_ns]
    · have hm0_ns : m0 ∉ sideInfoMessages 1 r := by rwa [mem_sideInfoMessages_iff, hmsg0]
      simp [D, hr0, hm0_ns]
  have hsub_01 : ∀ (G : Finset (NodeRep D)), nodeMessages G ⊆ {m0, m1} := fun G j hj ↦ by
    rcases mem_nodeMessages_iff.mp hj with ⟨v, _, rfl⟩
    have hv := v.mem_choice; dsimp only [D] at hv; split_ifs at hv <;> simp_all [mem_insert]
  let r0 : Receiver 4 1 := ⟨{g0}, card_singleton g0⟩
  let r2 : Receiver 4 1 := ⟨{g2}, card_singleton g2⟩
  let v0 : NodeRep D := ⟨r0, m1, by simp [D, r0, g0]⟩
  let v2 : NodeRep D := ⟨r2, m0, by simp [D, r2, g2, g0]⟩
  have hm1_ne_m0 : m1 ≠ m0 := fun h ↦ absurd (congrArg Fin.val h) (by decide)
  have hne_v : v0 ≠ v2 := fun h ↦ hm1_ne_m0 (congrArg NodeRep.msg h)
  have hG0_dla : IsDistinctLabelAcyclic D {v0, v2} := by
    rw [isDistinctLabelAcyclic_iff]; refine ⟨?_, fun a ha b hb hab ↦ ?_⟩
    · let φ : ((picodDigraph D).induce (↑({v0, v2} : Finset (NodeRep D)) : Set (NodeRep D))).Hom
          ⟨fun a b : Fin 2 ↦ a < b⟩ :=
        ⟨fun x ↦ if x.1 = v0 then 0 else 1, fun {a b} hab ↦ by
          rw [Digraph.induce_adj, picodDigraph_adj, mem_sideInfoMessages_iff] at hab
          rcases (by simpa using a.2 : a.1 = v0 ∨ a.1 = v2) with ha0 | ha2 <;>
            rcases (by simpa using b.2 : b.1 = v0 ∨ b.1 = v2) with hb0 | hb2
          · simp [ha0, hb0, v0, r0, hmsg1, g0, g1] at hab
          · simp [ha0, hb2, hne_v.symm]
          · simp [ha2, hb0, v2, r2, v0, hmsg1, g2, g1] at hab
          · simp [ha2, hb2, v2, r2, hmsg0, g2, g0] at hab⟩
      exact φ.isAcyclic_of_codomain
        (Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ h⟩)
    · rcases (by simpa using ha : a = v0 ∨ a = v2) with rfl | rfl <;>
        rcases (by simpa using hb : b = v0 ∨ b = v2) with rfl | rfl <;>
        simp [v0, v2, hm1_ne_m0, hm1_ne_m0.symm] at hab ⊢
  have hmais_eq : maisSize D = 2 := by
    obtain ⟨G, hG⟩ := exists_isMAIS D; rcases isMAIS_iff.mp hG with ⟨hG_dla, hG_card⟩
    have hle : maisSize D ≤ 2 := by
      rw [← hG_card, ← hG_dla.card_nodeMessages]; exact (card_le_card (hsub_01 G)).trans card_le_two
    exact le_antisymm hle (by simpa [card_pair hne_v] using hG0_dla.card_le_maisSize)
  refine ⟨D, hD, hmais_eq, fun G hG ↦ ?_⟩
  rcases isMAIS_iff.mp hG with ⟨hG_dla, hG_card⟩
  have hnm_eq : nodeMessages G = {m0, m1} := eq_of_subset_of_card_le (hsub_01 G)
    (by rw [hG_dla.card_nodeMessages, hG_card, hmais_eq, card_pair hm1_ne_m0.symm])
  have hfilter : (univ.filter fun i : Fin 4 ↦ Disjoint (groupMessages 4 1 i) (nodeMessages G)) =
      {g2, g3} := by
    ext i; rw [mem_filter, hnm_eq, disjoint_left, mem_insert, mem_singleton]
    simp only [mem_univ, true_and, mem_insert, mem_singleton, not_or]
    have hiff : (∀ x ∈ groupMessages 4 1 i, x ≠ m0 ∧ x ≠ m1) ↔ i ≠ g0 ∧ i ≠ g1 :=
      ⟨fun h ↦ ⟨fun h0 ↦ (h m0 (mem_groupMessages_iff.mpr (h0 ▸ hmsg0))).1 rfl,
        fun h1 ↦ (h m1 (mem_groupMessages_iff.mpr (h1 ▸ hmsg1))).2 rfl⟩,
       fun ⟨h0, h1⟩ x hxG ↦ ⟨fun hxm0 ↦ h0 (mem_groupMessages_iff.mp hxG ▸ hxm0 ▸ hmsg0),
        fun hxm1 ↦ h1 (mem_groupMessages_iff.mp hxG ▸ hxm1 ▸ hmsg1)⟩⟩
    exact hiff.trans (by fin_cases i <;> decide)
  exact ⟨by rw [absentGroupCount_def, hfilter, card_pair (by decide)], by
    rw [absentGroupCount_def, hfilter, card_pair (by decide)]; decide⟩

/-- Grouped (`g = 2`) counterexample to the unadjusted equality in Corollary 4
(`main.tex` lines 337--340): at `(m, s, g, t) = (6, 1, 2, 6)`, all hypotheses hold and `D`
decodes only messages from groups `{0, 1, 2, 3}`, so every `IsMAIS D G` leaves at least `2`
groups absent (`≠ 1`). -/
theorem corollary4_counterexample_g2 :
    1 ∈ Icc 1 ((6 * 2 - 6) / 2) ∧ (2 - 1) * (6 - 1) < 6 ∧ 1 + 6 ≤ 2 * (6 - 1) ∧
    ∃ D : Receiver 6 1 → Finset (Fin (6 * 2)),
      IsDecodingChoice 6 1 2 6 D ∧
      ∀ G : Finset (NodeRep D), IsMAIS D G →
        2 ≤ absentGroupCount G ∧ absentGroupCount G ≠ 1 := by
  classical
  refine ⟨mem_Icc.mpr (by decide), by decide, by decide, ?_⟩
  let I4 : Finset (Fin 6) := {0, 1, 2, 3}; let I3 : Finset (Fin 6) := {0, 1, 2}
  have hI34 : I3 ⊆ I4 := by decide
  let F4 := I4.biUnion (groupMessages 6 2); let F3 := I3.biUnion (groupMessages 6 2)
  have hF4_card : F4.card = 8 := by
    rw [card_biUnion (fun _ _ _ _ hne ↦ disjoint_groupMessages hne),
      sum_congr rfl fun _ _ ↦ card_groupMessages 6 2 _, sum_const, smul_eq_mul]; decide
  have hF3_card : F3.card = 6 := by
    rw [card_biUnion (fun _ _ _ _ hne ↦ disjoint_groupMessages hne),
      sum_congr rfl fun _ _ ↦ card_groupMessages 6 2 _, sum_const, smul_eq_mul]; decide
  let D : Receiver 6 1 → Finset (Fin (6 * 2)) :=
    fun r ↦ if ∃ i ∈ r.groups, i ∈ I4 then F4 \ sideInfoMessages 2 r else F3
  have hD : IsDecodingChoice 6 1 2 6 D := by
    rw [isDecodingChoice_iff]; intro r; by_cases hlt : ∃ i ∈ r.groups, i ∈ I4
    · rcases hlt with ⟨i, hi_mem, hi_I4⟩
      have hr_eq : r.groups = {i} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hi_mem) (by simp)).symm
      have hside_sub : sideInfoMessages 2 r ⊆ F4 := fun j hj ↦
        mem_biUnion.mpr ⟨i, hi_I4, mem_groupMessages_iff.mpr
          (by rw [mem_sideInfoMessages_iff, hr_eq, mem_singleton] at hj; exact hj)⟩
      simp only [D, show ∃ i ∈ r.groups, i ∈ I4 from ⟨i, hi_mem, hi_I4⟩, ↓reduceIte]
      exact ⟨disjoint_sdiff_self_left, by
        rw [card_sdiff_of_subset hside_sub, hF4_card, card_sideInfoMessages]⟩
    · simp only [D, hlt, ↓reduceIte]
      refine ⟨disjoint_left.mpr fun j hjF3 hjSide ↦ ?_, hF3_card⟩
      rcases mem_biUnion.mp hjF3 with ⟨i, hi_I3, hj_grp⟩
      exact hlt ⟨i, mem_groupMessages_iff.mp hj_grp ▸ mem_sideInfoMessages_iff.mp hjSide,
        hI34 hi_I3⟩
  refine ⟨D, hD, fun G _ ↦ ?_⟩
  have hsub_F4 : nodeMessages G ⊆ F4 := fun j hj ↦ by
    rcases mem_nodeMessages_iff.mp hj with ⟨v, _, rfl⟩
    have hv := v.mem_choice; dsimp only [D] at hv; split_ifs at hv
    · exact sdiff_subset hv
    · exact biUnion_subset_biUnion_of_subset_left _ hI34 hv
  have hsub : ({4, 5} : Finset (Fin 6)) ⊆
      univ.filter fun i : Fin 6 ↦ Disjoint (groupMessages 6 2 i) (nodeMessages G) := by
    intro i hi; refine mem_filter.mpr ⟨mem_univ _, disjoint_left.mpr fun j hjGrp hjNode ↦ ?_⟩
    rcases mem_biUnion.mp (hsub_F4 hjNode) with ⟨k, hk_I4, hj_k⟩
    have hik : i = k := (mem_groupMessages_iff.mp hjGrp).symm.trans (mem_groupMessages_iff.mp hj_k)
    have hk45 : k ≠ 4 ∧ k ≠ 5 := by revert hk_I4; fin_cases k <;> decide
    rcases mem_insert.mp hi with rfl | hi5
    · exact hk45.1 hik.symm
    · exact hk45.2 (hik.symm.trans (mem_singleton.mp hi5))
  have hge : 2 ≤ absentGroupCount G := by
    rw [absentGroupCount_def]; have hle := card_le_card hsub; rwa [card_pair (by decide)] at hle
  exact ⟨hge, by omega⟩

end Papers.arxiv_2405_07151
