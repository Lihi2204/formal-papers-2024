module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Guanghui Wang,
   "Vertex‐Distinguishing and Sum‐Distinguishing Edge Coloring of Regular Graphs",
   arXiv:2412.05352v2, https://arxiv.org/abs/2412.05352, DOI: https://doi.org/10.1002/jgt.70049.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05352.BipartiteParity
public import Papers.arxiv_2412_05352.MultifanShift

/-!
# Multifan Precoloring Extension Theorem (`\label{lem2.2}`)

This module completes under standard Lean axioms the double-counting proof of Lemma 2.6
(`\label{lem2.2}`) of Gao, Shan, and Wang (`arXiv:2412.05352v2`) from Claims 1 and 2
(`MultifanShift.lean`), both for finite loopless multigraphs that are simple outside the precolored
edge set `E_Q` (used directly on `G*_{A,B}` in Section 3, Step 2) and for finite simple graphs
`Q ≤ G`.

## Main declarations

- `Papers.«arxiv-2412.05352».exists_extension_edgeColoring_of_simple_outside`: multigraph
  precoloring extension theorem (`\label{lem2.2}`).
- `Papers.«arxiv-2412.05352».exists_extension_isEdgeKColoring`: simple-graph precoloring extension
  theorem (`\label{lem2.2}`).

## Source correspondence

- `arxiv.tex`, Section 2, `\label{lem2.2}` (Eqs. `\label{eq0}` and
  `\label{eq01}`), and Section 3, Step 2.
-/

public section

namespace Papers.arxiv_2412_05352

open Finset Set SimpleGraph
open scoped Graph

/-! ### 1. Multigraph Precoloring Extension (`\label{lem2.2}`) -/

section MultigraphExtension

variable {α β κ : Type*}

private noncomputable def missingFinset [Fintype κ] (G : Graph α β) (φ : E(G) → Option κ)
    (z : α) : Finset κ := by classical exact Finset.univ.filter fun a : κ ↦ IsFree G φ z a

private lemma mem_missingFinset [Fintype κ] {G : Graph α β} {φ : E(G) → Option κ} {z : α}
    {a : κ} : a ∈ missingFinset G φ z ↔ IsFree G φ z a := by classical simp [missingFinset]

private noncomputable def incColoredFinset (G : Graph α β) [Fintype E(G)]
    (φ : E(G) → Option κ) (z : α) : Finset E(G) := by
  classical exact Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 z ∧ (φ e).isSome

private lemma card_missingFinset_add_card_incColoredFinset {G : Graph α β} [Fintype κ]
    [Fintype E(G)] {E_Q : Finset E(G)} {c₀ : E_Q → κ} {φ : E(G) → Option κ}
    (hφ : IsProperExt G E_Q c₀ φ) (z : α) :
    (missingFinset G φ z).card + (incColoredFinset G φ z).card = Fintype.card κ := by
  classical
  let used : Finset κ := Finset.univ.filter fun a : κ ↦ ¬ IsFree G φ z a
  have hpart : (missingFinset G φ z).card + used.card = Fintype.card κ := by
    simpa [missingFinset, used, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset κ))
        (p := fun a ↦ IsFree G φ z a)
  have hbij : (incColoredFinset G φ z).card = used.card :=
    Finset.card_bij (fun e he ↦ (φ e).get (Finset.mem_filter.mp he).2.2)
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hf ↦
        isFree_iff.mp hf e (Finset.mem_filter.mp he).2.1
          (Option.some_get (Finset.mem_filter.mp he).2.2).symm⟩)
      (fun e₁ he₁ e₂ he₂ heq ↦ (isProperExt_iff.mp hφ).1 e₁ e₂ z _
        (Finset.mem_filter.mp he₁).2.1 (Finset.mem_filter.mp he₂).2.1
        (Option.some_get (Finset.mem_filter.mp he₁).2.2).symm
        (heq ▸ (Option.some_get (Finset.mem_filter.mp he₂).2.2).symm))
      fun a ha ↦ by
        have hnot : ¬ IsFree G φ z a := (Finset.mem_filter.mp ha).2
        rw [isFree_iff] at hnot; push Not at hnot
        obtain ⟨e, hinc, hcol⟩ := hnot
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc, by simp [hcol]⟩, by simp [hcol]⟩
  rw [hbij, hpart]

private lemma card_incColoredFinset_le (G : Graph α β) [Finite V(G)] [Fintype E(G)]
    (φ : E(G) → Option κ) (z : α) : (incColoredFinset G φ z).card ≤ G.maxIncidenceCount := by
  classical
  refine (Finset.card_le_card fun e he ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩).trans ?_
  rw [G.card_filter_inc_eq_incidenceCount z]; exact G.incidenceCount_le_maxIncidenceCount z

private lemma card_incColoredFinset_add_one_le (G : Graph α β) [Finite V(G)] [Fintype E(G)]
    (φ : E(G) → Option κ) {z : α} {e₀ : E(G)} (hinc : G.Inc e₀.1 z) (hnone : φ e₀ = none) :
    (incColoredFinset G φ z).card + 1 ≤ G.maxIncidenceCount := by
  classical
  let allInc : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 z
  have hsub : incColoredFinset G φ z ⊆ allInc.erase e₀ := fun e he ↦ by
    obtain ⟨he_inc, he_some⟩ := (Finset.mem_filter.mp he).2
    refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_inc⟩⟩
    rw [h, hnone] at he_some; simp at he_some
  have hle := Finset.card_le_card hsub
  have her := Finset.card_erase_add_one (s := allInc)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩)
  have hall : allInc.card ≤ G.maxIncidenceCount := by
    dsimp [allInc]; rw [G.card_filter_inc_eq_incidenceCount z]
    exact G.incidenceCount_le_maxIncidenceCount z
  omega

/-- Multigraph precoloring extension theorem: given a finite loopless multigraph `G`, a precolored
edge finset `E_Q` outside which `G` has no parallel edges, vertex degree in `E_Q` at most `c ≥ 1`,
and a proper `κ`-coloring `c₀` of `E_Q` in which each color appears at most `m ≥ 1` times, if
`G.maxIncidenceCount + 4 * c * m - 1 ≤ Fintype.card κ`, then `c₀` extends to a proper edge coloring
`col : G.EdgeColoring κ` of `G`. -/
theorem exists_extension_edgeColoring_of_simple_outside {α β κ : Type*} [Fintype κ]
    [DecidableEq κ] (G : Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (E_Q : Finset E(G)) {c m : ℕ} (hc : 1 ≤ c) (hm : 1 ≤ m) (c₀ : E_Q → κ)
    (hSimpleOut : ∀ e₁ e₂ : E(G), e₁ ∉ E_Q → e₂ ∉ E_Q →
      ∀ x y : α, G.IsLink e₁.1 x y → G.IsLink e₂.1 x y → e₁ = e₂)
    (hdegQ : ∀ u ∈ V(G), (by classical exact (E_Q.filter fun e ↦ G.Inc e.1 u).card) ≤ c)
    (hproperQ : ∀ e₁ e₂ : E_Q, ∀ u : α, e₁ ≠ e₂ →
      G.Inc e₁.1.1 u → G.Inc e₂.1.1 u → c₀ e₁ ≠ c₀ e₂)
    (hmultQ : ∀ a : κ, (Finset.univ.filter fun e : E_Q ↦ c₀ e = a).card ≤ m)
    (hcardκ : G.maxIncidenceCount + 4 * c * m - 1 ≤ Fintype.card κ) :
    ∃ col : G.EdgeColoring κ, ∀ e : E_Q, col e.1 = c₀ e := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let φ_init : E(G) → Option κ := fun e ↦ if he : e ∈ E_Q then some (c₀ ⟨e, he⟩) else none
  have hφ_init : IsProperExt G E_Q c₀ φ_init := isProperExt_iff.mpr
    ⟨fun e₁ e₂ x a h₁ h₂ hc₁ hc₂ ↦ by
      by_cases he₁ : e₁ ∈ E_Q <;> by_cases he₂ : e₂ ∈ E_Q
      · simp only [φ_init, he₁, he₂, ↓reduceDIte, Option.some.injEq] at hc₁ hc₂
        by_contra hne
        exact hproperQ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ x (fun h ↦ hne (congrArg Subtype.val h)) h₁ h₂
          (hc₁.trans hc₂.symm)
      · simp [φ_init, he₂] at hc₂
      · simp [φ_init, he₁] at hc₁
      · simp [φ_init, he₁] at hc₁,
    fun e ↦ by simp [φ_init, e.2]⟩
  have hcnt_le_card (ψ : E(G) → Option κ) : coloredCount G ψ ≤ Fintype.card E(G) := by
    rw [coloredCount_def]; exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  let S_cnt : Finset ℕ := (Finset.range (Fintype.card E(G) + 1)).filter fun n ↦
    ∃ ψ, IsProperExt G E_Q c₀ ψ ∧ coloredCount G ψ = n
  have hS_ne : S_cnt.Nonempty := ⟨coloredCount G φ_init, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hcnt_le_card φ_init)), φ_init, hφ_init, rfl⟩⟩
  obtain ⟨φ, hφ_prop, hφ_cnt⟩ := (Finset.mem_filter.mp (Finset.max'_mem S_cnt hS_ne)).2
  have hmax : IsMaxExt G E_Q c₀ φ := isMaxExt_iff.mpr ⟨hφ_prop, fun ψ hψ ↦ by
    rw [hφ_cnt]
    exact Finset.le_max' S_cnt (coloredCount G ψ) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hcnt_le_card ψ)), ψ, hψ, rfl⟩)⟩
  have hmax_prop := (isMaxExt_iff.mp hmax).1
  by_cases htot : ∀ e : E(G), (φ e).isSome
  · let col : G.EdgeColoring κ := Graph.EdgeColoring.mk (fun e ↦ (φ e).get (htot e))
      fun {e f} {x} hef hex hfx hce ↦ hef <|
        (isProperExt_iff.mp hmax_prop).1 e f x _ hex hfx (Option.some_get (htot e)).symm
          (hce ▸ (Option.some_get (htot f)).symm)
    refine ⟨col, fun e ↦ ?_⟩
    rw [show col e.1 = (φ e.1).get (htot e.1) from congrFun (Graph.EdgeColoring.coe_mk _ _) e.1]
    exact Option.some.inj ((Option.some_get (htot e.1)).trans ((isProperExt_iff.mp hmax_prop).2 e))
  push Not at htot
  obtain ⟨e₀, he₀_not_some⟩ := htot
  have he₀_none : φ e₀ = none := by
    cases h : φ e₀ with
    | none => rfl
    | some _ => exact False.elim (he₀_not_some (by rw [h]; rfl))
  have he₀_out : e₀ ∉ E_Q := fun he₀Q ↦ by
    have := (isProperExt_iff.mp hmax_prop).2 ⟨e₀, he₀Q⟩; simp [he₀_none] at this
  obtain ⟨u, v, he₀_link⟩ := G.exists_isLink_of_mem_edgeSet e₀.2
  obtain ⟨F₁, hF₁, hF₁_0, hF₁_max⟩ := exists_max_isMultifanOut he₀_out he₀_link he₀_none
  have hF₁_iff := isMultifanOut_iff.mp hF₁
  let ℓ := Fintype.card κ
  let Δ := G.maxIncidenceCount
  have h4cm : 4 ≤ 4 * c * m := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right 4 (Nat.mul_pos hc hm)
  have hΔ_le_ℓ : Δ + (4 * c * m - 1) ≤ ℓ := by change _ ≤ Fintype.card κ; omega
  have hdeg_u_succ : (incColoredFinset G φ u).card + 1 ≤ Δ :=
    card_incColoredFinset_add_one_le G φ he₀_link.inc_left he₀_none
  have hdeg_v_succ : (incColoredFinset G φ v).card + 1 ≤ Δ :=
    card_incColoredFinset_add_one_le G φ he₀_link.inc_right he₀_none
  have hmiss_u_eq := card_missingFinset_add_card_incColoredFinset hmax_prop u
  have hmiss_v_eq := card_missingFinset_add_card_incColoredFinset hmax_prop v
  have hfree_u_ex : ∃ α_col : κ, IsFree G φ u α_col := by
    have hpos : 0 < (missingFinset G φ u).card := by
      change (missingFinset G φ u).card + _ = ℓ at hmiss_u_eq; omega
    obtain ⟨α_col, hmem⟩ := Finset.card_pos.mp hpos
    exact ⟨α_col, mem_missingFinset.mp hmem⟩
  let B : Finset κ :=
    (Finset.univ : Finset (Fin F₁.length)).biUnion fun i ↦ missingFinset G φ F₁[i].2
  have hsum_le_B : ∑ i : Fin F₁.length, (missingFinset G φ F₁[i].2).card ≤
      (4 * m - 1) * B.card := by
    let pairs : Finset (Fin F₁.length × κ) :=
      Finset.univ.biUnion fun i : Fin F₁.length ↦
        (missingFinset G φ F₁[i].2).map ⟨fun γ ↦ (i, γ), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hpairs_lhs : pairs.card = ∑ i : Fin F₁.length, (missingFinset G φ F₁[i].2).card := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.card_map _
      · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun p hpi hpj ↦ hij ?_
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hpi; obtain ⟨_, _, h2⟩ := Finset.mem_map.mp hpj
        exact (Prod.mk.inj h2).1.symm
    have hpairs_rhs : pairs.card =
        ∑ γ ∈ B, (Finset.univ.filter fun i : Fin F₁.length ↦ IsFree G φ F₁[i].2 γ).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := B) fun p hp ↦ by
        obtain ⟨i, _, hp'⟩ := Finset.mem_biUnion.mp hp; obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp hp'
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hγ⟩]
      refine Finset.sum_congr rfl fun γ _ ↦ Finset.card_bij (fun p _ ↦ p.1)
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq
          ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
        fun i hi ↦ ⟨(i, γ), Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_map.mpr ⟨γ, mem_missingFinset.mpr (Finset.mem_filter.mp hi).2, rfl⟩⟩,
          rfl⟩, rfl⟩
      obtain ⟨hp_mem, rfl⟩ := Finset.mem_filter.mp hp
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp_mem
      obtain ⟨δ, hδ, heq⟩ := Finset.mem_map.mp hj; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_missingFinset.mp hδ⟩
    rw [← hpairs_lhs, hpairs_rhs]
    calc ∑ γ ∈ B, (Finset.univ.filter fun i : Fin F₁.length ↦ IsFree G φ F₁[i].2 γ).card
        ≤ ∑ _γ ∈ B, (4 * m - 1) := Finset.sum_le_sum fun γ _ ↦ by
            simpa using claim2_card_filter_free_le G hm hmultQ hmax hF₁ hfree_u_ex γ
      _ = (4 * m - 1) * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hF₁_pos : 0 < F₁.length := List.length_pos_of_ne_nil hF₁_iff.2.2.1
  let i₀ : Fin F₁.length := ⟨0, hF₁_pos⟩
  let t : ℕ := F₁.length - 1
  have hsum_lb : (ℓ - Δ + 1) + t * (ℓ - Δ) ≤
      ∑ i : Fin F₁.length, (missingFinset G φ F₁[i].2).card := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0_eq : F₁[i₀].2 = v := by simpa [i₀] using congrArg Prod.snd hF₁_0
    have h0_ge : ℓ - Δ + 1 ≤ (missingFinset G φ F₁[i₀].2).card := by
      rw [h0_eq]; change (missingFinset G φ v).card + _ = ℓ at hmiss_v_eq; omega
    have hrest_ge : t * (ℓ - Δ) ≤
        ∑ i ∈ Finset.univ.erase i₀, (missingFinset G φ F₁[i].2).card := by
      calc t * (ℓ - Δ)
          = ∑ _i ∈ (Finset.univ : Finset (Fin F₁.length)).erase i₀, (ℓ - Δ) := by
            simp [t, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, (missingFinset G φ F₁[i].2).card :=
            Finset.sum_le_sum fun i _ ↦ by
              have h1 := card_missingFinset_add_card_incColoredFinset hmax_prop F₁[i].2
              have h2 := card_incColoredFinset_le G φ F₁[i].2
              change _ + _ = ℓ at h1; change _ ≤ Δ at h2; omega
    omega
  let fanEdges : Finset E(G) :=
    ((Finset.univ : Finset (Fin F₁.length)).erase i₀).image fun i ↦ F₁[i].1
  let qIncEdges : Finset E(G) := E_Q.filter fun e ↦ G.Inc e.1 u
  have hfan_card : fanEdges.card ≤ t := Finset.card_image_le.trans
    (by simp [t, Finset.card_erase_of_mem (Finset.mem_univ i₀)])
  have hqInc_card : qIncEdges.card ≤ c := by simpa [qIncEdges] using hdegQ u he₀_link.left_mem
  have hB_le_tc : B.card ≤ t + c := by
    let cand : Finset E(G) := (fanEdges ∪ qIncEdges).filter fun e ↦ (φ e).isSome
    have hcand_some : ∀ e : {e // e ∈ cand}, (φ e.1).isSome := fun e ↦
      (Finset.mem_filter.mp e.2).2
    have hsub : B ⊆ cand.attach.image (fun e ↦ (φ e.1).get (hcand_some e)) := by
      intro γ hγB
      obtain ⟨j, _, hγj_mem⟩ := Finset.mem_biUnion.mp hγB
      have hγj : IsFree G φ F₁[j].2 γ := mem_missingFinset.mp hγj_mem
      have hnot_u : ¬ IsFree G φ u γ :=
        fun huγ ↦ claim1_not_both_free G hmax hF₁ j γ ⟨huγ, hγj⟩
      rw [isFree_iff] at hnot_u; push Not at hnot_u
      obtain ⟨e, he_inc, he_col⟩ := hnot_u
      have he_fq : e ∈ fanEdges ∪ qIncEdges := by
        by_cases heQ : e ∈ E_Q
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heQ, he_inc⟩)
        · obtain ⟨z, hlz⟩ := he_inc
          have hz_mem : z ∈ F₁.map Prod.snd := by
            by_contra hz_not
            let F' := F₁ ++ [(e, z)]
            have hF'ne : F' ≠ [] := List.append_ne_nil_of_right_ne_nil F₁ (List.cons_ne_nil _ _)
            have hF' : IsMultifanOut G E_Q φ u F' := isMultifanOut_iff.mpr
              ⟨by
                rw [List.map_append, List.map_singleton]
                refine List.nodup_append.2 ⟨hF₁_iff.1, List.nodup_singleton z,
                  fun x hx y hy hxy ↦ ?_⟩
                subst hxy; rw [List.mem_singleton.1 hy] at hx; exact hz_not hx,
              fun q hq ↦ (List.mem_append.1 hq).elim (hF₁_iff.2.1 q)
                fun hq' ↦ List.mem_singleton.1 hq' ▸ ⟨heQ, hlz⟩,
              hF'ne,
              fun _ ↦ by simpa [F', List.getElem_append_left hF₁_pos] using
                hF₁_iff.2.2.2.1 hF₁_iff.2.2.1,
              fun s hs hs0 ↦ by
                rw [List.length_append, List.length_singleton] at hs
                by_cases hsl : s < F₁.length
                · obtain ⟨p, hps, a, hac, haf⟩ := hF₁_iff.2.2.2.2 s hsl hs0
                  exact ⟨p, hps, a, by simpa [F', List.getElem_append_left hsl] using hac,
                    by simpa [F', List.getElem_append_left (lt_trans hps hsl)] using haf⟩
                · have hs_eq : s = F₁.length := by omega
                  subst hs_eq
                  refine ⟨j.1, j.2, γ, by simp [F', he_col], ?_⟩
                  simpa [F', List.getElem_append_left j.2] using hγj⟩
            have hle :=
              hF₁_max F' hF' (by simpa [F', List.getElem_append_left hF₁_pos] using hF₁_0)
            simp [F'] at hle
          obtain ⟨q, hqF, hqz⟩ := List.mem_map.1 hz_mem
          obtain ⟨k, hk, hFk⟩ := List.getElem_of_mem hqF
          obtain ⟨hk_out, hk_link⟩ := hF₁_iff.2.1 (F₁[k]'hk) (List.getElem_mem _)
          have hk_z : (F₁[k]'hk).2 = z := by rw [hFk, hqz]
          have he_eq : e = (F₁[k]'hk).1 :=
            hSimpleOut e (F₁[k]'hk).1 heQ hk_out u z hlz (hk_z ▸ hk_link)
          have hk_ne_0 : (⟨k, hk⟩ : Fin F₁.length) ≠ i₀ := fun hk0 ↦ by
            have h0_edge : F₁[i₀].1 = e₀ := by simpa [i₀] using congrArg Prod.fst hF₁_0
            have : e = e₀ := by rw [he_eq]; exact (congrArg (fun idx ↦ F₁[idx].1) hk0).trans h0_edge
            rw [this, he₀_none] at he_col; simp at he_col
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨⟨k, hk⟩, Finset.mem_erase.mpr ⟨hk_ne_0, Finset.mem_univ _⟩, he_eq.symm⟩)
      have he_cand : e ∈ cand := Finset.mem_filter.mpr ⟨he_fq, by simp [he_col]⟩
      exact Finset.mem_image.mpr ⟨⟨e, he_cand⟩, Finset.mem_attach _ _, by simp [he_col]⟩
    calc B.card
        ≤ (cand.attach.image _).card := Finset.card_le_card hsub
      _ ≤ cand.attach.card := Finset.card_image_le
      _ = cand.card := Finset.card_attach
      _ ≤ (fanEdges ∪ qIncEdges).card := Finset.card_filter_le _ _
      _ ≤ fanEdges.card + qIncEdges.card := Finset.card_union_le _ _
      _ ≤ t + c := Nat.add_le_add hfan_card hqInc_card
  have hineq1 : (ℓ - Δ + 1) + t * (ℓ - Δ) ≤ (4 * m - 1) * (t + c) :=
    (hsum_lb.trans hsum_le_B).trans (Nat.mul_le_mul_left (4 * m - 1) hB_le_tc)
  have h4m_le_4cm : 4 * m ≤ 4 * c * m := by
    calc 4 * m = 4 * (1 * m) := by rw [one_mul]
      _ ≤ 4 * (c * m) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right m hc)
      _ = 4 * c * m := (Nat.mul_assoc 4 c m).symm
  have := Nat.mul_le_mul_left t (by omega : 4 * c * m - 1 ≤ ℓ - Δ)
  have := Nat.mul_le_mul_left t (by omega : 4 * m - 1 ≤ 4 * c * m - 1)
  have : (4 * m - 1) * (t + c) = t * (4 * m - 1) + (4 * c * m - c) := by
    rw [Nat.mul_add, mul_comm (4 * m - 1) t, Nat.sub_mul (4 * m) 1 c, one_mul,
      Nat.mul_assoc 4 m c, Nat.mul_comm m c, ← Nat.mul_assoc]
  omega

end MultigraphExtension

/-! ### 2. Simple-Graph Precoloring Extension (`\label{lem2.2}`) -/

section SimpleExtension

/-- Simple-graph precoloring extension theorem: given a finite simple graph `G`, a subgraph `Q ≤ G`
of maximum degree at most `c ≥ 1`, and a proper edge-`k`-coloring `φ₀` of `Q` in which each color
in `Set.Icc 1 k` is used on at most `m ≥ 1` edges, `φ₀` extends to a proper
edge-`max k (G.maxDegree + 4 * c * m - 1)`-coloring of `G`. -/
theorem exists_extension_isEdgeKColoring {V : Type*} [Fintype V] {G Q : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel Q.Adj] (hQG : Q ≤ G) {k c m : ℕ}
    (hc : 1 ≤ c) (hm : 1 ≤ m) (hΔQ : Q.maxDegree ≤ c)
    {φ₀ : Q.EdgeLabeling ℕ} (hφ₀ : Q.IsEdgeKColoring k φ₀)
    (hmult : ∀ i ∈ Set.Icc 1 k, (φ₀ ⁻¹' {i}).ncard ≤ m) :
    ∃ φ : G.EdgeLabeling ℕ,
      G.IsEdgeKColoring (max k (G.maxDegree + 4 * c * m - 1)) φ ∧
      ∀ ⦃u v : V⦄ (h : Q.Adj u v), φ.get u v (hQG h) = φ₀.get u v h := by
  classical
  let L : ℕ := max k (G.maxDegree + 4 * c * m - 1)
  have hkL : k ≤ L := le_max_left _ _
  have hΔL : G.maxDegree + 4 * c * m - 1 ≤ L := le_max_right _ _
  have _ : (Graph.ofSimpleGraph G).Loopless := ⟨fun e x h ↦ by
    change (Graph.ofSimpleGraph G).IsLink e x x at h; rw [Graph.ofSimpleGraph_isLink] at h
    have h2 := h.2; rw [h.1] at h2; exact G.loopless.irrefl x h2⟩
  have _ : Finite V(Graph.ofSimpleGraph G) :=
    Set.finite_coe_iff.mpr (by rw [Graph.vertexSet_ofSimpleGraph G]; exact Set.finite_univ)
  have _ : Finite E(Graph.ofSimpleGraph G) := by
    rw [Graph.edgeSet_ofSimpleGraph G]; exact Set.Finite.to_subtype (Set.toFinite G.edgeSet)
  let _ : Fintype E(Graph.ofSimpleGraph G) := Fintype.ofFinite E(Graph.ofSimpleGraph G)
  let E_Q : Finset E(Graph.ofSimpleGraph G) :=
    Finset.univ.filter fun e : E(Graph.ofSimpleGraph G) ↦ e.1 ∈ Q.edgeSet
  let c₀ : E_Q → Fin L := fun e ↦ ⟨φ₀ ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩ - 1, by
    have := hφ₀.one_le ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩
    have := hφ₀.le ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩; omega⟩
  have hSimpleOut : ∀ e₁ e₂ : E(Graph.ofSimpleGraph G), e₁ ∉ E_Q → e₂ ∉ E_Q →
      ∀ x y : V, (Graph.ofSimpleGraph G).IsLink e₁.1 x y →
        (Graph.ofSimpleGraph G).IsLink e₂.1 x y → e₁ = e₂ :=
    fun _ _ _ _ _ _ h₁ h₂ ↦ Subtype.ext <| by
      rw [Graph.ofSimpleGraph_isLink] at h₁ h₂; exact h₁.1.trans h₂.1.symm
  have hdegQ : ∀ u ∈ V(Graph.ofSimpleGraph G),
      (E_Q.filter fun e ↦ (Graph.ofSimpleGraph G).Inc e.1 u).card ≤ c := fun u _ ↦ by
    let mkEdge : {w // w ∈ Q.neighborFinset u} → E(Graph.ofSimpleGraph G) := fun w ↦
      ⟨s(u, w.1), by
        rw [Graph.edgeSet_ofSimpleGraph G]; exact hQG ((Q.mem_neighborFinset u w.1).mp w.2)⟩
    have hsub : (E_Q.filter fun e ↦ (Graph.ofSimpleGraph G).Inc e.1 u) ⊆
        (Q.neighborFinset u).attach.image mkEdge := fun e he ↦ by
      obtain ⟨heQ_mem, hinc⟩ := Finset.mem_filter.mp he
      have heQ : e.1 ∈ Q.edgeSet := (Finset.mem_filter.mp heQ_mem).2
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp ((Graph.inc_ofSimpleGraph G).mp hinc).2
      exact Finset.mem_image.mpr ⟨⟨w, (Q.mem_neighborFinset u w).mpr (by rwa [hw] at heQ)⟩,
        Finset.mem_attach _ _, Subtype.ext hw.symm⟩
    calc (E_Q.filter fun e ↦ (Graph.ofSimpleGraph G).Inc e.1 u).card
        ≤ ((Q.neighborFinset u).attach.image mkEdge).card := Finset.card_le_card hsub
      _ ≤ (Q.neighborFinset u).attach.card := Finset.card_image_le
      _ = Q.degree u := by rw [Finset.card_attach, Q.card_neighborFinset_eq_degree u]
      _ ≤ c := (Q.degree_le_maxDegree u).trans hΔQ
  have hproperQ : ∀ e₁ e₂ : E_Q, ∀ u : V, e₁ ≠ e₂ →
      (Graph.ofSimpleGraph G).Inc e₁.1.1 u → (Graph.ofSimpleGraph G).Inc e₂.1.1 u →
        c₀ e₁ ≠ c₀ e₂ := fun e₁ e₂ u hne h₁ h₂ hcol ↦ by
    rw [Graph.inc_ofSimpleGraph G] at h₁ h₂
    let q₁ : Q.edgeSet := ⟨e₁.1.1, (Finset.mem_filter.mp e₁.2).2⟩
    let q₂ : Q.edgeSet := ⟨e₂.1.1, (Finset.mem_filter.mp e₂.2).2⟩
    have hq_ne : q₁ ≠ q₂ := fun h ↦
      hne (Subtype.ext (Subtype.ext (congrArg Subtype.val h : q₁.1 = q₂.1)))
    have hadj : Q.lineGraph.Adj q₁ q₂ :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hq_ne, u, h₁.2, h₂.2⟩
    have hv : φ₀ q₁ - 1 = φ₀ q₂ - 1 := congrArg Fin.val hcol
    have := hφ₀.one_le q₁; have := hφ₀.one_le q₂
    exact hφ₀.isProperEdgeColoring hadj (by omega)
  have hmultQ : ∀ a : Fin L, (Finset.univ.filter fun e : E_Q ↦ c₀ e = a).card ≤ m := fun a ↦ by
    by_cases hak : a.1 + 1 ≤ k
    · have _ : Finite Q.edgeSet := Set.toFinite Q.edgeSet
      let toQE (e : E_Q) : Q.edgeSet := ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩
      rw [← Set.ncard_coe_finset]
      refine (Set.ncard_le_ncard_of_injOn toQE (fun e he ↦ ?_)
        (fun e₁ _ e₂ _ h ↦ Subtype.ext (Subtype.ext
          (congrArg Subtype.val h : (toQE e₁).1 = (toQE e₂).1)))
        (Set.toFinite (φ₀ ⁻¹' {a.1 + 1}))).trans (hmult (a.1 + 1) ⟨by omega, hak⟩)
      have hv : φ₀ (toQE e) - 1 = a.1 :=
        congrArg Fin.val (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      have := hφ₀.one_le (toQE e); change φ₀ (toQE e) = a.1 + 1; omega
    · have hemp : (Finset.univ.filter fun e : E_Q ↦ c₀ e = a) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
          have hv : φ₀ ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩ - 1 = a.1 :=
            congrArg Fin.val (Finset.mem_filter.mp he).2
          have := hφ₀.one_le ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩
          have := hφ₀.le ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩; omega
      rw [hemp, Finset.card_empty]; exact Nat.zero_le m
  have hmaxInc_le : (Graph.ofSimpleGraph G).maxIncidenceCount ≤ G.maxDegree := by
    rw [(Graph.ofSimpleGraph G).maxIncidenceCount_le_iff]
    intro x _; rw [Graph.incidenceCount_ofSimpleGraph]; exact G.degree_le_maxDegree x
  have hcardκ :
      (Graph.ofSimpleGraph G).maxIncidenceCount + 4 * c * m - 1 ≤ Fintype.card (Fin L) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨col, hcol_ext⟩ :=
    exists_extension_edgeColoring_of_simple_outside (Graph.ofSimpleGraph G) E_Q hc hm c₀
      hSimpleOut (fun u hu ↦ by
        have hflt : (by classical exact (E_Q.filter fun e ↦ (Graph.ofSimpleGraph G).Inc e.1 u)) =
            (E_Q.filter fun e ↦ (Graph.ofSimpleGraph G).Inc e.1 u) := by ext; simp
        rw [hflt]; exact hdegQ u hu) hproperQ hmultQ hcardκ
  refine ⟨edgeLabelingOfMultigraphColoring col,
    isEdgeKColoring_edgeLabelingOfMultigraphColoring col, fun u v hadjQ ↦ ?_⟩
  let eg : E(Graph.ofSimpleGraph G) :=
    (Graph.ofSimpleGraphEdgeSetEquiv G).symm ⟨s(u, v), hQG hadjQ⟩
  have heg_val : eg.1 = s(u, v) :=
    Graph.coe_ofSimpleGraphEdgeSetEquiv_symm_apply G ⟨s(u, v), hQG hadjQ⟩
  have heg_Q : eg ∈ E_Q := Finset.mem_filter.mpr ⟨Finset.mem_univ eg, by rw [heg_val]; exact hadjQ⟩
  have hce := congrArg Fin.val (hcol_ext ⟨eg, heg_Q⟩)
  dsimp [c₀] at hce
  rw [show (⟨eg.1, (Finset.mem_filter.mp heg_Q).2⟩ : Q.edgeSet) = ⟨s(u, v), hadjQ⟩ from
    Subtype.ext heg_val] at hce
  have := hφ₀.one_le ⟨s(u, v), hadjQ⟩
  rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq, edgeLabelingOfMultigraphColoring_apply]
  change (col eg).1 + 1 = φ₀ ⟨s(u, v), hadjQ⟩; omega

end SimpleExtension

end Papers.arxiv_2412_05352
