module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Paluch, Mateusz Wasylkiewicz,
   "Clique-free t-matchings in degree-bounded graphs", arXiv:2405.00429 (v1),
   https://arxiv.org/abs/2405.00429v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00429.SpeedupPartition

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Extreme-Matching Speed-Up via Vertex-Role Partitioning

This module formalizes Subsection 6.1 of Paluch and Wasylkiewicz (`arXiv:2405.00429v1`,
`running.tex:27-51`): partitioning the edges of the vertex-splitting substitute multigraph
$\hat{G} = \mathrm{substituteGraph}(\mathrm{addedPathGraph}(G', l, b), b^*)$ across vertex roles
(`GadgetRole.orig`, `GadgetRole.sub`, `GadgetRole.glob`) and added paths to construct an extreme
matching $M_1$ with $\mathcal{O}(n)$ unmatched vertices and $\mathcal{O}(n)$ augmentation phases,
yielding the $\mathcal{O}(\min\{nm \log n, n^3\})$ Gabow weighted matching bound. All results are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_00429.exists_speedup_extreme_matching`.

## Source correspondence

`running.tex` (`lines 27-51`, Subsection 6.1) (`arXiv:2405.00429v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00429

open SimpleGraph Graph Finset
open scoped Graph

section ExtremeMatchingSpeedup

variable {α β : Type*}

private lemma speedup_unmatchedCount_le {G' : Graph α β} [Fintype V(G')]
    [Fintype G'.edgeSet] (l b : V(G') → ℕ) (w' : E(G') → ℝ) (role : V(G') → GadgetRole)
    (hcap : ∀ v : V(G'), l v ≤ b v ∧ b v ≤ G'.incidenceCount v.1)
    (hsub_tight : ∀ v : V(G'), role v = .sub → l v = b v)
    (hglob_tight : ∀ v : V(G'), role v = .glob → l v = b v)
    (hneg_ends : ∀ e : E(G'), 0 < -w' e →
      ∃ u v : V(G'), G'.IsLink e.1 u.1 v.1 ∧ role u = .sub ∧ role v = .orig)
    (horig_pos : ∀ v : V(G'), role v = .orig → (∃ e : E(G'), G'.Inc e.1 v.1 ∧ 0 < -w' e) →
      1 ≤ b v)
    (S_ch : V(G') → Finset E(G'))
    [∀ e₁ : E(G'), Decidable (∃ u : V(G'), role u = .sub ∧ e₁ ∈ S_ch u)]
    (u0Edge : V(G') → Option E(G'))
    (hu0_spec : ∀ (v : V(G')) (e : E(G')), u0Edge v = some e →
      G'.Inc e.1 v.1 ∧ 0 < -w' e ∧
        ∀ u : V(G'), role u = .sub → G'.Inc e.1 u.1 → e ∈ S_ch u)
    (B_copy : Bool → V(G') → Finset E(addedPathGraph G' l b))
    (hB_copy_sub : ∀ (i : Bool) (v : V(G')),
      B_copy i v ⊆ (addedPathGraph G' l b).incidentEdges {apVertMk (.copy i v)})
    (hB_copy_card : ∀ (i : Bool) (v : V(G')),
      (B_copy i v).card = (addedPathGraph G' l b).incidenceCount (.copy i v) -
        addedPathCap G' l b (apVertMk (.copy i v)))
    (hB_copy_out : ∀ (i : Bool) (v : V(G')), role v = .orig → ∀ j : Fin (b v - l v),
      (((u0Edge v).isSome ∧ l v = 0) ∧ j.1 = 0 → apEdgeMk (.outer i v j) ∈ B_copy i v) ∧
      (¬ (((u0Edge v).isSome ∧ l v = 0) ∧ j.1 = 0) → apEdgeMk (.outer i v j) ∉ B_copy i v))
    (hB_copy_u0 : ∀ (i : Bool) (v : V(G')), role v = .orig → ∀ e : E(G'),
      u0Edge v = some e → apEdgeMk (.origCopy i e) ∉ B_copy i v)
    (M₁ : Finset E(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)))
    (hinc_int : ∀ (x : V(addedPathGraph G' l b))
        (k : Fin ((addedPathGraph G' l b).incidenceCount x.1 - addedPathCap G' l b x)),
      (substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)).edgeIncCard M₁
        (subVertMk (.internal x k)) = 1)
    (hinc_ext_central : ∀ (i₀ : Bool) (v₀ : V(G')) (j₀ : Fin (b v₀ - l v₀))
        (e₀ : E(addedPathGraph G' l b))
        (hinc₀ : (addedPathGraph G' l b).Inc e₀.1 (apVertMk (.central i₀ v₀ j₀)).1),
      (substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)).edgeIncCard M₁
        (subVertMk (.external (apVertMk (.central i₀ v₀ j₀)) e₀ hinc₀)) = 1)
    (himp : ∀ z : V(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)),
      IsImproperExternal z →
      (substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)).edgeIncCard M₁ z = 1)
    (hinc_ext_copy_orig : ∀ (i₀ : Bool) (v₀ : V(G')) (e₁ : E(G'))
        (hinc₀ : (addedPathGraph G' l b).Inc (apEdgeMk (.origCopy i₀ e₁)).1
          (apVertMk (.copy i₀ v₀)).1),
      ((substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)).edgeIncCard M₁
        (subVertMk (.external (apVertMk (.copy i₀ v₀))
          (apEdgeMk (.origCopy i₀ e₁)) hinc₀)) =
        (if apEdgeMk (.origCopy i₀ e₁) ∈ B_copy i₀ v₀ then 1 else 0) +
          (if ∃ u : V(G'), role u = .sub ∧ e₁ ∈ S_ch u then 1 else 0)) ∧
      (substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)).edgeIncCard M₁
        (subVertMk (.external (apVertMk (.copy i₀ v₀))
          (apEdgeMk (.origCopy i₀ e₁)) hinc₀)) ≤ 1) :
    unmatchedCount (substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)) M₁ ≤
      2 * (∑ v ∈ (Finset.univ : Finset V(G')).filter (fun v ↦ role v = .orig), l v +
        ∑ v ∈ (Finset.univ : Finset V(G')).filter (fun v ↦ role v ≠ .orig), b v) := by
  classical
  let GStar := addedPathGraph G' l b
  let bStar := addedPathCap G' l b
  let GHat := substituteGraph GStar bStar
  let origVerts := (Finset.univ : Finset V(G')).filter fun v ↦ role v = .orig
  let nonOrigVerts := (Finset.univ : Finset V(G')).filter fun v ↦ role v ≠ .orig
  let hasDrop (v : V(G')) : Prop := (u0Edge v).isSome ∧ l v = 0
  let capBound (v : V(G')) : ℕ := if role v = .orig then l v else b v
  let copyUnm (p : Bool × V(G')) : Finset V(GHat) :=
    ((G'.incidentEdges {p.2}).attach.filter fun e ↦
      GHat.edgeIncCard M₁ (subVertMk (.external (apVertMk (.copy p.1 p.2))
        (apEdgeMk (.origCopy p.1 e.1)) ((addedPathGraph_inc_origCopy_copy p.1 p.1 e.1 p.2).mpr
          ⟨rfl, inc_of_mem_incidentEdges e.2⟩))) = 0).image fun e ↦
      subVertMk (.external (apVertMk (.copy p.1 p.2)) (apEdgeMk (.origCopy p.1 e.1))
        ((addedPathGraph_inc_origCopy_copy p.1 p.1 e.1 p.2).mpr
          ⟨rfl, inc_of_mem_incidentEdges e.2⟩))
  have hcov_unm : unmatchedVerts GHat M₁ ⊆
      (Finset.univ : Finset (Bool × V(G'))).biUnion copyUnm := fun z hz ↦ by
    have hz0 := mem_unmatchedVerts.mp hz
    rcases z with ⟨z₁, _⟩; cases z₁ with
    | internal x k => exact absurd (hz0.symm.trans (hinc_int x k)) (by decide)
    | external x e₀ hinc₀ =>
      rcases e₀ with ⟨e₀', _⟩; cases e₀' with
      | outer i₁ v₁ j₁ =>
        exact absurd (hz0.symm.trans (himp (subVertMk (.external x _ hinc₀))
          (by rw [isImproperExternal_def]; trivial))) (by decide)
      | middle _ _ =>
        rcases hx : x.1 with ⟨i₀, v₀⟩ | ⟨i₀, v₀, j₀⟩
        · exact absurd (hx ▸ hinc₀) (addedPathGraph_not_inc_middle_copy _ _ _ _)
        · exact absurd (hz0.symm.trans (by
            have hx' : x = apVertMk (.central i₀ v₀ j₀) := Subtype.ext hx
            subst hx'; exact hinc_ext_central i₀ v₀ j₀ _ hinc₀)) (by decide)
      | origCopy i₁ e₁ =>
        rcases hx : x.1 with ⟨i₀, v₀⟩ | ⟨i₀, v₀, j₀⟩
        · obtain ⟨hi, hinc_e⟩ := (addedPathGraph_inc_origCopy_copy i₁ i₀ e₁ v₀).mp (hx ▸ hinc₀)
          have he_inc : e₁ ∈ G'.incidentEdges {v₀} := by
            simpa [Graph.mem_incidentEdges] using hinc_e
          refine Finset.mem_biUnion.mpr ⟨(i₀, v₀), Finset.mem_univ _,
            Finset.mem_image.mpr ⟨⟨e₁, he_inc⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
              ?_⟩, ?_⟩⟩
          · have hx' : x = apVertMk (.copy i₀ v₀) := Subtype.ext hx
            subst hx'; subst hi; exact hz0
          · apply Subtype.ext; dsimp only; congr 1
            · exact Subtype.ext hx.symm
            · exact Subtype.ext (congrArg (AddedPathEdge.origCopy · e₁) hi)
        · exact absurd (hx ▸ hinc₀) (addedPathGraph_not_inc_origCopy_central _ _ _ _ _)
  have hcopy_le (i : Bool) (v : V(G')) : (copyUnm (i, v)).card ≤ capBound v := by
    let filtUnm := (G'.incidentEdges {v}).attach.filter fun e ↦
      GHat.edgeIncCard M₁ (subVertMk (.external (apVertMk (.copy i v))
        (apEdgeMk (.origCopy i e.1)) ((addedPathGraph_inc_origCopy_copy i i e.1 v).mpr
          ⟨rfl, inc_of_mem_incidentEdges e.2⟩))) = 0
    let filtMatched := (G'.incidentEdges {v}).attach.filter fun e ↦
      GHat.edgeIncCard M₁ (subVertMk (.external (apVertMk (.copy i v))
        (apEdgeMk (.origCopy i e.1)) ((addedPathGraph_inc_origCopy_copy i i e.1 v).mpr
          ⟨rfl, inc_of_mem_incidentEdges e.2⟩))) ≠ 0
    have htot_eq : filtUnm.card + filtMatched.card = G'.incidenceCount v.1 := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_attach,
        G'.card_incidentEdges_singleton]
    have hB_in_mat : ∀ e₀ ∈ B_copy i v, ∀ e₁ : E(G'), e₀ = apEdgeMk (.origCopy i e₁) →
        ∃ hinc : e₁ ∈ G'.incidentEdges {v}, ⟨e₁, hinc⟩ ∈ filtMatched := by
      intro e₀ he₀ e₁ heq
      have hinc_star : GStar.Inc e₀.1 (apVertMk (.copy i v)).1 :=
        inc_of_mem_incidentEdges (hB_copy_sub i v he₀)
      have hinc_e : G'.Inc e₁.1 v.1 :=
        ((addedPathGraph_inc_origCopy_copy i i e₁ v).mp (heq ▸ hinc_star)).2
      have he_mem : e₁ ∈ G'.incidentEdges {v} := by
        simpa [Graph.mem_incidentEdges] using hinc_e
      refine ⟨he_mem, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩⟩
      rw [(hinc_ext_copy_orig i v e₁ _).1, ite_eq_left (heq ▸ he₀)]
      omega
    let B_orig := (B_copy i v).filter fun e₀ ↦ match e₀.1 with
      | .origCopy _ _ => True | _ => False
    let imgMatched : Finset E(GStar) := filtMatched.image fun e ↦ apEdgeMk (.origCopy i e.1)
    have hBorig_sub : B_orig ⊆ imgMatched := fun e₀ he₀ ↦ by
      obtain ⟨heB, hm⟩ := Finset.mem_filter.mp he₀
      rcases e₀ with ⟨⟨i', e₁⟩ | ⟨_, _, _⟩ | ⟨_, _⟩, _⟩
      · have hi' : i' = i := ((addedPathGraph_inc_origCopy_copy i' i e₁ v).mp
          (inc_of_mem_incidentEdges (hB_copy_sub i v heB))).1.symm
        subst hi'
        obtain ⟨hinc, hmem⟩ := hB_in_mat _ heB e₁ rfl
        exact Finset.mem_image.mpr ⟨⟨e₁, hinc⟩, hmem, Subtype.ext rfl⟩
      · exact absurd hm (by simp)
      · exact absurd hm (by simp)
    have hBorig_le : B_orig.card ≤ filtMatched.card :=
      (Finset.card_le_card hBorig_sub).trans Finset.card_image_le
    have hB_card_eq : (B_copy i v).card = G'.incidenceCount v.1 + (b v - l v) - b v := by
      rw [hB_copy_card, addedPathGraph_incidenceCount_copy, addedPathCap_copy]
    have hle_filt : (copyUnm (i, v)).card ≤ filtUnm.card := Finset.card_image_le
    have hcap_v := hcap v
    by_cases horig : role v = .orig
    · by_cases hd : hasDrop v
      · obtain ⟨e_u, hu0⟩ := Option.isSome_iff_exists.mp hd.1
        obtain ⟨hinc_u, hpos_u, hu_S⟩ := hu0_spec v e_u hu0
        let u_sub := (hneg_ends e_u hpos_u).choose
        obtain ⟨_, hl_u, hsub_u, _⟩ := (hneg_ends e_u hpos_u).choose_spec
        have he_u_mem : e_u ∈ G'.incidentEdges {v} := by
          simpa [Graph.mem_incidentEdges] using hinc_u
        have he_u_mat : ⟨e_u, he_u_mem⟩ ∈ filtMatched := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
          rw [(hinc_ext_copy_orig i v e_u _).1]
          have hex_u : ∃ u : V(G'), role u = .sub ∧ e_u ∈ S_ch u :=
            ⟨u_sub, hsub_u, hu_S u_sub hsub_u hl_u.inc_left⟩
          rw [ite_eq_left hex_u]; omega
        have he_u_not : apEdgeMk (.origCopy i e_u) ∉ B_orig := fun hm ↦
          hB_copy_u0 i v horig e_u hu0 (Finset.mem_filter.mp hm).1
        have hins_sub : insert (apEdgeMk (.origCopy i e_u)) B_orig ⊆ imgMatched :=
          Finset.insert_subset_iff.mpr
            ⟨Finset.mem_image.mpr ⟨⟨e_u, he_u_mem⟩, he_u_mat, rfl⟩, hBorig_sub⟩
        have hBorig_p1 : B_orig.card + 1 ≤ filtMatched.card := by
          rw [← Finset.card_insert_of_notMem he_u_not]
          exact (Finset.card_le_card hins_sub).trans Finset.card_image_le
        have h1b : 1 ≤ b v := horig_pos v horig ⟨e_u, hinc_u, hpos_u⟩
        have hdiff_le : (B_copy i v \ B_orig).card ≤ 1 := by
          rw [Finset.card_le_one]; intro a ha b' hb'
          have heq0 : ∀ e₀ ∈ B_copy i v, e₀ ∉ B_orig →
              e₀ = apEdgeMk (.outer i v ⟨0, by rw [hd.2]; omega⟩) := fun e₀ heB hno ↦ by
            have hinc_star := inc_of_mem_incidentEdges (hB_copy_sub i v heB)
            rcases e₀ with ⟨⟨i', e₁⟩ | ⟨i', v', j'⟩ | ⟨v', j'⟩, _⟩
            · exfalso; apply hno; exact Finset.mem_filter.mpr ⟨heB, trivial⟩
            · obtain ⟨hi', hv'⟩ := (addedPathGraph_inc_outer_copy i' i v' v j').mp hinc_star
              subst hi'; subst hv'
              have hj0 : j' = ⟨0, by rw [hd.2]; omega⟩ := Fin.ext (by
                by_contra hnz
                exact (hB_copy_out i v horig j').2 (fun h ↦ hnz h.2) heB)
              subst hj0; rfl
            · exact absurd hinc_star (addedPathGraph_not_inc_middle_copy _ _ _ _)
          exact (heq0 a (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2).trans
            (heq0 b' (Finset.mem_sdiff.mp hb').1 (Finset.mem_sdiff.mp hb').2).symm
        have hsdiff := Finset.card_sdiff_add_card_inter (B_copy i v) B_orig
        have hinter_eq : B_copy i v ∩ B_orig = B_orig :=
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
        rw [hinter_eq] at hsdiff
        have hl0 : l v = 0 := hd.2
        dsimp only [capBound]; rw [ite_eq_left horig, hl0]; omega
      · have hB_eq : B_orig = B_copy i v := Finset.filter_true_of_mem fun e₀ heB ↦ by
          have hinc_star := inc_of_mem_incidentEdges (hB_copy_sub i v heB)
          rcases e₀ with ⟨⟨_, _⟩ | ⟨i', v', j'⟩ | ⟨_, _⟩, _⟩
          · trivial
          · obtain ⟨hi', hv'⟩ := (addedPathGraph_inc_outer_copy i' i v' v j').mp hinc_star
            subst hi'; subst hv'
            exact absurd ((hB_copy_out i v horig j').2 (fun h ↦ hd h.1) heB) id
          · exact absurd hinc_star (addedPathGraph_not_inc_middle_copy _ _ _ _)
        rw [hB_eq] at hBorig_le
        dsimp only [capBound]; rw [ite_eq_left horig]; omega
    · have hl_eq : l v = b v := by
        cases hr : role v
        · exact absurd hr horig
        · exact hsub_tight v hr
        · exact hglob_tight v hr
      have hB_eq : B_orig = B_copy i v := Finset.filter_true_of_mem fun e₀ heB ↦ by
        have hinc_star := inc_of_mem_incidentEdges (hB_copy_sub i v heB)
        rcases e₀ with ⟨⟨_, _⟩ | ⟨i', v', j'⟩ | ⟨_, _⟩, _⟩
        · trivial
        · obtain ⟨hi', hv'⟩ := (addedPathGraph_inc_outer_copy i' i v' v j').mp hinc_star
          subst hi'; subst hv'
          exfalso; have := j'.isLt; omega
        · exact absurd hinc_star (addedPathGraph_not_inc_middle_copy _ _ _ _)
      rw [hB_eq] at hBorig_le
      dsimp only [capBound]; rw [ite_eq_right horig]; omega
  rw [unmatchedCount_def]
  calc (unmatchedVerts GHat M₁).card
      ≤ ((Finset.univ : Finset (Bool × V(G'))).biUnion copyUnm).card :=
        Finset.card_le_card hcov_unm
    _ ≤ ∑ p : Bool × V(G'), (copyUnm p).card := Finset.card_biUnion_le
    _ ≤ ∑ p : Bool × V(G'), capBound p.2 := Finset.sum_le_sum fun p _ ↦ hcopy_le p.1 p.2
    _ = 2 * ∑ v : V(G'), capBound v := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, two_mul]
    _ = 2 * (∑ v ∈ origVerts, l v + ∑ v ∈ nonOrigVerts, b v) := by
        congr 1; simp only [origVerts, nonOrigVerts, capBound]
        rw [Finset.sum_ite]

private noncomputable def speedupPartOf {G' : Graph α β}
    (l b : V(G') → ℕ) (w' : E(G') → ℝ) {role : V(G') → GadgetRole}
    (hneg_ends : ∀ e : E(G'), 0 < -w' e →
      ∃ u v : V(G'), G'.IsLink e.1 u.1 v.1 ∧ role u = .sub ∧ role v = .orig) :
    E(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)) →
      SpeedupPart G' l b := fun f ↦
  match f.1 with
  | .subEdge x _ _ _ => match x.1 with
    | .copy i v => .copyVert i v
    | .central _ v j => .path v j
  | .origEdge e => match e.1 with
    | .outer _ v j => .path v j
    | .middle v j => .path v j
    | .origCopy i e₀ =>
      if h : 0 < -w' e₀ then .copyVert i (hneg_ends e₀ h).choose else .rem f

private lemma speedup_copyVert_le {G' : Graph α β} [Fintype V(G')] [Fintype G'.edgeSet]
    (l b : V(G') → ℕ) (w' : E(G') → ℝ) (role : V(G') → GadgetRole)
    (hsub_tight : ∀ v : V(G'), role v = .sub → l v = b v)
    (hneg_ends : ∀ e : E(G'), 0 < -w' e →
      ∃ u v : V(G'), G'.IsLink e.1 u.1 v.1 ∧ role u = .sub ∧ role v = .orig)
    (H_pos : V(G') → Finset E(G'))
    (hH_pos : ∀ (u : V(G')) (e : E(G')), e ∈ H_pos u ↔ G'.Inc e.1 u.1 ∧ 0 < -w' e)
    (S_ch : V(G') → Finset E(G'))
    (hS_max : ∀ (u : V(G')) (T : Finset E(G')),
      T ⊆ H_pos u → T.card = min (b u) (H_pos u).card →
      ∑ e ∈ T, (-w' e) ≤ ∑ e ∈ S_ch u, (-w' e))
    (B_copy : Bool → V(G') → Finset E(addedPathGraph G' l b))
    (hB_copy_sub : ∀ (i : Bool) (v : V(G')),
      B_copy i v ⊆ (addedPathGraph G' l b).incidentEdges {apVertMk (.copy i v)})
    (hB_copy_card : ∀ (i : Bool) (v : V(G')),
      (B_copy i v).card = (addedPathGraph G' l b).incidenceCount (.copy i v) -
        addedPathCap G' l b (apVertMk (.copy i v)))
    {N : Finset E(substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b))}
    (hN : (substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)).IsIntervalMatching 0 1 N)
    (i : Bool) (v : V(G')) :
    let GStar := addedPathGraph G' l b
    let bStar := addedPathCap G' l b
    let wStar := addedPathWeight G' l b w'
    let W := maxAbsEdgeWeight G' w'
    let GHat := substituteGraph GStar bStar
    let wHat := substituteWeight GStar bStar wStar W
    let Psub := pairSubSubset GStar bStar (apVertMk (.copy i v))
      (B_copy i v) (hB_copy_sub i v) (hB_copy_card i v)
    let M_copy_iv := if role v = .sub then
      Psub ∪ ((S_ch v).map ⟨fun e ↦ subEdgeMk (.origEdge (apEdgeMk (.origCopy i e))),
        fun _ _ h ↦ by cases Subtype.mk.inj h; rfl⟩)
      else Psub
    GHat.edgeWeightSum wHat
        (N.filter fun f ↦ speedupPartOf l b w' hneg_ends f = .copyVert i v) ≤
      GHat.edgeWeightSum wHat M_copy_iv := by
  intro GStar bStar wStar W GHat wHat Psub M_copy_iv
  classical
  have hW : 0 ≤ W := maxAbsEdgeWeight_nonneg G' w'
  let partOf := speedupPartOf l b w' hneg_ends
  let P := N.filter fun f ↦ partOf f = .copyVert i v
  let P_sub := P.filter fun f ↦ match f.1 with | .subEdge _ _ _ _ => True | _ => False
  let P_orig := P.filter fun f ↦ match f.1 with | .origEdge _ => True | _ => False
  have hP_sub_spec : ∀ f ∈ P_sub, ∃ (e : E(GStar))
      (hinc : GStar.Inc e.1 (apVertMk (.copy i v)).1)
      (k : Fin (GStar.incidenceCount (.copy i v) - bStar (apVertMk (.copy i v)))),
      f = subEdgeMk (.subEdge (apVertMk (.copy i v)) e hinc k) := fun f hf ↦ by
    obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hf
    have hpf := (Finset.mem_filter.mp hp).2
    rcases f with ⟨f₁, _⟩; cases f₁ with
    | origEdge _ => exact absurd hm (by simp)
    | subEdge x e hinc k =>
      rcases hx : x.1 with ⟨i', v'⟩ | ⟨i', v', j'⟩
      · dsimp only [partOf, speedupPartOf] at hpf; rw [hx] at hpf
        have hi' : i' = i := by cases hpf; rfl
        have hv' : v' = v := by cases hpf; rfl
        subst i'; subst v'
        obtain rfl : x = apVertMk (.copy i v) := Subtype.ext hx
        exact ⟨e, hinc, k, rfl⟩
      · dsimp only [partOf, speedupPartOf] at hpf; rw [hx] at hpf; cases hpf
  have hPsub_card : P_sub.card ≤
      GStar.incidenceCount (.copy i v) - bStar (apVertMk (.copy i v)) := by
    have hsum1 : P_sub.card = ∑ f ∈ P_sub,
        ∑ k : Fin (GStar.incidenceCount (.copy i v) - bStar (apVertMk (.copy i v))),
          if (substituteGraph GStar bStar).Inc f.1
            (.internal (apVertMk (.copy i v)) k) then 1 else 0 := by
      have hcard1 : P_sub.card = ∑ _ ∈ P_sub, (1 : ℕ) := Finset.card_eq_sum_ones P_sub
      rw [hcard1]
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      obtain ⟨e, hinc, k₀, rfl⟩ := hP_sub_spec f hf
      rw [Finset.sum_eq_single k₀ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · simp
      · intro k _ hne
        rw [ite_eq_right (by
          rw [substituteGraph_inc_subEdge_internal]; rintro ⟨_, hk⟩; exact hne hk)]
    have hsum2 : (∑ k : Fin (GStar.incidenceCount (.copy i v) - bStar (apVertMk (.copy i v))),
        ∑ f ∈ P_sub, if (substituteGraph GStar bStar).Inc f.1
          (.internal (apVertMk (.copy i v)) k) then (1 : ℕ) else 0) =
        ∑ k : Fin (GStar.incidenceCount (.copy i v) - bStar (apVertMk (.copy i v))),
          GHat.edgeIncCard P_sub (subVertMk (.internal (apVertMk (.copy i v)) k)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Graph.edgeIncCard_def, Finset.card_filter]
    have hsum3 : (∑ k : Fin (GStar.incidenceCount (.copy i v) - bStar (apVertMk (.copy i v))),
        GHat.edgeIncCard P_sub (subVertMk (.internal (apVertMk (.copy i v)) k))) ≤
        GStar.incidenceCount (.copy i v) - bStar (apVertMk (.copy i v)) := by
      refine (Finset.sum_le_sum fun k _ ↦
        (GHat.edgeIncCard_mono ((Finset.filter_subset _ _).trans
          (Finset.filter_subset _ _)) _).trans
          (by
            simpa only [Pi.one_apply] using
              ((Graph.isIntervalMatching_def _ _ _ _).mp hN _).2)).trans_eq ?_
      simp
    rw [hsum1, Finset.sum_comm, hsum2]; exact hsum3
  have hPsub_wt : GHat.edgeWeightSum wHat P_sub = (P_sub.card : ℝ) * (2 * W) := by
    have hsum_eq : ∑ f ∈ P_sub, wHat f = ∑ _ ∈ P_sub, (2 * W) :=
      Finset.sum_congr rfl fun f hf ↦ by
        obtain ⟨e, hinc, k, rfl⟩ := hP_sub_spec f hf
        change substituteWeight (addedPathGraph G' l b) bStar wStar W _ = 2 * W
        exact substituteWeight_subEdge bStar wStar W (apVertMk (.copy i v)) e hinc k
    rw [Graph.edgeWeightSum_def, hsum_eq, Finset.sum_const, nsmul_eq_mul]
  have hP_split : P = P_sub ∪ P_orig ∧ Disjoint P_sub P_orig := by
    refine ⟨?_, Finset.disjoint_left.mpr fun f h1 h2 ↦ by
      rcases f with ⟨_ | _, _⟩
      · exact (Finset.mem_filter.mp h1).2
      · exact (Finset.mem_filter.mp h2).2⟩
    ext f; simp only [P_sub, P_orig, Finset.mem_union, Finset.mem_filter]
    rcases f with ⟨_ | _, _⟩ <;> tauto
  have hP_wt_split : GHat.edgeWeightSum wHat P =
      GHat.edgeWeightSum wHat P_sub + GHat.edgeWeightSum wHat P_orig := by
    rw [hP_split.1, Graph.edgeWeightSum_union_of_disjoint _ hP_split.2]
  have hdisj_iv : Disjoint Psub
      ((S_ch v).map ⟨fun e ↦ subEdgeMk (.origEdge (apEdgeMk (.origCopy i e))),
        fun _ _ h ↦ by cases Subtype.mk.inj h; rfl⟩) := by
    rw [Finset.disjoint_left]; intro f h1 h2
    obtain ⟨_, _, _, _, rfl⟩ :=
      (pairSubSubset_props _ _ (hB_copy_sub i v) (hB_copy_card i v)).2.1 f h1
    obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2; cases Subtype.mk.inj h
  dsimp only [M_copy_iv]
  by_cases hsub : role v = .sub
  · have hl_eq : l v = b v := hsub_tight v hsub
    have hd_eq : GStar.incidenceCount (.copy i v) - bStar (apVertMk (.copy i v)) =
        G'.incidenceCount v.1 - b v := by
      dsimp only [GStar, bStar]
      rw [addedPathGraph_incidenceCount_copy, addedPathCap_copy, hl_eq]; omega
    let T : Finset E(G') := (H_pos v).filter fun e ↦
      subEdgeMk (.origEdge (apEdgeMk (.origCopy i e))) ∈ P_orig
    have hPorig_spec : ∀ f ∈ P_orig, ∃ e ∈ T,
        f = subEdgeMk (.origEdge (apEdgeMk (.origCopy i e))) := fun f hf ↦ by
      obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hf
      have hpf := (Finset.mem_filter.mp hp).2
      rcases f with ⟨f₁, _⟩; cases f₁ with
      | subEdge _ _ _ _ => exact absurd hm (by simp)
      | origEdge e =>
        rcases he : e.1 with ⟨i', e₀⟩ | ⟨_, _, _⟩ | ⟨_, _⟩
        · dsimp only [partOf, speedupPartOf] at hpf; rw [he] at hpf; dsimp only at hpf
          split_ifs at hpf with hpos
          obtain ⟨rfl, hv_eq⟩ : i' = i ∧ (hneg_ends e₀ hpos).choose = v := by
            cases hpf; exact ⟨rfl, rfl⟩
          obtain ⟨w, hl, hsub_c, horig_c⟩ := (hneg_ends e₀ hpos).choose_spec
          have hinc_e₀ : G'.Inc e₀.1 v.1 := hv_eq ▸ hl.inc_left
          have he_mem : e₀ ∈ H_pos v := (hH_pos v e₀).mpr ⟨hinc_e₀, hpos⟩
          have hf_eq : (⟨SubstituteEdge.origEdge e, Set.mem_univ _⟩ : E(GHat)) =
              subEdgeMk (.origEdge (apEdgeMk (.origCopy i' e₀))) := Subtype.ext (by
            rw [show e = apEdgeMk (.origCopy i' e₀) from Subtype.ext he])
          exact ⟨e₀, Finset.mem_filter.mpr ⟨he_mem, hf_eq ▸ hf⟩, hf_eq⟩
        · dsimp only [partOf, speedupPartOf] at hpf; rw [he] at hpf; cases hpf
        · dsimp only [partOf, speedupPartOf] at hpf; rw [he] at hpf; cases hpf
    have hsub_inj : ∀ {e₁ e₂ : E(G')},
        subEdgeMk (H := GStar) (bStar := bStar) (.origEdge (apEdgeMk (.origCopy i e₁))) =
          subEdgeMk (H := GStar) (bStar := bStar) (.origEdge (apEdgeMk (.origCopy i e₂))) →
        e₁ = e₂ := fun {e₁ e₂} h ↦
      (AddedPathEdge.origCopy.inj (Subtype.mk.inj
        (SubstituteEdge.origEdge.inj (Subtype.mk.inj h)))).2
    have hPorig_wt : GHat.edgeWeightSum wHat P_orig = ∑ e ∈ T, (-w' e) := by
      rw [Graph.edgeWeightSum_def]
      refine Finset.sum_bij (fun f hf ↦ (hPorig_spec f hf).choose)
        (fun f hf ↦ (hPorig_spec f hf).choose_spec.1)
        (fun f₁ hf₁ f₂ hf₂ h ↦ by
          have h1 := (hPorig_spec f₁ hf₁).choose_spec.2
          have h2 := (hPorig_spec f₂ hf₂).choose_spec.2
          rw [h1, h2, h])
        (fun e he ↦ ⟨_, (Finset.mem_filter.mp he).2,
          (hsub_inj (hPorig_spec _ (Finset.mem_filter.mp he).2).choose_spec.2).symm⟩)
        fun f hf ↦ by
          have h1 := (hPorig_spec f hf).choose_spec.2
          conv_lhs => rw [h1]
          change substituteWeight GStar bStar wStar W
            (subEdgeMk (.origEdge (apEdgeMk (.origCopy i _)))) = _
          dsimp only [wStar]
          rw [substituteWeight_origEdge]; exact addedPathWeight_origCopy l b w' i _
    have hPorig_card : P_orig.card = T.card := by
      refine Finset.card_bij (fun f hf ↦ (hPorig_spec f hf).choose)
        (fun f hf ↦ (hPorig_spec f hf).choose_spec.1)
        (fun f₁ hf₁ f₂ hf₂ h ↦ by
          rw [(hPorig_spec f₁ hf₁).choose_spec.2,
            (hPorig_spec f₂ hf₂).choose_spec.2, h])
        fun e he ↦ ⟨_, (Finset.mem_filter.mp he).2,
          (hsub_inj (hPorig_spec _ (Finset.mem_filter.mp he).2).choose_spec.2).symm⟩
    have hPT_tot : P_sub.card + T.card ≤ G'.incidenceCount v.1 := by
      rw [← hPorig_card, ← Finset.card_union_of_disjoint hP_split.2, ← hP_split.1]
      have hsumP : P.card = ∑ f ∈ P, ∑ e ∈ (G'.incidentEdges {v}).attach,
          if GHat.Inc f.1 (.external (apVertMk (.copy i v))
            (apEdgeMk (.origCopy i e.1)) ((addedPathGraph_inc_origCopy_copy i i e.1 v).mpr
              ⟨rfl, inc_of_mem_incidentEdges e.2⟩)) then (1 : ℕ) else 0 := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        have hmemP := Finset.mem_union.mp (hP_split.1 ▸ hf)
        rcases hmemP with hfs | hfo
        · obtain ⟨e₀, hinc₀, k₀, rfl⟩ := hP_sub_spec f hfs
          rcases he₀ : e₀.1 with ⟨i', e_e⟩ | ⟨i', v', j'⟩ | ⟨v', j'⟩
          · obtain ⟨hi', hinc_e⟩ := (addedPathGraph_inc_origCopy_copy i' i e_e v).mp
              (he₀ ▸ hinc₀)
            subst hi'
            have he_inc : e_e ∈ G'.incidentEdges {v} := by
              simpa [Graph.mem_incidentEdges] using hinc_e
            rw [Finset.sum_eq_single ⟨e_e, he_inc⟩ _
              (fun h ↦ absurd (Finset.mem_attach _ _) h)]
            · have he₀_eq : e₀ = apEdgeMk (.origCopy i e_e) := Subtype.ext he₀
              rw [ite_eq_left (by
                rw [substituteGraph_inc_subEdge_external]; exact ⟨rfl, he₀_eq.symm⟩)]
            · intro e' _ hne
              rw [ite_eq_right (by
                rw [substituteGraph_inc_subEdge_external]
                rintro ⟨_, heq⟩; apply hne; apply Subtype.ext
                exact (AddedPathEdge.origCopy.inj
                  ((congrArg Subtype.val heq).trans he₀)).2)]
          · obtain ⟨_, rfl⟩ :=
              (addedPathGraph_inc_outer_copy i' i v' v j').mp (he₀ ▸ hinc₀)
            have hlt : j'.1 < b v - l v := j'.isLt
            omega
          · exact absurd (he₀ ▸ hinc₀) (addedPathGraph_not_inc_middle_copy _ _ _ _)
        · obtain ⟨e_e, heT, rfl⟩ := hPorig_spec f hfo
          have he_inH := (hH_pos v e_e).mp (Finset.mem_filter.mp heT).1
          have he_inc : e_e ∈ G'.incidentEdges {v} := by
            simpa [Graph.mem_incidentEdges] using he_inH.1
          rw [Finset.sum_eq_single ⟨e_e, he_inc⟩ _
            (fun h ↦ absurd (Finset.mem_attach _ _) h)]
          · rw [ite_eq_left (by rw [substituteGraph_inc_origEdge_external])]
          · intro e' _ hne
            rw [ite_eq_right (by
              rw [substituteGraph_inc_origEdge_external]
              intro heq; apply hne; apply Subtype.ext
              exact (AddedPathEdge.origCopy.inj (Subtype.mk.inj heq)).2)]
      have hsum_eq : (∑ e ∈ (G'.incidentEdges {v}).attach, ∑ f ∈ P,
          if GHat.Inc f.1 (.external (apVertMk (.copy i v))
            (apEdgeMk (.origCopy i e.1))
            ((addedPathGraph_inc_origCopy_copy i i e.1 v).mpr
              ⟨rfl, inc_of_mem_incidentEdges e.2⟩)) then (1 : ℕ) else 0) =
          ∑ e ∈ (G'.incidentEdges {v}).attach,
            GHat.edgeIncCard P (subVertMk (.external (apVertMk (.copy i v))
              (apEdgeMk (.origCopy i e.1))
              ((addedPathGraph_inc_origCopy_copy i i e.1 v).mpr
                ⟨rfl, inc_of_mem_incidentEdges e.2⟩))) :=
        Finset.sum_congr rfl fun e _ ↦ by
          rw [Graph.edgeIncCard_def, Finset.card_filter]
      have hsum_le : (∑ e ∈ (G'.incidentEdges {v}).attach,
          GHat.edgeIncCard P (subVertMk (.external (apVertMk (.copy i v))
            (apEdgeMk (.origCopy i e.1))
            ((addedPathGraph_inc_origCopy_copy i i e.1 v).mpr
              ⟨rfl, inc_of_mem_incidentEdges e.2⟩)))) ≤
          ∑ _ ∈ (G'.incidentEdges {v}).attach, (1 : ℕ) :=
        Finset.sum_le_sum fun e _ ↦
          (GHat.edgeIncCard_mono (Finset.filter_subset _ _) _).trans
            (by
              simpa only [Pi.one_apply] using
                ((Graph.isIntervalMatching_def _ _ _ _).mp hN _).2)
      have hsum_card : (∑ _ ∈ (G'.incidentEdges {v}).attach, (1 : ℕ)) =
          G'.incidenceCount v.1 := by
        rw [Finset.sum_const, Finset.card_attach, G'.card_incidentEdges_singleton,
          smul_eq_mul, mul_one]
      rw [hsumP, Finset.sum_comm, hsum_eq]
      exact hsum_le.trans_eq hsum_card
    have hwt_le := choose_part_weights_sum_le (hS_max v)
      (fun e he ↦ ((hH_pos v e).mp he).2)
      (fun e _ ↦ (neg_le_maxAbsEdgeWeight w' e).trans (by linarith)) hW
      (Finset.filter_subset _ _) (hd_eq ▸ hPsub_card) hPT_tot
    rw [ite_eq_left hsub, Graph.edgeWeightSum_union_of_disjoint _ hdisj_iv,
      maxAbsEdgeWeight_sub_card_weight, hd_eq]
    have hSwt : GHat.edgeWeightSum wHat ((S_ch v).map ⟨fun e ↦
        subEdgeMk (.origEdge (apEdgeMk (.origCopy i e))),
        fun _ _ h ↦ by cases Subtype.mk.inj h; rfl⟩) = ∑ e ∈ S_ch v, (-w' e) := by
      rw [Graph.edgeWeightSum_def, Finset.sum_map]
      exact Finset.sum_congr rfl fun e _ ↦ by
        change substituteWeight GStar bStar wStar W
          (subEdgeMk (.origEdge (apEdgeMk (.origCopy i e)))) = _
        dsimp only [wStar]
        rw [substituteWeight_origEdge]; exact addedPathWeight_origCopy l b w' i e
    rw [hSwt, hP_wt_split, hPsub_wt, hPorig_wt]; exact hwt_le
  · have hPorig_empty : P_orig = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun f hf ↦ by
      obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hf
      have hpf := (Finset.mem_filter.mp hp).2
      rcases f with ⟨f₁, _⟩; cases f₁ with
      | subEdge _ _ _ _ => exact absurd hm (by simp)
      | origEdge e =>
        rcases he : e.1 with ⟨i', e₀⟩ | ⟨_, _, _⟩ | ⟨_, _⟩
        · dsimp only [partOf, speedupPartOf] at hpf; rw [he] at hpf; dsimp only at hpf
          split_ifs at hpf with hpos
          obtain ⟨_, hv_eq⟩ : i' = i ∧ (hneg_ends e₀ hpos).choose = v := by
            cases hpf; exact ⟨rfl, rfl⟩
          obtain ⟨_, _, hsub_c, _⟩ := (hneg_ends e₀ hpos).choose_spec
          exact hsub (hv_eq ▸ hsub_c)
        · dsimp only [partOf, speedupPartOf] at hpf; rw [he] at hpf; cases hpf
        · dsimp only [partOf, speedupPartOf] at hpf; rw [he] at hpf; cases hpf
    rw [ite_eq_right hsub, maxAbsEdgeWeight_sub_card_weight, hP_wt_split, hPorig_empty,
      Graph.edgeWeightSum_empty, add_zero, hPsub_wt]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hPsub_card) (by linarith)

/-- **Subsection 6.1 Extreme Matching Speed-Up (`running.tex:27-51`)**: given an auxiliary
multigraph `G'`, bounds `l, b : V(G') → ℕ`, weights `w' : E(G') → ℝ`, and vertex roles
`role : V(G') → GadgetRole` satisfying the gadget interface conditions:
1. `hcap`: `∀ v, l v ≤ b v ∧ b v ≤ G'.incidenceCount v.1`
2. `hsub_tight`: `∀ v, role v = .sub → l v = b v`
3. `hglob_tight`: `∀ v, role v = .glob → l v = b v`
4. `hglob_zero`: `∀ v e, role v = .glob → G'.Inc e.1 v.1 → w' e = 0`
5. `hneg_ends`: every edge `e` with `0 < -w' e` links a `.sub` vertex and an `.orig` vertex
6. `horig_unique`: each `.orig` vertex is incident to at most one edge `e` with `0 < -w' e`
7. `horig_pos`: any `.orig` vertex incident to an edge `e` with `0 < -w' e` has `1 ≤ b v`

there exists a global maximum-weight `(0, 1)`-matching (hence extreme matching) `M₁` of
`GHat := substituteGraph (addedPathGraph G' l b) (addedPathCap G' l b)` matching every internal
vertex and every improper external vertex and leaving at most
`2 * (∑ v ∈ orig, l v + ∑ v ∉ orig, b v)` unmatched vertices (`≤ ∑ v ∈ orig, l v + ∑ v ∉ orig, b v`
augmentation phases to reach a maximum-weight perfect matching and minimum-weight `(l, b)`-matching
of `G'`). -/
theorem exists_speedup_extreme_matching {G' : Graph α β} [Fintype V(G')] [Fintype G'.edgeSet]
    [G'.Loopless] (l b : V(G') → ℕ) (w' : E(G') → ℝ) (role : V(G') → GadgetRole)
    (hcap : ∀ v : V(G'), l v ≤ b v ∧ b v ≤ G'.incidenceCount v.1)
    (hsub_tight : ∀ v : V(G'), role v = .sub → l v = b v)
    (hglob_tight : ∀ v : V(G'), role v = .glob → l v = b v)
    (hglob_zero : ∀ (v : V(G')) (e : E(G')), role v = .glob → G'.Inc e.1 v.1 → w' e = 0)
    (hneg_ends : ∀ e : E(G'), 0 < -w' e →
      ∃ u v : V(G'), G'.IsLink e.1 u.1 v.1 ∧ role u = .sub ∧ role v = .orig)
    (horig_unique : ∀ v : V(G'), role v = .orig → ∀ e₁ e₂ : E(G'),
      G'.Inc e₁.1 v.1 → 0 < -w' e₁ → G'.Inc e₂.1 v.1 → 0 < -w' e₂ → e₁ = e₂)
    (horig_pos : ∀ v : V(G'), role v = .orig → (∃ e : E(G'), G'.Inc e.1 v.1 ∧ 0 < -w' e) →
      1 ≤ b v) :
    let GStar := addedPathGraph G' l b
    let bStar := addedPathCap G' l b
    let wStar := addedPathWeight G' l b w'
    let W := maxAbsEdgeWeight G' w'
    let GHat := substituteGraph GStar bStar
    let wHat := substituteWeight GStar bStar wStar W
    let origVerts := (Finset.univ : Finset V(G')).filter fun v ↦ role v = .orig
    let nonOrigVerts := (Finset.univ : Finset V(G')).filter fun v ↦ role v ≠ .orig
    ∃ M₁ : Finset E(GHat),
      IsExtremeMatching GHat wHat M₁ ∧
      (∀ N : Finset E(GHat), GHat.IsIntervalMatching 0 1 N →
        GHat.edgeWeightSum wHat N ≤ GHat.edgeWeightSum wHat M₁) ∧
      (∀ (x : V(GStar)) (k : Fin (GStar.incidenceCount x.1 - bStar x)),
        GHat.edgeIncCard M₁ (subVertMk (.internal x k)) = 1) ∧
      (∀ z : V(GHat), IsImproperExternal z → GHat.edgeIncCard M₁ z = 1) ∧
      unmatchedCount GHat M₁ ≤
        2 * (∑ v ∈ origVerts, l v + ∑ v ∈ nonOrigVerts, b v) ∧
      (∀ M_perf : Finset E(GHat), GHat.IsIntervalMatching 1 1 M_perf →
        M_perf.card - M₁.card ≤ ∑ v ∈ origVerts, l v + ∑ v ∈ nonOrigVerts, b v) ∧
      ((∃ M_perf : Finset E(GHat), GHat.IsIntervalMatching 1 1 M_perf) →
        ∃ M' : Finset E(G'), IsMinWeightIntervalMatching G' l b w' M') := by
  classical
  intro GStar bStar wStar W GHat wHat origVerts nonOrigVerts
  have hW : 0 ≤ W := maxAbsEdgeWeight_nonneg G' w'
  have hbStar : ∀ x : V(GStar), bStar x ≤ GStar.incidenceCount x.1 :=
    addedPathCap_le_incidenceCount G' l b fun u ↦ (hcap u).2
  let H_pos (u : V(G')) : Finset E(G') :=
    Finset.univ.filter fun e ↦ G'.Inc e.1 u.1 ∧ 0 < -w' e
  have hS_ex (u : V(G')) : ∃ S ⊆ H_pos u,
      S.card = min (b u) (H_pos u).card ∧
      ∀ T ⊆ H_pos u, T.card = min (b u) (H_pos u).card →
        ∑ e ∈ T, (-w' e) ≤ ∑ e ∈ S, (-w' e) := by
    let fam := (H_pos u).powersetCard (min (b u) (H_pos u).card)
    have hne : fam.Nonempty := by
      obtain ⟨T₀, hT₀, hT₀c⟩ := Finset.exists_subset_card_eq (min_le_right (b u) (H_pos u).card)
      exact ⟨T₀, Finset.mem_powersetCard.mpr ⟨hT₀, hT₀c⟩⟩
    obtain ⟨S, hSf, hSmax⟩ := Finset.exists_max_image fam (fun T ↦ ∑ e ∈ T, (-w' e)) hne
    obtain ⟨hSH, hSc⟩ := Finset.mem_powersetCard.mp hSf
    exact ⟨S, hSH, hSc, fun T hTH hTc ↦
      hSmax T (Finset.mem_powersetCard.mpr ⟨hTH, hTc⟩)⟩
  choose S_ch hS_sub hS_card hS_max using hS_ex
  let u0Edge (v : V(G')) : Option E(G') :=
    if h : ∃ e : E(G'), G'.Inc e.1 v.1 ∧ 0 < -w' e then
      let e := h.choose
      let u := (hneg_ends e h.choose_spec.2).choose
      if e ∈ S_ch u then some e else none
    else none
  have hu0_spec (v : V(G')) (e : E(G')) (hu0 : u0Edge v = some e) :
      G'.Inc e.1 v.1 ∧ 0 < -w' e ∧
        ∀ u : V(G'), role u = .sub → G'.Inc e.1 u.1 → e ∈ S_ch u := by
    dsimp only [u0Edge] at hu0
    split_ifs at hu0 with hex hin
    cases hu0
    refine ⟨hex.choose_spec.1, hex.choose_spec.2, fun u hu hinc ↦ ?_⟩
    rwa [neg_w_unique_sub hneg_ends hex.choose_spec.2 hu hinc]
  have hu0_of_S_ch (u : V(G')) (hu : role u = .sub) (e : E(G')) (heS : e ∈ S_ch u)
      (v : V(G')) (hv : role v = .orig) (hinc : G'.Inc e.1 v.1) : u0Edge v = some e := by
    have heH := Finset.mem_filter.mp (hS_sub u heS)
    have hex : ∃ e' : E(G'), G'.Inc e'.1 v.1 ∧ 0 < -w' e' := ⟨e, hinc, heH.2.2⟩
    have he_eq : hex.choose = e :=
      horig_unique v hv hex.choose e hex.choose_spec.1 hex.choose_spec.2 hinc heH.2.2
    have hu_eq : (hneg_ends hex.choose hex.choose_spec.2).choose = u :=
      (neg_w_unique_sub hneg_ends hex.choose_spec.2 hu (he_eq.symm ▸ heH.2.1)).symm
    dsimp only [u0Edge]; simp only [hex, ↓reduceDIte]
    rw [hu_eq, he_eq, ite_eq_left heS]
  let outerEmb (i : Bool) (v : V(G')) : Fin (b v - l v) ↪ E(GStar) :=
    ⟨fun j ↦ apEdgeMk (.outer i v j), fun _ _ h ↦ Fin.ext (by
      have h' := Subtype.mk.inj h; cases h'; rfl)⟩
  let hasDrop (v : V(G')) : Prop := (u0Edge v).isSome ∧ l v = 0
  have hsubB_ex (i : Bool) (v : V(G')) :
      ∃ B ⊆ GStar.incidentEdges {apVertMk (.copy i v)},
        B.card = GStar.incidenceCount (AddedPathVert.copy i v) -
          bStar (apVertMk (.copy i v)) ∧
        (role v = .sub → ∀ e ∈ S_ch v, apEdgeMk (.origCopy i e) ∉ B) ∧
        (role v = .orig → ∀ j : Fin (b v - l v),
          (hasDrop v ∧ j.1 = 0 → apEdgeMk (.outer i v j) ∈ B) ∧
          (¬ (hasDrop v ∧ j.1 = 0) → apEdgeMk (.outer i v j) ∉ B)) ∧
        (role v = .orig → ∀ e : E(G'), u0Edge v = some e →
          apEdgeMk (.origCopy i e) ∉ B) := by
    let x : V(GStar) := apVertMk (.copy i v)
    have hsub_copy (e : E(G')) (he : G'.Inc e.1 v.1) :
        apEdgeMk (.origCopy i e) ∈ GStar.incidentEdges {x} := by
      rw [Graph.mem_incidentEdges]
      refine ⟨x, Finset.mem_singleton.mpr rfl, ?_⟩
      exact (addedPathGraph_inc_origCopy_copy i i e v).mpr ⟨rfl, he⟩
    have hsub_outer (j : Fin (b v - l v)) :
        apEdgeMk (.outer i v j) ∈ GStar.incidentEdges {x} := by
      rw [Graph.mem_incidentEdges]
      refine ⟨x, Finset.mem_singleton.mpr rfl, ?_⟩
      exact (addedPathGraph_inc_outer_copy i i v v j).mpr ⟨rfl, rfl⟩
    by_cases hrole : role v = .sub
    · have hl : l v = b v := hsub_tight v hrole
      let E_av : Finset E(GStar) := (S_ch v).map ⟨fun e ↦ apEdgeMk (.origCopy i e),
        fun _ _ h ↦ by cases Subtype.mk.inj h; rfl⟩
      have hEav_sub : E_av ⊆ GStar.incidentEdges {x} := fun e he ↦ by
        obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
        exact hsub_copy e₀ (Finset.mem_filter.mp (hS_sub v he₀)).2.1
      have hEav_card : E_av.card ≤ bStar x := by
        dsimp only [bStar, x]
        rw [Finset.card_map, addedPathCap_copy]; exact (hS_card v).symm ▸ min_le_left _ _
      have hreq : GStar.incidenceCount x.1 - bStar x ≤
          (GStar.incidentEdges {x} \ E_av).card := by
        rw [Finset.card_sdiff_of_subset hEav_sub, GStar.card_incidentEdges_singleton]
        exact Nat.sub_le_sub_left hEav_card _
      obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hreq
      refine ⟨B, hB_sub.trans Finset.sdiff_subset, hB_card, fun _ e heS heB ↦ ?_,
        fun hro ↦ absurd (hrole.symm.trans hro) (by decide),
        fun hro ↦ absurd (hrole.symm.trans hro) (by decide)⟩
      exact (Finset.mem_sdiff.mp (hB_sub heB)).2 (Finset.mem_map.mpr ⟨e, heS, rfl⟩)
    · by_cases horig : role v = .orig
      · let E_u0 : Finset E(GStar) := match u0Edge v with
          | none => ∅
          | some e => {apEdgeMk (.origCopy i e)}
        let J_av : Finset (Fin (b v - l v)) :=
          Finset.univ.filter fun j ↦ ¬ (hasDrop v ∧ j.1 = 0)
        let E_out : Finset E(GStar) := J_av.map (outerEmb i v)
        let E_av := E_u0 ∪ E_out
        have hdisj_uo : Disjoint E_u0 E_out := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2
          rcases hu : u0Edge v with _ | e <;> simp only [E_u0, hu] at h1
          · exact Finset.notMem_empty _ h1
          · rw [Finset.mem_singleton] at h1; rw [h1] at h; cases Subtype.mk.inj h
        have hEav_sub : E_av ⊆ GStar.incidentEdges {x} := Finset.union_subset
          (fun _ h1 ↦ by
            rcases hu : u0Edge v with _ | e <;> simp only [E_u0, hu] at h1
            · exact absurd h1 (Finset.notMem_empty _)
            · rw [Finset.mem_singleton.mp h1]; exact hsub_copy e (hu0_spec v e hu).1)
          (fun _ h2 ↦ by
            obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp h2; exact hsub_outer j)
        have hEu0_card : E_u0.card = if (u0Edge v).isSome then 1 else 0 := by
          rcases hu : u0Edge v with _ | e
          · simp [E_u0, hu]
          · dsimp only [E_u0]; rw [hu, Finset.card_singleton]; rfl
        have hEout_card : E_out.card = if hasDrop v then (b v - l v) - 1 else b v - l v := by
          rw [Finset.card_map]; by_cases hd : hasDrop v
          · have hpos : 0 < b v - l v := by
              obtain ⟨e, hu⟩ := Option.isSome_iff_exists.mp hd.1
              have h1 := horig_pos v horig ⟨e, (hu0_spec v e hu).1, (hu0_spec v e hu).2.1⟩
              rw [hd.2]; omega
            rw [ite_eq_left hd]; dsimp only [J_av]
            have hf : (Finset.univ.filter fun j : Fin (b v - l v) ↦
                ¬ (hasDrop v ∧ j.1 = 0)) = Finset.univ.erase ⟨0, hpos⟩ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
                and_true, Fin.ext_iff, ne_eq, hd]
            rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin]
          · rw [ite_eq_right hd]; dsimp only [J_av]
            have hf : (Finset.univ.filter fun j : Fin (b v - l v) ↦
                ¬ (hasDrop v ∧ j.1 = 0)) = Finset.univ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, not_and]
              intro h; exact absurd h hd
            rw [hf, Finset.card_univ, Fintype.card_fin]
        have hEav_card : E_av.card ≤ bStar x := by
          dsimp only [bStar, x]
          rw [Finset.card_union_of_disjoint hdisj_uo, hEu0_card, hEout_card, addedPathCap_copy]
          have hle := (hcap v).1
          by_cases hd : hasDrop v
          · obtain ⟨e, hu⟩ := Option.isSome_iff_exists.mp hd.1
            have h1b := horig_pos v horig ⟨e, (hu0_spec v e hu).1, (hu0_spec v e hu).2.1⟩
            rw [ite_eq_left hd.1, ite_eq_left hd, hd.2]; omega
          · rw [ite_eq_right hd]
            by_cases hu : (u0Edge v).isSome
            · have hl0 : 1 ≤ l v := Nat.pos_of_ne_zero fun h ↦ hd ⟨hu, h⟩
              rw [ite_eq_left hu]; omega
            · rw [ite_eq_right hu]; omega
        have hreq : GStar.incidenceCount x.1 - bStar x ≤
            (GStar.incidentEdges {x} \ E_av).card := by
          rw [Finset.card_sdiff_of_subset hEav_sub, GStar.card_incidentEdges_singleton]
          exact Nat.sub_le_sub_left hEav_card _
        obtain ⟨B_raw, hB_raw_sub, hB_raw_card⟩ := Finset.exists_subset_card_eq hreq
        have hdrop_extra : ∀ (hd : hasDrop v),
            ∃ B ⊆ GStar.incidentEdges {x} \ E_av,
              B.card = GStar.incidenceCount x.1 - bStar x ∧
              apEdgeMk (.outer i v ⟨0, by
                obtain ⟨e, hu⟩ := Option.isSome_iff_exists.mp hd.1
                have h1 := horig_pos v horig ⟨e, (hu0_spec v e hu).1, (hu0_spec v e hu).2.1⟩
                rw [hd.2]; omega⟩) ∈ B := fun hd ↦ by
          obtain ⟨e, hu⟩ := Option.isSome_iff_exists.mp hd.1
          have h1 := horig_pos v horig ⟨e, (hu0_spec v e hu).1, (hu0_spec v e hu).2.1⟩
          have hpos : 0 < b v - l v := by rw [hd.2]; omega
          let j₀ : Fin (b v - l v) := ⟨0, hpos⟩
          let e_out := apEdgeMk (.outer i v j₀)
          have he_avail : e_out ∈ GStar.incidentEdges {x} \ E_av := by
            refine Finset.mem_sdiff.mpr ⟨hsub_outer j₀, Finset.notMem_union.mpr ⟨?_, ?_⟩⟩
            · simp only [E_u0, hu, Finset.mem_singleton]
              intro h; cases Subtype.mk.inj h
            · rw [Finset.mem_map]; rintro ⟨j, hj, h⟩
              have hj0 : j = j₀ := Fin.ext (by have h' := Subtype.mk.inj h; cases h'; rfl)
              subst hj0; exact (Finset.mem_filter.mp hj).2 ⟨hd, rfl⟩
          have hcard_eq : (GStar.incidentEdges {x} \ E_av).card =
              GStar.incidenceCount x.1 - bStar x := by
            dsimp only [GStar, bStar, x]
            rw [Finset.card_sdiff_of_subset hEav_sub, GStar.card_incidentEdges_singleton,
              Finset.card_union_of_disjoint hdisj_uo, hEu0_card, hEout_card,
              ite_eq_left hd.1, ite_eq_left hd, addedPathCap_copy,
              addedPathGraph_incidenceCount_copy]
            have hle := (hcap v).1; rw [hd.2] at hle ⊢; omega
          exact ⟨_, Subset.rfl, hcard_eq, he_avail⟩
        by_cases hd : hasDrop v
        · obtain ⟨B, hB_sub, hB_card, hB_out0⟩ := hdrop_extra hd
          refine ⟨B, hB_sub.trans Finset.sdiff_subset, hB_card,
            fun hsub ↦ absurd (horig.symm.trans hsub) (by decide), fun _ j ↦ ⟨?_, ?_⟩, ?_⟩
          · rintro ⟨_, hj0⟩; have hj : j = ⟨0, hj0 ▸ j.isLt⟩ := Fin.ext hj0; rwa [hj]
          · intro hn heB
            exact (Finset.mem_sdiff.mp (hB_sub heB)).2 (Finset.mem_union_right _
              (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩))
          · intro _ e hu heB
            refine (Finset.mem_sdiff.mp (hB_sub heB)).2 (Finset.mem_union_left _ ?_)
            dsimp only [E_u0]; rw [hu]; exact Finset.mem_singleton_self _
        · refine ⟨B_raw, hB_raw_sub.trans Finset.sdiff_subset, hB_raw_card,
            fun hsub ↦ absurd (horig.symm.trans hsub) (by decide), fun _ j ↦ ⟨?_, ?_⟩, ?_⟩
          · intro hbad; exact absurd hbad.1 hd
          · intro hn heB
            exact (Finset.mem_sdiff.mp (hB_raw_sub heB)).2 (Finset.mem_union_right _
              (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩))
          · intro _ e hu heB
            refine (Finset.mem_sdiff.mp (hB_raw_sub heB)).2 (Finset.mem_union_left _ ?_)
            dsimp only [E_u0]; rw [hu]; exact Finset.mem_singleton_self _
      · have hglob : role v = .glob := by cases hrv : role v <;> simp_all
        have hreq : GStar.incidenceCount x.1 - bStar x ≤ (GStar.incidentEdges {x}).card := by
          rw [GStar.card_incidentEdges_singleton]; exact Nat.sub_le _ _
        obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hreq
        exact ⟨B, hB_sub, hB_card,
          fun hs ↦ absurd (hglob.symm.trans hs) (by decide),
          fun ho ↦ absurd (hglob.symm.trans ho) (by decide),
          fun ho ↦ absurd (hglob.symm.trans ho) (by decide)⟩
  choose B_copy hB_copy_sub hB_copy_card hB_copy_S hB_copy_out hB_copy_u0 using hsubB_ex
  let M_copy (i : Bool) (v : V(G')) : Finset E(GHat) :=
    let Psub := pairSubSubset GStar bStar (apVertMk (.copy i v))
      (B_copy i v) (hB_copy_sub i v) (hB_copy_card i v)
    if role v = .sub then
      Psub ∪ ((S_ch v).map ⟨fun e ↦ subEdgeMk (.origEdge (apEdgeMk (.origCopy i e))),
        fun _ _ h ↦ by cases Subtype.mk.inj h; rfl⟩)
    else Psub
  let M_path (v : V(G')) (j : Fin (b v - l v)) : Finset E(GHat) :=
    pathMatching l b v j (decide (hasDrop v ∧ j.1 = 0))
  let M_part : SpeedupPart G' l b → Finset E(GHat)
    | .copyVert i v => M_copy i v
    | .path v j => M_path v j
    | .rem _ => ∅
  let partOf : E(GHat) → SpeedupPart G' l b := speedupPartOf l b w' hneg_ends
  have hpart_path_iff (v : V(G')) (j : Fin (b v - l v)) (f : E(GHat)) :
      partOf f = .path v j ↔ isPathEdge l b v j f := by
    rcases f with ⟨f₁, hf₁⟩; cases f₁ with
    | subEdge x e hinc k =>
      change partOf (subEdgeMk (.subEdge x e hinc k)) = .path v j ↔
        isPathEdge l b v j ⟨.subEdge x e hinc k, hf₁⟩
      rw [isPathEdge_subEdge]
      rcases x with ⟨x₁, hx₁⟩; cases x₁ with
      | copy i' v' =>
        change SpeedupPart.copyVert i' v' = .path v j ↔
          AddedPathVert.copy i' v' = .central false v j ∨
          AddedPathVert.copy i' v' = .central true v j
        exact ⟨(fun h ↦ by cases h), (by rintro (h | h) <;> cases h)⟩
      | central i' v' j' =>
        change SpeedupPart.path v' j' = .path v j ↔
          AddedPathVert.central i' v' j' = .central false v j ∨
          AddedPathVert.central i' v' j' = .central true v j
        refine ⟨(fun h ↦ by cases h; cases i' <;> simp), ?_⟩
        rintro (h | h) <;> cases h <;> rfl
    | origEdge e =>
      change partOf (subEdgeMk (.origEdge e)) = .path v j ↔
        isPathEdge l b v j ⟨.origEdge e, hf₁⟩
      rw [isPathEdge_origEdge]
      rcases e with ⟨e₁, he₁⟩; cases e₁ with
      | origCopy i' e₀ =>
        dsimp only [partOf, speedupPartOf]
        split_ifs
        · exact ⟨(fun h ↦ by cases h), (by rintro (h | h | h) <;> cases h)⟩
        · exact ⟨(fun h ↦ by cases h), (by rintro (h | h | h) <;> cases h)⟩
      | outer i' v' j' =>
        change SpeedupPart.path v' j' = .path v j ↔
          AddedPathEdge.outer i' v' j' = .outer false v j ∨
          AddedPathEdge.outer i' v' j' = .outer true v j ∨
          AddedPathEdge.outer i' v' j' = .middle v j
        refine ⟨(fun h ↦ by cases h; cases i' <;> simp), ?_⟩
        rintro (h | h | h) <;> cases h <;> rfl
      | middle v' j' =>
        change SpeedupPart.path v' j' = .path v j ↔
          AddedPathEdge.middle v' j' = .outer false v j ∨
          AddedPathEdge.middle v' j' = .outer true v j ∨
          AddedPathEdge.middle v' j' = .middle v j
        refine ⟨(fun h ↦ by cases h; simp), ?_⟩
        rintro (h | h | h) <;> cases h; rfl
  have hM_part_in (p : SpeedupPart G' l b) : ∀ f ∈ M_part p, partOf f = p := by
    intro f hf; cases p with
    | rem _ => exact absurd hf (Finset.notMem_empty _)
    | copyVert i v =>
      dsimp only [M_part, M_copy] at hf
      have hps : ∀ g ∈ pairSubSubset GStar bStar (apVertMk (.copy i v))
          (B_copy i v) (hB_copy_sub i v) (hB_copy_card i v),
          partOf g = .copyVert i v := fun g hg ↦ by
        obtain ⟨_, _, _, _, rfl⟩ :=
          (pairSubSubset_props _ _ (hB_copy_sub i v) (hB_copy_card i v)).2.1 g hg
        rfl
      split_ifs at hf with hsub
      · rcases Finset.mem_union.mp hf with hf | hf
        · exact hps f hf
        · obtain ⟨e₀, he₀S, rfl⟩ := Finset.mem_map.mp hf
          have he₀H := Finset.mem_filter.mp (hS_sub v he₀S)
          change (if h : 0 < -w' e₀ then SpeedupPart.copyVert i (hneg_ends e₀ h).choose
            else SpeedupPart.rem _) = SpeedupPart.copyVert i v
          split_ifs with hneg
          · exact congrArg (SpeedupPart.copyVert i)
              (neg_w_unique_sub hneg_ends hneg hsub he₀H.2.1).symm
          · exact absurd he₀H.2.2 hneg
      · exact hps f hf
    | path v j =>
      exact (hpart_path_iff v j f).mpr (mem_pathMatching_isPathEdge l b v j _ hf)
  let M₁ : Finset E(GHat) := (Finset.univ.filter fun f ↦ f ∈ M_part (partOf f))
  have hM₁_inter (p : SpeedupPart G' l b) : M₁.filter (fun f ↦ partOf f = p) = M_part p := by
    ext f; simp only [M₁, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hf, hp⟩ ↦ hp ▸ hf, fun hf ↦ ⟨(hM_part_in p f hf).symm ▸ hf, hM_part_in p f hf⟩⟩
  have hM_copy_sub (i : Bool) (v : V(G')) : M_copy i v ⊆ M₁ := fun f hf ↦ by
    change f ∈ M_part (.copyVert i v) at hf
    rw [← hM₁_inter (.copyVert i v)] at hf; exact (Finset.mem_filter.mp hf).1
  have hM_path_sub (v : V(G')) (j : Fin (b v - l v)) : M_path v j ⊆ M₁ := fun f hf ↦ by
    change f ∈ M_part (.path v j) at hf
    rw [← hM₁_inter (.path v j)] at hf; exact (Finset.mem_filter.mp hf).1
  have hM₁_decomp : M₁ =
      ((Finset.univ : Finset (Bool × V(G'))).biUnion fun p ↦ M_copy p.1 p.2) ∪
      ((Finset.univ : Finset (Σ v : V(G'), Fin (b v - l v))).biUnion
        fun p ↦ M_path p.1 p.2) := by
    ext f; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Prod.exists, Sigma.exists]
    refine ⟨fun hf ↦ ?_, ?_⟩
    · have hf' : f ∈ M_part (partOf f) := (Finset.mem_filter.mp hf).2
      cases hp : partOf f with
      | copyVert i v => rw [hp] at hf'; exact Or.inl ⟨i, v, hf'⟩
      | path v j => rw [hp] at hf'; exact Or.inr ⟨v, j, hf'⟩
      | rem _ => rw [hp] at hf'; exact absurd hf' (Finset.notMem_empty _)
    · rintro (⟨i, v, hf⟩ | ⟨v, j, hf⟩)
      · exact hM_copy_sub i v hf
      · exact hM_path_sub v j hf
  have hdisj_copy_parts :
      (↑(Finset.univ : Finset (Bool × V(G'))) : Set (Bool × V(G'))).PairwiseDisjoint
        fun p ↦ M_copy p.1 p.2 := fun ⟨i₁, v₁⟩ _ ⟨i₂, v₂⟩ _ hne ↦
    Finset.disjoint_left.mpr fun f h1 h2 ↦ by
      have ha := hM_part_in (.copyVert i₁ v₁) f h1
      have hb := hM_part_in (.copyVert i₂ v₂) f h2
      cases ha.symm.trans hb; exact hne rfl
  have hdisj_path_parts :
      (↑(Finset.univ : Finset (Σ v : V(G'), Fin (b v - l v))) :
          Set (Σ v : V(G'), Fin (b v - l v))).PairwiseDisjoint
        fun p ↦ M_path p.1 p.2 := fun ⟨v₁, j₁⟩ _ ⟨v₂, j₂⟩ _ hne ↦
    Finset.disjoint_left.mpr fun f h1 h2 ↦ by
      have ha := hM_part_in (.path v₁ j₁) f h1
      have hb := hM_part_in (.path v₂ j₂) f h2
      cases ha.symm.trans hb; exact hne rfl
  have hdisj_cp :
      Disjoint ((Finset.univ : Finset (Bool × V(G'))).biUnion fun p ↦ M_copy p.1 p.2)
        ((Finset.univ : Finset (Σ v : V(G'), Fin (b v - l v))).biUnion
          fun p ↦ M_path p.1 p.2) := Finset.disjoint_left.mpr fun f h1 h2 ↦ by
    obtain ⟨p₁, _, hf1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨p₂, _, hf2⟩ := Finset.mem_biUnion.mp h2
    have heq := (hM_part_in (.copyVert p₁.1 p₁.2) f hf1).symm.trans
      (hM_part_in (.path p₂.1 p₂.2) f hf2)
    cases heq
  have hinc_M₁_sum (z : V(GHat)) :
      GHat.edgeIncCard M₁ z =
        (∑ i : Bool, ∑ v : V(G'), GHat.edgeIncCard (M_copy i v) z) +
          (∑ v : V(G'), ∑ j : Fin (b v - l v), GHat.edgeIncCard (M_path v j) z) := by
    rw [hM₁_decomp, Graph.edgeIncCard_union_of_disjoint hdisj_cp,
      edgeIncCard_biUnion_of_disjoint hdisj_copy_parts,
      edgeIncCard_biUnion_of_disjoint hdisj_path_parts,
      Fintype.sum_prod_type, Fintype.sum_sigma]
  have hdisj_copy (i : Bool) (v : V(G')) :
      Disjoint (pairSubSubset GStar bStar (apVertMk (.copy i v))
          (B_copy i v) (hB_copy_sub i v) (hB_copy_card i v))
        ((S_ch v).map ⟨fun e ↦ subEdgeMk (.origEdge (apEdgeMk (.origCopy i e))),
          fun _ _ h ↦ by cases Subtype.mk.inj h; rfl⟩) := by
    rw [Finset.disjoint_left]; intro f h1 h2
    obtain ⟨_, _, _, _, rfl⟩ :=
      (pairSubSubset_props _ _ (hB_copy_sub i v) (hB_copy_card i v)).2.1 f h1
    obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2; cases Subtype.mk.inj h
  have hinc_copy (i : Bool) (v : V(G')) (z : V(GHat)) :
      GHat.edgeIncCard (M_copy i v) z =
        (match z.1 with
        | .internal x _ => if x = apVertMk (.copy i v) then 1 else 0
        | .external x e₀ _ =>
          (if x = apVertMk (.copy i v) ∧ e₀ ∈ B_copy i v then 1 else 0) +
          (if ∃ e : E(G'), role v = .sub ∧ e ∈ S_ch v ∧ e₀ = apEdgeMk (.origCopy i e) ∧
              (x = apVertMk (.copy i v) ∨ ∃ u : V(G'),
                x = apVertMk (.copy i u) ∧ G'.Inc e.1 u.1)
            then 1 else 0)) := by
    have hps := pairSubSubset_props _ _ (hB_copy_sub i v) (hB_copy_card i v)
    let gS : E(G') ↪ E(GHat) := ⟨fun e ↦ subEdgeMk (.origEdge (apEdgeMk (.origCopy i e))),
      fun _ _ h ↦ by cases Subtype.mk.inj h; rfl⟩
    have hS_inc (z' : V(GHat)) :
        GHat.edgeIncCard ((S_ch v).map gS) z' =
          match z'.1 with
          | .internal _ _ => 0
          | .external x e₀ _ =>
            if ∃ e ∈ S_ch v, e₀ = apEdgeMk (.origCopy i e) then 1 else 0 := by
      rcases z' with ⟨z', _⟩; cases z' with
      | internal x k =>
        rw [Graph.edgeIncCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f hf; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hf
        exact substituteGraph_not_inc_origEdge_internal _ _ _
      | external x e₀ hinc₀ =>
        rw [Graph.edgeIncCard_def, Finset.filter_map, Finset.card_map]
        have hfilt : ((S_ch v).filter ((fun e' : E(GHat) ↦
            GHat.Inc e'.1 (.external x e₀ hinc₀)) ∘ gS)) =
            (S_ch v).filter fun e ↦ e₀ = apEdgeMk (.origCopy i e) := by
          ext e; simp only [Finset.mem_filter, Function.comp_apply]
          refine and_congr_right fun _ ↦ ?_
          change GHat.Inc (.origEdge (apEdgeMk (.origCopy i e))) (.external x e₀ hinc₀) ↔ _
          rw [substituteGraph_inc_origEdge_external]
        dsimp only; rw [hfilt]; split_ifs with hex
        · obtain ⟨e, heS, rfl⟩ := hex
          refine Finset.card_eq_one.mpr ⟨e, ?_⟩
          ext e'; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, heq⟩ ↦ by cases Subtype.mk.inj heq; rfl,
            fun heq ↦ by subst heq; exact ⟨heS, rfl⟩⟩
        · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e heS heq ↦
            hex ⟨e, heS, heq⟩)
    dsimp only [M_copy]
    split_ifs with hsub
    · rw [Graph.edgeIncCard_union_of_disjoint (hdisj_copy i v), hS_inc]
      rcases z with ⟨z, _⟩; cases z with
      | internal y k =>
        change GHat.edgeIncCard _ (subVertMk (.internal y k)) + 0 = _
        rw [hps.2.2.1 y k, add_zero]
      | external y e₀ hinc₀ =>
        change GHat.edgeIncCard _ (subVertMk (.external y e₀ hinc₀)) + _ = _
        rw [hps.2.2.2 y e₀ hinc₀]; dsimp only; congr 1
        split_ifs with hex hcond hcond
        · rfl
        · obtain ⟨e, heS, rfl⟩ := hex
          have hy_ex : y = apVertMk (.copy i v) ∨
              ∃ u : V(G'), y = apVertMk (.copy i u) ∧ G'.Inc e.1 u.1 := by
            rcases hy : y.1 with ⟨i', u⟩ | ⟨_, _, _⟩
            · have hi' : i' = i := ((addedPathGraph_inc_origCopy_copy i i' e u).mp
                (hy ▸ hinc₀)).1
              have hincu : G'.Inc e.1 u.1 := ((addedPathGraph_inc_origCopy_copy i i' e u).mp
                (hy ▸ hinc₀)).2
              exact Or.inr ⟨u, Subtype.ext (hi' ▸ hy), hincu⟩
            · exact absurd (hy ▸ hinc₀) (addedPathGraph_not_inc_origCopy_central _ _ _ _ _)
          exact absurd ⟨e, hsub, heS, rfl, hy_ex⟩ hcond
        · obtain ⟨e, _, heS, heq, _⟩ := hcond
          exact absurd ⟨e, heS, heq⟩ hex
        · rfl
    · rcases z with ⟨z, _⟩; cases z with
      | internal y k =>
        change GHat.edgeIncCard _ (subVertMk (.internal y k)) = _
        rw [hps.2.2.1 y k]
      | external y e₀ hinc₀ =>
        change GHat.edgeIncCard _ (subVertMk (.external y e₀ hinc₀)) = _
        rw [hps.2.2.2 y e₀ hinc₀]; dsimp only; symm
        rw [ite_eq_right (by rintro ⟨_, hr, _⟩; exact hsub hr :
            ¬ ∃ e, role v = .sub ∧ e ∈ S_ch v ∧
              e₀ = apEdgeMk (.origCopy i e) ∧
              (y = apVertMk (.copy i v) ∨
                ∃ u, y = apVertMk (.copy i u) ∧ G'.Inc e.1 u.1)),
          add_zero]
  have hinc_path (v : V(G')) (j : Fin (b v - l v)) (z : V(GHat)) :
      GHat.edgeIncCard (M_path v j) z =
        match z.1 with
        | .internal x _ =>
          if x = apVertMk (.central false v j) ∨ x = apVertMk (.central true v j) then 1 else 0
        | .external x e₀ _ =>
          if (x = apVertMk (.central false v j) ∨ x = apVertMk (.central true v j)) ∧
              (e₀ = apEdgeMk (.outer false v j) ∨ e₀ = apEdgeMk (.outer true v j) ∨
                e₀ = apEdgeMk (.middle v j)) then 1
          else if ¬ (hasDrop v ∧ j.1 = 0) ∧
              ((x = apVertMk (.copy false v) ∧ e₀ = apEdgeMk (.outer false v j)) ∨
               (x = apVertMk (.copy true v) ∧ e₀ = apEdgeMk (.outer true v j))) then 1
          else 0 := by
    rw [pathMatching_edgeIncCard]; rcases z with ⟨z₁, _⟩
    cases z₁ with
    | internal _ _ => rfl
    | external _ _ _ => simp only [decide_eq_true_eq]
  have hne_cent_copy (i₁ i₂ : Bool) (v₁ v₂ : V(G')) (j₁ : Fin (b v₁ - l v₁)) :
      apVertMk (.central i₁ v₁ j₁) ≠ apVertMk (.copy i₂ v₂) := fun h ↦ by
    cases Subtype.mk.inj h
  have hne_cent_ne (i₁ i₂ : Bool) {v₁ v₂ : V(G')} {j₁ : Fin (b v₁ - l v₁)}
      {j₂ : Fin (b v₂ - l v₂)} (hne : v₁ ≠ v₂ ∨ ¬ HEq j₁ j₂) :
      apVertMk (.central i₁ v₁ j₁) ≠ apVertMk (.central i₂ v₂ j₂) := fun h ↦ by
    cases Subtype.mk.inj h; exact hne.elim (fun hv ↦ hv rfl) (fun hj ↦ hj HEq.rfl)
  have hinc_int (x : V(GStar)) (k : Fin (GStar.incidenceCount x.1 - bStar x)) :
      GHat.edgeIncCard M₁ (subVertMk (.internal x k)) = 1 := by
    rw [hinc_M₁_sum]
    rcases hx : x.1 with ⟨i₀, v₀⟩ | ⟨i₀, v₀, j₀⟩
    · have hx' : x = apVertMk (.copy i₀ v₀) := Subtype.ext hx
      subst hx'
      have hc : (∑ i : Bool, ∑ v : V(G'), GHat.edgeIncCard (M_copy i v)
          (subVertMk (.internal (apVertMk (.copy i₀ v₀)) k))) = 1 := by
        simp_rw [hinc_copy]
        rw [Finset.sum_eq_single i₀ _ (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single v₀ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
        · simp
        · intro v _ hne; simp [Subtype.ext_iff, hne.symm]
        · intro i _ hne
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          simp [Subtype.ext_iff, hne.symm]
      have hp : (∑ v : V(G'), ∑ j : Fin (b v - l v), GHat.edgeIncCard (M_path v j)
          (subVertMk (.internal (apVertMk (.copy i₀ v₀)) k))) = 0 := by
        simp_rw [hinc_path]; refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        simp [(hne_cent_copy false i₀ v v₀ j).symm, (hne_cent_copy true i₀ v v₀ j).symm]
      omega
    · have hx' : x = apVertMk (.central i₀ v₀ j₀) := Subtype.ext hx
      subst hx'
      have hc : (∑ i : Bool, ∑ v : V(G'), GHat.edgeIncCard (M_copy i v)
          (subVertMk (.internal (apVertMk (.central i₀ v₀ j₀)) k))) = 0 := by
        simp_rw [hinc_copy]; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
        simp [hne_cent_copy i₀ i v₀ v j₀]
      have hp : (∑ v : V(G'), ∑ j : Fin (b v - l v), GHat.edgeIncCard (M_path v j)
          (subVertMk (.internal (apVertMk (.central i₀ v₀ j₀)) k))) = 1 := by
        simp_rw [hinc_path]
        rw [Finset.sum_eq_single v₀ _ (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single j₀ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
        · cases i₀ <;> simp
        · intro j _ hne
          have hj : ¬ HEq j₀ j := fun hh ↦ hne (eq_of_heq hh).symm
          simp [hne_cent_ne i₀ false (Or.inr hj), hne_cent_ne i₀ true (Or.inr hj)]
        · intro v _ hne; refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [hne_cent_ne i₀ false (Or.inl hne.symm), hne_cent_ne i₀ true (Or.inl hne.symm)]
      omega
  have hinc_ext_central (i₀ : Bool) (v₀ : V(G')) (j₀ : Fin (b v₀ - l v₀))
      (e₀ : E(GStar)) (hinc₀ : GStar.Inc e₀.1 (apVertMk (.central i₀ v₀ j₀)).1) :
      GHat.edgeIncCard M₁
        (subVertMk (.external (apVertMk (.central i₀ v₀ j₀)) e₀ hinc₀)) = 1 := by
    rw [hinc_M₁_sum]
    have hc : (∑ i : Bool, ∑ v : V(G'), GHat.edgeIncCard (M_copy i v)
        (subVertMk (.external (apVertMk (.central i₀ v₀ j₀)) e₀ hinc₀))) = 0 := by
      simp_rw [hinc_copy]; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      split_ifs with ha hb hb
      · exact absurd ha.1 (hne_cent_copy i₀ i v₀ v j₀)
      · exact absurd ha.1 (hne_cent_copy i₀ i v₀ v j₀)
      · rcases hb with ⟨_, _, _, _, hbad | ⟨_, hbad, _⟩⟩ <;> cases Subtype.mk.inj hbad
      · rfl
    have he_cond : e₀ = apEdgeMk (.outer false v₀ j₀) ∨ e₀ = apEdgeMk (.outer true v₀ j₀) ∨
        e₀ = apEdgeMk (.middle v₀ j₀) := by
      rcases e₀ with ⟨e₀', _⟩; cases e₀' with
      | origCopy _ _ => exact absurd hinc₀ (addedPathGraph_not_inc_origCopy_central _ _ _ _ _)
      | outer i' v' j' =>
        obtain ⟨hi', hv', hj'⟩ := (addedPathGraph_inc_outer_central i' i₀ v' v₀ j' j₀).mp hinc₀
        cases hv'; cases hj'; cases hi'; cases i₀ <;> simp
      | middle v' j' =>
        obtain ⟨hv', hj'⟩ := (addedPathGraph_inc_middle_central i₀ v' v₀ j' j₀).mp hinc₀
        cases hv'; cases hj'; simp
    have hp : (∑ v : V(G'), ∑ j : Fin (b v - l v), GHat.edgeIncCard (M_path v j)
        (subVertMk (.external (apVertMk (.central i₀ v₀ j₀)) e₀ hinc₀))) = 1 := by
      simp_rw [hinc_path]
      rw [Finset.sum_eq_single v₀ _ (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single j₀ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · have hxc : apVertMk (.central i₀ v₀ j₀) = apVertMk (.central false v₀ j₀) ∨
            apVertMk (.central i₀ v₀ j₀) = apVertMk (.central true v₀ j₀) := by
          cases i₀
          · exact Or.inl rfl
          · exact Or.inr rfl
        rw [ite_eq_left ⟨hxc, he_cond⟩]
      · intro j _ hne
        have hj : ¬ HEq j₀ j := fun hh ↦ hne (eq_of_heq hh).symm
        simp [hne_cent_ne i₀ false (Or.inr hj), hne_cent_ne i₀ true (Or.inr hj),
          hne_cent_copy i₀ false v₀ v₀ j₀, hne_cent_copy i₀ true v₀ v₀ j₀]
      · intro v _ hne; refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hne_cent_ne i₀ false (Or.inl hne.symm), hne_cent_ne i₀ true (Or.inl hne.symm),
          hne_cent_copy i₀ false v₀ v j₀, hne_cent_copy i₀ true v₀ v j₀]
    omega
  have hinc_ext_copy_outer (i₀ : Bool) (v₀ : V(G')) (j₀ : Fin (b v₀ - l v₀))
      (hinc₀ : GStar.Inc (apEdgeMk (.outer i₀ v₀ j₀)).1 (apVertMk (.copy i₀ v₀)).1) :
      GHat.edgeIncCard M₁ (subVertMk (.external (apVertMk (.copy i₀ v₀))
        (apEdgeMk (.outer i₀ v₀ j₀)) hinc₀)) = 1 := by
    have horig : role v₀ = .orig := by
      have hlt := j₀.isLt
      cases hr : role v₀
      · rfl
      · exfalso; have := hsub_tight v₀ hr; omega
      · exfalso; have := hglob_tight v₀ hr; omega
    rw [hinc_M₁_sum]
    have hc : (∑ i : Bool, ∑ v : V(G'), GHat.edgeIncCard (M_copy i v)
        (subVertMk (.external (apVertMk (.copy i₀ v₀))
          (apEdgeMk (.outer i₀ v₀ j₀)) hinc₀))) =
        if apEdgeMk (.outer i₀ v₀ j₀) ∈ B_copy i₀ v₀ then 1 else 0 := by
      simp_rw [hinc_copy]
      rw [Finset.sum_eq_single i₀ _ (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single v₀ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · have hno : ¬ ∃ e : E(G'), role v₀ = .sub ∧ e ∈ S_ch v₀ ∧
            apEdgeMk (.outer i₀ v₀ j₀) = apEdgeMk (.origCopy i₀ e) ∧
            ((apVertMk (.copy i₀ v₀) : V(GStar)) = apVertMk (.copy i₀ v₀) ∨
              ∃ u : V(G'), (apVertMk (.copy i₀ v₀) : V(GStar)) = apVertMk (.copy i₀ u) ∧
                G'.Inc e.1 u.1) := by
          rintro ⟨_, _, _, h, _⟩; cases Subtype.mk.inj h
        rw [ite_eq_right hno, add_zero]
        simp only [true_and]
      · intro v _ hne
        have h1 : (apVertMk (.copy i₀ v₀) : V(GStar)) ≠ apVertMk (.copy i₀ v) := fun h ↦ by
          cases Subtype.mk.inj h; exact hne rfl
        have h2 : ¬ ∃ e : E(G'), role v = .sub ∧ e ∈ S_ch v ∧
            apEdgeMk (.outer i₀ v₀ j₀) = apEdgeMk (.origCopy i₀ e) ∧
            ((apVertMk (.copy i₀ v₀) : V(GStar)) = apVertMk (.copy i₀ v) ∨
              ∃ u : V(G'), (apVertMk (.copy i₀ v₀) : V(GStar)) = apVertMk (.copy i₀ u) ∧
                G'.Inc e.1 u.1) := by
          rintro ⟨_, _, _, h, _⟩; cases Subtype.mk.inj h
        rw [ite_eq_right fun h ↦ h1 h.1, ite_eq_right h2]; rfl
      · intro i _ hne; refine Finset.sum_eq_zero fun v _ ↦ ?_
        have h1 : (apVertMk (.copy i₀ v₀) : V(GStar)) ≠ apVertMk (.copy i v) := fun h ↦ by
          cases Subtype.mk.inj h; exact hne rfl
        have h2 : ¬ ∃ e : E(G'), role v = .sub ∧ e ∈ S_ch v ∧
            apEdgeMk (.outer i₀ v₀ j₀) = apEdgeMk (.origCopy i e) ∧
            ((apVertMk (.copy i₀ v₀) : V(GStar)) = apVertMk (.copy i v) ∨
              ∃ u : V(G'), (apVertMk (.copy i₀ v₀) : V(GStar)) = apVertMk (.copy i u) ∧
                G'.Inc e.1 u.1) := by
          rintro ⟨_, _, _, h, _⟩; cases Subtype.mk.inj h
        rw [ite_eq_right fun h ↦ h1 h.1, ite_eq_right h2]; rfl
    have hp : (∑ v : V(G'), ∑ j : Fin (b v - l v), GHat.edgeIncCard (M_path v j)
        (subVertMk (.external (apVertMk (.copy i₀ v₀))
          (apEdgeMk (.outer i₀ v₀ j₀)) hinc₀))) =
        if ¬ (hasDrop v₀ ∧ j₀.1 = 0) then 1 else 0 := by
      simp_rw [hinc_path]
      rw [Finset.sum_eq_single v₀ _ (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single j₀ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · have hco : ((apVertMk (.copy i₀ v₀) : V(GStar)) = apVertMk (.copy false v₀) ∧
              (apEdgeMk (.outer i₀ v₀ j₀) : E(GStar)) = apEdgeMk (.outer false v₀ j₀)) ∨
            ((apVertMk (.copy i₀ v₀) : V(GStar)) = apVertMk (.copy true v₀) ∧
              (apEdgeMk (.outer i₀ v₀ j₀) : E(GStar)) = apEdgeMk (.outer true v₀ j₀)) := by
          cases i₀
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        simp only [(hne_cent_copy false i₀ v₀ v₀ j₀).symm, (hne_cent_copy true i₀ v₀ v₀ j₀).symm,
          false_or, false_and, and_true, ↓reduceIte, hco]
      · intro j _ hne
        have ho1 : (apEdgeMk (.outer i₀ v₀ j₀) : E(GStar)) ≠
            apEdgeMk (.outer false v₀ j) := fun h ↦ by
          cases Subtype.mk.inj h; exact hne rfl
        have ho2 : (apEdgeMk (.outer i₀ v₀ j₀) : E(GStar)) ≠
            apEdgeMk (.outer true v₀ j) := fun h ↦ by
          cases Subtype.mk.inj h; exact hne rfl
        simp [(hne_cent_copy false i₀ v₀ v₀ j).symm, (hne_cent_copy true i₀ v₀ v₀ j).symm,
          ho1, ho2]
      · intro v _ hne; refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hx1 : (apVertMk (.copy i₀ v₀) : V(GStar)) ≠ apVertMk (.copy false v) := fun h ↦ by
          cases Subtype.mk.inj h; exact hne rfl
        have hx2 : (apVertMk (.copy i₀ v₀) : V(GStar)) ≠ apVertMk (.copy true v) := fun h ↦ by
          cases Subtype.mk.inj h; exact hne rfl
        simp [(hne_cent_copy false i₀ v v₀ j).symm, (hne_cent_copy true i₀ v v₀ j).symm,
          hx1, hx2]
    have hbout := hB_copy_out i₀ v₀ horig j₀
    rw [hc, hp];    by_cases hdj : hasDrop v₀ ∧ j₀.1 = 0
    · rw [ite_eq_left (hbout.1 hdj), ite_eq_right (fun h ↦ h hdj)]
    · rw [ite_eq_right (hbout.2 hdj), ite_eq_left hdj]
  have himp : ∀ z : V(GHat), IsImproperExternal z → GHat.edgeIncCard M₁ z = 1 := by
    rintro ⟨z, _⟩ hz; cases z with
    | internal _ _ => exact absurd hz (by simp [isImproperExternal_def])
    | external x e₀ hinc₀ =>
      rcases e₀ with ⟨e₀, _⟩; cases e₀ with
      | origCopy _ _ | middle _ _ => exact absurd hz (by simp [isImproperExternal_def])
      | outer i₁ v₁ j₁ =>
        rcases hx : x.1 with ⟨i₀, v₀⟩ | ⟨i₀, v₀, j₀⟩
        · obtain ⟨hi, hv⟩ := (addedPathGraph_inc_outer_copy i₁ i₀ v₁ v₀ j₁).mp (hx ▸ hinc₀)
          subst hi; subst hv
          have hx' : x = apVertMk (.copy i₀ v₀) := Subtype.ext hx
          subst hx'; exact hinc_ext_copy_outer i₀ v₀ j₁ hinc₀
        · have hx' : x = apVertMk (.central i₀ v₀ j₀) := Subtype.ext hx
          subst hx'; exact hinc_ext_central i₀ v₀ j₀ _ hinc₀
  have hinc_ext_copy_orig (i₀ : Bool) (v₀ : V(G')) (e₁ : E(G'))
      (hinc₀ : GStar.Inc (apEdgeMk (.origCopy i₀ e₁)).1 (apVertMk (.copy i₀ v₀)).1) :
      GHat.edgeIncCard M₁ (subVertMk (.external (apVertMk (.copy i₀ v₀))
        (apEdgeMk (.origCopy i₀ e₁)) hinc₀)) =
        (if apEdgeMk (.origCopy i₀ e₁) ∈ B_copy i₀ v₀ then 1 else 0) +
          (if ∃ u : V(G'), role u = .sub ∧ e₁ ∈ S_ch u then 1 else 0) ∧
      GHat.edgeIncCard M₁ (subVertMk (.external (apVertMk (.copy i₀ v₀))
        (apEdgeMk (.origCopy i₀ e₁)) hinc₀)) ≤ 1 := by
    have hinc_e₁ : G'.Inc e₁.1 v₀.1 := ((addedPathGraph_inc_origCopy_copy i₀ i₀ e₁ v₀).mp hinc₀).2
    have hp : (∑ v : V(G'), ∑ j : Fin (b v - l v), GHat.edgeIncCard (M_path v j)
        (subVertMk (.external (apVertMk (.copy i₀ v₀))
          (apEdgeMk (.origCopy i₀ e₁)) hinc₀))) = 0 := by
      simp_rw [hinc_path]; refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have ho1 : (apEdgeMk (.origCopy i₀ e₁) : E(GStar)) ≠
          apEdgeMk (.outer false v j) := fun h ↦ by
        cases Subtype.mk.inj h
      have ho2 : (apEdgeMk (.origCopy i₀ e₁) : E(GStar)) ≠
          apEdgeMk (.outer true v j) := fun h ↦ by
        cases Subtype.mk.inj h
      simp [(hne_cent_copy false i₀ v v₀ j).symm, (hne_cent_copy true i₀ v v₀ j).symm, ho1, ho2]
    have hc : (∑ i : Bool, ∑ v : V(G'), GHat.edgeIncCard (M_copy i v)
        (subVertMk (.external (apVertMk (.copy i₀ v₀)) (apEdgeMk (.origCopy i₀ e₁)) hinc₀))) =
        (if apEdgeMk (.origCopy i₀ e₁) ∈ B_copy i₀ v₀ then 1 else 0) +
          (if ∃ u : V(G'), role u = .sub ∧ e₁ ∈ S_ch u then 1 else 0) := by
      simp_rw [hinc_copy]
      rw [Finset.sum_eq_single i₀ _ (fun h ↦ absurd (Finset.mem_univ _) h), Finset.sum_add_distrib]
      · refine congrArg₂ (· + ·) ?_ ?_
        · rw [Finset.sum_eq_single v₀ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
          · simp only [true_and]
          · intro v _ hne
            have h1 : (apVertMk (.copy i₀ v₀) : V(GStar)) ≠ apVertMk (.copy i₀ v) := fun h ↦ by
              cases Subtype.mk.inj h; exact hne rfl
            simp [h1]
        · by_cases hex : ∃ u : V(G'), role u = .sub ∧ e₁ ∈ S_ch u
          · obtain ⟨u, hu_sub, hu_S⟩ := hex
            have heH := Finset.mem_filter.mp (hS_sub u hu_S)
            have huniq : ∀ v : V(G'), (∃ e : E(G'), role v = .sub ∧ e ∈ S_ch v ∧
                (apEdgeMk (.origCopy i₀ e₁) : E(GStar)) = apEdgeMk (.origCopy i₀ e) ∧
                ((apVertMk (.copy i₀ v₀) : V(GStar)) = apVertMk (.copy i₀ v) ∨
                  ∃ w : V(G'), (apVertMk (.copy i₀ v₀) : V(GStar)) = apVertMk (.copy i₀ w) ∧
                    G'.Inc e.1 w.1)) ↔ v = u := fun v ↦ by
              refine ⟨?_, ?_⟩
              · rintro ⟨e, hv_sub, heS, heq, _⟩
                obtain rfl : e = e₁ := by cases Subtype.mk.inj heq; rfl
                have heH' := Finset.mem_filter.mp (hS_sub v heS)
                exact (neg_w_unique_sub hneg_ends heH'.2.2 hv_sub heH'.2.1).trans
                  (neg_w_unique_sub hneg_ends heH.2.2 hu_sub heH.2.1).symm
              · rintro rfl
                exact ⟨e₁, hu_sub, hu_S, rfl, Or.inr ⟨v₀, rfl, hinc_e₁⟩⟩
            rw [ite_eq_left ⟨u, hu_sub, hu_S⟩,
              Finset.sum_eq_single u _ (fun h ↦ absurd (Finset.mem_univ _) h)]
            · rw [ite_eq_left ((huniq u).mpr rfl)]
            · intro v _ hne; rw [ite_eq_right ((huniq v).not.mpr hne)]
          · rw [ite_eq_right hex]
            refine Finset.sum_eq_zero fun v _ ↦ ite_eq_right ?_
            rintro ⟨e, hv_sub, heS, heq, _⟩
            obtain rfl : e = e₁ := by cases Subtype.mk.inj heq; rfl
            exact hex ⟨v, hv_sub, heS⟩
      · intro i _ hne; refine Finset.sum_eq_zero fun v _ ↦ ?_
        have h1 : (apVertMk (.copy i₀ v₀) : V(GStar)) ≠ apVertMk (.copy i v) := fun h ↦ by
          cases Subtype.mk.inj h; exact hne rfl
        have h2 : ¬ ∃ e : E(G'), role v = .sub ∧ e ∈ S_ch v ∧
            (apEdgeMk (.origCopy i₀ e₁) : E(GStar)) = apEdgeMk (.origCopy i e) ∧
            ((apVertMk (.copy i₀ v₀) : V(GStar)) = apVertMk (.copy i v) ∨
              ∃ u : V(G'), (apVertMk (.copy i₀ v₀) : V(GStar)) = apVertMk (.copy i u) ∧
                G'.Inc e.1 u.1) := by
          rintro ⟨_, _, _, h, _⟩; cases Subtype.mk.inj h; exact hne rfl
        rw [ite_eq_right fun h ↦ h1 h.1, ite_eq_right h2]; rfl
    have hformula : GHat.edgeIncCard M₁ (subVertMk (.external (apVertMk (.copy i₀ v₀))
        (apEdgeMk (.origCopy i₀ e₁)) hinc₀)) =
        (if apEdgeMk (.origCopy i₀ e₁) ∈ B_copy i₀ v₀ then 1 else 0) +
          (if ∃ u : V(G'), role u = .sub ∧ e₁ ∈ S_ch u then 1 else 0) := by
      rw [hinc_M₁_sum, hp, hc, add_zero]
    refine ⟨hformula, ?_⟩
    rw [hformula]
    by_cases hB : apEdgeMk (.origCopy i₀ e₁) ∈ B_copy i₀ v₀ <;>
      by_cases hex : ∃ u : V(G'), role u = .sub ∧ e₁ ∈ S_ch u
    · exfalso; obtain ⟨u, hu_sub, hu_S⟩ := hex
      cases hr : role v₀
      · have hu0 := hu0_of_S_ch u hu_sub e₁ hu_S v₀ hr hinc_e₁
        exact hB_copy_u0 i₀ v₀ hr e₁ hu0 hB
      · have heH := Finset.mem_filter.mp (hS_sub u hu_S)
        have hueq : v₀ = u := (neg_w_unique_sub hneg_ends heH.2.2 hr hinc_e₁).trans
          (neg_w_unique_sub hneg_ends heH.2.2 hu_sub heH.2.1).symm
        subst hueq; exact hB_copy_S i₀ v₀ hr e₁ hu_S hB
      · have heH := Finset.mem_filter.mp (hS_sub u hu_S)
        have hw0 := hglob_zero v₀ e₁ hr hinc_e₁
        linarith [heH.2.2]
    · rw [ite_eq_left hB, ite_eq_right hex]
    · rw [ite_eq_right hB, ite_eq_left hex]
    · rw [ite_eq_right hB, ite_eq_right hex]; exact Nat.zero_le _
  have hM₁_01 : GHat.IsIntervalMatching 0 1 M₁ := by
    rw [Graph.isIntervalMatching_def]
    rintro ⟨z, _⟩; refine ⟨Nat.zero_le _, ?_⟩
    cases z with
    | internal x k => rw [hinc_int x k]; exact le_rfl
    | external x e₀ hinc₀ =>
      rcases e₀ with ⟨e₀', _⟩; cases e₀' with
      | outer i₁ v₁ j₁ =>
        rw [himp (subVertMk (.external x _ hinc₀)) (by simp [isImproperExternal_def])]
        exact le_rfl
      | middle v₁ j₁ =>
        rcases hx : x.1 with ⟨i₀, v₀⟩ | ⟨i₀, v₀, j₀⟩
        · exact absurd (hx ▸ hinc₀) (addedPathGraph_not_inc_middle_copy _ _ _ _)
        · have hx' : x = apVertMk (.central i₀ v₀ j₀) := Subtype.ext hx
          subst hx'; exact (hinc_ext_central i₀ v₀ j₀ _ hinc₀).le
      | origCopy i₁ e₁ =>
        rcases hx : x.1 with ⟨i₀, v₀⟩ | ⟨i₀, v₀, j₀⟩
        · have hi : i₀ = i₁ := ((addedPathGraph_inc_origCopy_copy i₁ i₀ e₁ v₀).mp
            (hx ▸ hinc₀)).1
          subst i₀
          have hx' : x = apVertMk (.copy i₁ v₀) := Subtype.ext hx
          subst hx'; exact (hinc_ext_copy_orig i₁ v₀ e₁ hinc₀).2
        · exact absurd (hx ▸ hinc₀) (addedPathGraph_not_inc_origCopy_central _ _ _ _ _)
  have hM₁_max : ∀ N : Finset E(GHat), GHat.IsIntervalMatching 0 1 N →
      GHat.edgeWeightSum wHat N ≤ GHat.edgeWeightSum wHat M₁ := by
    intro N hN
    have hpart_le (p : SpeedupPart G' l b) :
        GHat.edgeWeightSum wHat (N.filter fun f ↦ partOf f = p) ≤
          GHat.edgeWeightSum wHat (M_part p) := by
      cases p with
      | rem g =>
        dsimp only [M_part]
        rw [Graph.edgeWeightSum_empty, Graph.edgeWeightSum_def]
        refine Finset.sum_nonpos fun f hf ↦ ?_
        obtain ⟨_, hp⟩ := Finset.mem_filter.mp hf
        rcases f with ⟨f₁, _⟩; cases f₁ with
        | subEdge x _ _ _ =>
          rcases hx : x.1 with ⟨_, _⟩ | ⟨_, _, _⟩ <;>
            (dsimp only [partOf, speedupPartOf] at hp; rw [hx] at hp; cases hp)
        | origEdge e =>
          rcases he : e.1 with ⟨i₀, e₀⟩ | ⟨i₀, v₀, j₀⟩ | ⟨v₀, j₀⟩
          · dsimp only [partOf, speedupPartOf] at hp; rw [he] at hp; dsimp only at hp
            split_ifs at hp with hneg
            have hw_nonpos : -w' e₀ ≤ 0 := not_lt.mp hneg
            change wHat (subEdgeMk (.origEdge e)) ≤ 0
            rw [show wHat (subEdgeMk (.origEdge e)) =
                substituteWeight GStar bStar wStar W (subEdgeMk (.origEdge e)) from rfl,
              substituteWeight_origEdge]
            dsimp only [wStar]
            have he_eq : e = apEdgeMk (.origCopy i₀ e₀) := Subtype.ext he
            rw [he_eq, addedPathWeight_origCopy]; exact hw_nonpos
          · dsimp only [partOf, speedupPartOf] at hp; rw [he] at hp; cases hp
          · dsimp only [partOf, speedupPartOf] at hp; rw [he] at hp; cases hp
      | path v j =>
        dsimp only [M_part, M_path]
        rw [pathMatching_weight l b w' v j _]
        exact pathPart_weight_le l b w' v j hN (Finset.filter_subset _ _)
          fun f hf ↦ (hpart_path_iff v j f).mp (Finset.mem_filter.mp hf).2
      | copyVert i v =>
        dsimp only [M_part, M_copy]
        exact speedup_copyVert_le l b w' role hsub_tight hneg_ends H_pos
          (fun u e ↦ by simp [H_pos]) S_ch hS_max B_copy hB_copy_sub hB_copy_card hN i v
    have hMpart_nonneg (p : SpeedupPart G' l b) : 0 ≤ GHat.edgeWeightSum wHat (M_part p) := by
      cases p with
      | rem _ => simp [M_part]
      | path v j =>
        dsimp only [M_part, M_path]; rw [pathMatching_weight l b w' v j _]; linarith
      | copyVert i v =>
        dsimp only [M_part, M_copy]
        have hps_nn : 0 ≤ GHat.edgeWeightSum wHat (pairSubSubset GStar bStar
            (apVertMk (.copy i v)) (B_copy i v) (hB_copy_sub i v) (hB_copy_card i v)) := by
          rw [maxAbsEdgeWeight_sub_card_weight]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
        split_ifs with hsub
        · rw [Graph.edgeWeightSum_union_of_disjoint _ (hdisj_copy i v)]
          refine add_nonneg hps_nn ?_
          rw [Graph.edgeWeightSum_def, Finset.sum_map]
          exact Finset.sum_nonneg fun e he ↦ by
            change 0 ≤ substituteWeight GStar bStar wStar W
              (subEdgeMk (.origEdge (apEdgeMk (.origCopy i e))))
            dsimp only [wStar]; rw [substituteWeight_origEdge, addedPathWeight_origCopy]
            exact (Finset.mem_filter.mp (hS_sub v he)).2.2.le
        · exact hps_nn
    let S := N.image partOf ∪ M₁.image partOf
    calc GHat.edgeWeightSum wHat N
        = ∑ p ∈ N.image partOf, GHat.edgeWeightSum wHat (N.filter fun f ↦ partOf f = p) := by
          rw [Graph.edgeWeightSum_def, ← Finset.sum_fiberwise_of_maps_to
            (fun _ hf ↦ Finset.mem_image_of_mem partOf hf)]
          exact Finset.sum_congr rfl fun _ _ ↦ (Graph.edgeWeightSum_def _ _ _).symm
      _ ≤ ∑ p ∈ N.image partOf, GHat.edgeWeightSum wHat (M_part p) :=
          Finset.sum_le_sum fun p _ ↦ hpart_le p
      _ ≤ ∑ p ∈ S, GHat.edgeWeightSum wHat (M_part p) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            fun p _ _ ↦ hMpart_nonneg p
      _ = ∑ p ∈ S, GHat.edgeWeightSum wHat (M₁.filter fun f ↦ partOf f = p) :=
          Finset.sum_congr rfl fun p _ ↦ by rw [hM₁_inter p]
      _ = GHat.edgeWeightSum wHat M₁ := by
          simp_rw [Graph.edgeWeightSum_def]
          exact Finset.sum_fiberwise_of_maps_to
            (fun _ hf ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem partOf hf))
            fun f ↦ wHat f
  have hunm_le : unmatchedCount GHat M₁ ≤
      2 * (∑ v ∈ origVerts, l v + ∑ v ∈ nonOrigVerts, b v) :=
    speedup_unmatchedCount_le l b w' role hcap hsub_tight hglob_tight hneg_ends horig_pos
      S_ch u0Edge hu0_spec B_copy hB_copy_sub hB_copy_card hB_copy_out hB_copy_u0 M₁
      hinc_int hinc_ext_central himp hinc_ext_copy_orig
  have hM₁_extr : IsExtremeMatching GHat wHat M₁ := isExtremeMatching_of_maxWeight hM₁_01 hM₁_max
  refine ⟨M₁, hM₁_extr, hM₁_max, hinc_int, himp, hunm_le, ?_, ?_⟩
  · intro M_perf hperf
    have h2 := (exists_extremeMatching_phase_seq wHat hperf hM₁_extr).2.1
    exact Nat.le_of_mul_le_mul_left (h2.trans_le hunm_le) (by decide)
  · rintro ⟨M_perf, hperf⟩
    obtain ⟨_, _, seq, _, _, _, hlast_perf, hlast_max⟩ :=
      exists_extremeMatching_phase_seq wHat hperf hM₁_extr
    let M_opt := seq ⟨M_perf.card - M₁.card, Nat.lt_succ_self _⟩
    have hGStar_max := (substitute_maxWeight_perfect_iff hbStar wStar W M_opt).mp
      ⟨hlast_perf, hlast_max⟩
    have hG'_min := (addedPath_maxWeight_iff_minWeight_proj (fun u ↦ (hcap u).1) w'
      (substituteProj GStar bStar M_opt)).mp ⟨hGStar_max.2.1, hGStar_max.2.2⟩
    exact ⟨addedPathProj G' l b false (substituteProj GStar bStar M_opt), hG'_min.2.1⟩

end ExtremeMatchingSpeedup

end Papers.arxiv_2405_00429
