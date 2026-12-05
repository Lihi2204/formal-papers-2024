module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randy Davila, "Artificial intelligence and
   machine learning generated conjectures with TxGraffiti", arXiv:2407.02731 (v1),
   https://arxiv.org/abs/2407.02731v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_2407_02731.TableBounds

/-!
# Table 1 Row 2: Zero Forcing Bound for Claw-Free Graphs

This module formalizes Table 1 Row 2 (`\label{tab:graph-theory-conjectures}`, Brimkov et al.) of
Randy Davila, *Artificial intelligence and machine learning generated conjectures with TxGraffiti*
(`arXiv:2407.02731v1`): for every finite claw-free graph $G$ without isolated vertices (and in
particular every finite nontrivial connected claw-free graph), the zero forcing number $Z(G)$ is at
most the vertex cover number $\beta(G)$:
$$Z(G) \le \beta(G).$$

We also establish sharpness on $K_2$ and $C_4$, necessity of the no-isolated-vertices hypothesis on
$K_1$, and necessity of claw-freeness on $K_{1,3}$. All proofs rely solely on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_02731.vertexCoverNum_ne_top`
- `Papers.arxiv_2407_02731.coe_vertexCoverNum_toNat`
- `Papers.arxiv_2407_02731.zeroForcingNumber_le_vertexCoverNum_of_isClawFree`
- `Papers.arxiv_2407_02731.zeroForcingNumber_le_vertexCoverNum_toNat_of_isClawFree`
- `Papers.arxiv_2407_02731.zeroForcingNumber_le_vertexCoverNum_of_connected_of_isClawFree`
- `Papers.arxiv_2407_02731.zeroForcingNumber_eq_vertexCoverNum_top_fin_two`
- `Papers.arxiv_2407_02731.zeroForcingNumber_eq_vertexCoverNum_cycleGraph_four`
- `Papers.arxiv_2407_02731.not_zeroForcingNumber_le_vertexCoverNum_bot_fin_one`
- `Papers.arxiv_2407_02731.not_zeroForcingNumber_le_vertexCoverNum_starGraph_fin_four`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.02731v1`), Section 4
Table 1 (`\label{tab:graph-theory-conjectures}`, Row 2).

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2407_02731

section ZeroForcingBound

variable {V : Type*}

/-- On a finite vertex set, the vertex cover number `G.vertexCoverNum` is finite. -/
theorem vertexCoverNum_ne_top [Finite V] (G : SimpleGraph V) : G.vertexCoverNum ≠ ⊤ :=
  G.vertexCoverNum_ne_top_of_finite

/-- On a finite vertex set, coercing `G.vertexCoverNum.toNat` back to `ℕ∞` recovers
`G.vertexCoverNum`. -/
theorem coe_vertexCoverNum_toNat [Finite V] (G : SimpleGraph V) :
    (G.vertexCoverNum.toNat : ℕ∞) = G.vertexCoverNum :=
  ENat.natCast_toNat (vertexCoverNum_ne_top G)

private lemma ncard_neighborSet_inter_le_two [Finite V] {G : SimpleGraph V}
    (hclaw : G.IsClawFree) {W : Set V} (hW : G.IsIndepSet W) (u : V) :
    (G.neighborSet u ∩ W).ncard ≤ 2 := by
  classical
  cases nonempty_fintype V
  let Wf : Finset V := (Set.toFinite W).toFinset
  have hWf_indep : G.IsIndepSet (Wf : Set V) := by
    simpa [Wf] using hW
  have hrel := relDegree_le_two_of_isClawFree_of_isIndepSet hclaw hWf_indep u
  rw [G.relDegree_eq_card_filter u Wf] at hrel
  have heq : G.neighborSet u ∩ W = ((Wf.filter (G.Adj u) : Finset V) : Set V) := by
    ext w
    simp [Wf, and_comm]
  rw [heq, Set.ncard_coe_finset]
  exact hrel

private lemma ncard_neighborSet_inter_ne_one [Finite V] {G : SimpleGraph V} {C : Set V}
    {u : V} (hu : u ∈ C) :
    (G.neighborSet u ∩ (G.zeroForcingClosure C)ᶜ).ncard ≠ 1 := by
  intro hcard
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcard
  have huZ0 : u ∈ G.zeroForcingClosure C := G.subset_zeroForcingClosure C hu
  have hzf : G.ZeroForces (G.zeroForcingClosure C) u w := by
    rw [zeroForces_iff_neighborSet_sdiff_eq_singleton]
    exact ⟨huZ0, by simpa [Set.sdiff_eq] using hw⟩
  have hwZ0 : w ∈ G.zeroForcingClosure C := by
    rw [← G.zeroForcingStep_zeroForcingClosure C]
    exact Or.inr ⟨u, hzf⟩
  have hwW : w ∈ G.neighborSet u ∩ (G.zeroForcingClosure C)ᶜ := by
    rw [hw]
    exact Set.mem_singleton w
  exact hwW.2 hwZ0

private lemma mem_zeroForcingClosure_of_bipartiteWalk [Finite V] {G : SimpleGraph V}
    {C B' : Set V} (hZ0_sub : G.zeroForcingClosure C ⊆ G.zeroForcingClosure B')
    {C2 : Set V} (hC2_sub : C2 ⊆ C)
    (hC2_deg : ∀ u ∈ C2, (G.neighborSet u ∩ (G.zeroForcingClosure C)ᶜ).ncard = 2)
    (H : SimpleGraph V)
    (hH_adj : ∀ x y, H.Adj x y ↔
      G.Adj x y ∧ ((x ∈ C2 ∧ y ∈ (G.zeroForcingClosure C)ᶜ) ∨
        (x ∈ (G.zeroForcingClosure C)ᶜ ∧ y ∈ C2))) :
    ∀ {x y : V} (_ : H.Walk x y),
      x ∈ (G.zeroForcingClosure C)ᶜ → x ∈ G.zeroForcingClosure B' →
        y ∈ (G.zeroForcingClosure C)ᶜ → y ∈ G.zeroForcingClosure B'
  | _, _, .nil, _, hxZ, _ => hxZ
  | x, y, .cons h1 .nil, hxW, _, hyW => by
      rcases ((hH_adj x y).mp h1).2 with ⟨hxC2, _⟩ | ⟨_, hyC2⟩
      · exact False.elim (hxW (G.subset_zeroForcingClosure C (hC2_sub hxC2)))
      · exact False.elim (hyW (G.subset_zeroForcingClosure C (hC2_sub hyC2)))
  | x, _, .cons h1 (.cons h2 q), hxW, hxZ, hyW => by
      rename_i u w'
      have h1' := (hH_adj _ _).mp h1
      have h2' := (hH_adj _ _).mp h2
      have huC2 : u ∈ C2 :=
        h1'.2.elim (fun h ↦ False.elim (hxW (G.subset_zeroForcingClosure C (hC2_sub h.1))))
          (fun h ↦ h.2)
      have hw'W : w' ∈ (G.zeroForcingClosure C)ᶜ :=
        h2'.2.elim (fun h ↦ h.2)
          (fun h ↦ False.elim (h.1 (G.subset_zeroForcingClosure C (hC2_sub huC2))))
      have hw'Z : w' ∈ G.zeroForcingClosure B' := by
        by_cases hxw' : x = w'
        · exact hxw' ▸ hxZ
        · have hpair_sub : ({x, w'} : Set V) ⊆ G.neighborSet u ∩ (G.zeroForcingClosure C)ᶜ := by
            intro z hz
            rcases Set.mem_insert_iff.mp hz with rfl | hz'
            · exact ⟨h1'.1.symm, hxW⟩
            · rw [Set.mem_singleton_iff.mp hz']
              exact ⟨h2'.1, hw'W⟩
          have hpair_eq : ({x, w'} : Set V) = G.neighborSet u ∩ (G.zeroForcingClosure C)ᶜ := by
            refine Set.eq_of_subset_of_ncard_le hpair_sub ?_ (Set.toFinite _)
            rw [hC2_deg u huC2, Set.ncard_pair hxw']
          by_contra hw'nZ
          have hzf : G.ZeroForces (G.zeroForcingClosure B') u w' := by
            refine ⟨hZ0_sub (G.subset_zeroForcingClosure C (hC2_sub huC2)), hw'nZ, h2'.1,
              fun z hadj hznZ ↦ ?_⟩
            have hzW : z ∈ (G.zeroForcingClosure C)ᶜ := fun hzZ0 ↦ hznZ (hZ0_sub hzZ0)
            have hzmem : z ∈ ({x, w'} : Set V) := hpair_eq.symm ▸ ⟨hadj, hzW⟩
            rcases Set.mem_insert_iff.mp hzmem with rfl | hz'
            · exact False.elim (hznZ hxZ)
            · exact Set.mem_singleton_iff.mp hz'
          have : w' ∈ G.zeroForcingClosure B' := by
            rw [← G.zeroForcingStep_zeroForcingClosure B']
            exact Or.inr ⟨u, hzf⟩
          exact hw'nZ this
      exact mem_zeroForcingClosure_of_bipartiteWalk hZ0_sub hC2_sub hC2_deg H hH_adj q
        hw'W hw'Z hyW

/-- **Table 1 Row 2 (`\label{tab:graph-theory-conjectures}`, Brimkov et al.)**: for every finite
claw-free graph `G` with no isolated vertices, the zero forcing number $Z(G)$ is at most the vertex
cover number $\beta(G)$. -/
theorem zeroForcingNumber_le_vertexCoverNum_of_isClawFree [Finite V] {G : SimpleGraph V}
    (hclaw : G.IsClawFree) (hno_iso : G.HasNoIsolatedVertices) :
    (G.zeroForcingNumber : ℕ∞) ≤ G.vertexCoverNum := by
  classical
  cases nonempty_fintype V
  obtain ⟨C, hC_encard, hC_vc⟩ := G.vertexCoverNum_exists
  rw [← hC_encard, ← (Set.toFinite C).cast_ncard_eq]
  norm_cast
  let Z0 : Set V := G.zeroForcingClosure C
  let W : Set V := Z0ᶜ
  have hC_sub_Z0 : C ⊆ Z0 := G.subset_zeroForcingClosure C
  have hCc_indep : G.IsIndepSet Cᶜ := isIndepSet_compl_iff_isVertexCover.mpr hC_vc
  have hW_indep : G.IsIndepSet W := hCc_indep.mono (Set.compl_subset_compl.mpr hC_sub_Z0)
  let C2 : Set V := {u ∈ C | (G.neighborSet u ∩ W).ncard = 2}
  have hC2_sub : C2 ⊆ C := fun _ hu ↦ hu.1
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ G.Adj x y ∧ ((x ∈ C2 ∧ y ∈ W) ∨ (x ∈ W ∧ y ∈ C2))
      symm := ⟨fun _ _ ⟨hadj, hside⟩ ↦
        ⟨hadj.symm, hside.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩⟩
      loopless := ⟨fun x ⟨hadj, _⟩ ↦ G.loopless.irrefl x hadj⟩ }
  have hex_C2 : ∀ v ∈ W, ∃ u ∈ C2, H.Adj v u := by
    intro v hvW
    obtain ⟨u, hadj⟩ := hasNoIsolatedVertices_iff.mp hno_iso v
    have hvCc : v ∈ Cᶜ := fun hvC ↦ hvW (hC_sub_Z0 hvC)
    have huC : u ∈ C := by
      by_contra huCc
      exact hCc_indep hvCc huCc hadj.ne hadj
    have hpos : 0 < (G.neighborSet u ∩ W).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hadj.symm, hvW⟩
    have hle2 : (G.neighborSet u ∩ W).ncard ≤ 2 := ncard_neighborSet_inter_le_two hclaw hW_indep u
    have hne1 : (G.neighborSet u ∩ W).ncard ≠ 1 := ncard_neighborSet_inter_ne_one huC
    have huC2 : u ∈ C2 := ⟨huC, by omega⟩
    exact ⟨u, huC2, hadj, Or.inr ⟨hvW, huC2⟩⟩
  let K : Set H.ConnectedComponent := {c | ∃ v ∈ W, H.connectedComponentMk v = c}
  have : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk (fun c ↦ c.exists_rep)
  let vFun : K → V := fun c ↦ Classical.choose c.2
  have hvFun_W : ∀ c : K, vFun c ∈ W := fun c ↦ (Classical.choose_spec c.2).1
  have hvFun_comp : ∀ c : K, H.connectedComponentMk (vFun c) = c.1 :=
    fun c ↦ (Classical.choose_spec c.2).2
  let uFun : K → V := fun c ↦ Classical.choose (hex_C2 (vFun c) (hvFun_W c))
  have huFun_C2 : ∀ c : K, uFun c ∈ C2 :=
    fun c ↦ (Classical.choose_spec (hex_C2 (vFun c) (hvFun_W c))).1
  have hvu_adj : ∀ c : K, H.Adj (vFun c) (uFun c) :=
    fun c ↦ (Classical.choose_spec (hex_C2 (vFun c) (hvFun_W c))).2
  have huFun_comp : ∀ c : K, H.connectedComponentMk (uFun c) = c.1 := fun c ↦
    (ConnectedComponent.sound (hvu_adj c).symm.reachable).trans (hvFun_comp c)
  have hvFun_inj : Function.Injective vFun := fun c₁ c₂ h ↦
    Subtype.ext ((hvFun_comp c₁).symm.trans ((congrArg H.connectedComponentMk h).trans
      (hvFun_comp c₂)))
  have huFun_inj : Function.Injective uFun := fun c₁ c₂ h ↦
    Subtype.ext ((huFun_comp c₁).symm.trans ((congrArg H.connectedComponentMk h).trans
      (huFun_comp c₂)))
  let U : Set V := Set.range uFun
  let V0 : Set V := Set.range vFun
  have hU_sub_C : U ⊆ C := by
    rintro _ ⟨c, rfl⟩
    exact (huFun_C2 c).1
  have hV0_sub_W : V0 ⊆ W := by
    rintro _ ⟨c, rfl⟩
    exact hvFun_W c
  have hdisj : Disjoint (C \ U) V0 :=
    Set.disjoint_left.mpr fun x hxCU hxV0 ↦ hV0_sub_W hxV0 (hC_sub_Z0 hxCU.1)
  let B' : Set V := (C \ U) ∪ V0
  have hB'_card : B'.ncard = C.ncard := by
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_range_of_injective hvFun_inj, ← Set.ncard_range_of_injective huFun_inj,
      Set.ncard_sdiff_add_ncard_of_subset hU_sub_C (Set.toFinite C)]
  have hC_sub_step : C ⊆ G.zeroForcingStep B' := by
    intro u huC
    by_cases huU : u ∈ U
    · obtain ⟨c, rfl⟩ := huU
      refine Or.inr ⟨vFun c, Or.inr ⟨c, rfl⟩, ?_, (hvu_adj c).1, fun w hadj hwnB' ↦ ?_⟩
      · rintro (⟨_, hnU⟩ | ⟨c', hc'⟩)
        · exact hnU ⟨c, rfl⟩
        · exact hvFun_W c' (hc' ▸ hC_sub_Z0 (huFun_C2 c).1)
      · have hwC : w ∈ C := by
          by_contra hwCc
          exact hCc_indep (fun hvC ↦ hvFun_W c (hC_sub_Z0 hvC)) hwCc hadj.ne hadj
        have hwU : w ∈ U := by
          by_contra hwnU
          exact hwnB' (Or.inl ⟨hwC, hwnU⟩)
        obtain ⟨c', rfl⟩ := hwU
        have hH : H.Adj (vFun c) (uFun c') := ⟨hadj, Or.inr ⟨hvFun_W c, huFun_C2 c'⟩⟩
        have hcc' : c' = c := Subtype.ext
          ((huFun_comp c').symm.trans ((ConnectedComponent.sound hH.symm.reachable).trans
            (hvFun_comp c)))
        rw [hcc']
    · exact Or.inl (Or.inl ⟨huC, huU⟩)
  have hZ0_sub_Z : Z0 ⊆ G.zeroForcingClosure B' := by
    rw [← G.zeroForcingClosure_idem B']
    exact G.zeroForcingClosure_mono
      (hC_sub_step.trans (G.zeroForcingStep_subset_zeroForcingClosure B'))
  have hB'_zf : G.IsZeroForcingSet B' := by
    rw [isZeroForcingSet_iff, Set.eq_univ_iff_forall]
    intro v
    by_cases hvZ0 : v ∈ Z0
    · exact hZ0_sub_Z hvZ0
    · let c : K := ⟨H.connectedComponentMk v, v, hvZ0, rfl⟩
      have hreach : H.Reachable (vFun c) v :=
        ConnectedComponent.exact (hvFun_comp c)
      obtain ⟨p⟩ := hreach
      exact mem_zeroForcingClosure_of_bipartiteWalk hZ0_sub_Z hC2_sub (fun _ hu ↦ hu.2) H
        (fun _ _ ↦ Iff.rfl) p (hvFun_W c)
        (G.subset_zeroForcingClosure B' (Or.inr ⟨c, rfl⟩)) hvZ0
  exact (G.zeroForcingNumber_le_of_isZeroForcingSet hB'_zf).trans_eq hB'_card

/-- Natural-number form of **Table 1 Row 2**: for every finite claw-free graph `G` with no isolated
vertices, `G.zeroForcingNumber ≤ G.vertexCoverNum.toNat`. -/
theorem zeroForcingNumber_le_vertexCoverNum_toNat_of_isClawFree [Finite V] {G : SimpleGraph V}
    (hclaw : G.IsClawFree) (hno_iso : G.HasNoIsolatedVertices) :
    G.zeroForcingNumber ≤ G.vertexCoverNum.toNat := by
  have h := zeroForcingNumber_le_vertexCoverNum_of_isClawFree hclaw hno_iso
  rw [← coe_vertexCoverNum_toNat G] at h
  exact Nat.cast_le.mp h

/-- Connected form of **Table 1 Row 2**: for every finite nontrivial connected claw-free graph `G`,
$Z(G) \le \beta(G)$. -/
theorem zeroForcingNumber_le_vertexCoverNum_of_connected_of_isClawFree [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) (hclaw : G.IsClawFree) :
    (G.zeroForcingNumber : ℕ∞) ≤ G.vertexCoverNum :=
  zeroForcingNumber_le_vertexCoverNum_of_isClawFree hclaw
    (PaperLib.SimpleGraph.HasNoIsolatedVertices.connected hconn)

end ZeroForcingBound

section SharpnessAndNecessity

/-- **Sharpness of Table 1 Row 2 on $K_2$**: the complete graph on `Fin 2` is claw-free with no
isolated vertices and satisfies $Z(K_2) = \beta(K_2) = 1$. -/
theorem zeroForcingNumber_eq_vertexCoverNum_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsClawFree ∧
      (⊤ : SimpleGraph (Fin 2)).HasNoIsolatedVertices ∧
      ((⊤ : SimpleGraph (Fin 2)).zeroForcingNumber : ℕ∞) =
        (⊤ : SimpleGraph (Fin 2)).vertexCoverNum ∧
      (⊤ : SimpleGraph (Fin 2)).zeroForcingNumber = 1 := by
  have hclaw : (⊤ : SimpleGraph (Fin 2)).IsClawFree := by
    rw [isClawFree_iff]
    intro _ t _ ⟨_, hcard⟩
    have hle : t.card ≤ Fintype.card (Fin 2) := Finset.card_le_univ t
    rw [Fintype.card_fin] at hle
    omega
  have hno_iso : (⊤ : SimpleGraph (Fin 2)).HasNoIsolatedVertices :=
    hasNoIsolatedVertices_iff.mpr fun v ↦ by
      fin_cases v
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
  have hZ : (⊤ : SimpleGraph (Fin 2)).zeroForcingNumber = 1 := by
    rw [zeroForcingNumber_top, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hβ : (⊤ : SimpleGraph (Fin 2)).vertexCoverNum = 1 := by
    change (completeGraph (Fin 2)).vertexCoverNum = 1
    rw [vertexCoverNum_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    decide
  exact ⟨hclaw, hno_iso, by rw [hZ, hβ]; rfl, hZ⟩

/-- **Sharpness of Table 1 Row 2 on $C_4$**: the $4$-cycle `cycleGraph 4` is claw-free with no
isolated vertices and satisfies $Z(C_4) = \beta(C_4) = 2$. -/
theorem zeroForcingNumber_eq_vertexCoverNum_cycleGraph_four :
    (cycleGraph 4).IsClawFree ∧
      (cycleGraph 4).HasNoIsolatedVertices ∧
      ((cycleGraph 4).zeroForcingNumber : ℕ∞) = (cycleGraph 4).vertexCoverNum ∧
      (cycleGraph 4).zeroForcingNumber = 2 := by
  have hno_iso : (cycleGraph 4).HasNoIsolatedVertices :=
    hasNoIsolatedVertices_iff.mpr fun v ↦ by
      fin_cases v
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨0, by decide⟩
  have hβ_le : (cycleGraph 4).vertexCoverNum ≤ 2 := by
    have hvc : (cycleGraph 4).IsVertexCover (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      rw [← isIndepSet_compl_iff_isVertexCover]
      intro u hu v hv huv hadj
      fin_cases u <;> fin_cases v <;> revert hu hv huv hadj <;> decide
    have hcard : (({0, 2} : Finset (Fin 4)) : Set (Fin 4)).encard = 2 := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      decide
    exact hvc.vertexCoverNum_le.trans_eq hcard
  have hZ_ge : 2 ≤ (cycleGraph 4).zeroForcingNumber := by
    rw [le_zeroForcingNumber_iff]
    intro B hB
    by_contra hlt
    have hle1 : B.ncard ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hBe : B = ∅ := (Set.ncard_eq_zero (Set.toFinite B)).mp h0
      rw [hBe, isZeroForcingSet_empty_iff] at hB
      exact not_isEmpty_of_nonempty (Fin 4) hB
    · obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp h1
      have hstep : (cycleGraph 4).zeroForcingStep {a} = {a} := by
        ext v
        simp only [mem_zeroForcingStep, Set.mem_singleton_iff, or_iff_left_iff_imp]
        rintro ⟨u, hu, hv, hadj, huniq⟩
        rw [Set.mem_singleton_iff] at hu
        subst u
        exfalso
        fin_cases a <;> fin_cases v
        all_goals
          first
          | exact hv rfl
          | exact absurd hadj (by decide)
          | (first
              | exact absurd (huniq 1 (by decide) (by decide)) (by decide)
              | exact absurd (huniq 2 (by decide) (by decide)) (by decide)
              | exact absurd (huniq 3 (by decide) (by decide)) (by decide)
              | exact absurd (huniq 0 (by decide) (by decide)) (by decide))
      have hiter : ∀ n : ℕ, ((cycleGraph 4).zeroForcingStep)^[n] {a} = {a} := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih, hstep]
      have hcl : (cycleGraph 4).zeroForcingClosure {a} = {a} := by
        ext v
        simp [mem_zeroForcingClosure, hiter]
      rw [isZeroForcingSet_iff, hcl] at hB
      have hne : a + 1 ≠ a := by fin_cases a <;> decide
      exact hne (Set.mem_singleton_iff.mp (hB ▸ Set.mem_univ (a + 1)))
  have hle := zeroForcingNumber_le_vertexCoverNum_of_isClawFree isClawFree_cycleGraph_four hno_iso
  have hZ_eq : (cycleGraph 4).zeroForcingNumber = 2 := by
    have hZ_le : ((cycleGraph 4).zeroForcingNumber : ℕ∞) ≤ 2 := hle.trans hβ_le
    exact le_antisymm (Nat.cast_le.mp hZ_le) hZ_ge
  have hβ_eq : (cycleGraph 4).vertexCoverNum = 2 := by
    refine le_antisymm hβ_le ?_
    simpa [hZ_eq] using hle
  exact ⟨isClawFree_cycleGraph_four, hno_iso, by rw [hZ_eq, hβ_eq]; rfl, hZ_eq⟩

/-- **Necessity of `HasNoIsolatedVertices` in Table 1 Row 2**: the edgeless $1$-vertex graph $K_1$
(`⊥ : SimpleGraph (Fin 1)`) is claw-free yet satisfies $Z(K_1) = 1 > 0 = \beta(K_1)$. -/
theorem not_zeroForcingNumber_le_vertexCoverNum_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).IsClawFree ∧
      ¬ (((⊥ : SimpleGraph (Fin 1)).zeroForcingNumber : ℕ∞) ≤
        (⊥ : SimpleGraph (Fin 1)).vertexCoverNum) := by
  have hclaw : (⊥ : SimpleGraph (Fin 1)).IsClawFree := by
    rw [isClawFree_iff]
    intro _ t _ ⟨_, hcard⟩
    have hle : t.card ≤ Fintype.card (Fin 1) := Finset.card_le_univ t
    rw [Fintype.card_fin] at hle
    omega
  have hZ : (⊥ : SimpleGraph (Fin 1)).zeroForcingNumber = 1 := by
    rw [zeroForcingNumber_bot, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hβ : (⊥ : SimpleGraph (Fin 1)).vertexCoverNum = 0 :=
    vertexCoverNum_of_subsingleton
  refine ⟨hclaw, ?_⟩
  rw [hZ, hβ]
  decide

/-- **Necessity of `IsClawFree` in Table 1 Row 2**: the claw graph $K_{1,3}$
(`starGraph (0 : Fin 4)`) is connected with no isolated vertices, fails claw-freeness, and
satisfies $Z(K_{1,3}) = 2 > 1 = \beta(K_{1,3})$. -/
theorem not_zeroForcingNumber_le_vertexCoverNum_starGraph_fin_four :
    (starGraph (0 : Fin 4)).Connected ∧
      (starGraph (0 : Fin 4)).HasNoIsolatedVertices ∧
      ¬ (starGraph (0 : Fin 4)).IsClawFree ∧
      ¬ (((starGraph (0 : Fin 4)).zeroForcingNumber : ℕ∞) ≤
        (starGraph (0 : Fin 4)).vertexCoverNum) := by
  have hconn : (starGraph (0 : Fin 4)).Connected := connected_starGraph (0 : Fin 4)
  have hno_iso : (starGraph (0 : Fin 4)).HasNoIsolatedVertices :=
    PaperLib.SimpleGraph.HasNoIsolatedVertices.connected hconn
  have hnot_bound : ¬ (((starGraph (0 : Fin 4)).zeroForcingNumber : ℕ∞) ≤
      (starGraph (0 : Fin 4)).vertexCoverNum) := by
    have hZ : (starGraph (0 : Fin 4)).zeroForcingNumber = 2 := by
      have hcard : 3 ≤ Nat.card (Fin 4) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fin]
        decide
      rw [zeroForcingNumber_starGraph (0 : Fin 4) hcard, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hβ_le : (starGraph (0 : Fin 4)).vertexCoverNum ≤ 1 := by
      have hvc : (starGraph (0 : Fin 4)).IsVertexCover ({0} : Set (Fin 4)) := by
        rw [← isIndepSet_compl_iff_isVertexCover]
        intro u hu v hv _ hadj
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu hv
        rcases (starGraph_adj.mp hadj).2 with rfl | rfl
        · exact hu rfl
        · exact hv rfl
      simpa using hvc.vertexCoverNum_le
    intro hle
    have hle1 : ((starGraph (0 : Fin 4)).zeroForcingNumber : ℕ∞) ≤ 1 := hle.trans hβ_le
    rw [hZ] at hle1
    exact absurd hle1 (by decide)
  exact ⟨hconn, hno_iso,
    fun hclaw ↦ hnot_bound (zeroForcingNumber_le_vertexCoverNum_of_isClawFree hclaw hno_iso),
    hnot_bound⟩

end SharpnessAndNecessity

end Papers.arxiv_2407_02731
