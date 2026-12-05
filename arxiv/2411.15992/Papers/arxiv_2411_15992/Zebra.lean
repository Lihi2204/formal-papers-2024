module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Lerner, "The Heawood approach to
   Tait colorings and defining vertex sets", arXiv:2411.15992, https://arxiv.org/abs/2411.15992v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15992.ZebraDecomp

/-!
# Decomposition of Main-SLE Supports into Disjoint Zebras

This module proves E. Yu. Lerner's characterization of all supports of linear combinations of
equations in the main SLE on a finite `2`-vertex-connected cubic planar map (`arXiv:2411.15992v1`):
every support of the main SLE is a finite union of zebras with pairwise disjoint zebra bodies, and
conversely every finite union of zebras with pairwise disjoint zebra bodies is a support of the
main SLE, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_15992.exists_disjoint_zebras_of_comb_ne_zero`
- `Papers.arxiv_2411_15992.exists_zebra_subset_mainSLECombSupport_of_ne_zero`
- `Papers.arxiv_2411_15992.exists_disjoint_zebras_of_isMainSLESupport`
- `Papers.arxiv_2411_15992.isMainSLESupport_of_disjoint_zebras`
- `Papers.arxiv_2411_15992.isMainSLESupport_iff_exists_disjoint_zebras`

## Source correspondence

- Section 1 (`main.tex`, lines 78–82): main-SLE support
  decomposition into zebras with disjoint bodies.
- Section 2.2 (`main.tex`, lines 209–231): peeling maximal
  sign-change cycles, decomposing acyclic active face configurations into dual-connected
  components, and recovering disjoint-body zebras whose union equals the support of the linear
  combination.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15992

open Finset Function SimpleGraph

/-! ### 1. Disjoint-Component Splitting at Acyclic Leaves -/

section AcyclicLeafSplit
variable {V : Type*}

private lemma reflTransGen_dualAdjActive_restrict {G : SimpleGraph V} {R : G.RotationScheme}
    {f_out : Face R} {c : InternalFace R f_out → ZMod 3} {f₀ : Face R}
    [DecidablePred (Relation.ReflTransGen (DualAdjActive R f_out c) f₀)]
    (c₁ : InternalFace R f_out → ZMod 3)
    (hc₁ : ∀ f : InternalFace R f_out,
      c₁ f = if Relation.ReflTransGen (DualAdjActive R f_out c) f₀ f.val then c f else 0)
    {a b : Face R} (ha : Relation.ReflTransGen (DualAdjActive R f_out c) f₀ a)
    (hab : Relation.ReflTransGen (DualAdjActive R f_out c) a b) :
    Relation.ReflTransGen (DualAdjActive R f_out c₁) a b := by
  have hcf : ∀ g : Face R, Relation.ReflTransGen (DualAdjActive R f_out c) f₀ g →
      cFull f_out c₁ g = cFull f_out c g := fun g hg ↦ by
    by_cases hne : g ≠ f_out
    · have h1 : cFull f_out c₁ g = c₁ ⟨g, hne⟩ := cFull_coe f_out c₁ ⟨g, hne⟩
      have h2 : cFull f_out c g = c ⟨g, hne⟩ := cFull_coe f_out c ⟨g, hne⟩
      rw [h1, h2, hc₁ ⟨g, hne⟩, ite_eq_left_iff.mpr fun hn ↦ (hn hg).elim]
    · push Not at hne; subst hne; simp
  induction hab with
  | refl => exact .refl
  | @tail x y hax hxy ih =>
    have hfx : Relation.ReflTransGen (DualAdjActive R f_out c) f₀ x := ha.trans hax
    have hfy : Relation.ReflTransGen (DualAdjActive R f_out c) f₀ y := hfx.tail hxy
    obtain ⟨hx_ne, hy_ne, hadj⟩ := (dualAdjActive_iff R f_out c x y).mp hxy
    exact ih.tail ((dualAdjActive_iff R f_out c₁ x y).mpr
      ⟨hcf x hfx ▸ hx_ne, hcf y hfy ▸ hy_ne, hadj⟩)

private lemma exists_disjoint_zebras_of_acyclic [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) {f_out : Face R}
    (c : InternalFace R f_out → ZMod 3)
    (hacyc : ∀ C : List V, IsSimpleCycle G C →
      ¬ SimpleGraph.cycleEdgeSet C ⊆ signChangeEdges R f_out c) :
    ∃ (m : ℕ) (Z : Fin m → ZebraStruct R f_out),
      (Pairwise fun i j ↦ Disjoint (Z i).zebraBody (Z j).zebraBody) ∧
      (∀ i, (Z i).zebraFaceBody ⊆ {f : Face R | cFull f_out c f ≠ 0}) ∧
      mainSLECombSupport R f_out c = ⋃ i, (Z i).zebraSet ∧
      (c ≠ 0 → 0 < m) := by
  classical
  have hconn := connected_of_twoConnected h2
  let _ : Fintype (InternalFace R f_out) := Fintype.ofFinite (InternalFace R f_out)
  suffices ∀ (n : ℕ) (c : InternalFace R f_out → ZMod 3),
      (∀ C : List V, IsSimpleCycle G C →
        ¬ SimpleGraph.cycleEdgeSet C ⊆ signChangeEdges R f_out c) →
      (Finset.univ.filter fun f : InternalFace R f_out ↦ c f ≠ 0).card = n →
      ∃ (m : ℕ) (Z : Fin m → ZebraStruct R f_out),
        (Pairwise fun i j ↦ Disjoint (Z i).zebraBody (Z j).zebraBody) ∧
        (∀ i, (Z i).zebraFaceBody ⊆ {f : Face R | cFull f_out c f ≠ 0}) ∧
        mainSLECombSupport R f_out c = ⋃ i, (Z i).zebraSet ∧
        (c ≠ 0 → 0 < m) by exact this _ c hacyc rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hacyc hcard
    by_cases hc0 : c = 0
    · subst hc0
      exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, fun h ↦ (h rfl).elim⟩
    · obtain ⟨f₁, hf₁⟩ : ∃ f₁ : InternalFace R f_out, c f₁ ≠ 0 := by
        by_contra hall; push Not at hall; exact hc0 (funext hall)
      let P : Face R → Prop := fun f ↦ Relation.ReflTransGen (DualAdjActive R f_out c) f₁.val f
      let c₁ : InternalFace R f_out → ZMod 3 := fun f ↦ if P f.val then c f else 0
      let c₂ : InternalFace R f_out → ZMod 3 := fun f ↦ if P f.val then 0 else c f
      have hc_add : c = c₁ + c₂ := funext fun f ↦ by
        change c f = c₁ f + c₂ f; dsimp only [c₁, c₂]; by_cases h : P f.val <;> simp [h]
      have hcFull_1 : ∀ f : Face R, cFull f_out c₁ f = if P f then cFull f_out c f else 0 := by
        intro f; by_cases hf : f ≠ f_out
        · have h1 : cFull f_out c₁ f = c₁ ⟨f, hf⟩ := cFull_coe f_out c₁ ⟨f, hf⟩
          have h2 : cFull f_out c f = c ⟨f, hf⟩ := cFull_coe f_out c ⟨f, hf⟩
          rw [h1, h2]
        · push Not at hf; subst hf; simp
      have hcFull_2 : ∀ f : Face R, cFull f_out c₂ f = if P f then 0 else cFull f_out c f := by
        intro f; by_cases hf : f ≠ f_out
        · have h1 : cFull f_out c₂ f = c₂ ⟨f, hf⟩ := cFull_coe f_out c₂ ⟨f, hf⟩
          have h2 : cFull f_out c f = c ⟨f, hf⟩ := cFull_coe f_out c ⟨f, hf⟩
          rw [h1, h2]
        · push Not at hf; subst hf; simp
      have hsc_sub₁ : signChangeEdges R f_out c₁ ⊆ signChangeEdges R f_out c := fun e he ↦ by
        obtain ⟨_, d, rfl, h1, h2⟩ := (mem_signChangeEdges_iff R f_out c₁ e).mp he
        rw [hcFull_1] at h1 h2
        have hp1 : P (faceOf R d) := by
          by_contra h; simp only [h, ↓reduceIte] at h1; exact absurd h1 (by decide)
        have hp2 : P (faceOf R d.symm) := by
          by_contra h; simp only [h, ↓reduceIte] at h2; exact absurd h2 (by decide)
        simp only [hp1, hp2, ↓reduceIte] at h1 h2
        exact (mem_signChangeEdges_iff R f_out c d.edge).mpr ⟨d.edge_mem, d, rfl, h1, h2⟩
      have hsc_sub₂ : signChangeEdges R f_out c₂ ⊆ signChangeEdges R f_out c := fun e he ↦ by
        obtain ⟨_, d, rfl, h1, h2⟩ := (mem_signChangeEdges_iff R f_out c₂ e).mp he
        rw [hcFull_2] at h1 h2
        have hp1 : ¬P (faceOf R d) := by
          intro h; simp only [h, ↓reduceIte] at h1; exact absurd h1 (by decide)
        have hp2 : ¬P (faceOf R d.symm) := by
          intro h; simp only [h, ↓reduceIte] at h2; exact absurd h2 (by decide)
        simp only [hp1, hp2, ↓reduceIte] at h1 h2
        exact (mem_signChangeEdges_iff R f_out c d.edge).mpr ⟨d.edge_mem, d, rfl, h1, h2⟩
      have hf₁_c₁ : c₁ f₁ ≠ 0 := by
        dsimp only [c₁]; rw [ite_eq_left_iff.mpr fun hn ↦ (hn Relation.ReflTransGen.refl).elim]
        exact hf₁
      have hconn₁ : ∀ g : InternalFace R f_out, c₁ g ≠ 0 →
          Relation.ReflTransGen (DualAdjActive R f_out c₁) f₁.val g.val := fun g hg ↦ by
        have hPg : P g.val := by dsimp only [c₁] at hg; by_contra h; simp [h] at hg
        exact reflTransGen_dualAdjActive_restrict c₁ (fun _ ↦ rfl) Relation.ReflTransGen.refl hPg
      obtain ⟨Z₀, hZ₀_fb, hZ₀_set⟩ := exists_zebraStruct_of_acyclic_dualConnected h2 hcub hR c₁
        f₁ hf₁_c₁ (fun C hC hsub ↦ hacyc C hC (hsub.trans hsc_sub₁)) hconn₁
      have hlt : (Finset.univ.filter fun f : InternalFace R f_out ↦ c₂ f ≠ 0).card < n := by
        rw [← hcard]; refine Finset.card_lt_card ⟨fun f hf ↦ ?_, fun hall ↦ ?_⟩
        · have hf2 := (mem_filter.mp hf).2
          have hnotP : ¬P f.val := fun hP ↦ by dsimp only [c₂] at hf2; simp [hP] at hf2
          dsimp only [c₂] at hf2; simp only [hnotP, ↓reduceIte] at hf2
          exact mem_filter.mpr ⟨mem_univ _, hf2⟩
        · have hm := hall (mem_filter.mpr ⟨mem_univ f₁, hf₁⟩)
          have h2f1 := (mem_filter.mp hm).2
          dsimp only [c₂] at h2f1
          exact h2f1 (ite_eq_left_iff.mpr fun hn ↦ (hn Relation.ReflTransGen.refl).elim)
      obtain ⟨m', Z', hZ'_disj, hZ'_fb, hZ'_sup, _⟩ :=
        ih _ hlt c₂ (fun C hC hsub ↦ hacyc C hC (hsub.trans hsc_sub₂)) rfl
      have hdisj_v : Disjoint (⋃ f ∈ {f : Face R | cFull f_out c₁ f ≠ 0}, faceVertSet R f)
          (⋃ f ∈ {f : Face R | cFull f_out c₂ f ≠ 0}, faceVertSet R f) := by
        rw [Set.disjoint_left]; intro v hv1 hv2
        rw [Set.mem_iUnion₂] at hv1 hv2
        obtain ⟨fa, hfa, hva⟩ := hv1; obtain ⟨fb, hfb, hvb⟩ := hv2
        obtain ⟨da, rfl, hda_fst⟩ := hva
        have hfb_mem : fb ∈ ({faceOf R da, faceOf R (R.rot da),
            faceOf R (R.rot (R.rot da))} : Set (Face R)) :=
          (mem_faceVertSet_iff_three_faces hcub R hda_fst fb).mp hvb
        have hda_P : P (faceOf R da) := by
          change cFull f_out c₁ (faceOf R da) ≠ 0 at hfa
          rw [hcFull_1] at hfa; by_contra h; simp [h] at hfa
        have hda_c : cFull f_out c (faceOf R da) ≠ 0 := by
          change cFull f_out c₁ (faceOf R da) ≠ 0 at hfa
          rwa [hcFull_1, ite_eq_left_iff.mpr fun h ↦ (h hda_P).elim] at hfa
        have hfb_notP : ¬P fb := by
          change cFull f_out c₂ fb ≠ 0 at hfb
          rw [hcFull_2] at hfb; intro h; simp [h] at hfb
        have hfb_c : cFull f_out c fb ≠ 0 := by
          change cFull f_out c₂ fb ≠ 0 at hfb
          rwa [hcFull_2, ite_eq_right_iff.mpr fun h ↦ (hfb_notP h).elim] at hfb
        have hrot3 : R.rot (R.rot (R.rot da)) = da := by
          simpa [pow_succ', Equiv.Perm.mul_apply] using
            (outgoingDarts_cubic_orbit hcub R da).2.2.2.1
        rcases hfb_mem with rfl | rfl | rfl
        · exact hfb_notP hda_P
        · have hadj1 : DualAdj R (faceOf R da) (faceOf R (R.rot da)) :=
            (dualAdj_iff R _ _).mpr ⟨da, rfl, (faceOf_rot_eq_symm R da).symm⟩
          exact hfb_notP (hda_P.tail ((dualAdjActive_iff R f_out c _ _).mpr ⟨hda_c, hfb_c, hadj1⟩))
        · have hadj2 : DualAdj R (faceOf R da) (faceOf R (R.rot (R.rot da))) :=
            (dualAdj_iff R _ _).mpr
              ⟨(R.rot (R.rot da)).symm, by rw [← faceOf_rot_eq_symm, hrot3], by simp⟩
          exact hfb_notP (hda_P.tail ((dualAdjActive_iff R f_out c _ _).mpr ⟨hda_c, hfb_c, hadj2⟩))
      have hZ0_body : Z₀.zebraBody =
          ⋃ f ∈ {f : Face R | cFull f_out c₁ f ≠ 0}, faceVertSet R f := by
        rw [Z₀.zebraBody_eq_biUnion_faceVertSet hconn hR, hZ₀_fb]
      have hZ'_body_sub : ∀ i : Fin m', (Z' i).zebraBody ⊆
          ⋃ f ∈ {f : Face R | cFull f_out c₂ f ≠ 0}, faceVertSet R f := fun i v hv ↦ by
        rw [(Z' i).zebraBody_eq_biUnion_faceVertSet hconn hR, Set.mem_iUnion₂] at hv
        obtain ⟨f, hf, hvf⟩ := hv; exact Set.mem_biUnion (hZ'_fb i hf) hvf
      have hZ0_disj_Z' : ∀ i : Fin m', Disjoint Z₀.zebraBody (Z' i).zebraBody := fun i ↦
        hZ0_body ▸ hdisj_v.mono_right (hZ'_body_sub i)
      refine ⟨m' + 1, Fin.cons Z₀ Z', ?_, ?_, ?_, fun _ ↦ Nat.succ_pos m'⟩
      · intro i j hne; by_cases hi : i = 0
        · subst hi; obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hne.symm
          simpa using hZ0_disj_Z' j'
        · obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi; by_cases hj : j = 0
          · subst hj; simpa using (hZ0_disj_Z' i').symm
          · obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj
            simpa using hZ'_disj (fun h ↦ hne (congrArg Fin.succ h))
      · intro i; refine Fin.cases (fun f hf ↦ ?_) (fun j f hf ↦ ?_) i
        · change f ∈ Z₀.zebraFaceBody at hf; rw [hZ₀_fb] at hf
          change cFull f_out c₁ f ≠ 0 at hf; rw [hcFull_1] at hf
          intro h0; exact hf (by simp [h0])
        · have hf2 : cFull f_out c₂ f ≠ 0 := hZ'_fb j hf
          rw [hcFull_2] at hf2
          intro h0; exact hf2 (by simp [h0])
      · ext v; rw [mem_mainSLECombSupport_iff, hc_add, mainSLEComb_add, Set.mem_iUnion]
        have hzero_1 : v ∉ (⋃ f ∈ {f : Face R | cFull f_out c₁ f ≠ 0}, faceVertSet R f) →
            mainSLEComb R f_out c₁ v = 0 := fun hnot ↦ by
          rw [mainSLEComb_eq_sum R f_out c₁ v]; refine Finset.sum_eq_zero fun f hf ↦ by
            by_contra hne
            have hcf1 : cFull f_out c₁ f.val ≠ 0 := by rwa [cFull_coe]
            exact hnot (Set.mem_biUnion hcf1 (mem_filter.mp hf).2)
        have hzero_2 : v ∉ (⋃ f ∈ {f : Face R | cFull f_out c₂ f ≠ 0}, faceVertSet R f) →
            mainSLEComb R f_out c₂ v = 0 := fun hnot ↦ by
          rw [mainSLEComb_eq_sum R f_out c₂ v]; refine Finset.sum_eq_zero fun f hf ↦ by
            by_contra hne
            have hcf2 : cFull f_out c₂ f.val ≠ 0 := by rwa [cFull_coe]
            exact hnot (Set.mem_biUnion hcf2 (mem_filter.mp hf).2)
        have hmem_iUnion :
            (∃ i : Fin (m' + 1),
              v ∈ ZebraStruct.zebraSet (Fin.cons (α := fun _ ↦ ZebraStruct R f_out) Z₀ Z' i)) ↔
            v ∈ Z₀.zebraSet ∨ ∃ j : Fin m', v ∈ (Z' j).zebraSet :=
          ⟨fun ⟨i, hi⟩ ↦ Fin.cases Or.inl (fun j hj ↦ Or.inr ⟨j, hj⟩) i hi,
            by rintro (h0 | ⟨j, hj⟩); exacts [⟨0, h0⟩, ⟨j.succ, hj⟩]⟩
        rw [hmem_iUnion, hZ₀_set, ← Set.mem_iUnion, ← hZ'_sup,
          mem_mainSLECombSupport_iff, mem_mainSLECombSupport_iff]
        by_cases hv1 : v ∈ ⋃ f ∈ {f : Face R | cFull f_out c₁ f ≠ 0}, faceVertSet R f
        · rw [hzero_2 (Set.disjoint_left.mp hdisj_v hv1), add_zero]
          exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun h2 ↦ (h2 rfl).elim⟩
        · rw [hzero_1 hv1, zero_add]
          exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h1 ↦ (h1 rfl).elim) id⟩

end AcyclicLeafSplit

/-! ### 2. Outermost Sign-Change Cycle Peeling -/

section CyclePeeling
variable {V : Type*}

private def transitionEdges {G : SimpleGraph V} (R : G.RotationScheme) (f_out : Face R)
    (c : InternalFace R f_out → ZMod 3) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ d : G.Dart, d.edge = e ∧
    cFull f_out c (faceOf R d) ≠ cFull f_out c (faceOf R d.symm)}

private lemma dart_mem_transitionEdges_iff {G : SimpleGraph V} (R : G.RotationScheme)
    (f_out : Face R) (c : InternalFace R f_out → ZMod 3) (d : G.Dart) :
    d.edge ∈ transitionEdges R f_out c ↔
      cFull f_out c (faceOf R d) ≠ cFull f_out c (faceOf R d.symm) := by
  refine ⟨fun ⟨_, d', hd', hne⟩ ↦ ?_, fun hne ↦ ⟨d.edge_mem, d, rfl, hne⟩⟩
  rcases dart_eq_or_symm_of_edge_eq hd' with rfl | rfl
  · exact hne
  · simpa using hne.symm

private lemma signChangeEdges_subset_transitionEdges {G : SimpleGraph V} (R : G.RotationScheme)
    (f_out : Face R) (c : InternalFace R f_out → ZMod 3) :
    signChangeEdges R f_out c ⊆ transitionEdges R f_out c := fun e h ↦
  let ⟨he, d, hd, h1, h2⟩ := (mem_signChangeEdges_iff R f_out c e).mp h
  ⟨he, d, hd, by rw [h1, h2]; decide⟩

private lemma signChangeCycle_side_const [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme} (hR : G.IsPlanarMap R)
    (f_out : Face R) (c : InternalFace R f_out → ZMod 3) {Q : List V} (hQ : IsSimpleCycle G Q)
    (hQ_sc : SimpleGraph.cycleEdgeSet Q ⊆ signChangeEdges R f_out c)
    [DecidablePred (· ∈ cycleInternalFaces R f_out Q)] :
    ∃ s : ZMod 3, s ≠ 0 ∧
      ∀ v ∈ Q, ∀ f : Face R, v ∈ faceVertSet R f →
        cFull f_out c f = if f ∈ cycleInternalFaces R f_out Q then s else -s := by
  have hχ := isCycleSide_cycleDartSide hR hQ
  have hpos : 0 < Q.length := by have := hQ.2.2; omega
  have hside_opp : ∀ d : G.Dart, d.edge ∈ SimpleGraph.cycleEdgeSet Q →
      (faceOf R d.symm ∈ cycleInternalFaces R f_out Q ↔
        faceOf R d ∉ cycleInternalFaces R f_out Q) := fun d hd ↦ by
    rw [mem_cycleInternalFaces_iff, mem_cycleInternalFaces_iff, cycleFaceSide_faceOf,
      cycleFaceSide_faceOf, hχ.2.2.1 d hd]
    cases cycleDartSide R Q d <;> cases cycleFaceSide R Q f_out <;> decide
  have hsc_neg : ∀ x y : ZMod 3, isSignChange x y = true → x ≠ 0 ∧ y = -x := by
    intro x y h; rw [isSignChange_eq_true_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hsc_trans : ∀ x y z : ZMod 3, isSignChange x y = true → isSignChange y z = true →
      x = z := by
    intro x y z h1 h2; rw [isSignChange_eq_true_iff] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;>
      first | rfl | exact absurd h2a (by decide)
  have hlocal : ∀ v ∈ Q, ∀ f₁ f₂ : Face R, v ∈ faceVertSet R f₁ → v ∈ faceVertSet R f₂ →
      (cFull f_out c f₁ ≠ 0) ∧
      ((f₁ ∈ cycleInternalFaces R f_out Q ↔ f₂ ∈ cycleInternalFaces R f_out Q) →
        cFull f_out c f₁ = cFull f_out c f₂) ∧
      ((f₁ ∈ cycleInternalFaces R f_out Q ↔ f₂ ∉ cycleInternalFaces R f_out Q) →
        cFull f_out c f₁ = -cFull f_out c f₂) := by
    intro v hv f₁ f₂ hf₁ hf₂
    obtain ⟨df, db, hff, hfb, hfwd, hbwd, hne⟩ := exists_fwd_bwd_dart_of_simpleCycle hQ hv
    have hdf_e : df.edge ∈ SimpleGraph.cycleEdgeSet Q := ⟨_, hfwd, rfl⟩
    have hdb_e : db.edge ∈ SimpleGraph.cycleEdgeSet Q :=
      (SimpleGraph.dart_edge_mem_cycleEdgeSet_iff db).mpr (Or.inr hbwd)
    have hrot3 : R.rot (R.rot (R.rot df)) = df := by
      simpa [pow_succ', Equiv.Perm.mul_apply] using (outgoingDarts_cubic_orbit hcub R df).2.2.2.1
    have hdb_out : db ∈ ({df, R.rot df, R.rot (R.rot df)} : Set G.Dart) := by
      rw [← outgoingDarts_eq_of_cubic hcub R (d := df) rfl]; exact hfb.trans hff.symm
    have hf1_m : f₁ ∈ ({faceOf R df, faceOf R (R.rot df),
        faceOf R (R.rot (R.rot df))} : Set (Face R)) :=
      (mem_faceVertSet_iff_three_faces hcub R hff f₁).mp hf₁
    have hf2_m : f₂ ∈ ({faceOf R df, faceOf R (R.rot df),
        faceOf R (R.rot (R.rot df))} : Set (Face R)) :=
      (mem_faceVertSet_iff_three_faces hcub R hff f₂).mp hf₂
    have hsc01 := (dart_mem_signChangeEdges_iff R f_out c df).mp (hQ_sc hdf_e)
    rw [← faceOf_rot_eq_symm R df] at hsc01
    have hopp01 : faceOf R (R.rot df) ∈ cycleInternalFaces R f_out Q ↔
        faceOf R df ∉ cycleInternalFaces R f_out Q := by
      rw [faceOf_rot_eq_symm]; exact hside_opp df hdf_e
    have h0_ne := (hsc_neg _ _ hsc01).1
    have h1_eq : cFull f_out c (faceOf R (R.rot df)) = -cFull f_out c (faceOf R df) :=
      (hsc_neg _ _ hsc01).2
    have h1_ne : cFull f_out c (faceOf R (R.rot df)) ≠ 0 := by
      rw [h1_eq]; exact neg_ne_zero.mpr h0_ne
    rcases hdb_out with hdb_eq | hdb_eq | hdb_eq
    · exact (hne hdb_eq.symm).elim
    · have hsc12 : isSignChange (cFull f_out c (faceOf R (R.rot df)))
          (cFull f_out c (faceOf R (R.rot (R.rot df)))) = true := by
        rw [faceOf_rot_eq_symm R (R.rot df), ← hdb_eq]
        exact (dart_mem_signChangeEdges_iff R f_out c db).mp (hQ_sc hdb_e)
      have hopp12 : faceOf R (R.rot (R.rot df)) ∈ cycleInternalFaces R f_out Q ↔
          faceOf R (R.rot df) ∉ cycleInternalFaces R f_out Q := by
        rw [faceOf_rot_eq_symm R (R.rot df), ← hdb_eq]; exact hside_opp db hdb_e
      have h2_eq : cFull f_out c (faceOf R (R.rot (R.rot df))) = cFull f_out c (faceOf R df) :=
        (hsc_trans _ _ _ hsc01 hsc12).symm
      rcases hf1_m with rfl | rfl | rfl <;> rcases hf2_m with rfl | rfl | rfl <;>
        refine ⟨by first | exact h0_ne | exact h1_ne | rw [h2_eq]; exact h0_ne, fun hs ↦ ?_,
          fun ho ↦ ?_⟩ <;>
        first | rfl | exact h2_eq | exact h2_eq.symm | exact h1_eq |
          exact (neg_neg _).symm.trans (congrArg Neg.neg h1_eq.symm) |
          (rw [h2_eq]; exact h1_eq) |
          (rw [h2_eq]; exact (neg_neg _).symm.trans (congrArg Neg.neg h1_eq.symm)) |
          (exfalso; tauto)
    · have hrot_db : faceOf R df = faceOf R db.symm := by
        rw [hdb_eq, ← faceOf_rot_eq_symm R (R.rot (R.rot df)), hrot3]
      have hsc20 : isSignChange (cFull f_out c (faceOf R (R.rot (R.rot df))))
          (cFull f_out c (faceOf R df)) = true := by
        rw [hrot_db, ← hdb_eq]
        exact (dart_mem_signChangeEdges_iff R f_out c db).mp (hQ_sc hdb_e)
      have hopp20 : faceOf R df ∈ cycleInternalFaces R f_out Q ↔
          faceOf R (R.rot (R.rot df)) ∉ cycleInternalFaces R f_out Q := by
        rw [hrot_db, ← hdb_eq]; exact hside_opp db hdb_e
      have h2_eq : cFull f_out c (faceOf R (R.rot (R.rot df))) =
          cFull f_out c (faceOf R (R.rot df)) := hsc_trans _ _ _ hsc20 hsc01
      rcases hf1_m with rfl | rfl | rfl <;> rcases hf2_m with rfl | rfl | rfl <;>
        refine ⟨by first | exact h0_ne | exact h1_ne | rw [h2_eq]; exact h1_ne, fun hs ↦ ?_,
          fun ho ↦ ?_⟩ <;>
        first | rfl | exact h2_eq | exact h2_eq.symm | exact h1_eq |
          exact (neg_neg _).symm.trans (congrArg Neg.neg h1_eq.symm) |
          (rw [h2_eq]; exact h1_eq) |
          (rw [h2_eq]; exact (neg_neg _).symm.trans (congrArg Neg.neg h1_eq.symm)) |
          (exfalso; tauto)
  have hex_in_at : ∀ v ∈ Q, ∃ f : Face R, v ∈ faceVertSet R f ∧
      f ∈ cycleInternalFaces R f_out Q := fun v hv ↦ by
    obtain ⟨df, _, hff, _, hfwd, _, _⟩ := exists_fwd_bwd_dart_of_simpleCycle hQ hv
    have hdf_e : df.edge ∈ SimpleGraph.cycleEdgeSet Q := ⟨_, hfwd, rfl⟩
    by_cases hin : faceOf R df ∈ cycleInternalFaces R f_out Q
    · exact ⟨faceOf R df, ⟨df, rfl, hff⟩, hin⟩
    · exact ⟨faceOf R (R.rot df), ⟨R.rot df, rfl, (R.fst_rot df).trans hff⟩,
        by rw [faceOf_rot_eq_symm]; exact (hside_opp df hdf_e).mpr hin⟩
  obtain ⟨f₀, hf₀_v, hf₀_in⟩ := hex_in_at (Q[0]'hpos) (List.getElem_mem hpos)
  let s : ZMod 3 := cFull f_out c f₀
  have hs_ne : s ≠ 0 := (hlocal _ (List.getElem_mem hpos) f₀ f₀ hf₀_v hf₀_v).1
  have hind : ∀ (k : ℕ) (hk : k < Q.length) (f : Face R),
      Q[k]'hk ∈ faceVertSet R f →
      cFull f_out c f = if f ∈ cycleInternalFaces R f_out Q then s else -s := by
    intro k; induction k with
    | zero =>
      intro hk f hfv
      obtain ⟨_, hsame, hopp⟩ := hlocal _ (List.getElem_mem hk) f f₀ hfv hf₀_v
      split_ifs with hfin
      · exact hsame ⟨fun _ ↦ hf₀_in, fun _ ↦ hfin⟩
      · exact hopp ⟨fun h ↦ (hfin h).elim, fun hn ↦ (hn hf₀_in).elim⟩
    | succ k ih =>
      intro hk f hfv
      have hk' : k < Q.length := by omega
      have hp : (Q[k]'hk', Q[k + 1]'hk) ∈ SimpleGraph.cycleOrderedPairs Q :=
        ⟨k, hk', Prod.ext rfl (by simp only [Nat.mod_eq_of_lt hk])⟩
      let e : G.Dart := ⟨(Q[k]'hk', Q[k + 1]'hk),
        SimpleGraph.cycleEdgeSet_subset_edgeSet hQ.1 hQ.2.1 hQ.2.2 ⟨_, hp, rfl⟩⟩
      have he_e : e.edge ∈ SimpleGraph.cycleEdgeSet Q := ⟨_, hp, rfl⟩
      obtain ⟨g, hg_k, hg_k1, hg_in⟩ : ∃ g : Face R,
          Q[k]'hk' ∈ faceVertSet R g ∧ Q[k + 1]'hk ∈ faceVertSet R g ∧
          g ∈ cycleInternalFaces R f_out Q := by
        by_cases hin : faceOf R e ∈ cycleInternalFaces R f_out Q
        · exact ⟨faceOf R e, ⟨e, rfl, rfl⟩,
            ⟨R.rot e.symm, faceOf_rot_symm R e, R.fst_rot e.symm⟩, hin⟩
        · exact ⟨faceOf R e.symm, ⟨R.rot e, faceOf_rot_eq_symm R e, R.fst_rot e⟩,
            ⟨e.symm, rfl, rfl⟩, (hside_opp e he_e).mpr hin⟩
      have hg_s : cFull f_out c g = s := by
        have := ih hk' g hg_k; rwa [ite_eq_left_iff.mpr fun hn ↦ (hn hg_in).elim] at this
      obtain ⟨_, hsame, hopp⟩ := hlocal _ (List.getElem_mem hk) f g hfv hg_k1
      split_ifs with hfin
      · exact (hsame ⟨fun _ ↦ hg_in, fun _ ↦ hfin⟩).trans hg_s
      · exact (hopp ⟨fun h ↦ (hfin h).elim, fun hn ↦ (hn hg_in).elim⟩).trans
          (congrArg Neg.neg hg_s)
  refine ⟨s, hs_ne, fun v hv f hfv ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
  exact hind k hk f hfv

private lemma zmod3_cycle_vertex_nonzero :
    ∀ (s : ZMod 3), s ≠ 0 → ∀ (b0 b2 : Bool),
      ((if b0 then s else -s) + (if !b0 then s else -s) + (if b2 then s else -s) ≠ 0) ∧
      ((if b0 then (0 : ZMod 3) else -s) + (if !b0 then 0 else -s) + (if b2 then 0 else -s) ≠ 0) :=
  by decide

private lemma exists_disjoint_zebras_of_comb_aux [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) {f_out : Face R}
    (c : InternalFace R f_out → ZMod 3) :
    ∃ (m : ℕ) (Z : Fin m → ZebraStruct R f_out),
      (Pairwise fun i j ↦ Disjoint (Z i).zebraBody (Z j).zebraBody) ∧
      (∀ (i : Fin m) (U : Set V),
        (∀ f : Face R, cFull f_out c f ≠ 0 → faceVertSet R f ⊆ U) →
        (∀ C : List V, IsSimpleCycle G C → SimpleGraph.cycleEdgeSet C ⊆ signChangeEdges R f_out c →
          cycleInternalVerts R f_out C ⊆ U) →
        (Z i).zebraBody ⊆ U) ∧
      mainSLECombSupport R f_out c = ⋃ i, (Z i).zebraSet ∧
      (c ≠ 0 → 0 < m) := by
  classical
  have hconn := connected_of_twoConnected h2
  let _ : Fintype (Face R) := Fintype.ofFinite (Face R)
  let _ : Fintype (InternalFace R f_out) := Fintype.ofFinite (InternalFace R f_out)
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let M : ℕ := Fintype.card G.edgeSet + 1
  let μ : (InternalFace R f_out → ZMod 3) → ℕ := fun c' ↦
    M * {e : G.edgeSet | e.1 ∈ transitionEdges R f_out c'}.ncard +
      {e : G.edgeSet | e.1 ∈ signChangeEdges R f_out c'}.ncard
  suffices ∀ (k : ℕ) (c : InternalFace R f_out → ZMod 3), μ c = k →
      ∃ (m : ℕ) (Z : Fin m → ZebraStruct R f_out),
        (Pairwise fun i j ↦ Disjoint (Z i).zebraBody (Z j).zebraBody) ∧
        (∀ (i : Fin m) (U : Set V),
          (∀ f : Face R, cFull f_out c f ≠ 0 → faceVertSet R f ⊆ U) →
          (∀ C : List V, IsSimpleCycle G C →
            SimpleGraph.cycleEdgeSet C ⊆ signChangeEdges R f_out c →
            cycleInternalVerts R f_out C ⊆ U) →
          (Z i).zebraBody ⊆ U) ∧
        mainSLECombSupport R f_out c = ⋃ i, (Z i).zebraSet ∧
        (c ≠ 0 → 0 < m) by exact this _ c rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c hk_μ
    by_cases hcyc_ex : ∃ C : List V, IsSimpleCycle G C ∧
        SimpleGraph.cycleEdgeSet C ⊆ signChangeEdges R f_out c
    · let sizes : Finset ℕ := (Finset.range (Fintype.card (Face R) + 1)).filter fun r ↦
        ∃ C : List V, IsSimpleCycle G C ∧ SimpleGraph.cycleEdgeSet C ⊆ signChangeEdges R f_out c ∧
          (cycleInternalFaces R f_out C).ncard = r
      have hsizes_ne : sizes.Nonempty := by
        obtain ⟨C₀, hC₀, hC₀_sc⟩ := hcyc_ex
        refine ⟨(cycleInternalFaces R f_out C₀).ncard, mem_filter.mpr ⟨mem_range.mpr ?_,
          C₀, hC₀, hC₀_sc, rfl⟩⟩
        have := Set.ncard_le_ncard (Set.subset_univ (cycleInternalFaces R f_out C₀))
          (Set.toFinite _)
        rw [Set.ncard_univ, Nat.card_eq_fintype_card] at this; omega
      obtain ⟨_, Q, hQ, hQ_sc, hQ_ncard⟩ := mem_filter.mp (Finset.max'_mem sizes hsizes_ne)
      have hQ_max : ∀ C : List V, IsSimpleCycle G C →
          SimpleGraph.cycleEdgeSet C ⊆ signChangeEdges R f_out c →
          (cycleInternalFaces R f_out C).ncard ≤ (cycleInternalFaces R f_out Q).ncard := by
        intro C hC hC_sc
        have hle := Finset.le_max' sizes (cycleInternalFaces R f_out C).ncard
          (mem_filter.mpr ⟨mem_range.mpr (by
            have := Set.ncard_le_ncard (Set.subset_univ (cycleInternalFaces R f_out C))
              (Set.toFinite _)
            rw [Set.ncard_univ, Nat.card_eq_fintype_card] at this; omega), C, hC, hC_sc, rfl⟩)
        exact hQ_ncard ▸ hle
      obtain ⟨s, hs_ne, hQ_vert⟩ := signChangeCycle_side_const hcub hR f_out c hQ hQ_sc
      let F_in : Set (Face R) := cycleInternalFaces R f_out Q
      let V_in : Set V := cycleInternalVerts R f_out Q
      let c_in : InternalFace R f_out → ZMod 3 := fun f ↦ if f.val ∈ F_in then c f - s else 0
      let c_out : InternalFace R f_out → ZMod 3 := fun f ↦ if f.val ∈ F_in then 0 else c f
      have hcFull_in : ∀ f : Face R, cFull f_out c_in f =
          if f ∈ F_in then cFull f_out c f - s else 0 := fun f ↦ by
        by_cases hf : f ≠ f_out
        · have h1 : cFull f_out c_in f = c_in ⟨f, hf⟩ := cFull_coe f_out c_in ⟨f, hf⟩
          have h2 : cFull f_out c f = c ⟨f, hf⟩ := cFull_coe f_out c ⟨f, hf⟩
          rw [h1, h2]
        · push Not at hf; subst f
          have hnot : f_out ∉ F_in := notMem_cycleInternalFaces_self R f_out Q; simp [hnot]
      have hcFull_out : ∀ f : Face R, cFull f_out c_out f =
          if f ∈ F_in then 0 else cFull f_out c f := fun f ↦ by
        by_cases hf : f ≠ f_out
        · have h1 : cFull f_out c_out f = c_out ⟨f, hf⟩ := cFull_coe f_out c_out ⟨f, hf⟩
          have h2 : cFull f_out c f = c ⟨f, hf⟩ := cFull_coe f_out c ⟨f, hf⟩
          rw [h1, h2]
        · push Not at hf; subst f
          have hnot : f_out ∉ F_in := notMem_cycleInternalFaces_self R f_out Q; simp [hnot]
      have hQ_nonempty_e : ∃ d₀ : G.Dart, d₀.edge ∈ SimpleGraph.cycleEdgeSet Q := by
        have hpos : 0 < Q.length := by have := hQ.2.2; omega
        obtain ⟨df, _, _, _, hfwd, _, _⟩ :=
          exists_fwd_bwd_dart_of_simpleCycle hQ (List.getElem_mem hpos)
        exact ⟨df, _, hfwd, rfl⟩
      have hχ := isCycleSide_cycleDartSide hR hQ
      have hside_opp : ∀ d : G.Dart, d.edge ∈ SimpleGraph.cycleEdgeSet Q →
          (faceOf R d.symm ∈ F_in ↔ faceOf R d ∉ F_in) := fun d hd ↦ by
        rw [mem_cycleInternalFaces_iff, mem_cycleInternalFaces_iff, cycleFaceSide_faceOf,
          cycleFaceSide_faceOf, hχ.2.2.1 d hd]
        cases cycleDartSide R Q d <;> cases cycleFaceSide R Q f_out <;> decide
      have hside_same : ∀ d : G.Dart, d.edge ∉ SimpleGraph.cycleEdgeSet Q →
          (faceOf R d.symm ∈ F_in ↔ faceOf R d ∈ F_in) := fun d hd ↦ by
        rw [mem_cycleInternalFaces_iff, mem_cycleInternalFaces_iff, cycleFaceSide_faceOf,
          cycleFaceSide_faceOf, hχ.2.1 d hd]
      -- Active faces of c_in have all vertices in V_in
      have hc_in_vert : ∀ f : Face R, cFull f_out c_in f ≠ 0 → faceVertSet R f ⊆ V_in := by
        intro f hf v hv; rw [hcFull_in] at hf
        have hf_in : f ∈ F_in := by by_contra h; simp [h] at hf
        simp only [hf_in, ↓reduceIte] at hf
        have hv_dom : v ∈ {u : V | u ∈ Q} ∪ V_in := by
          rw [cycle_union_cycleInternalVerts_eq_biUnion hR f_out hQ]; exact Set.mem_biUnion hf_in hv
        rcases hv_dom with hvQ | hvin
        · exfalso; have hcs := hQ_vert v hvQ f hv
          rw [ite_eq_left_iff.mpr fun hn ↦ (hn hf_in).elim] at hcs
          exact hf (sub_eq_zero.mpr hcs)
        · exact hvin
      -- Every sign-change cycle of c_in has internal vertices in V_in
      have hc_in_cyc_vert : ∀ C : List V, IsSimpleCycle G C →
          SimpleGraph.cycleEdgeSet C ⊆ signChangeEdges R f_out c_in →
          cycleInternalVerts R f_out C ⊆ V_in := by
        intro C hC hC_sc
        have hC_sub : {v : V | v ∈ C} ⊆ V_in := fun v hvC ↦ by
          obtain ⟨df, _, hff, _, hfwd, _, _⟩ := exists_fwd_bwd_dart_of_simpleCycle hC hvC
          have hsc := (dart_mem_signChangeEdges_iff R f_out c_in df).mp (hC_sc ⟨_, hfwd, rfl⟩)
          have hne : cFull f_out c_in (faceOf R df) ≠ 0 := by
            rw [isSignChange_eq_true_iff] at hsc; rcases hsc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;>
              decide
          exact hc_in_vert (faceOf R df) hne ⟨df, rfl, hff⟩
        exact fun v hv ↦ (union_cycleInternalVerts_subset_of_verts_subset hconn hR f_out hQ hC
          hC_sub (Or.inr hv))
      -- Measure strictly decreases for c_in
      have hμ_in : μ c_in < k := by
        rw [← hk_μ]; dsimp only [μ]
        have htr_lt : {e : G.edgeSet | e.1 ∈ transitionEdges R f_out c_in}.ncard <
            {e : G.edgeSet | e.1 ∈ transitionEdges R f_out c}.ncard := by
          refine Set.ncard_lt_ncard ⟨fun ⟨e, heG⟩ he_in ↦ ?_, fun hall ↦ ?_⟩ (Set.toFinite _)
          · obtain ⟨_, d, hd, hne⟩ := he_in
            by_cases hdQ : d.edge ∈ SimpleGraph.cycleEdgeSet Q
            · exfalso
              have h1 : cFull f_out c_in (faceOf R d) = 0 := by
                rw [hcFull_in]; split_ifs with hin
                · have hcs := hQ_vert d.fst (SimpleGraph.mem_of_mem_cycleEdgeSet hdQ).1
                    (faceOf R d) ⟨d, rfl, rfl⟩
                  rw [ite_eq_left_iff.mpr fun hn ↦ (hn hin).elim] at hcs; exact sub_eq_zero.mpr hcs
                · rfl
              have h2 : cFull f_out c_in (faceOf R d.symm) = 0 := by
                rw [hcFull_in]; split_ifs with hin
                · have hcs := hQ_vert d.snd (SimpleGraph.mem_of_mem_cycleEdgeSet hdQ).2
                    (faceOf R d.symm) ⟨d.symm, rfl, rfl⟩
                  rw [ite_eq_left_iff.mpr fun hn ↦ (hn hin).elim] at hcs; exact sub_eq_zero.mpr hcs
                · rfl
              exact hne (h1.trans h2.symm)
            · have hsame := hside_same d hdQ
              rw [hcFull_in, hcFull_in] at hne
              by_cases hin : faceOf R d ∈ F_in
              · have hins := hsame.mpr hin
                simp only [hin, hins, ↓reduceIte] at hne
                exact ⟨heG, d, hd, fun heq ↦ hne (by rw [heq])⟩
              · have hins : faceOf R d.symm ∉ F_in := fun h ↦ hin (hsame.mp h)
                simp only [hin, hins, ↓reduceIte] at hne; exact (hne rfl).elim
          · obtain ⟨d₀, hd₀_Q⟩ := hQ_nonempty_e
            have hd₀_tr : (⟨d₀.edge, d₀.edge_mem⟩ : G.edgeSet) ∈
                {e : G.edgeSet | e.1 ∈ transitionEdges R f_out c} :=
              signChangeEdges_subset_transitionEdges R f_out c (hQ_sc hd₀_Q)
            have hd₀_in := (dart_mem_transitionEdges_iff R f_out c_in d₀).mp (hall hd₀_tr)
            have h1 : cFull f_out c_in (faceOf R d₀) = 0 := by
              rw [hcFull_in]; split_ifs with hin
              · have hcs := hQ_vert d₀.fst (SimpleGraph.mem_of_mem_cycleEdgeSet hd₀_Q).1
                  (faceOf R d₀) ⟨d₀, rfl, rfl⟩
                rw [ite_eq_left_iff.mpr fun hn ↦ (hn hin).elim] at hcs; exact sub_eq_zero.mpr hcs
              · rfl
            have h2 : cFull f_out c_in (faceOf R d₀.symm) = 0 := by
              rw [hcFull_in]; split_ifs with hin
              · have hcs := hQ_vert d₀.snd (SimpleGraph.mem_of_mem_cycleEdgeSet hd₀_Q).2
                  (faceOf R d₀.symm) ⟨d₀.symm, rfl, rfl⟩
                rw [ite_eq_left_iff.mpr fun hn ↦ (hn hin).elim] at hcs; exact sub_eq_zero.mpr hcs
              · rfl
            exact hd₀_in (h1.trans h2.symm)
        have hsc_lt_M : {e : G.edgeSet | e.1 ∈ signChangeEdges R f_out c_in}.ncard < M := by
          have := Set.ncard_le_ncard
            (Set.subset_univ {e : G.edgeSet | e.1 ∈ signChangeEdges R f_out c_in}) (Set.toFinite _)
          rw [Set.ncard_univ, Nat.card_eq_fintype_card] at this; omega
        have hmul : M * ({e : G.edgeSet | e.1 ∈ transitionEdges R f_out c_in}.ncard + 1) ≤
            M * {e : G.edgeSet | e.1 ∈ transitionEdges R f_out c}.ncard :=
          Nat.mul_le_mul_left M htr_lt
        rw [Nat.mul_add, Nat.mul_one] at hmul; omega
      -- Measure strictly decreases for c_out, and signChangeEdges c_out ⊆ signChangeEdges c \ E(Q)
      have hsc_out_sub : signChangeEdges R f_out c_out ⊆
          signChangeEdges R f_out c \ SimpleGraph.cycleEdgeSet Q := by
        intro e he_out
        obtain ⟨heG, d, hd, h1, h2⟩ := (mem_signChangeEdges_iff R f_out c_out e).mp he_out
        have h1_not : faceOf R d ∉ F_in := by
          rw [hcFull_out] at h1; intro h; simp only [h, ↓reduceIte] at h1
          exact absurd h1 (by decide)
        have h2_not : faceOf R d.symm ∉ F_in := by
          rw [hcFull_out] at h2; intro h; simp only [h, ↓reduceIte] at h2
          exact absurd h2 (by decide)
        rw [hcFull_out, ite_eq_right_iff.mpr fun h ↦ (h1_not h).elim] at h1
        rw [hcFull_out, ite_eq_right_iff.mpr fun h ↦ (h2_not h).elim] at h2
        refine ⟨(mem_signChangeEdges_iff R f_out c e).mpr ⟨heG, d, hd, h1, h2⟩, fun hm ↦ ?_⟩
        exact h2_not ((hside_opp d (hd.symm ▸ hm)).mpr h1_not)
      have hμ_out : μ c_out < k := by
        rw [← hk_μ]; dsimp only [μ]
        have htr_le : {e : G.edgeSet | e.1 ∈ transitionEdges R f_out c_out}.ncard ≤
            {e : G.edgeSet | e.1 ∈ transitionEdges R f_out c}.ncard := by
          refine Set.ncard_le_ncard (fun ⟨e, heG⟩ ⟨_, d, hd, hne⟩ ↦ ?_) (Set.toFinite _)
          by_cases hdQ : d.edge ∈ SimpleGraph.cycleEdgeSet Q
          · have hd' : d.edge = e := hd
            change e ∈ transitionEdges R f_out c
            exact hd' ▸ signChangeEdges_subset_transitionEdges R f_out c (hQ_sc hdQ)
          · have hsame := hside_same d hdQ; rw [hcFull_out, hcFull_out] at hne
            by_cases hin : faceOf R d ∈ F_in
            · have hins := hsame.mpr hin; simp only [hin, hins, ↓reduceIte] at hne
              exact (hne rfl).elim
            · have hins : faceOf R d.symm ∉ F_in := fun h ↦ hin (hsame.mp h)
              simp only [hin, hins, ↓reduceIte] at hne; exact ⟨heG, d, hd, hne⟩
        have hsc_lt : {e : G.edgeSet | e.1 ∈ signChangeEdges R f_out c_out}.ncard <
            {e : G.edgeSet | e.1 ∈ signChangeEdges R f_out c}.ncard := by
          refine Set.ncard_lt_ncard (⟨fun e he ↦ (hsc_out_sub he).1, fun hall ↦ ?_⟩)
            (Set.toFinite _)
          obtain ⟨d₀, hd₀_Q⟩ := hQ_nonempty_e
          exact (hsc_out_sub (hall (hQ_sc hd₀_Q : (⟨d₀.edge, d₀.edge_mem⟩ : G.edgeSet) ∈
            {e : G.edgeSet | e.1 ∈ signChangeEdges R f_out c}))).2 hd₀_Q
        have hmul := Nat.mul_le_mul_left M htr_le; omega
      -- c_out is always nonzero (the external face of any edge of Q has coefficient -s ≠ 0)
      have hc_out_ne : c_out ≠ 0 := by
        obtain ⟨d₀, hd₀_Q⟩ := hQ_nonempty_e
        obtain ⟨f_ext, hf_ext_v, hf_ext_out⟩ : ∃ f : Face R,
            (d₀.fst ∈ faceVertSet R f ∨ d₀.snd ∈ faceVertSet R f) ∧ f ∉ F_in := by
          by_cases hin : faceOf R d₀ ∈ F_in
          · exact ⟨faceOf R d₀.symm, Or.inr ⟨d₀.symm, rfl, rfl⟩,
              fun hs ↦ (hside_opp d₀ hd₀_Q).mp hs hin⟩
          · exact ⟨faceOf R d₀, Or.inl ⟨d₀, rfl, rfl⟩, hin⟩
        have hf_val : cFull f_out c f_ext = -s := by
          have hv_mem : ∃ v ∈ Q, v ∈ faceVertSet R f_ext := hf_ext_v.elim
            (fun h ↦ ⟨d₀.fst, (SimpleGraph.mem_of_mem_cycleEdgeSet hd₀_Q).1, h⟩)
            (fun h ↦ ⟨d₀.snd, (SimpleGraph.mem_of_mem_cycleEdgeSet hd₀_Q).2, h⟩)
          obtain ⟨v, hvQ, hvf⟩ := hv_mem
          rw [hQ_vert v hvQ f_ext hvf, ite_eq_right_iff.mpr fun h ↦ (hf_ext_out h).elim]
        have hf_ne_out : f_ext ≠ f_out := by
          rintro rfl; rw [cFull_fout] at hf_val; exact neg_ne_zero.mpr hs_ne hf_val.symm
        intro h0
        have hval0 : cFull f_out c_out f_ext = 0 := by
          rw [cFull_coe f_out c_out ⟨f_ext, hf_ne_out⟩, h0]; rfl
        rw [hcFull_out, ite_eq_right_iff.mpr fun h ↦ (hf_ext_out h).elim, hf_val] at hval0
        exact neg_ne_zero.mpr hs_ne hval0
      -- Active faces and sign-change cycles of c_out stay inside V_inᶜ
      have hc_out_vert : ∀ f : Face R, cFull f_out c_out f ≠ 0 → faceVertSet R f ⊆ V_inᶜ := by
        intro f hf v hv hvin
        rw [hcFull_out] at hf
        have hf_not : f ∉ F_in := fun h ↦ by simp [h] at hf
        obtain ⟨d, rfl, hdf⟩ := hv
        exact hf_not ((mem_cycleInternalVerts_iff_faceOf_mem hR f_out hQ hvin.2 hdf).mp hvin)
      have hc_out_cyc_vert : ∀ C : List V, IsSimpleCycle G C →
          SimpleGraph.cycleEdgeSet C ⊆ signChangeEdges R f_out c_out →
          cycleInternalVerts R f_out C ⊆ V_inᶜ := by
        intro C hC hC_sc
        have hC_sc_c : SimpleGraph.cycleEdgeSet C ⊆ signChangeEdges R f_out c :=
          fun e he ↦ (hsc_out_sub (hC_sc he)).1
        have hC_ne_Q : SimpleGraph.cycleEdgeSet C ≠ SimpleGraph.cycleEdgeSet Q := fun heq ↦ by
          obtain ⟨d₀, hd₀_Q⟩ := hQ_nonempty_e
          exact (hsc_out_sub (hC_sc (heq.symm ▸ hd₀_Q))).2 hd₀_Q
        have hCQ_disj : Disjoint {v : V | v ∈ C} {v : V | v ∈ Q} :=
          (signChangeEdges_cycles_disjoint_or_eq hcub R f_out c hC hQ hC_sc_c hQ_sc).resolve_right
            hC_ne_Q
        have hC_not_Vin : Disjoint {v : V | v ∈ C} V_in := Set.disjoint_left.mpr fun v hvC hvin ↦ by
          obtain ⟨df, _, hff, _, hfwd, _, _⟩ := exists_fwd_bwd_dart_of_simpleCycle hC hvC
          have hsc := (dart_mem_signChangeEdges_iff R f_out c_out df).mp (hC_sc ⟨_, hfwd, rfl⟩)
          have hne : cFull f_out c_out (faceOf R df) ≠ 0 := by
            rw [isSignChange_eq_true_iff] at hsc; rcases hsc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;>
              decide
          exact hc_out_vert (faceOf R df) hne ⟨df, rfl, hff⟩ hvin
        have hext_C : Disjoint {v : V | v ∈ C} ({v : V | v ∈ Q} ∪ V_in) :=
          Set.disjoint_union_right.mpr ⟨hCQ_disj, hC_not_Vin⟩
        have hext_Q : Disjoint {v : V | v ∈ Q} ({v : V | v ∈ C} ∪ cycleInternalVerts R f_out C) :=
          (disjoint_cycles_dichotomy hR f_out hQ hC hCQ_disj.symm).resolve_left fun hQ_sub ↦ by
            have hF_sub : F_in ⊆ cycleInternalFaces R f_out C :=
              cycleInternalFaces_subset_of_verts_subset hconn hR f_out hC hQ hQ_sub
            obtain ⟨d₀, hd₀_Q⟩ := hQ_nonempty_e
            obtain ⟨d_ext, hd_ext_fst, hd_ext_out⟩ :
                ∃ d : G.Dart, d.fst ∈ Q ∧ faceOf R d ∉ F_in := by
              by_cases hin : faceOf R d₀ ∈ F_in
              · exact ⟨d₀.symm, (SimpleGraph.mem_of_mem_cycleEdgeSet hd₀_Q).2,
                  fun hs ↦ (hside_opp d₀ hd₀_Q).mp hs hin⟩
              · exact ⟨d₀, (SimpleGraph.mem_of_mem_cycleEdgeSet hd₀_Q).1, hin⟩
            have hv_inC := hQ_sub hd_ext_fst
            have hf_inC : faceOf R d_ext ∈ cycleInternalFaces R f_out C :=
              (mem_cycleInternalVerts_iff_faceOf_mem hR f_out hC hv_inC.2 rfl).mp hv_inC
            have hlt : F_in.ncard < (cycleInternalFaces R f_out C).ncard :=
              Set.ncard_lt_ncard ⟨hF_sub, fun hall ↦ hd_ext_out (hall hf_inC)⟩ (Set.toFinite _)
            dsimp only [F_in] at hlt
            have hle := hQ_max C hC hC_sc_c; omega
        have hdom_disj := (disjoint_domains_of_mutually_external hconn hcub hR f_out hC hQ
          hext_C hext_Q).2
        exact fun v hv hvin ↦ Set.disjoint_left.mp hdom_disj (Or.inr hv) (Or.inr hvin)
      -- Apply strong IH to c_in and c_out
      obtain ⟨m_in, Z_in, hdisj_in, hU_in, hsup_in, _⟩ := ih _ hμ_in c_in rfl
      obtain ⟨m_out, Z_out, hdisj_out, hU_out, hsup_out, hne_out⟩ := ih _ hμ_out c_out rfl
      have hbody_in : ∀ i : Fin m_in, (Z_in i).zebraBody ⊆ V_in :=
        fun i ↦ hU_in i V_in hc_in_vert hc_in_cyc_vert
      have hbody_out : ∀ j : Fin m_out, (Z_out j).zebraBody ⊆ V_inᶜ :=
        fun j ↦ hU_out j V_inᶜ hc_out_vert hc_out_cyc_vert
      refine ⟨m_in + m_out, Fin.addCases Z_in Z_out, ?_, ?_, ?_,
        fun _ ↦ Nat.add_pos_right m_in (hne_out hc_out_ne)⟩
      · intro a b hne
        refine Fin.addCases (m := m_in) (n := m_out)
          (fun i₁ ↦ Fin.addCases (m := m_in) (n := m_out)
            (fun i₂ hne' ↦ by
              simp only [Fin.addCases_left]
              exact hdisj_in fun h ↦ hne' (congrArg (Fin.castAdd m_out) h))
            (fun j₂ _ ↦ by
              simp only [Fin.addCases_left, Fin.addCases_right]
              exact Set.disjoint_left.mpr fun v hv1 hv2 ↦ hbody_out j₂ hv2 (hbody_in i₁ hv1)) b)
          (fun j₁ ↦ Fin.addCases (m := m_in) (n := m_out)
            (fun i₂ _ ↦ by
              simp only [Fin.addCases_left, Fin.addCases_right]
              exact Set.disjoint_left.mpr fun v hv1 hv2 ↦ hbody_out j₁ hv1 (hbody_in i₂ hv2))
            (fun j₂ hne' ↦ by
              simp only [Fin.addCases_right]
              exact hdisj_out fun h ↦ hne' (congrArg (Fin.natAdd m_in) h)) b) a hne
      · intro a U hUf hUC
        refine Fin.addCases (m := m_in) (n := m_out)
          (fun i ↦ by
            simp only [Fin.addCases_left]
            exact (hbody_in i).trans (hUC Q hQ hQ_sc))
          (fun j ↦ by
            simp only [Fin.addCases_right]
            exact hU_out j U
              (fun f hf ↦ hUf f fun h0 ↦ hf (by rw [hcFull_out, h0]; simp))
              (fun C hC hC_sc ↦ hUC C hC fun e he ↦ (hsc_out_sub (hC_sc he)).1)) a
      · have hUnion :
            (⋃ k : Fin (m_in + m_out),
              ZebraStruct.zebraSet
                (Fin.addCases (m := m_in) (n := m_out)
                  (motive := fun _ ↦ ZebraStruct R f_out) Z_in Z_out k)) =
            mainSLECombSupport R f_out c_in ∪ mainSLECombSupport R f_out c_out := by
          rw [hsup_in, hsup_out]; ext v
          simp only [Set.mem_iUnion, Set.mem_union]; constructor
          · rintro ⟨a, ha⟩
            exact Fin.addCases (m := m_in) (n := m_out)
              (fun i hi ↦ Or.inl ⟨i, by simpa using hi⟩)
              (fun j hj ↦ Or.inr ⟨j, by simpa using hj⟩) a ha
          · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
            · exact ⟨Fin.castAdd m_out i, by simpa using hi⟩
            · exact ⟨Fin.natAdd m_in j, by simpa using hj⟩
        rw [hUnion]; ext v
        simp only [Set.mem_union, mem_mainSLECombSupport_iff]
        obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hcub.degree_eq v]; decide)
        let d₀ : G.Dart := ⟨(v, w), hvw⟩
        by_cases hvQ : v ∈ Q
        · obtain ⟨df, _, hff, _, hfwd, _, _⟩ := exists_fwd_bwd_dart_of_simpleCycle hQ hvQ
          have hdf_e : df.edge ∈ SimpleGraph.cycleEdgeSet Q := ⟨_, hfwd, rfl⟩
          rw [mainSLEComb_three_faces h2 hcub hR f_out c (d := df) hff,
            mainSLEComb_three_faces h2 hcub hR f_out c_in (d := df) hff,
            mainSLEComb_three_faces h2 hcub hR f_out c_out (d := df) hff]
          have hcv0 := hQ_vert v hvQ (faceOf R df) ⟨df, rfl, hff⟩
          have hcv1 := hQ_vert v hvQ (faceOf R (R.rot df))
            ⟨R.rot df, rfl, (R.fst_rot df).trans hff⟩
          have hcv2 := hQ_vert v hvQ (faceOf R (R.rot (R.rot df)))
            ⟨R.rot (R.rot df), rfl, (R.fst_rot _).trans ((R.fst_rot df).trans hff)⟩
          have hopp01 : faceOf R (R.rot df) ∈ F_in ↔ faceOf R df ∉ F_in := by
            rw [faceOf_rot_eq_symm]; exact hside_opp df hdf_e
          let b0 : Bool := decide (faceOf R df ∈ F_in)
          let b2 : Bool := decide (faceOf R (R.rot (R.rot df)) ∈ F_in)
          have hb0 : faceOf R df ∈ cycleInternalFaces R f_out Q ↔ b0 = true := by simp [b0, F_in]
          have hb1 : faceOf R (R.rot df) ∈ cycleInternalFaces R f_out Q ↔ (!b0) = true := by
            change faceOf R (R.rot df) ∈ F_in ↔ (!b0) = true
            rw [hopp01]; dsimp only [F_in]; rw [hb0]; cases b0 <;> decide
          have hb2 : faceOf R (R.rot (R.rot df)) ∈ cycleInternalFaces R f_out Q ↔ b2 = true := by
            simp [b2, F_in]
          obtain ⟨h_c_ne, h_out_ne⟩ := zmod3_cycle_vertex_nonzero s hs_ne b0 b2
          have h_c_eq : cFull f_out c (faceOf R df) + cFull f_out c (faceOf R (R.rot df)) +
              cFull f_out c (faceOf R (R.rot (R.rot df))) =
              (if b0 then s else -s) + (if !b0 then s else -s) + (if b2 then s else -s) := by
            rw [hcv0, hcv1, hcv2]; simp only [hb0, hb1, hb2]
          have h_out_eq : cFull f_out c_out (faceOf R df) +
              cFull f_out c_out (faceOf R (R.rot df)) +
              cFull f_out c_out (faceOf R (R.rot (R.rot df))) =
              (if b0 then 0 else -s) + (if !b0 then 0 else -s) + (if b2 then 0 else -s) := by
            rw [hcFull_out, hcFull_out, hcFull_out, hcv0, hcv1, hcv2]
            dsimp only [F_in]; simp only [hb0, hb1, hb2]; cases b0 <;> cases b2 <;> simp
          rw [h_c_eq, h_out_eq]
          exact ⟨fun _ ↦ Or.inr h_out_ne, fun _ ↦ h_c_ne⟩
        · rw [mainSLEComb_three_faces h2 hcub hR f_out c (d := d₀) rfl,
            mainSLEComb_three_faces h2 hcub hR f_out c_in (d := d₀) rfl,
            mainSLEComb_three_faces h2 hcub hR f_out c_out (d := d₀) rfl]
          have h_in_iff : ∀ d : G.Dart, d.fst = v → (faceOf R d ∈ F_in ↔ v ∈ V_in) :=
            fun d hd ↦ (mem_cycleInternalVerts_iff_faceOf_mem hR f_out hQ hvQ hd).symm
          have hf0 := h_in_iff d₀ rfl
          have hf1 := h_in_iff (R.rot d₀) (R.fst_rot d₀)
          have hf2 := h_in_iff (R.rot (R.rot d₀)) ((R.fst_rot _).trans (R.fst_rot d₀))
          by_cases hvin : v ∈ V_in
          · have h0 : faceOf R d₀ ∈ F_in := hf0.mpr hvin
            have h1 : faceOf R (R.rot d₀) ∈ F_in := hf1.mpr hvin
            have h2' : faceOf R (R.rot (R.rot d₀)) ∈ F_in := hf2.mpr hvin
            have hsub3 : ∀ a b e t : ZMod 3, (a - t) + (b - t) + (e - t) = a + b + e := by decide
            rw [hcFull_in, hcFull_in, hcFull_in, hcFull_out, hcFull_out, hcFull_out]
            simp only [h0, h1, h2', ↓reduceIte, add_zero, hsub3, ne_eq, not_true_eq_false, or_false]
          · have h0 : faceOf R d₀ ∉ F_in := fun h ↦ hvin (hf0.mp h)
            have h1 : faceOf R (R.rot d₀) ∉ F_in := fun h ↦ hvin (hf1.mp h)
            have h2' : faceOf R (R.rot (R.rot d₀)) ∉ F_in := fun h ↦ hvin (hf2.mp h)
            rw [hcFull_in, hcFull_in, hcFull_in, hcFull_out, hcFull_out, hcFull_out]
            simp only [h0, h1, h2', ↓reduceIte, add_zero, ne_eq, not_true_eq_false, false_or]
    · obtain ⟨m, Z, hdisj, hfb, hsup, hne⟩ := exists_disjoint_zebras_of_acyclic h2 hcub hR c
        (fun C hC hsub ↦ hcyc_ex ⟨C, hC, hsub⟩)
      refine ⟨m, Z, hdisj, fun i U hUf _ v hv ↦ ?_, hsup, hne⟩
      rw [(Z i).zebraBody_eq_biUnion_faceVertSet hconn hR, Set.mem_iUnion₂] at hv
      obtain ⟨f, hf, hvf⟩ := hv; exact hUf f (hfb i hf) hvf

end CyclePeeling

/-! ### 3. Main Support Characterization Theorems -/

section MainTheorems
variable {V : Type*}

private lemma mainSLEComb_sum_fin [Fintype V] {G : SimpleGraph V} (R : G.RotationScheme)
    (f_out : Face R) {m : ℕ} (c : Fin m → InternalFace R f_out → ZMod 3) (v : V) :
    mainSLEComb R f_out (∑ i, c i) v = ∑ i, mainSLEComb R f_out (c i) v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, mainSLEComb_add, ih (fun i ↦ c i.succ), Fin.sum_univ_succ]

/-- Every nonzero linear combination of equations in the main SLE on a finite
`2`-vertex-connected cubic planar map has support equal to a nonempty finite union of zebras with
pairwise disjoint zebra bodies. -/
theorem exists_disjoint_zebras_of_comb_ne_zero [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) {f_out : Face R}
    {c : InternalFace R f_out → ZMod 3} (hc : c ≠ 0) :
    ∃ (m : ℕ) (Z : Fin m → ZebraStruct R f_out), 0 < m ∧
      (Pairwise fun i j ↦ Disjoint (Z i).zebraBody (Z j).zebraBody) ∧
      mainSLECombSupport R f_out c = ⋃ i, (Z i).zebraSet := by
  obtain ⟨m, Z, hdisj, _, hsup, hpos⟩ := exists_disjoint_zebras_of_comb_aux h2 hcub hR c
  exact ⟨m, Z, hpos hc, hdisj, hsup⟩

/-- Every nonzero linear combination of equations in the main SLE on a finite
`2`-vertex-connected cubic planar map contains a zebra in its support. -/
theorem exists_zebra_subset_mainSLECombSupport_of_ne_zero [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) {f_out : Face R}
    {c : InternalFace R f_out → ZMod 3} (hc : c ≠ 0) :
    ∃ Z : ZebraStruct R f_out, Z.zebraSet ⊆ mainSLECombSupport R f_out c := by
  obtain ⟨m, Z, hm, _, hsup⟩ := exists_disjoint_zebras_of_comb_ne_zero h2 hcub hR hc
  exact ⟨Z ⟨0, hm⟩, hsup ▸ Set.subset_iUnion (fun i ↦ (Z i).zebraSet) ⟨0, hm⟩⟩

/-- Every support of the main SLE on a finite `2`-vertex-connected cubic planar map is a finite
union of zebras with pairwise disjoint zebra bodies. -/
theorem exists_disjoint_zebras_of_isMainSLESupport [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) {f_out : Face R} {S : Set V}
    (hS : IsMainSLESupport R f_out S) :
    ∃ (m : ℕ) (Z : Fin m → ZebraStruct R f_out),
      (Pairwise fun i j ↦ Disjoint (Z i).zebraBody (Z j).zebraBody) ∧
      S = ⋃ i, (Z i).zebraSet := by
  obtain ⟨c, rfl⟩ := hS
  obtain ⟨m, Z, hdisj, _, hsup, _⟩ := exists_disjoint_zebras_of_comb_aux h2 hcub hR c
  exact ⟨m, Z, hdisj, hsup⟩

/-- Every finite union of zebras with pairwise disjoint zebra bodies on a finite
`2`-vertex-connected cubic planar map is a support of the main SLE. -/
theorem isMainSLESupport_of_disjoint_zebras [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) {f_out : Face R} {m : ℕ} (Z : Fin m → ZebraStruct R f_out)
    (hdisj : Pairwise fun i j ↦ Disjoint (Z i).zebraBody (Z j).zebraBody) :
    IsMainSLESupport R f_out (⋃ i, (Z i).zebraSet) := by
  classical
  have hconn := connected_of_twoConnected h2
  have hex : ∀ i : Fin m, ∃ c : InternalFace R f_out → ZMod 3,
      (∀ f : InternalFace R f_out, c f ≠ 0 ↔ f.val ∈ (Z i).zebraFaceBody) ∧
      (Z i).zebraSet = mainSLECombSupport R f_out c := fun i ↦
    let ⟨c, _, hiff, hsup⟩ := exists_nonzero_comb_of_zebraStruct h2 hcub hR (Z i); ⟨c, hiff, hsup⟩
  let c : Fin m → InternalFace R f_out → ZMod 3 := fun i ↦ Classical.choose (hex i)
  have hc_iff : ∀ i f, c i f ≠ 0 ↔ f.val ∈ (Z i).zebraFaceBody :=
    fun i ↦ (Classical.choose_spec (hex i)).1
  have hc_sup : ∀ i, (Z i).zebraSet = mainSLECombSupport R f_out (c i) :=
    fun i ↦ (Classical.choose_spec (hex i)).2
  have hzero_out : ∀ (i : Fin m) (v : V), v ∉ (Z i).zebraBody →
      mainSLEComb R f_out (c i) v = 0 := fun i v hv_not ↦ by
    let _ : Fintype (InternalFace R f_out) := Fintype.ofFinite (InternalFace R f_out)
    rw [mainSLEComb_eq_sum R f_out (c i) v]; refine Finset.sum_eq_zero fun f hf ↦ by
      by_contra hne; exact hv_not ((Z i).zebraBody_eq_biUnion_faceVertSet hconn hR ▸
        Set.mem_biUnion ((hc_iff i f).mp hne) (mem_filter.mp hf).2)
  refine ⟨∑ i, c i, ?_⟩; ext v; rw [Set.mem_iUnion, mem_mainSLECombSupport_iff, mainSLEComb_sum_fin]
  by_cases hvb : ∃ i₀, v ∈ (Z i₀).zebraBody
  · obtain ⟨i₀, hvi₀⟩ := hvb
    rw [Finset.sum_eq_single i₀
      (fun i _ hne ↦ hzero_out i v (Set.disjoint_left.mp (hdisj hne.symm) hvi₀))
      (fun habs ↦ (habs (mem_univ _)).elim)]
    refine ⟨fun ⟨i, hvi⟩ ↦ ?_, fun hne ↦ ⟨i₀, hc_sup i₀ ▸ mem_mainSLECombSupport_iff.mpr hne⟩⟩
    have hii₀ : i = i₀ := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) ((Z i).zebraSet_subset_zebraBody hconn hR hvi) hvi₀
    subst hii₀; exact mem_mainSLECombSupport_iff.mp (hc_sup i ▸ hvi)
  · push Not at hvb; rw [Finset.sum_eq_zero fun i _ ↦ hzero_out i v (hvb i)]
    exact ⟨fun ⟨i, hvi⟩ ↦ (hvb i ((Z i).zebraSet_subset_zebraBody hconn hR hvi)).elim,
      fun h ↦ (h rfl).elim⟩

/-- Complete characterization of supports of the main SLE on a finite `2`-vertex-connected cubic
planar map: a vertex set is a support of the main SLE if and only if it is a finite union of zebras
with pairwise disjoint zebra bodies. -/
theorem isMainSLESupport_iff_exists_disjoint_zebras [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) {f_out : Face R} {S : Set V} :
    IsMainSLESupport R f_out S ↔
      ∃ (m : ℕ) (Z : Fin m → ZebraStruct R f_out),
        (Pairwise fun i j ↦ Disjoint (Z i).zebraBody (Z j).zebraBody) ∧
        S = ⋃ i, (Z i).zebraSet :=
  ⟨exists_disjoint_zebras_of_isMainSLESupport h2 hcub hR,
    fun ⟨_, Z, hdisj, hS⟩ ↦ hS ▸ isMainSLESupport_of_disjoint_zebras h2 hcub hR Z hdisj⟩

end MainTheorems

end Papers.arxiv_2411_15992
