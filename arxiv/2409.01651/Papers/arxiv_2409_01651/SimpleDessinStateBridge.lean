module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01651.SimpleDessinState

/-!
# Schwarz-Double Weighted Count Bridge and Normalization Predicates

Bridges `CombinatorialDessin` weighted counts and simplicity with `ValidState` on `HalfDessin`
(`exists_initial_validState`, `validState_toSimpleWrt`, `double_weightedLabelCount_eq`), and
defines the shared normalization predicates `IsIntNormalized`, `IsBdryNormalized`, `HasNoTypeII`,
and interior vertex count `intCount` for Type (I) and Type (II) surgeries (`arXiv:2409.01651v1`,
Section 3), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01651

open Equiv Equiv.Perm Finset PaperLib TauCeti

/-! ### 1. Normalization Predicates and Interior Vertex Count -/

/-- Interior vertices of `S.H` satisfy the target degree bounds of a simple dessin. -/
def IsIntNormalized {m : ℕ} (S : ValidState m) : Prop :=
  ∀ u, ¬ IsBoundaryVertex S.H.G S.H.outerFace u →
    (S.H.label u = none → S.H.G.vertexDegree u ≤ 4) ∧
    (S.H.label u = some .r → S.H.G.vertexDegree u ≤ 2) ∧
    (S.H.IsSpecial u → S.H.G.vertexDegree u ≤ 2 * m)

theorem IsIntNormalized_def {m : ℕ} (S : ValidState m) :
    IsIntNormalized S ↔
      ∀ u, ¬ IsBoundaryVertex S.H.G S.H.outerFace u →
        (S.H.label u = none → S.H.G.vertexDegree u ≤ 4) ∧
        (S.H.label u = some .r → S.H.G.vertexDegree u ≤ 2) ∧
        (S.H.IsSpecial u → S.H.G.vertexDegree u ≤ 2 * m) := Iff.rfl

/-- Boundary vertices of `S.H` satisfy the target degree bounds of a simple dessin w.r.t. `JB`. -/
def IsBdryNormalized {m : ℕ} (S : ValidState m) : Prop :=
  ∀ v, IsBoundaryVertex S.H.G S.H.outerFace v →
    (S.H.label v = none → S.H.G.vertexDegree v ≤ 3) ∧
    (S.H.label v = some .r → S.H.G.vertexDegree v ≤ 2) ∧
    (S.H.IsSpecial v → v ∉ S.excB → S.H.G.vertexDegree v ≤ m + 1)

theorem IsBdryNormalized_def {m : ℕ} (S : ValidState m) :
    IsBdryNormalized S ↔
      ∀ v, IsBoundaryVertex S.H.G S.H.outerFace v →
        (S.H.label v = none → S.H.G.vertexDegree v ≤ 3) ∧
        (S.H.label v = some .r → S.H.G.vertexDegree v ≤ 2) ∧
        (S.H.IsSpecial v → v ∉ S.excB → S.H.G.vertexDegree v ≤ m + 1) := Iff.rfl

/-- Every unlabeled degree-3 boundary node has no strict-interior edge to an interior vertex. -/
def HasNoTypeII {m : ℕ} (S : ValidState m) : Prop :=
  ∀ σ, IsBoundaryVertex S.H.G S.H.outerFace σ →
    S.H.label σ = none → S.H.G.vertexDegree σ = 3 →
    ∀ e : S.H.G.D, S.H.G.vertexOf e = σ → S.H.G.faceOf e ≠ S.H.outerFace →
      S.H.G.faceOf (S.H.G.edgeRev e) ≠ S.H.outerFace →
      IsBoundaryVertex S.H.G S.H.outerFace (S.H.G.vertexOf (S.H.G.edgeRev e))

theorem HasNoTypeII_def {m : ℕ} (S : ValidState m) :
    HasNoTypeII S ↔
      ∀ σ, IsBoundaryVertex S.H.G S.H.outerFace σ →
        S.H.label σ = none → S.H.G.vertexDegree σ = 3 →
        ∀ e : S.H.G.D, S.H.G.vertexOf e = σ → S.H.G.faceOf e ≠ S.H.outerFace →
          S.H.G.faceOf (S.H.G.edgeRev e) ≠ S.H.outerFace →
          IsBoundaryVertex S.H.G S.H.outerFace (S.H.G.vertexOf (S.H.G.edgeRev e)) := Iff.rfl

/-- Number of interior vertices of `S.H`. -/
noncomputable def intCount {m : ℕ} (S : ValidState m) : ℕ :=
  (@Finset.filter S.H.G.Vertex (fun u ↦ ¬ IsBoundaryVertex S.H.G S.H.outerFace u)
    (Classical.decPred _) Finset.univ).card

theorem intCount_def {m : ℕ} (S : ValidState m) :
    intCount S = (@Finset.filter S.H.G.Vertex
      (fun u ↦ ¬ IsBoundaryVertex S.H.G S.H.outerFace u)
      (Classical.decPred _) Finset.univ).card := by
  unfold intCount; rfl

theorem intCount_eq {m : ℕ} (S : ValidState m)
    [DecidablePred (fun u : S.H.G.Vertex ↦ ¬ IsBoundaryVertex S.H.G S.H.outerFace u)] :
    intCount S = (univ.filter fun u ↦ ¬ IsBoundaryVertex S.H.G S.H.outerFace u).card := by
  rw [intCount_def]; congr 1
  exact congrArg (fun d ↦ @Finset.filter _ _ d univ) (Subsingleton.elim _ _)

/-! ### 2. Weighted Label Counts and Schwarz-Double Bridge -/

theorem specialVertices_card_eq_add (Γ : CombinatorialDessin.{0}) :
    Γ.specialVertices.card = (Γ.labeledVertices .p).card + (Γ.labeledVertices .q).card := by
  have hun : Γ.specialVertices = Γ.labeledVertices .p ∪ Γ.labeledVertices .q := by
    ext v
    rw [Finset.mem_union, CombinatorialDessin.mem_specialVertices_iff,
      CombinatorialDessin.IsSpecial_def, CombinatorialDessin.mem_labeledVertices_iff,
      CombinatorialDessin.mem_labeledVertices_iff]
  rw [hun, card_union_of_disjoint (disjoint_left.mpr fun v hp hq ↦ by
    rw [CombinatorialDessin.mem_labeledVertices_iff] at hp hq; rw [hp] at hq; cases hq)]

theorem weightedLabelCount_filter_isSpecial (Γ : CombinatorialDessin.{0})
    (exc : Finset Γ.G.Vertex) (m : ℕ) {L : DessinLabel} (hL : L = .p ∨ L = .q) :
    Γ.weightedLabelCount (exc.filter fun v ↦ Γ.label v = some .p ∨ Γ.label v = some .q) m L =
      Γ.weightedLabelCount exc m L := by
  have hs : ∀ v, Γ.label v = some L → Γ.label v = some .p ∨ Γ.label v = some .q :=
    fun v hv ↦ by rcases hL with rfl | rfl <;> simp [hv]
  rw [CombinatorialDessin.weightedLabelCount_def, CombinatorialDessin.weightedLabelCount_def]
  congr 1
  · congr 1; ext v; simp only [mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hs v h2⟩, h2⟩⟩
  · refine sum_congr (ext fun v ↦ ?_) fun _ _ ↦ rfl
    simp only [mem_sdiff, CombinatorialDessin.mem_labeledVertices_iff, mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun he ↦ h2 ⟨he, hs v h1⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨he, _⟩ ↦ h2 he⟩⟩

theorem double_weightedLabelCount_eq (H : HalfDessin.{0})
    (exc₀ : Finset H.toCombinatorialDessin.G.Vertex)
    (hexc₀ : ∀ u ∈ exc₀, H.toCombinatorialDessin.IsRealVertex u) (m : ℕ) (L : DessinLabel) :
    let excB := @Finset.filter H.G.Vertex
      (fun v ↦ ∃ hv : IsBoundaryVertex H.G H.outerFace v, inlV H hv ∈ exc₀)
      (Classical.decPred _) Finset.univ
    H.toCombinatorialDessin.weightedLabelCount exc₀ m L = halfWeightedCount H excB m L := by
  classical
  intro excB; let Γ' := H.toCombinatorialDessin
  let wU (u : Γ'.G.Vertex) : ℕ :=
    if Γ'.label u = some L then if u ∈ exc₀ then 1 else Γ'.G.vertexDegree u / (2 * m) else 0
  have hwlc : Γ'.weightedLabelCount exc₀ m L = ∑ u : Γ'.G.Vertex, wU u := by
    have hL_part := (sum_filter_add_sum_filter_not univ (fun u ↦ Γ'.label u = some L) wU).symm
    have hnotL : (∑ u ∈ univ.filter (fun u ↦ ¬ Γ'.label u = some L), wU u) = 0 :=
      sum_eq_zero fun u hu ↦ by simp [wU, (mem_filter.mp hu).2]
    have hE_part := (sum_filter_add_sum_filter_not
      (univ.filter fun u ↦ Γ'.label u = some L) (· ∈ exc₀) wU).symm
    have h1 : (∑ u ∈ (univ.filter fun u ↦ Γ'.label u = some L).filter (· ∈ exc₀), wU u) =
        (exc₀.filter fun u ↦ Γ'.label u = some L).card := by
      rw [show (univ.filter fun u ↦ Γ'.label u = some L).filter (· ∈ exc₀) =
          exc₀.filter (fun u ↦ Γ'.label u = some L) from by
        ext u; simp only [mem_filter, mem_univ, true_and, and_comm]]
      trans ∑ _ ∈ exc₀.filter (fun u ↦ Γ'.label u = some L), 1
      · refine sum_congr rfl fun u hu ↦ ?_
        rcases mem_filter.mp hu with ⟨_, hL⟩; dsimp only [wU]; split_ifs; rfl
      · simp
    have h2 : (∑ u ∈ (univ.filter fun u ↦ Γ'.label u = some L).filter (· ∉ exc₀), wU u) =
        ∑ u ∈ Γ'.labeledVertices L \ exc₀, (Γ'.G.vertexDegree u / (2 * m)) := by
      refine sum_congr (by ext u; simp only [mem_filter, mem_univ, true_and, mem_sdiff,
        CombinatorialDessin.mem_labeledVertices_iff]) fun u hu ↦ ?_
      rcases mem_sdiff.mp hu with ⟨hL, _⟩
      rw [CombinatorialDessin.mem_labeledVertices_iff] at hL; dsimp only [wU]; split_ifs; rfl
    rw [h1, h2] at hE_part; rw [hE_part, hnotL, add_zero] at hL_part
    rw [CombinatorialDessin.weightedLabelCount_def]; exact hL_part.symm
  rw [hwlc, ← Equiv.sum_comp (doubleVertEquiv H).symm, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_bool]
  let fV (v : H.G.Vertex) : ℕ := if H.label v = some L then
    @ite _ (IsBoundaryVertex H.G H.outerFace v) (Classical.propDecidable _)
      (if v ∈ excB then 1 else (H.G.vertexDegree v - 1) / m)
      (2 * (H.G.vertexDegree v / (2 * m))) else 0
  have hbdry : (∑ x : {v // IsBoundaryVertex H.G H.outerFace v},
      wU ((doubleVertEquiv H).symm (Sum.inl x))) =
      ∑ v ∈ univ.filter (IsBoundaryVertex H.G H.outerFace), fV v := by
    rw [← sum_attach (univ.filter (IsBoundaryVertex H.G H.outerFace)) fV]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun v ↦ by simp) _ _ fun ⟨v, hv⟩ ↦ ?_
    rw [← inlV_def H hv]
    have hmem : inlV H hv ∈ exc₀ ↔ v ∈ excB := by
      dsimp only [excB]; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ ⟨hv, h⟩, fun h ↦ h.2⟩
    dsimp only [wU, fV]
    rw [label_inlV H hv, deg_inlV H hv, Nat.mul_div_mul_left _ _ two_pos]
    simp only [Equiv.subtypeEquivRight_apply_coe]; split_ifs <;> tauto
  have hint_b (b : Bool) : (∑ y : {v // ¬ IsBoundaryVertex H.G H.outerFace v},
      wU ((doubleVertEquiv H).symm (Sum.inr (b, y)))) =
      ∑ v ∈ univ.filter (fun v ↦ ¬ IsBoundaryVertex H.G H.outerFace v),
        if H.label v = some L then H.G.vertexDegree v / (2 * m) else 0 := by
    rw [← sum_attach (univ.filter fun v ↦ ¬ IsBoundaryVertex H.G H.outerFace v)]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun v ↦ by simp) _ _ fun ⟨v, hnb⟩ ↦ ?_
    rw [← inrV_def H b hnb]
    have hnE : inrV H b hnb ∉ exc₀ := fun hc ↦ by
      rcases (double_isRealVertex_iff H _).mp (hexc₀ _ hc) with ⟨_, _, heq⟩
      exact inlV_ne_inrV _ _ _ heq.symm
    dsimp only [wU]; rw [label_inrV H b hnb, deg_inrV H b hnb]
    simp only [Equiv.subtypeEquivRight_apply_coe]; split_ifs <;> tauto
  rw [hbdry, hint_b true, hint_b false, ← sum_add_distrib]
  have hint : (∑ x ∈ univ.filter (fun v ↦ ¬ IsBoundaryVertex H.G H.outerFace v),
      ((if H.label x = some L then H.G.vertexDegree x / (2 * m) else 0) +
       (if H.label x = some L then H.G.vertexDegree x / (2 * m) else 0))) =
      ∑ v ∈ univ.filter (fun v ↦ ¬ IsBoundaryVertex H.G H.outerFace v), fV v :=
    sum_congr rfl fun v hv ↦ by
      simp only [fV, (mem_filter.mp hv).2, ↓reduceIte]; split_ifs <;> omega
  rw [hint, sum_filter_add_sum_filter_not, halfWeightedCount_def]

theorem exists_initial_validState (Γ : CombinatorialDessin.{0}) (J : Γ.RealInterval)
    (exc : Finset Γ.G.Vertex) (m : ℕ) (hm : 0 < m)
    (hexc : ∀ v ∈ exc, Γ.IsRealVertex v ∧ v ∉ J.verts)
    (hdvd : ∀ v : Γ.G.Vertex, Γ.IsSpecial v → v ∉ exc → 2 * m ∣ Γ.G.vertexDegree v) :
    ∃ S₀ : ValidState m, S₀.JB.rCount = J.rVertices.card ∧
      S₀.JB.rDegSum = (∑ v ∈ J.rVertices, Γ.G.vertexDegree v) ∧
      halfWeightedCount S₀.H S₀.excB m .p = Γ.weightedLabelCount exc m .p ∧
      halfWeightedCount S₀.H S₀.excB m .q = Γ.weightedLabelCount exc m .q := by
  classical
  let excS := exc.filter fun v ↦ Γ.label v = some .p ∨ Γ.label v = some .q
  let H₀ := Γ.toHalfDessin
  let e := dessinIsoSymm Γ.isoToHalfToCombinatorial
  let J₀ := e.mapInterval J
  let exc₀ := excS.map e.iso.vertexEquiv.toEmbedding
  let rB (u : H₀.toCombinatorialDessin.G.Vertex) (hu : H₀.toCombinatorialDessin.IsRealVertex u) :
      {v : H₀.G.Vertex // IsBoundaryVertex H₀.G H₀.outerFace v} :=
    ⟨((double_isRealVertex_iff H₀ u).mp hu).choose,
     ((double_isRealVertex_iff H₀ u).mp hu).choose_spec.choose⟩
  have hrB_eq {u} (hu : H₀.toCombinatorialDessin.IsRealVertex u) : inlV H₀ (rB u hu).2 = u :=
    (((double_isRealVertex_iff H₀ u).mp hu).choose_spec.choose_spec).symm
  let JB₀ : BoundaryInterval H₀ :=
    { verts := J₀.verts.attach.map fun x ↦ (rB x.1 (J₀.all_real x.1 x.2)).1
      all_bdry := fun _ hv ↦ by
        rcases List.mem_map.mp hv with ⟨x, _, rfl⟩; exact (rB x.1 (J₀.all_real x.1 x.2)).2
      nodup := J₀.nodup.attach.map fun x₁ x₂ h ↦ Subtype.ext <| by
        have h1 := inlV_congr (rB x₁.1 (J₀.all_real x₁.1 x₁.2)).2
          (rB x₂.1 (J₀.all_real x₂.1 x₂.2)).2 h
        rwa [hrB_eq (J₀.all_real x₁.1 x₁.2), hrB_eq (J₀.all_real x₂.1 x₂.2)] at h1
      isChain := List.isChain_map_of_isChain _ (fun x₁ x₂ h ↦ by
          rw [← hrB_eq (J₀.all_real x₁.1 x₁.2), ← hrB_eq (J₀.all_real x₂.1 x₂.2)] at h
          exact (double_nextRealVertex_iff H₀ _ _).mp h)
        (isChain_of_map Subtype.val (by rw [List.attach_map_subtype_val]; exact J₀.isChain)) }
  have hJB₀_rSet : JB₀.toRealInterval.rVertices = J₀.rVertices := by
    have hverts : JB₀.toRealInterval.verts = J₀.verts := List.ext_getElem
      (by simp only [BoundaryInterval.toRealInterval_verts, JB₀, List.length_map,
        List.length_attach])
      fun i _ h2 ↦ by
        simp only [BoundaryInterval.toRealInterval_verts, JB₀, List.getElem_map,
          List.getElem_attach]
        exact hrB_eq (J₀.all_real J₀.verts[i] (List.getElem_mem h2))
    ext u
    rw [CombinatorialDessin.RealInterval.mem_rVertices_iff,
      CombinatorialDessin.RealInterval.mem_rVertices_iff, hverts]
  have hexc₀ : ∀ u ∈ exc₀, H₀.toCombinatorialDessin.IsSpecial u ∧
      H₀.toCombinatorialDessin.IsRealVertex u ∧ u ∉ J₀.verts := fun u hu ↦ by
    rcases mem_map.mp hu with ⟨v, hv, rfl⟩
    rcases mem_filter.mp hv with ⟨hvE, hvS⟩
    refine ⟨(e.isSpecial_iff v).mpr hvS, (e.isRealVertex_iff v).mpr (hexc v hvE).1, fun hmJ ↦ ?_⟩
    rcases List.mem_map.mp hmJ with ⟨w, hwJ, heq⟩
    exact (hexc v hvE).2 (e.iso.vertexEquiv.injective heq ▸ hwJ)
  let excB₀ : Finset H₀.G.Vertex := @Finset.filter H₀.G.Vertex
    (fun v ↦ ∃ hv : IsBoundaryVertex H₀.G H₀.outerFace v, inlV H₀ hv ∈ exc₀)
    (Classical.decPred _) Finset.univ
  have hexcB₀_mem (v : H₀.G.Vertex) :
      v ∈ excB₀ ↔ ∃ hv : IsBoundaryVertex H₀.G H₀.outerFace v, inlV H₀ hv ∈ exc₀ := by
    dsimp only [excB₀]
    simp only [mem_filter, mem_univ, true_and]
  have hdvd₀ (u : H₀.toCombinatorialDessin.G.Vertex) (huS : H₀.toCombinatorialDessin.IsSpecial u)
      (hunE : u ∉ exc₀) : 2 * m ∣ H₀.toCombinatorialDessin.G.vertexDegree u := by
    let v := e.iso.vertexEquiv.symm u
    have hu_eq : u = e.iso.vertexEquiv v := (e.iso.vertexEquiv.apply_symm_apply u).symm
    have hvS : Γ.IsSpecial v := (e.isSpecial_iff v).mp (hu_eq ▸ huS)
    rw [hu_eq, e.iso.vertexDegree_eq v]
    exact hdvd v hvS fun hvE ↦ hunE (hu_eq ▸ mem_map_of_mem _ (mem_filter.mpr ⟨hvE, hvS⟩))
  let S₀ : ValidState m :=
    { H := H₀, JB := JB₀, excB := excB₀, hm := hm
      hexc := fun v hv ↦ by
        rcases (hexcB₀_mem v).mp hv with ⟨hbv, huE⟩
        refine ⟨?_, hbv, fun hmJB ↦ (hexc₀ _ huE).2.2 ?_⟩
        · have hs := (hexc₀ _ huE).1
          rw [CombinatorialDessin.IsSpecial_def, label_inlV H₀] at hs
          rwa [HalfDessin.IsSpecial_def]
        · rcases List.mem_map.mp hmJB with ⟨x, _, heq⟩
          have h1 := inlV_congr (rB x.1 (J₀.all_real x.1 x.2)).2 hbv heq
          rw [hrB_eq (J₀.all_real x.1 x.2)] at h1; exact h1 ▸ x.2
      hdvd_bdry := fun v hbv hvS hvnB ↦ by
        have huS : H₀.toCombinatorialDessin.IsSpecial (inlV H₀ hbv) := by
          rw [CombinatorialDessin.IsSpecial_def, label_inlV H₀]
          rwa [HalfDessin.IsSpecial_def] at hvS
        have hd := hdvd₀ (inlV H₀ hbv) huS (fun huE ↦ hvnB ((hexcB₀_mem v).mpr ⟨hbv, huE⟩))
        rw [deg_inlV H₀] at hd; exact (mul_dvd_mul_iff_left two_ne_zero).mp hd
      hdvd_int := fun v hnb hvS ↦ by
        have hunE : inrV H₀ true hnb ∉ exc₀ := fun huE ↦ by
          rcases (double_isRealVertex_iff H₀ _).mp (hexc₀ _ huE).2.1 with ⟨_, _, heq⟩
          exact inlV_ne_inrV _ _ _ heq.symm
        have huS : H₀.toCombinatorialDessin.IsSpecial (inrV H₀ true hnb) := by
          rw [CombinatorialDessin.IsSpecial_def, label_inrV H₀]
          rwa [HalfDessin.IsSpecial_def] at hvS
        have hd := hdvd₀ (inrV H₀ true hnb) huS hunE; rwa [deg_inrV H₀] at hd }
  exact ⟨S₀,
    by change JB₀.rCount = _; rw [← JB₀.toRealInterval_rVertices.1, hJB₀_rSet]
       exact e.card_rVertices_eq J,
    by change JB₀.rDegSum = _; rw [← JB₀.toRealInterval_rVertices.2, hJB₀_rSet]
       exact e.sum_rVertices_vertexDegree_eq J,
    by change halfWeightedCount H₀ excB₀ m .p = _
       rw [← double_weightedLabelCount_eq H₀ exc₀ (fun u hu ↦ (hexc₀ u hu).2.1) m .p,
         e.weightedLabelCount_eq]
       exact weightedLabelCount_filter_isSpecial Γ exc m (Or.inl rfl),
    by change halfWeightedCount H₀ excB₀ m .q = _
       rw [← double_weightedLabelCount_eq H₀ exc₀ (fun u hu ↦ (hexc₀ u hu).2.1) m .q,
         e.weightedLabelCount_eq]
       exact weightedLabelCount_filter_isSpecial Γ exc m (Or.inr rfl)⟩

theorem validState_toSimpleWrt {m : ℕ} (S : ValidState m)
    (hint : IsIntNormalized S) (hbdry : IsBdryNormalized S) (hnoII : HasNoTypeII S) :
    S.H.toCombinatorialDessin.IsSimpleWrt S.JB.toRealInterval m ∧
      (S.H.toCombinatorialDessin.labeledVertices .p).card = halfWeightedCount S.H S.excB m .p ∧
      (S.H.toCombinatorialDessin.labeledVertices .q).card =
        halfWeightedCount S.H S.excB m .q := by
  let Γ' := S.H.toCombinatorialDessin
  have hbdry_spec_deg (v) (hbv : IsBoundaryVertex S.H.G S.H.outerFace v)
      (hvS : S.H.IsSpecial v) (hvnE : v ∉ S.excB) : S.H.G.vertexDegree v = m + 1 := by
    have := (hbdry v hbv).2.2 hvS hvnE; have := two_le_vertexDegree_of_bdry S.H hbv
    obtain ⟨k, hk⟩ := S.hdvd_bdry v hbv hvS hvnE
    have : k ≤ 1 := Nat.le_of_mul_le_mul_left (by omega : m * k ≤ m * 1) S.hm
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> omega
  have hint_spec_deg (v) (hnb : ¬ IsBoundaryVertex S.H.G S.H.outerFace v)
      (hvS : S.H.IsSpecial v) : S.H.G.vertexDegree v = 2 * m := by
    have := (hint v hnb).2.2 hvS; have := S.H.G.vertexDegree_pos v
    obtain ⟨k, hk⟩ := S.hdvd_int v hnb hvS
    have : k ≤ 1 := Nat.le_of_mul_le_mul_left (by omega : (2 * m) * k ≤ (2 * m) * 1)
      (by have := S.hm; omega)
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> omega
  have hsimple1 (u : Γ'.G.Vertex) (hnode : Γ'.IsNode u) (hns : ¬ Γ'.IsSpecial u) :
      Γ'.G.vertexDegree u = 4 ∧ Γ'.label u ≠ some .r := by
    rw [CombinatorialDessin.IsNode_def] at hnode
    rcases hx : doubleVertEquiv S.H u with ⟨v, hbv⟩ | ⟨b, v, hnb⟩
    · have hu_eq : u = inlV S.H hbv := eq_inlV_of_doubleVertEquiv hbv hx
      subst hu_eq; rw [deg_inlV S.H] at hnode ⊢; rw [label_inlV S.H]
      have hns' : ¬ S.H.IsSpecial v := fun hs ↦ hns <| by
        rw [CombinatorialDessin.IsSpecial_def, label_inlV S.H]
        rwa [HalfDessin.IsSpecial_def] at hs
      rw [HalfDessin.IsSpecial_def] at hns'
      cases hLv : S.H.label v with
      | none => have := (hbdry v hbv).1 hLv; exact ⟨by omega, by simp⟩
      | some L => cases L with
        | p => exact absurd (Or.inl hLv) hns'
        | q => exact absurd (Or.inr hLv) hns'
        | r => have := (hbdry v hbv).2.1 hLv; omega
    · have hu_eq : u = inrV S.H b hnb := eq_inrV_of_doubleVertEquiv b hnb hx
      subst hu_eq; rw [deg_inrV S.H] at hnode ⊢; rw [label_inrV S.H]
      have hns' : ¬ S.H.IsSpecial v := fun hs ↦ hns <| by
        rw [CombinatorialDessin.IsSpecial_def, label_inrV S.H]
        rwa [HalfDessin.IsSpecial_def] at hs
      rw [HalfDessin.IsSpecial_def] at hns'
      obtain ⟨⟨k, hk⟩, _⟩ := even_and_two_le_of_interior S.H hnb
      cases hLv : S.H.label v with
      | none => have := (hint v hnb).1 hLv; exact ⟨by omega, by simp⟩
      | some L => cases L with
        | p => exact absurd (Or.inl hLv) hns'
        | q => exact absurd (Or.inr hLv) hns'
        | r => have := (hint v hnb).2.1 hLv; omega
  have hsimple2 (u : Γ'.G.Vertex) (hreal : Γ'.IsRealVertex u) (hnode : Γ'.IsNode u)
      (hns : ¬ Γ'.IsSpecial u) :
      ∃ w : Γ'.G.Vertex, Γ'.IsRealVertex w ∧ Γ'.IsNode w ∧ Γ'.AreNeighbors u w := by
    rcases (double_isRealVertex_iff S.H u).mp hreal with ⟨σ, hσ, rfl⟩
    obtain ⟨hdeg4, hnr⟩ := hsimple1 _ hnode hns
    have hdeg_σ : S.H.G.vertexDegree σ = 3 := by
      rw [deg_inlV S.H] at hdeg4; have := two_le_vertexDegree_of_bdry S.H hσ; omega
    have hlbl_σ : S.H.label σ = none := by
      have hns' : ¬ S.H.IsSpecial σ := fun hs ↦ hns <| by
        rw [CombinatorialDessin.IsSpecial_def, label_inlV S.H]
        rwa [HalfDessin.IsSpecial_def] at hs
      rw [HalfDessin.IsSpecial_def] at hns'; rw [label_inlV S.H] at hnr
      cases hL : S.H.label σ with
      | none => rfl
      | some L => cases L with
        | p => exact absurd (Or.inl hL) hns'
        | q => exact absurd (Or.inr hL) hns'
        | r => exact absurd hL hnr
    let w₀ := bdryDart S.H hσ
    let e := S.H.G.rot (S.H.G.rot w₀)
    have he_vert : S.H.G.vertexOf e = σ := by
      dsimp only [e]; rw [S.H.G.vertexOf_rot, S.H.G.vertexOf_rot, bdryDart_vertexOf]
    have hrot3 : S.H.G.rot e = w₀ := by
      have hp := S.H.G.rot_pow_vertexDegree w₀
      rw [bdryDart_vertexOf S.H hσ, hdeg_σ] at hp
      simpa [e, pow_succ', Perm.mul_apply] using hp
    have he_nf : S.H.G.faceOf e ≠ S.H.outerFace := fun hf ↦ by
      rw [(eq_bdryDart_iff S.H hσ he_vert).mpr hf] at hrot3
      exact (bdry_rot_out S.H (bdryDart_faceOf S.H hσ)).2 (hrot3 ▸ bdryDart_faceOf S.H hσ)
    have herev_nf : S.H.G.faceOf (S.H.G.edgeRev e) ≠ S.H.outerFace := fun hf ↦ by
      have hew : S.H.G.rot w₀ = w₀ :=
        S.H.G.rot.injective ((eq_rot_bdryDart_iff S.H hσ he_vert).mpr hf)
      exact (bdry_rot_out S.H (bdryDart_faceOf S.H hσ)).2 (hew ▸ bdryDart_faceOf S.H hσ)
    have hτ := hnoII σ hσ hlbl_σ hdeg_σ e he_vert he_nf herev_nf
    have hw'_node : Γ'.IsNode (inlV S.H hτ) := by
      have := three_le_vertexDegree_of_bdry_strict_inner S.H hτ rfl herev_nf
        (by rw [S.H.G.edgeRev_apply_apply]; exact he_nf)
      rw [CombinatorialDessin.IsNode_def, deg_inlV S.H]; omega
    let p : Γ'.G.D := (true, ⟨e, he_nf⟩)
    have hp_nc : Γ'.conjD p ≠ p := by
      change doubleConjD S.H.G S.H.outerFace p ≠ p
      rw [doubleConjD_of_ne S.H.G S.H.outerFace herev_nf]
      exact fun hc ↦ Bool.false_ne_true (congrArg Prod.fst hc)
    have hp_u : Γ'.G.vertexOf p = inlV S.H hσ := by
      have hbp : doubleBaseVertex S.H.G S.H.outerFace p = σ := by
        dsimp only [p]; rw [doubleBaseVertex_true]; exact he_vert
      rw [doubleVertEquiv_apply_inl S.H p (hbp.symm ▸ hσ)]
      exact inlV_congr (hbp.symm ▸ hσ) hσ hbp
    have hp_w : Γ'.G.vertexOf (Γ'.G.edgeRev p) = inlV S.H hτ := by
      change Γ'.G.vertexOf (doubleEdgeRev S.H.G S.H.outerFace p) = _
      rw [doubleEdgeRev_of_ne S.H.G S.H.outerFace herev_nf]
      exact doubleVertEquiv_apply_inl S.H (true, ⟨S.H.G.edgeRev e, herev_nf⟩) hτ
    refine ⟨inlV S.H hτ, (double_isRealVertex_iff S.H _).mpr ⟨_, hτ, rfl⟩, hw'_node, ?_⟩
    rw [CombinatorialDessin.AreNeighbors_def]; exact ⟨hnode, hw'_node, p, hp_nc, hp_u, hp_w⟩
  have hsimple3 (u : Γ'.G.Vertex) (huS : Γ'.IsSpecial u)
      (hor : ¬ Γ'.IsRealVertex u ∨ u ∈ S.JB.toRealInterval.verts) :
      Γ'.G.vertexDegree u = 2 * m := by
    rcases hx : doubleVertEquiv S.H u with ⟨v, hbv⟩ | ⟨b, v, hnb⟩
    · have hu_eq : u = inlV S.H hbv := eq_inlV_of_doubleVertEquiv hbv hx
      subst hu_eq
      have huJ :=
        hor.resolve_left (not_not.mpr ((double_isRealVertex_iff S.H _).mpr ⟨v, hbv, rfl⟩))
      rcases (mem_toRealInterval_verts_iff S.JB _).mp huJ with ⟨w, hwJ, heq⟩
      have hvnE : v ∉ S.excB := fun hvE ↦ (S.hexc v hvE).2.2 (inlV_inj heq ▸ hwJ)
      have hvS : S.H.IsSpecial v := by
        rw [CombinatorialDessin.IsSpecial_def, label_inlV S.H] at huS
        rwa [HalfDessin.IsSpecial_def]
      rw [deg_inlV S.H, hbdry_spec_deg v hbv hvS hvnE]; omega
    · have hu_eq : u = inrV S.H b hnb := eq_inrV_of_doubleVertEquiv b hnb hx
      subst hu_eq; rw [deg_inrV S.H]
      exact hint_spec_deg v hnb <| by
        rw [CombinatorialDessin.IsSpecial_def, label_inrV S.H] at huS
        rwa [HalfDessin.IsSpecial_def]
  have hcard_L (L : DessinLabel) (hL : L = .p ∨ L = .q) :
      (Γ'.labeledVertices L).card = halfWeightedCount S.H S.excB m L := by
    classical
    let exc₀ : Finset Γ'.G.Vertex := univ.filter fun u ↦
      ∃ (v : S.H.G.Vertex) (hv : IsBoundaryVertex S.H.G S.H.outerFace v),
        v ∈ S.excB ∧ u = inlV S.H hv
    have hexc₀_real : ∀ u ∈ exc₀, Γ'.IsRealVertex u := fun u hu ↦ by
      rcases (mem_filter.mp hu).2 with ⟨v, hv, _, rfl⟩
      exact (double_isRealVertex_iff S.H _).mpr ⟨v, hv, rfl⟩
    have hexcB_eq : (@Finset.filter S.H.G.Vertex
        (fun v ↦ ∃ hv : IsBoundaryVertex S.H.G S.H.outerFace v, inlV S.H hv ∈ exc₀)
        (Classical.decPred _) Finset.univ) = S.excB := by
      ext v
      simp only [exc₀, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨_, _, _, hwB, heq⟩ ↦ inlV_inj heq ▸ hwB,
        fun hvB ↦ ⟨(S.hexc v hvB).2.1, v, (S.hexc v hvB).2.1, hvB, rfl⟩⟩
    rw [← hexcB_eq, ← double_weightedLabelCount_eq S.H exc₀ hexc₀_real m L,
      CombinatorialDessin.weightedLabelCount_def]
    have hones : ∀ u ∈ Γ'.labeledVertices L \ exc₀, Γ'.G.vertexDegree u / (2 * m) = 1 :=
        fun u hu ↦ by
      rcases mem_sdiff.mp hu with ⟨huL, hunE⟩
      rw [CombinatorialDessin.mem_labeledVertices_iff] at huL
      have huS : Γ'.IsSpecial u := by
        rw [CombinatorialDessin.IsSpecial_def]
        rcases hL with rfl | rfl <;> [exact Or.inl huL; exact Or.inr huL]
      have hdeg2m : Γ'.G.vertexDegree u = 2 * m := by
        rcases hx : doubleVertEquiv S.H u with ⟨v, hbv⟩ | ⟨b, v, hnb⟩
        · have hu_eq : u = inlV S.H hbv := eq_inlV_of_doubleVertEquiv hbv hx
          subst hu_eq
          have hvnE : v ∉ S.excB := fun hvE ↦
            hunE (mem_filter.mpr ⟨mem_univ _, v, hbv, hvE, rfl⟩)
          have hvS : S.H.IsSpecial v := by
            rw [CombinatorialDessin.IsSpecial_def, label_inlV S.H] at huS
            rwa [HalfDessin.IsSpecial_def]
          rw [deg_inlV S.H, hbdry_spec_deg v hbv hvS hvnE]; omega
        · exact hsimple3 u huS (Or.inl fun hr ↦ by
            rcases (double_isRealVertex_iff S.H u).mp hr with ⟨w, hw, rfl⟩
            rw [doubleVertEquiv_inlV] at hx
            exact Sum.inl_ne_inr hx)
      rw [hdeg2m]; exact Nat.div_self (by have := S.hm; omega)
    rw [sum_congr rfl hones, sum_const, smul_eq_mul, mul_one,
      show (exc₀.filter fun u ↦ Γ'.label u = some L) = Γ'.labeledVertices L ∩ exc₀ from
        ext fun u ↦ by simp [CombinatorialDessin.mem_labeledVertices_iff, and_comm],
      add_comm, card_sdiff_add_card_inter]
  refine ⟨?_, hcard_L .p (Or.inl rfl), hcard_L .q (Or.inr rfl)⟩
  rw [CombinatorialDessin.IsSimpleWrt_def, CombinatorialDessin.IsSimpleDessin_def]
  exact ⟨⟨hsimple1, hsimple2⟩, S.hm, hsimple3⟩

/-! ### 3. Split-Ribbon-Graph Half-Dessin Builders and `ValidState` Transport -/

/-- Pullback orientation on `splitRG M d₁ s`, assigning `fNew` and `!fNew` to the bridge darts. -/
@[expose] def splitIsFwdFun {M : RibbonGraph.{0}} (isFwd₀ : M.D → Bool)
    (d₁ : M.D) (s : ℕ) (fNew : Bool) : (splitRG M d₁ s).D → Bool
  | Sum.inl x => isFwd₀ x
  | Sum.inr true => fNew
  | Sum.inr false => !fNew

@[simp] theorem splitIsFwdFun_inl {M : RibbonGraph.{0}} (isFwd₀ : M.D → Bool)
    (d₁ : M.D) (s : ℕ) (fNew : Bool) (x : M.D) :
    splitIsFwdFun isFwd₀ d₁ s fNew (splitInl M d₁ s x) = isFwd₀ x := rfl

@[simp] theorem splitIsFwdFun_inr_true {M : RibbonGraph.{0}} (isFwd₀ : M.D → Bool)
    (d₁ : M.D) (s : ℕ) (fNew : Bool) :
    splitIsFwdFun isFwd₀ d₁ s fNew (splitInr M d₁ s true) = fNew := rfl

@[simp] theorem splitIsFwdFun_inr_false {M : RibbonGraph.{0}} (isFwd₀ : M.D → Bool)
    (d₁ : M.D) (s : ℕ) (fNew : Bool) :
    splitIsFwdFun isFwd₀ d₁ s fNew (splitInr M d₁ s false) = !fNew := rfl

/-- Segment type on `splitRG M d₁ s`, assigning `cNew` to the new bridge darts. -/
@[expose] def splitEdgeTypeFun {M : RibbonGraph.{0}} (edgeType₀ : M.D → ZMod 3)
    (d₁ : M.D) (s : ℕ) (cNew : ZMod 3) : (splitRG M d₁ s).D → ZMod 3
  | Sum.inl x => edgeType₀ x
  | Sum.inr _ => cNew

@[simp] theorem splitEdgeTypeFun_inl {M : RibbonGraph.{0}} (edgeType₀ : M.D → ZMod 3)
    (d₁ : M.D) (s : ℕ) (cNew : ZMod 3) (x : M.D) :
    splitEdgeTypeFun edgeType₀ d₁ s cNew (splitInl M d₁ s x) = edgeType₀ x := rfl

@[simp] theorem splitEdgeTypeFun_inr {M : RibbonGraph.{0}} (edgeType₀ : M.D → ZMod 3)
    (d₁ : M.D) (s : ℕ) (cNew : ZMod 3) (b : Bool) :
    splitEdgeTypeFun edgeType₀ d₁ s cNew (splitInr M d₁ s b) = cNew := by cases b <;> rfl

theorem splitIsFwdFun_edgeRev {M : RibbonGraph.{0}} (isFwd₀ : M.D → Bool)
    (hrev : ∀ d : M.D, isFwd₀ (M.edgeRev d) = !isFwd₀ d) (d₁ : M.D) (s : ℕ) (fNew : Bool) :
    ∀ y : (splitRG M d₁ s).D,
      splitIsFwdFun isFwd₀ d₁ s fNew ((splitRG M d₁ s).edgeRev y) =
        !splitIsFwdFun isFwd₀ d₁ s fNew y
  | Sum.inl x => hrev x
  | Sum.inr true => by
    rw [show (Sum.inr true : (splitRG M d₁ s).D) = splitInr M d₁ s true from rfl,
      splitRG_edgeRev_inr]
    rfl
  | Sum.inr false => by
    rw [show (Sum.inr false : (splitRG M d₁ s).D) = splitInr M d₁ s false from rfl,
      splitRG_edgeRev_inr]
    simp [splitIsFwdFun]

theorem splitEdgeTypeFun_edgeRev {M : RibbonGraph.{0}} (edgeType₀ : M.D → ZMod 3)
    (hrev : ∀ d : M.D, edgeType₀ (M.edgeRev d) = edgeType₀ d) (d₁ : M.D) (s : ℕ) (cNew : ZMod 3) :
    ∀ y : (splitRG M d₁ s).D,
      splitEdgeTypeFun edgeType₀ d₁ s cNew ((splitRG M d₁ s).edgeRev y) =
        splitEdgeTypeFun edgeType₀ d₁ s cNew y
  | Sum.inl x => hrev x
  | Sum.inr true => by
    rw [show (Sum.inr true : (splitRG M d₁ s).D) = splitInr M d₁ s true from rfl,
      splitRG_edgeRev_inr]; rfl
  | Sum.inr false => by
    rw [show (Sum.inr false : (splitRG M d₁ s).D) = splitInr M d₁ s false from rfl,
      splitRG_edgeRev_inr]; rfl

theorem splitRG_vertexOf_inr (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) (b : Bool) :
    (splitRG M d₁ s).vertexOf (splitInr M d₁ s b) =
      (splitVertEquiv M d₁ hs0 hs).symm (Sum.inr b) :=
  (splitVertEquiv_symm_inr M d₁ hs0 hs b).symm

theorem splitRG_vertexOf_inl_of_ne (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) {x : M.D}
    (hx : M.vertexOf x ≠ M.vertexOf d₁) :
    (splitRG M d₁ s).vertexOf (splitInl M d₁ s x) =
      (splitVertEquiv M d₁ hs0 hs).symm (Sum.inl ⟨M.vertexOf x, hx⟩) :=
  (splitVertEquiv_symm_inl M d₁ hs0 hs hx rfl).symm

theorem splitRG_vertexOf_inl_cases (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) {x : M.D}
    (hx : M.vertexOf x = M.vertexOf d₁) :
    (splitRG M d₁ s).vertexOf (splitInl M d₁ s x) =
        (splitVertEquiv M d₁ hs0 hs).symm (Sum.inr true) ∨
      (splitRG M d₁ s).vertexOf (splitInl M d₁ s x) =
        (splitVertEquiv M d₁ hs0 hs).symm (Sum.inr false) := by
  obtain ⟨i, hi⟩ := (M.vertexCycleEquiv d₁).surjective ⟨x, hx⟩
  have hxe : x = (M.rot ^ i.1) d₁ :=
    (congrArg Subtype.val hi).symm.trans (M.vertexCycleEquiv_apply_val d₁ i)
  have hdeg := splitRG_degrees_and_ne M d₁ hs0 hs
  by_cases his : i.1 < s
  · left
    rw [splitVertEquiv_symm_inr, (hdeg.2.2.2.1 _).mpr (Or.inr ⟨i.1, his, congrArg Sum.inl hxe⟩)]
  · right
    rw [splitVertEquiv_symm_inr, (hdeg.2.2.2.2 _).mpr
      (Or.inr ⟨i.1 - s, by have := i.2; omega, congrArg Sum.inl (by
        rw [hxe, show s + (i.1 - s) = i.1 by omega])⟩)]

theorem splitRG_rot_inl_of_vertexOf_ne (M : RibbonGraph.{0}) (d₁ : M.D) (s : ℕ) {x : M.D}
    (hx : M.vertexOf x ≠ M.vertexOf d₁) :
    (splitRG M d₁ s).rot (splitInl M d₁ s x) = splitInl M d₁ s (M.rot x) :=
  splitRG_rot_inl_of_ne M d₁ s (fun hc ↦ hx (by rw [← M.vertexOf_rot x, hc]))
    (fun hc ↦ hx (by
      rw [← M.vertexOf_rot x, hc]
      exact M.vertexOf_eq_vertexOf_iff.mpr (SameCycle.symm ⟨(s : ℤ), rfl⟩)))

theorem splitRG_exists_inl_same_face (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) (y : (splitRG M d₁ s).D) :
    ∃ x : M.D, (splitRG M d₁ s).faceOf (splitInl M d₁ s x) = (splitRG M d₁ s).faceOf y := by
  rcases y with x | b
  · exact ⟨x, rfl⟩
  · cases b
    · exact ⟨(M.rot ^ (s - 1)) d₁, ((splitRG_faceOf_inr M d₁ hs0 hs).2).symm⟩
    · exact ⟨M.rot⁻¹ d₁, ((splitRG_faceOf_inr M d₁ hs0 hs).1).symm⟩

theorem splitRG_facePerm_inl_of_ne_darts (M : RibbonGraph.{0}) (d₁ : M.D) {s : ℕ}
    (hs0 : 0 < s) {x : M.D} (h1 : x ≠ M.edgeRev d₁) (h2 : x ≠ M.edgeRev ((M.rot ^ s) d₁)) :
    (splitRG M d₁ s).facePerm (splitInl M d₁ s x) = splitInl M d₁ s (M.facePerm x) := by
  have hrot_fp : M.rot (M.facePerm x) = M.edgeRev x := by
    rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, Perm.inv_def, M.rot.apply_symm_apply]
  refine splitRG_facePerm_inl_of_ne M d₁ hs0 (fun hc ↦ h1 <| M.edgeRev.injective ?_)
    (fun hc ↦ h2 <| M.edgeRev.injective ?_)
  · rw [M.edgeRev_apply_apply, ← hrot_fp, hc, Perm.inv_def, M.rot.apply_symm_apply]
  · rw [M.edgeRev_apply_apply, ← hrot_fp, hc, ← Perm.mul_apply, ← pow_succ',
      Nat.sub_add_cancel hs0]

theorem isFwd_pow_of_interior {M : RibbonGraph.{0}} {outerFace : M.Face}
    {isFwd₀ : M.D → Bool} (hcons : M.IsInnerFaceConsistent {outerFace} isFwd₀)
    {d : M.D} (hnb : ¬ IsBoundaryVertex M outerFace (M.vertexOf d)) (k : ℕ) :
    isFwd₀ ((M.rot ^ k) d) = if k % 2 = 0 then isFwd₀ d else !isFwd₀ d := by
  have hrot_step (x : M.D) (hx : ¬ IsBoundaryVertex M outerFace (M.vertexOf x)) :
      isFwd₀ (M.rot x) = !isFwd₀ x := by
    have hfp : M.facePerm (M.edgeRev (M.rot x)) = x := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, M.edgeRev_apply_apply,
        Perm.inv_def, M.rot.symm_apply_apply]
    have hnf : M.faceOf (M.edgeRev (M.rot x)) ≠ outerFace := fun hf ↦
      hx ⟨x, by rw [← hfp, M.faceOf_facePerm]; exact hf, rfl⟩
    have hc := hcons.2 (M.edgeRev (M.rot x)) (by simpa using hnf)
    rw [hfp, hcons.1] at hc
    cases h1 : isFwd₀ (M.rot x) <;> cases h2 : isFwd₀ x <;> simp_all
  induction k with
  | zero => simp
  | succ k ih =>
    have hvk : ¬ IsBoundaryVertex M outerFace (M.vertexOf ((M.rot ^ k) d)) := by
      rwa [M.vertexOf_eq_vertexOf_iff.mpr
        (SameCycle.symm ⟨(k : ℤ), by rw [zpow_natCast]⟩)]
    rw [pow_succ', Perm.mul_apply, hrot_step _ hvk, ih]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, Nat.add_mod]

theorem splitRG_int_isInnerFaceConsistent {M : RibbonGraph.{0}} {outerFace : M.Face}
    {isFwd₀ : M.D → Bool} (hcons : M.IsInnerFaceConsistent {outerFace} isFwd₀)
    {d₁ w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace)
    (hnb : ¬ IsBoundaryVertex M outerFace (M.vertexOf d₁)) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf d₁)) (hodd : Odd s) :
    (splitRG M d₁ s).IsInnerFaceConsistent
      {(splitRG M d₁ s).faceOf (splitInl M d₁ s w₀)}
      (splitIsFwdFun isFwd₀ d₁ s (!isFwd₀ d₁)) := by
  let M' := splitRG M d₁ s
  rw [RibbonGraph.isInnerFaceConsistent_iff, RibbonGraph.isEdgeOrientation_iff]
  refine ⟨splitIsFwdFun_edgeRev isFwd₀ hcons.1 d₁ s (!isFwd₀ d₁), fun y hy ↦ ?_⟩
  have hy' : M'.faceOf y ≠ M'.faceOf (splitInl M d₁ s w₀) := by simpa using hy
  obtain ⟨hft, hff, hpt, hpf⟩ := splitRG_facePerm_special M d₁ hs0 hs
  rcases y with x | b
  · by_cases h1 : x = M.edgeRev d₁
    · subst h1
      rw [show (Sum.inl (M.edgeRev d₁) : M'.D) = splitInl M d₁ s (M.edgeRev d₁) from rfl, hpt]
      dsimp only [splitIsFwdFun]; rw [hcons.1]
    · by_cases h2 : x = M.edgeRev ((M.rot ^ s) d₁)
      · subst h2
        rw [show (Sum.inl (M.edgeRev ((M.rot ^ s) d₁)) : M'.D) =
          splitInl M d₁ s (M.edgeRev ((M.rot ^ s) d₁)) from rfl, hpf]
        have hs_odd : isFwd₀ ((M.rot ^ s) d₁) = !isFwd₀ d₁ := by
          rw [isFwd_pow_of_interior hcons hnb s]; simp [Nat.odd_iff.mp hodd]
        dsimp only [splitIsFwdFun]; rw [hcons.1, hs_odd, Bool.not_not]
      · rw [show (Sum.inl x : M'.D) = splitInl M d₁ s x from rfl,
          splitRG_facePerm_inl_of_ne_darts M d₁ hs0 h1 h2]
        have hfx : M.faceOf x ≠ outerFace := fun hf ↦
          hy' ((splitRG_int_faceOf_inl_iff M outerFace d₁ hw₀ hs0 hs x).mpr hf)
        exact hcons.2 x (by simpa using hfx)
  · cases b
    · rw [show (Sum.inr false : M'.D) = splitInr M d₁ s false from rfl, hff]
      have hev : (s - 1) % 2 = 0 := by obtain ⟨k, rfl⟩ := hodd; omega
      have hsm1 : isFwd₀ ((M.rot ^ (s - 1)) d₁) = isFwd₀ d₁ := by
        rw [isFwd_pow_of_interior hcons hnb (s - 1), ite_eq_left_iff.mpr (fun hc ↦ (hc hev).elim)]
      dsimp only [splitIsFwdFun]; rw [Bool.not_not, hsm1]
    · rw [show (Sum.inr true : M'.D) = splitInr M d₁ s true from rfl, hft]
      have hinv_nb : ¬ IsBoundaryVertex M outerFace (M.vertexOf (M.rot⁻¹ d₁)) := by
        have hr : M.vertexOf (M.rot⁻¹ d₁) = M.vertexOf d₁ := by
          rw [← M.vertexOf_rot (M.rot⁻¹ d₁), Perm.inv_def, M.rot.apply_symm_apply]
        rwa [hr]
      have h1 := isFwd_pow_of_interior hcons hinv_nb 1
      simp only [pow_one, Nat.one_mod, one_ne_zero, ↓reduceIte, Perm.inv_def,
        M.rot.apply_symm_apply] at h1
      have hrot_inv : isFwd₀ (M.rot⁻¹ d₁) = !isFwd₀ d₁ := by
        cases h2 : isFwd₀ d₁ <;> cases h3 : isFwd₀ (M.rot⁻¹ d₁) <;> simp_all
      dsimp only [splitIsFwdFun]; exact hrot_inv

theorem pow_rot_ne_of_bdry_local {M : RibbonGraph.{0}} {outerFace : M.Face}
    (hsimple : ∀ d₁ d₂ : M.D, M.faceOf d₁ = outerFace → M.faceOf d₂ = outerFace →
      M.vertexOf d₁ = M.vertexOf d₂ → d₁ = d₂)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace)
    {k : ℕ} (hk0 : 0 < k) (hk : k < M.vertexDegree (M.vertexOf w₀)) :
    M.faceOf ((M.rot ^ k) w₀) ≠ outerFace := fun hf ↦
  pow_rot_ne_of_lt_deg M w₀ hk (j := 0) (M.vertexDegree_pos _) (by omega)
    (hsimple _ w₀ hf hw₀ (M.vertexOf_eq_vertexOf_iff.mpr (SameCycle.symm ⟨(k : ℤ), rfl⟩)))

theorem splitRG_bdry_isInnerFaceConsistent {M : RibbonGraph.{0}} {outerFace : M.Face}
    {isFwd₀ : M.D → Bool} (hcons : M.IsInnerFaceConsistent {outerFace} isFwd₀)
    (hsimple : ∀ d₁ d₂ : M.D, M.faceOf d₁ = outerFace → M.faceOf d₂ = outerFace →
      M.vertexOf d₁ = M.vertexOf d₂ → d₁ = d₂)
    {w₀ : M.D} (hw₀ : M.faceOf w₀ = outerFace) {s : ℕ}
    (hs0 : 0 < s) (hs : s < M.vertexDegree (M.vertexOf (M.rot w₀))) :
    (splitRG M (M.rot w₀) s).IsInnerFaceConsistent
      {(splitRG M (M.rot w₀) s).faceOf (splitInr M (M.rot w₀) s true)}
      (splitIsFwdFun isFwd₀ (M.rot w₀) s (!isFwd₀ ((M.rot ^ s) w₀))) := by
  let M' := splitRG M (M.rot w₀) s
  rw [RibbonGraph.isInnerFaceConsistent_iff, RibbonGraph.isEdgeOrientation_iff]
  refine ⟨splitIsFwdFun_edgeRev isFwd₀ hcons.1 (M.rot w₀) s (!isFwd₀ ((M.rot ^ s) w₀)),
    fun y hy ↦ ?_⟩
  have hy' : M'.faceOf y ≠ M'.faceOf (splitInr M (M.rot w₀) s true) := by simpa using hy
  obtain ⟨hft, hff, hpt, hpf⟩ := splitRG_facePerm_special M (M.rot w₀) hs0 hs
  have hs' : s < M.vertexDegree (M.vertexOf w₀) := by rwa [M.vertexOf_rot] at hs
  rcases y with x | b
  · by_cases h1 : x = M.edgeRev (M.rot w₀)
    · exfalso; apply hy'
      rw [h1, show (Sum.inl (M.edgeRev (M.rot w₀)) : M'.D) =
        splitInl M (M.rot w₀) s (M.edgeRev (M.rot w₀)) from rfl, ← M'.faceOf_facePerm, hpt]
    · by_cases h2 : x = M.edgeRev ((M.rot ^ s) (M.rot w₀))
      · rw [h2, show (Sum.inl (M.edgeRev ((M.rot ^ s) (M.rot w₀))) : M'.D) =
          splitInl M (M.rot w₀) s (M.edgeRev ((M.rot ^ s) (M.rot w₀))) from rfl, hpf]
        have hfp_s : M.facePerm (M.edgeRev ((M.rot ^ (s + 1)) w₀)) = (M.rot ^ s) w₀ := by
          rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, M.edgeRev_apply_apply,
            pow_succ', Perm.mul_apply, Perm.inv_def, M.rot.symm_apply_apply]
        have hnf_s : M.faceOf (M.edgeRev ((M.rot ^ (s + 1)) w₀)) ≠ outerFace := by
          rw [← M.faceOf_facePerm, hfp_s]; exact pow_rot_ne_of_bdry_local hsimple hw₀ hs0 hs'
        have hstep := hcons.2 (M.edgeRev ((M.rot ^ (s + 1)) w₀)) (by simpa using hnf_s)
        rw [hfp_s, hcons.1] at hstep
        have hpow_eq : (M.rot ^ s) (M.rot w₀) = (M.rot ^ (s + 1)) w₀ := by
          rw [← Perm.mul_apply, ← pow_succ]
        rw [hpow_eq]; dsimp only [splitIsFwdFun]; rw [Bool.not_not, hcons.1, hstep]
      · rw [show (Sum.inl x : M'.D) = splitInl M (M.rot w₀) s x from rfl,
          splitRG_facePerm_inl_of_ne_darts M (M.rot w₀) hs0 h1 h2]
        have hfx : M.faceOf x ≠ outerFace := fun hf ↦
          hy' ((splitRG_bdry_faceOf_inl_iff M outerFace hw₀ hs0 hs x).mpr hf)
        exact hcons.2 x (by simpa using hfx)
  · cases b
    · rw [show (Sum.inr false : M'.D) = splitInr M (M.rot w₀) s false from rfl, hff]
      have heq : (M.rot ^ (s - 1)) (M.rot w₀) = (M.rot ^ s) w₀ := by
        rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hs0]
      simp [splitIsFwdFun, heq]
    · exact absurd rfl hy'

/-- Vertex label map for a single unlabeled vertex split on `H`. -/
noncomputable def split1Label (H : HalfDessin.{0}) (d₁ : H.G.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < H.G.vertexDegree (H.G.vertexOf d₁)) :
    (splitRG H.G d₁ s).Vertex → Option DessinLabel := fun v ↦
  match splitVertEquiv H.G d₁ hs0 hs v with
  | Sum.inr _ => none
  | Sum.inl x => H.label x.1

@[simp] theorem split1Label_inr (H : HalfDessin.{0}) (d₁ : H.G.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < H.G.vertexDegree (H.G.vertexOf d₁)) (b : Bool) :
    split1Label H d₁ hs0 hs ((splitVertEquiv H.G d₁ hs0 hs).symm (Sum.inr b)) = none := by
  dsimp only [split1Label]; rw [(splitVertEquiv H.G d₁ hs0 hs).apply_symm_apply]

@[simp] theorem split1Label_inl (H : HalfDessin.{0}) (d₁ : H.G.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < H.G.vertexDegree (H.G.vertexOf d₁))
    (x : {v : H.G.Vertex // v ≠ H.G.vertexOf d₁}) :
    split1Label H d₁ hs0 hs ((splitVertEquiv H.G d₁ hs0 hs).symm (Sum.inl x)) = H.label x.1 := by
  dsimp only [split1Label]; rw [(splitVertEquiv H.G d₁ hs0 hs).apply_symm_apply]

/-- Construct the resulting `HalfDessin` after splitting an unlabeled vertex of `H`. -/
@[expose] noncomputable def mkSplit1HalfDessin (H : HalfDessin.{0}) (d₁ : H.G.D) {s : ℕ}
    (hs0 : 0 < s) (hs : s < H.G.vertexDegree (H.G.vertexOf d₁))
    (hL : H.label (H.G.vertexOf d₁) = none)
    (outerFace' : (splitRG H.G d₁ s).Face)
    (hrev' : ∀ y : (splitRG H.G d₁ s).D, (splitRG H.G d₁ s).faceOf y = outerFace' →
      (splitRG H.G d₁ s).faceOf ((splitRG H.G d₁ s).edgeRev y) ≠ outerFace')
    (hsimple' : ∀ y₁ y₂ : (splitRG H.G d₁ s).D,
      (splitRG H.G d₁ s).faceOf y₁ = outerFace' → (splitRG H.G d₁ s).faceOf y₂ = outerFace' →
      (splitRG H.G d₁ s).vertexOf y₁ = (splitRG H.G d₁ s).vertexOf y₂ → y₁ = y₂)
    (fNew : Bool)
    (hcons' : (splitRG H.G d₁ s).IsInnerFaceConsistent {outerFace'}
      (splitIsFwdFun H.isFwd d₁ s fNew))
    (cNew : ZMod 3) (hcNew : ∀ z : H.G.D, H.G.vertexOf z = H.G.vertexOf d₁ → H.edgeType z = cNew)
    (hface_inl : ∀ x : H.G.D,
      (splitRG H.G d₁ s).faceOf (splitInl H.G d₁ s x) = outerFace' ↔ H.G.faceOf x = H.outerFace)
    (hface_ex : ∀ y : (splitRG H.G d₁ s).D, (splitRG H.G d₁ s).faceOf y ≠ outerFace' →
      ∃ x : H.G.D, (splitRG H.G d₁ s).faceOf (splitInl H.G d₁ s x) =
        (splitRG H.G d₁ s).faceOf y) :
    HalfDessin.{0} where
  G := splitRG H.G d₁ s
  isPlanar := splitRG_isPlanar H.G H.isPlanar d₁ hs0 hs
  outerFace := outerFace'
  outerFace_edgeRev_ne := hrev'
  outerFace_simple := hsimple'
  isFwd := splitIsFwdFun H.isFwd d₁ s fNew
  innerFaceConsistent_isFwd := hcons'
  label := split1Label H d₁ hs0 hs
  edgeType := splitEdgeTypeFun H.edgeType d₁ s cNew
  edgeType_edgeRev := splitEdgeTypeFun_edgeRev H.edgeType H.edgeType_edgeRev d₁ s cNew
  edgeType_label := fun y L' hy ↦ by
    rcases y with x | b
    · by_cases hxu : H.G.vertexOf x = H.G.vertexOf d₁
      · rcases splitRG_vertexOf_inl_cases H.G d₁ hs0 hs hxu with h | h <;>
          rw [h, split1Label_inr] at hy <;> cases hy
      · rw [show (Sum.inl x : (splitRG H.G d₁ s).D) = splitInl H.G d₁ s x from rfl,
          splitRG_vertexOf_inl_of_ne H.G d₁ hs0 hs hxu, split1Label_inl] at hy
        exact H.edgeType_label x L' hy
    · rw [show (Sum.inr b : (splitRG H.G d₁ s).D) = splitInr H.G d₁ s b from rfl,
        splitRG_vertexOf_inr H.G d₁ hs0 hs b, split1Label_inr] at hy
      cases hy
  edgeType_unlabeled := fun y hy_lbl hy_nf ↦ by
    let M := H.G; let M' := splitRG M d₁ s; let eV := splitVertEquiv M d₁ hs0 hs
    rcases hy_v : eV (M'.vertexOf y) with ⟨v, hv⟩ | b
    · obtain ⟨x, rfl⟩ : ∃ x, y = splitInl M d₁ s x := by
        rcases y with x | b'
        · exact ⟨x, rfl⟩
        · rw [show (Sum.inr b' : M'.D) = splitInr M d₁ s b' from rfl,
            splitRG_vertexOf_inr M d₁ hs0 hs b', eV.apply_symm_apply] at hy_v
          exact absurd hy_v Sum.inr_ne_inl
      have hvx : M.vertexOf x ≠ M.vertexOf d₁ := fun hc ↦ by
        rcases splitRG_vertexOf_inl_cases M d₁ hs0 hs hc with h | h <;>
          rw [h, eV.apply_symm_apply] at hy_v <;> exact Sum.inr_ne_inl hy_v
      rw [splitRG_vertexOf_inl_of_ne M d₁ hs0 hs hvx, split1Label_inl] at hy_lbl
      rw [splitRG_rot_inl_of_vertexOf_ne M d₁ s hvx]
      exact H.edgeType_unlabeled x hy_lbl (fun hf ↦ hy_nf ((hface_inl x).mpr hf))
    · have hor : ∀ z : M'.D, M'.vertexOf z = M'.vertexOf y →
          splitEdgeTypeFun H.edgeType d₁ s cNew z = cNew := fun z hz ↦ by
        have hzb : M'.vertexOf z = M'.vertexOf (splitInr M d₁ s b) :=
          hz.trans ((eV.injective (by rw [hy_v, eV.apply_symm_apply])).trans
            (splitVertEquiv_symm_inr M d₁ hs0 hs b))
        rcases b with _ | _
        · rcases (splitRG_degrees_and_ne M d₁ hs0 hs).2.2.2.2 z |>.mp hzb with rfl | ⟨i, _, rfl⟩
          · rfl
          · exact hcNew _ (M.vertexOf_eq_vertexOf_iff.mpr
              (SameCycle.symm ⟨((s + i : ℕ) : ℤ), rfl⟩))
        · rcases (splitRG_degrees_and_ne M d₁ hs0 hs).2.2.2.1 z |>.mp hzb with rfl | ⟨i, _, rfl⟩
          · rfl
          · exact hcNew _ (M.vertexOf_eq_vertexOf_iff.mpr (SameCycle.symm ⟨(i : ℤ), rfl⟩))
      exact (hor (M'.rot y) (M'.vertexOf_rot y)).trans (hor y rfl).symm
  inner_face_has_labeled := fun f hf ↦ by
    obtain ⟨y, rfl⟩ := (splitRG H.G d₁ s).faceOf_surjective f
    obtain ⟨x, hxf⟩ := hface_ex y hf
    have hfx : H.G.faceOf x ≠ H.outerFace := fun hc ↦
      hf (hxf.symm.trans ((hface_inl x).mpr hc))
    obtain ⟨z, hzf, hzl⟩ := H.inner_face_has_labeled (H.G.faceOf x) hfx
    have hzn : H.G.vertexOf z ≠ H.G.vertexOf d₁ := fun hc ↦ hzl (by rw [hc, hL])
    refine ⟨splitInl H.G d₁ s z,
      ((splitRG_faceOf_inl_eq_iff H.G d₁ hs0 hs z x).mpr hzf).trans hxf, ?_⟩
    rw [splitRG_vertexOf_inl_of_ne H.G d₁ hs0 hs hzn, split1Label_inl]
    exact hzl

@[simp] theorem mkSplit1HalfDessin_G {H d₁ s hs0 hs hL outerFace' hrev' hsimple' fNew hcons' cNew
    hcNew hface_inl hface_ex} :
    (mkSplit1HalfDessin H d₁ (s := s) hs0 hs hL outerFace' hrev' hsimple' fNew hcons' cNew hcNew
      hface_inl hface_ex).G = splitRG H.G d₁ s := rfl

@[simp] theorem mkSplit1HalfDessin_outerFace {H d₁ s hs0 hs hL outerFace' hrev' hsimple' fNew
    hcons' cNew hcNew hface_inl hface_ex} :
    (mkSplit1HalfDessin H d₁ (s := s) hs0 hs hL outerFace' hrev' hsimple' fNew hcons' cNew hcNew
      hface_inl hface_ex).outerFace = outerFace' := rfl

@[simp] theorem mkSplit1HalfDessin_label {H d₁ s hs0 hs hL outerFace' hrev' hsimple' fNew hcons'
    cNew hcNew hface_inl hface_ex} :
    (mkSplit1HalfDessin H d₁ (s := s) hs0 hs hL outerFace' hrev' hsimple' fNew hcons' cNew hcNew
      hface_inl hface_ex).label = split1Label H d₁ hs0 hs := rfl

/-- Vertex label map for a two-step labeled vertex split on `H`. -/
noncomputable def split2Label (H : HalfDessin.{0}) (L : DessinLabel) (d₁ : H.G.D)
    {s₁ : ℕ} (hs₁_0 : 0 < s₁) (hs₁_lt : s₁ < H.G.vertexDegree (H.G.vertexOf d₁))
    (d₂ : (splitRG H.G d₁ s₁).D) {s₂ : ℕ} (hs₂_0 : 0 < s₂)
    (hs₂_lt : s₂ < (splitRG H.G d₁ s₁).vertexDegree ((splitRG H.G d₁ s₁).vertexOf d₂)) :
    (splitRG (splitRG H.G d₁ s₁) d₂ s₂).Vertex → Option DessinLabel := fun v ↦
  match splitVertEquiv (splitRG H.G d₁ s₁) d₂ hs₂_0 hs₂_lt v with
  | Sum.inr true => none
  | Sum.inr false => some L
  | Sum.inl v₁ =>
    match splitVertEquiv H.G d₁ hs₁_0 hs₁_lt v₁.1 with
    | Sum.inr _ => some L
    | Sum.inl v₀ => H.label v₀.1

@[simp] theorem split2Label_inr_true (H : HalfDessin.{0}) (L : DessinLabel) (d₁ : H.G.D)
    {s₁ : ℕ} (hs₁_0 : 0 < s₁) (hs₁_lt : s₁ < H.G.vertexDegree (H.G.vertexOf d₁))
    (d₂ : (splitRG H.G d₁ s₁).D) {s₂ : ℕ} (hs₂_0 : 0 < s₂)
    (hs₂_lt : s₂ < (splitRG H.G d₁ s₁).vertexDegree ((splitRG H.G d₁ s₁).vertexOf d₂)) :
    split2Label H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt
      ((splitVertEquiv (splitRG H.G d₁ s₁) d₂ hs₂_0 hs₂_lt).symm (Sum.inr true)) = none := by
  dsimp only [split2Label]; rw [(splitVertEquiv _ d₂ hs₂_0 hs₂_lt).apply_symm_apply]

@[simp] theorem split2Label_inr_false (H : HalfDessin.{0}) (L : DessinLabel) (d₁ : H.G.D)
    {s₁ : ℕ} (hs₁_0 : 0 < s₁) (hs₁_lt : s₁ < H.G.vertexDegree (H.G.vertexOf d₁))
    (d₂ : (splitRG H.G d₁ s₁).D) {s₂ : ℕ} (hs₂_0 : 0 < s₂)
    (hs₂_lt : s₂ < (splitRG H.G d₁ s₁).vertexDegree ((splitRG H.G d₁ s₁).vertexOf d₂)) :
    split2Label H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt
      ((splitVertEquiv (splitRG H.G d₁ s₁) d₂ hs₂_0 hs₂_lt).symm (Sum.inr false)) = some L := by
  dsimp only [split2Label]; rw [(splitVertEquiv _ d₂ hs₂_0 hs₂_lt).apply_symm_apply]

@[simp] theorem split2Label_inl_inr (H : HalfDessin.{0}) (L : DessinLabel) (d₁ : H.G.D)
    {s₁ : ℕ} (hs₁_0 : 0 < s₁) (hs₁_lt : s₁ < H.G.vertexDegree (H.G.vertexOf d₁))
    (d₂ : (splitRG H.G d₁ s₁).D) {s₂ : ℕ} (hs₂_0 : 0 < s₂)
    (hs₂_lt : s₂ < (splitRG H.G d₁ s₁).vertexDegree ((splitRG H.G d₁ s₁).vertexOf d₂))
    {b : Bool} (hb : (splitVertEquiv H.G d₁ hs₁_0 hs₁_lt).symm (Sum.inr b) ≠
      (splitRG H.G d₁ s₁).vertexOf d₂) :
    split2Label H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt
      ((splitVertEquiv (splitRG H.G d₁ s₁) d₂ hs₂_0 hs₂_lt).symm
        (Sum.inl ⟨(splitVertEquiv H.G d₁ hs₁_0 hs₁_lt).symm (Sum.inr b), hb⟩)) = some L := by
  dsimp only [split2Label]; rw [(splitVertEquiv _ d₂ hs₂_0 hs₂_lt).apply_symm_apply]; dsimp only
  rw [(splitVertEquiv H.G d₁ hs₁_0 hs₁_lt).apply_symm_apply]

@[simp] theorem split2Label_inl_inl (H : HalfDessin.{0}) (L : DessinLabel) (d₁ : H.G.D)
    {s₁ : ℕ} (hs₁_0 : 0 < s₁) (hs₁_lt : s₁ < H.G.vertexDegree (H.G.vertexOf d₁))
    (d₂ : (splitRG H.G d₁ s₁).D) {s₂ : ℕ} (hs₂_0 : 0 < s₂)
    (hs₂_lt : s₂ < (splitRG H.G d₁ s₁).vertexDegree ((splitRG H.G d₁ s₁).vertexOf d₂))
    (x : {v : H.G.Vertex // v ≠ H.G.vertexOf d₁})
    (hx : (splitVertEquiv H.G d₁ hs₁_0 hs₁_lt).symm (Sum.inl x) ≠
      (splitRG H.G d₁ s₁).vertexOf d₂) :
    split2Label H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt
      ((splitVertEquiv (splitRG H.G d₁ s₁) d₂ hs₂_0 hs₂_lt).symm
        (Sum.inl ⟨(splitVertEquiv H.G d₁ hs₁_0 hs₁_lt).symm (Sum.inl x), hx⟩)) = H.label x.1 := by
  dsimp only [split2Label]; rw [(splitVertEquiv _ d₂ hs₂_0 hs₂_lt).apply_symm_apply]; dsimp only
  rw [(splitVertEquiv H.G d₁ hs₁_0 hs₁_lt).apply_symm_apply]

theorem step2_setup {M : RibbonGraph.{0}} (d₁ : M.D) {s₁ : ℕ}
    (hs₁_0 : 0 < s₁) (hs₁_lt : s₁ < M.vertexDegree (M.vertexOf d₁))
    (d₂ : (splitRG M d₁ s₁).D) {s₂ : ℕ} (hs₂_0 : 0 < s₂)
    (hs₂_lt : s₂ < (splitRG M d₁ s₁).vertexDegree ((splitRG M d₁ s₁).vertexOf d₂))
    (hd₂_big : (splitRG M d₁ s₁).vertexOf d₂ =
      (splitVertEquiv M d₁ hs₁_0 hs₁_lt).symm (Sum.inr false)) :
    let M₁ := splitRG M d₁ s₁
    let eV₁ := splitVertEquiv M d₁ hs₁_0 hs₁_lt
    let M₂ := splitRG M₁ d₂ s₂
    let eV₂ := splitVertEquiv M₁ d₂ hs₂_0 hs₂_lt
    let u_t₁ : M₁.Vertex := eV₁.symm (Sum.inr true)
    have hne_big : u_t₁ ≠ M₁.vertexOf d₂ := fun hc ↦
      Bool.noConfusion (Sum.inr.inj (eV₁.symm.injective (hc.trans hd₂_big)))
    let u_t : M₂.Vertex := eV₂.symm (Sum.inl ⟨u_t₁, hne_big⟩)
    let u_mid : M₂.Vertex := eV₂.symm (Sum.inr true)
    let u_rem : M₂.Vertex := eV₂.symm (Sum.inr false)
    let mapO : (v : M.Vertex) → v ≠ M.vertexOf d₁ → M₂.Vertex := fun v hv ↦
      eV₂.symm (Sum.inl ⟨eV₁.symm (Sum.inl ⟨v, hv⟩), fun hc ↦
        Sum.inl_ne_inr (eV₁.symm.injective (hc.trans hd₂_big))⟩)
    u_t ≠ u_mid ∧ u_t ≠ u_rem ∧ u_mid ≠ u_rem ∧
      (∀ {v₁ v₂} (h1 : v₁ ≠ M.vertexOf d₁) (h2 : v₂ ≠ M.vertexOf d₁),
        mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂) ∧
      (∀ {v} (hv : v ≠ M.vertexOf d₁), mapO v hv ≠ u_t ∧ mapO v hv ≠ u_mid ∧ mapO v hv ≠ u_rem) ∧
      (∀ v' : M₂.Vertex, v' ≠ u_t → v' ≠ u_mid → v' ≠ u_rem →
        ∃ (v : M.Vertex) (hv : v ≠ M.vertexOf d₁), mapO v hv = v') ∧
      (∀ {v} (hv : v ≠ M.vertexOf d₁), M₂.vertexDegree (mapO v hv) = M.vertexDegree v) ∧
      (M₂.vertexDegree u_t = s₁ + 1 ∧ M₂.vertexDegree u_mid = s₂ + 1 ∧
        M₂.vertexDegree u_rem = M₁.vertexDegree (M₁.vertexOf d₂) - s₂ + 1) ∧
      (∀ {x : M.D} (hx : M.vertexOf x ≠ M.vertexOf d₁),
        M₂.vertexOf (Sum.inl (Sum.inl x)) = mapO (M.vertexOf x) hx ∧
        M₂.rot (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inl (M.rot x))) ∧
      (∀ {x : M.D}, M.vertexOf x = M.vertexOf d₁ →
        M₂.vertexOf (Sum.inl (Sum.inl x)) = u_t ∨
        M₂.vertexOf (Sum.inl (Sum.inl x)) = u_mid ∨
        M₂.vertexOf (Sum.inl (Sum.inl x)) = u_rem) := by
  intro M₁ eV₁ M₂ eV₂ u_t₁ hne_big u_t u_mid u_rem mapO
  refine ⟨fun h ↦ Sum.inl_ne_inr (eV₂.symm.injective h),
    fun h ↦ Sum.inl_ne_inr (eV₂.symm.injective h),
    fun h ↦ Bool.noConfusion (Sum.inr.inj (eV₂.symm.injective h)),
    fun h1 h2 h ↦ congrArg Subtype.val (Sum.inl.inj (eV₁.symm.injective
      (congrArg Subtype.val (Sum.inl.inj (eV₂.symm.injective h))))),
    fun hv ↦ ⟨fun h ↦ Sum.inl_ne_inr (eV₁.symm.injective
      (congrArg Subtype.val (Sum.inl.inj (eV₂.symm.injective h)))),
      fun h ↦ Sum.inl_ne_inr (eV₂.symm.injective h),
      fun h ↦ Sum.inl_ne_inr (eV₂.symm.injective h)⟩,
    fun v' ht hm hr ↦ ?_, fun hv ↦ ?_, ?_, fun {x} hx ↦ ?_, fun {x} hx ↦ ?_⟩
  · rcases hx2 : eV₂ v' with ⟨v₁, hv₁⟩ | b₂
    · have hv' : v' = eV₂.symm (Sum.inl ⟨v₁, hv₁⟩) := (eV₂.eq_symm_apply).mpr hx2
      rcases hx1 : eV₁ v₁ with ⟨v₀, hv₀⟩ | b₁
      · have hv1 : v₁ = eV₁.symm (Sum.inl ⟨v₀, hv₀⟩) := (eV₁.eq_symm_apply).mpr hx1
        refine ⟨v₀, hv₀, ?_⟩
        rw [hv']; dsimp only [mapO]; congr 1; exact congrArg Sum.inl (Subtype.ext hv1.symm)
      · cases b₁
        · exact absurd ((eV₁.eq_symm_apply).mpr hx1) (hd₂_big ▸ hv₁)
        · exact absurd (hv'.trans (by
            congr 1; exact congrArg Sum.inl (Subtype.ext ((eV₁.eq_symm_apply).mpr hx1)))) ht
    · cases b₂
      · exact absurd ((eV₂.eq_symm_apply).mpr hx2) hr
      · exact absurd ((eV₂.eq_symm_apply).mpr hx2) hm
  · change M₂.vertexDegree (eV₂.symm (Sum.inl _)) = _
    rw [splitVertEquiv_deg_inl M₁ d₂ hs₂_0 hs₂_lt, splitVertEquiv_deg_inl M d₁ hs₁_0 hs₁_lt]
  · refine ⟨?_, splitVertEquiv_deg_inr_true M₁ d₂ hs₂_0 hs₂_lt,
      splitVertEquiv_deg_inr_false M₁ d₂ hs₂_0 hs₂_lt⟩
    change M₂.vertexDegree (eV₂.symm (Sum.inl ⟨u_t₁, _⟩)) = _
    rw [splitVertEquiv_deg_inl M₁ d₂ hs₂_0 hs₂_lt, splitVertEquiv_deg_inr_true M d₁ hs₁_0 hs₁_lt]
  · have hne1 : M₁.vertexOf (splitInl M d₁ s₁ x) ≠ M₁.vertexOf d₂ := fun hc ↦
      Sum.inl_ne_inr (eV₁.symm.injective
        ((splitRG_vertexOf_inl_of_ne M d₁ hs₁_0 hs₁_lt hx).symm.trans (hc.trans hd₂_big)))
    refine ⟨?_, ?_⟩
    · rw [show (Sum.inl (Sum.inl x) : M₂.D) = splitInl M₁ d₂ s₂ (splitInl M d₁ s₁ x) from rfl,
        splitRG_vertexOf_inl_of_ne M₁ d₂ hs₂_0 hs₂_lt hne1]
      dsimp only [mapO]; congr 1; apply congrArg Sum.inl; apply Subtype.ext
      exact splitRG_vertexOf_inl_of_ne M d₁ hs₁_0 hs₁_lt hx
    · rw [show (Sum.inl (Sum.inl x) : M₂.D) = splitInl M₁ d₂ s₂ (splitInl M d₁ s₁ x) from rfl,
        splitRG_rot_inl_of_vertexOf_ne M₁ d₂ s₂ hne1, splitRG_rot_inl_of_vertexOf_ne M d₁ s₁ hx]
      rfl
  · rcases splitRG_vertexOf_inl_cases M d₁ hs₁_0 hs₁_lt hx with ht | hb
    · left
      have hne1 : M₁.vertexOf (splitInl M d₁ s₁ x) ≠ M₁.vertexOf d₂ := ht.symm ▸ hne_big
      rw [show (Sum.inl (Sum.inl x) : M₂.D) = splitInl M₁ d₂ s₂ (splitInl M d₁ s₁ x) from rfl,
        splitRG_vertexOf_inl_of_ne M₁ d₂ hs₂_0 hs₂_lt hne1]
      dsimp only [u_t]; congr 1; exact congrArg Sum.inl (Subtype.ext ht)
    · right; exact splitRG_vertexOf_inl_cases M₁ d₂ hs₂_0 hs₂_lt (hb.trans hd₂_big.symm)

/-- Construct the resulting `HalfDessin` after a two-step labeled vertex split on `H`. -/
@[expose] noncomputable def mkSplit2HalfDessin (H : HalfDessin.{0}) (L : DessinLabel)
    (d₁ : H.G.D) {s₁ : ℕ} (hs₁_0 : 0 < s₁) (hs₁_lt : s₁ < H.G.vertexDegree (H.G.vertexOf d₁))
    (hL : H.label (H.G.vertexOf d₁) = some L)
    (d₂ : (splitRG H.G d₁ s₁).D) {s₂ : ℕ} (hs₂_0 : 0 < s₂)
    (hs₂_lt : s₂ < (splitRG H.G d₁ s₁).vertexDegree ((splitRG H.G d₁ s₁).vertexOf d₂))
    (hd₂_big : (splitRG H.G d₁ s₁).vertexOf d₂ =
      (splitVertEquiv H.G d₁ hs₁_0 hs₁_lt).symm (Sum.inr false))
    (outerFace₂ : (splitRG (splitRG H.G d₁ s₁) d₂ s₂).Face)
    (hrev₂ : ∀ y : (splitRG (splitRG H.G d₁ s₁) d₂ s₂).D,
      (splitRG (splitRG H.G d₁ s₁) d₂ s₂).faceOf y = outerFace₂ →
      (splitRG (splitRG H.G d₁ s₁) d₂ s₂).faceOf
        ((splitRG (splitRG H.G d₁ s₁) d₂ s₂).edgeRev y) ≠ outerFace₂)
    (hsimple₂ : ∀ y₁ y₂ : (splitRG (splitRG H.G d₁ s₁) d₂ s₂).D,
      (splitRG (splitRG H.G d₁ s₁) d₂ s₂).faceOf y₁ = outerFace₂ →
      (splitRG (splitRG H.G d₁ s₁) d₂ s₂).faceOf y₂ = outerFace₂ →
      (splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf y₁ =
        (splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf y₂ → y₁ = y₂)
    (fNew₁ fNew₂ : Bool) (hfNew : (!fNew₂) = fNew₁)
    (hcons₂ : (splitRG (splitRG H.G d₁ s₁) d₂ s₂).IsInnerFaceConsistent {outerFace₂}
      (splitIsFwdFun (splitIsFwdFun H.isFwd d₁ s₁ fNew₁) d₂ s₂ fNew₂))
    (hd2_mid : (splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf (Sum.inl (Sum.inr false)) =
      (splitVertEquiv (splitRG H.G d₁ s₁) d₂ hs₂_0 hs₂_lt).symm (Sum.inr true))
    (hmid_edge : ∀ y : (splitRG (splitRG H.G d₁ s₁) d₂ s₂).D,
      (splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf y =
        (splitVertEquiv (splitRG H.G d₁ s₁) d₂ hs₂_0 hs₂_lt).symm (Sum.inr true) →
      splitEdgeTypeFun (splitEdgeTypeFun H.edgeType d₁ s₁ (L.outEdgeType fNew₁)) d₂ s₂
        (L.outEdgeType fNew₁) y = L.outEdgeType fNew₁)
    (hface_inl : ∀ x : H.G.D,
      (splitRG (splitRG H.G d₁ s₁) d₂ s₂).faceOf (Sum.inl (Sum.inl x)) = outerFace₂ ↔
        H.G.faceOf x = H.outerFace)
    (hface_ex : ∀ y₀ : (splitRG (splitRG H.G d₁ s₁) d₂ s₂).D,
      (splitRG (splitRG H.G d₁ s₁) d₂ s₂).faceOf y₀ ≠ outerFace₂ →
      ∃ x : H.G.D, (splitRG (splitRG H.G d₁ s₁) d₂ s₂).faceOf (Sum.inl (Sum.inl x)) =
        (splitRG (splitRG H.G d₁ s₁) d₂ s₂).faceOf y₀)
    (hmid_alt : ∀ z₀ : H.G.D,
      (splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf (Sum.inl (Sum.inl z₀)) =
        (splitVertEquiv (splitRG H.G d₁ s₁) d₂ hs₂_0 hs₂_lt).symm (Sum.inr true) →
      ∃ y' : (splitRG (splitRG H.G d₁ s₁) d₂ s₂).D,
        (splitRG (splitRG H.G d₁ s₁) d₂ s₂).faceOf y' =
          (splitRG (splitRG H.G d₁ s₁) d₂ s₂).faceOf (Sum.inl (Sum.inl z₀)) ∧
        split2Label H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt
          ((splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf y') ≠ none) :
    HalfDessin.{0} where
  G := splitRG (splitRG H.G d₁ s₁) d₂ s₂
  isPlanar := splitRG_isPlanar (splitRG H.G d₁ s₁)
    (splitRG_isPlanar H.G H.isPlanar d₁ hs₁_0 hs₁_lt) d₂ hs₂_0 hs₂_lt
  outerFace := outerFace₂
  outerFace_edgeRev_ne := hrev₂
  outerFace_simple := hsimple₂
  isFwd := splitIsFwdFun (splitIsFwdFun H.isFwd d₁ s₁ fNew₁) d₂ s₂ fNew₂
  innerFaceConsistent_isFwd := hcons₂
  label := split2Label H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt
  edgeType := splitEdgeTypeFun (splitEdgeTypeFun H.edgeType d₁ s₁ (L.outEdgeType fNew₁)) d₂ s₂
    (L.outEdgeType fNew₁)
  edgeType_edgeRev := splitEdgeTypeFun_edgeRev _
    (splitEdgeTypeFun_edgeRev H.edgeType H.edgeType_edgeRev d₁ s₁ (L.outEdgeType fNew₁))
    d₂ s₂ (L.outEdgeType fNew₁)
  edgeType_label := fun z L' hz ↦ by
    have hne_big : (splitVertEquiv H.G d₁ hs₁_0 hs₁_lt).symm (Sum.inr true) ≠
        (splitRG H.G d₁ s₁).vertexOf d₂ := fun hc ↦
      Bool.noConfusion (Sum.inr.inj ((splitVertEquiv H.G d₁ hs₁_0 hs₁_lt).symm.injective
        (hc.trans hd₂_big)))
    obtain ⟨_, _, _, _, _, _, _, _, hinl_eq, hinl_u⟩ :=
      step2_setup d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt hd₂_big
    have hut := split2Label_inl_inr H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt hne_big
    have humid := split2Label_inr_true H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt
    have hurem := split2Label_inr_false H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt
    rcases z with (x | b₁) | b₂
    · by_cases hxu : H.G.vertexOf x = H.G.vertexOf d₁
      · have hz_eq : split2Label H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt
            ((splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf (Sum.inl (Sum.inl x))) = some L := by
          rcases hinl_u hxu with h | h | h
          · rw [h]; exact hut
          · rw [h, humid] at hz; cases hz
          · rw [h]; exact hurem
        rw [hz_eq] at hz; cases Option.some.inj hz; exact H.edgeType_label x L (hxu.symm ▸ hL)
      · rw [(hinl_eq hxu).1] at hz; dsimp only at hz
        rw [split2Label_inl_inl H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt] at hz
        exact H.edgeType_label x L' hz
    · cases b₁
      · rw [hd2_mid, humid] at hz; cases hz
      · have hne1 : (splitRG H.G d₁ s₁).vertexOf (splitInr H.G d₁ s₁ true) ≠
            (splitRG H.G d₁ s₁).vertexOf d₂ := by
          rw [splitRG_vertexOf_inr H.G d₁ hs₁_0 hs₁_lt true]; exact hne_big
        have hv_ut : (splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf (Sum.inl (Sum.inr true)) =
            (splitVertEquiv (splitRG H.G d₁ s₁) d₂ hs₂_0 hs₂_lt).symm
              (Sum.inl ⟨(splitVertEquiv H.G d₁ hs₁_0 hs₁_lt).symm (Sum.inr true), hne_big⟩) := by
          rw [show (Sum.inl (Sum.inr true) : (splitRG (splitRG H.G d₁ s₁) d₂ s₂).D) =
            splitInl _ d₂ s₂ (splitInr H.G d₁ s₁ true) from rfl,
            splitRG_vertexOf_inl_of_ne _ d₂ hs₂_0 hs₂_lt hne1]
          congr 1; apply congrArg Sum.inl; apply Subtype.ext
          exact splitRG_vertexOf_inr H.G d₁ hs₁_0 hs₁_lt true
        rw [hv_ut, hut] at hz; cases Option.some.inj hz; rfl
    · cases b₂
      · rw [show (Sum.inr false : (splitRG (splitRG H.G d₁ s₁) d₂ s₂).D) =
          splitInr _ d₂ s₂ false from rfl, splitRG_vertexOf_inr _ d₂ hs₂_0 hs₂_lt false,
          hurem] at hz
        cases Option.some.inj hz
        change L.outEdgeType fNew₁ = L.outEdgeType (!fNew₂); rw [hfNew]
      · rw [show (Sum.inr true : (splitRG (splitRG H.G d₁ s₁) d₂ s₂).D) =
          splitInr _ d₂ s₂ true from rfl, splitRG_vertexOf_inr _ d₂ hs₂_0 hs₂_lt true,
          humid] at hz; cases hz
  edgeType_unlabeled := fun z hz_lbl hz_nf ↦ by
    let eV₁ := splitVertEquiv H.G d₁ hs₁_0 hs₁_lt
    let eV₂ := splitVertEquiv (splitRG H.G d₁ s₁) d₂ hs₂_0 hs₂_lt
    have hne_big : eV₁.symm (Sum.inr true) ≠ (splitRG H.G d₁ s₁).vertexOf d₂ := fun hc ↦
      Bool.noConfusion (Sum.inr.inj (eV₁.symm.injective (hc.trans hd₂_big)))
    obtain ⟨_, _, _, _, _, _, _, _, hinl_eq, hinl_u⟩ :=
      step2_setup d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt hd₂_big
    have hut := split2Label_inl_inr H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt hne_big
    have humid := split2Label_inr_true H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt
    have hurem := split2Label_inr_false H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt
    rcases hz_v : eV₂ ((splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf z) with ⟨v₁, hv₁⟩ | b₂
    · rcases hv₁_e : eV₁ v₁ with ⟨v₀, hv₀⟩ | b₁
      · obtain ⟨x, hx_eq⟩ : ∃ x : H.G.D,
            z = splitInl (splitRG H.G d₁ s₁) d₂ s₂ (splitInl H.G d₁ s₁ x) := by
          rcases z with (x | b') | b''
          · exact ⟨x, rfl⟩
          · exfalso; cases b'
            · rw [hd2_mid, eV₂.apply_symm_apply] at hz_v; exact Sum.inr_ne_inl hz_v
            · have hne1 : (splitRG H.G d₁ s₁).vertexOf (splitInr H.G d₁ s₁ true) ≠
                  (splitRG H.G d₁ s₁).vertexOf d₂ := by
                rw [splitRG_vertexOf_inr H.G d₁ hs₁_0 hs₁_lt true]; exact hne_big
              rw [show (Sum.inl (Sum.inr true) : (splitRG (splitRG H.G d₁ s₁) d₂ s₂).D) =
                splitInl _ d₂ s₂ (splitInr H.G d₁ s₁ true) from rfl,
                splitRG_vertexOf_inl_of_ne _ d₂ hs₂_0 hs₂_lt hne1,
                eV₂.apply_symm_apply] at hz_v
              have h3 := congrArg (fun p : {v // v ≠ (splitRG H.G d₁ s₁).vertexOf d₂} ↦ eV₁ p.1)
                (Sum.inl.inj hz_v)
              dsimp only at h3
              have h3' : eV₁ ((splitRG H.G d₁ s₁).vertexOf (splitInr H.G d₁ s₁ true)) =
                  Sum.inr true := by
                rw [splitRG_vertexOf_inr H.G d₁ hs₁_0 hs₁_lt true, eV₁.apply_symm_apply]
              rw [h3', hv₁_e] at h3; exact Sum.inr_ne_inl h3
          · rw [show (Sum.inr b'' : (splitRG (splitRG H.G d₁ s₁) d₂ s₂).D) =
              splitInr _ d₂ s₂ b'' from rfl,
              splitRG_vertexOf_inr _ d₂ hs₂_0 hs₂_lt b'', eV₂.apply_symm_apply] at hz_v
            exact absurd hz_v Sum.inr_ne_inl
        rw [hx_eq] at hz_lbl hz_nf hz_v ⊢
        have hxn : H.G.vertexOf x ≠ H.G.vertexOf d₁ := fun hc ↦ by
          rcases hinl_u hc with h | h | h
          · rw [show (splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf
                (splitInl (splitRG H.G d₁ s₁) d₂ s₂ (splitInl H.G d₁ s₁ x)) =
              (splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf (Sum.inl (Sum.inl x)) from rfl,
              h, hut] at hz_lbl
            cases hz_lbl
          · rw [show (splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf
                (splitInl (splitRG H.G d₁ s₁) d₂ s₂ (splitInl H.G d₁ s₁ x)) =
              (splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf (Sum.inl (Sum.inl x)) from rfl,
              h, eV₂.apply_symm_apply] at hz_v
            exact Sum.inr_ne_inl hz_v
          · rw [show (splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf
                (splitInl (splitRG H.G d₁ s₁) d₂ s₂ (splitInl H.G d₁ s₁ x)) =
              (splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf (Sum.inl (Sum.inl x)) from rfl,
              h, hurem] at hz_lbl
            cases hz_lbl
        obtain ⟨hv_eq, hr_eq⟩ := hinl_eq hxn
        change split2Label H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt
            ((splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf (Sum.inl (Sum.inl x))) = none at hz_lbl
        rw [hv_eq] at hz_lbl; dsimp only at hz_lbl
        rw [split2Label_inl_inl H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt] at hz_lbl
        change splitEdgeTypeFun (splitEdgeTypeFun H.edgeType d₁ s₁ (L.outEdgeType fNew₁)) d₂ s₂
            (L.outEdgeType fNew₁)
            ((splitRG (splitRG H.G d₁ s₁) d₂ s₂).rot (Sum.inl (Sum.inl x))) =
          splitEdgeTypeFun (splitEdgeTypeFun H.edgeType d₁ s₁ (L.outEdgeType fNew₁)) d₂ s₂
            (L.outEdgeType fNew₁) (Sum.inl (Sum.inl x))
        rw [hr_eq]
        exact H.edgeType_unlabeled x hz_lbl (fun hf ↦ hz_nf ((hface_inl x).mpr hf))
      · exfalso
        have hz' := (eV₂.eq_symm_apply).mpr hz_v
        have hv1' : v₁ = eV₁.symm (Sum.inr b₁) := (eV₁.eq_symm_apply).mpr hv₁_e
        cases b₁
        · exact absurd hv1' (hd₂_big ▸ hv₁)
        · rw [hz'] at hz_lbl
          have heq : eV₂.symm (Sum.inl ⟨v₁, hv₁⟩) =
              eV₂.symm (Sum.inl ⟨eV₁.symm (Sum.inr true), hne_big⟩) := by
            congr 1; exact congrArg Sum.inl (Subtype.ext hv1')
          rw [heq, hut] at hz_lbl; cases hz_lbl
    · cases b₂
      · exfalso; rw [(eV₂.eq_symm_apply).mpr hz_v, hurem] at hz_lbl; cases hz_lbl
      · have hzm := (eV₂.eq_symm_apply).mpr hz_v
        exact (hmid_edge _ (((splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf_rot z).trans hzm)).trans
          (hmid_edge z hzm).symm
  inner_face_has_labeled := fun f hf ↦ by
    have hne_big : (splitVertEquiv H.G d₁ hs₁_0 hs₁_lt).symm (Sum.inr true) ≠
        (splitRG H.G d₁ s₁).vertexOf d₂ := fun hc ↦
      Bool.noConfusion (Sum.inr.inj ((splitVertEquiv H.G d₁ hs₁_0 hs₁_lt).symm.injective
        (hc.trans hd₂_big)))
    obtain ⟨_, _, _, _, _, _, _, _, hinl_eq, hinl_u⟩ :=
      step2_setup d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt hd₂_big
    have hut := split2Label_inl_inr H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt hne_big
    have hurem := split2Label_inr_false H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt
    obtain ⟨y₀, rfl⟩ := (splitRG (splitRG H.G d₁ s₁) d₂ s₂).faceOf_surjective f
    obtain ⟨x, hy_eq⟩ := hface_ex y₀ hf
    have hfx : H.G.faceOf x ≠ H.outerFace := fun hc ↦
      hf (hy_eq.symm.trans ((hface_inl x).mpr hc))
    obtain ⟨z₀, hz₀f, hz₀l⟩ := H.inner_face_has_labeled (H.G.faceOf x) hfx
    have hz_face : (splitRG (splitRG H.G d₁ s₁) d₂ s₂).faceOf (Sum.inl (Sum.inl z₀)) =
        (splitRG (splitRG H.G d₁ s₁) d₂ s₂).faceOf y₀ :=
      ((splitRG_faceOf_inl_eq_iff (splitRG H.G d₁ s₁) d₂ hs₂_0 hs₂_lt _ _).mpr
        ((splitRG_faceOf_inl_eq_iff H.G d₁ hs₁_0 hs₁_lt _ _).mpr hz₀f)).trans hy_eq
    by_cases hzm : (splitRG (splitRG H.G d₁ s₁) d₂ s₂).vertexOf (Sum.inl (Sum.inl z₀)) =
        (splitVertEquiv (splitRG H.G d₁ s₁) d₂ hs₂_0 hs₂_lt).symm (Sum.inr true)
    · obtain ⟨y', hy'f, hy'l⟩ := hmid_alt z₀ hzm
      exact ⟨y', hy'f.trans hz_face, hy'l⟩
    · refine ⟨Sum.inl (Sum.inl z₀), hz_face, ?_⟩
      by_cases hzu : H.G.vertexOf z₀ = H.G.vertexOf d₁
      · rcases hinl_u hzu with h | h | h
        · rw [h, hut]; simp
        · exact absurd h hzm
        · rw [h, hurem]; simp
      · rw [(hinl_eq hzu).1]; dsimp only
        rw [split2Label_inl_inl H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt]; exact hz₀l

@[simp] theorem mkSplit2HalfDessin_G (H : HalfDessin.{0}) (L : DessinLabel)
    (d₁ : H.G.D) {s₁ : ℕ} (hs₁_0 : 0 < s₁) (hs₁_lt : s₁ < H.G.vertexDegree (H.G.vertexOf d₁))
    (hL : H.label (H.G.vertexOf d₁) = some L) (d₂ : (splitRG H.G d₁ s₁).D) {s₂ : ℕ}
    (hs₂_0 : 0 < s₂)
    (hs₂_lt : s₂ < (splitRG H.G d₁ s₁).vertexDegree ((splitRG H.G d₁ s₁).vertexOf d₂))
    (hd₂_big outerFace₂ hrev₂ hsimple₂ fNew₁ fNew₂ hfNew hcons₂ hd2_mid hmid_edge hface_inl
      hface_ex hmid_alt) :
    (mkSplit2HalfDessin H L d₁ hs₁_0 hs₁_lt hL d₂ hs₂_0 hs₂_lt hd₂_big outerFace₂ hrev₂ hsimple₂
      fNew₁ fNew₂ hfNew hcons₂ hd2_mid hmid_edge hface_inl hface_ex hmid_alt).G =
      splitRG (splitRG H.G d₁ s₁) d₂ s₂ := rfl

@[simp] theorem mkSplit2HalfDessin_outerFace (H : HalfDessin.{0}) (L : DessinLabel)
    (d₁ : H.G.D) {s₁ : ℕ} (hs₁_0 : 0 < s₁) (hs₁_lt : s₁ < H.G.vertexDegree (H.G.vertexOf d₁))
    (hL : H.label (H.G.vertexOf d₁) = some L) (d₂ : (splitRG H.G d₁ s₁).D) {s₂ : ℕ}
    (hs₂_0 : 0 < s₂)
    (hs₂_lt : s₂ < (splitRG H.G d₁ s₁).vertexDegree ((splitRG H.G d₁ s₁).vertexOf d₂))
    (hd₂_big outerFace₂ hrev₂ hsimple₂ fNew₁ fNew₂ hfNew hcons₂ hd2_mid hmid_edge hface_inl
      hface_ex hmid_alt) :
    (mkSplit2HalfDessin H L d₁ hs₁_0 hs₁_lt hL d₂ hs₂_0 hs₂_lt hd₂_big outerFace₂ hrev₂ hsimple₂
      fNew₁ fNew₂ hfNew hcons₂ hd2_mid hmid_edge hface_inl hface_ex hmid_alt).outerFace =
      outerFace₂ := rfl

@[simp] theorem mkSplit2HalfDessin_label (H : HalfDessin.{0}) (L : DessinLabel)
    (d₁ : H.G.D) {s₁ : ℕ} (hs₁_0 : 0 < s₁) (hs₁_lt : s₁ < H.G.vertexDegree (H.G.vertexOf d₁))
    (hL : H.label (H.G.vertexOf d₁) = some L) (d₂ : (splitRG H.G d₁ s₁).D) {s₂ : ℕ}
    (hs₂_0 : 0 < s₂)
    (hs₂_lt : s₂ < (splitRG H.G d₁ s₁).vertexDegree ((splitRG H.G d₁ s₁).vertexOf d₂))
    (hd₂_big outerFace₂ hrev₂ hsimple₂ fNew₁ fNew₂ hfNew hcons₂ hd2_mid hmid_edge hface_inl
      hface_ex hmid_alt) :
    (mkSplit2HalfDessin H L d₁ hs₁_0 hs₁_lt hL d₂ hs₂_0 hs₂_lt hd₂_big outerFace₂ hrev₂ hsimple₂
      fNew₁ fNew₂ hfNew hcons₂ hd2_mid hmid_edge hface_inl hface_ex hmid_alt).label =
      split2Label H L d₁ hs₁_0 hs₁_lt d₂ hs₂_0 hs₂_lt := rfl

/-- Replace a split boundary vertex `v₀` in a list by `[a, b]` while mapping other elements. -/
def replacePairList {α β : Type*} [DecidableEq α] (v₀ : α) (a b : β)
    (f : α → β) (l : List α) : List β :=
  l.flatMap fun x ↦ if x = v₀ then [a, b] else [f x]

theorem mem_replacePairList_iff {α β : Type*} [DecidableEq α] (v₀ : α) (a b : β)
    (f : α → β) (l : List α) (y : β) :
    y ∈ replacePairList v₀ a b f l ↔
      (v₀ ∈ l ∧ (y = a ∨ y = b)) ∨ ∃ x ∈ l, x ≠ v₀ ∧ f x = y := by
  dsimp only [replacePairList]; rw [List.mem_flatMap]; constructor
  · rintro ⟨x, hx, hy⟩
    by_cases hxv : x = v₀
    · subst hxv; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hy
      exact Or.inl ⟨hx, hy⟩
    · simp only [hxv, ↓reduceIte, List.mem_singleton] at hy; exact Or.inr ⟨x, hx, hxv, hy.symm⟩
  · rintro (⟨hv, rfl | rfl⟩ | ⟨x, hx, hxv, rfl⟩)
    · exact ⟨v₀, hv, by simp⟩
    · exact ⟨v₀, hv, by simp⟩
    · exact ⟨x, hx, by simp [hxv]⟩

theorem replacePairList_nodup {α β : Type*} [DecidableEq α] {v₀ : α} {a b : β}
    {f : α → β} {l : List α} (hl : l.Nodup) (hab : a ≠ b)
    (hne : ∀ x ∈ l, x ≠ v₀ → f x ≠ a ∧ f x ≠ b)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, x ≠ v₀ → y ≠ v₀ → f x = f y → x = y) :
    (replacePairList v₀ a b f l).Nodup := by
  induction l with
  | nil => simp [replacePairList]
  | cons x xs ih =>
    rcases List.nodup_cons.mp hl with ⟨hx_nmem, hxs⟩
    have ih' := ih hxs (fun z hz ↦ hne z (List.mem_cons_of_mem x hz))
      (fun u hu w hw ↦ hinj u (List.mem_cons_of_mem x hu) w (List.mem_cons_of_mem x hw))
    dsimp only [replacePairList] at ih' ⊢; rw [List.flatMap_cons]
    by_cases hxv : x = v₀
    · subst hxv; simp only [↓reduceIte, List.cons_append, List.nil_append, List.nodup_cons]
      refine ⟨?_, ?_, ih'⟩ <;> intro hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hab rfl
        · rw [show xs.flatMap _ = replacePairList x a b f xs from rfl,
            mem_replacePairList_iff] at hm
          rcases hm with ⟨hx_in, _⟩ | ⟨z, hz, hzx, hfz⟩
          · exact hx_nmem hx_in
          · exact (hne z (List.mem_cons_of_mem x hz) hzx).1 hfz
      · rw [show xs.flatMap _ = replacePairList x a b f xs from rfl,
          mem_replacePairList_iff] at hm
        rcases hm with ⟨hx_in, _⟩ | ⟨z, hz, hzx, hfz⟩
        · exact hx_nmem hx_in
        · exact (hne z (List.mem_cons_of_mem x hz) hzx).2 hfz
    · simp only [hxv, ↓reduceIte, List.singleton_append, List.nodup_cons]
      refine ⟨fun hm ↦ ?_, ih'⟩
      rw [show xs.flatMap _ = replacePairList v₀ a b f xs from rfl, mem_replacePairList_iff] at hm
      rcases hm with ⟨_, hfx | hfx⟩ | ⟨z, hz, hzv, hfz⟩
      · exact (hne x List.mem_cons_self hxv).1 hfx
      · exact (hne x List.mem_cons_self hxv).2 hfx
      · have hxz := hinj z (List.mem_cons_of_mem x hz) x List.mem_cons_self hzv hxv hfz
        subst hxz; exact hx_nmem hz

theorem replacePairList_isChain {α β : Type*} [DecidableEq α]
    {R₁ : α → α → Prop} {R₂ : β → β → Prop} {v₀ : α} {a b : β} {f : α → β} {l : List α}
    (hl : l.Nodup) (hc : l.IsChain R₁) (hab : R₂ a b)
    (hL : ∀ u, u ≠ v₀ → R₁ u v₀ → R₂ (f u) a)
    (hR : ∀ z, z ≠ v₀ → R₁ v₀ z → R₂ b (f z))
    (hO : ∀ u z, u ≠ v₀ → z ≠ v₀ → R₁ u z → R₂ (f u) (f z)) :
    (replacePairList v₀ a b f l).IsChain R₂ := by
  induction l with
  | nil => simp [replacePairList]
  | cons x xs ih =>
    cases xs with
    | nil => by_cases hxv : x = v₀ <;> simp [replacePairList, hxv, hab]
    | cons y ys =>
      rcases List.nodup_cons.mp hl with ⟨hx_nmem, hxs⟩
      rcases hc with _ | _ | ⟨hxy, hrest⟩
      have hxy_ne : x ≠ y := fun h ↦ hx_nmem (h ▸ List.mem_cons_self)
      have ih' := ih hxs hrest
      dsimp only [replacePairList] at ih' ⊢
      by_cases hxv : x = v₀
      · subst hxv; have hyv : y ≠ x := hxy_ne.symm
        rw [List.flatMap_cons]; simp only [↓reduceIte, List.cons_append, List.nil_append]
        refine .cons_cons hab ?_
        rw [List.flatMap_cons, ite_eq_right_iff.mpr (fun hc ↦ (hyv hc).elim),
          List.singleton_append]
        exact .cons_cons (hR y hyv hxy) (by simpa [replacePairList, hyv] using ih')
      · rw [List.flatMap_cons, ite_eq_right_iff.mpr (fun hc ↦ (hxv hc).elim),
          List.singleton_append]
        by_cases hyv : y = v₀
        · subst hyv; rw [List.flatMap_cons]
          simp only [↓reduceIte, List.cons_append, List.nil_append]
          exact .cons_cons (hL x hxv hxy) (by simpa [replacePairList] using ih')
        · rw [List.flatMap_cons, ite_eq_right_iff.mpr (fun hc ↦ (hyv hc).elim),
            List.singleton_append]
          exact .cons_cons (hO x y hxv hyv hxy) (by simpa [replacePairList, hyv] using ih')

theorem sum_newVerts_bij_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (u₀ : V₁) (newVerts : Finset V₂) (mapO : (v : V₁) → v ≠ u₀ → V₂)
    (hinj : ∀ {v₁ v₂} (h1 : v₁ ≠ u₀) (h2 : v₂ ≠ u₀), mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂)
    (hnot : ∀ {v} (hv : v ≠ u₀), mapO v hv ∉ newVerts)
    (hsurj : ∀ v' ∉ newVerts, ∃ (v : V₁) (hv : v ≠ u₀), mapO v hv = v')
    (f₁ : V₁ → ℕ) (f₂ : V₂ → ℕ) (heq : ∀ {v} (hv : v ≠ u₀), f₂ (mapO v hv) = f₁ v) :
    (∑ v' : V₂, f₂ v') = (∑ v' ∈ newVerts, f₂ v') + ((∑ v : V₁, f₁ v) - f₁ u₀) := by
  classical
  have h1 : (∑ v' ∈ newVertsᶜ, f₂ v') = ∑ v ∈ univ.erase u₀, f₁ v :=
    (sum_bij (fun v hv ↦ mapO v (mem_erase.mp hv).1)
      (fun v hv ↦ mem_compl.mpr (hnot (mem_erase.mp hv).1))
      (fun _ h1 _ h2 h ↦ hinj (mem_erase.mp h1).1 (mem_erase.mp h2).1 h)
      (fun v' hv' ↦ by
        obtain ⟨v, hv, rfl⟩ := hsurj v' (mem_compl.mp hv')
        exact ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩, rfl⟩)
      fun v hv ↦ (heq (mem_erase.mp hv).1).symm).symm
  have h2 : (∑ v : V₁, f₁ v) = f₁ u₀ + ∑ v ∈ univ.erase u₀, f₁ v :=
    (add_sum_erase univ f₁ (mem_univ u₀)).symm
  rw [← sum_add_sum_compl newVerts f₂, h1, h2]; omega

/-- Transported exceptional vertex finset across a vertex split at `u₀`. -/
noncomputable def splitExcB {m : ℕ} (S : ValidState m) (u₀ : S.H.G.Vertex)
    (H' : HalfDessin.{0}) (mapO : (v : S.H.G.Vertex) → v ≠ u₀ → H'.G.Vertex) :
    Finset H'.G.Vertex :=
  @Finset.filter H'.G.Vertex
    (fun v' ↦ ∃ (v : S.H.G.Vertex) (hv : v ≠ u₀), v ∈ S.excB ∧ v' = mapO v hv)
    (Classical.decPred _) Finset.univ

theorem mem_splitExcB_mapO {m : ℕ} (S : ValidState m) {u₀ : S.H.G.Vertex}
    (H' : HalfDessin.{0}) (mapO : (v : S.H.G.Vertex) → v ≠ u₀ → H'.G.Vertex)
    (hinj : ∀ {v₁ v₂} (h1 : v₁ ≠ u₀) (h2 : v₂ ≠ u₀), mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂)
    {v : S.H.G.Vertex} (hv : v ≠ u₀) :
    mapO v hv ∈ splitExcB S u₀ H' mapO ↔ v ∈ S.excB := by
  dsimp only [splitExcB]; rw [@mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨_, w, hw, hwE, heq⟩ ↦ (hinj hv hw heq) ▸ hwE,
    fun hvE ↦ ⟨mem_univ _, v, hv, hvE, rfl⟩⟩

theorem not_mem_splitExcB_of_not {m : ℕ} (S : ValidState m) {u₀ : S.H.G.Vertex}
    (H' : HalfDessin.{0}) (newVerts : Finset H'.G.Vertex)
    (mapO : (v : S.H.G.Vertex) → v ≠ u₀ → H'.G.Vertex)
    (hnot : ∀ {v} (hv : v ≠ u₀), mapO v hv ∉ newVerts) {v' : H'.G.Vertex} (hv' : v' ∈ newVerts) :
    v' ∉ splitExcB S u₀ H' mapO := fun hc ↦ by
  dsimp only [splitExcB] at hc
  rcases ((@mem_filter _ _ (Classical.decPred _) _ _).mp hc).2 with ⟨v, hv, _, rfl⟩
  exact hnot hv hv'

/-- Construct a transported `ValidState` after splitting `u₀` into `newVerts`. -/
@[expose] noncomputable def mkSplitValidState {m : ℕ} (S : ValidState m) (u₀ : S.H.G.Vertex)
    (H' : HalfDessin.{0}) (JB' : BoundaryInterval H') (newVerts : Finset H'.G.Vertex)
    (mapO : (v : S.H.G.Vertex) → v ≠ u₀ → H'.G.Vertex)
    (hinj : ∀ {v₁ v₂} (h1 : v₁ ≠ u₀) (h2 : v₂ ≠ u₀), mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂)
    (hsurj : ∀ v' ∉ newVerts, ∃ (v : S.H.G.Vertex) (hv : v ≠ u₀), mapO v hv = v')
    (hdeg : ∀ {v} (hv : v ≠ u₀), H'.G.vertexDegree (mapO v hv) = S.H.G.vertexDegree v)
    (hlbl : ∀ {v} (hv : v ≠ u₀), H'.label (mapO v hv) = S.H.label v)
    (hbdry : ∀ {v} (hv : v ≠ u₀),
      IsBoundaryVertex H'.G H'.outerFace (mapO v hv) ↔ IsBoundaryVertex S.H.G S.H.outerFace v)
    (hJB_rev : ∀ {v} (hv : v ≠ u₀), mapO v hv ∈ JB'.verts → v ∈ S.JB.verts)
    (hnew_bdry : ∀ v' ∈ newVerts, IsBoundaryVertex H'.G H'.outerFace v' → H'.IsSpecial v' →
      m ∣ H'.G.vertexDegree v' - 1)
    (hnew_int : ∀ v' ∈ newVerts, ¬ IsBoundaryVertex H'.G H'.outerFace v' → H'.IsSpecial v' →
      2 * m ∣ H'.G.vertexDegree v') :
    ValidState m where
  H := H'; JB := JB'; excB := splitExcB S u₀ H' mapO; hm := S.hm
  hexc := fun v' hv' ↦ by
    dsimp only [splitExcB] at hv'
    rcases ((@mem_filter _ _ (Classical.decPred _) _ _).mp hv').2 with ⟨v, hv, hvE, rfl⟩
    rcases S.hexc v hvE with ⟨hvS, hbv, hvnJ⟩
    refine ⟨?_, (hbdry hv).mpr hbv, fun hmJ ↦ hvnJ (hJB_rev hv hmJ)⟩
    rw [HalfDessin.IsSpecial_def, hlbl hv]; rwa [HalfDessin.IsSpecial_def] at hvS
  hdvd_bdry := fun v' hbv' hvS' hvnE' ↦ by
    classical
    by_cases hmem : v' ∈ newVerts
    · exact hnew_bdry v' hmem hbv' hvS'
    · obtain ⟨v, hv, rfl⟩ := hsurj v' hmem
      rw [hdeg hv]
      have hvS : S.H.IsSpecial v := by
        rw [HalfDessin.IsSpecial_def] at hvS' ⊢; rwa [hlbl hv] at hvS'
      exact S.hdvd_bdry v ((hbdry hv).mp hbv') hvS
        (fun hc ↦ hvnE' ((mem_splitExcB_mapO S H' mapO hinj hv).mpr hc))
  hdvd_int := fun v' hnb' hvS' ↦ by
    classical
    by_cases hmem : v' ∈ newVerts
    · exact hnew_int v' hmem hnb' hvS'
    · obtain ⟨v, hv, rfl⟩ := hsurj v' hmem
      rw [hdeg hv]
      have hvS : S.H.IsSpecial v := by
        rw [HalfDessin.IsSpecial_def] at hvS' ⊢; rwa [hlbl hv] at hvS'
      exact S.hdvd_int v (fun hbv ↦ hnb' ((hbdry hv).mpr hbv)) hvS

@[simp] theorem mkSplitValidState_H {m} {S : ValidState m} {u₀ H' JB' newVerts mapO hinj hsurj
    hdeg hlbl hbdry hJB_rev hnew_bdry hnew_int} :
    (mkSplitValidState S u₀ H' JB' newVerts mapO hinj hsurj hdeg hlbl hbdry hJB_rev
      hnew_bdry hnew_int).H = H' := rfl

@[simp] theorem mkSplitValidState_JB {m} {S : ValidState m} {u₀ H' JB' newVerts mapO hinj hsurj
    hdeg hlbl hbdry hJB_rev hnew_bdry hnew_int} :
    (mkSplitValidState S u₀ H' JB' newVerts mapO hinj hsurj hdeg hlbl hbdry hJB_rev
      hnew_bdry hnew_int).JB = JB' := rfl

@[simp] theorem mkSplitValidState_excB {m} {S : ValidState m} {u₀ H' JB' newVerts mapO hinj hsurj
    hdeg hlbl hbdry hJB_rev hnew_bdry hnew_int} :
    (mkSplitValidState S u₀ H' JB' newVerts mapO hinj hsurj hdeg hlbl hbdry hJB_rev
      hnew_bdry hnew_int).excB = splitExcB S u₀ H' mapO := rfl

theorem mkSplitValidState_halfWeightedCount_eq {m : ℕ} (S : ValidState m) (u₀ : S.H.G.Vertex)
    (H' : HalfDessin.{0}) (newVerts : Finset H'.G.Vertex)
    (mapO : (v : S.H.G.Vertex) → v ≠ u₀ → H'.G.Vertex)
    (hinj : ∀ {v₁ v₂} (h1 : v₁ ≠ u₀) (h2 : v₂ ≠ u₀), mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂)
    (hnot : ∀ {v} (hv : v ≠ u₀), mapO v hv ∉ newVerts)
    (hsurj : ∀ v' ∉ newVerts, ∃ (v : S.H.G.Vertex) (hv : v ≠ u₀), mapO v hv = v')
    (hdeg : ∀ {v} (hv : v ≠ u₀), H'.G.vertexDegree (mapO v hv) = S.H.G.vertexDegree v)
    (hlbl : ∀ {v} (hv : v ≠ u₀), H'.label (mapO v hv) = S.H.label v)
    (hbdry : ∀ {v} (hv : v ≠ u₀),
      IsBoundaryVertex H'.G H'.outerFace (mapO v hv) ↔ IsBoundaryVertex S.H.G S.H.outerFace v)
    (L' : DessinLabel)
    (hnew_w : (∑ v' ∈ newVerts, halfVertexWeight H' (splitExcB S u₀ H' mapO) m L' v') =
      halfVertexWeight S.H S.excB m L' u₀) :
    halfWeightedCount H' (splitExcB S u₀ H' mapO) m L' = halfWeightedCount S.H S.excB m L' := by
  let excB' := splitExcB S u₀ H' mapO
  have hexc_iff {v : S.H.G.Vertex} (hv : v ≠ u₀) : mapO v hv ∈ excB' ↔ v ∈ S.excB :=
    mem_splitExcB_mapO S H' mapO hinj hv
  rw [halfWeightedCount_eq_sum_halfVertexWeight, halfWeightedCount_eq_sum_halfVertexWeight]
  have hsum := sum_newVerts_bij_eq u₀ newVerts mapO hinj hnot hsurj
    (halfVertexWeight S.H S.excB m L') (halfVertexWeight H' excB' m L') fun {v} hv ↦ by
      by_cases hLv : S.H.label v = some L'
      · by_cases hbv : IsBoundaryVertex S.H.G S.H.outerFace v
        · by_cases he : v ∈ S.excB
          · rw [halfVertexWeight_bdry_mem H' excB' m L' ((hlbl hv).trans hLv)
              ((hbdry hv).mpr hbv) ((hexc_iff hv).mpr he),
              halfVertexWeight_bdry_mem S.H S.excB m L' hLv hbv he]
          · rw [halfVertexWeight_bdry_notMem H' excB' m L' ((hlbl hv).trans hLv)
              ((hbdry hv).mpr hbv) (fun hc ↦ he ((hexc_iff hv).mp hc)),
              halfVertexWeight_bdry_notMem S.H S.excB m L' hLv hbv he, hdeg hv]
        · rw [halfVertexWeight_int H' excB' m L' ((hlbl hv).trans hLv)
            (fun hc ↦ hbv ((hbdry hv).mp hc)),
            halfVertexWeight_int S.H S.excB m L' hLv hbv, hdeg hv]
      · rw [halfVertexWeight_of_ne H' excB' m L' (fun hc ↦ hLv ((hlbl hv).symm.trans hc)),
          halfVertexWeight_of_ne S.H S.excB m L' hLv]
  have hle : halfVertexWeight S.H S.excB m L' u₀ ≤
      ∑ v : S.H.G.Vertex, halfVertexWeight S.H S.excB m L' v :=
    single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ u₀)
  rw [hsum, hnew_w]; omega

theorem mkSplitValidState_bdry_int_inv {m : ℕ} (S S' : ValidState m) (u₀ : S.H.G.Vertex)
    (H' : HalfDessin.{0}) (hSH : S'.H = H') (newVerts : Finset H'.G.Vertex)
    (mapO : (v : S.H.G.Vertex) → v ≠ u₀ → H'.G.Vertex)
    (hinj : ∀ {v₁ v₂} (h1 : v₁ ≠ u₀) (h2 : v₂ ≠ u₀), mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂)
    (hsurj : ∀ v' ∉ newVerts, ∃ (v : S.H.G.Vertex) (hv : v ≠ u₀), mapO v hv = v')
    (hdeg : ∀ {v} (hv : v ≠ u₀), H'.G.vertexDegree (mapO v hv) = S.H.G.vertexDegree v)
    (hlbl : ∀ {v} (hv : v ≠ u₀), H'.label (mapO v hv) = S.H.label v)
    (hbdry : ∀ {v} (hv : v ≠ u₀),
      IsBoundaryVertex H'.G H'.outerFace (mapO v hv) ↔ IsBoundaryVertex S.H.G S.H.outerFace v)
    (hu₀_bdry : IsBoundaryVertex S.H.G S.H.outerFace u₀)
    (hnew_bdry : ∀ v' ∈ newVerts, IsBoundaryVertex H'.G H'.outerFace v') :
    (IsIntNormalized S → IsIntNormalized S') ∧ intCount S' = intCount S := by
  classical
  subst hSH
  refine ⟨fun hint ↦ ?_, ?_⟩
  · rw [IsIntNormalized_def] at hint ⊢
    intro v' hnb'
    by_cases hmem : v' ∈ newVerts
    · exact absurd (hnew_bdry v' hmem) hnb'
    · obtain ⟨v, hv, rfl⟩ := hsurj v' hmem
      have hv_norm := hint v (fun hbv ↦ hnb' ((hbdry hv).mpr hbv))
      rw [hlbl hv, hdeg hv]
      refine ⟨hv_norm.1, hv_norm.2.1, fun hS' ↦ hv_norm.2.2 ?_⟩
      rw [HalfDessin.IsSpecial_def] at hS' ⊢; rwa [hlbl hv] at hS'
  · rw [intCount_eq, intCount_eq]
    refine (card_bij
      (fun v hv ↦ mapO v (fun hc ↦ ((mem_filter.mp hv).2 :
        ¬ IsBoundaryVertex S.H.G S.H.outerFace v) (hc ▸ hu₀_bdry)))
      (fun v hv ↦ mem_filter.mpr ⟨mem_univ _, fun hc ↦
        ((mem_filter.mp hv).2 : ¬ IsBoundaryVertex S.H.G S.H.outerFace v) ((hbdry _).mp hc)⟩)
      (fun _ _ _ _ h ↦ hinj _ _ h)
      fun v' hv' ↦ by
        have hnb' : ¬ IsBoundaryVertex S'.H.G S'.H.outerFace v' := (mem_filter.mp hv').2
        obtain ⟨v, hv, rfl⟩ := hsurj v' (fun h ↦ hnb' (hnew_bdry v' h))
        exact ⟨v, mem_filter.mpr ⟨mem_univ _, fun hc ↦ hnb' ((hbdry hv).mpr hc)⟩, rfl⟩).symm

end Papers.arxiv_2409_01651
