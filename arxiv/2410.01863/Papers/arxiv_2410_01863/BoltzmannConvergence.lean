module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Abbes, "Convergence of distributions
   on paths", arXiv:2410.01863, https://arxiv.org/abs/2410.01863, DOI:
   https://doi.org/10.1007/978-3-031-43587-4_1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01863.ResidualComputation
public import Papers.arxiv_2410_01863.CocycleMeasures

/-!
# Spanned Umbrella Digraph and Convergence of Boltzmann Distributions

Formalizes Definition 5.1 (`def:7`), Theorem 5.2 (`thr:7`, eq. (25)), and Remark 5.3 (`rem:2`)
from `2024-FCT-arxiv.tex`: properties of the spanned umbrella
sub-digraph `U(x)`, positivity and eigenvector properties of `boltzmannLimitVec = Θ *ᵥ 1`,
weak convergence of Boltzmann distributions `boltzmannMeasure x₀ s` as `s → γ(x₀)⁻¹⁻`, and
emptiness of `InfPathFrom W x₀` when `γ(x₀) = 0`.

## Main declarations

* Definition 5.1 (`def:7`):
  `WeightedDigraph.mem_spannedUmbrellaVertices_iff`,
  `WeightedDigraph.mem_spannedUmbrellaVertices_of_forall_hasAccess`,
  `WeightedDigraph.self_mem_spannedUmbrellaVertices`,
  `WeightedDigraph.spannedUmbrella_spectralRadius`,
  `WeightedDigraph.spannedUmbrella_isUmbrella`.
* Boltzmann limit cocycle and Theorem 5.2 (`thr:7`, eq. (25)):
  `WeightedDigraph.spannedUmbrellaToInfPath`,
  `WeightedDigraph.boltzmannLimitVec`,
  `WeightedDigraph.boltzmannLimitVec_pos_iff`,
  `WeightedDigraph.boltzmannLimitCocycle`,
  `WeightedDigraph.boltzmannLimitCocycleMeasure`,
  `WeightedDigraph.tendsto_boltzmannMeasure_upCylinder`,
  `WeightedDigraph.tendsto_boltzmannMeasure_of_accessible`.
* Remark 5.3 (`rem:2`):
  `WeightedDigraph.isEmpty_infPathFrom_of_gamma_eq_zero`,
  `WeightedDigraph.tendsto_boltzmannMeasure_of_gamma_pos`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2410_01863

namespace WeightedDigraph

/-! ### 1. Definition 5.1 (`def:7`): Properties of the spanned umbrella digraph `U(x)` -/

section SpannedUmbrella

variable {V : Type*}

private theorem isFinalSet_accessibleVertices (W : WeightedDigraph V) (x : V) :
    W.IsFinalSet (W.accessibleVertices x) :=
  (W.isFinalSet_def _).mpr fun _ hy _ hyz ↦
    (W.mem_accessibleVertices_iff x _).mpr (((W.mem_accessibleVertices_iff x _).mp hy).trans hyz)

private theorem isInitialSet_dominantAccessVertices [Fintype V] (W : WeightedDigraph V) :
    W.IsInitialSet W.dominantAccessVertices := by
  rw [W.isInitialSet_def]
  intro y hy z hzy
  rw [W.mem_dominantAccessVertices_iff] at hy ⊢
  obtain ⟨L, hL, B₁, hB₁, a, ha, hya⟩ := hy
  exact ⟨L, hL, B₁, hB₁, a, ha, hzy.trans hya⟩

private theorem hasAccess_subdigraph_of_isInitialSet {W : WeightedDigraph V} {S : Set V}
    (hS : W.IsInitialSet S) {x y : S} :
    (W.subdigraph S).HasAccess x y ↔ W.HasAccess x.1 y.1 := by
  have hS' := (W.isInitialSet_def S).mp hS
  constructor
  · intro h
    rw [hasAccess_def] at h ⊢
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      exact Relation.ReflTransGen.tail ih ((W.edge_iff b.1 c.1).mpr
        (by simpa [subdigraph_weight] using ((W.subdigraph S).edge_iff b c).mp hbc))
  · intro h
    rw [hasAccess_def] at h ⊢
    suffices ∀ a b : V, Relation.ReflTransGen W.Edge a b → ∀ (ha : a ∈ S) (hb : b ∈ S),
        Relation.ReflTransGen (W.subdigraph S).Edge ⟨a, ha⟩ ⟨b, hb⟩ from
      this x.1 y.1 h x.2 y.2
    intro a b hab
    induction hab with
    | refl => intro _ _; exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      intro ha hc
      have hb : b ∈ S := hS' c hc b (W.hasAccess_of_edge hbc)
      exact Relation.ReflTransGen.tail (ih ha hb)
        (((W.subdigraph S).edge_iff _ _).mpr
          (by simpa [subdigraph_weight] using (W.edge_iff b c).mp hbc))

private theorem hasAccess_equiv_of_weight_eq' {V₁ V₂ : Type*} {W₁ : WeightedDigraph V₁}
    {W₂ : WeightedDigraph V₂} (e : V₁ ≃ V₂)
    (he : ∀ a b : V₁, W₁.weight a b = W₂.weight (e a) (e b))
    {a b : V₁} (h : W₁.HasAccess a b) : W₂.HasAccess (e a) (e b) := by
  rw [hasAccess_def] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d _ hcd ih =>
    exact Relation.ReflTransGen.tail ih
      ((W₂.edge_iff (e c) (e d)).mpr (he c d ▸ (W₁.edge_iff c d).mp hcd))

private theorem hasAccess_equiv_iff' {V₁ V₂ : Type*} {W₁ : WeightedDigraph V₁}
    {W₂ : WeightedDigraph V₂} (e : V₁ ≃ V₂)
    (he : ∀ a b : V₁, W₁.weight a b = W₂.weight (e a) (e b)) (a b : V₁) :
    W₁.HasAccess a b ↔ W₂.HasAccess (e a) (e b) :=
  ⟨hasAccess_equiv_of_weight_eq' e he, fun h ↦ by
    simpa using hasAccess_equiv_of_weight_eq' e.symm
      (fun u v ↦ by simpa using (he (e.symm u) (e.symm v)).symm) h⟩

private theorem dominantAccessVertices_map {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {W₁ : WeightedDigraph V₁} {W₂ : WeightedDigraph V₂} (e : V₁ ≃ V₂)
    (he : ∀ a b : V₁, W₁.weight a b = W₂.weight (e a) (e b)) {z : V₁}
    (hz : z ∈ W₁.dominantAccessVertices) : e z ∈ W₂.dominantAccessVertices := by
  classical
  rw [W₁.mem_dominantAccessVertices_iff] at hz
  obtain ⟨L, hLdom, B₁, hB₁, a, ha, hza⟩ := hz
  obtain ⟨hL, hlen⟩ := (W₁.isDominantChain_def L).mp hLdom
  obtain ⟨hne, hbasic, hch⟩ := (W₁.isBasicChain_def L).mp hL
  have hL' : W₂.IsBasicChain (L.map (e '' ·)) := by
    refine (W₂.isBasicChain_def _).mpr ⟨by simp [hne], fun C hC ↦ ?_, ?_⟩
    · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      have hC₀_acc := ((W₁.isBasicClass_def C₀).mp (hbasic C₀ hC₀)).1
      have hC₀_sr := ((W₁.isBasicClass_iff_of_fintype C₀).mp (hbasic C₀ hC₀)).2
      obtain ⟨x₀, rfl⟩ := (W₁.isAccessClass_def C₀).mp hC₀_acc
      have hacc_img : W₂.IsAccessClass (e '' W₁.accessClass x₀) := by
        refine (W₂.isAccessClass_def _).mpr ⟨e x₀, ?_⟩
        ext w
        simp only [Set.mem_image, mem_accessClass_iff, communicates_def,
          hasAccess_equiv_iff' e he]
        exact ⟨fun ⟨u, hu, huw⟩ ↦ huw ▸ hu,
          fun hw ↦ ⟨e.symm w, by simpa using hw, e.apply_symm_apply w⟩⟩
      refine (W₂.isBasicClass_iff_of_fintype _).mpr ⟨hacc_img, ?_⟩
      rw [← spectralRadius_eq_of_equiv e he, ← hC₀_sr]
      let g : W₁.accessClass x₀ ≃ (e '' W₁.accessClass x₀ : Set V₂) :=
        ⟨fun u ↦ ⟨e u.1, u.1, u.2, rfl⟩,
         fun w ↦ ⟨e.symm w.1, by rcases w.2 with ⟨u, hu, huw⟩; rw [← huw]; simpa using hu⟩,
         fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩
      exact (spectralRadius_eq_of_equiv g (fun _ _ ↦ by
        simp [g, subdigraph_weight, he])).symm
    · cases L with
      | nil => exact absurd rfl hne
      | cons _ _ =>
        have aux : ∀ M : List (Set V₁),
            M.IsChain (fun D₁ D₂ ↦ D₁ ≠ D₂ ∧ W₁.ClassAccess D₁ D₂) →
            (M.map (e '' ·)).IsChain (fun D₁ D₂ ↦ D₁ ≠ D₂ ∧ W₂.ClassAccess D₁ D₂) := by
          intro M hM
          induction M with
          | nil => exact List.isChain_nil
          | cons A t ih =>
            cases t with
            | nil => exact List.isChain_singleton _
            | cons B t' =>
              rw [List.isChain_cons_cons] at hM
              rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
              refine ⟨⟨fun heq ↦ hM.1.1 (e.injective.image_injective heq), ?_⟩, ih hM.2⟩
              obtain ⟨u, hu, v, hv, huv⟩ := (W₁.classAccess_def A B).mp hM.1.2
              exact (W₂.classAccess_def _ _).mpr
                ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, (hasAccess_equiv_iff' e he u v).mp huv⟩
        exact aux _ hch
  have hL'dom : W₂.IsDominantChain (L.map (e '' ·)) :=
    (W₂.isDominantChain_def _).mpr ⟨hL', by simp [hlen, height_eq_of_equiv e he]⟩
  rw [W₂.mem_dominantAccessVertices_iff]
  refine ⟨L.map (e '' ·), hL'dom, e '' B₁, ?_, e a, ⟨a, ha, rfl⟩,
    (hasAccess_equiv_iff' e he z a).mp hza⟩
  cases L with
  | nil => simp at hB₁
  | cons B₀ _ => simpa using hB₁

private theorem dominantAccessVertices_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {W₁ : WeightedDigraph V₁} {W₂ : WeightedDigraph V₂} (e : V₁ ≃ V₂)
    (he : ∀ a b : V₁, W₁.weight a b = W₂.weight (e a) (e b)) (y : V₁) :
    y ∈ W₁.dominantAccessVertices ↔ e y ∈ W₂.dominantAccessVertices :=
  ⟨dominantAccessVertices_map e he, fun hy ↦ by
    have h := dominantAccessVertices_map e.symm
      (fun a b ↦ by simpa using (he (e.symm a) (e.symm b)).symm) hy
    simpa using h⟩

private theorem mem_dominantAccessVertices_iff_pos_mulVec [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) (y : V) :
    y ∈ W.dominantAccessVertices ↔ 0 < (W.residualMatrix *ᵥ (fun _ ↦ 1)) y := by
  simp only [Matrix.mulVec, dotProduct, mul_one]
  rw [Finset.sum_pos_iff_of_nonneg (fun z _ ↦ W.residualMatrix_nonneg hρ y z)]
  constructor
  · intro hy
    rw [W.mem_dominantAccessVertices_iff] at hy
    obtain ⟨L, hLdom, B₁, hB₁, a, ha, hya⟩ := hy
    have hL := ((W.isDominantChain_def L).mp hLdom).1
    have hne : L ≠ [] := ((W.isBasicChain_def L).mp hL).1
    obtain ⟨Bh, hBh⟩ : ∃ Bh, L.getLast? = some Bh :=
      Option.isSome_iff_exists.mp (by cases L <;> simp_all)
    have hBh_basic : W.IsBasicClass Bh :=
      ((W.isBasicChain_def L).mp hL).2.1 Bh (List.mem_of_getLast? hBh)
    obtain ⟨b, hb⟩ := ((W.isBasicClass_def Bh).mp hBh_basic).1.nonempty
    refine ⟨b, Finset.mem_univ b, (W.residualMatrix_pos_iff_exists_dominantChain hρ y b).mpr ?_⟩
    exact ⟨L, hLdom, ⟨B₁, hB₁, a, ha, hya⟩, ⟨Bh, hBh, b, hb, W.hasAccess_refl b⟩⟩
  · rintro ⟨z, _, hz⟩
    obtain ⟨L, hLdom, ⟨B₁, hB₁, a, ha, hya⟩, _⟩ :=
      (W.residualMatrix_pos_iff_exists_dominantChain hρ y z).mp hz
    exact (W.mem_dominantAccessVertices_iff y).mpr ⟨L, hLdom, B₁, hB₁, a, ha, hya⟩

private theorem isUmbrella_of_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {W₁ : WeightedDigraph V₁} {W₂ : WeightedDigraph V₂} (e : V₁ ≃ V₂)
    (he : ∀ a b : V₁, W₁.weight a b = W₂.weight (e a) (e b))
    (h₁ : W₁.IsUmbrella) : W₂.IsUmbrella := by
  classical
  obtain ⟨hρ₁, hcls₁⟩ := (W₁.isUmbrella_def).mp h₁
  refine (W₂.isUmbrella_def).mpr ⟨(spectralRadius_eq_of_equiv e he) ▸ hρ₁, fun D ↦ ?_⟩
  let D₀ : Set V₁ := e ⁻¹' D
  have hacc_iff : W₂.IsAccessClass D ↔ W₁.IsAccessClass D₀ := by
    constructor
    · intro hD
      obtain ⟨x, rfl⟩ := (W₂.isAccessClass_def D).mp hD
      refine (W₁.isAccessClass_def _).mpr ⟨e.symm x, ?_⟩
      ext y
      simp only [D₀, Set.mem_preimage, mem_accessClass_iff, communicates_def,
        hasAccess_equiv_iff' e he, Equiv.apply_symm_apply]
    · intro hD₀
      obtain ⟨x, hx⟩ := (W₁.isAccessClass_def D₀).mp hD₀
      refine (W₂.isAccessClass_def _).mpr ⟨e x, ?_⟩
      ext y
      have hxy := congrArg (fun S : Set V₁ ↦ e.symm y ∈ S) hx
      simp only [D₀, Set.mem_preimage, Equiv.apply_symm_apply, mem_accessClass_iff,
        communicates_def, hasAccess_equiv_iff' e he] at hxy
      simpa [mem_accessClass_iff, communicates_def] using hxy
  have hsr_eq : (W₂.subdigraph D).spectralRadius = (W₁.subdigraph D₀).spectralRadius := by
    let f : D₀ ≃ D := ⟨fun a ↦ ⟨e a.1, a.2⟩, fun b ↦ ⟨e.symm b.1, by simp [D₀]⟩,
      fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩
    exact (spectralRadius_eq_of_equiv f fun _ _ ↦ by
      simp [f, subdigraph_weight, he]).symm
  have hbasic_iff : W₂.IsBasicClass D ↔ W₁.IsBasicClass D₀ := by
    rw [W₂.isBasicClass_iff_of_fintype D, W₁.isBasicClass_iff_of_fintype D₀,
      hacc_iff, hsr_eq, spectralRadius_eq_of_equiv e he]
  have hfin_iff : W₂.IsFinalClass D ↔ W₁.IsFinalClass D₀ := by
    rw [isFinalClass_iff_isFinalSet, isFinalClass_iff_isFinalSet, hacc_iff]
    refine and_congr_right fun _ ↦ ?_
    rw [W₂.isFinalSet_def, W₁.isFinalSet_def]
    constructor
    · intro h a ha b hab
      exact h (e a) ha (e b) ((hasAccess_equiv_iff' e he a b).mp hab)
    · intro h a ha b hab
      have hab' := (hasAccess_equiv_iff' e he (e.symm a) (e.symm b)).mpr (by simpa using hab)
      simpa [D₀] using h (e.symm a) (by simpa [D₀] using ha) (e.symm b) hab'
  rw [hbasic_iff, hfin_iff]
  exact hcls₁ D₀

private theorem dominantAccessVertices_isUmbrella [Fintype V] {W : WeightedDigraph V}
    [Fintype W.dominantAccessVertices] (hρ : 0 < W.spectralRadius) :
    (W.subdigraph W.dominantAccessVertices).spectralRadius = W.spectralRadius ∧
      (W.subdigraph W.dominantAccessVertices).IsUmbrella := by
  classical
  let Ddom := W.dominantAccessVertices
  let U := W.subdigraph Ddom
  have hInit : W.IsInitialSet Ddom := W.isInitialSet_dominantAccessVertices
  have hU_acc : ∀ a b : Ddom, U.HasAccess a b ↔ W.HasAccess a.1 b.1 :=
    fun a b ↦ hasAccess_subdigraph_of_isInitialSet hInit
  have hU_comm : ∀ a b : Ddom, U.Communicates a b ↔ W.Communicates a.1 b.1 := fun a b ↦ by
    simp [communicates_def, hU_acc]
  have hsub_class_eq : ∀ {B : Set V}, W.IsAccessClass B → B ⊆ Ddom →
      U.IsAccessClass (Subtype.val ⁻¹' B : Set Ddom) ∧
        (U.subdigraph (Subtype.val ⁻¹' B : Set Ddom)).spectralRadius =
          (W.subdigraph B).spectralRadius := by
    intro B hB hBsub
    obtain ⟨b, hbB⟩ := hB.nonempty
    let b' : Ddom := ⟨b, hBsub hbB⟩
    have hUacc : U.IsAccessClass (Subtype.val ⁻¹' B : Set Ddom) := by
      refine (U.isAccessClass_def _).mpr ⟨b', ?_⟩
      ext z
      simp only [Set.mem_preimage, mem_accessClass_iff, hU_comm]
      rw [hB.eq_accessClass hbB, mem_accessClass_iff]
    let e : (Subtype.val ⁻¹' B : Set Ddom) ≃ B :=
      ⟨fun z ↦ ⟨z.1.1, z.2⟩, fun z ↦ ⟨⟨z.1, hBsub z.2⟩, z.2⟩,
       fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
    refine ⟨hUacc, spectralRadius_eq_of_equiv e fun _ _ ↦ by
      simp [e, U, subdigraph_weight]⟩
  have hU_sr : U.spectralRadius = W.spectralRadius := by
    refine le_antisymm (W.spectralRadius_subdigraph_le Ddom) ?_
    obtain ⟨_, L, hLdom⟩ := height_pos_of_spectralRadius_pos hρ
    obtain ⟨hL, _⟩ := (W.isDominantChain_def L).mp hLdom
    cases L with
    | nil => exact absurd rfl ((W.isBasicChain_def []).mp hL).1
    | cons B₁ t =>
      have hB₁_basic : W.IsBasicClass B₁ := ((W.isBasicChain_def _).mp hL).2.1 B₁ (by simp)
      have hB₁_acc := ((W.isBasicClass_def B₁).mp hB₁_basic).1
      have hB₁_sub : B₁ ⊆ Ddom := fun z hz ↦
        (W.mem_dominantAccessVertices_iff z).mpr ⟨B₁ :: t, hLdom, B₁, by simp, z, hz,
          W.hasAccess_refl z⟩
      have hsr := (hsub_class_eq hB₁_acc hB₁_sub).2
      have hB₁_sr : (W.subdigraph B₁).spectralRadius = W.spectralRadius :=
        ((W.isBasicClass_iff_of_fintype B₁).mp hB₁_basic).2
      calc W.spectralRadius = (W.subdigraph B₁).spectralRadius := hB₁_sr.symm
        _ = (U.subdigraph (Subtype.val ⁻¹' B₁ : Set Ddom)).spectralRadius := hsr.symm
        _ ≤ U.spectralRadius := U.spectralRadius_subdigraph_le _
  have hU_class_lift : ∀ C : Set Ddom, U.IsAccessClass C →
      W.IsAccessClass (Subtype.val '' C) ∧ (Subtype.val '' C) ⊆ Ddom ∧
        C = (Subtype.val ⁻¹' (Subtype.val '' C) : Set Ddom) := by
    intro C hC
    obtain ⟨x, rfl⟩ := (U.isAccessClass_def C).mp hC
    have hB_eq : Subtype.val '' U.accessClass x = W.accessClass x.1 := by
      ext y
      simp only [Set.mem_image, mem_accessClass_iff, hU_comm, Subtype.exists]
      refine ⟨fun ⟨a, _, ha, heq⟩ ↦ heq ▸ ha, fun hy ↦ ?_⟩
      have hy_acc : W.HasAccess y x.1 := ((W.communicates_def x.1 y).mp hy).2
      have hyD : y ∈ Ddom := (W.isInitialSet_def Ddom).mp hInit x.1 x.2 y hy_acc
      exact ⟨y, hyD, hy, rfl⟩
    refine ⟨hB_eq ▸ W.isAccessClass_accessClass x.1, ?_, ?_⟩
    · rintro y ⟨z, _, rfl⟩; exact z.2
    · ext z; simp
  refine ⟨hU_sr, (U.isUmbrella_def).mpr ⟨hU_sr.symm ▸ hρ, fun C ↦ ?_⟩⟩
  constructor
  · intro hC
    obtain ⟨hCacc, hCρ⟩ := (U.isBasicClass_iff_of_fintype C).mp hC
    obtain ⟨hBacc, hBsub, hCpre⟩ := hU_class_lift C hCacc
    let B := Subtype.val '' C
    have hB_sr : (W.subdigraph B).spectralRadius = W.spectralRadius := by
      have h1 := (hsub_class_eq hBacc hBsub).2
      have h2 : (U.subdigraph (Subtype.val ⁻¹' B : Set Ddom)).spectralRadius =
          (U.subdigraph C).spectralRadius := by
        let e : (Subtype.val ⁻¹' B : Set Ddom) ≃ C :=
          ⟨fun z ↦ ⟨z.1, by have := z.2; rw [hCpre]; exact this⟩,
           fun z ↦ ⟨z.1, by
             change z.1.1 ∈ Subtype.val '' C
             rw [← Set.mem_preimage, ← hCpre]
             exact z.2⟩,
           fun _ ↦ rfl, fun _ ↦ rfl⟩
        exact spectralRadius_eq_of_equiv e fun _ _ ↦ by simp [e, U, subdigraph_weight]
      rw [← hU_sr, ← hCρ, ← h2]
      convert h1.symm
    have hB_basic : W.IsBasicClass B := (W.isBasicClass_iff_of_fintype B).mpr ⟨hBacc, hB_sr⟩
    obtain ⟨y, hyC⟩ := hCacc.nonempty
    have hy2 := y.2
    rw [W.mem_dominantAccessVertices_iff] at hy2
    obtain ⟨L, hLdom, B₁, hB₁, a, ha, hya⟩ := hy2
    obtain ⟨hL, hlen⟩ := (W.isDominantChain_def L).mp hLdom
    have hBB₁ : B = B₁ := by
      by_contra hne
      have hBL : W.IsBasicChain (B :: L) := by
        cases L with
        | nil => exact absurd rfl ((W.isBasicChain_def []).mp hL).1
        | cons B₀ t =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hB₁
          subst hB₁
          refine (W.isBasicChain_def _).mpr ⟨by simp, fun A hA ↦ ?_, ?_⟩
          · rcases List.mem_cons.mp hA with rfl | hA'
            · exact hB_basic
            · exact ((W.isBasicChain_def _).mp hL).2.1 A hA'
          · exact List.isChain_cons_cons.mpr
              ⟨⟨hne, (W.classAccess_def B B₀).mpr ⟨y.1, ⟨y, hyC, rfl⟩, a, ha, hya⟩⟩,
                ((W.isBasicChain_def _).mp hL).2.2⟩
      have hle := hBL.length_le_height
      simp only [List.length_cons, hlen] at hle
      omega
    refine isFinalClass_iff_isFinalSet.mpr ⟨hCacc, (U.isFinalSet_def C).mpr fun c hc z hcz ↦ ?_⟩
    have hczW : W.HasAccess c.1 z.1 := (hU_acc c z).mp hcz
    have hz2 := z.2
    rw [W.mem_dominantAccessVertices_iff] at hz2
    obtain ⟨L', hL'dom, B₁', hB₁', a', ha', hza'⟩ := hz2
    have hL' : W.IsBasicChain L' := ((W.isDominantChain_def L').mp hL'dom).1
    have hB₁'_basic : W.IsBasicClass B₁' :=
      ((W.isBasicChain_def L').mp hL').2.1 B₁' (List.mem_of_head? hB₁')
    have hB₁'_acc := ((W.isBasicClass_def B₁').mp hB₁'_basic).1
    have hBB₁' : W.ClassAccess B B₁' :=
      (W.classAccess_def B B₁').mpr ⟨c.1, ⟨c, hc, rfl⟩, a', ha', hczW.trans hza'⟩
    have hB_eq_B₁' : B = B₁' := by
      by_contra hne
      have hBL' : W.IsBasicChain (B :: L') := by
        cases L' with
        | nil => exact absurd rfl ((W.isBasicChain_def []).mp hL').1
        | cons B₀' t' =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hB₁'
          subst hB₁'
          exact (W.isBasicChain_def _).mpr ⟨by simp, fun A hA ↦ by
            rcases List.mem_cons.mp hA with rfl | hA'
            · exact hB_basic
            · exact ((W.isBasicChain_def _).mp hL').2.1 A hA',
            List.isChain_cons_cons.mpr ⟨⟨hne, hBB₁'⟩, ((W.isBasicChain_def _).mp hL').2.2⟩⟩
      have hle := hBL'.length_le_height
      simp only [List.length_cons, ((W.isDominantChain_def _).mp hL'dom).2] at hle
      omega
    have hc_in_B₁' : c.1 ∈ B₁' := hB_eq_B₁' ▸ ⟨c, hc, rfl⟩
    have hz_in_B : z.1 ∈ B := by
      have ha'c : W.HasAccess a' c.1 :=
        ((W.communicates_def c.1 a').mp ((W.mem_accessClass_iff c.1 a').mp
          (hB₁'_acc.eq_accessClass hc_in_B₁' ▸ ha'))).2
      have hcomm : W.Communicates c.1 z.1 :=
        (W.communicates_def c.1 z.1).mpr ⟨hczW, hza'.trans ha'c⟩
      have hz_mem : z.1 ∈ W.accessClass c.1 := (W.mem_accessClass_iff c.1 z.1).mpr hcomm
      rwa [← hBacc.eq_accessClass ⟨c, hc, rfl⟩] at hz_mem
    obtain ⟨w, hwC, hwz⟩ := hz_in_B
    exact (Subtype.ext hwz) ▸ hwC
  · intro hC
    obtain ⟨hCacc, hCfin⟩ := isFinalClass_iff_isFinalSet.mp hC
    obtain ⟨y, hyC⟩ := hCacc.nonempty
    have hy2 := y.2
    rw [W.mem_dominantAccessVertices_iff] at hy2
    obtain ⟨L, hLdom, B₁, hB₁, a, ha, hya⟩ := hy2
    have hL : W.IsBasicChain L := ((W.isDominantChain_def L).mp hLdom).1
    have hB₁_basic : W.IsBasicClass B₁ :=
      ((W.isBasicChain_def L).mp hL).2.1 B₁ (List.mem_of_head? hB₁)
    have hB₁_acc := ((W.isBasicClass_def B₁).mp hB₁_basic).1
    have hB₁_sub : B₁ ⊆ Ddom := fun z hz ↦
      (W.mem_dominantAccessVertices_iff z).mpr ⟨L, hLdom, B₁, hB₁, z, hz, W.hasAccess_refl z⟩
    have ha_Ddom : a ∈ Ddom := hB₁_sub ha
    have hya_U : U.HasAccess y ⟨a, ha_Ddom⟩ := (hU_acc y ⟨a, ha_Ddom⟩).mpr hya
    have haC : (⟨a, ha_Ddom⟩ : Ddom) ∈ C :=
      (U.isFinalSet_def C).mp hCfin y hyC ⟨a, ha_Ddom⟩ hya_U
    have hC_eq : C = (Subtype.val ⁻¹' B₁ : Set Ddom) :=
      hCacc.eq_of_mem_of_mem (hsub_class_eq hB₁_acc hB₁_sub).1 haC ha
    refine (U.isBasicClass_iff_of_fintype C).mpr ⟨hCacc, ?_⟩
    have hcongr : (U.subdigraph C).spectralRadius =
        (U.subdigraph (Subtype.val ⁻¹' B₁ : Set Ddom)).spectralRadius := by
      let e : C ≃ (Subtype.val ⁻¹' B₁ : Set Ddom) :=
        ⟨fun z ↦ ⟨z.1, hC_eq ▸ z.2⟩, fun z ↦ ⟨z.1, hC_eq.symm ▸ z.2⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      exact spectralRadius_eq_of_equiv e fun _ _ ↦ by simp [e, U, subdigraph_weight]
    rw [hcongr, (hsub_class_eq hB₁_acc hB₁_sub).2,
      ((W.isBasicClass_iff_of_fintype B₁).mp hB₁_basic).2, hU_sr]

/-- Characterization of `y ∈ W.spannedUmbrellaVertices x` via reachability from `x` and access
to the first basic class of a dominant chain in `W.subdigraph (W.accessibleVertices x)`. -/
theorem mem_spannedUmbrellaVertices_iff [Fintype V] (W : WeightedDigraph V) (x y : V)
    [inst : Fintype (W.accessibleVertices x)] :
    y ∈ W.spannedUmbrellaVertices x ↔
      ∃ hacc : W.HasAccess x y,
        (⟨y, (W.mem_accessibleVertices_iff x y).mpr hacc⟩ : W.accessibleVertices x) ∈
          (W.subdigraph (W.accessibleVertices x)).dominantAccessVertices := by
  classical
  rw [W.spannedUmbrellaVertices_def]
  constructor
  · rintro ⟨⟨z, hz⟩, hdom, rfl⟩
    refine ⟨(W.mem_accessibleVertices_iff x z).mp hz, ?_⟩
    convert hdom
  · rintro ⟨hacc, hdom⟩
    refine ⟨⟨y, (W.mem_accessibleVertices_iff x y).mpr hacc⟩, ?_, rfl⟩
    convert hdom

/-- When every vertex is accessible from `x₀`, `W.gamma x₀ = W.spectralRadius`. -/
theorem gamma_eq_spectralRadius_of_forall_hasAccess [Fintype V] {W : WeightedDigraph V}
    {x₀ : V} (hacc : ∀ y : V, W.HasAccess x₀ y) : W.gamma x₀ = W.spectralRadius := by
  classical
  let _ : Fintype (W.accessibleVertices x₀) := Fintype.ofFinite _
  let e : W.accessibleVertices x₀ ≃ V :=
    ⟨Subtype.val, fun z ↦ ⟨z, (W.mem_accessibleVertices_iff x₀ z).mpr (hacc z)⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have he : ∀ a b : W.accessibleVertices x₀,
      (W.subdigraph (W.accessibleVertices x₀)).weight a b = W.weight (e a) (e b) := by
    intro a b; simp [e, subdigraph_weight]
  rw [W.gamma_def x₀]
  convert spectralRadius_eq_of_equiv e he

/-- **Definition 5.1 (`def:7`) characterization when every vertex is accessible from `x₀`**:
if `0 < W.spectralRadius` and `∀ y, W.HasAccess x₀ y`, then `y ∈ W.spannedUmbrellaVertices x₀` iff
`0 < (W.residualMatrix *ᵥ (fun _ ↦ 1)) y`, and in particular `x₀ ∈ W.spannedUmbrellaVertices x₀`. -/
theorem mem_spannedUmbrellaVertices_of_forall_hasAccess [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) {x₀ : V}
    (hacc : ∀ y : V, W.HasAccess x₀ y) (y : V) :
    (y ∈ W.spannedUmbrellaVertices x₀ ↔ 0 < (W.residualMatrix *ᵥ (fun _ ↦ 1)) y) ∧
      x₀ ∈ W.spannedUmbrellaVertices x₀ := by
  classical
  let _ : Fintype (W.accessibleVertices x₀) := Fintype.ofFinite _
  let e : W.accessibleVertices x₀ ≃ V :=
    ⟨Subtype.val, fun z ↦ ⟨z, (W.mem_accessibleVertices_iff x₀ z).mpr (hacc z)⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have he : ∀ a b : W.accessibleVertices x₀,
      (W.subdigraph (W.accessibleVertices x₀)).weight a b = W.weight (e a) (e b) := by
    intro a b; simp [e, subdigraph_weight]
  have hiff : ∀ z : V, z ∈ W.spannedUmbrellaVertices x₀ ↔ z ∈ W.dominantAccessVertices := fun z ↦ by
    rw [mem_spannedUmbrellaVertices_iff]
    constructor
    · rintro ⟨hz, hdom⟩
      exact (dominantAccessVertices_equiv e he ⟨z, (W.mem_accessibleVertices_iff x₀ z).mpr hz⟩).mp
        hdom
    · intro hdom
      exact ⟨hacc z,
        (dominantAccessVertices_equiv e he
          ⟨z, (W.mem_accessibleVertices_iff x₀ z).mpr (hacc z)⟩).mpr hdom⟩
  have hx₀ : x₀ ∈ W.spannedUmbrellaVertices x₀ := by
    rw [hiff x₀]
    obtain ⟨_, L, hLdom⟩ := height_pos_of_spectralRadius_pos hρ
    have hL := ((W.isDominantChain_def L).mp hLdom).1
    obtain ⟨B₁, hB₁⟩ : ∃ B₁, L.head? = some B₁ := by
      cases L with
      | nil => exact absurd rfl ((W.isBasicChain_def []).mp hL).1
      | cons B₀ _ => exact ⟨B₀, rfl⟩
    have hB₁_basic := ((W.isBasicChain_def _).mp hL).2.1 B₁ (List.mem_of_head? hB₁)
    obtain ⟨a, ha⟩ := ((W.isBasicClass_def B₁).mp hB₁_basic).1.nonempty
    exact (W.mem_dominantAccessVertices_iff x₀).mpr ⟨L, hLdom, B₁, hB₁, a, ha, hacc a⟩
  refine ⟨(hiff y).trans (mem_dominantAccessVertices_iff_pos_mulVec hρ y), hx₀⟩

/-- For any vertex `x` with `0 < W.gamma x`, `x` belongs to `W.spannedUmbrellaVertices x`. -/
theorem self_mem_spannedUmbrellaVertices [Fintype V] {W : WeightedDigraph V} (x : V)
    (hγ : 0 < W.gamma x) : x ∈ W.spannedUmbrellaVertices x := by
  classical
  let _ : Fintype (W.accessibleVertices x) := Fintype.ofFinite _
  let Wx := W.subdigraph (W.accessibleVertices x)
  have hWx_ρ : 0 < Wx.spectralRadius := by
    rw [W.gamma_def x] at hγ
    convert hγ
  obtain ⟨_, L, hLdom⟩ := height_pos_of_spectralRadius_pos hWx_ρ
  have hL := ((Wx.isDominantChain_def L).mp hLdom).1
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, L.head? = some B₁ := by
    cases L with
    | nil => exact absurd rfl ((Wx.isBasicChain_def []).mp hL).1
    | cons B₀ _ => exact ⟨B₀, rfl⟩
  have hB₁_basic := ((Wx.isBasicChain_def _).mp hL).2.1 B₁ (List.mem_of_head? hB₁)
  obtain ⟨a, ha⟩ := ((Wx.isBasicClass_def B₁).mp hB₁_basic).1.nonempty
  have hxa : Wx.HasAccess ⟨x, W.self_mem_accessibleVertices x⟩ a :=
    (hasAccess_subdigraph_of_isFinalSet (W.isFinalSet_accessibleVertices x)).mpr
      ((W.mem_accessibleVertices_iff x a.1).mp a.2)
  refine (mem_spannedUmbrellaVertices_iff W x x).mpr ⟨W.hasAccess_refl x, ?_⟩
  exact (Wx.mem_dominantAccessVertices_iff _).mpr ⟨L, hLdom, B₁, hB₁, a, ha, hxa⟩

/-- **Definition 5.1 (`def:7`)**: for every vertex `x` with `0 < W.gamma x`, the spectral radius
of `W.spannedUmbrella x` equals `W.gamma x`. -/
theorem spannedUmbrella_spectralRadius [Fintype V] {W : WeightedDigraph V} (x : V)
    [Fintype (W.spannedUmbrellaVertices x)] (hγ : 0 < W.gamma x) :
    (W.spannedUmbrella x).spectralRadius = W.gamma x := by
  classical
  let _ : Fintype (W.accessibleVertices x) := Fintype.ofFinite _
  let Wx := W.subdigraph (W.accessibleVertices x)
  let _ : Fintype Wx.dominantAccessVertices := Fintype.ofFinite _
  have hWx_ρ : 0 < Wx.spectralRadius := by
    rw [W.gamma_def x] at hγ
    convert hγ
  let e : Wx.dominantAccessVertices ≃ W.spannedUmbrellaVertices x :=
    ⟨fun a ↦ ⟨a.1.1, (mem_spannedUmbrellaVertices_iff W x a.1.1).mpr
        ⟨(W.mem_accessibleVertices_iff x a.1.1).mp a.1.2, a.2⟩⟩,
     fun b ↦ ⟨⟨b.1, (W.mem_accessibleVertices_iff x b.1).mpr
        ((mem_spannedUmbrellaVertices_iff W x b.1).mp b.2).1⟩,
        ((mem_spannedUmbrellaVertices_iff W x b.1).mp b.2).2⟩,
     fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
  have hsr : (Wx.subdigraph Wx.dominantAccessVertices).spectralRadius =
      (W.spannedUmbrella x).spectralRadius :=
    spectralRadius_eq_of_equiv e fun _ _ ↦ by
      simp [e, W.spannedUmbrella_def, Wx, subdigraph_weight]
  rw [← hsr, (dominantAccessVertices_isUmbrella hWx_ρ).1, W.gamma_def x]
  congr 1
  exact Subsingleton.elim _ _

/-- **Definition 5.1 (`def:7`)**: for every vertex `x` with `0 < W.gamma x`, `W.spannedUmbrella x`
is an umbrella weighted digraph. -/
theorem spannedUmbrella_isUmbrella [Fintype V] {W : WeightedDigraph V} (x : V)
    [Fintype (W.spannedUmbrellaVertices x)] (hγ : 0 < W.gamma x) :
    (W.spannedUmbrella x).IsUmbrella := by
  classical
  let _ : Fintype (W.accessibleVertices x) := Fintype.ofFinite _
  let Wx := W.subdigraph (W.accessibleVertices x)
  let _ : Fintype Wx.dominantAccessVertices := Fintype.ofFinite _
  have hWx_ρ : 0 < Wx.spectralRadius := by
    rw [W.gamma_def x] at hγ
    convert hγ
  let e : Wx.dominantAccessVertices ≃ W.spannedUmbrellaVertices x :=
    ⟨fun a ↦ ⟨a.1.1, (mem_spannedUmbrellaVertices_iff W x a.1.1).mpr
        ⟨(W.mem_accessibleVertices_iff x a.1.1).mp a.1.2, a.2⟩⟩,
     fun b ↦ ⟨⟨b.1, (W.mem_accessibleVertices_iff x b.1).mpr
        ((mem_spannedUmbrellaVertices_iff W x b.1).mp b.2).1⟩,
        ((mem_spannedUmbrellaVertices_iff W x b.1).mp b.2).2⟩,
     fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
  exact isUmbrella_of_equiv e
    (fun _ _ ↦ by simp [e, W.spannedUmbrella_def, Wx, subdigraph_weight])
    (dominantAccessVertices_isUmbrella hWx_ρ).2

end SpannedUmbrella

/-! ### 2. Boltzmann limit cocycle and Theorem 5.2 (`thr:7`, eq. (25)) -/

section BoltzmannConvergence

variable {V : Type*}

private theorem sum_split_compl_bc [Fintype V] (S : Set V) [Fintype S] [Fintype (Sᶜ : Set V)]
    (f : V → ℝ) :
    (∑ x : V, f x) = (∑ x : S, f x.1) + ∑ x : (Sᶜ : Set V), f x.1 := by
  classical
  rw [← Fintype.sum_equiv (Equiv.Set.sumCompl S) _ f (fun _ ↦ rfl), Fintype.sum_sum_type]
  simp [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr]

private theorem finPath_initial_hasAccess_vertex {W : WeightedDigraph V} (u : FinPath W)
    (i : Fin (u.length + 1)) : W.HasAccess u.initial (u.vertex i) := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    rw [show (⟨0, hk⟩ : Fin (u.length + 1)) = 0 from rfl, ← FinPath.initial_def]
    exact W.hasAccess_refl u.initial
  | succ m ih =>
    have hm : m < u.length := Nat.lt_of_succ_lt_succ hk
    exact (ih (Nat.lt_trans hm (Nat.lt_succ_self _))).trans
      (W.hasAccess_of_edge (u.isEdge ⟨m, hm⟩))

private theorem finPath_vertex_hasAccess_final {W : WeightedDigraph V} (u : FinPath W)
    (i : Fin (u.length + 1)) : W.HasAccess (u.vertex i) u.final := by
  suffices ∀ m : ℕ, ∀ hm : m ≤ u.length,
      W.HasAccess (u.vertex ⟨u.length - m, by omega⟩) u.final by
    have h := this (u.length - i.1) (Nat.sub_le _ _)
    have heq : (⟨u.length - (u.length - i.1), by omega⟩ : Fin (u.length + 1)) = i := by
      ext; dsimp; omega
    rwa [heq] at h
  intro m
  induction m with
  | zero =>
    intro _
    rw [show (⟨u.length - 0, by omega⟩ : Fin (u.length + 1)) = Fin.last u.length from by
      ext; simp, ← FinPath.final_def]
    exact W.hasAccess_refl u.final
  | succ k ih =>
    intro hk
    have hk_le : k ≤ u.length := by omega
    have hlt : u.length - (k + 1) < u.length := by omega
    have hedge : W.Edge (u.vertex ⟨u.length - (k + 1), by omega⟩)
        (u.vertex ⟨u.length - k, by omega⟩) := by
      have h1 : (⟨u.length - (k + 1), hlt⟩ : Fin u.length).castSucc =
          ⟨u.length - (k + 1), by omega⟩ := rfl
      have h2 : (⟨u.length - (k + 1), hlt⟩ : Fin u.length).succ =
          ⟨u.length - k, by omega⟩ := by
        ext; dsimp; omega
      rw [← h1, ← h2]
      exact u.isEdge ⟨u.length - (k + 1), hlt⟩
    exact (W.hasAccess_of_edge hedge).trans (ih hk_le)

private theorem finPath_all_mem_spannedUmbrellaVertices [Fintype V] {W : WeightedDigraph V}
    {x₀ : V} (u : FinPathFrom W x₀) (hfin : u.1.final ∈ W.spannedUmbrellaVertices x₀) :
    ∀ i : Fin (u.1.length + 1), u.1.vertex i ∈ W.spannedUmbrellaVertices x₀ := by
  classical
  let _ : Fintype (W.accessibleVertices x₀) := Fintype.ofFinite _
  let Wx := W.subdigraph (W.accessibleVertices x₀)
  obtain ⟨hacc_fin, hdom_fin⟩ := (mem_spannedUmbrellaVertices_iff W x₀ u.1.final).mp hfin
  have hInit := Wx.isInitialSet_dominantAccessVertices
  intro i
  have hacc_i : W.HasAccess x₀ (u.1.vertex i) := by
    have h := finPath_initial_hasAccess_vertex u.1 i
    rwa [u.2] at h
  have hWx_acc : Wx.HasAccess
      ⟨u.1.vertex i, (W.mem_accessibleVertices_iff x₀ _).mpr hacc_i⟩
      ⟨u.1.final, (W.mem_accessibleVertices_iff x₀ _).mpr hacc_fin⟩ :=
    (hasAccess_subdigraph_of_isFinalSet (W.isFinalSet_accessibleVertices x₀)).mpr
      (finPath_vertex_hasAccess_final u.1 i)
  refine (mem_spannedUmbrellaVertices_iff W x₀ (u.1.vertex i)).mpr ⟨hacc_i, ?_⟩
  exact (Wx.isInitialSet_def _).mp hInit _ hdom_fin _ hWx_acc

private theorem preimage_ofInfPath_singleton_eq_empty {W : WeightedDigraph V} {x : V}
    (u : FinPathFrom W x) :
    ofInfPath ⁻¹' ({ofFinPath u} : Set (PathSpace W x)) = ∅ := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  have hval := congrFun (congrArg Subtype.val h) (u.1.length + 1)
  simp only [ofInfPath_apply, ofFinPath_apply,
    show ¬ (u.1.length + 1 ≤ u.1.length) by omega, ↓reduceDIte] at hval
  exact absurd hval (by simp)

private theorem borelSpace_subtype_of_discrete [Countable V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] (S : Set V) : BorelSpace S := by
  refine ⟨le_antisymm ?_ ?_⟩
  · intro s _
    exact MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)
  · exact MeasurableSpace.generateFrom_le fun s _ ↦ (Set.to_countable s).measurableSet

/-- Canonical embedding of infinite paths in the spanned umbrella sub-digraph `W.spannedUmbrella x₀`
into infinite paths of `W`. -/
def spannedUmbrellaToInfPath [Fintype V] (W : WeightedDigraph V) (x₀ : V)
    (x : W.spannedUmbrellaVertices x₀) :
    InfPathFrom (W.spannedUmbrella x₀) x → InfPathFrom W x.1 :=
  fun ω ↦ ⟨fun n ↦ (ω.1 n).1, congrArg Subtype.val ω.2.1, fun n ↦ (W.edge_iff _ _).mpr <| by
    simpa [W.spannedUmbrella_def, subdigraph_weight] using
      ((W.spannedUmbrella x₀).edge_iff _ _).mp (ω.2.2 n)⟩

theorem spannedUmbrellaToInfPath_def [Fintype V] (W : WeightedDigraph V) (x₀ : V)
    (x : W.spannedUmbrellaVertices x₀) (ω : InfPathFrom (W.spannedUmbrella x₀) x) :
    spannedUmbrellaToInfPath W x₀ x ω =
      ⟨fun n ↦ (ω.1 n).1, congrArg Subtype.val ω.2.1, fun n ↦ (W.edge_iff _ _).mpr <| by
        simpa [W.spannedUmbrella_def, subdigraph_weight] using
          ((W.spannedUmbrella x₀).edge_iff _ _).mp (ω.2.2 n)⟩ := by rfl

@[simp]
theorem spannedUmbrellaToInfPath_apply [Fintype V] (W : WeightedDigraph V) (x₀ : V)
    (x : W.spannedUmbrellaVertices x₀) (ω : InfPathFrom (W.spannedUmbrella x₀) x) (n : ℕ) :
    (spannedUmbrellaToInfPath W x₀ x ω).1 n = (ω.1 n).1 := by rfl

theorem continuous_spannedUmbrellaToInfPath [Fintype V] [TopologicalSpace V]
    (W : WeightedDigraph V) (x₀ : V) (x : W.spannedUmbrellaVertices x₀) :
    Continuous (spannedUmbrellaToInfPath W x₀ x) :=
  Continuous.subtype_mk
    (continuous_pi fun n ↦ continuous_subtype_val.comp
      ((continuous_apply n).comp continuous_subtype_val)) _

theorem measurable_spannedUmbrellaToInfPath [Fintype V] [MeasurableSpace V]
    (W : WeightedDigraph V) (x₀ : V) (x : W.spannedUmbrellaVertices x₀) :
    Measurable (spannedUmbrellaToInfPath W x₀ x) :=
  Measurable.subtype_mk
    (Measurable.of_eval fun n ↦ measurable_subtype_coe.comp
      ((measurable_pi_apply n).comp measurable_subtype_coe))

private def liftFinPathToSpannedUmbrella [Fintype V] {W : WeightedDigraph V} {x₀ : V}
    (hx₀ : x₀ ∈ W.spannedUmbrellaVertices x₀) (u : FinPathFrom W x₀)
    (hfin : u.1.final ∈ W.spannedUmbrellaVertices x₀) :
    FinPathFrom (W.spannedUmbrella x₀) ⟨x₀, hx₀⟩ :=
  let hall := finPath_all_mem_spannedUmbrellaVertices u hfin
  ⟨{ length := u.1.length
     vertex := fun i ↦ ⟨u.1.vertex i, hall i⟩
     isEdge := fun i ↦ ((W.spannedUmbrella x₀).edge_iff _ _).mpr <| by
       simpa [W.spannedUmbrella_def, subdigraph_weight] using
         (W.edge_iff _ _).mp (u.1.isEdge i) },
   (FinPath.initial_def _).trans (Subtype.ext ((FinPath.initial_def u.1).symm.trans u.2))⟩

private theorem liftFinPathToSpannedUmbrella_length [Fintype V] {W : WeightedDigraph V}
    {x₀ : V} (hx₀ : x₀ ∈ W.spannedUmbrellaVertices x₀) (u : FinPathFrom W x₀)
    (hfin : u.1.final ∈ W.spannedUmbrellaVertices x₀) :
    (liftFinPathToSpannedUmbrella hx₀ u hfin).1.length = u.1.length := by rfl

private theorem liftFinPathToSpannedUmbrella_final [Fintype V] {W : WeightedDigraph V}
    {x₀ : V} (hx₀ : x₀ ∈ W.spannedUmbrellaVertices x₀) (u : FinPathFrom W x₀)
    (hfin : u.1.final ∈ W.spannedUmbrellaVertices x₀) :
    (liftFinPathToSpannedUmbrella hx₀ u hfin).1.final.1 = u.1.final := by
  rw [FinPath.final_def, FinPath.final_def]
  rfl

private theorem liftFinPathToSpannedUmbrella_pathWeight [Fintype V] {W : WeightedDigraph V}
    {x₀ : V} (hx₀ : x₀ ∈ W.spannedUmbrellaVertices x₀) (u : FinPathFrom W x₀)
    (hfin : u.1.final ∈ W.spannedUmbrellaVertices x₀) :
    (liftFinPathToSpannedUmbrella hx₀ u hfin).1.pathWeight = u.1.pathWeight := by
  simp [liftFinPathToSpannedUmbrella, FinPath.pathWeight_def, W.spannedUmbrella_def]

private theorem preimage_spannedUmbrellaToInfPath_upInfCylinder_of_mem [Fintype V]
    {W : WeightedDigraph V} {x₀ : V} (hx₀ : x₀ ∈ W.spannedUmbrellaVertices x₀)
    (u : FinPathFrom W x₀) (hfin : u.1.final ∈ W.spannedUmbrellaVertices x₀) :
    spannedUmbrellaToInfPath W x₀ ⟨x₀, hx₀⟩ ⁻¹' upInfCylinder u =
      upInfCylinder (liftFinPathToSpannedUmbrella hx₀ u hfin) := by
  ext ω
  simp only [Set.mem_preimage, mem_upInfCylinder_iff, spannedUmbrellaToInfPath_apply,
    liftFinPathToSpannedUmbrella]
  exact ⟨fun h i ↦ Subtype.ext (h i), fun h i ↦ congrArg Subtype.val (h i)⟩

private theorem preimage_spannedUmbrellaToInfPath_upInfCylinder_of_notMem [Fintype V]
    {W : WeightedDigraph V} {x₀ : V} (hx₀ : x₀ ∈ W.spannedUmbrellaVertices x₀)
    (u : FinPathFrom W x₀) (hfin : u.1.final ∉ W.spannedUmbrellaVertices x₀) :
    spannedUmbrellaToInfPath W x₀ ⟨x₀, hx₀⟩ ⁻¹' upInfCylinder u = ∅ := by
  ext ω
  simp only [Set.mem_preimage, mem_upInfCylinder_iff, spannedUmbrellaToInfPath_apply,
    Set.mem_empty_iff_false, iff_false]
  intro h
  have hlast := h (Fin.last u.1.length)
  rw [← FinPath.final_def] at hlast
  exact hfin (hlast ▸ (ω.1 u.1.length).2)

/-- The Boltzmann limit weight vector `Θ *ᵥ 1` on `W`. -/
noncomputable def boltzmannLimitVec [Fintype V] [DecidableEq V] (W : WeightedDigraph V) :
    V → ℝ :=
  W.residualMatrix *ᵥ (fun _ ↦ 1)

theorem boltzmannLimitVec_def [Fintype V] [DecidableEq V] (W : WeightedDigraph V) :
    W.boltzmannLimitVec = W.residualMatrix *ᵥ (fun _ ↦ 1) := by rfl

@[simp]
theorem boltzmannLimitVec_apply [Fintype V] [DecidableEq V] (W : WeightedDigraph V) (x : V) :
    W.boltzmannLimitVec x = ∑ y : V, W.residualMatrix x y := by
  simp [boltzmannLimitVec_def, Matrix.mulVec, dotProduct]

theorem boltzmannLimitVec_nonneg [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) (x : V) : 0 ≤ W.boltzmannLimitVec x := by
  rw [boltzmannLimitVec_apply]
  exact Finset.sum_nonneg fun y _ ↦ W.residualMatrix_nonneg hρ x y

/-- Characterization of `0 < W.boltzmannLimitVec y` via membership in
`W.spannedUmbrellaVertices x₀` when all vertices are accessible from `x₀`. -/
theorem boltzmannLimitVec_pos_iff [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {x₀ : V} (hacc : ∀ y : V, W.HasAccess x₀ y) (y : V) :
    0 < W.boltzmannLimitVec y ↔ y ∈ W.spannedUmbrellaVertices x₀ := by
  rw [boltzmannLimitVec_def, (mem_spannedUmbrellaVertices_of_forall_hasAccess hρ hacc y).1]

theorem adjMatrix_mulVec_boltzmannLimitVec [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) :
    W.adjMatrix *ᵥ W.boltzmannLimitVec = W.spectralRadius • W.boltzmannLimitVec := by
  rw [boltzmannLimitVec_def, Matrix.mulVec_mulVec, adjMatrix_mul_residualMatrix hρ,
    Matrix.smul_mulVec]

theorem spannedUmbrella_adjMatrix_mulVec_boltzmannLimitVec [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) {x₀ : V}
    (hacc : ∀ y : V, W.HasAccess x₀ y) [Fintype (W.spannedUmbrellaVertices x₀)] :
    (W.spannedUmbrella x₀).adjMatrix *ᵥ
        (fun y : W.spannedUmbrellaVertices x₀ ↦ W.boltzmannLimitVec y.1) =
      W.spectralRadius • (fun y : W.spannedUmbrellaVertices x₀ ↦ W.boltzmannLimitVec y.1) := by
  classical
  ext y
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, W.spannedUmbrella_def, subdigraph_weight,
    Pi.smul_apply, smul_eq_mul]
  have hrow := congrFun (adjMatrix_mulVec_boltzmannLimitVec hρ) y.1
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul] at hrow
  rw [sum_split_compl_bc (W.spannedUmbrellaVertices x₀)
    (fun z ↦ W.weight y.1 z * W.boltzmannLimitVec z)] at hrow
  have hcompl0 :
      (∑ z : ((W.spannedUmbrellaVertices x₀)ᶜ : Set V),
        W.weight y.1 z.1 * W.boltzmannLimitVec z.1) = 0 :=
    Finset.sum_eq_zero fun z _ ↦ by
      have hz0 : W.boltzmannLimitVec z.1 = 0 := le_antisymm
        (not_lt.mp ((boltzmannLimitVec_pos_iff hρ hacc z.1).not.mpr z.2))
        (boltzmannLimitVec_nonneg hρ z.1)
      rw [hz0, mul_zero]
  rw [hcompl0, add_zero] at hrow
  exact hrow

/-- Cocycle `Γ(x, y) = (Θ *ᵥ 1)_y / (Θ *ᵥ 1)_x` appearing in Theorem 5.2 (eq. (25)). -/
noncomputable def boltzmannLimitCocycle [Fintype V] [DecidableEq V] (W : WeightedDigraph V)
    (x y : V) : ℝ :=
  W.boltzmannLimitVec y / W.boltzmannLimitVec x

theorem boltzmannLimitCocycle_def [Fintype V] [DecidableEq V] (W : WeightedDigraph V) (x y : V) :
    W.boltzmannLimitCocycle x y = W.boltzmannLimitVec y / W.boltzmannLimitVec x := by rfl

@[simp]
theorem boltzmannLimitCocycle_apply [Fintype V] [DecidableEq V] (W : WeightedDigraph V)
    (x y : V) :
    W.boltzmannLimitCocycle x y = W.boltzmannLimitVec y / W.boltzmannLimitVec x := by rfl

theorem cocycleKernel_boltzmannLimitCocycle [Fintype V] [DecidableEq V] (W : WeightedDigraph V)
    (x₀ : V) (x y : W.spannedUmbrellaVertices x₀) :
    (W.spannedUmbrella x₀).cocycleKernel W.spectralRadius
        (fun a b : W.spannedUmbrellaVertices x₀ ↦ W.boltzmannLimitCocycle a.1 b.1) x y =
      W.spectralRadius⁻¹ * W.weight x.1 y.1 *
        (W.boltzmannLimitVec y.1 / W.boltzmannLimitVec x.1) := by
  rw [cocycleKernel_def, W.spannedUmbrella_def, subdigraph_weight, boltzmannLimitCocycle_apply]

/-- Complete cocycle measure family on `W.spannedUmbrella x₀` induced by the positive eigenvector
`y ↦ (Θ *ᵥ 1)_y` (Theorem 5.2, eq. (25)). -/
noncomputable def boltzmannLimitCocycleMeasure [Fintype V] [DecidableEq V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] (W : WeightedDigraph V)
    (hρ : 0 < W.spectralRadius) (x₀ : V) (hacc : ∀ y : V, W.HasAccess x₀ y) :
    (x : W.spannedUmbrellaVertices x₀) →
      ProbabilityMeasure (InfPathFrom (W.spannedUmbrella x₀) x) :=
  let _ : Fintype (W.spannedUmbrellaVertices x₀) := Fintype.ofFinite _
  let _ : BorelSpace (W.spannedUmbrellaVertices x₀) := borelSpace_subtype_of_discrete _
  let hγ : 0 < W.gamma x₀ := (gamma_eq_spectralRadius_of_forall_hasAccess hacc).symm ▸ hρ
  let hU_sr : (W.spannedUmbrella x₀).spectralRadius = W.spectralRadius :=
    (spannedUmbrella_spectralRadius x₀ hγ).trans (gamma_eq_spectralRadius_of_forall_hasAccess hacc)
  let hU_ρ : 0 < (W.spannedUmbrella x₀).spectralRadius := hU_sr.symm ▸ hρ
  let r : W.spannedUmbrellaVertices x₀ → ℝ := fun y ↦ W.boltzmannLimitVec y.1
  let hr_pos : ∀ y : W.spannedUmbrellaVertices x₀, 0 < r y := fun y ↦
    (boltzmannLimitVec_pos_iff hρ hacc y.1).mpr y.2
  let hr_eig : (W.spannedUmbrella x₀).adjMatrix *ᵥ r =
      (W.spannedUmbrella x₀).spectralRadius • r := by
    rw [hU_sr]
    exact spannedUmbrella_adjMatrix_mulVec_boltzmannLimitVec hρ hacc
  (W.spannedUmbrella x₀).completeCocycleMeasureOfEigenvector hU_ρ r hr_pos hr_eig

theorem boltzmannLimitCocycleMeasure_upInfCylinder [Fintype V] [DecidableEq V]
    [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) (x₀ : V)
    (hacc : ∀ y : V, W.HasAccess x₀ y) (x : W.spannedUmbrellaVertices x₀)
    (u : FinPathFrom (W.spannedUmbrella x₀) x) :
    (W.boltzmannLimitCocycleMeasure hρ x₀ hacc x :
        Measure (InfPathFrom (W.spannedUmbrella x₀) x)).real (upInfCylinder u) =
      W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
        (W.boltzmannLimitVec u.1.final.1 / W.boltzmannLimitVec x.1) := by
  let _ : Fintype (W.spannedUmbrellaVertices x₀) := Fintype.ofFinite _
  let _ : BorelSpace (W.spannedUmbrellaVertices x₀) := borelSpace_subtype_of_discrete _
  have hγ : 0 < W.gamma x₀ := (gamma_eq_spectralRadius_of_forall_hasAccess hacc).symm ▸ hρ
  have hU_sr : (W.spannedUmbrella x₀).spectralRadius = W.spectralRadius :=
    (spannedUmbrella_spectralRadius x₀ hγ).trans (gamma_eq_spectralRadius_of_forall_hasAccess hacc)
  dsimp only [boltzmannLimitCocycleMeasure]
  rw [completeCocycleMeasureOfEigenvector_upInfCylinder]
  simp only [hU_sr]

theorem isCompleteCocycleMeasure_boltzmannLimitCocycleMeasure [Fintype V] [DecidableEq V]
    [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) (x₀ : V)
    (hacc : ∀ y : V, W.HasAccess x₀ y) :
    (W.spannedUmbrella x₀).IsCompleteCocycleMeasure
      (W.boltzmannLimitCocycleMeasure hρ x₀ hacc) := by
  let _ : Fintype (W.spannedUmbrellaVertices x₀) := Fintype.ofFinite _
  let _ : BorelSpace (W.spannedUmbrellaVertices x₀) := borelSpace_subtype_of_discrete _
  exact isCompleteCocycleMeasure_completeCocycleMeasureOfEigenvector _ _ _

/-- `ProbabilityMeasure` wrapper for `W.boltzmannMeasure x s` (using a Dirac fallback outside
the convergence domain `0 ≤ s` and `s * W.gamma x < 1`). -/
noncomputable def boltzmannProbMeasure [Fintype V] [MeasurableSpace V]
    (W : WeightedDigraph V) (x : V) (s : ℝ) :
    ProbabilityMeasure (PathSpace W x) := by
  classical
  exact ⟨if 0 ≤ s ∧ s * W.gamma x < 1 then W.boltzmannMeasure x s
    else Measure.dirac (ofFinPath ⟨FinPath.single W x, FinPath.single_initial W x⟩), by
      split_ifs with hs
      · exact isProbabilityMeasure_boltzmannMeasure W x hs.1 hs.2
      · infer_instance⟩

theorem boltzmannProbMeasure_def [Fintype V] [MeasurableSpace V]
    (W : WeightedDigraph V) (x : V) (s : ℝ) :
    W.boltzmannProbMeasure x s = by
      classical
      exact ⟨if 0 ≤ s ∧ s * W.gamma x < 1 then W.boltzmannMeasure x s
        else Measure.dirac (ofFinPath ⟨FinPath.single W x, FinPath.single_initial W x⟩), by
          split_ifs with hs
          · exact isProbabilityMeasure_boltzmannMeasure W x hs.1 hs.2
          · infer_instance⟩ := by rfl

theorem coe_boltzmannProbMeasure [Fintype V] [MeasurableSpace V]
    (W : WeightedDigraph V) (x : V) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s * W.gamma x < 1) :
    (W.boltzmannProbMeasure x s : Measure (PathSpace W x)) = W.boltzmannMeasure x s := by
  rw [boltzmannProbMeasure_def]
  change (if 0 ≤ s ∧ s * W.gamma x < 1 then W.boltzmannMeasure x s
    else Measure.dirac (ofFinPath ⟨FinPath.single W x, FinPath.single_initial W x⟩)) =
    W.boltzmannMeasure x s
  simp [hs0, hs]

/-- Equation (24): convergence of Boltzmann upper-cylinder probabilities as `s → ρ(W)⁻¹⁻`. -/
theorem tendsto_boltzmannMeasure_upCylinder [Fintype V] [DecidableEq V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {x₀ : V} (hacc : ∀ y : V, W.HasAccess x₀ y)
    (u : FinPathFrom W x₀) :
    Tendsto (fun s : ℝ ↦ (W.boltzmannMeasure x₀ s).real (UpCylinder u))
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
      (𝓝 (W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
        (W.boltzmannLimitVec u.1.final / W.boltzmannLimitVec x₀))) := by
  have hγ : W.gamma x₀ = W.spectralRadius := gamma_eq_spectralRadius_of_forall_hasAccess hacc
  have hx₀ : x₀ ∈ W.spannedUmbrellaVertices x₀ :=
    (mem_spannedUmbrellaVertices_of_forall_hasAccess hρ hacc x₀).2
  have hx₀_pos : 0 < W.boltzmannLimitVec x₀ :=
    (boltzmannLimitVec_pos_iff hρ hacc x₀).mpr hx₀
  have hsum_lim : ∀ z : V,
      Tendsto
        (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ W.residualOrder * W.boltzmannGenFun z s)
        (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
        (𝓝 (W.boltzmannLimitVec z)) := by
    intro z
    have hfin : Tendsto
        (fun s : ℝ ↦ ∑ y : V, (1 - W.spectralRadius * s) ^ W.residualOrder * W.growthMatrix s z y)
        (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
        (𝓝 (∑ y : V, W.residualMatrix z y)) :=
      tendsto_finsetSum Finset.univ fun y _ ↦ tendsto_pow_sub_mul_growthMatrix_entry hρ z y
    rw [← boltzmannLimitVec_apply] at hfin
    refine hfin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_lt : s * W.spectralRadius < 1 := by
      have h := mul_lt_mul_of_pos_right hs.2 hρ
      rwa [inv_mul_cancel₀ hρ.ne'] at h
    rw [boltzmannGenFun_eq_sum_growthMatrix W z hs.1.le hs_lt, Finset.mul_sum]
  have hpow_lim : Tendsto (fun s : ℝ ↦ s ^ u.1.length)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
      (𝓝 (W.spectralRadius ^ (-(u.1.length : ℤ)))) := by
    have hc : Continuous fun s : ℝ ↦ s ^ u.1.length := continuous_pow u.1.length
    simpa [_root_.zpow_neg, zpow_natCast, inv_pow] using
      (hc.continuousAt (x := W.spectralRadius⁻¹)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun s : ℝ ↦ u.1.pathWeight * s ^ u.1.length *
        (((1 - W.spectralRadius * s) ^ W.residualOrder * W.boltzmannGenFun u.1.final s) /
          ((1 - W.spectralRadius * s) ^ W.residualOrder * W.boltzmannGenFun x₀ s)))
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
      (𝓝 (W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
        (W.boltzmannLimitVec u.1.final / W.boltzmannLimitVec x₀))) := by
    have hq := ((tendsto_const_nhds (x := u.1.pathWeight)).mul hpow_lim).mul
      ((hsum_lim u.1.final).div (hsum_lim x₀) hx₀_pos.ne')
    simpa [mul_comm, mul_left_comm, mul_assoc] using hq
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_lt : s * W.spectralRadius < 1 := by
    have h := mul_lt_mul_of_pos_right hs.2 hρ
    rwa [inv_mul_cancel₀ hρ.ne'] at h
  have hfac_ne : (1 - W.spectralRadius * s) ^ W.residualOrder ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr (by linarith))
  rw [boltzmannMeasure_upCylinder W x₀ hs.1.le (hγ.symm ▸ hs_lt) u,
    mul_div_mul_left _ _ hfac_ne]

/-- **Theorem 5.2 (`thr:7`, eq. (25))**: when `ρ(W) > 0` and all vertices are accessible from `x₀`,
the Boltzmann distributions `boltzmannProbMeasure x₀ s` converge weakly as `s → ρ(W)⁻¹⁻` to the
pushforward of `boltzmannLimitCocycleMeasure` on `W.spannedUmbrella x₀`. -/
theorem tendsto_boltzmannMeasure_of_accessible [Fintype V] [DecidableEq V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {x₀ : V} (hacc : ∀ y : V, W.HasAccess x₀ y) :
    let hx₀ : x₀ ∈ W.spannedUmbrellaVertices x₀ :=
      (mem_spannedUmbrellaVertices_of_forall_hasAccess hρ hacc x₀).2
    Tendsto (W.boltzmannProbMeasure x₀)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
      (𝓝 ((W.boltzmannLimitCocycleMeasure hρ x₀ hacc ⟨x₀, hx₀⟩).map
        (ofInfPath ∘ spannedUmbrellaToInfPath W x₀ ⟨x₀, hx₀⟩))) := by
  intro hx₀
  have hγ : W.gamma x₀ = W.spectralRadius := gamma_eq_spectralRadius_of_forall_hasAccess hacc
  let f : InfPathFrom (W.spannedUmbrella x₀) ⟨x₀, hx₀⟩ → PathSpace W x₀ :=
    ofInfPath ∘ spannedUmbrellaToInfPath W x₀ ⟨x₀, hx₀⟩
  have hf_meas : Measurable f :=
    measurable_ofInfPath.comp (measurable_spannedUmbrellaToInfPath W x₀ ⟨x₀, hx₀⟩)
  let ν : ProbabilityMeasure (PathSpace W x₀) :=
    (W.boltzmannLimitCocycleMeasure hρ x₀ hacc ⟨x₀, hx₀⟩).map f
  rw [tendsto_probabilityMeasure_pathSpace_iff]
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · have hup := tendsto_boltzmannMeasure_upCylinder hρ hacc u
    have hν_eq : (ν : Measure (PathSpace W x₀)).real (UpCylinder u) =
        W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
          (W.boltzmannLimitVec u.1.final / W.boltzmannLimitVec x₀) := by
      rw [ProbabilityMeasure.toMeasure_map,
        map_measureReal_apply hf_meas (measurableSet_upCylinder u)]
      change (W.boltzmannLimitCocycleMeasure hρ x₀ hacc ⟨x₀, hx₀⟩ :
          Measure (InfPathFrom (W.spannedUmbrella x₀) ⟨x₀, hx₀⟩)).real
            (spannedUmbrellaToInfPath W x₀ ⟨x₀, hx₀⟩ ⁻¹' (ofInfPath ⁻¹' UpCylinder u)) = _
      rw [preimage_ofInfPath_upCylinder u]
      by_cases hfin : u.1.final ∈ W.spannedUmbrellaVertices x₀
      · rw [preimage_spannedUmbrellaToInfPath_upInfCylinder_of_mem hx₀ u hfin,
          boltzmannLimitCocycleMeasure_upInfCylinder,
          liftFinPathToSpannedUmbrella_length, liftFinPathToSpannedUmbrella_final,
          liftFinPathToSpannedUmbrella_pathWeight]
      · rw [preimage_spannedUmbrellaToInfPath_upInfCylinder_of_notMem hx₀ u hfin,
          measureReal_empty]
        have hz0 : W.boltzmannLimitVec u.1.final = 0 := le_antisymm
          (not_lt.mp ((boltzmannLimitVec_pos_iff hρ hacc u.1.final).not.mpr hfin))
          (boltzmannLimitVec_nonneg hρ u.1.final)
        rw [hz0, zero_div, mul_zero]
    rw [hν_eq]
    refine hup.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_lt : s * W.gamma x₀ < 1 := by
      rw [hγ]
      have h := mul_lt_mul_of_pos_right hs.2 hρ
      rwa [inv_mul_cancel₀ hρ.ne'] at h
    rw [coe_boltzmannProbMeasure W x₀ hs.1.le hs_lt]
  · have hν_sing : (ν : Measure (PathSpace W x₀)).real {ofFinPath u} = 0 := by
      rw [ProbabilityMeasure.toMeasure_map,
        map_measureReal_apply hf_meas (isClopen_singleton_ofFinPath u).isClosed.measurableSet]
      change (W.boltzmannLimitCocycleMeasure hρ x₀ hacc ⟨x₀, hx₀⟩ :
          Measure (InfPathFrom (W.spannedUmbrella x₀) ⟨x₀, hx₀⟩)).real
            (spannedUmbrellaToInfPath W x₀ ⟨x₀, hx₀⟩ ⁻¹'
              (ofInfPath ⁻¹' ({ofFinPath u} : Set (PathSpace W x₀)))) = 0
      rw [preimage_ofInfPath_singleton_eq_empty u, Set.preimage_empty, measureReal_empty]
    rw [hν_sing]
    have hx₀_pos : 0 < W.boltzmannLimitVec x₀ :=
      (boltzmannLimitVec_pos_iff hρ hacc x₀).mpr hx₀
    have hnum_lim : Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ W.residualOrder *
          (u.1.pathWeight * s ^ u.1.length))
        (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ W.residualOrder)
          (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 0) := by
        have hc : Continuous fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ W.residualOrder :=
          (continuous_const.sub (continuous_const.mul continuous_id)).pow W.residualOrder
        have hord := (residualOrder_pos hρ).ne'
        simpa [mul_inv_cancel₀ hρ.ne', zero_pow hord] using
          (hc.continuousAt (x := W.spectralRadius⁻¹)).tendsto.mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun s : ℝ ↦ u.1.pathWeight * s ^ u.1.length)
          (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
          (𝓝 (u.1.pathWeight * (W.spectralRadius⁻¹) ^ u.1.length)) := by
        have hc : Continuous fun s : ℝ ↦ u.1.pathWeight * s ^ u.1.length :=
          continuous_const.mul (continuous_pow u.1.length)
        exact (hc.continuousAt (x := W.spectralRadius⁻¹)).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0.mul h1
    have hden_lim : Tendsto
        (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ W.residualOrder * W.boltzmannGenFun x₀ s)
        (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
        (𝓝 (W.boltzmannLimitVec x₀)) := by
      have hfin : Tendsto
          (fun s : ℝ ↦ ∑ y : V,
            (1 - W.spectralRadius * s) ^ W.residualOrder * W.growthMatrix s x₀ y)
          (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
          (𝓝 (∑ y : V, W.residualMatrix x₀ y)) :=
        tendsto_finsetSum Finset.univ fun y _ ↦ tendsto_pow_sub_mul_growthMatrix_entry hρ x₀ y
      rw [← boltzmannLimitVec_apply] at hfin
      refine hfin.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs_lt : s * W.spectralRadius < 1 := by
        have h := mul_lt_mul_of_pos_right hs.2 hρ
        rwa [inv_mul_cancel₀ hρ.ne'] at h
      rw [boltzmannGenFun_eq_sum_growthMatrix W x₀ hs.1.le hs_lt, Finset.mul_sum]
    have hquot : Tendsto
        (fun s : ℝ ↦ ((1 - W.spectralRadius * s) ^ W.residualOrder *
            (u.1.pathWeight * s ^ u.1.length)) /
          ((1 - W.spectralRadius * s) ^ W.residualOrder * W.boltzmannGenFun x₀ s))
        (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 0) := by
      simpa only [Pi.div_def, zero_div] using hnum_lim.div hden_lim hx₀_pos.ne'
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_lt : s * W.spectralRadius < 1 := by
      have h := mul_lt_mul_of_pos_right hs.2 hρ
      rwa [inv_mul_cancel₀ hρ.ne'] at h
    have hfac_ne : (1 - W.spectralRadius * s) ^ W.residualOrder ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr (by linarith))
    rw [coe_boltzmannProbMeasure W x₀ hs.1.le (hγ.symm ▸ hs_lt),
      boltzmannMeasure_singleton W x₀ hs.1.le (hγ.symm ▸ hs_lt) u,
      mul_div_mul_left _ _ hfac_ne, div_eq_inv_mul]

end BoltzmannConvergence

/-! ### 3. Remark 5.3 (`rem:2`): General `γ(x₀) > 0` and empty `InfPathFrom` when `γ(x₀) = 0` -/

section GeneralGamma

variable {V : Type*}

private theorem matrix_pow_nonneg_of_nonneg [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ x y : V, 0 ≤ A x y) (k : ℕ) (x y : V) : 0 ≤ (A ^ k) x y := by
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih x z) (hA z y)

private theorem pow_diag_ge_pow_of_nonneg [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ x y : V, 0 ≤ A x y) {p : ℕ} (y : V) (m : ℕ) :
    ((A ^ p) y y) ^ m ≤ (A ^ (m * p)) y y := by
  have hAp : ∀ a b : V, 0 ≤ (A ^ p) a b := matrix_pow_nonneg_of_nonneg hA p
  have hpow_ge : ∀ k : ℕ, ((A ^ p) y y) ^ k ≤ ((A ^ p) ^ k) y y := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply]
      have hterm := Finset.single_le_sum (f := fun z : V ↦ ((A ^ p) ^ k) y z * (A ^ p) z y)
        (fun z _ ↦ mul_nonneg (matrix_pow_nonneg_of_nonneg hAp k y z) (hAp z y))
        (Finset.mem_univ y)
      exact le_trans (mul_le_mul_of_nonneg_right ih (hAp y y)) hterm
  simpa [mul_comm m p, pow_mul] using hpow_ge m

/-- **Remark 5.3 (`rem:2`)**: if `W.gamma x₀ = 0`, there are no infinite paths starting at `x₀`. -/
theorem isEmpty_infPathFrom_of_gamma_eq_zero [Fintype V] {W : WeightedDigraph V} (x₀ : V)
    (hγ : W.gamma x₀ = 0) : IsEmpty (InfPathFrom W x₀) := by
  classical
  refine ⟨fun ω ↦ ?_⟩
  let _ : Fintype (W.accessibleVertices x₀) := Fintype.ofFinite _
  let Wx := W.subdigraph (W.accessibleVertices x₀)
  have hω_acc : ∀ k : ℕ, ω.1 k ∈ W.accessibleVertices x₀ := fun k ↦ by
    rw [W.mem_accessibleVertices_iff]
    induction k with
    | zero => rw [ω.2.1]; exact W.hasAccess_refl x₀
    | succ m ih => exact ih.trans (W.hasAccess_of_edge (ω.2.2 m))
  let n := Fintype.card (W.accessibleVertices x₀)
  have hcard : Fintype.card (W.accessibleVertices x₀) < Fintype.card (Fin (n + 1)) := by
    simp [n]
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) ↦
      (⟨ω.1 k.1, hω_acc k.1⟩ : W.accessibleVertices x₀)) hcard
  have hval_ne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  wlog hij_lt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm heq.symm hval_ne.symm (by omega)
  let p := j.1 - i.1
  have hp_pos : 0 < p := Nat.sub_pos_of_lt hij_lt
  let y : W.accessibleVertices x₀ := ⟨ω.1 i.1, hω_acc i.1⟩
  let u : FinPathBetweenLen Wx y y p :=
    ⟨{ length := p
       vertex := fun t ↦ ⟨ω.1 (i.1 + t.1), hω_acc (i.1 + t.1)⟩
       isEdge := fun t ↦ ((Wx.edge_iff _ _).mpr <| by
         simpa [Wx, subdigraph_weight, Nat.add_assoc] using
           (W.edge_iff _ _).mp (ω.2.2 (i.1 + t.1))) },
     (FinPath.initial_def _).trans rfl,
     Subtype.ext (by
       simp only [FinPath.final_def, Fin.val_last, y, p, Nat.add_sub_cancel' hij_lt.le]
       exact (congrArg Subtype.val heq).symm),
     rfl⟩
  have hpos : 0 < (Wx.adjMatrix ^ p) y y := by
    rw [← pathWeightSumBetween_eq_pow_adjMatrix]
    let _ : Fintype (FinPathBetweenLen Wx y y p) :=
      Fintype.ofEquiv _ (finPathBetweenLenEquiv Wx y y p).symm
    rw [pathWeightSumBetween_def, tsum_fintype]
    exact lt_of_lt_of_le u.1.pathWeight_pos
      (Finset.single_le_sum (fun v _ ↦ v.1.pathWeight_nonneg) (Finset.mem_univ u))
  let c := (Wx.adjMatrix ^ p) y y
  let s : ℝ := max 1 (2 / c)
  have hs0 : 0 ≤ s := le_trans zero_le_one (le_max_left 1 (2 / c))
  have hs1 : 1 ≤ s := le_max_left 1 (2 / c)
  have hWx_sr : Wx.spectralRadius = 0 := by
    rw [W.gamma_def x₀] at hγ
    convert hγ
  have hs_lt : s * Wx.spectralRadius < 1 := by simp [hWx_sr]
  have hsum := Wx.summable_growthMatrix hs0 hs_lt
  have htend : Tendsto (fun k : ℕ ↦ (s ^ k • (Wx.adjMatrix ^ k)) y y) atTop (𝓝 0) :=
    ((Pi.summable.mp ((Pi.summable.mp hsum) y)) y).tendsto_cofinite_zero.mono_left
      Nat.cofinite_eq_atTop.symm.le
  have hmul_tend : Tendsto (fun m : ℕ ↦ m * p) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by
      calc N ≤ m := hm
        _ = m * 1 := (mul_one m).symm
        _ ≤ m * p := Nat.mul_le_mul_left m hp_pos⟩
  have hsub := htend.comp hmul_tend
  have hge_one : ∀ m : ℕ, 1 ≤ (s ^ (m * p) • (Wx.adjMatrix ^ (m * p))) y y := fun m ↦ by
    have hsp : s ≤ s ^ p := by
      simpa using pow_le_pow_right₀ hs1 hp_pos
    have hsc : 2 ≤ s ^ p * c := by
      have hc2 : 2 / c ≤ s := le_max_right 1 (2 / c)
      calc (2 : ℝ) = (2 / c) * c := (div_mul_cancel₀ 2 hpos.ne').symm
        _ ≤ s * c := mul_le_mul_of_nonneg_right hc2 hpos.le
        _ ≤ s ^ p * c := mul_le_mul_of_nonneg_right hsp hpos.le
    have hpow2 : (1 : ℝ) ≤ (s ^ p * c) ^ m := one_le_pow₀ (by linarith)
    calc (1 : ℝ) ≤ (s ^ p * c) ^ m := hpow2
      _ = (s ^ p) ^ m * c ^ m := mul_pow _ _ m
      _ = s ^ (m * p) * c ^ m := by rw [← pow_mul, mul_comm p m]
      _ ≤ s ^ (m * p) * (Wx.adjMatrix ^ (m * p)) y y :=
          mul_le_mul_of_nonneg_left (pow_diag_ge_pow_of_nonneg Wx.adjMatrix_nonneg y m)
            (pow_nonneg hs0 _)
      _ = (s ^ (m * p) • (Wx.adjMatrix ^ (m * p))) y y := by simp
  have hlim_ge : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto hsub (Filter.Eventually.of_forall hge_one)
  linarith

private def accessibleSubFinPathFrom {W : WeightedDigraph V} {x₀ z : V}
    (hz : z ∈ W.accessibleVertices x₀) :
    FinPathFrom W z ≃ FinPathFrom (W.subdigraph (W.accessibleVertices x₀)) ⟨z, hz⟩ where
  toFun u :=
    ⟨{ length := u.1.length
       vertex := fun i ↦ ⟨u.1.vertex i, by
         rw [W.mem_accessibleVertices_iff]
         have hxz : W.HasAccess x₀ z := (W.mem_accessibleVertices_iff x₀ z).mp hz
         have hzi : W.HasAccess z (u.1.vertex i) := by
           have := finPath_initial_hasAccess_vertex u.1 i
           rwa [u.2] at this
         exact hxz.trans hzi⟩
       isEdge := fun i ↦ ((W.subdigraph (W.accessibleVertices x₀)).edge_iff _ _).mpr <| by
         simpa [subdigraph_weight] using (W.edge_iff _ _).mp (u.1.isEdge i) },
     (FinPath.initial_def _).trans (Subtype.ext ((FinPath.initial_def u.1).symm.trans u.2))⟩
  invFun u :=
    ⟨{ length := u.1.length
       vertex := fun i ↦ (u.1.vertex i).1
       isEdge := fun i ↦ (W.edge_iff _ _).mpr <| by
         simpa [subdigraph_weight] using
           ((W.subdigraph (W.accessibleVertices x₀)).edge_iff _ _).mp (u.1.isEdge i) },
     (FinPath.initial_def _).trans
       (congrArg Subtype.val ((FinPath.initial_def u.1).symm.trans u.2))⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl

private theorem boltzmannGenFun_eq_subdigraph_accessible (W : WeightedDigraph V)
    {x₀ z : V} (hz : z ∈ W.accessibleVertices x₀) (s : ℝ) :
    W.boltzmannGenFun z s =
      (W.subdigraph (W.accessibleVertices x₀)).boltzmannGenFun ⟨z, hz⟩ s := by
  rw [W.boltzmannGenFun_def, boltzmannGenFun_def,
    ← (accessibleSubFinPathFrom hz).symm.tsum_eq]
  refine tsum_congr fun u ↦ ?_
  simp [accessibleSubFinPathFrom, FinPath.pathWeight_def]

/-- **Remark 5.3 (`rem:2`)**: for any vertex `x₀` with `0 < W.gamma x₀`, without assuming all
vertices of `W` are accessible from `x₀`, `W.boltzmannProbMeasure x₀ s` converges weakly as
`s → (W.gamma x₀)⁻¹⁻` to the pushforward of a complete cocycle measure on
`W.spannedUmbrella x₀`. -/
theorem tendsto_boltzmannMeasure_of_gamma_pos [Fintype V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] {W : WeightedDigraph V}
    {x₀ : V} (hγ : 0 < W.gamma x₀) :
    ∃ μ : (x : W.spannedUmbrellaVertices x₀) →
        ProbabilityMeasure (InfPathFrom (W.spannedUmbrella x₀) x),
      (W.spannedUmbrella x₀).IsCompleteCocycleMeasure μ ∧
        Tendsto (W.boltzmannProbMeasure x₀)
          (nhdsWithin (W.gamma x₀)⁻¹ (Set.Ioo 0 (W.gamma x₀)⁻¹))
          (𝓝 ((μ ⟨x₀, W.self_mem_spannedUmbrellaVertices x₀ hγ⟩).map
            (ofInfPath ∘ spannedUmbrellaToInfPath W x₀
              ⟨x₀, W.self_mem_spannedUmbrellaVertices x₀ hγ⟩))) := by
  classical
  let _ : Fintype (W.accessibleVertices x₀) := Fintype.ofFinite _
  let _ : Fintype (W.spannedUmbrellaVertices x₀) := Fintype.ofFinite _
  let _ : BorelSpace (W.accessibleVertices x₀) := borelSpace_subtype_of_discrete _
  let _ : BorelSpace (W.spannedUmbrellaVertices x₀) := borelSpace_subtype_of_discrete _
  let Wx := W.subdigraph (W.accessibleVertices x₀)
  let x₀' : W.accessibleVertices x₀ := ⟨x₀, W.self_mem_accessibleVertices x₀⟩
  have hWx_sr_eq : Wx.spectralRadius = W.gamma x₀ := by
    rw [W.gamma_def x₀]
    congr 1
    exact Subsingleton.elim _ _
  have hWx_ρ : 0 < Wx.spectralRadius := hWx_sr_eq.symm ▸ hγ
  have hWx_acc : ∀ y : W.accessibleVertices x₀, Wx.HasAccess x₀' y := fun y ↦
    (hasAccess_subdigraph_of_isFinalSet (W.isFinalSet_accessibleVertices x₀)).mpr
      ((W.mem_accessibleVertices_iff x₀ y.1).mp y.2)
  have hU_sr : (W.spannedUmbrella x₀).spectralRadius = W.gamma x₀ :=
    spannedUmbrella_spectralRadius x₀ hγ
  have hU_ρ : 0 < (W.spannedUmbrella x₀).spectralRadius := hU_sr.symm ▸ hγ
  have hx₀_U : x₀ ∈ W.spannedUmbrellaVertices x₀ := W.self_mem_spannedUmbrellaVertices x₀ hγ
  have hy_acc : ∀ y : W.spannedUmbrellaVertices x₀, y.1 ∈ W.accessibleVertices x₀ := fun y ↦
    (W.mem_accessibleVertices_iff x₀ y.1).mpr
      ((mem_spannedUmbrellaVertices_iff W x₀ y.1).mp y.2).1
  let eAcc : Wx.accessibleVertices x₀' ≃ W.accessibleVertices x₀ :=
    ⟨fun a ↦ a.1, fun b ↦ ⟨b, (Wx.mem_accessibleVertices_iff x₀' b).mpr (hWx_acc b)⟩,
     fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  have heAcc : ∀ a b : Wx.accessibleVertices x₀',
      (Wx.subdigraph (Wx.accessibleVertices x₀')).weight a b = Wx.weight (eAcc a) (eAcc b) := by
    intro a b; simp [eAcc, Wx, subdigraph_weight]
  have hdom_iff : ∀ y : W.accessibleVertices x₀,
      y ∈ Wx.spannedUmbrellaVertices x₀' ↔ y ∈ Wx.dominantAccessVertices := fun y ↦ by
    rw [mem_spannedUmbrellaVertices_iff]
    constructor
    · rintro ⟨_, hdom⟩
      exact (dominantAccessVertices_equiv eAcc heAcc _).mp hdom
    · intro hdom
      exact ⟨hWx_acc y, (dominantAccessVertices_equiv eAcc heAcc _).mpr hdom⟩
  let eU : W.spannedUmbrellaVertices x₀ ≃ Wx.spannedUmbrellaVertices x₀' :=
    ⟨fun y ↦ ⟨⟨y.1, hy_acc y⟩, (hdom_iff ⟨y.1, hy_acc y⟩).mpr (by
        convert ((mem_spannedUmbrellaVertices_iff W x₀ y.1).mp y.2).2)⟩,
     fun z ↦ ⟨z.1.1, (mem_spannedUmbrellaVertices_iff W x₀ z.1.1).mpr
        ⟨(W.mem_accessibleVertices_iff x₀ z.1.1).mp z.1.2, by
          convert (hdom_iff z.1).mp z.2⟩⟩,
     fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
  let rU : W.spannedUmbrellaVertices x₀ → ℝ := fun y ↦ Wx.boltzmannLimitVec ⟨y.1, hy_acc y⟩
  have hrU_pos : ∀ y : W.spannedUmbrellaVertices x₀, 0 < rU y := fun y ↦
    (boltzmannLimitVec_pos_iff hWx_ρ hWx_acc ⟨y.1, hy_acc y⟩).mpr (eU y).2
  have hrU_eig : (W.spannedUmbrella x₀).adjMatrix *ᵥ rU =
      (W.spannedUmbrella x₀).spectralRadius • rU := by
    have hWx_eig := spannedUmbrella_adjMatrix_mulVec_boltzmannLimitVec hWx_ρ hWx_acc
    ext y
    have hy := congrFun hWx_eig (eU y)
    rw [hU_sr, ← hWx_sr_eq]
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, spannedUmbrella_def,
      subdigraph_weight, Pi.smul_apply, smul_eq_mul] at hy ⊢
    refine (Fintype.sum_equiv eU
      (fun z ↦ W.weight y.1 z.1 * rU z)
      (fun z ↦ Wx.weight (eU y).1 z.1 * Wx.boltzmannLimitVec z.1)
      fun z ↦ by simp [Wx, eU, rU, subdigraph_weight]).trans hy
  let μ := (W.spannedUmbrella x₀).completeCocycleMeasureOfEigenvector hU_ρ rU hrU_pos hrU_eig
  refine ⟨μ, isCompleteCocycleMeasure_completeCocycleMeasureOfEigenvector hU_ρ hrU_pos hrU_eig,
    ?_⟩
  let f : InfPathFrom (W.spannedUmbrella x₀) ⟨x₀, hx₀_U⟩ → PathSpace W x₀ :=
    ofInfPath ∘ spannedUmbrellaToInfPath W x₀ ⟨x₀, hx₀_U⟩
  have hf_meas : Measurable f :=
    measurable_ofInfPath.comp (measurable_spannedUmbrellaToInfPath W x₀ ⟨x₀, hx₀_U⟩)
  let ν : ProbabilityMeasure (PathSpace W x₀) := (μ ⟨x₀, hx₀_U⟩).map f
  change Tendsto (W.boltzmannProbMeasure x₀)
    (nhdsWithin (W.gamma x₀)⁻¹ (Set.Ioo 0 (W.gamma x₀)⁻¹)) (𝓝 ν)
  rw [tendsto_probabilityMeasure_pathSpace_iff]
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · let u' : FinPathFrom Wx x₀' := accessibleSubFinPathFrom (W.self_mem_accessibleVertices x₀) u
    have hu'_len : u'.1.length = u.1.length := rfl
    have hu'_wt : u'.1.pathWeight = u.1.pathWeight := by
      simp [u', accessibleSubFinPathFrom, FinPath.pathWeight_def, Wx]
    have hu'_fin : u'.1.final.1 = u.1.final :=
      (congrArg Subtype.val (FinPath.final_def u'.1)).trans (FinPath.final_def u.1).symm
    have hup' := tendsto_boltzmannMeasure_upCylinder hWx_ρ hWx_acc u'
    rw [hWx_sr_eq, hu'_len, hu'_wt] at hup'
    have hν_eq : (ν : Measure (PathSpace W x₀)).real (UpCylinder u) =
        (W.gamma x₀) ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
          (Wx.boltzmannLimitVec u'.1.final / Wx.boltzmannLimitVec x₀') := by
      rw [ProbabilityMeasure.toMeasure_map,
        map_measureReal_apply hf_meas (measurableSet_upCylinder u)]
      change (μ ⟨x₀, hx₀_U⟩ :
          Measure (InfPathFrom (W.spannedUmbrella x₀) ⟨x₀, hx₀_U⟩)).real
            (spannedUmbrellaToInfPath W x₀ ⟨x₀, hx₀_U⟩ ⁻¹' (ofInfPath ⁻¹' UpCylinder u)) = _
      rw [preimage_ofInfPath_upCylinder u]
      by_cases hfin : u.1.final ∈ W.spannedUmbrellaVertices x₀
      · rw [preimage_spannedUmbrellaToInfPath_upInfCylinder_of_mem hx₀_U u hfin]
        dsimp only [μ]
        rw [completeCocycleMeasureOfEigenvector_upInfCylinder, hU_sr,
          liftFinPathToSpannedUmbrella_length, liftFinPathToSpannedUmbrella_pathWeight]
        dsimp only [rU]
        have hfin_eq : (⟨(liftFinPathToSpannedUmbrella hx₀_U u hfin).1.final.1,
            hy_acc (liftFinPathToSpannedUmbrella hx₀_U u hfin).1.final⟩ :
              W.accessibleVertices x₀) = u'.1.final :=
          Subtype.ext ((liftFinPathToSpannedUmbrella_final hx₀_U u hfin).trans hu'_fin.symm)
        have hx₀_eq : (⟨x₀, hy_acc ⟨x₀, hx₀_U⟩⟩ : W.accessibleVertices x₀) = x₀' := rfl
        rw [hfin_eq, hx₀_eq]
      · rw [preimage_spannedUmbrellaToInfPath_upInfCylinder_of_notMem hx₀_U u hfin,
          measureReal_empty]
        have hnot : u'.1.final ∉ Wx.spannedUmbrellaVertices x₀' := fun hmem ↦ by
          apply hfin
          rw [← hu'_fin, mem_spannedUmbrellaVertices_iff]
          refine ⟨(W.mem_accessibleVertices_iff x₀ u'.1.final.1).mp u'.1.final.2, ?_⟩
          convert (hdom_iff u'.1.final).mp hmem
        have hz0 : Wx.boltzmannLimitVec u'.1.final = 0 := le_antisymm
          (not_lt.mp ((boltzmannLimitVec_pos_iff hWx_ρ hWx_acc u'.1.final).not.mpr hnot))
          (boltzmannLimitVec_nonneg hWx_ρ u'.1.final)
        rw [hz0, zero_div, mul_zero]
    rw [hν_eq]
    refine hup'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_lt : s * W.gamma x₀ < 1 := by
      have h := mul_lt_mul_of_pos_right hs.2 hγ
      rwa [inv_mul_cancel₀ hγ.ne'] at h
    have hs_lt' : s * Wx.gamma x₀' < 1 := by
      rwa [gamma_eq_spectralRadius_of_forall_hasAccess hWx_acc, hWx_sr_eq]
    rw [coe_boltzmannProbMeasure W x₀ hs.1.le hs_lt,
      boltzmannMeasure_upCylinder W x₀ hs.1.le hs_lt u,
      boltzmannMeasure_upCylinder Wx x₀' hs.1.le hs_lt' u',
      ← hu'_fin,
      boltzmannGenFun_eq_subdigraph_accessible W (W.self_mem_accessibleVertices x₀) s,
      boltzmannGenFun_eq_subdigraph_accessible W u'.1.final.2 s,
      hu'_len, hu'_wt]
  · have hν_sing : (ν : Measure (PathSpace W x₀)).real {ofFinPath u} = 0 := by
      rw [ProbabilityMeasure.toMeasure_map,
        map_measureReal_apply hf_meas (isClopen_singleton_ofFinPath u).isClosed.measurableSet]
      change (μ ⟨x₀, hx₀_U⟩ :
          Measure (InfPathFrom (W.spannedUmbrella x₀) ⟨x₀, hx₀_U⟩)).real
            (spannedUmbrellaToInfPath W x₀ ⟨x₀, hx₀_U⟩ ⁻¹'
              (ofInfPath ⁻¹' ({ofFinPath u} : Set (PathSpace W x₀)))) = 0
      rw [preimage_ofInfPath_singleton_eq_empty u, Set.preimage_empty, measureReal_empty]
    rw [hν_sing]
    have hx₀'_pos : 0 < Wx.boltzmannLimitVec x₀' :=
      (boltzmannLimitVec_pos_iff hWx_ρ hWx_acc x₀').mpr
        (mem_spannedUmbrellaVertices_of_forall_hasAccess hWx_ρ hWx_acc x₀').2
    have hnum_lim : Tendsto (fun s : ℝ ↦ (1 - W.gamma x₀ * s) ^ Wx.residualOrder *
          (u.1.pathWeight * s ^ u.1.length))
        (nhdsWithin (W.gamma x₀)⁻¹ (Set.Ioo 0 (W.gamma x₀)⁻¹)) (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ ↦ (1 - W.gamma x₀ * s) ^ Wx.residualOrder)
          (nhdsWithin (W.gamma x₀)⁻¹ (Set.Ioo 0 (W.gamma x₀)⁻¹)) (𝓝 0) := by
        have hc : Continuous fun s : ℝ ↦ (1 - W.gamma x₀ * s) ^ Wx.residualOrder :=
          (continuous_const.sub (continuous_const.mul continuous_id)).pow Wx.residualOrder
        have hord := (residualOrder_pos hWx_ρ).ne'
        simpa [mul_inv_cancel₀ hγ.ne', zero_pow hord] using
          (hc.continuousAt (x := (W.gamma x₀)⁻¹)).tendsto.mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun s : ℝ ↦ u.1.pathWeight * s ^ u.1.length)
          (nhdsWithin (W.gamma x₀)⁻¹ (Set.Ioo 0 (W.gamma x₀)⁻¹))
          (𝓝 (u.1.pathWeight * ((W.gamma x₀)⁻¹) ^ u.1.length)) := by
        have hc : Continuous fun s : ℝ ↦ u.1.pathWeight * s ^ u.1.length :=
          continuous_const.mul (continuous_pow u.1.length)
        exact (hc.continuousAt (x := (W.gamma x₀)⁻¹)).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0.mul h1
    have hden_lim : Tendsto
        (fun s : ℝ ↦ (1 - W.gamma x₀ * s) ^ Wx.residualOrder * W.boltzmannGenFun x₀ s)
        (nhdsWithin (W.gamma x₀)⁻¹ (Set.Ioo 0 (W.gamma x₀)⁻¹))
        (𝓝 (Wx.boltzmannLimitVec x₀')) := by
      have hfin : Tendsto
          (fun s : ℝ ↦ ∑ y : W.accessibleVertices x₀,
            (1 - Wx.spectralRadius * s) ^ Wx.residualOrder * Wx.growthMatrix s x₀' y)
          (nhdsWithin Wx.spectralRadius⁻¹ (Set.Ioo 0 Wx.spectralRadius⁻¹))
          (𝓝 (∑ y : W.accessibleVertices x₀, Wx.residualMatrix x₀' y)) :=
        tendsto_finsetSum Finset.univ fun y _ ↦ tendsto_pow_sub_mul_growthMatrix_entry hWx_ρ x₀' y
      rw [← boltzmannLimitVec_apply, hWx_sr_eq] at hfin
      refine hfin.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs_lt : s * Wx.spectralRadius < 1 := by
        rw [hWx_sr_eq]
        have h := mul_lt_mul_of_pos_right hs.2 hγ
        rwa [inv_mul_cancel₀ hγ.ne'] at h
      rw [boltzmannGenFun_eq_subdigraph_accessible W (W.self_mem_accessibleVertices x₀) s,
        boltzmannGenFun_eq_sum_growthMatrix Wx x₀' hs.1.le hs_lt, Finset.mul_sum]
    have hquot : Tendsto
        (fun s : ℝ ↦ ((1 - W.gamma x₀ * s) ^ Wx.residualOrder *
            (u.1.pathWeight * s ^ u.1.length)) /
          ((1 - W.gamma x₀ * s) ^ Wx.residualOrder * W.boltzmannGenFun x₀ s))
        (nhdsWithin (W.gamma x₀)⁻¹ (Set.Ioo 0 (W.gamma x₀)⁻¹)) (𝓝 0) := by
      simpa only [Pi.div_def, zero_div] using hnum_lim.div hden_lim hx₀'_pos.ne'
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_lt : s * W.gamma x₀ < 1 := by
      have h := mul_lt_mul_of_pos_right hs.2 hγ
      rwa [inv_mul_cancel₀ hγ.ne'] at h
    have hfac_ne : (1 - W.gamma x₀ * s) ^ Wx.residualOrder ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr (by linarith))
    rw [coe_boltzmannProbMeasure W x₀ hs.1.le hs_lt,
      boltzmannMeasure_singleton W x₀ hs.1.le hs_lt u,
      mul_div_mul_left _ _ hfac_ne, div_eq_inv_mul]

end GeneralGamma

end WeightedDigraph

end Papers.arxiv_2410_01863
