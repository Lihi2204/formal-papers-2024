module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Byard, Brian Cai, Nathan P.
   Jones, Lucy H. Vuong, David N. Yetter, "On Profinite Quandles", arXiv:2406.15387v1,
   https://arxiv.org/abs/2406.15387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Group.Quotient
public import Papers.arxiv_2406_15387.Basic
public import Papers.arxiv_2406_15387.Constructions
public import Papers.arxiv_2406_15387.InverseSystem
public import Papers.arxiv_2406_15387.ProfiniteInn

import Mathlib.Tactic.Group

/-!
# Algebraically Connected Profinite Quandles and Right Coset Characterizations

Formalization of the general theory of (profinitely) algebraically connected profinite quandles and
profinite right coset quandles from Section 5 of Byard, Cai, Jones, Vuong, and Yetter, *On
Profinite Quandles* (`arXiv:2406.15387v1`), proved in Lean under standard Lean axioms.

## Main declarations

- `topologicallyGenerates_of_closure_eq_top`, `TopologicallyGenerates.mono`,
  `TopologicallyGenerates.image_of_continuous_denseRange`,
  `TopologicallyGenerates.image_of_continuous_surjective`: topological generation API.
- `profiniteInnStabilizer`, `isClosed_profiniteInnStabilizer`,
  `isProfiniteGroup_profiniteInnStabilizer`, `profiniteInnStabilizer_ne_top_of_nontrivial`,
  `profiniteRightCosetEquivConnected`, `profiniteRightCosetHomeomorphConnected`: closed profinite
  stabilizer subgroups and equivariant right-coset homeomorphism.
- `topologicallyGenerates_profiniteSymmInn_of_isProfinitelyConnected`,
  `eq_profiniteSymmInn_of_forall_rProfiniteInnSmul`,
  `profiniteSymmInn_rProfiniteInnSmul_of_injective`, `profiniteInnAugmentedQuandle`,
  `isCentralInSubgroup_profiniteSymmInn_of_injective`,
  `profiniteConnected_characterization_of_injective`, `profiniteRightCosetTopQuandleEquiv`:
  unconditional symmetry topological generation and faithful-action coset characterization.
- `rDiagramInnSmul_ext`, `ker_profiniteInnToDiagramOfEquiv_eq`,
  `profiniteInnEffectiveQuotientEquivDiagram`, `diagramSymmInn`, `diagramInnStabilizer`,
  `diagramSymmInn_rDiagramInnSmul`, `diagramConnected_characterization`,
  `diagramRightCosetTopQuandleEquiv`: faithfulness of `ProfiniteInnDiagram`, isomorphism with the
  effective quotient of `ProfiniteInn Q`, and unconditional diagram coset characterization.
- `RightCosetQuandle.nontrivial_of_ne_top`, `RightCosetQuandle.continuous_map`,
  `RightCosetQuandle.isTopologicalQuandle`, `RightCosetQuandle.isClosed_iff_t2Space`,
  `RightCosetQuandle.isProfiniteQuandle_iff_isClosed`,
  `RightCosetQuandle.isProfinitelyConnected_of_topologicallyGenerates`,
  `RightCosetQuandle.topologicallyGenerates_conj_iff_of_cosetReps`: topological and profinite right
  coset quandles and sufficient criterion for profinite algebraic connectedness.

## Source correspondence

- `main.tex` (`arXiv:2406.15387v1`, Section 5, lines 1242--1352;
  Definitions 5.1--5.2 are in `ProfiniteInn.lean`, and Lemma 5.5 is in `Basic.lean`):
  - Orbit-stabilizer bijection and Theorem 5.3 (lines 1258--1268): `profiniteInnStabilizer`,
    `profiniteRightCosetHomeomorphConnected`, `profiniteConnected_characterization_of_injective`,
    `profiniteRightCosetTopQuandleEquiv`, `diagramConnected_characterization`,
    `diagramRightCosetTopQuandleEquiv`.
  - Proposition 5.4, Lemma 5.5 topology, and Theorem 5.6 (lines 1270--1349):
    `RightCosetQuandle.nontrivial_of_ne_top`, `RightCosetQuandle.continuous_map`,
    `RightCosetQuandle.isTopologicalQuandle`, `RightCosetQuandle.isProfiniteQuandle_iff_isClosed`,
    `RightCosetQuandle.isProfinitelyConnected_of_topologicallyGenerates`.
-/

@[expose] public section

open scoped Quandles Topology

namespace Papers.arxiv_2406_15387

universe u v w

/-! ### 1. Topological Generation and Stabilizer / Coset Representation -/

section TopologicalGeneration

/-- Any subset whose generated subgroup equals `⊤` topologically generates the group. -/
theorem topologicallyGenerates_of_closure_eq_top {G : Type*} [Group G] [TopologicalSpace G]
    {S : Set G} (hS : Subgroup.closure S = ⊤) : TopologicallyGenerates S := by
  rw [topologicallyGenerates_def, hS, Subgroup.coe_top, closure_univ]
/-- Monotonicity of `TopologicallyGenerates` under subset inclusion. -/
theorem TopologicallyGenerates.mono {G : Type*} [Group G] [TopologicalSpace G]
    {S T : Set G} (hS : TopologicallyGenerates S) (hST : S ⊆ T) : TopologicallyGenerates T := by
  rw [topologicallyGenerates_def] at hS ⊢
  exact Set.eq_univ_of_univ_subset (hS ▸ closure_mono (Subgroup.closure_mono hST))
/-- Image of a topologically generating set along a continuous group homomorphism with dense range
topologically generates the codomain. -/
theorem TopologicallyGenerates.image_of_continuous_denseRange {G H : Type*}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {S : Set G}
    (hS : TopologicallyGenerates S) (φ : G →* H) (hcont : Continuous φ) (hdense : DenseRange φ) :
    TopologicallyGenerates (φ '' S) := by
  rw [topologicallyGenerates_iff_dense] at hS ⊢
  rw [← MonoidHom.map_closure, Subgroup.coe_map, dense_iff_inter_open]; intro U hU hUne
  obtain ⟨_, hwU, x, rfl⟩ := hdense.inter_open_nonempty U hU hUne
  obtain ⟨g, hgU, hgS⟩ := hS.inter_open_nonempty (φ ⁻¹' U) (hU.preimage hcont) ⟨x, hwU⟩
  exact ⟨φ g, hgU, g, hgS, rfl⟩
/-- Image of a topologically generating set along a continuous surjective group homomorphism
topologically generates the codomain. -/
theorem TopologicallyGenerates.image_of_continuous_surjective {G H : Type*}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {S : Set G}
    (hS : TopologicallyGenerates S) (φ : G →* H) (hcont : Continuous φ)
    (hsurj : Function.Surjective φ) : TopologicallyGenerates (φ '' S) :=
  hS.image_of_continuous_denseRange φ hcont hsurj.denseRange
private theorem dense_subgroup_of_symmInn_mem {X G : Type*} [Rack X] [Group G]
    [TopologicalSpace G] (φ : RightInn X →* G) (hdense : DenseRange φ)
    {K : Subgroup G} (hsymm : ∀ y : X, φ (symmInn y) ∈ K) : Dense (K : Set G) := by
  refine hdense.mono ?_; rintro _ ⟨w, rfl⟩
  have hw : w ∈ Subgroup.closure (Set.range (symmInn : X → RightInn X)) := by
    rw [RightInn.closure_range_symmInn]; trivial
  induction hw using Subgroup.closure_induction with
  | mem _ hu => obtain ⟨y, rfl⟩ := hu; exact hsymm y
  | one => rw [map_one]; exact K.one_mem
  | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact K.mul_mem ih₁ ih₂
  | inv _ _ ih => rw [map_inv]; exact K.inv_mem ih

end TopologicalGeneration

section StabilizerAndCosets
variable {Q : Type u} [Quandle Q] [TopologicalSpace Q] [IsProfiniteQuandle Q]

/-- Stabilizer subgroup of a basepoint `q : Q` inside `ProfiniteInn Q` under `rProfiniteInnSmul`. -/
noncomputable def profiniteInnStabilizer (q : Q) : Subgroup (ProfiniteInn Q) where
  carrier := { g : ProfiniteInn Q | rProfiniteInnSmul q g = q }
  one_mem' := rProfiniteInnSmul_one q
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    change rProfiniteInnSmul q (g₁ * g₂) = q; rw [rProfiniteInnSmul_mul, hg₁, hg₂]
  inv_mem' {g} hg := by
    change rProfiniteInnSmul q g⁻¹ = q
    simpa only [rProfiniteInnSmul_inv_cancel] using
      (congrArg (fun z ↦ rProfiniteInnSmul z g⁻¹) hg).symm
@[simp, grind =] theorem mem_profiniteInnStabilizer (q : Q) (g : ProfiniteInn Q) :
    g ∈ profiniteInnStabilizer q ↔ rProfiniteInnSmul q g = q := Iff.rfl
/-- Every symmetry `profiniteSymmInn q` stabilizes its basepoint `q`. -/
theorem profiniteSymmInn_mem_profiniteInnStabilizer (q : Q) :
    profiniteSymmInn q ∈ profiniteInnStabilizer q := by
  rw [mem_profiniteInnStabilizer, rProfiniteInnSmul_profiniteSymmInn, rAct_self]
/-- For every `q : Q`, the stabilizer `profiniteInnStabilizer q` is closed in `ProfiniteInn Q`. -/
theorem isClosed_profiniteInnStabilizer (q : Q) :
    IsClosed (profiniteInnStabilizer q : Set (ProfiniteInn Q)) := by
  have _ : T2Space Q := IsProfiniteQuandle.t2Space
  exact isClosed_eq (continuous_rProfiniteInnSmul_right q) continuous_const
/-- For every `q : Q`, `profiniteInnStabilizer q` is a profinite group under subspace topology. -/
theorem isProfiniteGroup_profiniteInnStabilizer (q : Q) :
    IsProfiniteGroup (profiniteInnStabilizer q) :=
  (isProfiniteGroup_subgroup_iff_isClosed _).mpr (isClosed_profiniteInnStabilizer q)
/-- In a nontrivial profinitely connected quandle `Q`, every basepoint stabilizer is proper. -/
theorem profiniteInnStabilizer_ne_top_of_nontrivial [Nontrivial Q]
    (hQ : IsProfinitelyConnected Q) (q : Q) : profiniteInnStabilizer q ≠ ⊤ := by
  intro htop; obtain ⟨y, hy⟩ := exists_ne q; obtain ⟨g, hg⟩ := hQ.2 q y
  have hmem : g ∈ profiniteInnStabilizer q := htop ▸ trivial
  exact hy (hg.symm.trans hmem)
/-- Equivariant bijection between the right coset space of `profiniteInnStabilizer q` and a
profinitely connected quandle `Q`, sending `⟦g⟧ ↦ rProfiniteInnSmul q g`. -/
noncomputable def profiniteRightCosetEquivConnected (hQ : IsProfinitelyConnected Q) (q : Q) :
    Quotient (QuotientGroup.rightRel (profiniteInnStabilizer q)) ≃ Q :=
  Equiv.ofBijective
    (fun c ↦ Quotient.liftOn c (fun g ↦ rProfiniteInnSmul q g) fun g₁ g₂ hg ↦ by
      have hrel : (QuotientGroup.rightRel (profiniteInnStabilizer q)).r g₁ g₂ := hg
      rw [QuotientGroup.rightRel_apply, mem_profiniteInnStabilizer] at hrel
      simpa only [← rProfiniteInnSmul_mul, inv_mul_cancel_right] using
        (congrArg (fun z ↦ rProfiniteInnSmul z g₁) hrel).symm)
    ⟨fun c₁ c₂ hc ↦ Quotient.inductionOn₂ c₁ c₂ (fun g₁ g₂ h ↦ Quotient.sound <| by
      change (QuotientGroup.rightRel (profiniteInnStabilizer q)).r g₁ g₂
      rw [QuotientGroup.rightRel_apply, mem_profiniteInnStabilizer]
      change rProfiniteInnSmul q g₁ = rProfiniteInnSmul q g₂ at h
      simpa only [← rProfiniteInnSmul_mul, mul_inv_cancel, rProfiniteInnSmul_one] using
        (congrArg (fun z ↦ rProfiniteInnSmul z g₁⁻¹) h).symm) hc,
    fun y ↦ let ⟨g, hg⟩ := hQ.2 q y; ⟨Quotient.mk _ g, hg⟩⟩
@[simp, grind =] theorem profiniteRightCosetEquivConnected_mk (hQ : IsProfinitelyConnected Q)
    (q : Q) (g : ProfiniteInn Q) : profiniteRightCosetEquivConnected hQ q
      (Quotient.mk (QuotientGroup.rightRel (profiniteInnStabilizer q)) g) =
      rProfiniteInnSmul q g := rfl
/-- Right-action equivariance of `profiniteRightCosetEquivConnected`. -/
theorem profiniteRightCosetEquivConnected_smul (hQ : IsProfinitelyConnected Q) (q : Q)
    (g k : ProfiniteInn Q) : profiniteRightCosetEquivConnected hQ q
        (Quotient.mk (QuotientGroup.rightRel (profiniteInnStabilizer q)) (g * k)) =
      rProfiniteInnSmul (profiniteRightCosetEquivConnected hQ q
        (Quotient.mk (QuotientGroup.rightRel (profiniteInnStabilizer q)) g)) k := by
  simp only [profiniteRightCosetEquivConnected_mk, rProfiniteInnSmul_mul]
/-- Equivariant homeomorphism between the right coset space of `profiniteInnStabilizer q` and a
profinitely connected quandle `Q`, sending `⟦g⟧ ↦ rProfiniteInnSmul q g`. -/
noncomputable def profiniteRightCosetHomeomorphConnected (hQ : IsProfinitelyConnected Q) (q : Q) :
    Quotient (QuotientGroup.rightRel (profiniteInnStabilizer q)) ≃ₜ Q := by
  have _ : CompactSpace (ProfiniteInn Q) := IsProfiniteGroup.compactSpace
  have _ : T2Space Q := IsProfiniteQuandle.t2Space
  exact Continuous.homeoOfEquivCompactToT2 (f := profiniteRightCosetEquivConnected hQ q)
    (isQuotientMap_quot_mk.continuous_iff.mpr (continuous_rProfiniteInnSmul_right q))
@[simp, grind =] theorem profiniteRightCosetHomeomorphConnected_mk (hQ : IsProfinitelyConnected Q)
    (q : Q) (g : ProfiniteInn Q) : profiniteRightCosetHomeomorphConnected hQ q
      (Quotient.mk (QuotientGroup.rightRel (profiniteInnStabilizer q)) g) =
      rProfiniteInnSmul q g := rfl
/-- Right-action equivariance of `profiniteRightCosetHomeomorphConnected`. -/
theorem profiniteRightCosetHomeomorphConnected_smul (hQ : IsProfinitelyConnected Q) (q : Q)
    (g k : ProfiniteInn Q) : profiniteRightCosetHomeomorphConnected hQ q
        (Quotient.mk (QuotientGroup.rightRel (profiniteInnStabilizer q)) (g * k)) =
      rProfiniteInnSmul (profiniteRightCosetHomeomorphConnected hQ q
        (Quotient.mk (QuotientGroup.rightRel (profiniteInnStabilizer q)) g)) k := by
  simp only [profiniteRightCosetHomeomorphConnected_mk, rProfiniteInnSmul_mul]

/-! ### 2. Coset Characterizations of Connected Profinite Quandles -/

/-- In any profinitely connected quandle `Q`, for `q : Q` and any family `g : Δ → ProfiniteInn Q`
covering all right cosets outside `profiniteInnStabilizer q`, the symmetries
`{profiniteSymmInn q} ∪ {profiniteSymmInn (q · g δ)}` topologically generate `ProfiniteInn Q`. -/
theorem topologicallyGenerates_profiniteSymmInn_of_isProfinitelyConnected
    (hQ : IsProfinitelyConnected Q) (q : Q) {Δ : Type*} (g : Δ → ProfiniteInn Q)
    (hcover : ∀ x : ProfiniteInn Q, x ∉ profiniteInnStabilizer q →
      ∃ δ : Δ, (QuotientGroup.rightRel (profiniteInnStabilizer q)).r x (g δ)) :
    TopologicallyGenerates ({profiniteSymmInn q} ∪
      Set.range (fun δ : Δ ↦ profiniteSymmInn (rProfiniteInnSmul q (g δ)))) := by
  rw [topologicallyGenerates_iff_dense]
  refine dense_subgroup_of_symmInn_mem (toProfiniteInn (Q := Q)) (denseRange_toProfiniteInn Q)
    fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hQ.2 q y
  by_cases hx : x ∈ profiniteInnStabilizer q
  · rw [(mem_profiniteInnStabilizer q x).mp hx]; exact Subgroup.subset_closure (Or.inl rfl)
  · obtain ⟨δ, hδ⟩ := hcover x hx
    rw [QuotientGroup.rightRel_apply, mem_profiniteInnStabilizer] at hδ
    have heq : rProfiniteInnSmul q x = rProfiniteInnSmul q (g δ) := by
      simpa only [← rProfiniteInnSmul_mul, inv_mul_cancel_right] using
        (congrArg (fun z ↦ rProfiniteInnSmul z x) hδ).symm
    rw [heq]; exact Subgroup.subset_closure (Or.inr ⟨δ, rfl⟩)
/-- When `ProfiniteInn Q` acts faithfully on `Q`, `profiniteSymmInn y` is the unique element of
`ProfiniteInn Q` acting on `Q` as right translation `x ↦ rAct x y`. -/
theorem eq_profiniteSymmInn_of_forall_rProfiniteInnSmul
    (hfaith : Function.Injective (profiniteInnToRightAut Q)) (y : Q) (γ : ProfiniteInn Q) :
    (∀ x : Q, rProfiniteInnSmul x γ = rAct x y) ↔ γ = profiniteSymmInn y := by
  refine ⟨fun h ↦ hfaith (MulOpposite.unop_injective (ShelfEquiv.ext fun x ↦ ?_)), ?_⟩
  · change rProfiniteInnSmul x γ = rProfiniteInnSmul x (profiniteSymmInn y)
    rw [h x, rProfiniteInnSmul_profiniteSymmInn]
  · rintro rfl x; exact rProfiniteInnSmul_profiniteSymmInn x y
/-- Under faithful action of `ProfiniteInn Q` on `Q`, `profiniteSymmInn (y · γ) =
γ⁻¹ * profiniteSymmInn y * γ`. -/
theorem profiniteSymmInn_rProfiniteInnSmul_of_injective
    (hfaith : Function.Injective (profiniteInnToRightAut Q)) (y : Q) (γ : ProfiniteInn Q) :
    profiniteSymmInn (rProfiniteInnSmul y γ) = γ⁻¹ * profiniteSymmInn y * γ :=
  ((eq_profiniteSymmInn_of_forall_rProfiniteInnSmul hfaith (rProfiniteInnSmul y γ)
    (γ⁻¹ * profiniteSymmInn y * γ)).mp fun x ↦ rProfiniteInnSmul_conj_profiniteSymmInn x y γ).symm
/-- Augmented quandle structure on `(Q, ProfiniteInn Q)` with augmentation `profiniteSymmInn`
when `ProfiniteInn Q` acts faithfully on `Q`. -/
noncomputable def profiniteInnAugmentedQuandle
    (hfaith : Function.Injective (profiniteInnToRightAut Q)) :
    AugmentedQuandle Q (ProfiniteInn Q) where
  rSmul := rProfiniteInnSmul; rSmul_one := rProfiniteInnSmul_one
  rSmul_mul := rProfiniteInnSmul_mul; aug := profiniteSymmInn
  aq1 q := by rw [rProfiniteInnSmul_profiniteSymmInn, rAct_self]
  aq2 q g := profiniteSymmInn_rProfiniteInnSmul_of_injective hfaith q g
/-- Under faithful action of `ProfiniteInn Q` on `Q`, `profiniteSymmInn q` lies in the center of
`profiniteInnStabilizer q`. -/
theorem isCentralInSubgroup_profiniteSymmInn_of_injective
    (hfaith : Function.Injective (profiniteInnToRightAut Q)) (q : Q) :
    IsCentralInSubgroup (profiniteInnStabilizer q) (profiniteSymmInn q) where
  mem := profiniteSymmInn_mem_profiniteInnStabilizer q
  comm k hk := by
    rw [mem_profiniteInnStabilizer] at hk
    have hconj := profiniteSymmInn_rProfiniteInnSmul_of_injective hfaith q k; rw [hk] at hconj
    calc k * profiniteSymmInn q = k * (k⁻¹ * profiniteSymmInn q * k) := by rw [← hconj]
      _ = profiniteSymmInn q * k := by group
/-- Faithful-action characterization of a profinitely connected quandle `Q`: `profiniteSymmInn q`
is central in `profiniteInnStabilizer q`, coset symmetries satisfy the conjugation law, and
`ProfiniteInn Q` is topologically generated by `{profiniteSymmInn q}` and the coset conjugates. -/
theorem profiniteConnected_characterization_of_injective (hQ : IsProfinitelyConnected Q)
    (hfaith : Function.Injective (profiniteInnToRightAut Q)) (q : Q)
    {Δ : Type*} (g : Δ → ProfiniteInn Q)
    (hcover : ∀ x : ProfiniteInn Q, x ∉ profiniteInnStabilizer q →
      ∃ δ : Δ, (QuotientGroup.rightRel (profiniteInnStabilizer q)).r x (g δ)) :
    IsCentralInSubgroup (profiniteInnStabilizer q) (profiniteSymmInn q) ∧
      (∀ δ : Δ, profiniteSymmInn (rProfiniteInnSmul q (g δ)) =
        (g δ)⁻¹ * profiniteSymmInn q * g δ) ∧
      TopologicallyGenerates
        ({profiniteSymmInn q} ∪ Set.range (fun δ : Δ ↦ (g δ)⁻¹ * profiniteSymmInn q * g δ)) := by
  have hconj : ∀ δ : Δ,
      profiniteSymmInn (rProfiniteInnSmul q (g δ)) = (g δ)⁻¹ * profiniteSymmInn q * g δ :=
    fun δ ↦ profiniteSymmInn_rProfiniteInnSmul_of_injective hfaith q (g δ)
  refine ⟨isCentralInSubgroup_profiniteSymmInn_of_injective hfaith q, hconj, ?_⟩
  have hfun : (fun δ : Δ ↦ (g δ)⁻¹ * profiniteSymmInn q * g δ) =
      fun δ : Δ ↦ profiniteSymmInn (rProfiniteInnSmul q (g δ)) := funext fun δ ↦ (hconj δ).symm
  rw [hfun]; exact topologicallyGenerates_profiniteSymmInn_of_isProfinitelyConnected hQ q g hcover
/-- Topological quandle isomorphism between
`RightCosetQuandle (profiniteInnStabilizer q) (profiniteSymmInn q)` and a profinitely connected
quandle `Q` when `ProfiniteInn Q` acts faithfully on `Q`. -/
noncomputable def profiniteRightCosetTopQuandleEquiv (hQ : IsProfinitelyConnected Q)
    (hfaith : Function.Injective (profiniteInnToRightAut Q)) (q : Q) :
    @TopQuandleEquiv (RightCosetQuandle (profiniteInnStabilizer q) (profiniteSymmInn q)) Q
      (@RightCosetQuandle.instQuandle _ _ _ _
        (isCentralInSubgroup_profiniteSymmInn_of_injective hfaith q))
      inferInstance inferInstance inferInstance := by
  let _ : IsCentralInSubgroup (profiniteInnStabilizer q) (profiniteSymmInn q) :=
    isCentralInSubgroup_profiniteSymmInn_of_injective hfaith q
  have _ : CompactSpace (ProfiniteInn Q) := IsProfiniteGroup.compactSpace
  have _ : CompactSpace (RightCosetQuandle (profiniteInnStabilizer q) (profiniteSymmInn q)) :=
    (RightCosetQuandle.homeomorphQuotient
      (profiniteInnStabilizer q) (profiniteSymmInn q)).symm.compactSpace
  have _ : T2Space Q := IsProfiniteQuandle.t2Space
  let f : RightCosetQuandle (profiniteInnStabilizer q) (profiniteSymmInn q) →◃ Q :=
    { toFun := fun c ↦ profiniteRightCosetEquivConnected hQ q c.coset
      map_act' := by
        intro y x; induction x using RightCosetQuandle.ind with
        | hmk γ => induction y using RightCosetQuandle.ind with
          | hmk κ =>
            change rProfiniteInnSmul q (γ * κ⁻¹ * profiniteSymmInn q * κ) =
              rAct (rProfiniteInnSmul q γ) (rProfiniteInnSmul q κ)
            have hassoc : γ * κ⁻¹ * profiniteSymmInn q * κ =
                γ * (κ⁻¹ * profiniteSymmInn q * κ) := by group
            rw [hassoc, rProfiniteInnSmul_mul, rProfiniteInnSmul_conj_profiniteSymmInn] }
  exact TopQuandleEquiv.ofBijectiveContinuous f
    ((profiniteRightCosetEquivConnected hQ q).bijective.comp
      (RightCosetQuandle.equivQuotient _ _).bijective)
    (RightCosetQuandle.isQuotientMap_mk.continuous_iff.mpr (continuous_rProfiniteInnSmul_right q))
@[simp, grind =] theorem profiniteRightCosetTopQuandleEquiv_mk (hQ : IsProfinitelyConnected Q)
    (hfaith : Function.Injective (profiniteInnToRightAut Q)) (q : Q) (γ : ProfiniteInn Q) :
    profiniteRightCosetTopQuandleEquiv hQ hfaith q
      (RightCosetQuandle.mk (profiniteInnStabilizer q) (profiniteSymmInn q) γ) =
      rProfiniteInnSmul q γ := rfl

end StabilizerAndCosets

/-! ### 3. Unconditional Diagram / Effective-Quotient Characterization -/

section DiagramFaithfulness

/-- When all projections `D.proj α` are surjective, `ProfiniteInnDiagram D hsurj` acts faithfully
on `D.Limit`. -/
theorem rDiagramInnSmul_ext {Λ : Type u} [PartialOrder Λ] {D : QuandleInverseSystem.{u, v} Λ}
    {hsurj : D.IsSurjective} (hproj : ∀ α : Λ, Function.Surjective (D.proj α))
    {γ₁ γ₂ : ProfiniteInnDiagram D hsurj}
    (h : ∀ x : D.Limit, rDiagramInnSmul x γ₁ = rDiagramInnSmul x γ₂) : γ₁ = γ₂ := by
  refine GroupInverseSystem.Limit.ext fun α ↦ RightInn.ext_rInnSmul fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hproj α y; exact congrArg (fun z : D.Limit ↦ z α) (h x)
/-- Group homomorphism `ProfiniteInnDiagram D hsurj →* RightAut D.Limit` from `rDiagramInnSmul`. -/
noncomputable def diagramInnToRightAut {Λ : Type u} [PartialOrder Λ]
    (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective) :
    ProfiniteInnDiagram D hsurj →* RightAut D.Limit where
  toFun g := MulOpposite.op (diagramInnTopQuandleEquiv g).toShelfEquiv
  map_one' := MulOpposite.unop_injective <| ShelfEquiv.ext fun q ↦ rDiagramInnSmul_one q
  map_mul' g₁ g₂ := MulOpposite.unop_injective <| ShelfEquiv.ext fun q ↦ rDiagramInnSmul_mul q g₁ g₂
/-- Injectivity of `diagramInnToRightAut D hsurj` when all projections `D.proj α` are
surjective. -/
theorem injective_diagramInnToRightAut {Λ : Type u} [PartialOrder Λ]
    (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) :
    Function.Injective (diagramInnToRightAut D hsurj) :=
  fun _ _ h ↦ rDiagramInnSmul_ext hproj fun x ↦ DFunLike.congr_fun (MulOpposite.op_injective h) x
/-- For any surjective finite-quandle inverse system `D` with surjective projections and any
`e : TopQuandleEquiv Q D.Limit`, the kernel of `profiniteInnToDiagramOfEquiv` coincides with the
action kernel `(profiniteInnToRightAut Q).ker`. -/
theorem ker_profiniteInnToDiagramOfEquiv_eq {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] {Λ : Type v} [PartialOrder Λ] (D : QuandleInverseSystem.{v, w} Λ)
    [∀ α, Finite (D.obj α)] (hsurj : D.IsSurjective)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) (e : TopQuandleEquiv Q D.Limit) :
    (profiniteInnToDiagramOfEquiv D hsurj hproj e.toShelfEquiv).toMonoidHom.ker =
      (profiniteInnToRightAut Q).ker := by
  ext g; simp only [MonoidHom.mem_ker]; constructor
  · intro hg; apply MulOpposite.unop_injective; ext q
    change rProfiniteInnSmul q g = q; rw [rProfiniteInnSmul_eq_of_diagram D hsurj hproj e q g]
    change e.symm (rDiagramInnSmul (e q)
      ((profiniteInnToDiagramOfEquiv D hsurj hproj e.toShelfEquiv).toMonoidHom g)) = q
    rw [hg, rDiagramInnSmul_one, e.symm_apply_apply]
  · intro hg; refine rDiagramInnSmul_ext hproj fun x ↦ ?_
    rw [rDiagramInnSmul_one]; apply e.symm.injective
    have hq : rProfiniteInnSmul (e.symm x) g = e.symm x :=
      DFunLike.congr_fun (MulOpposite.op_injective hg) (e.symm x)
    rwa [rProfiniteInnSmul_eq_of_diagram D hsurj hproj e (e.symm x) g, e.apply_symm_apply] at hq
/-- Canonical topological group isomorphism between the diagram-independent effective quotient
`ProfiniteInn Q ⧸ (profiniteInnToRightAut Q).ker` and `ProfiniteInnDiagram D hsurj`. -/
noncomputable def profiniteInnEffectiveQuotientEquivDiagram {Q : Type u} [Quandle Q]
    [TopologicalSpace Q] [IsProfiniteQuandle Q] {Λ : Type v} [PartialOrder Λ]
    [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (D : QuandleInverseSystem.{v, w} Λ) [∀ α, Finite (D.obj α)]
    (hsurj : D.IsSurjective) (hproj : ∀ α : Λ, Function.Surjective (D.proj α))
    (e : TopQuandleEquiv Q D.Limit) :
    ProfiniteInn Q ⧸ (profiniteInnToRightAut Q).ker ≃ₜ* ProfiniteInnDiagram D hsurj := by
  let F := profiniteInnToDiagramOfEquiv D hsurj hproj e.toShelfEquiv
  let N := (profiniteInnToRightAut Q).ker
  have hker : F.toMonoidHom.ker = N := ker_profiniteInnToDiagramOfEquiv_eq D hsurj hproj e
  let φ : ProfiniteInn Q ⧸ N →* ProfiniteInnDiagram D hsurj :=
    QuotientGroup.lift N F.toMonoidHom fun g hg ↦ by rwa [← hker] at hg
  have hbij : Function.Bijective φ := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun y ↦ ?_⟩
    · induction c₁ using QuotientGroup.induction_on with | _ g₁ =>
      induction c₂ using QuotientGroup.induction_on with | _ g₂ =>
      refine QuotientGroup.eq.mpr ?_; rw [← hker, MonoidHom.mem_ker, map_mul, map_inv]
      change (φ (QuotientGroup.mk g₁))⁻¹ * φ (QuotientGroup.mk g₂) = 1; rw [h, inv_mul_cancel]
    · obtain ⟨g, rfl⟩ := surjective_profiniteInnToDiagramOfEquiv D hsurj hproj e.toShelfEquiv y
      exact ⟨QuotientGroup.mk g, rfl⟩
  have _ : CompactSpace (ProfiniteInn Q) := IsProfiniteGroup.compactSpace
  have hcont : Continuous φ := isQuotientMap_quot_mk.continuous_iff.mpr F.continuous
  exact { MulEquiv.ofBijective φ hbij,
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hbij) hcont with }

end DiagramFaithfulness

section DiagramCosets
variable {Λ : Type u} [PartialOrder Λ]

/-- Symmetry `S_x` embedded into `ProfiniteInnDiagram D hsurj` via `rightInnToDiagram`. -/
noncomputable def diagramSymmInn {D : QuandleInverseSystem.{u, v} Λ} (hsurj : D.IsSurjective)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) (x : D.Limit) : ProfiniteInnDiagram D hsurj :=
  rightInnToDiagram D hsurj hproj (symmInn x)
@[simp, grind =] theorem rDiagramInnSmul_diagramSymmInn {D : QuandleInverseSystem.{u, v} Λ}
    (hsurj : D.IsSurjective) (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) (y x : D.Limit) :
    rDiagramInnSmul y (diagramSymmInn hsurj hproj x) = rAct y x := by
  rw [diagramSymmInn, rDiagramInnSmul_rightInnToDiagram, rInnSmul_symmInn]
/-- Stabilizer subgroup of `x : D.Limit` in `ProfiniteInnDiagram D hsurj`. -/
noncomputable def diagramInnStabilizer {D : QuandleInverseSystem.{u, v} Λ}
    (hsurj : D.IsSurjective) (x : D.Limit) : Subgroup (ProfiniteInnDiagram D hsurj) where
  carrier := { γ : ProfiniteInnDiagram D hsurj | rDiagramInnSmul x γ = x }
  one_mem' := rDiagramInnSmul_one x
  mul_mem' {γ₁ γ₂} h₁ h₂ := by
    change rDiagramInnSmul x (γ₁ * γ₂) = x; rw [rDiagramInnSmul_mul, h₁, h₂]
  inv_mem' {γ} hγ := by
    change rDiagramInnSmul x γ⁻¹ = x
    simpa only [rDiagramInnSmul_inv_cancel] using (congrArg (fun z ↦ rDiagramInnSmul z γ⁻¹) hγ).symm
@[simp, grind =] theorem mem_diagramInnStabilizer {D : QuandleInverseSystem.{u, v} Λ}
    (hsurj : D.IsSurjective) (x : D.Limit) (γ : ProfiniteInnDiagram D hsurj) :
    γ ∈ diagramInnStabilizer hsurj x ↔ rDiagramInnSmul x γ = x := Iff.rfl
/-- Unconditional conjugation identity `diagramSymmInn hsurj hproj (x · γ) =
γ⁻¹ * diagramSymmInn hsurj hproj x * γ` in `ProfiniteInnDiagram D hsurj`. -/
theorem diagramSymmInn_rDiagramInnSmul {D : QuandleInverseSystem.{u, v} Λ}
    (hsurj : D.IsSurjective) (hproj : ∀ α : Λ, Function.Surjective (D.proj α))
    (x : D.Limit) (γ : ProfiniteInnDiagram D hsurj) :
    diagramSymmInn hsurj hproj (rDiagramInnSmul x γ) =
      γ⁻¹ * diagramSymmInn hsurj hproj x * γ := by
  refine rDiagramInnSmul_ext hproj fun y ↦ ?_
  rw [rDiagramInnSmul_diagramSymmInn, rDiagramInnSmul_mul, rDiagramInnSmul_mul,
    rDiagramInnSmul_diagramSymmInn, rDiagramInnSmul_rAct, rDiagramInnSmul_inv_cancel']
/-- Unconditional centrality of `diagramSymmInn hsurj hproj x` in `diagramInnStabilizer hsurj x`. -/
instance instIsCentralInSubgroup_diagramSymmInn {D : QuandleInverseSystem.{u, v} Λ}
    (hsurj : D.IsSurjective) (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) (x : D.Limit) :
    IsCentralInSubgroup (diagramInnStabilizer hsurj x) (diagramSymmInn hsurj hproj x) where
  mem := by rw [mem_diagramInnStabilizer, rDiagramInnSmul_diagramSymmInn, rAct_self]
  comm k hk := by
    rw [mem_diagramInnStabilizer] at hk
    have hconj := diagramSymmInn_rDiagramInnSmul hsurj hproj x k; rw [hk] at hconj
    calc k * diagramSymmInn hsurj hproj x
        = k * (k⁻¹ * diagramSymmInn hsurj hproj x * k) := by rw [← hconj]
      _ = diagramSymmInn hsurj hproj x * k := by group

section FiniteDirected
variable [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (D : QuandleInverseSystem.{u, u} Λ)
  [∀ α, Finite (D.obj α)] (hsurj : D.IsSurjective) (hproj : ∀ α : Λ, Function.Surjective (D.proj α))

/-- Unconditional characterization of `D.Limit` over `ProfiniteInnDiagram D hsurj` when
`IsProfinitelyConnected D.Limit`: centrality in stabilizer, conjugation equivariance, and
topological generation by `{diagramSymmInn hsurj hproj x}` and its coset conjugates. -/
theorem diagramConnected_characterization (hQ : IsProfinitelyConnected D.Limit) (x : D.Limit)
    {Δ : Type*} (g : Δ → ProfiniteInnDiagram D hsurj)
    (hcover : ∀ γ : ProfiniteInnDiagram D hsurj, γ ∉ diagramInnStabilizer hsurj x →
      ∃ δ : Δ, (QuotientGroup.rightRel (diagramInnStabilizer hsurj x)).r γ (g δ)) :
    IsCentralInSubgroup (diagramInnStabilizer hsurj x) (diagramSymmInn hsurj hproj x) ∧
      (∀ γ : ProfiniteInnDiagram D hsurj, diagramSymmInn hsurj hproj (rDiagramInnSmul x γ) =
        γ⁻¹ * diagramSymmInn hsurj hproj x * γ) ∧
      TopologicallyGenerates ({diagramSymmInn hsurj hproj x} ∪
        Set.range (fun δ : Δ ↦ (g δ)⁻¹ * diagramSymmInn hsurj hproj x * g δ)) := by
  refine ⟨inferInstance, diagramSymmInn_rDiagramInnSmul hsurj hproj x, ?_⟩
  rw [topologicallyGenerates_iff_dense]
  refine dense_subgroup_of_symmInn_mem (rightInnToDiagram D hsurj hproj)
    (denseRange_rightInnToDiagram D hsurj hproj) fun y ↦ ?_
  change diagramSymmInn hsurj hproj y ∈ _
  obtain ⟨γ₀, rfl⟩ := hQ.2 x y; rw [rProfiniteInnSmul_limit_eq D hsurj hproj x γ₀]
  set γ := profiniteInnToDiagram D hsurj hproj γ₀
  by_cases hγ : γ ∈ diagramInnStabilizer hsurj x
  · rw [(mem_diagramInnStabilizer hsurj x γ).mp hγ]; exact Subgroup.subset_closure (Or.inl rfl)
  · obtain ⟨δ, hδ⟩ := hcover γ hγ
    rw [QuotientGroup.rightRel_apply, mem_diagramInnStabilizer] at hδ
    have heq : rDiagramInnSmul x γ = rDiagramInnSmul x (g δ) := by
      simpa only [← rDiagramInnSmul_mul, inv_mul_cancel_right] using
        (congrArg (fun z ↦ rDiagramInnSmul z γ) hδ).symm
    rw [heq, diagramSymmInn_rDiagramInnSmul]; exact Subgroup.subset_closure (Or.inr ⟨δ, rfl⟩)
/-- Unconditional topological quandle isomorphism between
`RightCosetQuandle (diagramInnStabilizer hsurj x) (diagramSymmInn hsurj hproj x)` and `D.Limit`
whenever `IsProfinitelyConnected D.Limit`. -/
noncomputable def diagramRightCosetTopQuandleEquiv
    (hQ : IsProfinitelyConnected D.Limit) (x : D.Limit) :
    TopQuandleEquiv
      (RightCosetQuandle (diagramInnStabilizer hsurj x) (diagramSymmInn hsurj hproj x))
      D.Limit := by
  let H := diagramInnStabilizer hsurj x; let h := diagramSymmInn hsurj hproj x
  have _ : CompactSpace (RightCosetQuandle H h) :=
    (RightCosetQuandle.homeomorphQuotient H h).symm.compactSpace
  let f : RightCosetQuandle H h →◃ D.Limit :=
    { toFun := fun c ↦ Quotient.liftOn c.coset (fun γ ↦ rDiagramInnSmul x γ) fun γ₁ γ₂ hγ ↦ by
        have hrel : (QuotientGroup.rightRel H).r γ₁ γ₂ := hγ
        rw [QuotientGroup.rightRel_apply, mem_diagramInnStabilizer] at hrel
        simpa only [← rDiagramInnSmul_mul, inv_mul_cancel_right] using
          (congrArg (fun z ↦ rDiagramInnSmul z γ₁) hrel).symm
      map_act' := by
        intro u v; induction v using RightCosetQuandle.ind with
        | hmk γ => induction u using RightCosetQuandle.ind with
          | hmk κ =>
            change rDiagramInnSmul x (γ * κ⁻¹ * h * κ) =
              rAct (rDiagramInnSmul x γ) (rDiagramInnSmul x κ)
            have hconj := (diagramSymmInn_rDiagramInnSmul hsurj hproj x κ).symm
            have hassoc : γ * κ⁻¹ * h * κ = γ * (κ⁻¹ * h * κ) := by group
            rw [hassoc, rDiagramInnSmul_mul, hconj, rDiagramInnSmul_diagramSymmInn] }
  have hbij : Function.Bijective f := by
    refine ⟨fun c₁ c₂ hc ↦ ?_, fun y ↦ ?_⟩
    · induction c₁ using RightCosetQuandle.ind with | hmk γ₁ =>
      induction c₂ using RightCosetQuandle.ind with | hmk γ₂ =>
      rw [RightCosetQuandle.mk_eq_mk_iff, mem_diagramInnStabilizer]
      change rDiagramInnSmul x γ₁ = rDiagramInnSmul x γ₂ at hc
      simpa only [← rDiagramInnSmul_mul, mul_inv_cancel, rDiagramInnSmul_one] using
        (congrArg (fun z ↦ rDiagramInnSmul z γ₁⁻¹) hc).symm
    · obtain ⟨γ₀, rfl⟩ := hQ.2 x y; rw [rProfiniteInnSmul_limit_eq D hsurj hproj x γ₀]
      exact ⟨RightCosetQuandle.mk H h (profiniteInnToDiagram D hsurj hproj γ₀), rfl⟩
  exact TopQuandleEquiv.ofBijectiveContinuous f hbij
    (RightCosetQuandle.isQuotientMap_mk.continuous_iff.mpr
      (continuous_rDiagramInnSmul.comp (continuous_const.prodMk continuous_id)))
@[simp, grind =] theorem diagramRightCosetTopQuandleEquiv_mk
    (hQ : IsProfinitelyConnected D.Limit) (x : D.Limit) (γ : ProfiniteInnDiagram D hsurj) :
    diagramRightCosetTopQuandleEquiv D hsurj hproj hQ x
      (RightCosetQuandle.mk (diagramInnStabilizer hsurj x) (diagramSymmInn hsurj hproj x) γ) =
      rDiagramInnSmul x γ := rfl

end FiniteDirected
end DiagramCosets

/-! ### 4. Topological and Profinite Right Coset Quandles -/

namespace RightCosetQuandle

/-- For any proper subgroup `H ≠ ⊤` of `G`, `RightCosetQuandle H h` is nontrivial. -/
theorem nontrivial_of_ne_top {G : Type*} [Group G] {H : Subgroup G} (hH : H ≠ ⊤) (h : G) :
    Nontrivial (RightCosetQuandle H h) := by
  have hex : ∃ g : G, g ∉ H := by
    by_contra hall; push Not at hall; exact hH ((Subgroup.eq_top_iff' H).mpr hall)
  obtain ⟨g, hg⟩ := hex
  exact ⟨⟨mk H h g, mk H h 1, fun heq ↦ hg (by rwa [mk_eq_mk_iff, one_mul, inv_mem_iff] at heq)⟩⟩
/-- `RightCosetQuandle H h` is compact whenever `G` is compact. -/
instance instCompactSpace {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {H : Subgroup G} {h : G} : CompactSpace (RightCosetQuandle H h) :=
  (homeomorphQuotient H h).symm.compactSpace
/-- A continuous group homomorphism `φ : G →* Γ` induces a continuous `RightCosetQuandle.map`. -/
theorem continuous_map {G Γ : Type*} [Group G] [TopologicalSpace G] [Group Γ] [TopologicalSpace Γ]
    (H : Subgroup G) (h : G) [IsCentralInSubgroup H h] (φ : G →* Γ) (hφ : Continuous φ) :
    Continuous (map H h φ) :=
  isQuotientMap_mk.continuous_iff.mpr <|
    (isQuotientMap_mk (H := H.map φ) (h := φ h)).continuous.comp hφ

section TopologicalGroup
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- In a topological group `G`, the projection `mk H h : G → RightCosetQuandle H h` is open. -/
theorem isOpenMap_mk {H : Subgroup G} {h : G} : IsOpenMap (mk H h) := by
  intro U hU; rw [← isQuotientMap_mk.isOpen_preimage]
  have hpre : mk H h ⁻¹' (mk H h '' U) = ⋃ k ∈ H, (fun x : G ↦ k * x) ⁻¹' U := by
    ext x; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, mk_eq_mk_iff]
    refine ⟨fun ⟨u, huU, hux⟩ ↦ ?_, fun ⟨k, hk, hkx⟩ ↦ ⟨k * x, hkx, ?_⟩⟩
    · have hk : u * x⁻¹ ∈ H := by simpa only [mul_inv_rev, inv_inv] using H.inv_mem hux
      exact ⟨u * x⁻¹, hk, by simpa only [inv_mul_cancel_right] using huU⟩
    · have heq : x * (k * x)⁻¹ = k⁻¹ := by group
      rw [heq]; exact H.inv_mem hk
  rw [hpre]; exact isOpen_biUnion fun k _ ↦ hU.preimage (continuous_const.mul continuous_id)
private theorem isQuotientMap_prodMap_mk {H : Subgroup G} {h : G} :
    Topology.IsQuotientMap (Prod.map (mk H h) (mk H h)) :=
  (isOpenMap_mk.prodMap isOpenMap_mk).isQuotientMap
    (isQuotientMap_mk.continuous.prodMap isQuotientMap_mk.continuous)
    (mk_surjective.prodMap mk_surjective)
/-- For any topological group `G`, `H ≤ G`, and `h ∈ Z(H)`, `RightCosetQuandle H h` is a
topological quandle under the quotient topology. -/
instance isTopologicalQuandle {H : Subgroup G} {h : G} [IsCentralInSubgroup H h] :
    IsTopologicalQuandle (RightCosetQuandle H h) :=
  ⟨isQuotientMap_prodMap_mk.continuous_iff.mpr
      (show Continuous (fun p : G × G ↦ mk H h (p.2 * p.1⁻¹ * h * p.1)) from
        isQuotientMap_mk.continuous.comp
          (((continuous_snd.mul continuous_fst.inv).mul continuous_const).mul continuous_fst)),
   isQuotientMap_prodMap_mk.continuous_iff.mpr
      (show Continuous (fun p : G × G ↦ mk H h (p.2 * p.1⁻¹ * h⁻¹ * p.1)) from
        isQuotientMap_mk.continuous.comp
          (((continuous_snd.mul continuous_fst.inv).mul continuous_const).mul continuous_fst))⟩
/-- In a topological group `G`, `H` is closed in `G` iff `RightCosetQuandle H h` is `T2Space`. -/
theorem isClosed_iff_t2Space (H : Subgroup G) (h : G) :
    IsClosed (H : Set G) ↔ T2Space (RightCosetQuandle H h) := by
  refine ⟨fun hH ↦ ?_, fun _ ↦ ?_⟩
  · rw [t2_iff_isClosed_diagonal, ← isQuotientMap_prodMap_mk.isClosed_preimage]
    have hpre : Prod.map (mk H h) (mk H h) ⁻¹' Set.diagonal (RightCosetQuandle H h) =
        (fun p : G × G ↦ p.2 * p.1⁻¹) ⁻¹' (H : Set G) := by
      ext ⟨g₁, g₂⟩
      simp only [Set.mem_preimage, Prod.map_apply, Set.mem_diagonal_iff, mk_eq_mk_iff]; rfl
    rw [hpre]; exact hH.preimage (continuous_snd.mul continuous_fst.inv)
  · have hpre : mk H h ⁻¹' ({mk H h 1} : Set (RightCosetQuandle H h)) = (H : Set G) := by
      ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, mk_eq_mk_iff, one_mul, inv_mem_iff]
      rfl
    rw [← hpre]; exact isClosed_singleton.preimage isQuotientMap_mk.continuous

end TopologicalGroup

private def mapOfSubgroup {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (H₁ : Subgroup G₁) (h₁ : G₁) [IsCentralInSubgroup H₁ h₁]
    (H₂ : Subgroup G₂) (h₂ : G₂) [IsCentralInSubgroup H₂ h₂]
    (φ : G₁ →* G₂) (hH : H₁.map φ ≤ H₂) (hh : φ h₁ = h₂) :
    RightCosetQuandle H₁ h₁ →◃ RightCosetQuandle H₂ h₂ where
  toFun q := Quotient.liftOn q.coset (fun g ↦ mk H₂ h₂ (φ g)) fun g₁ g₂ hg ↦ by
    have hrel : (QuotientGroup.rightRel H₁).r g₁ g₂ := hg
    rw [QuotientGroup.rightRel_apply] at hrel; rw [mk_eq_mk_iff, ← map_inv, ← map_mul]
    exact hH (Subgroup.mem_map_of_mem φ hrel)
  map_act' := by
    intro y x; induction x using ind with | hmk g => induction y using ind with | hmk k =>
    change mk H₂ h₂ (φ (g * k⁻¹ * h₁ * k)) = mk H₂ h₂ (φ g * (φ k)⁻¹ * h₂ * φ k)
    simp only [map_mul, map_inv, hh, mul_assoc]
/-- For a profinite group `G`, closed subgroup `H ≤ G`, and `h ∈ Z(H)`, `RightCosetQuandle H h` is
a profinite quandle. -/
theorem isProfiniteQuandle_of_isClosed {G : Type u} [Group G] [TopologicalSpace G]
    [IsProfiniteGroup G] (H : Subgroup G) (hH : IsClosed (H : Set G)) (h : G)
    [IsCentralInSubgroup H h] : IsProfiniteQuandle (RightCosetQuandle H h) := by
  have _ : CompactSpace G := IsProfiniteGroup.compactSpace
  obtain ⟨Λ, _, _, _, S, _, ⟨e⟩⟩ := IsProfiniteGroup.exists_limit_equiv (G := G)
  let π := fun α : Λ ↦ (S.proj α).comp e.toMonoidHom
  have hπ : ∀ ⦃α β : Λ⦄ (hαβ : α ≤ β) (x : G), S.map hαβ (π β x) = π α x :=
    fun _ _ hαβ x ↦ S.map_proj hαβ (e x)
  let f := fun α : Λ ↦ map H h (π α)
  let tr := fun {α β : Λ} (hαβ : α ≤ β) ↦
    mapOfSubgroup (H.map (π β)) (π β h) (H.map (π α)) (π α h) (S.map hαβ)
      (by rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨k, hk, (hπ hαβ k).symm⟩) (hπ hαβ h)
  let D : QuandleInverseSystem.{u, u} Λ :=
    { obj := fun α ↦ (f α).rackRange
      map := fun {α β} hαβ ↦
        { toFun := fun y ↦ ⟨tr hαβ y.1, by
            obtain ⟨q, hq⟩ := (f β).mem_rackRange.mp y.2; refine (f α).mem_rackRange.mpr ⟨q, ?_⟩
            induction q using ind with
            | hmk g => rw [← hq]; exact congrArg (mk _ _) (hπ hαβ g).symm⟩
          map_act' := by intro x y; exact Subtype.ext (tr hαβ).map_act }
      map_refl := fun α ↦ ShelfHom.ext <| funext fun ⟨y₁, _⟩ ↦ Subtype.ext <| by
        induction y₁ using ind with | hmk z => exact congrArg (mk _ _) (S.map_refl_apply α z)
      map_trans := fun {_ _ _} h₁ h₂ ↦ ShelfHom.ext <| funext fun ⟨y₁, _⟩ ↦ Subtype.ext <| by
        induction y₁ using ind with | hmk z => exact congrArg (mk _ _) (S.map_trans_apply h₁ h₂ z) }
  have _ : ∀ α : Λ, Finite (D.obj α) := fun α ↦ inferInstanceAs (Finite (f α).rackRange)
  let cTo : ∀ α : Λ, RightCosetQuandle H h →◃ D.obj α := fun α ↦ (f α).rackRangeRestrict
  have hcTo : ∀ ⦃α β : Λ⦄ (hαβ : α ≤ β), (D.map hαβ).comp (cTo β) = cTo α :=
    fun _ _ hαβ ↦ ShelfHom.ext <| funext fun q ↦ Subtype.ext <| by
      induction q using ind with | hmk g => exact congrArg (mk _ _) (hπ hαβ g)
  let Ψ : RightCosetQuandle H h →◃ D.Limit := D.lift cTo hcTo
  have hΨ_cont : Continuous Ψ := (D.continuous_lift_iff cTo hcTo).mpr fun α ↦ by
    let _ : TopologicalSpace (S.obj α) := ⊥; let _ : TopologicalSpace (D.obj α) := ⊥
    have _ : DiscreteTopology (S.obj α) := ⟨rfl⟩
    refine isQuotientMap_mk.continuous_iff.mpr (continuous_def.mpr fun U _ ↦ ?_)
    let W : Set (S.obj α) := mk (H.map (π α)) (π α h) ⁻¹' (Subtype.val '' U)
    have hpre : (cTo α ∘ mk H h) ⁻¹' U = π α ⁻¹' W := by
      ext g; simp only [Set.mem_preimage, Function.comp_apply, W, Set.mem_image]
      exact ⟨fun hg ↦ ⟨cTo α (mk H h g), hg, rfl⟩,
        fun ⟨y, hyU, hy⟩ ↦ by rwa [show cTo α (mk H h g) = y from Subtype.ext hy.symm]⟩
    rw [hpre]; exact (isOpen_discrete W).preimage ((S.continuous_proj α).comp e.continuous)
  have hΨ_inj : Function.Injective Ψ := fun q₁ q₂ hΨeq ↦ by
    induction q₁ using ind with | hmk g₁ => induction q₂ using ind with | hmk g₂ =>
    rw [mk_eq_mk_iff, ← SetLike.mem_coe, ← hH.closure_eq, mem_closure_iff]; intro V hV hxV
    have hex : e (g₂ * g₁⁻¹) ∈ ⇑e.symm ⁻¹' V := by
      change e.symm (e (g₂ * g₁⁻¹)) ∈ V; rwa [e.symm_apply_apply]
    obtain ⟨_, ⟨α, y, rfl⟩, hey, hsub⟩ := S.isTopologicalBasis_slimBasis.mem_nhds_iff.mp
      ((hV.preimage e.symm.continuous).mem_nhds hex)
    have hα : mk (H.map (π α)) (π α h) (π α g₁) = mk (H.map (π α)) (π α h) (π α g₂) :=
      congrArg Subtype.val (congrArg (fun w : D.Limit ↦ w α) hΨeq)
    rw [mk_eq_mk_iff, ← map_inv, ← map_mul] at hα; obtain ⟨k, hkH, hkπ⟩ := hα
    have hkV : e.symm (e k) ∈ V := hsub (hkπ.trans hey)
    rw [e.symm_apply_apply] at hkV; exact ⟨k, hkV, hkH⟩
  have hproj : ∀ α : Λ, Function.Surjective (D.proj α) := fun α y ↦
    let ⟨q, hq⟩ := (f α).surjective_rackRangeRestrict y; ⟨Ψ q, hq⟩
  have hDense : Dense (Ψ.rackRange : Set D.Limit) :=
    (D.dense_subquandle_iff_surjective_proj_of_surjective hproj Ψ.rackRange).mpr fun α y ↦
      let ⟨q, hq⟩ := (f α).surjective_rackRangeRestrict y; ⟨Ψ.rackRangeRestrict q, hq⟩
  have hClosed : IsClosed (Ψ.rackRange : Set D.Limit) :=
    Ψ.coe_rackRange ▸ (isCompact_range hΨ_cont).isClosed
  have hΨ_surj : Function.Surjective Ψ := fun q ↦ Ψ.mem_rackRange.mp <| by
    rw [← SetLike.mem_coe, ← hClosed.closure_eq, hDense.closure_eq]; trivial
  exact ⟨Λ, inferInstance, inferInstance, inferInstance, D, inferInstance,
    ⟨TopQuandleEquiv.ofBijectiveContinuous Ψ ⟨hΨ_inj, hΨ_surj⟩ hΨ_cont⟩⟩
/-- For a profinite group `G`, `H ≤ G`, and `h ∈ Z(H)`, `RightCosetQuandle H h` is a profinite
quandle if and only if `H` is closed in `G`. -/
theorem isProfiniteQuandle_iff_isClosed {G : Type u} [Group G] [TopologicalSpace G]
    [IsProfiniteGroup G] (H : Subgroup G) (h : G) [IsCentralInSubgroup H h] :
    IsProfiniteQuandle (RightCosetQuandle H h) ↔ IsClosed (H : Set G) :=
  ⟨fun hProf ↦ by
      have _ : T2Space (RightCosetQuandle H h) := @IsProfiniteQuandle.t2Space _ _ _ hProf
      exact (isClosed_iff_t2Space H h).mpr inferInstance,
   fun hH ↦ isProfiniteQuandle_of_isClosed H hH h⟩
/-- Group homomorphism `G →* RightAut (RightCosetQuandle H h)` induced by `rCosetSmul`. -/
def rCosetRightAutHom {G : Type*} [Group G] (H : Subgroup G) (h : G) [IsCentralInSubgroup H h] :
    G →* RightAut (RightCosetQuandle H h) where
  toFun x := MulOpposite.op
    { toFun := fun q ↦ rCosetSmul q x, invFun := fun q ↦ rCosetSmul q x⁻¹
      left_inv := fun q ↦ by dsimp; rw [← rCosetSmul_mul, mul_inv_cancel, rCosetSmul_one]
      right_inv := fun q ↦ by dsimp; rw [← rCosetSmul_mul, inv_mul_cancel, rCosetSmul_one]
      map_act' := fun {y z} ↦ rCosetSmul_rAct z y x }
  map_one' := MulOpposite.unop_injective (ShelfEquiv.ext rCosetSmul_one)
  map_mul' x₁ x₂ := MulOpposite.unop_injective (ShelfEquiv.ext fun q ↦ rCosetSmul_mul q x₁ x₂)
@[simp, grind =] theorem rAutSmul_rCosetRightAutHom {G : Type*} [Group G]
    (H : Subgroup G) (h : G) [IsCentralInSubgroup H h] (q : RightCosetQuandle H h) (x : G) :
    rAutSmul q (rCosetRightAutHom H h x) = rCosetSmul q x := rfl
private theorem rCosetRightAutHom_conj {G : Type*} [Group G] (H : Subgroup G) (h : G)
    [IsCentralInSubgroup H h] (x : G) :
    rCosetRightAutHom H h (x⁻¹ * h * x) = symmAut (mk H h x) := by
  apply MulOpposite.unop_injective; refine ShelfEquiv.ext fun q ↦ ?_
  induction q using ind with | hmk k =>
  change rCosetSmul (mk H h k) (x⁻¹ * h * x) = rAct (mk H h k) (mk H h x)
  rw [rCosetSmul_mk, rAct_mk]; congr 1; group
/-- If `RightCosetQuandle H h` over a topological group `G` is profinite and `G` is topologically
generated by conjugates `{(g δ)⁻¹ * h * g δ}`, then `RightCosetQuandle H h` is profinitely
connected. -/
theorem isProfinitelyConnected_of_isProfiniteQuandle {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (h : G) [IsCentralInSubgroup H h]
    [IsProfiniteQuandle (RightCosetQuandle H h)] {Δ : Type*} (g : Δ → G)
    (hgen : TopologicallyGenerates (Set.range fun δ : Δ ↦ (g δ)⁻¹ * h * g δ)) :
    IsProfinitelyConnected (RightCosetQuandle H h) := by
  let G₀ : Subgroup G := Subgroup.closure (Set.range fun δ : Δ ↦ (g δ)⁻¹ * h * g δ)
  have hmem : ∀ z ∈ G₀, rCosetRightAutHom H h z ∈ RightInn (RightCosetQuandle H h) := by
    intro z hz; induction hz using Subgroup.closure_induction with
    | mem _ hu => obtain ⟨δ, rfl⟩ := hu; rw [rCosetRightAutHom_conj]; exact symmAut_mem_rightInn _
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
    | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
  refine ⟨inferInstance, fun x y ↦ ?_⟩
  induction x using ind with | hmk a => induction y using ind with | hmk b =>
  let Orb : Set (RightCosetQuandle H h) := profiniteInnOrbitSubquandle {mk H h a}
  let C : Set G := (fun z : G ↦ mk H h (a * z)) ⁻¹' Orb
  have hCClosed : IsClosed C := (isClosed_profiniteInnOrbitSubquandle
    isCompact_singleton).preimage (isQuotientMap_mk.continuous.comp
      (continuous_const.mul continuous_id))
  have hsub : (G₀ : Set G) ⊆ C := fun z hz ↦
    let γ : RightInn (RightCosetQuandle H h) := ⟨rCosetRightAutHom H h z, hmem z hz⟩
    ⟨mk H h a, rfl, toProfiniteInn γ,
      (rProfiniteInnSmul_toProfiniteInn (mk H h a) γ).trans (rCosetSmul_mk a z)⟩
  have hCuniv : C = Set.univ := Set.eq_univ_of_univ_subset <| by
    rw [topologicallyGenerates_def] at hgen
    rw [← hgen, ← hCClosed.closure_eq]; exact closure_mono hsub
  have hab : a⁻¹ * b ∈ C := hCuniv ▸ trivial
  obtain ⟨_, rfl, γ, hγ⟩ := hab; dsimp only at hγ; rw [mul_inv_cancel_left] at hγ; exact ⟨γ, hγ⟩
/-- For a profinite group `G`, closed subgroup `H ≤ G`, `h ∈ Z(H)`, and any family `g : Δ → G`
(in particular any system of right coset representatives of `H` in `G`) such that the conjugates
`{(g δ)⁻¹ * h * g δ}` topologically generate `G`, `RightCosetQuandle H h` is both a profinite
quandle and profinitely connected. -/
theorem isProfinitelyConnected_of_topologicallyGenerates {G : Type u} [Group G] [TopologicalSpace G]
    [IsProfiniteGroup G] (H : Subgroup G) (hH : IsClosed (H : Set G)) (h : G)
    [IsCentralInSubgroup H h] {Δ : Type*} (g : Δ → G)
    (hgen : TopologicallyGenerates (Set.range fun δ : Δ ↦ (g δ)⁻¹ * h * g δ)) :
    IsProfiniteQuandle (RightCosetQuandle H h) ∧
      @IsProfinitelyConnected (RightCosetQuandle H h) _ _
        (isProfiniteQuandle_of_isClosed H hH h) := by
  let _ : IsProfiniteQuandle (RightCosetQuandle H h) := isProfiniteQuandle_of_isClosed H hH h
  exact ⟨‹_›, isProfinitelyConnected_of_isProfiniteQuandle H h g hgen⟩
/-- Because `h` is central in `H`, any family `g : Δ → G` covering all right cosets of `H` in `G`
attains the entire conjugacy set `{x⁻¹ * h * x | x : G}`. -/
theorem range_conj_eq_of_cosetReps {G : Type*} [Group G] (H : Subgroup G) (h : G)
    [IsCentralInSubgroup H h] {Δ : Type*} (g : Δ → G)
    (hreps : ∀ x : G, ∃ δ : Δ, (QuotientGroup.rightRel H).r x (g δ)) :
    Set.range (fun δ : Δ ↦ (g δ)⁻¹ * h * g δ) = Set.range (fun x : G ↦ x⁻¹ * h * x) := by
  ext y; refine ⟨fun ⟨δ, hy⟩ ↦ ⟨g δ, hy⟩, fun ⟨x, hy⟩ ↦ ?_⟩
  subst hy; obtain ⟨δ, hδ⟩ := hreps x; rw [QuotientGroup.rightRel_apply] at hδ; refine ⟨δ, ?_⟩
  calc (g δ)⁻¹ * h * g δ
      = x⁻¹ * ((g δ * x⁻¹)⁻¹ * (h * (g δ * x⁻¹))) * x := by group
    _ = x⁻¹ * ((g δ * x⁻¹)⁻¹ * ((g δ * x⁻¹) * h)) * x := by
        rw [IsCentralInSubgroup.comm (g δ * x⁻¹) hδ]
    _ = x⁻¹ * h * x := by group
/-- Independence of right coset representatives in topological generation by conjugates of
`h ∈ Z(H)`. -/
theorem topologicallyGenerates_conj_iff_of_cosetReps {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) (h : G) [IsCentralInSubgroup H h] {Δ : Type*} (g : Δ → G)
    (hreps : ∀ x : G, ∃ δ : Δ, (QuotientGroup.rightRel H).r x (g δ)) :
    TopologicallyGenerates (Set.range fun δ : Δ ↦ (g δ)⁻¹ * h * g δ) ↔
      TopologicallyGenerates (Set.range fun x : G ↦ x⁻¹ * h * x) := by
  rw [range_conj_eq_of_cosetReps H h g hreps]

end RightCosetQuandle

end Papers.arxiv_2406_15387
