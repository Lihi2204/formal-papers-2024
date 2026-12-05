module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jean Goubault-Larrecq,
"A Few Projective Classes of (Non-Hausdorff) Topological Spaces",
arXiv:2404.18614 (v2), https://arxiv.org/abs/2404.18614v2.
Original paper copyright (c) 2024 Jean Goubault-Larrecq (with Open Access CC-BY notice applied
by the author), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2404_18614.ProjectiveClasses
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
# Identity-Bonding Limits, Stone's Counterexample, and Baire Space

This module constructs the identity-bonding projective limit realization,
Stone's sequential counterexample, finite-subproduct projective limits, and the Baire space /
lifted Baire space counterexamples from Section 3 of Jean Goubault-Larrecq,
*A Few Projective Classes of (Non-Hausdorff) Topological Spaces* (`arXiv:2404.18614v2`).

## Main declarations

* **Identity-bonding projective systems**:
  - `Papers.arxiv_2404_18614.antitoneTopologyInverseLimitHomeomorph`,
    `Papers.arxiv_2404_18614.antitoneTopologyDiagram`,
    `Papers.arxiv_2404_18614.antitoneTopologyCone`, and
    `Papers.arxiv_2404_18614.isLimitAntitoneTopologyCone`.
* **Stone's counterexample**:
  - `Papers.arxiv_2404_18614.stoneTopology`, `Papers.arxiv_2404_18614.StoneSpace`,
    `Papers.arxiv_2404_18614.stoneSpaceHomeomorphSum`,
    `Papers.arxiv_2404_18614.instNoetherianSpaceStoneSpace`,
    `Papers.arxiv_2404_18614.instCompactSpaceStoneSpace`,
    `Papers.arxiv_2404_18614.not_quasiSober_stoneSpace`,
    `Papers.arxiv_2404_18614.iInf_stoneTopology`,
    `Papers.arxiv_2404_18614.stoneInverseLimitHomeomorph`,
    `Papers.arxiv_2404_18614.stoneDiagram`, `Papers.arxiv_2404_18614.stoneCone`, and
    `Papers.arxiv_2404_18614.isLimitStoneCone`.
* **Products as `Finset`-indexed projective limits and Baire space**:
  - `Papers.arxiv_2404_18614.finsetProductDiagram`,
    `Papers.arxiv_2404_18614.finsetProductConeOfFan`,
    `Papers.arxiv_2404_18614.finsetProductConeIsLimitEquiv`,
    `Papers.arxiv_2404_18614.isLimitFinsetProductCone`,
    `Papers.arxiv_2404_18614.piHomeomorphFinsetInverseLimit`,
    `Papers.arxiv_2404_18614.finsetPiDiagram`, `Papers.arxiv_2404_18614.finsetPiCone`,
    `Papers.arxiv_2404_18614.isLimitFinsetPiCone`, and
    `Papers.arxiv_2404_18614.isLimitLiftFinsetPiCone`.
  - `Papers.arxiv_2404_18614.stablyLocallyCompactSpace_finset_nat_pi`,
    `Papers.arxiv_2404_18614.stablyCompactSpace_topLift_finset_nat_pi`,
    `Papers.arxiv_2404_18614.interior_eq_empty_nat_pi`,
    `Papers.arxiv_2404_18614.not_locallyCompactSpace_nat_pi`,
    `Papers.arxiv_2404_18614.eq_univ_of_isCompactSaturated_of_interior_nonempty_topLift_nat_pi`,
    `Papers.arxiv_2404_18614.exists_isCompact_interior_nonempty_ne_univ_topLift_nat_pi`,
    `Papers.arxiv_2404_18614.not_locallyCompactSpace_topLift_nat_pi`, and
    `Papers.arxiv_2404_18614.not_stablyCompactSpace_topLift_nat_pi`.

## Source correspondence

* `projlim.tex` (`arXiv:2404.18614v2`), Section 3:
  - `\label{exa:Stone}`,
    `\label{corl:Baire:lift}`.

## Formalization notes

* In `arXiv:2404.18614v2`, Example 3.1, the informal paraphrase describes
  $X_n$ as the disjoint sum of $\{0, 1, \dots, n\}$ (discrete) and $\{n, n + 1, \dots\}$
  (cofinite); partitioning $\mathbb{N}$ cleanly at $n$ uses $\{0, 1, \dots, n - 1\}$ (`k < n`) and
  $\{n, n + 1, \dots\}$ (`n ≤ k`), formalized in `stoneSpaceHomeomorphSum`.
* In `arXiv:2404.18614v2`, proof of Corollary 3.6 (`\label{corl:Baire:lift}`, lines 828–831), the
  intermediate sentence states that the only compact subset $K$ of $(\mathbb{N}^{\mathbb{N}})_\bot$
  with nonempty interior is the whole space. Because every subset containing $\bot$ is compact in
  $X_\bot$ (see `exists_isCompact_interior_nonempty_ne_univ_topLift_nat_pi`), the intended
  statement is for compact *saturated* subsets $K$
  (`eq_univ_of_isCompactSaturated_of_interior_nonempty_topLift_nat_pi`), which suffices directly
  for the conclusion `¬ LocallyCompactSpace (TopLift (ℕ → ℕ))`.
-/

@[expose] public section

namespace Papers.arxiv_2404_18614

open CategoryTheory CategoryTheory.Limits Filter Function Set TopologicalSpace Topology
open PaperLib PaperLib.TopologicalSpace

universe u v w

/-! ### 1. Identity-Bonding Projective Systems -/

section AntitoneTopologyLimit

/-- If `τ : Γ → TopologicalSpace E` is a family of topologies on a fixed type `E` over a nonempty
directed preorder `Γ`, then `E` equipped with the infimum topology `⨅ γ, τ γ` (the coarsest
topology finer than every `τ γ`) is canonically homeomorphic to the concrete directed inverse limit
of `(E, τ γ)` along identity bonding maps. -/
noncomputable def antitoneTopologyInverseLimitHomeomorph
    {Γ : Type v} [Preorder Γ] [IsDirectedOrder Γ] [Nonempty Γ]
    {E : Type u} (τ : Γ → TopologicalSpace E) :
    @Homeomorph E
      (Topology.DirectedInverseLimit (fun _ : Γ ↦ E) (fun _ _ _ x ↦ x))
      (⨅ γ, τ γ)
      (@Topology.DirectedInverseLimit.instTopologicalSpace Γ _
        (fun _ ↦ E) (fun _ _ _ x ↦ x) τ) := by
  let tLim : TopologicalSpace E := ⨅ γ, τ γ
  let tDir : TopologicalSpace
      (Topology.DirectedInverseLimit (fun _ : Γ ↦ E) (fun _ _ _ x ↦ x)) :=
    @Topology.DirectedInverseLimit.instTopologicalSpace Γ _ (fun _ ↦ E) (fun _ _ _ x ↦ x) τ
  let e := (Topology.DirectedInverseLimit.equivConst Γ E).symm
  have hcont_to : Continuous[tLim, tDir] e :=
    @Topology.DirectedInverseLimit.continuous_lift Γ _ (fun _ ↦ E) (fun _ _ _ x ↦ x) E
      (fun _ ↦ id) (fun _ _ _ _ ↦ rfl) tLim τ
      fun γ ↦ continuous_id_iff_le.mpr (iInf_le τ γ)
  have hcont_inv : Continuous[tDir, tLim] e.symm := by
    rw [continuous_iff_le_induced]
    change tDir ≤ (⨅ γ, τ γ).induced (Topology.DirectedInverseLimit.equivConst Γ E)
    rw [induced_iInf]
    refine le_iInf fun γ ↦ ?_
    have h_eq :
        (Topology.DirectedInverseLimit.equivConst Γ E :
          Topology.DirectedInverseLimit (fun _ : Γ ↦ E) (fun _ _ _ x ↦ x) → E) =
        Topology.DirectedInverseLimit.proj γ := by
      ext x
      exact Topology.DirectedInverseLimit.equivConst_apply_eq Γ E x γ
    rw [h_eq]
    exact continuous_iff_le_induced.mp
      (@Topology.DirectedInverseLimit.continuous_proj Γ _ (fun _ ↦ E) (fun _ _ _ x ↦ x) τ γ)
  exact @Homeomorph.mk E
    (Topology.DirectedInverseLimit (fun _ : Γ ↦ E) (fun _ _ _ x ↦ x))
    tLim tDir e hcont_to hcont_inv

/-- Contravariant diagram `Γᵒᵖ ⥤ TopCat.{u}` associated to an antitone family of topologies
`τ : Γ → TopologicalSpace E` on a fixed carrier `E`, with identity bonding maps. -/
def antitoneTopologyDiagram {Γ : Type v} [Preorder Γ] {E : Type u}
    (τ : Γ → TopologicalSpace E) (hτ : Antitone τ) : Γᵒᵖ ⥤ TopCat.{u} where
  obj γ := @TopCat.of E (τ γ.unop)
  map {γ₁ γ₂} φ := @TopCat.ofHom E E (τ γ₁.unop) (τ γ₂.unop)
    (@ContinuousMap.mk E E (τ γ₁.unop) (τ γ₂.unop) id
      (continuous_id_iff_le.mpr (hτ (leOfHom φ.unop))))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Canonical cone with vertex `(E, ⨅ γ, τ γ)` over `antitoneTopologyDiagram τ hτ`. -/
def antitoneTopologyCone {Γ : Type v} [Preorder Γ] {E : Type u}
    (τ : Γ → TopologicalSpace E) (hτ : Antitone τ) :
    Cone (antitoneTopologyDiagram τ hτ) where
  pt := @TopCat.of E (⨅ γ, τ γ)
  π :=
    { app := fun γ ↦ @TopCat.ofHom E E (⨅ δ, τ δ) (τ γ.unop)
        (@ContinuousMap.mk E E (⨅ δ, τ δ) (τ γ.unop) id
          (continuous_id_iff_le.mpr (iInf_le τ γ.unop)))
      naturality := fun _ _ _ ↦ rfl }

/-- Over any nonempty directed preorder `Γ`, `antitoneTopologyCone τ hτ` is a limit cone in
`TopCat.{u}`, realizing `(E, ⨅ γ, τ γ)` as the categorical projective limit of `(E, τ γ)`. -/
noncomputable def isLimitAntitoneTopologyCone {Γ : Type v} [Preorder Γ] [Nonempty Γ]
    [IsDirectedOrder Γ] {E : Type u} (τ : Γ → TopologicalSpace E) (hτ : Antitone τ) :
    IsLimit (antitoneTopologyCone τ hτ) where
  lift s := by
    let γ₀ : Γ := Classical.arbitrary Γ
    let g : s.pt → E := fun z ↦ s.π.app (Opposite.op γ₀) z
    have hconst : ∀ (γ : Γ) (z : s.pt), (s.π.app (Opposite.op γ) z : E) = g z := by
      intro γ z
      obtain ⟨δ, hγδ, h₀δ⟩ := exists_ge_ge γ γ₀
      have h₁ : (s.π.app (Opposite.op δ) z : E) = s.π.app (Opposite.op γ) z :=
        ConcreteCategory.congr_hom (s.w (homOfLE hγδ).op) z
      have h₂ : (s.π.app (Opposite.op δ) z : E) = g z :=
        ConcreteCategory.congr_hom (s.w (homOfLE h₀δ).op) z
      exact h₁.symm.trans h₂
    have hg_cont : Continuous[s.pt.str, ⨅ γ, τ γ] g := by
      rw [continuous_iff_coinduced_le, le_iInf_iff]
      intro γ
      rw [← continuous_iff_coinduced_le]
      have heq : g = fun z : s.pt ↦ (s.π.app (Opposite.op γ) z : E) :=
        funext fun z ↦ (hconst γ z).symm
      rw [heq]
      exact (s.π.app (Opposite.op γ)).hom.continuous
    exact @TopCat.ofHom s.pt E s.pt.str (⨅ γ, τ γ)
      (@ContinuousMap.mk s.pt E s.pt.str (⨅ γ, τ γ) g hg_cont)
  fac s j := by
    ext z
    let γ₀ : Γ := Classical.arbitrary Γ
    obtain ⟨δ, hjδ, h₀δ⟩ := exists_ge_ge j.unop γ₀
    have h₁ : (s.π.app (Opposite.op δ) z : E) = s.π.app j z :=
      ConcreteCategory.congr_hom (s.w (homOfLE hjδ).op) z
    have h₂ : (s.π.app (Opposite.op δ) z : E) = s.π.app (Opposite.op γ₀) z :=
      ConcreteCategory.congr_hom (s.w (homOfLE h₀δ).op) z
    exact h₂.symm.trans h₁
  uniq s m hm := by
    let γ₀ : Γ := Classical.arbitrary Γ
    ext z
    exact ConcreteCategory.congr_hom (hm (Opposite.op γ₀)) z

end AntitoneTopologyLimit

/-! ### 2. Stone's Counterexample -/

section StoneCounterexample

private lemma noetherianSpace_sum {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [NoetherianSpace α] [NoetherianSpace β] : NoetherianSpace (α ⊕ β) := by
  let S : Bool → Set (α ⊕ β) := fun b ↦ if b then range Sum.inl else range Sum.inr
  have hS : ∀ b : Bool, NoetherianSpace (S b) := fun b ↦ by
    cases b
    · exact NoetherianSpace.range Sum.inr continuous_inr
    · exact NoetherianSpace.range Sum.inl continuous_inl
  have huniv : (⋃ b : Bool, S b) = univ := by
    ext x; cases x with
    | inl a => exact iff_of_true (mem_iUnion.mpr ⟨true, ⟨a, rfl⟩⟩) (mem_univ _)
    | inr b => exact iff_of_true (mem_iUnion.mpr ⟨false, ⟨b, rfl⟩⟩) (mem_univ _)
  have hU : NoetherianSpace (⋃ b : Bool, S b) := NoetherianSpace.iUnion S
  rw [huniv] at hU
  exact noetherian_univ_iff.mp hU

/-- Stone's $n$-th topology on `ℕ`, defined by declaring $C \subseteq \mathbb{N}$ closed if and
only if $C \cap [n, \infty)$ is finite or $[n, \infty) \subseteq C$. -/
@[instance_reducible]
def stoneTopology (n : ℕ) : TopologicalSpace ℕ :=
  TopologicalSpace.ofClosed
    {C : Set ℕ | (C ∩ Ici n).Finite ∨ Ici n ⊆ C}
    (Or.inl (by simp))
    (fun A hA ↦ by
      by_cases hall : ∀ C ∈ A, Ici n ⊆ C
      · exact Or.inr (subset_sInter hall)
      · push Not at hall
        obtain ⟨C₀, hC₀A, hnot⟩ := hall
        rcases hA hC₀A with hfin | hsub
        · exact Or.inl (hfin.subset (inter_subset_inter_left _ (sInter_subset_of_mem hC₀A)))
        · exact False.elim (hnot hsub))
    (fun C₁ h₁ C₂ h₂ ↦ by
      rcases h₁ with h₁fin | h₁sub
      · rcases h₂ with h₂fin | h₂sub
        · rw [mem_ofPred_eq, union_inter_distrib_right]
          exact Or.inl (h₁fin.union h₂fin)
        · exact Or.inr (h₂sub.trans subset_union_right)
      · exact Or.inr (h₁sub.trans subset_union_left))

/-- Characterization of closed sets in `stoneTopology n`. -/
theorem isClosed_stoneTopology_iff (n : ℕ) {C : Set ℕ} :
    IsClosed[stoneTopology n] C ↔ (C ∩ Ici n).Finite ∨ Ici n ⊆ C := by
  rw [← @isOpen_compl_iff ℕ C (stoneTopology n)]
  change Cᶜᶜ ∈ {D : Set ℕ | (D ∩ Ici n).Finite ∨ Ici n ⊆ D} ↔ _
  rw [compl_compl]
  rfl

/-- Type carrier for the $n$-th stage $X_n$ of Stone's counterexample (`ℕ` equipped with
`stoneTopology n`). -/
def StoneSpace : ℕ → Type
  | _ => ℕ

/-- Stage topology on `StoneSpace n`. -/
instance instTopologicalSpaceStoneSpace (n : ℕ) : TopologicalSpace (StoneSpace n) :=
  stoneTopology n

/-- `StoneSpace n` is nonempty. -/
instance instNonemptyStoneSpace (n : ℕ) : Nonempty (StoneSpace n) := ⟨(0 : ℕ)⟩

/-- `StoneSpace n` is nontrivial. -/
instance instNontrivialStoneSpace (n : ℕ) : Nontrivial (StoneSpace n) := ⟨⟨(0 : ℕ), (1 : ℕ), nofun⟩⟩

/-- Canonical equivalence from `ℕ` to `StoneSpace n`. -/
def toStone (n : ℕ) : ℕ ≃ StoneSpace n := Equiv.refl ℕ

/-- Canonical equivalence from `StoneSpace n` to `ℕ`. -/
def ofStone (n : ℕ) : StoneSpace n ≃ ℕ := Equiv.refl ℕ

@[simp, grind =] lemma toStone_symm (n : ℕ) : (toStone n).symm = ofStone n := rfl
@[simp, grind =] lemma ofStone_symm (n : ℕ) : (ofStone n).symm = toStone n := rfl
@[simp, grind =] lemma ofStone_toStone (n k : ℕ) : ofStone n (toStone n k) = k := rfl
@[simp, grind =] lemma toStone_ofStone (n : ℕ) (x : StoneSpace n) : toStone n (ofStone n x) = x :=
  rfl

/-- Characterization of closed subsets of `StoneSpace n`: $C \subseteq X_n$ is closed if and only
if $(C \cap [n, \infty))$ is finite or $[n, \infty) \subseteq C$. -/
theorem isClosed_stoneSpace_iff (n : ℕ) {C : Set (StoneSpace n)} :
    IsClosed C ↔ ((ofStone n '' C) ∩ Ici n).Finite ∨ Ici n ⊆ ofStone n '' C := by
  have himg : ofStone n '' C = (C : Set ℕ) := image_id C
  rw [himg]
  exact isClosed_stoneTopology_iff n

/-- As $n$ increases, `stoneTopology n` becomes finer (`stoneTopology n ≤ stoneTopology m` for
`m ≤ n`). -/
theorem stoneTopology_antitone : Antitone stoneTopology := by
  intro m n hmn
  rw [TopologicalSpace.le_def]
  intro U hU
  have hC : IsClosed[stoneTopology m] Uᶜ := (@isClosed_compl_iff ℕ (stoneTopology m) U).mpr hU
  have hC' : IsClosed[stoneTopology n] Uᶜ := by
    rw [isClosed_stoneTopology_iff] at hC ⊢
    have hIci : Ici n ⊆ Ici m := Ici_subset_Ici.mpr hmn
    rcases hC with hfin | hsub
    · exact Or.inl (hfin.subset (inter_subset_inter_right _ hIci))
    · exact Or.inr (hIci.trans hsub)
  exact (@isClosed_compl_iff ℕ (stoneTopology n) U).mp hC'

/-- Identity transition map `StoneSpace n → StoneSpace m` for `m ≤ n`. -/
def stoneBond ⦃m n : ℕ⦄ (_ : m ≤ n) (x : StoneSpace n) : StoneSpace m :=
  toStone m (ofStone n x)

@[simp, grind =]
lemma ofStone_stoneBond {m n : ℕ} (h : m ≤ n) (x : StoneSpace n) :
    ofStone m (stoneBond h x) = ofStone n x := rfl

/-- For `m ≤ n`, the identity transition map `stoneBond h : StoneSpace n → StoneSpace m` is
continuous. -/
theorem continuous_stoneBond {m n : ℕ} (h : m ≤ n) :
    Continuous (stoneBond h) :=
  continuous_id_iff_le.mpr (stoneTopology_antitone h)

/-- `StoneSpace n` is homeomorphic to the disjoint sum of the finite discrete prefix
`{k : ℕ // k < n}` and the cofinite tail `CofiniteTopology {k : ℕ // n ≤ k}`. -/
noncomputable def stoneSpaceHomeomorphSum (n : ℕ) :
    StoneSpace n ≃ₜ ({k : ℕ // k < n} ⊕ CofiniteTopology {k : ℕ // n ≤ k}) where
  toFun k :=
    if hk : ofStone n k < n then Sum.inl ⟨ofStone n k, hk⟩
    else Sum.inr (CofiniteTopology.of ⟨ofStone n k, Nat.le_of_not_lt hk⟩)
  invFun := Sum.elim (fun a ↦ toStone n a.1) (fun b ↦ toStone n (CofiniteTopology.of.symm b).1)
  left_inv k := by
    dsimp only
    split_ifs with hk <;> simp
  right_inv x := by
    rcases x with ⟨k, hk⟩ | b
    · dsimp only
      simp [hk]
    · have hnot : ¬ (CofiniteTopology.of.symm b).1 < n :=
        Nat.not_lt.mpr (CofiniteTopology.of.symm b).2
      dsimp only
      simp [hnot]
  continuous_toFun := by
    rw [continuous_iff_isClosed]
    intro S hS
    have hSr : IsClosed (Sum.inr ⁻¹' S) := hS.preimage continuous_inr
    rw [CofiniteTopology.isClosed_iff] at hSr
    rw [isClosed_stoneSpace_iff]
    rcases hSr with huniv | hfin
    · refine Or.inr fun m hm ↦ ?_
      have hnot : ¬ m < n := Nat.not_lt.mpr hm
      have hmem : CofiniteTopology.of ⟨m, hm⟩ ∈ Sum.inr ⁻¹' S := by rw [huniv]; exact mem_univ _
      refine ⟨toStone n m, ?_, rfl⟩
      change (if hk : m < n then Sum.inl ⟨m, hk⟩
        else Sum.inr (CofiniteTopology.of ⟨m, Nat.le_of_not_lt hk⟩)) ∈ S
      simpa [hnot] using hmem
    · refine Or.inl ?_
      let g : CofiniteTopology {k : ℕ // n ≤ k} → ℕ := fun b ↦ (CofiniteTopology.of.symm b).1
      refine (hfin.image g).subset ?_
      rintro m ⟨⟨x, hxS, rfl⟩, hm⟩
      have hnot : ¬ ofStone n x < n := Nat.not_lt.mpr hm
      refine ⟨CofiniteTopology.of ⟨ofStone n x, hm⟩, ?_, by simp [g]⟩
      change Sum.inr (CofiniteTopology.of ⟨ofStone n x, hm⟩) ∈ S
      have hxS' : (if hk : ofStone n x < n then Sum.inl ⟨ofStone n x, hk⟩
          else Sum.inr (CofiniteTopology.of ⟨ofStone n x, Nat.le_of_not_lt hk⟩)) ∈ S := hxS
      simpa [hnot] using hxS'
  continuous_invFun := by
    rw [continuous_iff_isClosed]
    intro C hC
    rw [isClosed_sum_iff]
    refine ⟨isClosed_discrete _, ?_⟩
    rw [CofiniteTopology.isClosed_iff]
    rw [isClosed_stoneSpace_iff] at hC
    rcases hC with hfin | hsub
    · refine Or.inr ?_
      have hinj : Injective (fun b : CofiniteTopology {k : ℕ // n ≤ k} ↦
          (CofiniteTopology.of.symm b).1) := fun b₁ b₂ h ↦
        CofiniteTopology.of.symm.injective (Subtype.ext h)
      refine hfin.preimage hinj.injOn |>.subset fun b hb ↦ ?_
      exact ⟨⟨toStone n (CofiniteTopology.of.symm b).1, hb, rfl⟩, (CofiniteTopology.of.symm b).2⟩
    · refine Or.inl (eq_univ_iff_forall.mpr fun b ↦ ?_)
      obtain ⟨x, hxC, hxeq⟩ := hsub (CofiniteTopology.of.symm b).2
      change toStone n (CofiniteTopology.of.symm b).1 ∈ C
      rwa [← hxeq, toStone_ofStone]

/-- Every `StoneSpace n` is a $T_1$ space because all singletons are finite and hence closed. -/
instance instT1SpaceStoneSpace (n : ℕ) : T1Space (StoneSpace n) where
  t1 x := (isClosed_stoneSpace_iff n).mpr
    (Or.inl (((finite_singleton x).image (ofStone n)).subset inter_subset_left))

/-- Every `StoneSpace n` is a Noetherian topological space. -/
instance instNoetherianSpaceStoneSpace (n : ℕ) : NoetherianSpace (StoneSpace n) :=
  (noetherianSpace_iff_of_homeomorph (stoneSpaceHomeomorphSum n)).mpr noetherianSpace_sum

/-- Every `StoneSpace n` is compact. -/
instance instCompactSpaceStoneSpace (n : ℕ) : CompactSpace (StoneSpace n) := inferInstance

/-- Every `StoneSpace n` is coherent (since it is Noetherian). -/
instance instIsCoherentSpaceStoneSpace (n : ℕ) : IsCoherentSpace (StoneSpace n) := inferInstance

/-- No `StoneSpace n` is quasi-sober: the cofinite tail `[n, ∞)` is an irreducible closed subset
with no generic point (since all singletons are closed). -/
theorem not_quasiSober_stoneSpace (n : ℕ) : ¬ QuasiSober (StoneSpace n) := by
  intro hQS
  let S : Set (StoneSpace n) := toStone n '' Ici n
  have hS_cl : IsClosed S := by
    rw [isClosed_stoneSpace_iff]
    refine Or.inr fun m hm ↦ ⟨toStone n m, ⟨m, hm, rfl⟩, rfl⟩
  have hS_irr : IsIrreducible S := by
    refine ⟨⟨toStone n n, n, mem_Ici.mpr le_rfl, rfl⟩,
      isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
    intro A B hA hB hAB
    by_contra! hnot
    rcases hnot with ⟨hnotA, hnotB⟩
    have hAfin : (ofStone n '' A ∩ Ici n).Finite := by
      rcases (isClosed_stoneSpace_iff n).mp hA with hfin | hsub
      · exact hfin
      · exact False.elim (hnotA (by
          rintro _ ⟨m, hm, rfl⟩
          obtain ⟨a, haA, hma⟩ := hsub hm
          simpa [← hma] using haA))
    have hBfin : (ofStone n '' B ∩ Ici n).Finite := by
      rcases (isClosed_stoneSpace_iff n).mp hB with hfin | hsub
      · exact hfin
      · exact False.elim (hnotB (by
          rintro _ ⟨m, hm, rfl⟩
          obtain ⟨b, hbB, hmb⟩ := hsub hm
          simpa [← hmb] using hbB))
    have hIci_sub : Ici n ⊆ (ofStone n '' A ∩ Ici n) ∪ (ofStone n '' B ∩ Ici n) := fun m hm ↦ by
      rcases hAB ⟨m, hm, rfl⟩ with hmA | hmB
      · exact Or.inl ⟨⟨toStone n m, hmA, rfl⟩, hm⟩
      · exact Or.inr ⟨⟨toStone n m, hmB, rfl⟩, hm⟩
    have hIci_inf : (Ici n).Infinite :=
      infinite_of_injective_forall_mem (f := fun k : ℕ ↦ n + k)
        (fun _ _ h ↦ Nat.add_left_cancel h) fun k ↦ mem_Ici.mpr (Nat.le_add_right n k)
    exact hIci_inf ((hAfin.union hBfin).subset hIci_sub)
  obtain ⟨x, hx⟩ := @QuasiSober.sober (StoneSpace n) _ hQS S hS_irr hS_cl
  have hx_cl : closure ({x} : Set (StoneSpace n)) = {x} := isClosed_singleton.closure_eq
  rw [isGenericPoint_def, hx_cl] at hx
  have hmem₁ : toStone n n ∈ ({x} : Set (StoneSpace n)) :=
    hx ▸ ⟨n, mem_Ici.mpr le_rfl, rfl⟩
  have hmem₂ : toStone n (n + 1) ∈ ({x} : Set (StoneSpace n)) :=
    hx ▸ ⟨n + 1, mem_Ici.mpr (Nat.le_succ n), rfl⟩
  have heq : n = n + 1 :=
    (toStone n).injective ((mem_singleton_iff.mp hmem₁).trans (mem_singleton_iff.mp hmem₂).symm)
  omega

/-- The infimum of Stone's topologies `⨅ n : ℕ, stoneTopology n` is the discrete topology `⊥` on
`ℕ`. -/
theorem iInf_stoneTopology : (⨅ n : ℕ, stoneTopology n) = ⊥ := by
  refine eq_bot_of_singletons_open fun k ↦ ?_
  have hk_open : IsOpen[stoneTopology (k + 1)] {k} := by
    rw [← @isClosed_compl_iff ℕ (stoneTopology (k + 1)) {k}, isClosed_stoneTopology_iff]
    exact Or.inr fun m hm hmk ↦ by
      rw [mem_singleton_iff] at hmk
      have hle : k + 1 ≤ m := hm
      omega
  exact TopologicalSpace.le_def.mp (iInf_le stoneTopology (k + 1)) {k} hk_open

/-- Discrete `ℕ` is not compact. -/
theorem not_compactSpace_nat : ¬ CompactSpace ℕ := fun h ↦ by
  have : Finite ℕ := Finite.of_finite_univ h.isCompact_univ.finite_of_discrete
  exact not_finite ℕ

/-- Concrete projective-limit homeomorphism for Stone's counterexample: discrete `ℕ` is
homeomorphic to the sequential inverse limit of `(StoneSpace n)_{n ∈ ℕ}` along identity bonding
maps `stoneBond`. -/
def stoneInverseLimitHomeomorph :
    ℕ ≃ₜ Topology.DirectedInverseLimit StoneSpace stoneBond where
  toFun := Topology.DirectedInverseLimit.lift (P := StoneSpace) (f := stoneBond)
    (fun n k ↦ toStone n k) (fun ⦃_ _⦄ _ _ ↦ rfl)
  invFun x := ofStone 0 (Topology.DirectedInverseLimit.proj 0 x)
  left_inv _ := rfl
  right_inv x := Topology.DirectedInverseLimit.ext fun n ↦ (x.bond (Nat.zero_le n)).symm
  continuous_toFun :=
    Topology.DirectedInverseLimit.continuous_lift _ _ fun _ ↦ continuous_of_discreteTopology
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun x ↦ tendsto_nhds.mpr fun U _ hxU ↦ ?_
    let k : ℕ := ofStone 0 (Topology.DirectedInverseLimit.proj 0 x)
    have hk_open : IsOpen ({toStone (k + 1) k} : Set (StoneSpace (k + 1))) := by
      rw [← isClosed_compl_iff, isClosed_stoneSpace_iff]
      refine Or.inr fun m hm ↦ ⟨toStone (k + 1) m, fun h ↦ ?_, rfl⟩
      have heq : m = k := congrArg (ofStone (k + 1)) (mem_singleton_iff.mp h)
      have hle : k + 1 ≤ m := hm
      omega
    have hxW : x ∈ Topology.DirectedInverseLimit.proj (k + 1) ⁻¹' {toStone (k + 1) k} := by
      have hb : ofStone 0 (Topology.DirectedInverseLimit.proj 0 x) =
          ofStone (k + 1) (Topology.DirectedInverseLimit.proj (k + 1) x) :=
        congrArg (ofStone 0) (x.bond (Nat.zero_le (k + 1))).symm
      exact mem_singleton_iff.mpr ((toStone_ofStone (k + 1) _).symm.trans
        (congrArg (toStone (k + 1)) hb.symm))
    refine Filter.mem_of_superset
      ((hk_open.preimage (Topology.DirectedInverseLimit.continuous_proj (k + 1))).mem_nhds hxW)
      fun z hz ↦ ?_
    have hzk : Topology.DirectedInverseLimit.proj (k + 1) z = toStone (k + 1) k :=
      mem_singleton_iff.mp hz
    have hzb : ofStone 0 (Topology.DirectedInverseLimit.proj 0 z) =
        ofStone (k + 1) (Topology.DirectedInverseLimit.proj (k + 1) z) :=
      congrArg (ofStone 0) (z.bond (Nat.zero_le (k + 1))).symm
    change ofStone 0 (Topology.DirectedInverseLimit.proj 0 z) ∈ U
    rw [hzb, hzk, ofStone_toStone]; exact hxU

/-- Stone's contravariant sequential diagram `ℕᵒᵖ ⥤ TopCat.{0}` sending `op n` to `StoneSpace n`
and `(homOfLE h).op` to the identity map. -/
def stoneDiagram : ℕᵒᵖ ⥤ TopCat.{0} :=
  antitoneTopologyDiagram stoneTopology stoneTopology_antitone

/-- Canonical cone with vertex `TopCat.of ℕ` (discrete `ℕ`) over `stoneDiagram`. -/
def stoneCone : Cone stoneDiagram where
  pt := TopCat.of ℕ
  π :=
    { app := fun n ↦ @TopCat.ofHom ℕ ℕ _ (stoneTopology n.unop)
        (@ContinuousMap.mk ℕ ℕ _ (stoneTopology n.unop) id
          (continuous_id_iff_le.mpr (DiscreteTopology.eq_bot.trans_le bot_le)))
      naturality := fun _ _ _ ↦ rfl }

/-- `stoneCone` is a limit cone in `TopCat.{0}`, exhibiting discrete `ℕ` as the categorical
$\omega$-projective limit of Stone's compact Noetherian spaces `StoneSpace n`. -/
noncomputable def isLimitStoneCone : IsLimit stoneCone := by
  have hbot : (⨅ n : ℕ, stoneTopology n) = (inferInstance : TopologicalSpace ℕ) :=
    iInf_stoneTopology.trans DiscreteTopology.eq_bot.symm
  let eIso : (antitoneTopologyCone stoneTopology stoneTopology_antitone).pt ≅ stoneCone.pt :=
    @TopCat.isoOfHomeo
      (antitoneTopologyCone stoneTopology stoneTopology_antitone).pt
      stoneCone.pt
      (@Homeomorph.mk ℕ ℕ (⨅ n, stoneTopology n) _ (Equiv.refl ℕ)
        (continuous_id_iff_le.mpr hbot.le) (continuous_id_iff_le.mpr hbot.ge))
  exact IsLimit.ofIsoLimit
    (isLimitAntitoneTopologyCone stoneTopology stoneTopology_antitone)
    (Cone.ext eIso fun _ ↦ by ext; rfl)

end StoneCounterexample

/-! ### 3. Products over `Finset I` & Baire Space -/

section FinsetProducts

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {I : Type w}

/-- In any category `C` with finite products, a family `X : I → C` induces a contravariant diagram
`(Finset I)ᵒᵖ ⥤ C` sending each finite subset `K : Finset I` to the finite product
`∏ᶜ (fun i : K ↦ X i.1)` and each inclusion `J ⊆ K` to the coordinate projection. -/
noncomputable abbrev finsetProductDiagram (X : I → C) : (Finset I)ᵒᵖ ⥤ C where
  obj K := ∏ᶜ fun i : K.unop ↦ X i.1
  map {K J} φ := Pi.lift fun j : J.unop ↦
    Pi.π (fun k : K.unop ↦ X k.1) ⟨j.1, Finset.mem_of_subset (leOfHom φ.unop) j.2⟩
  map_id _ := Pi.hom_ext _ _ fun _ ↦ by simp
  map_comp _ _ := Pi.hom_ext _ _ fun _ ↦ by simp

/-- Every product fan `f : Fan X` over `I` induces a cone over `finsetProductDiagram X` with the
same vertex `f.pt` and component morphisms `Pi.lift (fun i : K ↦ f.proj i.1)`. -/
noncomputable abbrev finsetProductConeOfFan {X : I → C} (f : Fan X) :
    Cone (finsetProductDiagram X) where
  pt := f.pt
  π :=
    { app := fun K ↦ Pi.lift fun i : K.unop ↦ f.proj i.1
      naturality := fun _ _ _ ↦ Pi.hom_ext _ _ fun _ ↦ by simp }

/-- Equivalence in any category `C` with finite products between `f : Fan X` being a product limit
fan over `I` and `finsetProductConeOfFan f` being a projective limit cone over `(Finset I)ᵒᵖ`. -/
noncomputable def finsetProductConeIsLimitEquiv {X : I → C} (f : Fan X) :
    IsLimit (finsetProductConeOfFan f) ≃ IsLimit f where
  toFun hc :=
    Fan.IsLimit.mk f
      (fun t ↦ hc.lift (finsetProductConeOfFan t))
      (fun t i ↦ by
        have hfac := hc.fac (finsetProductConeOfFan t) (Opposite.op ({i} : Finset I)) =≫
          Pi.π (fun k : ({i} : Finset I) ↦ X k.1) ⟨i, Finset.mem_singleton_self i⟩
        simpa using hfac)
      (fun t m hm ↦ hc.uniq (finsetProductConeOfFan t) m fun _ ↦
        Pi.hom_ext _ _ fun k ↦ by simpa using hm k.1)
  invFun hf :=
    { lift := fun s ↦
        Fan.IsLimit.lift hf fun i ↦
          s.π.app (Opposite.op ({i} : Finset I)) ≫
            Pi.π (fun k : ({i} : Finset I) ↦ X k.1) ⟨i, Finset.mem_singleton_self i⟩
      fac := fun s K ↦ Pi.hom_ext _ _ fun k ↦ by
        have hsub : ({k.1} : Finset I) ≤ K.unop := Finset.singleton_subset_iff.mpr k.2
        have hw := s.w (homOfLE hsub).op =≫
          Pi.π (fun m : ({k.1} : Finset I) ↦ X m.1) ⟨k.1, Finset.mem_singleton_self k.1⟩
        simpa using hw.symm
      uniq := fun s m hm ↦
        Fan.IsLimit.hom_ext hf _ _ fun i ↦ by
          have hmi := hm (Opposite.op ({i} : Finset I)) =≫
            Pi.π (fun k : ({i} : Finset I) ↦ X k.1) ⟨i, Finset.mem_singleton_self i⟩
          simpa using hmi }
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- When `∏ᶜ X` exists in `C`, the canonical fan `Fan.mk (∏ᶜ X) (Pi.π X)` induces a limit cone over
`finsetProductDiagram X`, exhibiting `∏ᶜ X` as the projective limit of its finite subproducts. -/
noncomputable def isLimitFinsetProductCone (X : I → C) [HasProduct X] :
    IsLimit (finsetProductConeOfFan (Fan.mk (∏ᶜ X) (Pi.π X))) :=
  (finsetProductConeIsLimitEquiv _).symm (productIsProduct X)

end FinsetProducts

section BaireSpace

/-- Canonical computable homeomorphism between a Cartesian product `∀ i : I, X i` of topological
spaces and the concrete directed inverse limit over `K : Finset I` of the finite subproducts
`∀ i : K, X i.1` along restriction maps. -/
def piHomeomorphFinsetInverseLimit {I : Type*} (X : I → Type*) [∀ i, TopologicalSpace (X i)] :
    (∀ i : I, X i) ≃ₜ
      Topology.DirectedInverseLimit
        (fun K : Finset I ↦ ∀ i : K, X i.1)
        (fun ⦃J K⦄ hJK (f : ∀ i : K, X i.1) (i : J) ↦
          f ⟨i.1, Finset.mem_of_subset hJK i.2⟩) where
  toFun x := ⟨fun _ i ↦ x i.1, fun ⦃_ _⦄ _ ↦ rfl⟩
  invFun y i := y.1 {i} ⟨i, Finset.mem_singleton_self i⟩
  left_inv _ := rfl
  right_inv y := Topology.DirectedInverseLimit.ext fun _ ↦ funext fun i ↦
    (congrFun (y.bond (Finset.singleton_subset_iff.mpr i.2))
      ⟨i.1, Finset.mem_singleton_self i.1⟩).symm
  continuous_toFun :=
    (continuous_pi fun _ ↦ continuous_pi fun i ↦ continuous_apply i.1).subtype_mk _
  continuous_invFun :=
    continuous_pi fun i ↦
      (continuous_apply (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset I))).comp
        (Topology.DirectedInverseLimit.continuous_proj ({i} : Finset I))

/-- Definitional coordinate formula for `piHomeomorphFinsetInverseLimit`. -/
lemma piHomeomorphFinsetInverseLimit_def {I : Type*} (X : I → Type*)
    [∀ i, TopologicalSpace (X i)] (x : ∀ i : I, X i) (K : Finset I) (i : K) :
    (piHomeomorphFinsetInverseLimit X x).1 K i = x i.1 := rfl

@[simp, grind =]
lemma piHomeomorphFinsetInverseLimit_apply {I : Type*} (X : I → Type*)
    [∀ i, TopologicalSpace (X i)] (x : ∀ i : I, X i) (K : Finset I) (i : K) :
    (piHomeomorphFinsetInverseLimit X x).1 K i = x i.1 := rfl

@[simp, grind =]
lemma piHomeomorphFinsetInverseLimit_symm_apply {I : Type*} (X : I → Type*)
    [∀ i, TopologicalSpace (X i)]
    (y : Topology.DirectedInverseLimit
      (fun K : Finset I ↦ ∀ i : K, X i.1)
      (fun ⦃J K⦄ hJK (f : ∀ i : K, X i.1) (i : J) ↦
        f ⟨i.1, Finset.mem_of_subset hJK i.2⟩))
    (i : I) :
    (piHomeomorphFinsetInverseLimit X).symm y i =
      y.1 {i} ⟨i, Finset.mem_singleton_self i⟩ := rfl

/-- Contravariant diagram `(Finset I)ᵒᵖ ⥤ TopCat.{max v u}` sending `op K` to the finite product
space `∀ i : K, X i.1` and inclusions `J ⊆ K` to coordinate restrictions. -/
def finsetPiDiagram {I : Type v} (X : I → TopCat.{max v u}) :
    (Finset I)ᵒᵖ ⥤ TopCat.{max v u} where
  obj K := TopCat.of (∀ i : K.unop, X i.1)
  map {K J} φ := TopCat.ofHom
    ⟨fun (f : ∀ k : K.unop, X k.1) (i : J.unop) ↦
        f ⟨i.1, Finset.mem_of_subset (leOfHom φ.unop) i.2⟩,
      continuous_pi fun i : J.unop ↦
        continuous_apply (⟨i.1, Finset.mem_of_subset (leOfHom φ.unop) i.2⟩ : K.unop)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Canonical cone with vertex `TopCat.of (∀ i : I, X i)` over `finsetPiDiagram X`. -/
def finsetPiCone {I : Type v} (X : I → TopCat.{max v u}) :
    Cone (finsetPiDiagram X) where
  pt := TopCat.of (∀ i : I, X i)
  π :=
    { app := fun K ↦ TopCat.ofHom
        (ContinuousMap.mk (fun (f : ∀ i : I, X i) (i : K.unop) ↦ f i.1)
          (continuous_pi fun i : K.unop ↦ continuous_apply i.1))
      naturality := fun _ _ _ ↦ rfl }

/-- `finsetPiCone X` is a limit cone in `TopCat.{max v u}`, realizing `∀ i : I, X i` as the
projective limit over `(Finset I)ᵒᵖ` of its finite subproducts `∀ i : K, X i.1`. -/
def isLimitFinsetPiCone {I : Type v} (X : I → TopCat.{max v u}) :
    IsLimit (finsetPiCone X) where
  lift s := TopCat.ofHom
    (ContinuousMap.mk
      (fun (z : s.pt) (i : I) ↦
        let g : ∀ k : ({i} : Finset I), X k.1 := s.π.app (Opposite.op ({i} : Finset I)) z
        g ⟨i, Finset.mem_singleton_self i⟩)
      (continuous_pi fun i : I ↦
        (continuous_apply (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset I))).comp
          (s.π.app (Opposite.op ({i} : Finset I))).hom.continuous))
  fac s K := by
    ext z
    funext k
    have hsub : ({k.1} : Finset I) ≤ K.unop := Finset.singleton_subset_iff.mpr k.2
    have hw : (finsetPiDiagram X).map (homOfLE hsub).op (s.π.app K z) =
        s.π.app (Opposite.op ({k.1} : Finset I)) z :=
      ConcreteCategory.congr_hom (s.w (homOfLE hsub).op) z
    exact (congrFun hw ⟨k.1, Finset.mem_singleton_self k.1⟩).symm
  uniq s m hm := by
    ext z
    funext i
    have hmi : (finsetPiCone X).π.app (Opposite.op ({i} : Finset I)) (m z) =
        s.π.app (Opposite.op ({i} : Finset I)) z :=
      ConcreteCategory.congr_hom (hm (Opposite.op ({i} : Finset I))) z
    exact congrFun hmi ⟨i, Finset.mem_singleton_self i⟩

/-- Applying `TopCat.liftFunctor` preserves the limit cone `finsetPiCone X`, exhibiting
`TopLift (∀ i : I, X i)` as the projective limit over `(Finset I)ᵒᵖ` of
`TopLift (∀ i : K, X i.1)`. -/
noncomputable def isLimitLiftFinsetPiCone {I : Type v} (X : I → TopCat.{max v u}) :
    IsLimit (TopCat.liftFunctor.mapCone (finsetPiCone X)) :=
  isLimitOfPreserves TopCat.liftFunctor (isLimitFinsetPiCone X)

/-- Every finite product of discrete topological spaces is discrete, hence locally compact,
Hausdorff, sober, coherent, and stably locally compact. -/
theorem stablyLocallyCompactSpace_pi_of_finite_discrete
    {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, DiscreteTopology (X i)] :
    StablyLocallyCompactSpace (∀ i, X i) :=
  StablyLocallyCompactSpace.of_locallyCompact_t2

/-- For every `K : Finset ℕ`, the finite power `K → ℕ` is stably locally compact (as well as
discrete, locally compact, Hausdorff, sober, and coherent). -/
theorem stablyLocallyCompactSpace_finset_nat_pi (K : Finset ℕ) :
    StablyLocallyCompactSpace (K → ℕ) :=
  stablyLocallyCompactSpace_pi_of_finite_discrete

/-- For every `k : ℕ`, the finite power `Fin k → ℕ` is stably locally compact. -/
theorem stablyLocallyCompactSpace_fin_nat_pi (k : ℕ) :
    StablyLocallyCompactSpace (Fin k → ℕ) :=
  stablyLocallyCompactSpace_pi_of_finite_discrete

/-- Lifting any finite product of discrete spaces yields a stably compact space. -/
theorem stablyCompactSpace_topLift_pi_of_finite_discrete
    {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, DiscreteTopology (X i)] :
    StablyCompactSpace (TopLift (∀ i, X i)) :=
  TopLift.stablyCompactSpace_iff.mpr stablyLocallyCompactSpace_pi_of_finite_discrete

/-- For every `K : Finset ℕ`, `TopLift (K → ℕ)` is stably compact. -/
theorem stablyCompactSpace_topLift_finset_nat_pi (K : Finset ℕ) :
    StablyCompactSpace (TopLift (K → ℕ)) :=
  stablyCompactSpace_topLift_pi_of_finite_discrete

/-- For every `k : ℕ`, `TopLift (Fin k → ℕ)` is stably compact. -/
theorem stablyCompactSpace_topLift_fin_nat_pi (k : ℕ) :
    StablyCompactSpace (TopLift (Fin k → ℕ)) :=
  stablyCompactSpace_topLift_pi_of_finite_discrete

/-- In Baire space `ℕ → ℕ`, every compact subset `K` has empty interior. -/
theorem interior_eq_empty_of_isCompact_nat_pi {K : Set (ℕ → ℕ)} (hK : IsCompact K) :
    interior K = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨I, V, hV, hIVK⟩ := isOpen_pi_iff.mp isOpen_interior x hx
  let m : ℕ := I.sup id + 1
  have hm_notMem : m ∉ I := fun hmI ↦ by
    have hle : m ≤ I.sup id := Finset.le_sup (f := id) hmI
    omega
  have hfin : ((fun f : ℕ → ℕ ↦ f m) '' K).Finite :=
    (hK.image (continuous_apply m)).finite_of_discrete
  have huniv : ((fun f : ℕ → ℕ ↦ f m) '' K) = univ := by
    refine eq_univ_iff_forall.mpr fun n ↦ ?_
    let y : ℕ → ℕ := Function.update x m n
    have hyI : y ∈ (I : Set ℕ).pi V := fun i hi ↦ by
      have him : i ≠ m := fun h ↦ hm_notMem (h ▸ hi)
      simpa [y, Function.update_of_ne him] using (hV i hi).2
    exact ⟨y, interior_subset (hIVK hyI), Function.update_self m n x⟩
  rw [huniv] at hfin
  exact infinite_univ hfin

/-- Baire space `ℕ → ℕ` is not locally compact. -/
theorem not_locallyCompactSpace_nat_pi : ¬ LocallyCompactSpace (ℕ → ℕ) := by
  intro hLC
  obtain ⟨Q, hQ, h0Q, _⟩ :=
    (locallyCompactSpace_iff_exists_isCompactSaturated.mp hLC) 0 univ isOpen_univ (mem_univ 0)
  rw [interior_eq_empty_of_isCompact_nat_pi hQ.isCompact] at h0Q
  exact h0Q

/-- Baire space `ℕ → ℕ` is not stably locally compact. -/
theorem not_stablyLocallyCompactSpace_nat_pi : ¬ StablyLocallyCompactSpace (ℕ → ℕ) :=
  fun h ↦ not_locallyCompactSpace_nat_pi h.toLocallyCompactSpace

/-- Any compact subset `K` of `TopLift (ℕ → ℕ)` contained in `Set.range TopLift.up` (i.e., missing
`TopLift.bot`) has empty interior. -/
theorem interior_eq_empty_of_isCompact_subset_range_up_topLift_nat_pi
    {K : Set (TopLift (ℕ → ℕ))} (hK : IsCompact K)
    (hK_sub : K ⊆ range (TopLift.up : (ℕ → ℕ) → TopLift (ℕ → ℕ))) :
    interior K = ∅ := by
  have hpre_comp : IsCompact (TopLift.up ⁻¹' K) := by
    have himg : TopLift.up '' (TopLift.up ⁻¹' K) = K := image_preimage_eq_iff.mpr hK_sub
    have hK' : IsCompact (TopLift.up '' (TopLift.up ⁻¹' K)) := by rwa [himg]
    exact TopLift.isOpenEmbedding_up.isInducing.isCompact_iff.mpr hK'
  refine eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_
  obtain ⟨x, rfl⟩ := hK_sub (interior_subset hu)
  have hx_int : x ∈ interior (TopLift.up ⁻¹' K) :=
    mem_interior_iff_mem_nhds.mpr
      (TopLift.continuous_up.continuousAt (mem_interior_iff_mem_nhds.mp hu))
  rw [interior_eq_empty_of_isCompact_nat_pi hpre_comp] at hx_int
  exact hx_int

/-- Every compact *saturated* subset `Q` of lifted Baire space `TopLift (ℕ → ℕ)` with nonempty
interior equals `Set.univ`. -/
theorem eq_univ_of_isCompactSaturated_of_interior_nonempty_topLift_nat_pi
    {Q : Set (TopLift (ℕ → ℕ))} (hQ : IsCompactSaturated Q) (hne : (interior Q).Nonempty) :
    Q = univ := by
  rcases TopLift.isCompactSaturated_iff.mp hQ with rfl | ⟨K, hK, rfl⟩
  · rfl
  · have hemp : interior ((TopLift.up : (ℕ → ℕ) → TopLift (ℕ → ℕ)) '' K) = ∅ :=
      interior_eq_empty_of_isCompact_subset_range_up_topLift_nat_pi
        (hK.isCompact.image TopLift.continuous_up) (image_subset_range _ _)
    exact False.elim (hne.ne_empty hemp)

/-- Formalization-note witness for the proof of Corollary 3.6 in `arXiv:2404.18614v2`: dropping
saturation (`StableUnderGeneralization`) allows a proper compact subset
`K = {bot} ∪ up '' {f | f 0 = 0}` of `TopLift (ℕ → ℕ)` with nonempty interior. -/
theorem exists_isCompact_interior_nonempty_ne_univ_topLift_nat_pi :
    ∃ K : Set (TopLift (ℕ → ℕ)), IsCompact K ∧ (interior K).Nonempty ∧ K ≠ univ := by
  let U : Set (ℕ → ℕ) := (fun f : ℕ → ℕ ↦ f 0) ⁻¹' {0}
  have hU_open : IsOpen U := (isOpen_discrete {0}).preimage (continuous_apply 0)
  let K : Set (TopLift (ℕ → ℕ)) := {TopLift.bot} ∪ TopLift.up '' U
  have hK_comp : IsCompact K :=
    isCompact_iff_finite_subcover.mpr fun V hV hcov ↦ by
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov (Or.inl (mem_singleton TopLift.bot)))
      have huniv : V i₀ = univ := (TopLift.isOpen_mem_bot_iff (hV i₀)).mp hi₀
      exact ⟨{i₀}, fun u _ ↦ mem_iUnion₂.mpr ⟨i₀, Finset.mem_singleton_self i₀, huniv ▸ mem_univ u⟩⟩
  have h_int : TopLift.up (0 : ℕ → ℕ) ∈ interior K :=
    mem_interior.mpr ⟨TopLift.up '' U, subset_union_right, TopLift.isOpen_image_up.mpr hU_open,
      ⟨0, rfl, rfl⟩⟩
  have h_ne : K ≠ univ := fun heq ↦ by
    have hmem : TopLift.up (fun _ : ℕ ↦ 1) ∈ K := heq ▸ mem_univ _
    rcases hmem with hbot | ⟨f, hf0, hfeq⟩
    · exact TopLift.up_ne_bot _ hbot
    · have h1 : (1 : ℕ) = 0 :=
        (congrFun (TopLift.up_injective hfeq).symm 0).trans (mem_singleton_iff.mp hf0)
      omega
  exact ⟨K, hK_comp, ⟨TopLift.up 0, h_int⟩, h_ne⟩

/-- Lifted Baire space `TopLift (ℕ → ℕ)` is not locally compact. -/
theorem not_locallyCompactSpace_topLift_nat_pi : ¬ LocallyCompactSpace (TopLift (ℕ → ℕ)) := by
  rw [TopLift.locallyCompactSpace_iff]
  exact not_locallyCompactSpace_nat_pi

/-- Lifted Baire space `TopLift (ℕ → ℕ)` is not stably compact. -/
theorem not_stablyCompactSpace_topLift_nat_pi : ¬ StablyCompactSpace (TopLift (ℕ → ℕ)) :=
  fun h ↦ not_locallyCompactSpace_topLift_nat_pi h.toStablyLocallyCompactSpace.toLocallyCompactSpace

end BaireSpace

end Papers.arxiv_2404_18614
