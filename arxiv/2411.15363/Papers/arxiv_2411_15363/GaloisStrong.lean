module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert P. Streit, Vijay K. Garg, "The
   Polymatroid Representation of a Greedoid, and Associated Galois Connections",
   arXiv:2411.15363, https://arxiv.org/abs/2411.15363. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15363.AlignmentOptimism
public import Mathlib.Data.List.TFAE

/-!
# Galois Connections, Strong Polymatroid Greedoids, and Distributive Supermatroids

This module formalizes Section 5 of Streit–Garg (`arXiv:2411.15363`) under standard Lean axioms:

- **Main Result 2** (`mr:gc`, `isAligned_iff_galoisConnection`): for a normal optimistic interval
  greedoid and a polymatroid representation `ρ`, alignment of `ρ` is equivalent to `ρ`-closedness
  of all flat supports, cover-preservation of `κ`, and the Galois connection `κ ⊣ κ⁻¹` between
  `L(G)` and `L(ρ)`.
- **Proposition `prop:unique-max`** (`greatestRep_isAlignedRep_of_isStrong`,
  `le_greatestRep_of_isAlignedRep`, `unique_max_alignedRep`): whenever the greatest representation
  `ρ^∨` represents `G`, it is integral, aligned, and the unique pointwise maximum aligned
  representation.
- **Proposition `prop:gr-is-rep`** (`flatSupportsClosedUnderInter_iff_flatKappa_flatInf`,
  `isPolymatroidRep_greatestRep`, `isIntegralRep_greatestRep`): if a normal optimistic interval
  greedoid has flat supports closed under intersection, then `ρ^∨` is an integral polymatroid
  representation of `G`.
- **Main Result 3** (`mr:strong-pm-greedoid`, `strongPolymatroidGreedoid_tfae`): five-way
  equivalence characterizing strong polymatroid greedoids among normal optimistic interval
  greedoids via lattice embeddings `σ_ρ ∘ κ`, representability by `ρ^∨`, order-isomorphism
  `L(G) ≃o L(ρ^∨)`, and intersection-closure of flat supports.
- **Corollary `cor:strong-pm`** (`isStrongPolymatroidGreedoid_iff`): a normal greedoid is a
  strong polymatroid greedoid if and only if it is an optimistic interval greedoid whose flat
  supports are closed under intersection.
- **Distributive supermatroids** (`isInterval_of_isDistributiveSupermatroid`,
  `flatSupportsClosedUnderInter_of_isDistributiveSupermatroid`,
  `isStrongPolymatroidGreedoid_of_isDistributiveSupermatroid`): every optimistic normal
  distributive supermatroid is a strong polymatroid greedoid.
-/

public section

namespace Papers.arxiv_2411_15363

open PaperLib PaperLib.Greedoid PaperLib.Greedoid.LanguageGreedoid
open scoped Papers.arxiv_2411_15363

variable {α : Type*} [DecidableEq α]

/-! ### Private Order and Lattice Helpers for `hI.flatInf` and `hI.flatSup` -/

private theorem flatInf_le_left [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F₁ F₂ : G.Flat) : hI.flatInf F₁ F₂ ≤ F₁ := by
  rw [hI.flat_le_iff_flatKappa_subset, hI.flatKappa_flatInf]
  have h1 := hI.kernelClosure_mono (Finset.inter_subset_left (s₁ := G.flatKappa F₁)
    (s₂ := G.flatKappa F₂))
  rwa [← hI.flatKappa_kappaInv_eq_kernelClosure (G.flatKappa F₁), hI.kappaInv_flatKappa] at h1

private theorem flatInf_le_right [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F₁ F₂ : G.Flat) : hI.flatInf F₁ F₂ ≤ F₂ := by
  rw [hI.flat_le_iff_flatKappa_subset, hI.flatKappa_flatInf]
  have h1 := hI.kernelClosure_mono (Finset.inter_subset_right (s₁ := G.flatKappa F₁)
    (s₂ := G.flatKappa F₂))
  rwa [← hI.flatKappa_kappaInv_eq_kernelClosure (G.flatKappa F₂), hI.kappaInv_flatKappa] at h1

private theorem le_flatInf [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {F F₁ F₂ : G.Flat} (h1 : F ≤ F₁) (h2 : F ≤ F₂) : F ≤ hI.flatInf F₁ F₂ := by
  rw [hI.flat_le_iff_flatKappa_subset, hI.flatKappa_flatInf]
  have hsub : G.flatKappa F ⊆ G.flatKappa F₁ ∩ G.flatKappa F₂ :=
    Finset.subset_inter ((hI.flat_le_iff_flatKappa_subset).mp h1)
      ((hI.flat_le_iff_flatKappa_subset).mp h2)
  exact (G.isPartialAlphabet_flatKappa F).subset_kernelClosure.trans (hI.kernelClosure_mono hsub)

private theorem le_flatSup_left [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F₁ F₂ : G.Flat) : F₁ ≤ hI.flatSup F₁ F₂ := by
  rw [hI.flat_le_iff_flatKappa_subset, hI.flatKappa_flatSup]
  exact (G.isPartialAlphabet_flatKappa F₁).subset_kernelClosure.trans
    (hI.kernelClosure_mono Finset.subset_union_left)

private theorem le_flatSup_right [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F₁ F₂ : G.Flat) : F₂ ≤ hI.flatSup F₁ F₂ := by
  rw [hI.flat_le_iff_flatKappa_subset, hI.flatKappa_flatSup]
  exact (G.isPartialAlphabet_flatKappa F₂).subset_kernelClosure.trans
    (hI.kernelClosure_mono Finset.subset_union_right)

private theorem flatSup_le [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {F F₁ F₂ : G.Flat} (h1 : F₁ ≤ F) (h2 : F₂ ≤ F) : hI.flatSup F₁ F₂ ≤ F := by
  rw [hI.flat_le_iff_flatKappa_subset, hI.flatKappa_flatSup]
  have hsub : G.flatKappa F₁ ∪ G.flatKappa F₂ ⊆ G.flatKappa F :=
    Finset.union_subset ((hI.flat_le_iff_flatKappa_subset).mp h1)
      ((hI.flat_le_iff_flatKappa_subset).mp h2)
  have hmono := hI.kernelClosure_mono hsub
  rwa [← hI.flatKappa_kappaInv_eq_kernelClosure (G.flatKappa F), hI.kappaInv_flatKappa] at hmono

/-- Local lattice structure on `G.Flat` matching `G.instPartialOrderFlat`, `hI.flatSup`, and
`hI.flatInf` definitionally inside this module. -/
@[instance_reducible]
private noncomputable def localFlatLattice [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) : Lattice G.Flat where
  sup := hI.flatSup
  le_sup_left := le_flatSup_left hI
  le_sup_right := le_flatSup_right hI
  sup_le _ _ _ := flatSup_le hI
  inf := hI.flatInf
  inf_le_left := flatInf_le_left hI
  inf_le_right := flatInf_le_right hI
  le_inf _ _ _ := le_flatInf hI

private theorem isUpperModularLattice_localFlatLattice [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) : @IsUpperModularLattice G.Flat (localFlatLattice hI) := by
  let _ : Lattice G.Flat := localFlatLattice hI
  refine ⟨fun {F₁ F₂} hcov ↦ ?_⟩
  have hrank_cov := (G.covBy_iff_le_and_flatRank_eq.mp hcov).2
  have hnot_le : ¬ F₁ ≤ F₂ := by
    intro hle
    have heq : hI.flatInf F₁ F₂ = F₁ :=
      le_antisymm (flatInf_le_left hI F₁ F₂) (le_flatInf hI le_rfl hle)
    change G.flatRank F₁ = G.flatRank (hI.flatInf F₁ F₂) + 1 at hrank_cov
    rw [heq] at hrank_cov
    omega
  have hlt : F₂ < hI.flatSup F₁ F₂ := by
    refine lt_of_le_of_ne (le_flatSup_right hI F₁ F₂) ?_
    intro heq
    exact hnot_le ((le_flatSup_left hI F₁ F₂).trans heq.symm.le)
  have hrank_lt : G.flatRank F₂ < G.flatRank (hI.flatSup F₁ F₂) := G.flatRank_strictMono hlt
  have hsubmod := hI.flatRank_submodular F₁ F₂
  change F₂ ⋖ hI.flatSup F₁ F₂
  rw [G.covBy_iff_le_and_flatRank_eq]
  change G.flatRank F₁ = G.flatRank (hI.flatInf F₁ F₂) + 1 at hrank_cov
  exact ⟨le_flatSup_right hI F₁ F₂, by omega⟩

/-! ### Main Result 2 (`mr:gc`): Alignment and Galois Connections -/

/-- In a normal optimistic interval greedoid with a polymatroid representation `ρ`, the `ρ`-span of
any feasible support `u.toFinset` is contained in its flat support `κ[u]`. -/
theorem polymatroidSpan_toFinset_subset_flatKappa [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) (hO : IsOptimistic G) {ρ : Finset α → ℝ}
    (hrep : IsPolymatroidRep G ρ) {w : List α} (hw : w ∈ G.words) :
    polymatroidSpan ρ hrep.isPolymatroidFn w.toFinset ⊆ G.flatKappa (G.toFlat w hw) := by
  intro y hy
  by_contra hy_not
  have hy_loop : ¬ G.IsLoop y := (G.isNormal_def).mp hN y
  obtain ⟨s, hwsy⟩ :=
    exists_suffix_append_singleton_of_notMem_flatKappa hI hO hw hy_loop hy_not
  have hws : w ++ s ∈ G.words := G.prefix_closed hwsy
  have hmr_ws : marginalReturn ρ y (w ++ s).toFinset = 1 :=
    (hrep.append_singleton_mem_iff hws y).mp hwsy
  have hsub : w.toFinset ⊆ (w ++ s).toFinset := by
    intro a ha
    exact List.mem_toFinset.mpr (List.mem_append_left s (List.mem_toFinset.mp ha))
  have hmr_le : marginalReturn ρ y (w ++ s).toFinset ≤ marginalReturn ρ y w.toFinset :=
    hrep.isPolymatroidFn.marginalReturn_le_of_subset hsub y
  have hy_eq : ρ (insert y w.toFinset) = ρ w.toFinset :=
    (mem_polymatroidSpan_iff hrep.isPolymatroidFn w.toFinset y).mp hy
  rw [hmr_ws, marginalReturn_def, hy_eq, sub_self] at hmr_le
  linarith

/-- Any alignment map `φ : L(G) → L(ρ)` on a normal optimistic interval greedoid coincides
pointwise with the kernel closure `κ`. -/
theorem IsAlignedWith.val_eq_flatKappa [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) (hO : IsOptimistic G) {ρ : Finset α → ℝ}
    (hrep : IsPolymatroidRep G ρ) {φ : G.Flat → PolymatroidCloseds ρ hrep.isPolymatroidFn}
    (hφ : IsAlignedWith G ρ hrep.isPolymatroidFn φ) (F : G.Flat) :
    (φ F : Finset α) = G.flatKappa F := by
  obtain ⟨w, hw, rfl⟩ := G.exists_rep_toFlat F
  have hρ := hrep.isPolymatroidFn
  have h1 : G.flatKappa (G.toFlat w hw) ⊆ (φ (G.toFlat w hw) : Finset α) :=
    hφ.flatKappa_subset (G.toFlat w hw)
  have h2 : (φ (G.toFlat w hw) : Finset α) ⊆ polymatroidSpan ρ hρ w.toFinset := by
    intro x hx
    rw [mem_polymatroidSpan_iff]
    have hle1 : ρ w.toFinset ≤ ρ (insert x w.toFinset) :=
      hρ.monotone (Finset.subset_insert x _)
    have hle2 : ρ (insert x w.toFinset) ≤ ρ (φ (G.toFlat w hw) : Finset α) :=
      hρ.monotone (Finset.insert_subset hx (hφ.inclusion hw))
    have heq : ρ w.toFinset = ρ (φ (G.toFlat w hw) : Finset α) := hφ.agreement hw
    linarith
  have h3 : polymatroidSpan ρ hρ w.toFinset ⊆ G.flatKappa (G.toFlat w hw) :=
    polymatroidSpan_toFinset_subset_flatKappa hN hI hO hrep hw
  exact Finset.Subset.antisymm (h2.trans h3) h1

/-- Under an aligned representation of a normal optimistic interval greedoid, every flat support
`κ(F)` is `ρ`-closed. -/
theorem IsAlignedWith.flatKappa_isClosed [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) (hO : IsOptimistic G) {ρ : Finset α → ℝ}
    (hrep : IsPolymatroidRep G ρ) {φ : G.Flat → PolymatroidCloseds ρ hrep.isPolymatroidFn}
    (hφ : IsAlignedWith G ρ hrep.isPolymatroidFn φ) (F : G.Flat) :
    (polymatroidSpan ρ hrep.isPolymatroidFn).IsClosed (G.flatKappa F) := by
  rw [← hφ.val_eq_flatKappa hN hI hO hrep F]
  exact (φ F).2

/-- On a normal optimistic interval greedoid, a polymatroid representation `ρ` is aligned if and
only if every flat support `κ(F)` is `ρ`-closed, `κ : L(G) → L(ρ)` is cover-preserving, and
`κ ⊣ κ⁻¹` is a Galois connection between `L(G)` and `L(ρ)`. -/
theorem isAligned_iff_galoisConnection [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) (hO : IsOptimistic G) {ρ : Finset α → ℝ}
    (hrep : IsPolymatroidRep G ρ) :
    let hρ := hrep.isPolymatroidFn
    IsAligned G ρ hρ ↔
      ∃ hcl : ∀ F : G.Flat, (polymatroidSpan ρ hρ).IsClosed (G.flatKappa F),
        (∀ F₁ F₂ : G.Flat, F₁ ⋖ F₂ →
          (⟨G.flatKappa F₁, hcl F₁⟩ : PolymatroidCloseds ρ hρ) ⋖ ⟨G.flatKappa F₂, hcl F₂⟩) ∧
        GaloisConnection
          (fun F : G.Flat ↦ (⟨G.flatKappa F, hcl F⟩ : PolymatroidCloseds ρ hρ))
          (fun C : PolymatroidCloseds ρ hρ ↦ hI.kappaInv (C : Finset α)) := by
  dsimp only
  set hρ := hrep.isPolymatroidFn
  constructor
  · intro halign
    obtain ⟨φ, hφ⟩ := (isAligned_def G ρ hρ).mp halign
    have hcl : ∀ F : G.Flat, (polymatroidSpan ρ hρ).IsClosed (G.flatKappa F) :=
      fun F ↦ hφ.flatKappa_isClosed hN hI hO hrep F
    let κMap : G.Flat → PolymatroidCloseds ρ hρ := fun F ↦ ⟨G.flatKappa F, hcl F⟩
    have hφ_eq : φ = κMap := funext fun F ↦ Subtype.ext (hφ.val_eq_flatKappa hN hI hO hrep F)
    have hcov : ∀ F₁ F₂ : G.Flat, F₁ ⋖ F₂ → κMap F₁ ⋖ κMap F₂ := by
      intro F₁ F₂ h12
      rw [← hφ_eq]
      exact hφ.covBy h12
    let _ : Lattice G.Flat := localFlatLattice hI
    let _ : IsUpperModularLattice G.Flat := isUpperModularLattice_localFlatLattice hI
    let _ : Fintype G.Flat := hI.fintypeFlat
    let f : G.Flat ↪o PolymatroidCloseds ρ hρ :=
      OrderEmbedding.ofMapLEIff κMap (fun F₁ F₂ ↦ (hI.flat_le_iff_flatKappa_subset).symm)
    have hmap_sup : ∀ F₁ F₂ : G.Flat, κMap (F₁ ⊔ F₂) = κMap F₁ ⊔ κMap F₂ :=
      fun F₁ F₂ ↦ Greedoid.coverPreserving_orderEmbedding_map_sup f (fun _ _ h ↦ hcov _ _ h) F₁ F₂
    have hmap_bot : κMap ⊥ = ⊥ := by
      apply Subtype.ext
      change G.flatKappa ⊥ = polymatroidSpan ρ hρ ∅
      rw [G.flatKappa_bot]
      have hcl_bot := (hcl ⊥).closure_eq
      rw [G.flatKappa_bot] at hcl_bot
      exact hcl_bot.symm
    obtain ⟨ψ, hgc⟩ := (galoisConnection_lower_iff_map_sup κMap).mp ⟨hmap_bot, hmap_sup⟩
    have hψ_eq : ∀ C : PolymatroidCloseds ρ hρ, ψ C = hI.kappaInv (C : Finset α) := by
      intro C
      apply le_antisymm
      · have hle : G.flatKappa (ψ C) ⊆ (C : Finset α) := hgc.l_u_le C
        have hmono := hI.kappaInv_mono hle
        rwa [hI.kappaInv_flatKappa] at hmono
      · rw [hI.kappaInv_le_iff]
        intro w hw hw_sub
        rw [← hgc]
        change G.flatKappa (G.toFlat w hw) ⊆ (C : Finset α)
        have hspan_eq : G.flatKappa (G.toFlat w hw) = polymatroidSpan ρ hρ w.toFinset := by
          apply Finset.Subset.antisymm
          · have hsub1 : (φ (G.toFlat w hw) : Finset α) ⊆ polymatroidSpan ρ hρ w.toFinset := by
              intro x hx
              rw [mem_polymatroidSpan_iff]
              have hle1 : ρ w.toFinset ≤ ρ (insert x w.toFinset) :=
                hρ.monotone (Finset.subset_insert x _)
              have hle2 : ρ (insert x w.toFinset) ≤ ρ (φ (G.toFlat w hw) : Finset α) :=
                hρ.monotone (Finset.insert_subset hx (hφ.inclusion hw))
              have heq := hφ.agreement hw
              linarith
            rwa [hφ.val_eq_flatKappa hN hI hO hrep] at hsub1
          · exact polymatroidSpan_toFinset_subset_flatKappa hN hI hO hrep hw
        rw [hspan_eq]
        exact (polymatroidSpan ρ hρ).closure_min hw_sub C.2
    refine ⟨hcl, hcov, ?_⟩
    have hψ_fun : ψ = fun C : PolymatroidCloseds ρ hρ ↦ hI.kappaInv (C : Finset α) :=
      funext hψ_eq
    rwa [hψ_fun] at hgc
  · rintro ⟨hcl, hcov, hgc⟩
    let φ : G.Flat → PolymatroidCloseds ρ hρ := fun F ↦ ⟨G.flatKappa F, hcl F⟩
    rw [isAligned_def]
    refine ⟨φ, (isAlignedWith_def G ρ hρ φ).mpr ⟨hgc.monotone_l, ?_, ?_, hcov⟩⟩
    · intro w hw
      let C : PolymatroidCloseds ρ hρ := (polymatroidSpan ρ hρ).toCloseds w.toFinset
      have hC_le : C ≤ φ (G.toFlat w hw) :=
        (polymatroidSpan ρ hρ).closure_min (G.toFinset_subset_flatKappa hw) (hcl (G.toFlat w hw))
      have hkinv_le : hI.kappaInv (C : Finset α) ≤ G.toFlat w hw := by
        have hmono := hI.kappaInv_mono hC_le
        rwa [hI.kappaInv_flatKappa] at hmono
      have hle_kinv : G.toFlat w hw ≤ hI.kappaInv (C : Finset α) :=
        hI.toFlat_le_kappaInv hw ((polymatroidSpan ρ hρ).le_closure w.toFinset)
      have hkinv_eq : hI.kappaInv (C : Finset α) = G.toFlat w hw :=
        le_antisymm hkinv_le hle_kinv
      have hφ_le_C : φ (G.toFlat w hw) ≤ C := by
        rw [← hkinv_eq]
        exact hgc.l_u_le C
      have hval_eq : (φ (G.toFlat w hw) : Finset α) = (C : Finset α) :=
        Finset.Subset.antisymm hφ_le_C hC_le
      rw [hval_eq]
      exact (rho_polymatroidSpan hρ w.toFinset).symm
    · intro w hw
      exact G.toFinset_subset_flatKappa hw

/-- Explicit Galois connection `κ ⊣ κ⁻¹` induced by an aligned polymatroid representation on a
normal optimistic interval greedoid. -/
theorem isAligned_galoisConnection [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) (hO : IsOptimistic G) {ρ : Finset α → ℝ}
    (hrep : IsPolymatroidRep G ρ) (halign : IsAligned G ρ hrep.isPolymatroidFn)
    (hcl : ∀ F : G.Flat, (polymatroidSpan ρ hrep.isPolymatroidFn).IsClosed (G.flatKappa F)) :
    GaloisConnection
      (fun F : G.Flat ↦ (⟨G.flatKappa F, hcl F⟩ : PolymatroidCloseds ρ hrep.isPolymatroidFn))
      (fun C : PolymatroidCloseds ρ hrep.isPolymatroidFn ↦ hI.kappaInv (C : Finset α)) := by
  obtain ⟨_, -, hgc⟩ := (isAligned_iff_galoisConnection hN hI hO hrep).mp halign
  exact hgc

/-! ### Proposition `prop:unique-max`: Maximality of the Greatest Representation -/

/-- Whenever the greatest representation `ρ^∨` represents `G`, it is an integral representation. -/
theorem greatestRep_isIntegralRep_of_isStrong [Fintype α] {G : LanguageGreedoid α}
    (hS : IsStrongPolymatroidGreedoid G) : IsIntegralRep G (greatestRep G) :=
  (isIntegralRep_def G (greatestRep G)).mpr
    ⟨(isStrongPolymatroidGreedoid_def G).mp hS,
      fun X ↦ ⟨(greatestRepNat G X : ℤ), by simp [greatestRep_def]⟩⟩

/-- Whenever the greatest representation `ρ^∨` represents `G`, it is an aligned representation. -/
theorem greatestRep_isAlignedRep_of_isStrong [Fintype α] {G : LanguageGreedoid α}
    (hS : IsStrongPolymatroidGreedoid G) : IsAlignedRep G (greatestRep G) :=
  isAlignedRep_of_isIntegralRep (greatestRep_isIntegralRep_of_isStrong hS)

/-- Every aligned representation of a normal greedoid is bounded above pointwise by `ρ^∨`. -/
theorem le_greatestRep_of_isAlignedRep [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) {ρ : Finset α → ℝ} (halign : IsAlignedRep G ρ) (X : Finset α) :
    ρ X ≤ greatestRep G X := by
  obtain ⟨hrep, halign'⟩ := (isAlignedRep_def G ρ).mp halign
  obtain ⟨φ, hφ⟩ := (isAligned_def G ρ hrep.isPolymatroidFn).mp halign'
  obtain ⟨F, hsub, hrank⟩ := exists_flat_eq_greatestRepNat G hN X
  calc ρ X ≤ ρ (G.flatKappa F) := hrep.isPolymatroidFn.monotone hsub
    _ = (G.flatRank F : ℝ) := hφ.rho_flatKappa hrep F
    _ = greatestRep G X := by rw [hrank, greatestRep_def]

/-- On a normal strong polymatroid greedoid, the greatest representation `ρ^∨` is the unique
pointwise maximum aligned representation. -/
theorem unique_max_alignedRep [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hS : IsStrongPolymatroidGreedoid G) {ρ : Finset α → ℝ}
    (halign : IsAlignedRep G ρ)
    (hmax : ∀ ρ', IsAlignedRep G ρ' → ∀ X, ρ' X ≤ ρ X) :
    ρ = greatestRep G := by
  funext X
  exact le_antisymm (le_greatestRep_of_isAlignedRep hN halign X)
    (hmax (greatestRep G) (greatestRep_isAlignedRep_of_isStrong hS) X)

/-! ### Proposition `prop:gr-is-rep`: Flat Supports Closed Under Intersection -/

/-- In an interval greedoid, the flat supports are closed under binary intersection if and only if
`κ` preserves binary meets (`κ(F₁ ⊓ F₂) = κ(F₁) ∩ κ(F₂)`). -/
theorem flatSupportsClosedUnderInter_iff_flatKappa_flatInf [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) :
    FlatSupportsClosedUnderInter G ↔
      ∀ F₁ F₂ : G.Flat, G.flatKappa (hI.flatInf F₁ F₂) = G.flatKappa F₁ ∩ G.flatKappa F₂ := by
  constructor
  · intro hM F₁ F₂
    obtain ⟨F₃, hF₃⟩ := (flatSupportsClosedUnderInter_def G).mp hM F₁ F₂
    have hF₃_le₁ : F₃ ≤ F₁ := by
      rw [hI.flat_le_iff_flatKappa_subset, ← hF₃]
      exact Finset.inter_subset_left
    have hF₃_le₂ : F₃ ≤ F₂ := by
      rw [hI.flat_le_iff_flatKappa_subset, ← hF₃]
      exact Finset.inter_subset_right
    have hF₃_le_inf : F₃ ≤ hI.flatInf F₁ F₂ := le_flatInf hI hF₃_le₁ hF₃_le₂
    apply Finset.Subset.antisymm
    · exact Finset.subset_inter
        ((hI.flat_le_iff_flatKappa_subset).mp (flatInf_le_left hI F₁ F₂))
        ((hI.flat_le_iff_flatKappa_subset).mp (flatInf_le_right hI F₁ F₂))
    · rw [hF₃]
      exact (hI.flat_le_iff_flatKappa_subset).mp hF₃_le_inf
  · intro h
    rw [flatSupportsClosedUnderInter_def]
    intro F₁ F₂
    exact ⟨hI.flatInf F₁ F₂, (h F₁ F₂).symm⟩

/-- The meet `M_X = ⊓ {F ∈ L(G) | X ⊆ κ(F)}` of all flats containing `X` in their flat support. -/
noncomputable def minFlatContaining [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (X : Finset α) : G.Flat :=
  let _ : Lattice G.Flat := localFlatLattice hI
  let _ : Fintype G.Flat := hI.fintypeFlat
  (Finset.univ.filter (fun F : G.Flat ↦ X ⊆ G.flatKappa F)).inf id

theorem minFlatContaining_le [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {X : Finset α} {F : G.Flat} (hsub : X ⊆ G.flatKappa F) :
    minFlatContaining hI X ≤ F := by
  let _ : Lattice G.Flat := localFlatLattice hI
  let _ : Fintype G.Flat := hI.fintypeFlat
  exact Finset.inf_le (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hsub⟩)

theorem le_minFlatContaining [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {X : Finset α} {F₀ : G.Flat} (h : ∀ F : G.Flat, X ⊆ G.flatKappa F → F₀ ≤ F) :
    F₀ ≤ minFlatContaining hI X := by
  let _ : Lattice G.Flat := localFlatLattice hI
  let _ : Fintype G.Flat := hI.fintypeFlat
  exact Finset.le_inf (fun F hF ↦ h F (Finset.mem_filter.mp hF).2)

theorem minFlatContaining_mono [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval) :
    Monotone (minFlatContaining hI) := by
  intro X Y hXY
  exact le_minFlatContaining hI (fun F hYF ↦ minFlatContaining_le hI (hXY.trans hYF))

private theorem subset_flatKappa_finset_inf [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) (hM : FlatSupportsClosedUnderInter G)
    {X : Finset α} (s : Finset G.Flat) (hs : ∀ F ∈ s, X ⊆ G.flatKappa F) :
    let _ : Lattice G.Flat := localFlatLattice hI
    X ⊆ G.flatKappa (s.inf id) := by
  classical
  let _ : Lattice G.Flat := localFlatLattice hI
  change X ⊆ G.flatKappa (s.inf id)
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, G.flatKappa_top_eq_univ hN]
    exact Finset.subset_univ X
  | insert F t hFt ih =>
    rw [Finset.inf_insert, id_eq]
    have hinf_eq : G.flatKappa (F ⊓ t.inf id) = G.flatKappa F ∩ G.flatKappa (t.inf id) :=
      (flatSupportsClosedUnderInter_iff_flatKappa_flatInf hI).mp hM F (t.inf id)
    rw [hinf_eq]
    exact Finset.subset_inter (hs F (Finset.mem_insert_self F t))
      (ih (fun F' hF' ↦ hs F' (Finset.mem_insert_of_mem hF')))

/-- When flat supports are closed under intersection on a normal interval greedoid, `M_X` itself
contains `X` in its flat support. -/
theorem subset_flatKappa_minFlatContaining [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) (hM : FlatSupportsClosedUnderInter G) (X : Finset α) :
    X ⊆ G.flatKappa (minFlatContaining hI X) := by
  let _ : Lattice G.Flat := localFlatLattice hI
  let _ : Fintype G.Flat := hI.fintypeFlat
  exact subset_flatKappa_finset_inf hN hI hM
    (Finset.univ.filter (fun F : G.Flat ↦ X ⊆ G.flatKappa F))
    (fun F hF ↦ (Finset.mem_filter.mp hF).2)

/-- When flat supports are closed under intersection on a normal interval greedoid,
`ρ^∨(X) = r(M_X)`. -/
theorem greatestRepNat_eq_flatRank_minFlatContaining [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) (hM : FlatSupportsClosedUnderInter G) (X : Finset α) :
    greatestRepNat G X = G.flatRank (minFlatContaining hI X) := by
  apply le_antisymm
  · exact greatestRepNat_le G (subset_flatKappa_minFlatContaining hN hI hM X)
  · obtain ⟨F, hsub, hrank⟩ := exists_flat_eq_greatestRepNat G hN X
    rw [← hrank]
    exact G.flatRank_mono (minFlatContaining_le hI hsub)

/-- For every feasible word `u`, the minimal flat containing `u.toFinset` in its flat support is
`[u]`. -/
theorem minFlatContaining_toFinset [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) (hM : FlatSupportsClosedUnderInter G)
    {u : List α} (hu : u ∈ G.words) :
    minFlatContaining hI u.toFinset = G.toFlat u hu :=
  le_antisymm (minFlatContaining_le hI (G.toFinset_subset_flatKappa hu))
    (hI.toFlat_le_of_support_subset_flatKappa hu
      (subset_flatKappa_minFlatContaining hN hI hM u.toFinset))

/-- On a normal interval greedoid whose flat supports are closed under intersection, `ρ^∨` is a
polymatroid rank function. -/
theorem isPolymatroidFn_greatestRep [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) (hM : FlatSupportsClosedUnderInter G) :
    IsPolymatroidFn (greatestRep G) := by
  rw [isPolymatroidFn_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [greatestRep_def, greatestRepNat_eq_flatRank_minFlatContaining hN hI hM ∅]
    have hbot : minFlatContaining hI (∅ : Finset α) = ⊥ :=
      le_antisymm (minFlatContaining_le hI (Finset.empty_subset _)) bot_le
    rw [hbot, G.flatRank_bot, Nat.cast_zero]
  · intro X Y hXY
    rw [greatestRep_def, greatestRep_def,
      greatestRepNat_eq_flatRank_minFlatContaining hN hI hM X,
      greatestRepNat_eq_flatRank_minFlatContaining hN hI hM Y]
    exact_mod_cast G.flatRank_mono (minFlatContaining_mono hI hXY)
  · rw [TauCeti.isSubmodular_def]
    intro X Y
    set MX := minFlatContaining hI X
    set MY := minFlatContaining hI Y
    have hX : X ⊆ G.flatKappa MX := subset_flatKappa_minFlatContaining hN hI hM X
    have hY : Y ⊆ G.flatKappa MY := subset_flatKappa_minFlatContaining hN hI hM Y
    have hunion : X ∪ Y ⊆ G.flatKappa (hI.flatSup MX MY) :=
      Finset.union_subset
        (hX.trans ((hI.flat_le_iff_flatKappa_subset).mp (le_flatSup_left hI MX MY)))
        (hY.trans ((hI.flat_le_iff_flatKappa_subset).mp (le_flatSup_right hI MX MY)))
    have hinter : X ∩ Y ⊆ G.flatKappa (hI.flatInf MX MY) := by
      rw [(flatSupportsClosedUnderInter_iff_flatKappa_flatInf hI).mp hM MX MY]
      exact Finset.inter_subset_inter hX hY
    have h1 : greatestRepNat G (X ∪ Y) ≤ G.flatRank (hI.flatSup MX MY) :=
      greatestRepNat_le G hunion
    have h2 : greatestRepNat G (X ∩ Y) ≤ G.flatRank (hI.flatInf MX MY) :=
      greatestRepNat_le G hinter
    have hsub := hI.flatRank_submodular MX MY
    have hX_eq : greatestRepNat G X = G.flatRank MX :=
      greatestRepNat_eq_flatRank_minFlatContaining hN hI hM X
    have hY_eq : greatestRepNat G Y = G.flatRank MY :=
      greatestRepNat_eq_flatRank_minFlatContaining hN hI hM Y
    have hnat : greatestRepNat G (X ∪ Y) + greatestRepNat G (X ∩ Y) ≤
        greatestRepNat G X + greatestRepNat G Y := by
      omega
    simp only [greatestRep_def]
    exact_mod_cast hnat

/-- In a normal optimistic interval greedoid, if `M` covers `[u]` and `z ∈ κ(M) \ κ[u]`, then `z`
must already be a continuation of `u`. -/
private theorem mem_cont_of_covBy_mem_flatKappa [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) (hO : IsOptimistic G) {u : List α} (hu : u ∈ G.words)
    {M : G.Flat} (hcov : G.toFlat u hu ⋖ M) {z : α}
    (hzM : z ∈ G.flatKappa M) (hzu : z ∉ G.flatKappa (G.toFlat u hu)) :
    z ∈ G.cont u := by
  obtain ⟨v, hv, rfl⟩ := G.exists_rep_toFlat M
  obtain ⟨hle, hrank⟩ := G.covBy_iff_le_and_flatRank_eq.mp hcov
  obtain ⟨s, hus, hfe⟩ := (G.toFlat_le_iff hu hv).mp hle
  have hslen : s.length = 1 := by
    have h1 := G.flatRank_toFlat hu
    have h2 := G.flatRank_toFlat hv
    have h3 : G.flatRank (G.toFlat (u ++ s) hus) = G.flatRank (G.toFlat v hv) := by
      rw [(G.toFlat_eq_iff hus hv).mpr hfe]
    rw [G.flatRank_toFlat hus, List.length_append] at h3
    omega
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hslen
  have hM_eq : G.toFlat (u ++ [x]) hus = G.toFlat v hv := (G.toFlat_eq_iff hus hv).mpr hfe
  obtain ⟨t, hw⟩ := G.exists_extend_basic hus
  let w := (u ++ [x]) ++ t
  have hSO := (isStronglyOptimistic_def G).mp
    (isStronglyOptimistic_of_isInterval_of_isOptimistic hI hO)
  obtain ⟨i, hi_le, hz_i, hiff⟩ := hSO z ((G.isNormal_def).mp hN z) w hw
  have htake_u : w.take u.length = u := by
    simp [w, List.append_assoc]
  have htake_ux : w.take (u.length + 1) = u ++ [x] := by
    have hlen : (u ++ [x]).length = u.length + 1 := by simp
    rw [← hlen]
    exact List.take_left
  have hi_le_u : i ≤ u.length := by
    by_contra hgt
    have hge : u.length + 1 ≤ i := by omega
    have hpref : w.take (u.length + 1) <+: w.take i := List.take_prefix_take_left hge
    obtain ⟨r, hr⟩ := hpref
    have hwi : w.take i ∈ G.words := G.mem_of_prefix (List.take_prefix i w) hw.mem
    have hM_le : G.toFlat v hv ≤ G.toFlat (w.take i) hwi := by
      rw [← hM_eq]
      have h1 : G.toFlat (u ++ [x]) hus =
          G.toFlat (w.take (u.length + 1)) (G.mem_of_prefix (List.take_prefix _ w) hw.mem) := by
        apply (G.toFlat_eq_iff _ _).mpr
        rw [htake_ux]
        exact FlatEquiv.refl G _
      rw [h1]
      have h2 : G.toFlat (w.take (u.length + 1)) (G.mem_of_prefix (List.take_prefix _ w) hw.mem) ≤
          G.toFlat (w.take (u.length + 1) ++ r) (hr.symm ▸ hwi) :=
        G.toFlat_le_append (hr.symm ▸ hwi)
      have h3 :
          G.toFlat (w.take (u.length + 1) ++ r) (hr.symm ▸ hwi) = G.toFlat (w.take i) hwi := by
        apply (G.toFlat_eq_iff _ _).mpr
        rw [hr]
        exact FlatEquiv.refl G _
      exact h3 ▸ h2
    have hz_in_k : z ∈ G.flatKappa (G.toFlat (w.take i) hwi) :=
      ((hI.flat_le_iff_flatKappa_subset).mp hM_le) hzM
    have hdisj := hI.flatKappa_disjoint_flatCont (G.toFlat (w.take i) hwi)
    rw [G.flatCont_toFlat hwi] at hdisj
    exact Finset.disjoint_left.mp hdisj hz_in_k hz_i
  have hu_le_w : u.length ≤ w.length := by simp [w]
  have hcont_w := (hiff u.length hu_le_w).mpr ⟨hi_le_u, by
    have hflat_eq : G.toFlat (w.take u.length)
        (G.mem_of_prefix (List.take_prefix u.length w) hw.mem) = G.toFlat u hu := by
      apply (G.toFlat_eq_iff _ _).mpr
      rw [htake_u]
      exact FlatEquiv.refl G u
    rwa [hflat_eq]⟩
  rwa [htake_u] at hcont_w

/-- In a normal optimistic interval greedoid whose flat supports are closed under intersection, the
greatest representation `ρ^∨` is a polymatroid representation (so `G` is a strong polymatroid
greedoid). -/
theorem isPolymatroidRep_greatestRep [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) (hO : IsOptimistic G)
    (hM : FlatSupportsClosedUnderInter G) :
    IsStrongPolymatroidGreedoid G := by
  rw [isStrongPolymatroidGreedoid_def,
    isPolymatroidRep_iff_step (isPolymatroidFn_greatestRep hN hI hM)]
  intro u hu z
  have hu_val : greatestRepNat G u.toFinset = u.length := by
    rw [greatestRepNat_eq_flatRank_minFlatContaining hN hI hM u.toFinset,
      minFlatContaining_toFinset hN hI hM hu, G.flatRank_toFlat hu]
  constructor
  · intro huz
    have hsupp : insert z u.toFinset = (u ++ [z]).toFinset := by
      ext a
      simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_singleton]
      tauto
    have huz_val : greatestRepNat G (insert z u.toFinset) = u.length + 1 := by
      rw [hsupp, greatestRepNat_eq_flatRank_minFlatContaining hN hI hM _,
        minFlatContaining_toFinset hN hI hM huz, G.flatRank_toFlat huz]
      simp
    rw [marginalReturn_def, greatestRep_def, greatestRep_def, huz_val, hu_val]
    push_cast
    ring
  · intro hmr
    by_contra hnot
    rw [marginalReturn_def, greatestRep_def, greatestRep_def, hu_val] at hmr
    have hnat : greatestRepNat G (insert z u.toFinset) = u.length + 1 := by
      have hcast : (greatestRepNat G (insert z u.toFinset) : ℝ) = ((u.length + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hcast
    let M := minFlatContaining hI (insert z u.toFinset)
    have hM_rank : G.flatRank M = u.length + 1 := by
      rw [← greatestRepNat_eq_flatRank_minFlatContaining hN hI hM (insert z u.toFinset), hnat]
    have hu_le_M : G.toFlat u hu ≤ M := by
      rw [← minFlatContaining_toFinset hN hI hM hu]
      exact minFlatContaining_mono hI (Finset.subset_insert z u.toFinset)
    have hcov : G.toFlat u hu ⋖ M := by
      rw [G.covBy_iff_le_and_flatRank_eq, G.flatRank_toFlat hu]
      exact ⟨hu_le_M, hM_rank⟩
    by_cases hzk : z ∈ G.flatKappa (G.toFlat u hu)
    · have hsub : insert z u.toFinset ⊆ G.flatKappa (G.toFlat u hu) :=
        Finset.insert_subset hzk (G.toFinset_subset_flatKappa hu)
      have hM_le_u : M ≤ G.toFlat u hu := minFlatContaining_le hI hsub
      have hle_rank := G.flatRank_mono hM_le_u
      rw [hM_rank, G.flatRank_toFlat hu] at hle_rank
      omega
    · have hzM : z ∈ G.flatKappa M :=
        subset_flatKappa_minFlatContaining hN hI hM (insert z u.toFinset)
          (Finset.mem_insert_self z _)
      have hz_cont : z ∈ G.cont u := mem_cont_of_covBy_mem_flatKappa hN hI hO hu hcov hzM hzk
      exact hnot (G.mem_cont_iff.mp hz_cont)

/-- On a normal optimistic interval greedoid whose flat supports are closed under intersection,
`ρ^∨` is an integral polymatroid representation. -/
theorem isIntegralRep_greatestRep [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) (hO : IsOptimistic G)
    (hM : FlatSupportsClosedUnderInter G) :
    IsIntegralRep G (greatestRep G) :=
  greatestRep_isIntegralRep_of_isStrong (isPolymatroidRep_greatestRep hN hI hO hM)

/-! ### Main Result 3 (`mr:strong-pm-greedoid`): Characterization of Strong Polymatroid Greedoids -/

/-- `σ_ρ ∘ κ : L(G) → L(ρ)` is a lattice embedding (injective and preserves joins and meets). -/
def IsLatticeEmbeddingFlatKappa [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {ρ : Finset α → ℝ} (hρ : IsPolymatroidFn ρ) : Prop :=
  let φ : G.Flat → PolymatroidCloseds ρ hρ :=
    fun F ↦ (polymatroidSpan ρ hρ).toCloseds (G.flatKappa F)
  Function.Injective φ ∧
    (∀ F₁ F₂ : G.Flat, φ (hI.flatSup F₁ F₂) = φ F₁ ⊔ φ F₂) ∧
    (∀ F₁ F₂ : G.Flat, φ (hI.flatInf F₁ F₂) = φ F₁ ⊓ φ F₂)

theorem isLatticeEmbeddingFlatKappa_def [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {ρ : Finset α → ℝ} (hρ : IsPolymatroidFn ρ) :
    IsLatticeEmbeddingFlatKappa hI hρ ↔
      let φ : G.Flat → PolymatroidCloseds ρ hρ :=
        fun F ↦ (polymatroidSpan ρ hρ).toCloseds (G.flatKappa F)
      Function.Injective φ ∧
        (∀ F₁ F₂ : G.Flat, φ (hI.flatSup F₁ F₂) = φ F₁ ⊔ φ F₂) ∧
        (∀ F₁ F₂ : G.Flat, φ (hI.flatInf F₁ F₂) = φ F₁ ⊓ φ F₂) := by
  rfl

/-- Whenever `ρ^∨` is a polymatroid rank function on a normal interval greedoid, every flat support
`κ(F)` is `ρ^∨`-closed. -/
theorem flatKappa_isClosed_greatestRep [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) (hρ : IsPolymatroidFn (greatestRep G)) (F : G.Flat) :
    (polymatroidSpan (greatestRep G) hρ).IsClosed (G.flatKappa F) := by
  have hval : greatestRepNat G (G.flatKappa F) = G.flatRank F := by
    apply le_antisymm
    · exact greatestRepNat_le G Finset.Subset.rfl
    · obtain ⟨F', hsub, hrank⟩ := exists_flat_eq_greatestRepNat G hN (G.flatKappa F)
      rw [← hrank]
      exact G.flatRank_mono ((hI.flat_le_iff_flatKappa_subset).mpr hsub)
  rw [ClosureOperator.isClosed_iff_closure_le]
  intro y hy
  have heq : greatestRep G (insert y (G.flatKappa F)) = greatestRep G (G.flatKappa F) :=
    (mem_polymatroidSpan_iff hρ (G.flatKappa F) y).mp hy
  have hnat : greatestRepNat G (insert y (G.flatKappa F)) = G.flatRank F := by
    rw [greatestRep_def, greatestRep_def, hval] at heq
    exact_mod_cast heq
  obtain ⟨F', hsub, hrank⟩ := exists_flat_eq_greatestRepNat G hN (insert y (G.flatKappa F))
  have hF_le : F ≤ F' :=
    (hI.flat_le_iff_flatKappa_subset).mpr ((Finset.subset_insert y _).trans hsub)
  have hF_eq : F = F' := by
    by_contra hne
    have hlt := G.flatRank_strictMono (lt_of_le_of_ne hF_le hne)
    omega
  rw [hF_eq]
  exact hsub (Finset.mem_insert_self y _)

/-- Whenever `ρ^∨` is a polymatroid rank function on a normal greedoid, every `ρ^∨`-closed set is
a flat support `κ(F)`. -/
theorem exists_flatKappa_eq_of_isClosed_greatestRep [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hρ : IsPolymatroidFn (greatestRep G))
    (C : PolymatroidCloseds (greatestRep G) hρ) :
    ∃ F : G.Flat, (C : Finset α) = G.flatKappa F := by
  obtain ⟨F, hsub, hrank⟩ := exists_flat_eq_greatestRepNat G hN (C : Finset α)
  refine ⟨F, Finset.Subset.antisymm hsub ?_⟩
  intro y hy
  have hins_sub : insert y (C : Finset α) ⊆ G.flatKappa F := Finset.insert_subset hy hsub
  have hle1 : greatestRepNat G (insert y (C : Finset α)) ≤ greatestRepNat G (C : Finset α) := by
    rw [← hrank]
    exact greatestRepNat_le G hins_sub
  have hle2 : greatestRep G (C : Finset α) ≤ greatestRep G (insert y (C : Finset α)) :=
    hρ.monotone (Finset.subset_insert y _)
  have heq : greatestRep G (insert y (C : Finset α)) = greatestRep G (C : Finset α) := by
    have hle1' : greatestRep G (insert y (C : Finset α)) ≤ greatestRep G (C : Finset α) := by
      simp only [greatestRep_def]
      exact_mod_cast hle1
    exact le_antisymm hle1' hle2
  have hmem : y ∈ polymatroidSpan (greatestRep G) hρ (C : Finset α) :=
    (mem_polymatroidSpan_iff hρ (C : Finset α) y).mpr heq
  rwa [C.2.closure_eq] at hmem

/-- Whenever `ρ^∨` is a polymatroid rank function on a normal interval greedoid, `κ` and `κ⁻¹`
induce an order isomorphism `L(G) ≃o L(ρ^∨)`. -/
noncomputable def flatOrderIsoGreatestRepCloseds [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) (hρ : IsPolymatroidFn (greatestRep G)) :
    G.Flat ≃o PolymatroidCloseds (greatestRep G) hρ where
  toFun F := ⟨G.flatKappa F, flatKappa_isClosed_greatestRep hN hI hρ F⟩
  invFun C := hI.kappaInv (C : Finset α)
  left_inv F := hI.kappaInv_flatKappa F
  right_inv C := by
    obtain ⟨F, hF⟩ := exists_flatKappa_eq_of_isClosed_greatestRep hN hρ C
    apply Subtype.ext
    change G.flatKappa (hI.kappaInv (C : Finset α)) = (C : Finset α)
    rw [hF, hI.kappaInv_flatKappa]
  map_rel_iff' := hI.flat_le_iff_flatKappa_subset.symm

/-- Five-way characterization of strong polymatroid greedoids among normal optimistic interval
greedoids. -/
theorem strongPolymatroidGreedoid_tfae [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) (hO : IsOptimistic G) :
    List.TFAE [
      IsStrongPolymatroidGreedoid G,
      (∃ ρ, IsAlignedRep G ρ) ∧
        ∀ ρ (hrep : IsPolymatroidRep G ρ), IsAligned G ρ hrep.isPolymatroidFn →
          IsLatticeEmbeddingFlatKappa hI hrep.isPolymatroidFn,
      IsPolymatroidRep G (greatestRep G),
      ∃ hρ : IsPolymatroidFn (greatestRep G),
        Nonempty (G.Flat ≃o PolymatroidCloseds (greatestRep G) hρ),
      FlatSupportsClosedUnderInter G
    ] := by
  tfae_have 1 ↔ 3 := isStrongPolymatroidGreedoid_def G
  tfae_have 5 → 3 := fun hM ↦
    (isStrongPolymatroidGreedoid_def G).mp (isPolymatroidRep_greatestRep hN hI hO hM)
  tfae_have 5 → 2 := by
    intro hM
    refine ⟨⟨greatestRep G,
      greatestRep_isAlignedRep_of_isStrong (isPolymatroidRep_greatestRep hN hI hO hM)⟩, ?_⟩
    intro ρ hrep halign
    set hρ := hrep.isPolymatroidFn
    obtain ⟨hcl, -, hgc⟩ := (isAligned_iff_galoisConnection hN hI hO hrep).mp halign
    let κMap : G.Flat → PolymatroidCloseds ρ hρ := fun F ↦ ⟨G.flatKappa F, hcl F⟩
    have htoCloseds : ∀ F : G.Flat,
        (polymatroidSpan ρ hρ).toCloseds (G.flatKappa F) = κMap F :=
      fun F ↦ Subtype.ext (hcl F).closure_eq
    rw [isLatticeEmbeddingFlatKappa_def]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro F₁ F₂ heq
      dsimp only at heq
      rw [htoCloseds, htoCloseds] at heq
      exact hI.flatKappa_injective (congrArg Subtype.val heq)
    · intro F₁ F₂
      let _ : Lattice G.Flat := localFlatLattice hI
      rw [htoCloseds, htoCloseds, htoCloseds]
      exact hgc.l_sup (a₁ := F₁) (a₂ := F₂)
    · intro F₁ F₂
      apply Subtype.ext
      rw [htoCloseds, htoCloseds, htoCloseds, polymatroidCloseds_inf_val]
      exact (flatSupportsClosedUnderInter_iff_flatKappa_flatInf hI).mp hM F₁ F₂
  tfae_have 2 → 5 := by
    rintro ⟨⟨ρ, halignRep⟩, hall⟩
    obtain ⟨hrep, halign⟩ := (isAlignedRep_def G ρ).mp halignRep
    set hρ := hrep.isPolymatroidFn
    obtain ⟨hcl, -, -⟩ := (isAligned_iff_galoisConnection hN hI hO hrep).mp halign
    obtain ⟨-, -, hinf⟩ := (isLatticeEmbeddingFlatKappa_def hI hρ).mp (hall ρ hrep halign)
    have hval_eq : ∀ F : G.Flat,
        ((polymatroidSpan ρ hρ).toCloseds (G.flatKappa F) : Finset α) = G.flatKappa F :=
      fun F ↦ (hcl F).closure_eq
    rw [flatSupportsClosedUnderInter_iff_flatKappa_flatInf hI]
    intro F₁ F₂
    have hval := congrArg Subtype.val (hinf F₁ F₂)
    rw [polymatroidCloseds_inf_val] at hval
    simpa only [hval_eq] using hval
  tfae_have 3 → 4 := by
    intro hrep
    exact ⟨hrep.isPolymatroidFn, ⟨flatOrderIsoGreatestRepCloseds hN hI hrep.isPolymatroidFn⟩⟩
  tfae_have 4 → 5 := by
    rintro ⟨hρ, -⟩
    rw [flatSupportsClosedUnderInter_def]
    intro F₁ F₂
    let C₁ : PolymatroidCloseds (greatestRep G) hρ :=
      ⟨G.flatKappa F₁, flatKappa_isClosed_greatestRep hN hI hρ F₁⟩
    let C₂ : PolymatroidCloseds (greatestRep G) hρ :=
      ⟨G.flatKappa F₂, flatKappa_isClosed_greatestRep hN hI hρ F₂⟩
    obtain ⟨F₃, hF₃⟩ := exists_flatKappa_eq_of_isClosed_greatestRep hN hρ (C₁ ⊓ C₂)
    rw [polymatroidCloseds_inf_val] at hF₃
    exact ⟨F₃, hF₃⟩
  tfae_finish

/-! ### Corollary `cor:strong-pm` -/

/-- A normal greedoid is a strong polymatroid greedoid if and only if it is an optimistic interval
greedoid whose flat supports are closed under intersection. -/
theorem isStrongPolymatroidGreedoid_iff [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) :
    IsStrongPolymatroidGreedoid G ↔
      G.IsInterval ∧ IsOptimistic G ∧ FlatSupportsClosedUnderInter G := by
  constructor
  · intro hS
    have hI : G.IsInterval :=
      isInterval_of_isPolymatroidRep ((isStrongPolymatroidGreedoid_def G).mp hS)
    have hO : IsOptimistic G :=
      isOptimistic_of_isAlignedRep (greatestRep_isAlignedRep_of_isStrong hS)
    have hM : FlatSupportsClosedUnderInter G :=
      ((strongPolymatroidGreedoid_tfae hN hI hO).out 1 5).mp hS
    exact ⟨hI, hO, hM⟩
  · rintro ⟨hI, hO, hM⟩
    exact isPolymatroidRep_greatestRep hN hI hO hM

/-! ### Distributive Supermatroids -/

/-- Every distributive supermatroid has the interval property. -/
theorem isInterval_of_isDistributiveSupermatroid {G : LanguageGreedoid α}
    (hD : IsDistributiveSupermatroid G) : G.IsInterval := by
  obtain ⟨po, hlow, hsub_feas⟩ := (isDistributiveSupermatroid_def G).mp hD
  rw [G.isInterval_iff_isSetInterval, G.isSetInterval_def]
  intro X Y Z hXY hYZ hX hY hZ x _hxZ hxX hxZ'
  obtain ⟨u, hu, hu_eq⟩ := G.mem_feasibleSupports_iff.mp hxX
  obtain ⟨v, hv, hv_eq⟩ := G.mem_feasibleSupports_iff.mp hY
  obtain ⟨w, hw, hw_eq⟩ := G.mem_feasibleSupports_iff.mp hxZ'
  have hlow_Y : @IsLowerSet α po.toLE (Y : Set α) := hv_eq ▸ hlow v hv
  have hlow_xX : @IsLowerSet α po.toLE ((insert x X : Finset α) : Set α) := hu_eq ▸ hlow u hu
  have hunion : insert x Y = Y ∪ insert x X := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_union]
    exact ⟨fun h ↦ h.elim (fun hax ↦ Or.inr (Or.inl hax)) Or.inl,
      fun h ↦ h.elim Or.inr (fun h' ↦ h'.elim Or.inl (fun haX ↦ Or.inr (hXY haX)))⟩
  have hlow_xY : @IsLowerSet α po.toLE ((insert x Y : Finset α) : Set α) := by
    rw [hunion, Finset.coe_union]
    exact hlow_Y.union hlow_xX
  have hsub_w : insert x Y ⊆ w.toFinset := by
    rw [hw_eq]
    exact Finset.insert_subset_insert x hYZ
  exact hsub_feas w hw (insert x Y) hlow_xY hsub_w

/-- The flat supports of any distributive supermatroid are closed under intersection. -/
theorem flatSupportsClosedUnderInter_of_isDistributiveSupermatroid [Fintype α]
    {G : LanguageGreedoid α} (hD : IsDistributiveSupermatroid G) :
    FlatSupportsClosedUnderInter G := by
  have hI : G.IsInterval := isInterval_of_isDistributiveSupermatroid hD
  obtain ⟨po, hlow, hsub_feas⟩ := (isDistributiveSupermatroid_def G).mp hD
  rw [flatSupportsClosedUnderInter_iff_flatKappa_flatInf hI]
  intro F₁ F₂
  apply Finset.Subset.antisymm
  · exact Finset.subset_inter
      ((hI.flat_le_iff_flatKappa_subset).mp (flatInf_le_left hI F₁ F₂))
      ((hI.flat_le_iff_flatKappa_subset).mp (flatInf_le_right hI F₁ F₂))
  · rw [hI.flatKappa_flatInf]
    have hPA : G.IsPartialAlphabet (G.flatKappa F₁ ∩ G.flatKappa F₂) := by
      rw [G.isPartialAlphabet_def]
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
      obtain ⟨u, hu, huF₁, hxu⟩ := (G.mem_flatKappa_iff).mp hx₁
      obtain ⟨v, hv, hvF₂, hxv⟩ := (G.mem_flatKappa_iff).mp hx₂
      have hlow_inter : @IsLowerSet α po.toLE ((u.toFinset ∩ v.toFinset : Finset α) : Set α) := by
        rw [Finset.coe_inter]
        exact (hlow u hu).inter (hlow v hv)
      have hfeas : u.toFinset ∩ v.toFinset ∈ G.feasibleSupports :=
        hsub_feas u hu (u.toFinset ∩ v.toFinset) hlow_inter Finset.inter_subset_left
      obtain ⟨w, hw, hw_eq⟩ := G.mem_feasibleSupports_iff.mp hfeas
      refine ⟨w, hw, ?_, ?_⟩
      · rw [hw_eq]
        exact Finset.inter_subset_inter
          (huF₁ ▸ G.toFinset_subset_flatKappa hu)
          (hvF₂ ▸ G.toFinset_subset_flatKappa hv)
      · rw [← List.mem_toFinset, hw_eq]
        exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hxu, List.mem_toFinset.mpr hxv⟩
    exact hPA.subset_kernelClosure

/-- Every optimistic normal distributive supermatroid is a strong polymatroid greedoid (possesses
the greatest representation `ρ^∨`). -/
theorem isStrongPolymatroidGreedoid_of_isDistributiveSupermatroid [Fintype α]
    {G : LanguageGreedoid α} (hN : G.IsNormal) (hD : IsDistributiveSupermatroid G)
    (hO : IsOptimistic G) :
    IsStrongPolymatroidGreedoid G :=
  (isStrongPolymatroidGreedoid_iff hN).mpr
    ⟨isInterval_of_isDistributiveSupermatroid hD, hO,
      flatSupportsClosedUnderInter_of_isDistributiveSupermatroid hD⟩

end Papers.arxiv_2411_15363
