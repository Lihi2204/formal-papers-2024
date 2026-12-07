module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Lower spaces of
   multiplicative lattices", arXiv:2407.04665v1, https://arxiv.org/abs/2407.04665v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04665.Defs

import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order
import PaperLib.Topology.Baire.RegularOpen
import Papers.arxiv_2407_04665.SeparationSpectral

/-!
# Multiplicative Lattice Homomorphisms and Induced Continuous Maps

This module formalizes multiplicative lattice homomorphisms, contractions, kernels, and
Proposition 0.22 of Amartya Goswami, *Lower spaces of multiplicative lattices*
(`arXiv:2407.04665v1`):

- **Multiplicative lattice homomorphisms & Proposition 0.22
  (`MultiplicativeLattice.MulLatticeHom`, `MulLattice.IsUnitalMulLatticeHom`,
  `MulLattice.contraction`, `MulLattice.LowerSpace.continuous_inducedMap`,
  `MulLattice.LowerSpace.isEmbedding_inducedMap_of_surjective`,
  `MulLattice.LowerSpace.homeomorphHullKerOfSaturated`,
  `MulLattice.LowerSpace.le_of_mem_ker_of_denseRange_inducedMap`,
  `MulLattice.LowerSpace.closure_range_inducedMap_eq_hull_ker_of_bot_mem`,
  `MulLattice.LowerSpace.denseRange_inducedMap_iff_of_closure_eq_hull`,
  `MulLattice.LowerSpace.denseRange_inducedMap_iff_of_bot_mem`,
  `MulLattice.LowerSpace.denseRange_inducedMap_iff_of_range_eq_hull`)**: continuity,
  embedding and closed-image homeomorphism onto `hull S (ker φ)` under saturation and image
  compatibility (`∀ x ∈ S, ker φ ≤ x → φ x ∈ S'`, with a counterexample on `Fin 4` showing
  saturation is required), and density characterization for the induced map `φ_*` under
  `closure (range (inducedMap φ hcont)) = hull S (ker φ)` (in particular when `⊥ ∈ S'`).

## Main declarations

- `MulLattice.IsUnitalMulLatticeHom`, `MulLattice.contraction`, `MulLattice.ker`,
  `MulLattice.HasContractionProperty`
- `MulLattice.LowerSpace.inducedMap`, `MulLattice.LowerSpace.continuous_inducedMap`,
  `MulLattice.LowerSpace.not_continuous_inducedMap_of_not_sSup`,
  `MulLattice.LowerSpace.isEmbedding_inducedMap_of_surjective`,
  `MulLattice.LowerSpace.homeomorphHullKerOfSaturated`,
  `MulLattice.LowerSpace.exists_homeomorph_hull_ker_of_saturated`,
  `MulLattice.LowerSpace.not_range_inducedMap_eq_hull_ker`,
  `MulLattice.LowerSpace.le_of_mem_ker_of_denseRange_inducedMap`,
  `MulLattice.LowerSpace.closure_range_inducedMap_subset_hull_ker`,
  `MulLattice.LowerSpace.closure_range_inducedMap_eq_hull_ker_of_bot_mem`,
  `MulLattice.LowerSpace.denseRange_inducedMap_iff_of_closure_eq_hull`,
  `MulLattice.LowerSpace.denseRange_inducedMap_iff_of_bot_mem`,
  `MulLattice.LowerSpace.denseRange_inducedMap_iff_of_range_eq_hull`,
  `MulLattice.LowerSpace.exists_denseRange_inducedMap_not_isClosed_range`,
  `MulLattice.LowerSpace.not_denseRange_inducedMap_of_ker_le`

## Source correspondence

- `arXiv:2407.04665v1`, Section 2, Proposition 0.22:
  - Clause (1): `continuous_inducedMap`, `not_continuous_inducedMap_of_not_sSup`
  - Clause (2): `isEmbedding_inducedMap_of_surjective`, `homeomorphHullKerOfSaturated`,
    `exists_homeomorph_hull_ker_of_saturated`, `not_range_inducedMap_eq_hull_ker`
  - Clause (3): `le_of_mem_ker_of_denseRange_inducedMap`,
    `closure_range_inducedMap_eq_hull_ker_of_bot_mem`,
    `denseRange_inducedMap_iff_of_closure_eq_hull`, `denseRange_inducedMap_iff_of_bot_mem`,
    `denseRange_inducedMap_iff_of_range_eq_hull`,
    `exists_denseRange_inducedMap_not_isClosed_range`, `not_denseRange_inducedMap_of_ker_le`
-/

public section

namespace Papers.arxiv_2407_04665

open Set Topology TopologicalSpace

namespace MulLattice

section Homomorphisms

/-- A multiplicative lattice homomorphism `φ : MultiplicativeLattice.MulLatticeHom L L'` is
*unital* if it preserves the multiplicative identity `1`. -/
@[expose] def IsUnitalMulLatticeHom {L L' : Type*} [Lattice L] [CommMonoid L] [Lattice L']
    [CommMonoid L'] (φ : MultiplicativeLattice.MulLatticeHom L L') : Prop :=
  φ 1 = 1

section Basic

variable {L L' : Type*} [CompleteLattice L] [CommMonoid L]
  [CompleteLattice L'] [CommMonoid L']

/-- The contraction `φ^*(y) = sSup {x ∈ L | φ x ≤ y}` of `y : L'` along `φ`. -/
noncomputable def contraction (φ : MultiplicativeLattice.MulLatticeHom L L') (y : L') : L :=
  sSup {x : L | φ x ≤ y}

/-- The kernel `Ker(φ) = φ^*(⊥)` of a multiplicative lattice homomorphism `φ`. -/
noncomputable def ker (φ : MultiplicativeLattice.MulLatticeHom L L') : L :=
  contraction φ ⊥

theorem contraction_def (φ : MultiplicativeLattice.MulLatticeHom L L') (y : L') :
    contraction φ y = sSup {x : L | φ x ≤ y} := by
  unfold contraction
  rfl

theorem ker_def (φ : MultiplicativeLattice.MulLatticeHom L L') : ker φ = contraction φ ⊥ := by
  unfold ker
  rfl

/-- When `φ` preserves arbitrary suprema, `contraction φ` is the right Galois adjoint of `φ`. -/
theorem le_contraction_iff (φ : MultiplicativeLattice.MulLatticeHom L L')
    (hSup : ∀ A : Set L, φ (sSup A) = sSup (φ '' A)) (x : L) (y : L') :
    x ≤ contraction φ y ↔ φ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun hxy ↦ le_sSup hxy⟩
  calc φ x ≤ φ (contraction φ y) := φ.monotone h
    _ = sSup (φ '' {z : L | φ z ≤ y}) := hSup {z : L | φ z ≤ y}
    _ ≤ y := sSup_le (by rintro _ ⟨_, hz, rfl⟩; exact hz)

theorem galoisConnection_contraction (φ : MultiplicativeLattice.MulLatticeHom L L')
    (hSup : ∀ A : Set L, φ (sSup A) = sSup (φ '' A)) :
    GaloisConnection φ (contraction φ) :=
  fun x y ↦ (le_contraction_iff φ hSup x y).symm

theorem contraction_mono (φ : MultiplicativeLattice.MulLatticeHom L L') :
    Monotone (contraction φ) :=
  fun _ _ hyz ↦ sSup_le_sSup fun _ hx ↦ le_trans hx hyz

theorem ker_le_contraction (φ : MultiplicativeLattice.MulLatticeHom L L') (y : L') :
    ker φ ≤ contraction φ y :=
  contraction_mono φ bot_le

theorem map_contraction_eq (φ : MultiplicativeLattice.MulLatticeHom L L')
    (hSup : ∀ A : Set L, φ (sSup A) = sSup (φ '' A))
    (hsurj : Function.Surjective φ) (y : L') :
    φ (contraction φ y) = y := by
  obtain ⟨x, rfl⟩ := hsurj y
  have hmem : x ∈ {z : L | φ z ≤ φ x} := le_rfl
  exact le_antisymm ((le_contraction_iff φ hSup _ _).mp le_rfl)
    (φ.monotone (le_sSup hmem))

/-- A pair `(S, S')` satisfies the *contraction property* for `φ` if `contraction φ y ∈ S`
whenever `y ∈ S'`. -/
@[expose] def HasContractionProperty (φ : MultiplicativeLattice.MulLatticeHom L L')
    (S : Set L) (S' : Set L') : Prop :=
  ∀ y ∈ S', contraction φ y ∈ S

end Basic

namespace LowerSpace

section ContinuousMaps

variable {L L' : Type*} [CompleteLattice L] [CommMonoid L]
  [CompleteLattice L'] [CommMonoid L']

/-- The induced map `φ_* : LowerSpace L' S' → LowerSpace L S` sending `y ↦ contraction φ y`. -/
noncomputable def inducedMap (φ : MultiplicativeLattice.MulLatticeHom L L')
    {S : Set L} {S' : Set L'} (hcont : HasContractionProperty φ S S')
    (y : LowerSpace L' S') : LowerSpace L S :=
  ⟨WithLower.toLower (contraction φ (WithLower.ofLower y.1)), hcont _ y.2⟩

/-- Pointwise evaluation of `inducedMap`. -/
@[simp, grind =]
lemma inducedMap_apply (φ : MultiplicativeLattice.MulLatticeHom L L')
    {S : Set L} {S' : Set L'} (hcont : HasContractionProperty φ S S')
    (y : LowerSpace L' S') :
    WithLower.ofLower (inducedMap φ hcont y).1 = contraction φ (WithLower.ofLower y.1) := by
  unfold inducedMap
  rfl

/-- Proposition 0.22(1): if `φ` preserves arbitrary suprema and `(S, S')` satisfies the
contraction property, then `inducedMap φ hcont` is continuous. -/
theorem continuous_inducedMap (φ : MultiplicativeLattice.MulLatticeHom L L')
    (hSup : ∀ A : Set L, φ (sSup A) = sSup (φ '' A))
    {S : Set L} {S' : Set L'} (hcont : HasContractionProperty φ S S') :
    Continuous (inducedMap φ hcont) := by
  rw [continuous_iff_coinduced_le]
  have htopS : (inferInstance : TopologicalSpace (LowerSpace L S)) =
      generateFrom {U : Set (LowerSpace L S) | ∃ x : L, (hull S x)ᶜ = U} :=
    topology_eq_generateFrom_compl_hull S
  refine le_trans (le_generateFrom ?_) (le_of_eq htopS.symm)
  rintro _ ⟨x, rfl⟩
  rw [isOpen_coinduced]
  have hpre : inducedMap φ hcont ⁻¹' (hull S x)ᶜ = (hull S' (φ x))ᶜ := by
    ext ⟨y, _⟩
    simp only [mem_preimage, mem_compl_iff, mem_hull_iff, inducedMap, WithLower.ofLower_toLower]
    exact not_iff_not.mpr (le_contraction_iff φ hSup x (WithLower.ofLower y))
  rw [hpre]
  exact (isClosed_hull S' (φ x)).isOpen_compl

/-- Every point in the range of `inducedMap φ hcont` lies in `hull S (ker φ)`. -/
theorem range_inducedMap_subset_hull_ker (φ : MultiplicativeLattice.MulLatticeHom L L')
    {S : Set L} {S' : Set L'} (hcont : HasContractionProperty φ S S') :
    range (inducedMap φ hcont) ⊆ hull S (ker φ) := by
  rintro _ ⟨y, rfl⟩
  exact ker_le_contraction φ (WithLower.ofLower y.1)

/-- Proposition 0.22(2) (embedding): when `φ` is surjective and preserves arbitrary
suprema, `inducedMap φ hcont` is a topological embedding. -/
theorem isEmbedding_inducedMap_of_surjective (φ : MultiplicativeLattice.MulLatticeHom L L')
    (hSup : ∀ A : Set L, φ (sSup A) = sSup (φ '' A))
    {S : Set L} {S' : Set L'} (hcont : HasContractionProperty φ S S')
    (hsurj : Function.Surjective φ) :
    IsEmbedding (inducedMap φ hcont) := by
  have hinj : Function.Injective (inducedMap φ hcont) := by
    intro y₁ y₂ heq
    have h1 : contraction φ (WithLower.ofLower y₁.1) =
        contraction φ (WithLower.ofLower y₂.1) :=
      congrArg (fun p : LowerSpace L S ↦ WithLower.ofLower p.1) heq
    have h2 : WithLower.ofLower y₁.1 = WithLower.ofLower y₂.1 := by
      rw [← map_contraction_eq φ hSup hsurj (WithLower.ofLower y₁.1),
        ← map_contraction_eq φ hSup hsurj (WithLower.ofLower y₂.1), h1]
    exact Subtype.ext (WithLower.ofLower.injective h2)
  have htopS' : (inferInstance : TopologicalSpace (LowerSpace L' S')) =
      generateFrom {U : Set (LowerSpace L' S') | ∃ x : L', (hull S' x)ᶜ = U} :=
    topology_eq_generateFrom_compl_hull S'
  have htopS : (inferInstance : TopologicalSpace (LowerSpace L S)) =
      generateFrom {U : Set (LowerSpace L S) | ∃ x : L, (hull S x)ᶜ = U} :=
    topology_eq_generateFrom_compl_hull S
  refine ⟨⟨?_⟩, hinj⟩
  calc (inferInstance : TopologicalSpace (LowerSpace L' S'))
      = generateFrom {U : Set (LowerSpace L' S') | ∃ x : L', (hull S' x)ᶜ = U} := htopS'
    _ = induced (inducedMap φ hcont)
          (generateFrom {U : Set (LowerSpace L S) | ∃ x : L, (hull S x)ᶜ = U}) := by
        rw [induced_generateFrom_eq]
        refine le_antisymm (le_generateFrom ?_) (le_generateFrom ?_)
        · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
          have hpre : inducedMap φ hcont ⁻¹' (hull S x)ᶜ = (hull S' (φ x))ᶜ := by
            ext ⟨y, _⟩
            simp only [mem_preimage, mem_compl_iff, mem_hull_iff, inducedMap,
              WithLower.ofLower_toLower]
            exact not_iff_not.mpr (le_contraction_iff φ hSup x (WithLower.ofLower y))
          rw [hpre]
          exact GenerateOpen.basic _ ⟨φ x, rfl⟩
        · rintro _ ⟨x', rfl⟩
          refine GenerateOpen.basic _
            ⟨(hull S (contraction φ x'))ᶜ, ⟨contraction φ x', rfl⟩, ?_⟩
          ext ⟨y, _⟩
          simp only [mem_preimage, mem_compl_iff, mem_hull_iff, inducedMap,
            WithLower.ofLower_toLower]
          refine not_iff_not.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · calc x' = φ (contraction φ x') := (map_contraction_eq φ hSup hsurj x').symm
              _ ≤ WithLower.ofLower y := (le_contraction_iff φ hSup _ _).mp h
          · exact (le_contraction_iff φ hSup _ _).mpr
              ((map_contraction_eq φ hSup hsurj x').le.trans h)
    _ = induced (inducedMap φ hcont)
          (inferInstance : TopologicalSpace (LowerSpace L S)) := by
        rw [← htopS]

/-- Proposition 0.22(2) (repaired): when `φ` is surjective and saturated on `S`
above `ker φ`, `LowerSpace L' S'` is homeomorphic to the closed subspace `hull S (ker φ)`. -/
noncomputable def homeomorphHullKerOfSaturated (φ : MultiplicativeLattice.MulLatticeHom L L')
    (hSup : ∀ A : Set L, φ (sSup A) = sSup (φ '' A))
    {S : Set L} {S' : Set L'} (hcont : HasContractionProperty φ S S')
    (hsurj : Function.Surjective φ)
    (hsat : ∀ x ∈ S, ker φ ≤ x → contraction φ (φ x) = x)
    (himg : ∀ x ∈ S, ker φ ≤ x → φ x ∈ S') :
    LowerSpace L' S' ≃ₜ hull S (ker φ) := by
  have hemb := isEmbedding_inducedMap_of_surjective φ hSup hcont hsurj
  have hrange : range (inducedMap φ hcont) = hull S (ker φ) := by
    refine Subset.antisymm (range_inducedMap_subset_hull_ker φ hcont) ?_
    rintro ⟨x, hxS⟩ hxker
    refine ⟨⟨WithLower.toLower (φ (WithLower.ofLower x)), himg _ hxS hxker⟩, ?_⟩
    exact Subtype.ext (WithLower.ofLower.injective (hsat _ hxS hxker))
  refine {
    toFun := fun y ↦ ⟨inducedMap φ hcont y, hrange ▸ mem_range_self y⟩
    invFun := fun z ↦
      ⟨WithLower.toLower (φ (WithLower.ofLower z.1.1)), himg _ z.1.2 z.2⟩
    left_inv := fun y ↦ Subtype.ext (WithLower.ofLower.injective
      (map_contraction_eq φ hSup hsurj (WithLower.ofLower y.1)))
    right_inv := fun z ↦ Subtype.ext (Subtype.ext (WithLower.ofLower.injective
      (hsat _ z.1.2 z.2)))
    continuous_toFun := continuous_induced_rng.mpr hemb.continuous
    continuous_invFun := by
      rw [hemb.isInducing.continuous_iff]
      have hcomp : (inducedMap φ hcont ∘ fun z : hull S (ker φ) ↦
          (⟨WithLower.toLower (φ (WithLower.ofLower z.1.1)), himg _ z.1.2 z.2⟩ :
            LowerSpace L' S')) = Subtype.val := by
        ext z
        exact congrArg WithLower.toLower (hsat _ z.1.2 z.2)
      rw [hcomp]
      exact continuous_subtype_val
  }

/-- Pointwise evaluation of the underlying element of `homeomorphHullKerOfSaturated`. -/
@[simp, grind =]
lemma homeomorphHullKerOfSaturated_coe_apply (φ : MultiplicativeLattice.MulLatticeHom L L')
    (hSup : ∀ A : Set L, φ (sSup A) = sSup (φ '' A))
    {S : Set L} {S' : Set L'} (hcont : HasContractionProperty φ S S')
    (hsurj : Function.Surjective φ)
    (hsat : ∀ x ∈ S, ker φ ≤ x → contraction φ (φ x) = x)
    (himg : ∀ x ∈ S, ker φ ≤ x → φ x ∈ S')
    (y : LowerSpace L' S') :
    (homeomorphHullKerOfSaturated φ hSup hcont hsurj hsat himg y : LowerSpace L S) =
      inducedMap φ hcont y := by
  unfold homeomorphHullKerOfSaturated
  rfl

@[instance_reducible]
private def fin4CommMonoid : CommMonoid (Fin 4) where
  mul a b := min a b
  mul_assoc a b c := min_assoc a b c
  one := 3
  one_mul a := min_eq_right (Fin.le_last a)
  mul_one a := min_eq_left (Fin.le_last a)
  mul_comm a b := min_comm a b
  npow n a := Nat.rec 3 (fun _ acc ↦ min acc a) n
  npow_zero _ := rfl
  npow_succ _ _ := rfl

@[instance_reducible]
private def fin2CommMonoid : CommMonoid (Fin 2) where
  mul a b := min a b
  mul_assoc a b c := min_assoc a b c
  one := 1
  one_mul a := min_eq_right (Fin.le_last a)
  mul_one a := min_eq_left (Fin.le_last a)
  mul_comm a b := min_comm a b
  npow n a := Nat.rec 1 (fun _ acc ↦ min acc a) n
  npow_zero _ := rfl
  npow_succ _ _ := rfl

private def fin4ToFin2Fun (a : Fin 4) : Fin 2 :=
  if a.val ≤ 1 then 0 else 1

private theorem isQuantale_fin_min (n : ℕ)
    (hcomm : CommMonoid (Fin (n + 1)))
    (hmul : ∀ a b : Fin (n + 1),
      @HMul.hMul _ _ _ (@instHMul _ hcomm.toSemigroup.toMul) a b = min a b) :
    @IsQuantale (Fin (n + 1)) hcomm.toSemigroup inferInstance := by
  refine @IsQuantale.mk (Fin (n + 1)) hcomm.toSemigroup inferInstance
    (fun a A ↦ ?_) (fun A b ↦ ?_)
  · apply le_antisymm
    · simp only [hmul]
      rcases A.eq_empty_or_nonempty with rfl | hne
      · simp
      · obtain ⟨b, hbA, hbmax⟩ := exists_max_image A id A.toFinite hne
        have hsSup : sSup A = b :=
          le_antisymm (sSup_le fun c hc ↦ hbmax c hc) (le_sSup hbA)
        rw [hsSup]
        exact le_iSup₂ (f := fun b _ ↦ min a b) b hbA
    · refine iSup₂_le fun b hb ↦ ?_
      simp only [hmul]
      exact min_le_min_left a (le_sSup hb)
  · apply le_antisymm
    · simp only [hmul]
      rcases A.eq_empty_or_nonempty with rfl | hne
      · simp
      · obtain ⟨a, haA, hamax⟩ := exists_max_image A id A.toFinite hne
        have hsSup : sSup A = a :=
          le_antisymm (sSup_le fun c hc ↦ hamax c hc) (le_sSup haA)
        rw [hsSup]
        exact le_iSup₂ (f := fun a _ ↦ min a b) a haA
    · refine iSup₂_le fun a ha ↦ ?_
      simp only [hmul]
      exact min_le_min_right b (le_sSup ha)

private theorem fin4IsQuantale :
    @IsQuantale (Fin 4) fin4CommMonoid.toSemigroup inferInstance :=
  isQuantale_fin_min 3 fin4CommMonoid (fun _ _ ↦ rfl)

private theorem fin2IsQuantale :
    @IsQuantale (Fin 2) fin2CommMonoid.toSemigroup inferInstance :=
  isQuantale_fin_min 1 fin2CommMonoid (fun _ _ ↦ rfl)

private def fin4ToFin2Hom : @MultiplicativeLattice.MulLatticeHom (Fin 4) (Fin 2)
    inferInstance fin4CommMonoid.toMul inferInstance fin2CommMonoid.toMul :=
  @MultiplicativeLattice.MulLatticeHom.mk (Fin 4) (Fin 2)
    inferInstance fin4CommMonoid.toMul inferInstance fin2CommMonoid.toMul
    ⟨⟨fin4ToFin2Fun, fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl⟩,
      fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl⟩
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)

private theorem fin4ToFin2_hSup :
    ∀ A : Set (Fin 4), fin4ToFin2Hom (sSup A) = sSup (fin4ToFin2Hom '' A) := by
  intro A
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp; rfl
  · obtain ⟨a, haA, hamax⟩ := exists_max_image A id A.toFinite hne
    have hsSup : sSup A = a := le_antisymm (sSup_le fun c hc ↦ hamax c hc) (le_sSup haA)
    rw [hsSup]
    refine le_antisymm (le_sSup ⟨a, haA, rfl⟩) (sSup_le ?_)
    rintro _ ⟨c, hcA, rfl⟩
    have hca := hamax c hcA
    fin_cases c <;> fin_cases a <;> revert hca <;> decide

private theorem fin4ToFin2_surjective : Function.Surjective fin4ToFin2Hom := by
  intro y
  fin_cases y
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

private theorem fin4ToFin2_contraction_zero :
    @contraction (Fin 4) (Fin 2) inferInstance fin4CommMonoid inferInstance fin2CommMonoid
      fin4ToFin2Hom 0 = 1 := by
  let _ : CommMonoid (Fin 4) := fin4CommMonoid
  let _ : CommMonoid (Fin 2) := fin2CommMonoid
  apply le_antisymm
  · refine sSup_le fun x hx ↦ ?_
    fin_cases x <;> revert hx <;> decide
  · exact le_sSup (s := {x : Fin 4 | fin4ToFin2Hom x ≤ 0}) (by decide)

private theorem fin4IsIntegral :
    @MultiplicativeLattice.IsIntegral (Fin 4) fin4CommMonoid.toOne _ :=
  @MultiplicativeLattice.IsIntegral.mk (Fin 4) fin4CommMonoid.toOne _ rfl

private theorem fin2IsIntegral :
    @MultiplicativeLattice.IsIntegral (Fin 2) fin2CommMonoid.toOne _ :=
  @MultiplicativeLattice.IsIntegral.mk (Fin 2) fin2CommMonoid.toOne _ rfl

private theorem fin4ToFin2_ker :
    @ker (Fin 4) (Fin 2) inferInstance fin4CommMonoid inferInstance fin2CommMonoid
      fin4ToFin2Hom = 1 := by
  let _ : CommMonoid (Fin 4) := fin4CommMonoid
  let _ : CommMonoid (Fin 2) := fin2CommMonoid
  rw [ker_def, bot_eq_zero]
  exact fin4ToFin2_contraction_zero

private theorem fin4ToFin2_hasContraction_12_0 :
    @HasContractionProperty (Fin 4) (Fin 2) inferInstance fin4CommMonoid
      inferInstance fin2CommMonoid fin4ToFin2Hom {1, 2} {0} := by
  rintro y rfl
  rw [fin4ToFin2_contraction_zero]
  exact Or.inl rfl

private theorem fin4ToFin2_two_not_mem_range :
    (⟨WithLower.toLower (2 : Fin 4), Or.inr rfl⟩ : LowerSpace (Fin 4) ({1, 2} : Set (Fin 4))) ∉
      range (@inducedMap (Fin 4) (Fin 2) inferInstance fin4CommMonoid inferInstance fin2CommMonoid
        fin4ToFin2Hom {1, 2} {0} fin4ToFin2_hasContraction_12_0) := by
  rintro ⟨⟨y, hyS⟩, hy⟩
  have hy0 : y = WithLower.toLower 0 := by
    rw [mem_singleton_iff] at hyS
    exact WithLower.ofLower.injective hyS
  subst hy0
  have hval := congrArg (fun p : LowerSpace (Fin 4) ({1, 2} : Set (Fin 4)) ↦
    WithLower.ofLower p.1) hy
  change @contraction (Fin 4) (Fin 2) inferInstance fin4CommMonoid inferInstance fin2CommMonoid
    fin4ToFin2Hom 0 = 2 at hval
  rw [fin4ToFin2_contraction_zero] at hval
  exact absurd hval (by decide)

private theorem fin4ToFin2_two_mem_closure_range :
    (⟨WithLower.toLower (2 : Fin 4), Or.inr rfl⟩ : LowerSpace (Fin 4) ({1, 2} : Set (Fin 4))) ∈
      closure (range (@inducedMap (Fin 4) (Fin 2) inferInstance fin4CommMonoid
        inferInstance fin2CommMonoid fin4ToFin2Hom {1, 2} {0}
        fin4ToFin2_hasContraction_12_0)) := by
  have h1mem : (⟨WithLower.toLower (1 : Fin 4), Or.inl rfl⟩ :
      LowerSpace (Fin 4) ({1, 2} : Set (Fin 4))) ∈
      range (@inducedMap (Fin 4) (Fin 2) inferInstance fin4CommMonoid
        inferInstance fin2CommMonoid fin4ToFin2Hom {1, 2} {0}
        fin4ToFin2_hasContraction_12_0) :=
    ⟨⟨WithLower.toLower 0, rfl⟩,
      Subtype.ext (WithLower.ofLower.injective fin4ToFin2_contraction_zero)⟩
  have h12 : (⟨WithLower.toLower (2 : Fin 4), Or.inr rfl⟩ :
      LowerSpace (Fin 4) ({1, 2} : Set (Fin 4))) ∈
      hull ({1, 2} : Set (Fin 4)) (WithLower.ofLower (⟨WithLower.toLower (1 : Fin 4), Or.inl rfl⟩ :
        LowerSpace (Fin 4) ({1, 2} : Set (Fin 4))).1) := by
    rw [mem_hull_iff]
    decide
  rw [← closure_singleton_eq_hull] at h12
  exact closure_mono (singleton_subset_iff.mpr h1mem) h12

/-- Counterexample showing saturation cannot be omitted in Proposition 0.22(2): for
the surjective unital multiplicative lattice homomorphism `Fin 4 → Fin 2` collapsing `{0, 1} ↦ 0`
and `{2, 3} ↦ 1`, with `S = {1, 2}` and `S' = {0}`, `range (inducedMap φ hcont) = {1}` is neither
equal to `hull S (ker φ) = {1, 2}` nor closed in `LowerSpace (Fin 4) S`. -/
theorem not_range_inducedMap_eq_hull_ker :
    ∃ (L L' : Type) (_ : CompleteLattice L) (_ : CommMonoid L) (_ : IsQuantale L)
      (_ : MultiplicativeLattice.IsIntegral L) (_ : CompleteLattice L') (_ : CommMonoid L')
      (_ : IsQuantale L') (_ : MultiplicativeLattice.IsIntegral L')
      (φ : MultiplicativeLattice.MulLatticeHom L L') (S : Set L) (S' : Set L')
      (hcont : HasContractionProperty φ S S'),
      IsUnitalMulLatticeHom φ ∧
      (∀ A : Set L, φ (sSup A) = sSup (φ '' A)) ∧
      Function.Surjective φ ∧
      range (inducedMap φ hcont) ≠ hull S (ker φ) ∧
      ¬ IsClosed (range (inducedMap φ hcont)) := by
  refine ⟨Fin 4, Fin 2, inferInstance, fin4CommMonoid, fin4IsQuantale, fin4IsIntegral,
    inferInstance, fin2CommMonoid, fin2IsQuantale, fin2IsIntegral,
    fin4ToFin2Hom, {1, 2}, {0}, fin4ToFin2_hasContraction_12_0, rfl,
    fin4ToFin2_hSup, fin4ToFin2_surjective, ?_, ?_⟩
  · intro heq
    let _ : CommMonoid (Fin 4) := fin4CommMonoid
    let _ : CommMonoid (Fin 2) := fin2CommMonoid
    have h2mem : (⟨WithLower.toLower (2 : Fin 4), Or.inr rfl⟩ :
        LowerSpace (Fin 4) ({1, 2} : Set (Fin 4))) ∈ hull {1, 2} (ker fin4ToFin2Hom) := by
      rw [mem_hull_iff, fin4ToFin2_ker]
      decide
    exact fin4ToFin2_two_not_mem_range (heq ▸ h2mem)
  · intro hcl
    exact fin4ToFin2_two_not_mem_range (hcl.closure_eq ▸ fin4ToFin2_two_mem_closure_range)

/-- Joint-hypothesis non-vacuity witness for `homeomorphHullKerOfSaturated` (Proposition
0.22(2)): on `Fin 4 → Fin 2` collapsing `{0, 1} ↦ 0` and `{2, 3} ↦ 1` with
`S = {0, 1, 3}` and `S' = {0, 1}`, all hypotheses (`IsUnitalMulLatticeHom`, `hSup`, `Surjective`,
`HasContractionProperty`, saturation `hsat`, and image compatibility `himg`) hold simultaneously
with `ker φ ≠ ⊥` and `hull S (ker φ) ≠ S`, yielding `LowerSpace (Fin 2) S' ≃ₜ hull S (ker φ)`. -/
theorem exists_homeomorph_hull_ker_of_saturated :
    ∃ (L L' : Type) (_ : CompleteLattice L) (_ : CommMonoid L) (_ : IsQuantale L)
      (_ : MultiplicativeLattice.IsIntegral L) (_ : CompleteLattice L') (_ : CommMonoid L')
      (_ : IsQuantale L') (_ : MultiplicativeLattice.IsIntegral L')
      (φ : MultiplicativeLattice.MulLatticeHom L L') (S : Set L) (S' : Set L'),
      Nontrivial L ∧ Nontrivial L' ∧ S.Nonempty ∧ S'.Nonempty ∧ ker φ ≠ ⊥ ∧
      HasContractionProperty φ S S' ∧
      IsUnitalMulLatticeHom φ ∧
      (∀ A : Set L, φ (sSup A) = sSup (φ '' A)) ∧
      Function.Surjective φ ∧
      (∀ x ∈ S, ker φ ≤ x → contraction φ (φ x) = x) ∧
      (∀ x ∈ S, ker φ ≤ x → φ x ∈ S') ∧
      Nonempty (LowerSpace L' S' ≃ₜ hull S (ker φ)) := by
  let _ : CommMonoid (Fin 4) := fin4CommMonoid
  let _ : CommMonoid (Fin 2) := fin2CommMonoid
  have hcont1 : contraction fin4ToFin2Hom 1 = 3 := by
    apply le_antisymm le_top
    exact le_sSup (s := {x : Fin 4 | fin4ToFin2Hom x ≤ 1}) (by decide)
  have hker_ne : ker fin4ToFin2Hom ≠ ⊥ := by
    rw [fin4ToFin2_ker]
    decide
  let S : Set (Fin 4) := {0, 1, 3}
  let S' : Set (Fin 2) := {0, 1}
  have hcont : HasContractionProperty fin4ToFin2Hom S S' := by
    rintro y (rfl | rfl)
    · rw [fin4ToFin2_contraction_zero]; exact Or.inr (Or.inl rfl)
    · rw [hcont1]; exact Or.inr (Or.inr rfl)
  have hsat : ∀ x ∈ S, ker fin4ToFin2Hom ≤ x →
      contraction fin4ToFin2Hom (fin4ToFin2Hom x) = x := by
    intro x hx hkx
    rw [fin4ToFin2_ker] at hkx
    rcases hx with rfl | rfl | rfl
    · exact absurd hkx (by decide)
    · exact fin4ToFin2_contraction_zero
    · exact hcont1
  have himg : ∀ x ∈ S, ker fin4ToFin2Hom ≤ x → fin4ToFin2Hom x ∈ S' := by
    intro x _ _
    fin_cases x <;> decide
  exact ⟨Fin 4, Fin 2, inferInstance, fin4CommMonoid, fin4IsQuantale, fin4IsIntegral,
    inferInstance, fin2CommMonoid, fin2IsQuantale, fin2IsIntegral,
    fin4ToFin2Hom, S, S',
    inferInstance, inferInstance, ⟨0, Or.inl rfl⟩, ⟨0, Or.inl rfl⟩, hker_ne, hcont,
    rfl, fin4ToFin2_hSup, fin4ToFin2_surjective, hsat, himg,
    ⟨homeomorphHullKerOfSaturated fin4ToFin2Hom fin4ToFin2_hSup hcont
      fin4ToFin2_surjective hsat himg⟩⟩

/-- Proposition 0.22(3) (forward direction): if `inducedMap φ hcont` has dense range in
`LowerSpace L S`, then every element `k` with `φ k = ⊥` lies below every `x ∈ S`. -/
theorem le_of_mem_ker_of_denseRange_inducedMap (φ : MultiplicativeLattice.MulLatticeHom L L')
    {S : Set L} {S' : Set L'} (hcont : HasContractionProperty φ S S')
    (hdense : DenseRange (inducedMap φ hcont))
    {k : L} (hk : φ k = ⊥) {x : L} (hx : x ∈ S) :
    k ≤ x := by
  have hcl : closure (range (inducedMap φ hcont)) = univ := hdense.closure_eq
  have hsub : range (inducedMap φ hcont) ⊆ hull S (ker φ) :=
    range_inducedMap_subset_hull_ker φ hcont
  have hxcl : (⟨WithLower.toLower x, hx⟩ : LowerSpace L S) ∈
      closure (range (inducedMap φ hcont)) := by
    rw [hcl]
    exact mem_univ _
  have hxmem : (⟨WithLower.toLower x, hx⟩ : LowerSpace L S) ∈ hull S (ker φ) :=
    (isClosed_hull S (ker φ)).closure_subset_iff.mpr hsub hxcl
  have hk_le : k ≤ ker φ := le_sSup (s := {z : L | φ z ≤ ⊥}) hk.le
  exact hk_le.trans hxmem

/-- The closure of the range of `inducedMap φ hcont` is always contained in `hull S (ker φ)`. -/
theorem closure_range_inducedMap_subset_hull_ker (φ : MultiplicativeLattice.MulLatticeHom L L')
    {S : Set L} {S' : Set L'} (hcont : HasContractionProperty φ S S') :
    closure (range (inducedMap φ hcont)) ⊆ hull S (ker φ) :=
  (isClosed_hull S (ker φ)).closure_subset_iff.mpr (range_inducedMap_subset_hull_ker φ hcont)

/-- When `⊥ ∈ S'`, the closure of the range of `inducedMap φ hcont` equals `hull S (ker φ)`. -/
theorem closure_range_inducedMap_eq_hull_ker_of_bot_mem
    (φ : MultiplicativeLattice.MulLatticeHom L L')
    {S : Set L} {S' : Set L'} (hcont : HasContractionProperty φ S S') (hbot : ⊥ ∈ S') :
    closure (range (inducedMap φ hcont)) = hull S (ker φ) := by
  refine Subset.antisymm (closure_range_inducedMap_subset_hull_ker φ hcont) ?_
  let k0 : LowerSpace L S := ⟨WithLower.toLower (ker φ), hcont ⊥ hbot⟩
  have hk0_mem : k0 ∈ range (inducedMap φ hcont) := ⟨⟨WithLower.toLower ⊥, hbot⟩, rfl⟩
  have hcl_k0 : closure ({k0} : Set (LowerSpace L S)) = hull S (ker φ) :=
    closure_singleton_eq_hull k0
  rw [← hcl_k0]
  exact closure_mono (singleton_subset_iff.mpr hk0_mem)

/-- Proposition 0.22(3) (repaired): whenever
`closure (range (inducedMap φ hcont)) = hull S (ker φ)` (the closure identity used in
`main.tex`), `inducedMap φ hcont` has dense range if and only if every `k` with `φ k = ⊥`
satisfies `∀ x ∈ S, k ≤ x`. -/
theorem denseRange_inducedMap_iff_of_closure_eq_hull (φ : MultiplicativeLattice.MulLatticeHom L L')
    (hSup : ∀ A : Set L, φ (sSup A) = sSup (φ '' A))
    {S : Set L} {S' : Set L'} (hcont : HasContractionProperty φ S S')
    (hcl : closure (range (inducedMap φ hcont)) = hull S (ker φ)) :
    DenseRange (inducedMap φ hcont) ↔ ∀ k : L, φ k = ⊥ → ∀ x ∈ S, k ≤ x := by
  refine ⟨fun hdense _ hk _ hx ↦ le_of_mem_ker_of_denseRange_inducedMap φ hcont hdense hk hx, ?_⟩
  intro hle
  rw [DenseRange, Dense, hcl]
  intro ⟨x, hx⟩
  have hker_bot : φ (ker φ) = ⊥ :=
    le_antisymm ((le_contraction_iff φ hSup (ker φ) ⊥).mp le_rfl) bot_le
  exact hle (ker φ) hker_bot (WithLower.ofLower x) hx

/-- Proposition 0.22(3) when `⊥ ∈ S'`: `inducedMap φ hcont` has dense range if and
only if every `k` with `φ k = ⊥` satisfies `∀ x ∈ S, k ≤ x`. -/
theorem denseRange_inducedMap_iff_of_bot_mem (φ : MultiplicativeLattice.MulLatticeHom L L')
    (hSup : ∀ A : Set L, φ (sSup A) = sSup (φ '' A))
    {S : Set L} {S' : Set L'} (hcont : HasContractionProperty φ S S') (hbot : ⊥ ∈ S') :
    DenseRange (inducedMap φ hcont) ↔ ∀ k : L, φ k = ⊥ → ∀ x ∈ S, k ≤ x :=
  denseRange_inducedMap_iff_of_closure_eq_hull φ hSup hcont
    (closure_range_inducedMap_eq_hull_ker_of_bot_mem φ hcont hbot)

/-- Closed-range specialization of `denseRange_inducedMap_iff_of_closure_eq_hull`: when
`range (inducedMap φ hcont) = hull S (ker φ)`, `inducedMap φ hcont` has dense range if and only
if every `k` with `φ k = ⊥` satisfies `∀ x ∈ S, k ≤ x`. -/
theorem denseRange_inducedMap_iff_of_range_eq_hull (φ : MultiplicativeLattice.MulLatticeHom L L')
    (hSup : ∀ A : Set L, φ (sSup A) = sSup (φ '' A))
    {S : Set L} {S' : Set L'} (hcont : HasContractionProperty φ S S')
    (hrange : range (inducedMap φ hcont) = hull S (ker φ)) :
    DenseRange (inducedMap φ hcont) ↔ ∀ k : L, φ k = ⊥ → ∀ x ∈ S, k ≤ x :=
  denseRange_inducedMap_iff_of_closure_eq_hull φ hSup hcont
    (by rw [hrange, (isClosed_hull S (ker φ)).closure_eq])

/-- Witness on `Fin 4 → Fin 2` showing Proposition 0.22(3) applies strictly beyond
the closed-range case: `DenseRange (inducedMap φ hcont)` and
`closure (range (inducedMap φ hcont)) = hull S (ker φ)` hold while
`range (inducedMap φ hcont) ≠ hull S (ker φ)` and `¬ IsClosed (range (inducedMap φ hcont))`. -/
theorem exists_denseRange_inducedMap_not_isClosed_range :
    ∃ (L L' : Type) (_ : CompleteLattice L) (_ : CommMonoid L) (_ : IsQuantale L)
      (_ : MultiplicativeLattice.IsIntegral L) (_ : CompleteLattice L') (_ : CommMonoid L')
      (_ : IsQuantale L') (_ : MultiplicativeLattice.IsIntegral L')
      (φ : MultiplicativeLattice.MulLatticeHom L L') (S : Set L) (S' : Set L')
      (hcont : HasContractionProperty φ S S'),
      IsUnitalMulLatticeHom φ ∧
      (∀ A : Set L, φ (sSup A) = sSup (φ '' A)) ∧
      Function.Surjective φ ∧
      closure (range (inducedMap φ hcont)) = hull S (ker φ) ∧
      DenseRange (inducedMap φ hcont) ∧
      range (inducedMap φ hcont) ≠ hull S (ker φ) ∧
      ¬ IsClosed (range (inducedMap φ hcont)) := by
  let _ : CommMonoid (Fin 4) := fin4CommMonoid
  let _ : CommMonoid (Fin 2) := fin2CommMonoid
  have hbot : (⊥ : Fin 2) ∈ ({0} : Set (Fin 2)) := rfl
  have hcl : closure (range (inducedMap fin4ToFin2Hom fin4ToFin2_hasContraction_12_0)) =
      hull {1, 2} (ker fin4ToFin2Hom) :=
    closure_range_inducedMap_eq_hull_ker_of_bot_mem fin4ToFin2Hom
      fin4ToFin2_hasContraction_12_0 hbot
  have hdense : DenseRange (inducedMap fin4ToFin2Hom fin4ToFin2_hasContraction_12_0) := by
    refine (denseRange_inducedMap_iff_of_bot_mem fin4ToFin2Hom fin4ToFin2_hSup
      fin4ToFin2_hasContraction_12_0 hbot).mpr ?_
    intro k hk x hx
    have hk_le : k ≤ 1 := by
      fin_cases k <;> revert hk <;> decide
    rcases hx with rfl | rfl <;> exact hk_le.trans (by decide)
  refine ⟨Fin 4, Fin 2, inferInstance, fin4CommMonoid, fin4IsQuantale, fin4IsIntegral,
    inferInstance, fin2CommMonoid, fin2IsQuantale, fin2IsIntegral,
    fin4ToFin2Hom, {1, 2}, {0}, fin4ToFin2_hasContraction_12_0, rfl,
    fin4ToFin2_hSup, fin4ToFin2_surjective, hcl, hdense, ?_, ?_⟩
  · intro heq
    have h2mem : (⟨WithLower.toLower (2 : Fin 4), Or.inr rfl⟩ :
        LowerSpace (Fin 4) ({1, 2} : Set (Fin 4))) ∈ hull {1, 2} (ker fin4ToFin2Hom) := by
      rw [mem_hull_iff, fin4ToFin2_ker]
      decide
    exact fin4ToFin2_two_not_mem_range (heq ▸ h2mem)
  · intro hclosed
    exact fin4ToFin2_two_not_mem_range (hclosed.closure_eq ▸ fin4ToFin2_two_mem_closure_range)

/-- Counterexample showing the backward direction of Proposition 0.22(3) can fail when
`closure (range (inducedMap φ hcont)) ≠ hull S (ker φ)` (even for a surjective unital complete
multiplicative lattice homomorphism with `S'` nonempty): on `Fin 2` with `φ = id`, `S = {0, 1}`,
and `S' = {1}`, every `k` with `φ k = ⊥` satisfies `∀ x ∈ S, k ≤ x`, yet
`¬ DenseRange (inducedMap φ hcont)`. -/
theorem not_denseRange_inducedMap_of_ker_le :
    ∃ (L L' : Type) (_ : CompleteLattice L) (_ : CommMonoid L) (_ : IsQuantale L)
      (_ : MultiplicativeLattice.IsIntegral L) (_ : CompleteLattice L') (_ : CommMonoid L')
      (_ : IsQuantale L') (_ : MultiplicativeLattice.IsIntegral L')
      (φ : MultiplicativeLattice.MulLatticeHom L L') (S : Set L) (S' : Set L')
      (hcont : HasContractionProperty φ S S'),
      IsUnitalMulLatticeHom φ ∧
      (∀ A : Set L, φ (sSup A) = sSup (φ '' A)) ∧
      Function.Surjective φ ∧
      S'.Nonempty ∧
      (∀ k : L, φ k = ⊥ → ∀ x ∈ S, k ≤ x) ∧
      ¬ DenseRange (inducedMap φ hcont) := by
  let _ : CommMonoid (Fin 2) := fin2CommMonoid
  have hquant2 : @IsQuantale (Fin 2) fin2CommMonoid.toSemigroup inferInstance :=
    isQuantale_fin_min 1 fin2CommMonoid (fun _ _ ↦ rfl)
  have hint2 : @MultiplicativeLattice.IsIntegral (Fin 2) fin2CommMonoid.toOne _ := ⟨rfl⟩
  let φ := @MultiplicativeLattice.MulLatticeHom.id (Fin 2) _ fin2CommMonoid.toMul
  let S : Set (Fin 2) := {0, 1}
  let S' : Set (Fin 2) := {1}
  have hcont_id : ∀ y : Fin 2, contraction φ y = y := by
    intro y
    refine le_antisymm (sSup_le fun x hx ↦ hx)
      (le_sSup (s := {x : Fin 2 | φ x ≤ y}) (show φ y ≤ y from le_rfl))
  have hcont : HasContractionProperty φ S S' := by
    rintro y rfl
    rw [hcont_id]
    exact Or.inr rfl
  refine ⟨Fin 2, Fin 2, inferInstance, fin2CommMonoid, hquant2, hint2,
    inferInstance, fin2CommMonoid, hquant2, hint2, φ, S, S', hcont, rfl,
    fun A ↦ congrArg sSup (Set.image_id A).symm, Function.surjective_id, ⟨1, rfl⟩, ?_, ?_⟩
  · intro k hk _ _
    have hk0 : k = ⊥ := hk
    rw [hk0]
    exact bot_le
  · intro hdense
    have h0mem : (⟨WithLower.toLower (0 : Fin 2), Or.inl rfl⟩ : LowerSpace (Fin 2) S) ∈
        closure (range (inducedMap φ hcont)) :=
      hdense.closure_eq ▸ mem_univ _
    have hsub : range (inducedMap φ hcont) ⊆ hull S (1 : Fin 2) := by
      rintro _ ⟨⟨y, hyS⟩, rfl⟩
      rw [mem_singleton_iff] at hyS
      have hy1 : WithLower.ofLower y = 1 := hyS
      change (1 : Fin 2) ≤ contraction φ (WithLower.ofLower y)
      rw [hcont_id, hy1]
    have h0le : (1 : Fin 2) ≤ 0 :=
      (isClosed_hull S (1 : Fin 2)).closure_subset_iff.mpr hsub h0mem
    exact absurd h0le (by decide)

private def cantorCyl (l : List Bool) : Set (ℕ → Bool) :=
  {x | ∀ i : Fin l.length, x i.1 = l[i]}

private lemma cantorCyl_nonempty (l : List Bool) : (cantorCyl l).Nonempty :=
  ⟨fun i ↦ l[i]?.getD false, fun i ↦ by
    change l[i.1]?.getD false = l[i]
    simp⟩

private lemma cantorCyl_isOpen (l : List Bool) : IsOpen (cantorCyl l) := by
  have heq : cantorCyl l = ⋂ i : Fin l.length, (fun x : ℕ → Bool ↦ x i.1) ⁻¹' {l[i]} := by
    ext x
    simp [cantorCyl]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (isOpen_discrete {l[i]}).preimage (continuous_apply i.1)

private lemma cantorCyl_isClosed (l : List Bool) : IsClosed (cantorCyl l) := by
  have heq : cantorCyl l = ⋂ i : Fin l.length, (fun x : ℕ → Bool ↦ x i.1) ⁻¹' {l[i]} := by
    ext x
    simp [cantorCyl]
  rw [heq]
  exact isClosed_iInter fun i ↦ (isClosed_discrete {l[i]}).preimage (continuous_apply i.1)

private def cantorCylReg (l : List Bool) : TopologicalSpace.RegularOpen (ℕ → Bool) :=
  ⟨cantorCyl l, IsClopen.isRegularOpen ⟨cantorCyl_isClosed l, cantorCyl_isOpen l⟩⟩

private lemma exists_cantorCyl_subset_of_isOpen {U : Set (ℕ → Bool)} (hUop : IsOpen U)
    (hUne : U.Nonempty) : ∃ l : List Bool, cantorCyl l ⊆ U := by
  obtain ⟨x, hx⟩ := hUne
  rw [isOpen_pi_iff] at hUop
  obtain ⟨s, u, hsu, hsub⟩ := hUop x hx
  let n : ℕ := s.sup id + 1
  let l : List Bool := List.ofFn (fun i : Fin n ↦ x i.1)
  refine ⟨l, fun y hy ↦ hsub fun i hi ↦ ?_⟩
  have hin : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hylen : i < l.length := by simp only [l, List.length_ofFn]; exact hin
  have hyi : y i = l[i]'hylen := hy ⟨i, hylen⟩
  have hli : l[i]'hylen = x i := by simp only [l, List.getElem_ofFn]
  rw [hyi, hli]
  exact (hsu i hi).2

private lemma cantorCyl_append_subset (l : List Bool) (b : Bool) :
    cantorCyl (l ++ [b]) ⊆ cantorCyl l := by
  intro x hx i
  have hi : i.1 < (l ++ [b]).length := Nat.lt_of_lt_of_le i.2 (by simp)
  simpa [List.getElem_append_left i.2] using hx ⟨i.1, hi⟩

private lemma cantorCyl_split_disjoint (l : List Bool) :
    Disjoint (cantorCyl (l ++ [false])) (cantorCyl (l ++ [true])) := by
  rw [Set.disjoint_left]
  intro x h0 h1
  have hl0 : l.length < (l ++ [false]).length := by simp
  have hl1 : l.length < (l ++ [true]).length := by simp
  have hx0 : x l.length = false := by simpa using h0 ⟨l.length, hl0⟩
  have hx1 : x l.length = true := by simpa using h1 ⟨l.length, hl1⟩
  rw [hx0] at hx1
  exact absurd hx1 (by decide)

/-- Counterexample showing complete-join preservation (`hSup`) cannot be omitted in Proposition
0.22(1): for a unital `MulLatticeHom` from `OfFrame (RegularOpen (ℕ → Bool))`
(regular open sets of Cantor space `ℕ → Bool`) to `Set ℕ`, `le_contraction_iff` fails and
`inducedMap φ hcont` can fail to be continuous even with `HasContractionProperty`. -/
theorem not_continuous_inducedMap_of_not_sSup :
    ∃ (L L' : Type) (_ : CompleteLattice L) (_ : CommMonoid L) (_ : IsQuantale L)
      (_ : MultiplicativeLattice.IsIntegral L) (_ : CompleteLattice L') (_ : CommMonoid L')
      (_ : IsQuantale L') (_ : MultiplicativeLattice.IsIntegral L')
      (φ : MultiplicativeLattice.MulLatticeHom L L') (S : Set L) (S' : Set L')
      (hcont : HasContractionProperty φ S S'),
      Nontrivial L ∧ Nontrivial L' ∧ S.Nonempty ∧ S'.Nonempty ∧
      IsUnitalMulLatticeHom φ ∧
      ¬ (∀ x y, x ≤ contraction φ y ↔ φ x ≤ y) ∧
      ¬ Continuous (inducedMap φ hcont) := by
  classical
  let L := MultiplicativeLattice.OfFrame (TopologicalSpace.RegularOpen (ℕ → Bool))
  let _ : CommMonoid (Set ℕ) := setCommMonoid ℕ
  have hquant' : IsQuantale (Set ℕ) := isQuantale_set ℕ
  have hint' : MultiplicativeLattice.IsIntegral (Set ℕ) := isIntegral_set ℕ
  obtain ⟨g, hg⟩ := exists_surjective_nat (List Bool)
  let seqL : ℕ → List Bool := fun m ↦ g (Nat.unpair m).1
  let denseOpen : Set (Set (ℕ → Bool)) := {D | IsOpen D ∧ Dense D}
  have hex_ultra : ∀ m : ℕ, ∃ ℱ : Ultrafilter (ℕ → Bool),
      insert (cantorCyl (seqL m)) denseOpen ⊆ ℱ.sets := by
    intro m
    refine Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty _ fun T hT ↦ ?_
    let T_d : Finset (Set (ℕ → Bool)) := T.filter (fun D ↦ D ∈ denseOpen)
    have hD_open_dense : ∀ s : Finset (Set (ℕ → Bool)),
        (s : Set (Set (ℕ → Bool))) ⊆ denseOpen →
        IsOpen (⋂ D ∈ s, D) ∧ Dense (⋂ D ∈ s, D) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp [isOpen_univ, dense_univ]
      | @insert A s hAs ih =>
        have hA : IsOpen A ∧ Dense A := hs (Finset.mem_coe.mpr (Finset.mem_insert_self A s))
        have hs' : (s : Set (Set (ℕ → Bool))) ⊆ denseOpen :=
          Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert A s)) hs
        obtain ⟨hsop, hsdense⟩ := ih hs'
        rw [Finset.set_biInter_insert]
        refine ⟨hA.1.inter hsop, dense_iff_inter_open.mpr fun U hUop hUne ↦ ?_⟩
        obtain ⟨y, hyU, hyB⟩ := hsdense.inter_open_nonempty U hUop hUne
        obtain ⟨z, hzUB, hzA⟩ := hA.2.inter_open_nonempty (U ∩ _) (hUop.inter hsop) ⟨y, hyU, hyB⟩
        exact ⟨z, hzUB.1, hzA, hzUB.2⟩
    have hT_d := hD_open_dense T_d fun D hD ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hD)).2
    obtain ⟨x, hxC, hxD⟩ := hT_d.2.inter_open_nonempty (cantorCyl (seqL m))
      (cantorCyl_isOpen (seqL m)) (cantorCyl_nonempty (seqL m))
    refine ⟨x, mem_sInter.mpr fun A hAT ↦ ?_⟩
    rcases hT hAT with rfl | hAdense
    · exact hxC
    · exact mem_iInter₂.mp hxD A (Finset.mem_filter.mpr ⟨hAT, hAdense⟩)
  choose ℱ hℱ using hex_ultra
  let φ : @MultiplicativeLattice.MulLatticeHom L (Set ℕ)
      inferInstance inferInstance inferInstance (setCommMonoid ℕ).toMul := by
    refine @MultiplicativeLattice.MulLatticeHom.mk L (Set ℕ)
      inferInstance inferInstance inferInstance (setCommMonoid ℕ).toMul
      ⟨⟨fun U ↦ {m : ℕ | (U.of : Set (ℕ → Bool)) ∈ ℱ m}, fun U V ↦ ?_⟩, fun U V ↦ ?_⟩
      (fun U V ↦ ?_)
    · ext m
      simp only [mem_ofPred_eq, mem_union]
      constructor
      · intro hsup
        let W := (U.of : Set (ℕ → Bool)) ∪ (V.of : Set (ℕ → Bool))
        let D : Set (ℕ → Bool) := W ∪ (closure W)ᶜ
        have hWop : IsOpen W := U.of.isOpen.union V.of.isOpen
        have hDop : IsOpen D := hWop.union isClosed_closure.isOpen_compl
        have hDdense : Dense D := by
          rw [dense_iff_closure_eq]
          apply eq_univ_of_univ_subset
          intro x _
          by_cases hx : x ∈ closure W
          · exact closure_mono subset_union_left hx
          · exact subset_closure (Or.inr hx)
        have hDm : D ∈ ℱ m := hℱ m (Or.inr ⟨hDop, hDdense⟩)
        have hsupW : ((U ⊔ V).of : Set (ℕ → Bool)) = interior (closure W) :=
          TopologicalSpace.RegularOpen.coe_sup U.of V.of
        rw [hsupW] at hsup
        have hclW : closure W ∈ ℱ m := (ℱ m).sets_of_superset hsup interior_subset
        have hnot_compl : (closure W)ᶜ ∉ ℱ m :=
          (ℱ m).compl_mem_iff_notMem.mp (by rw [compl_compl]; exact hclW)
        have hWmem : W ∈ ℱ m := by
          rcases (Ultrafilter.union_mem_iff).mp hDm with hW | hC
          · exact hW
          · exact absurd hC hnot_compl
        exact (Ultrafilter.union_mem_iff).mp hWmem
      · intro hor
        have hsupW : (U.of : Set (ℕ → Bool)) ∪ (V.of : Set (ℕ → Bool)) ⊆
            ((U ⊔ V).of : Set (ℕ → Bool)) := by
          have hsub1 : U.of ≤ U.of ⊔ V.of := le_sup_left
          have hsub2 : V.of ≤ U.of ⊔ V.of := le_sup_right
          exact union_subset hsub1 hsub2
        rcases hor with hU | hV
        · exact (ℱ m).sets_of_superset hU (subset_trans subset_union_left hsupW)
        · exact (ℱ m).sets_of_superset hV (subset_trans subset_union_right hsupW)
    · ext m
      have hinf_eq : ((U ⊓ V).of : Set (ℕ → Bool)) =
          (U.of : Set (ℕ → Bool)) ∩ (V.of : Set (ℕ → Bool)) :=
        TopologicalSpace.RegularOpen.coe_inf U.of V.of
      simp only [mem_ofPred_eq, hinf_eq, mem_inter_iff]
      exact (ℱ m).inter_mem_iff
    · ext m
      have hmul_eq : ((U * V).of : Set (ℕ → Bool)) =
          (U.of : Set (ℕ → Bool)) ∩ (V.of : Set (ℕ → Bool)) :=
        TopologicalSpace.RegularOpen.coe_inf U.of V.of
      change m ∈ {m | ((U * V).of : Set (ℕ → Bool)) ∈ ℱ m} ↔
        m ∈ {m | (U.of : Set (ℕ → Bool)) ∈ ℱ m} ∩ {m | (V.of : Set (ℕ → Bool)) ∈ ℱ m}
      simp only [mem_ofPred_eq, hmul_eq, mem_inter_iff]
      exact (ℱ m).inter_mem_iff
  have h1 : IsUnitalMulLatticeHom φ := by
    change {m : ℕ | ((⊤ : L).of : Set (ℕ → Bool)) ∈ ℱ m} = univ
    ext m
    change ((⊤ : L).of : Set (ℕ → Bool)) ∈ ℱ m ↔ True
    rw [MultiplicativeLattice.OfFrame.of_top, TopologicalSpace.RegularOpen.coe_top]
    exact iff_true_intro Filter.univ_mem
  have hinf_of_ne_bot : ∀ U : L, U ≠ ⊥ → (φ U).Infinite := by
    intro U hUne
    have hUval_ne : (U.of : Set (ℕ → Bool)).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      apply hUne
      apply MultiplicativeLattice.OfFrame.ext
      apply TopologicalSpace.RegularOpen.ext
      rw [hempty]
      symm
      exact TopologicalSpace.RegularOpen.coe_bot
    obtain ⟨l, hl⟩ := exists_cantorCyl_subset_of_isOpen U.of.isOpen hUval_ne
    obtain ⟨k, rfl⟩ := hg l
    refine Set.infinite_of_injective_forall_mem (f := fun j ↦ Nat.pair k j)
      (fun a b h ↦ by simpa using congrArg (fun n ↦ (Nat.unpair n).2) h) fun j ↦ ?_
    have hseq : seqL (Nat.pair k j) = g k := by simp [seqL, Nat.unpair_pair]
    have hcyl : cantorCyl (seqL (Nat.pair k j)) ∈ ℱ (Nat.pair k j) :=
      hℱ (Nat.pair k j) (mem_insert _ _)
    rw [hseq] at hcyl
    exact (ℱ (Nat.pair k j)).sets_of_superset hcyl hl
  have hcont_empty : @contraction L (Set ℕ) inferInstance inferInstance inferInstance
      (setCommMonoid ℕ) φ ∅ = ⊥ := by
    apply eq_bot_iff.mpr
    refine sSup_le fun U hU ↦ ?_
    by_contra hUne
    have hinf := hinf_of_ne_bot U (fun h ↦ hUne h.le)
    have hsub_empty : φ U ⊆ ∅ := hU
    rw [subset_empty_iff] at hsub_empty
    rw [hsub_empty] at hinf
    exact hinf.not_finite finite_empty
  have hcont_not_mem : ∀ m : ℕ, sSup {U : L | m ∉ φ U} = ⊤ := by
    intro m
    apply top_unique
    apply MultiplicativeLattice.OfFrame.of_le_of.mp
    have hsSup_of : (sSup {U : L | m ∉ φ U}).of = sSup (MultiplicativeLattice.OfFrame.of ''
        {U : L | m ∉ φ U}) := MultiplicativeLattice.OfFrame.of_sSup _
    rw [hsSup_of, MultiplicativeLattice.OfFrame.of_top]
    change univ ⊆
      ((sSup (MultiplicativeLattice.OfFrame.of '' {U : L | m ∉ φ U}) :
        TopologicalSpace.RegularOpen (ℕ → Bool)) : Set (ℕ → Bool))
    rw [TopologicalSpace.RegularOpen.coe_sSup]
    have hdense : Dense (⋃ U ∈ MultiplicativeLattice.OfFrame.of '' {U : L | m ∉ φ U},
        (U : Set (ℕ → Bool))) := by
      rw [dense_iff_inter_open]
      intro W hWop hWne
      obtain ⟨l, hl⟩ := exists_cantorCyl_subset_of_isOpen hWop hWne
      have hdisj := cantorCyl_split_disjoint l
      have hor_not : cantorCyl (l ++ [false]) ∉ ℱ m ∨ cantorCyl (l ++ [true]) ∉ ℱ m := by
        by_contra hboth
        rw [not_or, not_not, not_not] at hboth
        have hinter : cantorCyl (l ++ [false]) ∩ cantorCyl (l ++ [true]) ∈ ℱ m :=
          (ℱ m).inter_mem hboth.1 hboth.2
        rw [Set.disjoint_iff_inter_eq_empty.mp hdisj] at hinter
        exact (ℱ m).empty_notMem hinter
      rcases hor_not with hnot | hnot
      · let C : L := MultiplicativeLattice.OfFrame.toOfFrame (cantorCylReg (l ++ [false]))
        have hCm : m ∉ φ C := hnot
        obtain ⟨x, hx⟩ := cantorCyl_nonempty (l ++ [false])
        refine ⟨x, hl (cantorCyl_append_subset l false hx), ?_⟩
        exact mem_iUnion₂.mpr ⟨C.of, ⟨C, hCm, rfl⟩, hx⟩
      · let C : L := MultiplicativeLattice.OfFrame.toOfFrame (cantorCylReg (l ++ [true]))
        have hCm : m ∉ φ C := hnot
        obtain ⟨x, hx⟩ := cantorCyl_nonempty (l ++ [true])
        refine ⟨x, hl (cantorCyl_append_subset l true hx), ?_⟩
        exact mem_iUnion₂.mpr ⟨C.of, ⟨C, hCm, rfl⟩, hx⟩
    rw [hdense.closure_eq, interior_univ]
  have hcont_cofinite : ∀ y : Set ℕ, yᶜ.Finite →
      @contraction L (Set ℕ) inferInstance inferInstance inferInstance
        (setCommMonoid ℕ) φ y = ⊤ := by
    intro y hyfin
    have hcompl_eq : ∀ s : Finset ℕ,
        ⨅ m ∈ s, sSup {U : L | m ∉ φ U} = ⊤ := by
      intro s
      simp [hcont_not_mem]
    let F : Finset ℕ := hyfin.toFinset
    have hF_top : (⨅ m ∈ F, sSup {U : L | m ∉ φ U}) = ⊤ := hcompl_eq F
    have hmul_eq_inf : ∀ x y : L, x * y = x ⊓ y := fun x y ↦
      MultiplicativeLattice.OfFrame.ext rfl
    have hinf_sSup : ∀ (a : L) (T : Set L), a ⊓ sSup T = ⨆ b ∈ T, a ⊓ b := fun a T ↦ by
      simpa only [hmul_eq_inf] using mul_sSup_distrib (x := a) (s := T)
    have hFrame_fin : ∀ (s : Finset ℕ) (A : ℕ → Set L),
        (⨅ m ∈ s, sSup (A m)) ≤ sSup {U : L | ∀ m ∈ s, ∃ a ∈ A m, U ≤ a} := by
      intro s A
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, iInf_false, iInf_top]
        exact le_sSup fun _ hm ↦ False.elim hm
      | @insert a s has ih =>
        rw [Finset.iInf_insert]
        refine (inf_le_inf_left (sSup (A a)) ih).trans ?_
        rw [inf_comm, hinf_sSup]
        refine iSup₂_le fun b hb ↦ ?_
        rw [inf_comm, hinf_sSup]
        refine iSup₂_le fun U hU ↦ le_sSup fun m hm ↦ ?_
        rcases Finset.mem_insert.mp hm with rfl | hms
        · exact ⟨b, hb, inf_le_left⟩
        · obtain ⟨c, hc, hUc⟩ := hU m hms
          exact ⟨c, hc, inf_le_right.trans hUc⟩
    have hle : (⨅ m ∈ F, sSup {U : L | m ∉ φ U}) ≤
        @contraction L (Set ℕ) inferInstance inferInstance inferInstance
          (setCommMonoid ℕ) φ y := by
      refine (hFrame_fin F fun m ↦ {U : L | m ∉ φ U}).trans (sSup_le fun U hU ↦ ?_)
      refine le_sSup fun m hmU ↦ ?_
      by_contra hmy
      have hmF : m ∈ F := hyfin.mem_toFinset.mpr hmy
      obtain ⟨V, hVm, hUV⟩ := hU m hmF
      exact hVm (φ.monotone hUV hmU)
    exact top_unique (hF_top ▸ hle)
  let S : Set L := univ
  let S' : Set (Set ℕ) := properSet (Set ℕ)
  have hcont : @HasContractionProperty L (Set ℕ) inferInstance inferInstance inferInstance
      (setCommMonoid ℕ) φ S S' := fun _ _ ↦ mem_univ _
  have hntL : Nontrivial L := ⟨⟨⊥, ⊤, fun h ↦ by
    have h01 := congrArg (fun x : L ↦ (x.of : Set (ℕ → Bool))) h
    rw [MultiplicativeLattice.OfFrame.of_bot, MultiplicativeLattice.OfFrame.of_top,
      TopologicalSpace.RegularOpen.coe_bot, TopologicalSpace.RegularOpen.coe_top] at h01
    exact Set.empty_ne_univ h01⟩⟩
  have hntL' : Nontrivial (Set ℕ) := ⟨⟨∅, univ, empty_ne_univ⟩⟩
  have hS'ne : S'.Nonempty := ⟨∅, empty_ne_univ⟩
  refine ⟨L, Set ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, setCommMonoid ℕ, hquant', hint', φ, S, S', hcont,
    hntL, hntL', ⟨⊥, mem_univ _⟩, hS'ne, h1, ?_, ?_⟩
  · intro hadj
    have hle : (⊤ : L) ≤ @contraction L (Set ℕ) inferInstance inferInstance inferInstance
        (setCommMonoid ℕ) φ {(0 : ℕ)}ᶜ := by
      rw [hcont_cofinite {(0 : ℕ)}ᶜ (by simp)]
    have hmap : φ (⊤ : L) ≤ ({(0 : ℕ)}ᶜ : Set ℕ) := (hadj ⊤ {(0 : ℕ)}ᶜ).mp hle
    have h0mem : (0 : ℕ) ∈ φ (⊤ : L) := by
      change ((⊤ : L).of : Set (ℕ → Bool)) ∈ ℱ 0
      rw [MultiplicativeLattice.OfFrame.of_top, TopologicalSpace.RegularOpen.coe_top]
      exact Filter.univ_mem
    exact hmap h0mem rfl
  · intro hcontinuous
    let V : Set (LowerSpace (Set ℕ) S') :=
      @inducedMap L (Set ℕ) inferInstance inferInstance inferInstance
        (setCommMonoid ℕ) φ S S' hcont ⁻¹' hull S ⊤
    have hVclosed : IsClosed V := (isClosed_hull S ⊤).preimage hcontinuous
    let e0 : LowerSpace (Set ℕ) S' := ⟨WithLower.toLower ∅, empty_ne_univ⟩
    have he0_not : e0 ∉ V := by
      intro he0
      have htop_le : (⊤ : L) ≤ @contraction L (Set ℕ) inferInstance inferInstance inferInstance
          (setCommMonoid ℕ) φ ∅ := he0
      rw [hcont_empty] at htop_le
      exact bot_ne_top (top_unique htop_le)
    have he0_cl : e0 ∈ closure V := by
      rw [mem_closure_iff]
      intro W hWop he0W
      obtain ⟨W', hW'op, rfl⟩ := isOpen_induced_iff.mp hWop
      have hbasis : IsTopologicalBasis (IsLower.lowerBasis (WithLower (Set ℕ))) :=
        IsLower.isTopologicalBasis
      obtain ⟨B, hBmem, he0B, hBW'⟩ := hbasis.isOpen_iff.mp hW'op (WithLower.toLower ∅) he0W
      obtain ⟨F, hFfin, rfl⟩ := hBmem
      have hFne : ∀ b ∈ F, (WithLower.ofLower b : Set ℕ).Nonempty := by
        intro b hb
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        apply he0B
        exact ⟨b, hb, by change WithLower.ofLower b ≤ ∅; rw [hempty]⟩
      have hF_choice : ∀ b : WithLower (Set ℕ), ∃ n : ℕ, b ∈ F → n ∈ WithLower.ofLower b := by
        intro b
        by_cases hb : b ∈ F
        · exact ⟨(hFne b hb).choose, fun _ ↦ (hFne b hb).choose_spec⟩
        · exact ⟨0, fun h ↦ absurd h hb⟩
      choose f hf using hF_choice
      let K : Set ℕ := if F = ∅ then {0} else f '' F
      have hKne : K.Nonempty := by
        by_cases hFe : F = ∅
        · simp [K, hFe]
        · obtain ⟨b, hbF⟩ := nonempty_iff_ne_empty.mpr hFe
          exact ⟨f b, by simp only [K, hFe, ↓reduceIte]; exact mem_image_of_mem f hbF⟩
      have hKfin : K.Finite := by
        by_cases hFe : F = ∅
        · simp [K, hFe]
        · simp only [K, hFe, ↓reduceIte]
          exact hFfin.image f
      let y : Set ℕ := Kᶜ
      have hyS' : y ∈ S' := by
        intro hyuniv
        obtain ⟨n, hnK⟩ := hKne
        have : n ∈ y := hyuniv ▸ mem_univ n
        exact this hnK
      let py : LowerSpace (Set ℕ) S' := ⟨WithLower.toLower y, hyS'⟩
      refine ⟨py, hBW' ?_, ?_⟩
      · simp only [mem_compl_iff, SetLike.mem_coe, mem_upperClosure]
        rintro ⟨b, hbF, hby⟩
        have hFe : F ≠ ∅ := nonempty_iff_ne_empty.mp ⟨b, hbF⟩
        have hch_mem : f b ∈ WithLower.ofLower b := hf b hbF
        have hch_K : f b ∈ K := by
          simp only [K, hFe, ↓reduceIte]
          exact mem_image_of_mem f hbF
        have hby' : WithLower.ofLower b ⊆ y := hby
        exact hby' hch_mem hch_K
      · change (⊤ : L) ≤ @contraction L (Set ℕ) inferInstance inferInstance inferInstance
            (setCommMonoid ℕ) φ y
        rw [hcont_cofinite y (by simpa [y] using hKfin)]
    rw [hVclosed.closure_eq] at he0_cl
    exact he0_not he0_cl

end ContinuousMaps

end LowerSpace

end Homomorphisms

end MulLattice

end Papers.arxiv_2407_04665
