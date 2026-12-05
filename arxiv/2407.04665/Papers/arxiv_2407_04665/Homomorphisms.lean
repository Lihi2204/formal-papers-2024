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
import Papers.arxiv_2407_04665.SeparationSpectral

/-!
# Multiplicative Lattice Homomorphisms and Induced Continuous Maps

This module formalizes multiplicative lattice homomorphisms, contractions, kernels, and
Proposition `\label{conmap}` of Amartya Goswami, *Lower spaces of multiplicative lattices*
(`arXiv:2407.04665v1`):

- **Multiplicative lattice homomorphisms & Proposition `\label{conmap}`
  (`MultiplicativeLattice.MulLatticeHom`, `MulLattice.IsUnitalMulLatticeHom`,
  `MulLattice.contraction`, `MulLattice.LowerSpace.continuous_inducedMap`,
  `MulLattice.LowerSpace.isEmbedding_inducedMap_of_surjective`,
  `MulLattice.LowerSpace.homeomorph_hull_ker_of_saturated`,
  `MulLattice.LowerSpace.le_of_mem_ker_of_denseRange_inducedMap`,
  `MulLattice.LowerSpace.denseRange_inducedMap_iff_of_range_eq_hull`)**: continuity, embedding
  and closed-image homeomorphism onto `hull S (ker φ)` under saturation and image compatibility
  (`∀ x ∈ S, ker φ ≤ x → φ x ∈ S'`, with a counterexample on `Fin 4` showing saturation is
  required), and density characterization for the induced map `φ_*`.

## Main declarations

- `MulLattice.IsUnitalMulLatticeHom`, `MulLattice.contraction`, `MulLattice.ker`,
  `MulLattice.HasContractionProperty`
- `MulLattice.LowerSpace.inducedMap`, `MulLattice.LowerSpace.continuous_inducedMap`,
  `MulLattice.LowerSpace.isEmbedding_inducedMap_of_surjective`,
  `MulLattice.LowerSpace.homeomorph_hull_ker_of_saturated`,
  `MulLattice.LowerSpace.not_range_inducedMap_eq_hull_ker`,
  `MulLattice.LowerSpace.le_of_mem_ker_of_denseRange_inducedMap`,
  `MulLattice.LowerSpace.denseRange_inducedMap_iff_of_range_eq_hull`

## Source correspondence

- `arXiv:2407.04665v1`, Section 2, Proposition `\label{conmap}`:
  - Clause (1): `continuous_inducedMap`
  - Clause (2): `isEmbedding_inducedMap_of_surjective`, `homeomorph_hull_ker_of_saturated`,
    `not_range_inducedMap_eq_hull_ker`
  - Clause (3): `le_of_mem_ker_of_denseRange_inducedMap`,
    `denseRange_inducedMap_iff_of_range_eq_hull`
-/

@[expose] public section

namespace Papers.arxiv_2407_04665

open Set Topology TopologicalSpace

namespace MulLattice

section Homomorphisms

/-- A multiplicative lattice homomorphism `φ : MultiplicativeLattice.MulLatticeHom L L'` is
*unital* if it preserves the multiplicative identity `1`. -/
def IsUnitalMulLatticeHom {L L' : Type*} [Lattice L] [CommMonoid L] [Lattice L'] [CommMonoid L']
    (φ : MultiplicativeLattice.MulLatticeHom L L') : Prop :=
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
    contraction φ y = sSup {x : L | φ x ≤ y} := rfl

theorem ker_def (φ : MultiplicativeLattice.MulLatticeHom L L') : ker φ = contraction φ ⊥ := rfl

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
def HasContractionProperty (φ : MultiplicativeLattice.MulLatticeHom L L')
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

/-- Proposition `\label{conmap}`(1): if `φ` preserves arbitrary suprema and `(S, S')` satisfies the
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

/-- Proposition `\label{conmap}`(2) (embedding): when `φ` is surjective and preserves arbitrary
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

/-- Proposition `\label{conmap}`(2) (repaired): when `φ` is surjective and saturated on `S`
above `ker φ`, `LowerSpace L' S'` is homeomorphic to the closed subspace `hull S (ker φ)`. -/
noncomputable def homeomorph_hull_ker_of_saturated (φ : MultiplicativeLattice.MulLatticeHom L L')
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

/-- Counterexample showing saturation cannot be omitted in Proposition `\label{conmap}`(2): for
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
  let _ : CommMonoid (Fin 4) := fin4CommMonoid
  let _ : CommMonoid (Fin 2) := fin2CommMonoid
  have hquant4 : @IsQuantale (Fin 4) fin4CommMonoid.toSemigroup inferInstance :=
    isQuantale_fin_min 3 fin4CommMonoid (fun _ _ ↦ rfl)
  have hint4 : @MultiplicativeLattice.IsIntegral (Fin 4) fin4CommMonoid.toOne _ := ⟨rfl⟩
  have hquant2 : @IsQuantale (Fin 2) fin2CommMonoid.toSemigroup inferInstance :=
    isQuantale_fin_min 1 fin2CommMonoid (fun _ _ ↦ rfl)
  have hint2 : @MultiplicativeLattice.IsIntegral (Fin 2) fin2CommMonoid.toOne _ := ⟨rfl⟩
  let φ : @MultiplicativeLattice.MulLatticeHom (Fin 4) (Fin 2)
      inferInstance fin4CommMonoid.toMul inferInstance fin2CommMonoid.toMul :=
    @MultiplicativeLattice.MulLatticeHom.mk (Fin 4) (Fin 2)
      inferInstance fin4CommMonoid.toMul inferInstance fin2CommMonoid.toMul
      ⟨⟨fin4ToFin2Fun, fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl⟩,
        fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl⟩
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
  have h1 : @IsUnitalMulLatticeHom (Fin 4) (Fin 2)
      inferInstance fin4CommMonoid inferInstance fin2CommMonoid φ := rfl
  have hSup : ∀ A : Set (Fin 4), φ (sSup A) = sSup (φ '' A) := by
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
  have hsurj : Function.Surjective φ := by
    intro y
    fin_cases y
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  have hcont0 : contraction φ 0 = 1 := by
    apply le_antisymm
    · refine sSup_le fun x hx ↦ ?_
      fin_cases x <;> revert hx <;> decide
    · exact le_sSup (s := {x : Fin 4 | φ x ≤ 0}) (by decide)
  have hker_eq : ker φ = 1 := by
    rw [ker_def, bot_eq_zero, hcont0]
  let S : Set (Fin 4) := {1, 2}
  let S' : Set (Fin 2) := {0}
  have hcont : HasContractionProperty φ S S' := by
    rintro y rfl
    rw [hcont0]
    exact Or.inl rfl
  refine ⟨Fin 4, Fin 2, inferInstance, fin4CommMonoid, hquant4, hint4,
    inferInstance, fin2CommMonoid, hquant2, hint2, φ, S, S', hcont, h1, hSup, hsurj, ?_, ?_⟩
  · intro heq
    have h2mem : (⟨WithLower.toLower (2 : Fin 4), Or.inr rfl⟩ : LowerSpace (Fin 4) S) ∈
        hull S (ker φ) := by
      rw [mem_hull_iff, hker_eq]
      decide
    rw [← heq] at h2mem
    rcases h2mem with ⟨⟨y, hyS⟩, hy⟩
    have hy0 : y = WithLower.toLower 0 := by
      rw [mem_singleton_iff] at hyS
      exact WithLower.ofLower.injective hyS
    subst hy0
    have hval := congrArg (fun p : LowerSpace (Fin 4) S ↦ WithLower.ofLower p.1) hy
    change contraction φ 0 = 2 at hval
    rw [hcont0] at hval
    exact absurd hval (by decide)
  · intro hcl
    have h1mem : (⟨WithLower.toLower (1 : Fin 4), Or.inl rfl⟩ : LowerSpace (Fin 4) S) ∈
        range (inducedMap φ hcont) :=
      ⟨⟨WithLower.toLower 0, rfl⟩, Subtype.ext (WithLower.ofLower.injective hcont0)⟩
    have h2mem : (⟨WithLower.toLower (2 : Fin 4), Or.inr rfl⟩ : LowerSpace (Fin 4) S) ∈
        closure (range (inducedMap φ hcont)) := by
      have h12 : (⟨WithLower.toLower (2 : Fin 4), Or.inr rfl⟩ : LowerSpace (Fin 4) S) ∈
          hull S (WithLower.ofLower (⟨WithLower.toLower (1 : Fin 4), Or.inl rfl⟩ :
            LowerSpace (Fin 4) S).1) := by
        rw [mem_hull_iff]
        decide
      rw [← closure_singleton_eq_hull] at h12
      exact closure_mono (singleton_subset_iff.mpr h1mem) h12
    rw [hcl.closure_eq] at h2mem
    rcases h2mem with ⟨⟨y, hyS⟩, hy⟩
    have hy0 : y = WithLower.toLower 0 := by
      rw [mem_singleton_iff] at hyS
      exact WithLower.ofLower.injective hyS
    subst hy0
    have hval := congrArg (fun p : LowerSpace (Fin 4) S ↦ WithLower.ofLower p.1) hy
    change contraction φ 0 = 2 at hval
    rw [hcont0] at hval
    exact absurd hval (by decide)

/-- Proposition `\label{conmap}`(3) (forward direction): if `inducedMap φ hcont` has dense range in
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

/-- Proposition `\label{conmap}`(3) (equivalence when `range (inducedMap φ hcont) = hull S (ker φ)`,
in particular whenever `φ` is surjective and saturated on `S` above `ker φ`):
`inducedMap φ hcont` has dense range if and only if every `k` with `φ k = ⊥` satisfies
`∀ x ∈ S, k ≤ x`. -/
theorem denseRange_inducedMap_iff_of_range_eq_hull (φ : MultiplicativeLattice.MulLatticeHom L L')
    (hSup : ∀ A : Set L, φ (sSup A) = sSup (φ '' A))
    {S : Set L} {S' : Set L'} (hcont : HasContractionProperty φ S S')
    (hrange : range (inducedMap φ hcont) = hull S (ker φ)) :
    DenseRange (inducedMap φ hcont) ↔ ∀ k : L, φ k = ⊥ → ∀ x ∈ S, k ≤ x := by
  refine ⟨fun hdense _ hk _ hx ↦ le_of_mem_ker_of_denseRange_inducedMap φ hcont hdense hk hx, ?_⟩
  intro hle
  rw [DenseRange, Dense, hrange, (isClosed_hull S (ker φ)).closure_eq]
  intro ⟨x, hx⟩
  have hker_bot : φ (ker φ) = ⊥ :=
    le_antisymm ((le_contraction_iff φ hSup (ker φ) ⊥).mp le_rfl) bot_le
  exact hle (ker φ) hker_bot (WithLower.ofLower x) hx

end ContinuousMaps

end LowerSpace

end Homomorphisms

end MulLattice

end Papers.arxiv_2407_04665
