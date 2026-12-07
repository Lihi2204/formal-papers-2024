module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talia Fernós, "Le Conte de la Mesure sur
   les Complexes Cubiques CAT(0)", arXiv:2403.16360v1, https://arxiv.org/abs/2403.16360. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16360.Defs
public import Papers.arxiv_2403_16360.WalledAndRoller
public import Papers.arxiv_2403_16360.DimensionAndDecomposition
public import Papers.arxiv_2403_16360.LiftingAndMeasures
public import Papers.arxiv_2403_16360.Intervals
public import Papers.arxiv_2403_16360.FiniteOrbitCounterexample
public import Papers.arxiv_2403_16360.Examples
public import PaperLib.GroupTheory.Amenable.FixedPoint

import Mathlib.Topology.ContinuousOn
import TauCeti.GroupTheory.Amenable.Finite

/-!
# Main Results for Fernós (arXiv:2403.16360v1)

Headline results and counterexample refutations for Talia Fernós, *Le Conte de la Mesure sur les
Complexes Cubiques CAT(0)* (`arXiv:2403.16360v1`), under standard Lean axioms:

1. **Section 2.2 Forgetful Projection Corollary (`LeConte.tex:239-241`)**:
   `cor_roller_projection_of_involutionInvariant` packages the coordinate restriction map
   `rollerRestrict` associated with an involution-invariant halfspace family `𝔓'` as a
   continuous, surjective, median-preserving, `1`-Lipschitz projection onto `Roller
   (restrictCubeSet V K)` computing the restricted extended distance on `2^{\mathfrak{H}}`.
2. **Main Theorem Part 2 (`LeConte.tex:150, 413`)**:
   `exists_smulInvariant_probMeasure_roller`, `main_theorem_part2_of_continuousSMul`,
   `main_theorem_part2`, `main_theorem_part2_not_finiteDim`, and `main_theorem_part2_lift_equiv`
   combine Furstenberg's theorem
   (`TauCeti.Amenable.exists_isProbabilityMeasure_regular_smulInvariantMeasure`), the lifting
   decomposition (`range_rollerLift`, `rollerSMul_rollerLift`), and the direct proof of
   Caprace–Fernós–Iozzi Lemma 4.7 (`cfi_lemma_4_7`) to construct a `Γ`-invariant Roller interval.
3. **Non-vacuity witnesses and refutations (`LeConte.tex:147-149, 156-159`)**:
   `main_theorem_part2_nonvacuous` and `main_theorem_part2_not_finiteDim_nonvacuous` exhibit
   concrete nontrivial finite- and infinite-dimensional witnesses for `main_theorem_part2` and
   `main_theorem_part2_not_finiteDim`, while `standing_hypotheses_nonvacuous_a5`,
   `refute_main_theorem_part1`, `refute_tits_alternative_cor`, and
   `refute_tits_alternative_cor_freely_acting` (re-exported from `FiniteOrbitCounterexample.lean`)
   record the counterexample refutations of Main Theorem Part 1 and Tits' Alternative under all
   stated hypotheses (with no conditional wrappers for the refuted claims).

## Source correspondence (`LeConte.tex`)

- Section 2.2 (`LeConte.tex:239-241`): `cor_roller_projection_of_involutionInvariant`.
- Introduction & unnumbered 4th section *Proof of the Main Theorem* (`LeConte.tex:150, 411-413`):
  `exists_smulInvariant_probMeasure_roller`, `main_theorem_part2_of_continuousSMul`,
  `main_theorem_part2`, `main_theorem_part2_not_finiteDim`, `main_theorem_part2_lift_equiv`,
  `main_theorem_part2_nonvacuous`, `main_theorem_part2_not_finiteDim_nonvacuous`.
- Introduction & unnumbered 4th section *Proof of the Main Theorem*
  (`LeConte.tex:147-149, 156-159, 411-422`): `standing_hypotheses_nonvacuous_a5`,
  `refute_main_theorem_part1`, `refute_tits_alternative_cor`,
  `refute_tits_alternative_cor_freely_acting`.

## Formalization notes

Counterexample refutations of Main Theorem Part 1 (`LeConte.tex:147-149`) and the Tits' Alternative
Corollary (`LeConte.tex:156-159`), together with the concrete `A₅` counterexample in dimension `6`,
are established in `FiniteOrbitCounterexample.lean` and re-exported below; no conditional wrappers
are provided for those refuted statements. See `README.md`.
-/

public section

open Set MeasureTheory Topology
open scoped ENNReal

open PaperLib

namespace Papers.arxiv_2403_16360

/-! ### Section 2.2: Forgetful Projection Corollary (`LeConte.tex:239-241`) -/

section ForgetfulProjection

/-- **Forgetful Projection Corollary** (`LeConte.tex:239-241`): for an involution-invariant
collection of halfspaces `𝔓' ⊆ HalfspaceIdx V`, letting `K` be its underlying hyperplanes and
`V' = restrictCubeSet V K`, the canonical projection `π := rollerRestrict V K : Roller V → Roller
V'` is continuous, surjective, `1`-Lipschitz for `rollerDist`, computes the restricted extended
metric `halfspaceExtendedDist (rollerHalfspacesOf u ∩ 𝔓') (rollerHalfspacesOf v ∩ 𝔓')`, and
preserves medians. -/
theorem cor_roller_projection_of_involutionInvariant {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] (𝔓' : Set (HalfspaceIdx V))
    (h𝔓' : ∀ p ∈ 𝔓', halfspaceFlip p ∈ 𝔓') :
    let K : Set H := {h : H | ∃ p ∈ 𝔓', p.1.1 = h}
    let V' : Set (K → Bool) := restrictCubeSet V K
    let _ : CubicalComplex.IsMedianCubeSet V' := isMedianCubeSet_restrictCubeSet V K
    let π : Roller V → Roller V' := rollerRestrict V K
    Continuous π ∧ Function.Surjective π ∧
      (∀ u v : Roller V, rollerDist (π u) (π v) ≤ rollerDist u v) ∧
      (∀ u v : Roller V,
        halfspaceExtendedDist (rollerHalfspacesOf u ∩ 𝔓') (rollerHalfspacesOf v ∩ 𝔓') =
          (rollerDist (π u) (π v) : ℝ≥0∞)) ∧
      (∀ x y z : Roller V,
        π (MedianAlgebra.median x y z) = MedianAlgebra.median (π x) (π y) (π z)) := by
  intro K V' _ π
  exact ⟨continuous_rollerRestrict V K, rollerRestrict_surjective V K,
    fun u v ↦ rollerDist_rollerRestrict_le K u v,
    fun u v ↦ halfspaceExtendedDist_inter_rollerHalfspacesOf 𝔓' h𝔓' u v,
    fun x y z ↦ rollerRestrict_median K x y z⟩

end ForgetfulProjection

/-! ### Main Theorem Part 2 (`LeConte.tex:150, 413`) -/

section MainTheoremPart2

/-- Any amenable topological group acting continuously by Hamming isometries on `Roller V` admits
a regular `Γ`-invariant Borel probability measure on `Roller V`. -/
theorem exists_smulInvariant_probMeasure_roller {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [TauCeti.Amenable Γ] [MulAction Γ V] (hact : IsHammingAction Γ V)
    (hcsmul : let _ := rollerMulAction hact; ContinuousSMul Γ (Roller V)) :
    let _ := rollerMulAction hact
    ∃ μ : Measure (Roller V),
      IsProbabilityMeasure μ ∧ μ.Regular ∧ SMulInvariantMeasure Γ (Roller V) μ := by
  let _ := rollerMulAction hact
  let _ : ContinuousSMul Γ (Roller V) := hcsmul
  obtain ⟨μ, hprob, hreg, hinv, _⟩ :=
    TauCeti.Amenable.exists_isProbabilityMeasure_regular_smulInvariantMeasure (G := Γ) (Roller V)
  exact ⟨μ, hprob, hreg, hinv⟩

/-- **Main Theorem Part 2 (continuous-action form)**: any amenable topological group acting
continuously by Hamming isometries on `Roller V` preserves a nonempty Roller interval `I`. -/
theorem main_theorem_part2_of_continuousSMul {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [TauCeti.Amenable Γ] [MulAction Γ V] (hact : IsHammingAction Γ V)
    (hcsmul : let _ := rollerMulAction hact; ContinuousSMul Γ (Roller V)) :
    ∃ I : Set (Roller V),
      I.Nonempty ∧ IsRollerInterval I ∧ ∀ (g : Γ) (x : Roller V), x ∈ I →
        rollerSMul hact g x ∈ I := by
  let _ := rollerMulAction hact
  obtain ⟨μ, hprob, -, hinv⟩ := exists_smulInvariant_probMeasure_roller hact hcsmul
  let _ : IsProbabilityMeasure μ := hprob
  have ⟨_, hactI, hI⟩ := invariant_inter_measHalfspaces_of_smulInvariant hact μ hinv
  have hcons := isConsistentHalfspaceSet_measHalfspaces μ
  have hne : (⋂ p ∈ measHalfspaces V μ, rollerHalfspace V p).Nonempty := by
    rw [← range_rollerLift (measHalfspaces V μ) hcons]
    exact Set.range_nonempty _
  exact ⟨⋂ p ∈ measHalfspaces V μ, rollerHalfspace V p, hne, hI, hactI⟩

/-- **Main Theorem Part 2 (`LeConte.tex:150, 413`)**: any discrete amenable group acting by Hamming
isometries on a nonempty median cube set `V` preserves a nonempty interval `I` in `Roller V`
(without any dimension restriction on `V`). -/
theorem main_theorem_part2 {H : Type*} {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    [Nonempty V] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [TauCeti.Amenable Γ] [MulAction Γ V] (hact : IsHammingAction Γ V) :
    ∃ I : Set (Roller V),
      I.Nonempty ∧ IsRollerInterval I ∧ ∀ (g : Γ) (x : Roller V), x ∈ I →
        rollerSMul hact g x ∈ I := by
  let _ := rollerMulAction hact
  let _ : ContinuousConstSMul Γ (Roller V) := continuousConstSMul_roller hact
  let hcsmul : ContinuousSMul Γ (Roller V) :=
    ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  exact main_theorem_part2_of_continuousSMul hact hcsmul

/-- Literal `LeConte.tex:150` formulation of Main Theorem Part 2 for non-finite-dimensional median
cube sets `V`. -/
theorem main_theorem_part2_not_finiteDim {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] (_hinf : ¬ IsFiniteDimCubeSet V)
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [TauCeti.Amenable Γ]
    [MulAction Γ V] (hact : IsHammingAction Γ V) :
    ∃ I : Set (Roller V),
      I.Nonempty ∧ IsRollerInterval I ∧ ∀ (g : Γ) (x : Roller V), x ∈ I → rollerSMul hact g x ∈ I :=
  main_theorem_part2 hact

/-- Lifting-decomposition form of Main Theorem Part 2 (`LeConte.tex:413`): for an amenable
discrete group acting by Hamming isometries on `V`, there exists a `Γ`-invariant regular Borel
probability measure `μ` on `Roller V` whose halfspace intersection `I = ⋂ p ∈ measHalfspaces V μ,
rollerHalfspace V p` is a `Γ`-invariant nonempty Roller interval obtained as the image of the
`Γ`-equivariant isometric closed embedding `rollerLift` from the interval
`Roller (liftCubeSet V (measHalfspaces V μ))` (by `cfi_lemma_4_7`). -/
theorem main_theorem_part2_lift_equiv {H : Type*} {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] [TauCeti.Amenable Γ] [MulAction Γ V] (hact : IsHammingAction Γ V) :
    ∃ (μ : Measure (Roller V)) (hprob : IsProbabilityMeasure μ),
      let _ := hprob
      let _ := rollerMulAction hact
      ∃ (hinv : SMulInvariantMeasure Γ (Roller V) μ),
        let S := measHalfspaces V μ
        let hcons := isConsistentHalfspaceSet_measHalfspaces μ
        let hS := measHalfspaces_smul_invariant hact μ hinv
        let _ := liftMulAction hact hS
        μ.Regular ∧
          IsRollerInterval (Set.univ : Set (Roller (liftCubeSet V S))) ∧
          IsRollerInterval (⋂ p ∈ S, rollerHalfspace V p) ∧
          (⋂ p ∈ S, rollerHalfspace V p).Nonempty ∧
          Topology.IsClosedEmbedding (rollerLift S hcons) ∧
          Set.range (rollerLift S hcons) = (⋂ p ∈ S, rollerHalfspace V p) ∧
          (∀ u₁ u₂ : Roller (liftCubeSet V S),
            rollerDist (rollerLift S hcons u₁) (rollerLift S hcons u₂) = rollerDist u₁ u₂) ∧
          (∀ (g : Γ) (u' : Roller (liftCubeSet V S)),
            rollerSMul hact g (rollerLift S hcons u') =
              rollerLift S hcons
                (rollerSMul (isHammingAction_liftCubeSet hact hS) g u')) ∧
          (∀ (g : Γ) (x : Roller V), x ∈ (⋂ p ∈ S, rollerHalfspace V p) →
            rollerSMul hact g x ∈ (⋂ p ∈ S, rollerHalfspace V p)) := by
  let _ := rollerMulAction hact
  let _ : ContinuousConstSMul Γ (Roller V) := continuousConstSMul_roller hact
  let hcsmul : ContinuousSMul Γ (Roller V) :=
    ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  obtain ⟨μ, hprob, hreg, hinv⟩ := exists_smulInvariant_probMeasure_roller hact hcsmul
  let _ : IsProbabilityMeasure μ := hprob
  let S := measHalfspaces V μ
  let hcons := isConsistentHalfspaceSet_measHalfspaces μ
  let hS := measHalfspaces_smul_invariant hact μ hinv
  let _ := liftMulAction hact hS
  have ⟨_, hactI, hI⟩ := invariant_inter_measHalfspaces_of_smulInvariant hact μ hinv
  have hne : (⋂ p ∈ S, rollerHalfspace V p).Nonempty := by
    rw [← range_rollerLift S hcons]
    exact Set.range_nonempty _
  refine ⟨μ, hprob, hinv, hreg, cfi_lemma_4_7 μ, hI, hne,
    isClosedEmbedding_rollerLift S hcons, range_rollerLift S hcons,
    rollerDist_rollerLift S hcons, fun g u' ↦ rollerSMul_rollerLift hact hcons hS g u', hactI⟩

end MainTheoremPart2

/-! ### Non-vacuity witnesses and refutations (`LeConte.tex:147-149, 156-159`) -/

section NonVacuityAndRefutations

private def cube2 : Set (Fin 2 → Bool) := Set.univ

private lemma isMedianCubeSet_cube2 : CubicalComplex.IsMedianCubeSet cube2 where
  isMedianClosed _ _ _ _ _ _ := trivial
  finite_diffSet _ _ _ _ := Set.toFinite _
  exists_flip_mem u v _ _ hne := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, hi, trivial⟩

private def permSwap2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

@[instance_reducible]
private def flipActionCube2 : MulAction (Equiv.Perm (Fin 2)) cube2 where
  smul g v := ⟨fun i ↦ v.1 (g.symm i), trivial⟩
  one_smul v := Subtype.ext (by ext i; rfl)
  mul_smul g₁ g₂ v := Subtype.ext (by
    ext i
    change v.1 ((g₁ * g₂).symm i) = v.1 (g₂.symm (g₁.symm i))
    rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply])

private lemma isHammingAction_flipActionCube2 :
    let _ := flipActionCube2
    IsHammingAction (Equiv.Perm (Fin 2)) cube2 := by
  intro _
  rw [isHammingAction_iff]
  intro g u v
  have himg : (g : Equiv.Perm (Fin 2)) '' CubicalComplex.diffSet u.1 v.1 =
      CubicalComplex.diffSet (g • u).1 (g • v).1 := by
    ext i
    simp only [Set.mem_image, CubicalComplex.mem_diffSet_iff, ne_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩
      change u.1 (g.symm (g j)) ≠ v.1 (g.symm (g j))
      simpa using hj
    · intro hi
      refine ⟨g.symm i, hi, g.apply_symm_apply i⟩
  rw [← himg, Set.ncard_image_of_injective _ g.injective]

private lemma faithfulSMul_flipActionCube2 :
    let _ := flipActionCube2
    FaithfulSMul (Equiv.Perm (Fin 2)) cube2 := by
  let _ := flipActionCube2
  refine ⟨fun {g₁ g₂} h ↦ Equiv.ext fun i ↦ ?_⟩
  let v : cube2 := ⟨fun k ↦ decide (k = i), trivial⟩
  have hv := congrArg (fun w : cube2 ↦ w.1 (g₁ i)) (h v)
  change decide (g₁.symm (g₁ i) = i) = decide (g₂.symm (g₁ i) = i) at hv
  have hv' : g₂.symm (g₁ i) = i := by
    simpa [Equiv.symm_apply_apply] using hv.symm
  exact (Equiv.symm_apply_eq g₂).mp hv'

/-- Non-vacuity witness for `main_theorem_part2`: the `2`-cube
`cube2 = Set.univ : Set (Fin 2 → Bool)` (with `Nontrivial cube2`) equipped with the faithful,
non-trivial Hamming-isometric coordinate permutation action of the finite amenable group
`Equiv.Perm (Fin 2)` satisfies all hypotheses of `main_theorem_part2` and admits an invariant
nonempty Roller interval. -/
theorem main_theorem_part2_nonvacuous :
    ∃ (H : Type) (V : Set (H → Bool)) (_ : CubicalComplex.IsMedianCubeSet V)
      (_ : Nonempty V) (_ : Nontrivial V)
      (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : DiscreteTopology Γ)
      (_ : TauCeti.Amenable Γ) (_ : MulAction Γ V) (hact : IsHammingAction Γ V),
      FaithfulSMul Γ V ∧ Nontrivial Γ ∧
        ∃ I : Set (Roller V),
          I.Nonempty ∧ IsRollerInterval I ∧ ∀ (g : Γ) (x : Roller V), x ∈ I →
            rollerSMul hact g x ∈ I := by
  let _ := isMedianCubeSet_cube2
  let _ : Nonempty cube2 := ⟨⟨fun _ ↦ false, trivial⟩⟩
  let _ : Nontrivial cube2 :=
    ⟨⟨⟨fun _ ↦ false, trivial⟩, ⟨fun _ ↦ true, trivial⟩, fun h ↦
      Bool.false_ne_true (congrArg (fun w : cube2 ↦ w.1 0) h)⟩⟩
  let _ : TopologicalSpace (Equiv.Perm (Fin 2)) := ⊥
  let _ : DiscreteTopology (Equiv.Perm (Fin 2)) := ⟨rfl⟩
  let _ : IsTopologicalGroup (Equiv.Perm (Fin 2)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let _ : TauCeti.Amenable (Equiv.Perm (Fin 2)) := TauCeti.Amenable.of_finite
  let _ := flipActionCube2
  let _ := faithfulSMul_flipActionCube2
  have hntG : Nontrivial (Equiv.Perm (Fin 2)) :=
    ⟨⟨permSwap2, 1, fun h ↦ by
      have h0 := Equiv.congr_fun h 0
      simp [permSwap2] at h0⟩⟩
  exact ⟨Fin 2, cube2, isMedianCubeSet_cube2, inferInstance, inferInstance,
    Equiv.Perm (Fin 2), inferInstance, ⊥, ⟨rfl⟩, TauCeti.Amenable.of_finite, flipActionCube2,
    isHammingAction_flipActionCube2, faithfulSMul_flipActionCube2, hntG,
    main_theorem_part2 isHammingAction_flipActionCube2⟩

/-- Infinite-dimensional non-vacuity witness for `main_theorem_part2_not_finiteDim`: the
restricted direct sum `directSumDihedralGroup` acting on `directSumIntCubeSet`
(`¬ IsFiniteDimCubeSet directSumIntCubeSet`) satisfies all hypotheses of
`main_theorem_part2_not_finiteDim` and preserves a nonempty Roller interval. -/
theorem main_theorem_part2_not_finiteDim_nonvacuous :
    ∃ (H : Type) (V : Set (H → Bool)) (_ : CubicalComplex.IsMedianCubeSet V)
      (_ : Nonempty V) (_ : ¬ IsFiniteDimCubeSet V)
      (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : DiscreteTopology Γ)
      (_ : TauCeti.Amenable Γ) (_ : MulAction Γ V) (hact : IsHammingAction Γ V),
      Nontrivial Γ ∧
        ∃ I : Set (Roller V),
          I.Nonempty ∧ IsRollerInterval I ∧ ∀ (g : Γ) (x : Roller V), x ∈ I →
            rollerSMul hact g x ∈ I := by
  let _ := isMedianCubeSet_directSumIntCubeSet
  let _ : Nonempty directSumIntCubeSet :=
    ⟨⟨directSumIntVertex 0, mem_directSumIntCubeSet_iff.mpr ⟨0, rfl⟩⟩⟩
  let tG : TopologicalSpace directSumDihedralGroup := ⊥
  let _ : DiscreteTopology directSumDihedralGroup := ⟨rfl⟩
  let hAmen : TauCeti.Amenable directSumDihedralGroup :=
    tauCeti_amenable_directSumDihedralGroup tG
  let _ := directSumDihedralMulAction
  let g₀ : directSumDihedralGroup :=
    ⟨Function.update 1 0 (DihedralGroup.sr 0), mem_directSumDihedralGroup_iff.mpr <|
      (Set.finite_singleton 0).subset fun j hj ↦ by
        rw [Set.mem_singleton_iff]
        by_contra hne
        exact hj (Function.update_of_ne hne _ _)⟩
  have hg₀_ne : g₀ ≠ 1 := by
    intro heq
    have h0 := congrArg (fun x : directSumDihedralGroup ↦ x.1 0) heq
    simp only [g₀, Function.update_self, OneMemClass.coe_one, Pi.one_apply] at h0
    rw [DihedralGroup.one_def] at h0
    cases h0
  have hntG : Nontrivial directSumDihedralGroup := ⟨⟨g₀, 1, hg₀_ne⟩⟩
  exact ⟨ℕ × ℤ, directSumIntCubeSet, isMedianCubeSet_directSumIntCubeSet, inferInstance,
    not_isFiniteDimCubeSet_directSumIntCubeSet, directSumDihedralGroup, inferInstance, tG, ⟨rfl⟩,
    hAmen, directSumDihedralMulAction, isHammingAction_directSumDihedral, hntG,
    main_theorem_part2_not_finiteDim not_isFiniteDimCubeSet_directSumIntCubeSet
      isHammingAction_directSumDihedral⟩

/-- Summary export of the joint non-vacuity witness for Main Theorem Part 1 and Tits'
Alternative (`FiniteOrbitCounterexample.lean`). -/
theorem main_results_standing_hypotheses_nonvacuous :
    ∃ (H : Type) (V : Set (H → Bool)) (_ : CubicalComplex.IsMedianCubeSet V)
      (_ : CubicalComplex.IsLocallyFiniteCubeSet V),
      V.Nonempty ∧ ∃ (D : ℕ), HasDimAtMost V D ∧ SubcubeIn V D ∧
      ∃ (Γ : Type) (_ : Group Γ) (_ : MulAction Γ V) (hact : IsHammingAction Γ V),
        FaithfulSMul Γ V ∧
        ∃ I : Set (Roller V), IsRollerInterval I ∧
          ∀ (g : Γ) (x : Roller V), x ∈ I → rollerSMul hact g x ∈ I :=
  standing_hypotheses_nonvacuous_a5

/-- Summary export of the disproof of Main Theorem Part 1 (`LeConte.tex:147-149`), proved
under standard Lean axioms in `FiniteOrbitCounterexample.lean`. -/
theorem main_results_refute_part1 :
    ¬ ∀ (H : Type) (V : Set (H → Bool)) [CubicalComplex.IsMedianCubeSet V]
        [CubicalComplex.IsLocallyFiniteCubeSet V],
        V.Nonempty → ∀ (D : ℕ), HasDimAtMost V D → SubcubeIn V D →
        ∀ (Γ : Type) [Group Γ] [MulAction Γ V] (hact : IsHammingAction Γ V)
          [FaithfulSMul Γ V] (I : Set (Roller V)),
          IsRollerInterval I →
          (∀ (g : Γ) (x : Roller V), x ∈ I → rollerSMul hact g x ∈ I) →
          let _ := rollerMulAction hact
          ∃ x : Roller V, ∃ N : ℕ,
            N ≤ D ∧ (MulAction.orbit Γ x).Finite ∧ (MulAction.orbit Γ x).ncard = 2 ^ N :=
  refute_main_theorem_part1

/-- Summary export of the stronger disproof of the Tits' Alternative Corollary
(`LeConte.tex:156-159`), proved under standard Lean axioms in
`FiniteOrbitCounterexample.lean`. -/
theorem main_results_refute_tits_alternative :
    ¬ ∀ (H : Type) (V : Set (H → Bool)) [CubicalComplex.IsMedianCubeSet V]
        [CubicalComplex.IsLocallyFiniteCubeSet V],
        V.Nonempty → ∀ (D : ℕ), HasDimAtMost V D → SubcubeIn V D →
        ∀ (Γ : Type) [Group Γ] [MulAction Γ V] (hact : IsHammingAction Γ V)
          [FaithfulSMul Γ V],
          (∃ φ : FreeGroup (Fin 2) →* Γ, Function.Injective φ) ∨
          (let _ := rollerMulAction hact
           ∃ x : Roller V, ∃ N : ℕ,
             N ≤ D ∧ (MulAction.orbit Γ x).Finite ∧ (MulAction.orbit Γ x).ncard = 2 ^ N) :=
  refute_tits_alternative_cor

/-- Summary export of the exact-wording disproof of the Tits' Alternative Corollary
(`LeConte.tex:156-159`) with free action on `V` inside the disjunction, proved under standard
Lean axioms in `FiniteOrbitCounterexample.lean`. -/
theorem main_results_refute_tits_alternative_freely_acting :
    ¬ ∀ (H : Type) (V : Set (H → Bool)) [CubicalComplex.IsMedianCubeSet V]
        [CubicalComplex.IsLocallyFiniteCubeSet V],
        V.Nonempty → ∀ (D : ℕ), HasDimAtMost V D → SubcubeIn V D →
        ∀ (Γ : Type) [Group Γ] [MulAction Γ V] (hact : IsHammingAction Γ V)
          [FaithfulSMul Γ V],
          (∃ φ : FreeGroup (Fin 2) →* Γ, Function.Injective φ ∧
            ∀ w : FreeGroup (Fin 2), w ≠ 1 → ∀ v : V, φ w • v ≠ v) ∨
          (let _ := rollerMulAction hact
           ∃ x : Roller V, ∃ N : ℕ,
             N ≤ D ∧ (MulAction.orbit Γ x).Finite ∧ (MulAction.orbit Γ x).ncard = 2 ^ N) :=
  refute_tits_alternative_cor_freely_acting

end NonVacuityAndRefutations

end Papers.arxiv_2403_16360
