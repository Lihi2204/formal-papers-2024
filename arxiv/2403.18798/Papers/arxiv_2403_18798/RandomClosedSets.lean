module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietmar Ferger, "Weak convergence of
   probability measures on hyperspaces with the upper Fell-topology", arXiv:2403.18798,
   https://arxiv.org/abs/2403.18798. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18798.UpperFellWeak

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Distributional Convergence of Random Closed Sets and Measurable Selections

This module formalizes Section 3 of Dietmar Ferger's paper *Weak convergence of probability
measures on hyperspaces with the upper Fell-topology*, extending weak convergence of probability
measures on `(ChabautyCloseds E, upperFellTopology E)` to distributional convergence of random
closed sets and asymptotic behavior of measurable selections under standard Lean axioms:

1. **Random closed sets and induced distributions** (`IsRandomClosedSet`, `rcsLaw`, `rvLaw`,
   `canonical_rcs_exists`): Borel measurability of closed-set-valued maps into
   `ChabautyCloseds E`, their induced Borel probability distributions, and realization of every
   Borel probability measure on `ChabautyCloseds E` as the law of the identity map.
2. **Distributional convergence and finite compact-hit characterization** (`TendstoInDistUpperFell`,
   `TendstoInDistFell`, `theorem_thm1rcs`): equivalence of distributional convergence in the upper
   Fell topology with `limsup` inequalities on finite intersections of non-empty compact hitting
   events, and restriction to continuity compact sets whose hitting frontiers have probability zero.
3. **Monotonicity under almost-sure inclusion** (`lemma_sup_top`, `lemma_sup_mono`, `lemma_sub`):
   convergence to the full space `⊤`, preservation under almost-sure supersets in the limit, and
   preservation under asymptotically almost-sure subsets along the net.
4. **Capacity functionals and measurable selections** (`capacityFunctional`, `TendstoInDistToRCS`,
   `theorem_thm3_capacity`, `theorem_thm3_singleton`, `remark_thm3_eq_singleton`,
   `IsMeasurableSelection`, `IsAsymptoticallyTight`, `corollary_corthm3_capacity`,
   `corollary_corthm3_singleton`): upper semicontinuous `limsup` bounds against the Choquet
   capacity functional for asymptotically tight approximate or exact measurable selections, and
   recovery of classical weak convergence in `E` and almost-sure singleton equality when the limit
   random closed set is almost surely contained in a single random point.

## Main declarations

- `Papers.«arxiv-2403.18798».IsRandomClosedSet`, `isRandomClosedSet_def`, `isRandomClosedSet_id`
- `Papers.«arxiv-2403.18798».rcsLaw`, `rcsLaw_def`, `rcsLaw_apply`
- `Papers.«arxiv-2403.18798».rvLaw`, `rvLaw_def`, `rvLaw_apply`
- `Papers.«arxiv-2403.18798».canonical_rcs_exists`
- `Papers.«arxiv-2403.18798».TendstoInDistUpperFell`, `tendstoInDistUpperFell_def`
- `Papers.«arxiv-2403.18798».TendstoInDistFell`, `tendstoInDistFell_def`
- `Papers.«arxiv-2403.18798».theorem_thm1rcs`
- `Papers.«arxiv-2403.18798».lemma_sup_top`, `Papers.«arxiv-2403.18798».lemma_sup_mono`
- `Papers.«arxiv-2403.18798».lemma_sub`
- `Papers.«arxiv-2403.18798».capacityFunctional`, `capacityFunctional_def`
- `Papers.«arxiv-2403.18798».TendstoInDistToRCS`, `tendstoInDistToRCS_def`
- `Papers.«arxiv-2403.18798».theorem_thm3_capacity`,
  `Papers.«arxiv-2403.18798».theorem_thm3_singleton`
- `Papers.«arxiv-2403.18798».remark_thm3_eq_singleton`
- `Papers.«arxiv-2403.18798».IsMeasurableSelection`, `isMeasurableSelection_def`
- `Papers.«arxiv-2403.18798».IsAsymptoticallyTight`, `isAsymptoticallyTight_def`
- `Papers.«arxiv-2403.18798».corollary_corthm3_capacity`,
  `Papers.«arxiv-2403.18798».corollary_corthm3_singleton`

## Source correspondence

- Section 3 (`B_F`-measurability, canonical construction, distributional convergence):
  `IsRandomClosedSet`, `rcsLaw`, `canonical_rcs_exists`, `TendstoInDistUpperFell`,
  `TendstoInDistFell`.
- Section 3 (`Theorem 3` / `\label{thm1rcs}`, `eq. (17)`): `theorem_thm1rcs`.
- Section 3 (`Lemma 2` / `\label{sup}`): `lemma_sup_top`, `lemma_sup_mono`.
- Section 3 (`Lemma 3` / `\label{sub}`, `eq. (18)`): `lemma_sub`.
- Section 3 (`Theorem 4` / `\label{thm3}`, `eqs. (19)–(20)`): `capacityFunctional`,
  `TendstoInDistToRCS`, `theorem_thm3_capacity`, `theorem_thm3_singleton`.
- Section 3 (`Remark 1`): `remark_thm3_eq_singleton`.
- Section 3 (measurable selections, asymptotic tightness, `Corollary 4` / `\label{corthm3}`):
  `IsMeasurableSelection`, `IsAsymptoticallyTight`, `corollary_corthm3_capacity`,
  `corollary_corthm3_singleton`.

## Formalization notes

Remark 3's assertion that `T_C(B)` is well-defined on arbitrary Borel sets `B` via `H(B) ∈ B_F`
is addressed separately in `ErrataCounterexamples.lean`.
-/

namespace Papers.arxiv_2403_18798

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Random closed sets and induced Borel probability distributions -/

section RandomClosedSetDefs

/-- A map `C : Ω → ChabautyCloseds E` is a **random closed set** in `E` if it is measurable with
respect to the Borel `σ`-algebra of the Chabauty–Fell topology on `ChabautyCloseds E`. -/
def IsRandomClosedSet {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (C : Ω → TopologicalSpace.ChabautyCloseds E) : Prop :=
  @Measurable Ω (TopologicalSpace.ChabautyCloseds E) _
    (@borel (TopologicalSpace.ChabautyCloseds E)
      TopologicalSpace.ChabautyCloseds.instTopologicalSpace) C

/-- Definitional unfolding of `IsRandomClosedSet`. -/
theorem isRandomClosedSet_def {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (C : Ω → TopologicalSpace.ChabautyCloseds E) :
    IsRandomClosedSet C =
      @Measurable Ω (TopologicalSpace.ChabautyCloseds E) _
        (@borel (TopologicalSpace.ChabautyCloseds E)
          TopologicalSpace.ChabautyCloseds.instTopologicalSpace) C := by
  unfold IsRandomClosedSet
  rfl

/-- The identity map on `ChabautyCloseds E` is a random closed set with respect to its Borel
`σ`-algebra. -/
theorem isRandomClosedSet_id {E : Type*} [TopologicalSpace E] :
    @IsRandomClosedSet (TopologicalSpace.ChabautyCloseds E) E
      (@borel (TopologicalSpace.ChabautyCloseds E)
        TopologicalSpace.ChabautyCloseds.instTopologicalSpace) _ id := by
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  rw [isRandomClosedSet_def]
  exact measurable_id

/-- Induced Borel probability distribution `ℙ ∘ C⁻¹` of a random closed set `C`. -/
noncomputable def rcsLaw {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {C : Ω → TopologicalSpace.ChabautyCloseds E} (hC : IsRandomClosedSet C) :
    @MeasureTheory.ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _) :=
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  ⟨ℙ.map C, (MeasureTheory.Measure.isProbabilityMeasure_map_iff hC.aemeasurable).mpr inferInstance⟩

/-- Definitional unfolding of `rcsLaw`. -/
theorem rcsLaw_def {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {C : Ω → TopologicalSpace.ChabautyCloseds E} (hC : IsRandomClosedSet C) :
    rcsLaw ℙ hC =
      let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
      ⟨ℙ.map C, (MeasureTheory.Measure.isProbabilityMeasure_map_iff
        ((isRandomClosedSet_def C).mp hC).aemeasurable).mpr inferInstance⟩ := by
  unfold rcsLaw
  rfl

/-- Real-valued evaluation of `rcsLaw ℙ hC` at a Borel measurable set `S`. -/
@[simp, grind =]
theorem rcsLaw_apply {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {C : Ω → TopologicalSpace.ChabautyCloseds E} (hC : IsRandomClosedSet C)
    {S : Set (TopologicalSpace.ChabautyCloseds E)} (hS : MeasurableSet[borel _] S) :
    (rcsLaw ℙ hC S : ℝ) = (ℙ (C ⁻¹' S)).toReal := by
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  change ((ℙ.map C) S).toNNReal.toReal = (ℙ (C ⁻¹' S)).toReal
  rw [MeasureTheory.Measure.map_apply hC hS]
  rfl

/-- Induced Borel probability distribution `ℙ ∘ ξ⁻¹` of a Borel measurable random element
`ξ : Ω → E`. -/
noncomputable def rvLaw {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {ξ : Ω → E} (hξ : @Measurable Ω E _ (borel E) ξ) :
    @MeasureTheory.ProbabilityMeasure E (borel E) :=
  let _ : MeasurableSpace E := borel E
  ⟨ℙ.map ξ, (MeasureTheory.Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr inferInstance⟩

/-- Definitional unfolding of `rvLaw`. -/
theorem rvLaw_def {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {ξ : Ω → E} (hξ : @Measurable Ω E _ (borel E) ξ) :
    rvLaw ℙ hξ =
      let _ : MeasurableSpace E := borel E
      ⟨ℙ.map ξ, (MeasureTheory.Measure.isProbabilityMeasure_map_iff
        hξ.aemeasurable).mpr inferInstance⟩ := by
  unfold rvLaw
  rfl

/-- Real-valued evaluation of `rvLaw ℙ hξ` at a Borel measurable set `B`. -/
@[simp, grind =]
theorem rvLaw_apply {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {ξ : Ω → E} (hξ : @Measurable Ω E _ (borel E) ξ)
    {B : Set E} (hB : MeasurableSet[borel E] B) :
    (rvLaw ℙ hξ B : ℝ) = (ℙ (ξ ⁻¹' B)).toReal := by
  let _ : MeasurableSpace E := borel E
  change ((ℙ.map ξ) B).toNNReal.toReal = (ℙ (ξ ⁻¹' B)).toReal
  rw [MeasureTheory.Measure.map_apply hξ hB]
  rfl

/-- **Canonical random closed set construction**: every Borel probability measure `P` on
`ChabautyCloseds E` is the distribution of the identity map on `ChabautyCloseds E` endowed with
`borel _` and `P`. -/
theorem canonical_rcs_exists {E : Type*} [TopologicalSpace E]
    (P : @MeasureTheory.ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)) :
    @IsRandomClosedSet (TopologicalSpace.ChabautyCloseds E) E
      (@borel (TopologicalSpace.ChabautyCloseds E)
        TopologicalSpace.ChabautyCloseds.instTopologicalSpace) _ id ∧
      @rcsLaw (TopologicalSpace.ChabautyCloseds E) E
        (@borel (TopologicalSpace.ChabautyCloseds E)
          TopologicalSpace.ChabautyCloseds.instTopologicalSpace) _
        (P : @MeasureTheory.Measure (TopologicalSpace.ChabautyCloseds E) (borel _))
        P.prop id isRandomClosedSet_id = P := by
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  refine ⟨isRandomClosedSet_id, Subtype.ext ?_⟩
  change (P : Measure (TopologicalSpace.ChabautyCloseds E)).map id =
    (P : Measure (TopologicalSpace.ChabautyCloseds E))
  exact MeasureTheory.Measure.map_id

end RandomClosedSetDefs

/-! ### Distributional convergence of random closed sets -/

section DistributionalConvergence

/-- Distributional convergence `C_α →^D C` of random closed sets in `(ChabautyCloseds E,
upperFellTopology E)`, defined as weak convergence of their induced laws in
`upperFellTopology E`. -/
def TendstoInDistUpperFell {E ι : Type*} {Ωs : ι → Type*} {Ω : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    [∀ α, MeasurableSpace (Ωs α)] [MeasurableSpace Ω]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α)) [∀ α, MeasureTheory.IsProbabilityMeasure (ℙs α)]
    (Cs : ∀ α, Ωs α → TopologicalSpace.ChabautyCloseds E) (hCs : ∀ α, IsRandomClosedSet (Cs α))
    (l : Filter ι)
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (C : Ω → TopologicalSpace.ChabautyCloseds E) (hC : IsRandomClosedSet C) : Prop :=
  TendstoWeaklyUpperFell (fun α ↦ rcsLaw (ℙs α) (hCs α)) l (rcsLaw ℙ hC)

/-- Definitional unfolding of `TendstoInDistUpperFell`. -/
theorem tendstoInDistUpperFell_def {E ι : Type*} {Ωs : ι → Type*} {Ω : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    [∀ α, MeasurableSpace (Ωs α)] [MeasurableSpace Ω]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α)) [∀ α, MeasureTheory.IsProbabilityMeasure (ℙs α)]
    (Cs : ∀ α, Ωs α → TopologicalSpace.ChabautyCloseds E) (hCs : ∀ α, IsRandomClosedSet (Cs α))
    (l : Filter ι)
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (C : Ω → TopologicalSpace.ChabautyCloseds E) (hC : IsRandomClosedSet C) :
    TendstoInDistUpperFell ℙs Cs hCs l ℙ C hC =
      TendstoWeaklyUpperFell (fun α ↦ rcsLaw (ℙs α) (hCs α)) l (rcsLaw ℙ hC) := by
  unfold TendstoInDistUpperFell
  rfl

/-- Distributional convergence `C_α →^D C` of random closed sets in the Chabauty–Fell topology on
`ChabautyCloseds E`, defined as weak convergence of their induced laws. -/
def TendstoInDistFell {E ι : Type*} {Ωs : ι → Type*} {Ω : Type*}
    [TopologicalSpace E]
    [∀ α, MeasurableSpace (Ωs α)] [MeasurableSpace Ω]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α)) [∀ α, MeasureTheory.IsProbabilityMeasure (ℙs α)]
    (Cs : ∀ α, Ωs α → TopologicalSpace.ChabautyCloseds E) (hCs : ∀ α, IsRandomClosedSet (Cs α))
    (l : Filter ι)
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (C : Ω → TopologicalSpace.ChabautyCloseds E) (hC : IsRandomClosedSet C) : Prop :=
  TendstoWeakly (fun α ↦ rcsLaw (ℙs α) (hCs α)) l (rcsLaw ℙ hC)

/-- Definitional unfolding of `TendstoInDistFell`. -/
theorem tendstoInDistFell_def {E ι : Type*} {Ωs : ι → Type*} {Ω : Type*}
    [TopologicalSpace E]
    [∀ α, MeasurableSpace (Ωs α)] [MeasurableSpace Ω]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α)) [∀ α, MeasureTheory.IsProbabilityMeasure (ℙs α)]
    (Cs : ∀ α, Ωs α → TopologicalSpace.ChabautyCloseds E) (hCs : ∀ α, IsRandomClosedSet (Cs α))
    (l : Filter ι)
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (C : Ω → TopologicalSpace.ChabautyCloseds E) (hC : IsRandomClosedSet C) :
    TendstoInDistFell ℙs Cs hCs l ℙ C hC =
      TendstoWeakly (fun α ↦ rcsLaw (ℙs α) (hCs α)) l (rcsLaw ℙ hC) := by
  unfold TendstoInDistFell
  rfl

private lemma measurableSet_iInter_chabautyHit {E : Type*} [TopologicalSpace E]
    {m : ℕ} {K : Fin m → Set E} (hK : ∀ i, IsCompact (K i)) :
    MeasurableSet[borel _] (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) := by
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  have _ : OpensMeasurableSpace (TopologicalSpace.ChabautyCloseds E) := ⟨fun _ h ↦ h⟩
  exact (isClosed_iInter fun i ↦
    TopologicalSpace.ChabautyCloseds.isClosed_chabautyHit (hK i)).measurableSet

private lemma rcsLaw_iInter_chabautyHit {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {C : Ω → TopologicalSpace.ChabautyCloseds E} (hC : IsRandomClosedSet C)
    {m : ℕ} {K : Fin m → Set E} (hK : ∀ i, IsCompact (K i)) :
    (rcsLaw ℙ hC (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ) =
      (ℙ {ω | ∀ i, ((C ω : Set E) ∩ K i).Nonempty}).toReal := by
  rw [rcsLaw_apply ℙ hC (measurableSet_iInter_chabautyHit hK)]
  congr 2
  ext ω
  simp [TopologicalSpace.ChabautyCloseds.mem_chabautyHit]

private lemma rcsLaw_frontier_chabautyHit_eq_zero_iff {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {C : Ω → TopologicalSpace.ChabautyCloseds E} (hC : IsRandomClosedSet C) (K : Set E) :
    rcsLaw ℙ hC (frontier (TopologicalSpace.ChabautyCloseds.chabautyHit K)) = 0 ↔
      ℙ {ω | C ω ∈ frontier (TopologicalSpace.ChabautyCloseds.chabautyHit K)} = 0 := by
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  have _ : OpensMeasurableSpace (TopologicalSpace.ChabautyCloseds E) := ⟨fun _ h ↦ h⟩
  have hmeas : MeasurableSet (frontier (TopologicalSpace.ChabautyCloseds.chabautyHit K)) :=
    isClosed_frontier.measurableSet
  rw [← NNReal.coe_eq_zero, rcsLaw_apply ℙ hC hmeas]
  change (ℙ (C ⁻¹' frontier (TopologicalSpace.ChabautyCloseds.chabautyHit K))).toReal = 0 ↔ _
  rw [ENNReal.toReal_eq_zero_iff]
  simp only [measure_ne_top, or_false]
  exact Iff.rfl

/-- **Finite compact-hit and continuity-set characterization of distributional convergence**:
for random closed sets `C_α` and `C` in a locally compact, second-countable Hausdorff space `E`,
the following are equivalent:
- `(i)` `C_α →^D C` in `upperFellTopology E`;
- `(ii)` `limsup_α ℙ_α(∀ i, (C_α ∩ K_i).Nonempty) ≤ ℙ(∀ i, (C ∩ K_i).Nonempty)` for every finite
  collection of non-empty compact sets `K_i ⊆ E`;
- `(iii)` the same inequality restricted to collections with `ℙ(C ∈ ∂_F H(K_i)) = 0` for all `i`. -/
theorem theorem_thm1rcs {E ι : Type*} {Ωs : ι → Type*} {Ω : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    [∀ α, MeasurableSpace (Ωs α)] [MeasurableSpace Ω]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α)) [∀ α, MeasureTheory.IsProbabilityMeasure (ℙs α)]
    (Cs : ∀ α, Ωs α → TopologicalSpace.ChabautyCloseds E) (hCs : ∀ α, IsRandomClosedSet (Cs α))
    (l : Filter ι) [l.NeBot]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (C : Ω → TopologicalSpace.ChabautyCloseds E) (hC : IsRandomClosedSet C) :
    (TendstoInDistUpperFell ℙs Cs hCs l ℙ C hC ↔
      ∀ (m : ℕ) (K : Fin m → Set E), (∀ i, IsCompact (K i)) → (∀ i, (K i).Nonempty) →
        Filter.limsup
          (fun α ↦ (ℙs α {ω | ∀ i, ((Cs α ω : Set E) ∩ K i).Nonempty}).toReal) l ≤
          (ℙ {ω | ∀ i, ((C ω : Set E) ∩ K i).Nonempty}).toReal) ∧
    ((∀ (m : ℕ) (K : Fin m → Set E), (∀ i, IsCompact (K i)) → (∀ i, (K i).Nonempty) →
        Filter.limsup
          (fun α ↦ (ℙs α {ω | ∀ i, ((Cs α ω : Set E) ∩ K i).Nonempty}).toReal) l ≤
          (ℙ {ω | ∀ i, ((C ω : Set E) ∩ K i).Nonempty}).toReal) ↔
      ∀ (m : ℕ) (K : Fin m → Set E), (∀ i, IsCompact (K i)) → (∀ i, (K i).Nonempty) →
        (∀ i, ℙ {ω | C ω ∈ frontier (TopologicalSpace.ChabautyCloseds.chabautyHit (K i))} = 0) →
        Filter.limsup
          (fun α ↦ (ℙs α {ω | ∀ i, ((Cs α ω : Set E) ∩ K i).Nonempty}).toReal) l ≤
          (ℙ {ω | ∀ i, ((C ω : Set E) ∩ K i).Nonempty}).toReal) := by
  obtain ⟨h12, h23⟩ := theorem_thm1 (fun α ↦ rcsLaw (ℙs α) (hCs α)) l (rcsLaw ℙ hC)
  rw [tendstoInDistUpperFell_def]
  refine ⟨?_, ?_⟩
  · refine ⟨fun h m K hK hKne ↦ ?_, fun h ↦ h12.mpr fun m K hK hKne ↦ ?_⟩
    · have h' := h12.mp h m K hK hKne
      simpa only [rcsLaw_iInter_chabautyHit _ _ hK] using h'
    · have h' := h m K hK hKne
      simpa only [rcsLaw_iInter_chabautyHit _ _ hK] using h'
  · refine ⟨fun h m K hK hKne hfr ↦ ?_, fun h m K hK hKne ↦ ?_⟩
    · have hfr' : ∀ i,
          rcsLaw ℙ hC (frontier (TopologicalSpace.ChabautyCloseds.chabautyHit (K i))) = 0 :=
        fun i ↦ (rcsLaw_frontier_chabautyHit_eq_zero_iff ℙ hC (K i)).mpr (hfr i)
      have h' := h23.mp (fun m' K' hK' hKne' ↦ by
        simpa only [rcsLaw_iInter_chabautyHit _ _ hK'] using h m' K' hK' hKne') m K hK hKne hfr'
      simpa only [rcsLaw_iInter_chabautyHit _ _ hK] using h'
    · have h' := h23.mpr (fun m' K' hK' hKne' hfr' ↦ by
        have hfr'' : ∀ i,
            ℙ {ω | C ω ∈ frontier (TopologicalSpace.ChabautyCloseds.chabautyHit (K' i))} = 0 :=
          fun i ↦ (rcsLaw_frontier_chabautyHit_eq_zero_iff ℙ hC (K' i)).mp (hfr' i)
        simpa only [rcsLaw_iInter_chabautyHit _ _ hK'] using h m' K' hK' hKne' hfr'') m K hK hKne
      simpa only [rcsLaw_iInter_chabautyHit _ _ hK] using h'

end DistributionalConvergence

/-! ### Monotonicity under almost-sure inclusion -/

section Monotonicity

/-- **Convergence to the full space**: every nontrivial filter of random closed sets converges in
distribution in `upperFellTopology E` to the constant random closed set `⊤` (`E`). -/
theorem lemma_sup_top {E ι : Type*} {Ωs : ι → Type*} {Ω : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    [∀ α, MeasurableSpace (Ωs α)] [MeasurableSpace Ω]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α)) [∀ α, MeasureTheory.IsProbabilityMeasure (ℙs α)]
    (Cs : ∀ α, Ωs α → TopologicalSpace.ChabautyCloseds E) (hCs : ∀ α, IsRandomClosedSet (Cs α))
    (l : Filter ι) [l.NeBot]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ] :
    TendstoInDistUpperFell ℙs Cs hCs l ℙ
      (fun _ : Ω ↦ (⊤ : TopologicalSpace.ChabautyCloseds E))
      ((isRandomClosedSet_def _).mpr
        (measurable_const (a := (⊤ : TopologicalSpace.ChabautyCloseds E)))) := by
  rw [tendstoInDistUpperFell_def]
  have htop :
      rcsLaw ℙ
          ((isRandomClosedSet_def _).mpr
            (measurable_const (a := (⊤ : TopologicalSpace.ChabautyCloseds E)))) =
        diracProbabilityMeasure (⊤ : TopologicalSpace.ChabautyCloseds E) := by
    let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
    rw [diracProbabilityMeasure_def]
    refine Subtype.ext ?_
    change ℙ.map (fun _ : Ω ↦ (⊤ : TopologicalSpace.ChabautyCloseds E)) =
      MeasureTheory.Measure.dirac (⊤ : TopologicalSpace.ChabautyCloseds E)
    rw [MeasureTheory.Measure.map_const, measure_univ, one_smul]
  rw [htop]
  exact lemma_allconverge_top (fun α ↦ rcsLaw (ℙs α) (hCs α)) l

/-- **Preservation under almost-sure supersets in the limit**: if `C_α →^D C` in
`upperFellTopology E` and `C ⊆ D` `ℙ`-almost surely, then `C_α →^D D` in `upperFellTopology E`. -/
theorem lemma_sup_mono {E ι : Type*} {Ωs : ι → Type*} {Ω : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    [∀ α, MeasurableSpace (Ωs α)] [MeasurableSpace Ω]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α)) [∀ α, MeasureTheory.IsProbabilityMeasure (ℙs α)]
    (Cs : ∀ α, Ωs α → TopologicalSpace.ChabautyCloseds E) (hCs : ∀ α, IsRandomClosedSet (Cs α))
    (l : Filter ι) [l.NeBot]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {C D : Ω → TopologicalSpace.ChabautyCloseds E}
    (hC : IsRandomClosedSet C) (hD : IsRandomClosedSet D)
    (hconv : TendstoInDistUpperFell ℙs Cs hCs l ℙ C hC)
    (hsub : ∀ᵐ ω ∂ℙ, (C ω : Set E) ⊆ (D ω : Set E)) :
    TendstoInDistUpperFell ℙs Cs hCs l ℙ D hD := by
  rw [tendstoInDistUpperFell_def] at hconv ⊢
  refine lemma_allconverge_dominates (fun α ↦ rcsLaw (ℙs α) (hCs α)) l hconv ?_
  rw [dominates_def]
  intro m K hK _
  rw [rcsLaw_iInter_chabautyHit ℙ hC hK, rcsLaw_iInter_chabautyHit ℙ hD hK]
  refine ENNReal.toReal_mono (measure_ne_top ℙ _) (MeasureTheory.measure_mono_ae ?_)
  filter_upwards [hsub] with ω hωCD hωC i
  obtain ⟨y, hyC, hyK⟩ := hωC i
  exact ⟨y, hωCD hyC, hyK⟩

private lemma not_subset_iff_exists_mem_basis {E : Type*} [TopologicalSpace E]
    {ℬ : Set (Set E)} (hℬ : TopologicalSpace.IsTopologicalBasis ℬ)
    (D C : TopologicalSpace.ChabautyCloseds E) :
    ¬ ((D : Set E) ⊆ (C : Set E)) ↔
      ∃ U ∈ ℬ, ((D : Set E) ∩ U).Nonempty ∧ Disjoint (C : Set E) U := by
  refine ⟨fun hnsub ↦ ?_, fun ⟨U, _, ⟨x, hxD, hxU⟩, hdisj⟩ hsub ↦
    Set.disjoint_left.mp hdisj (hsub hxD) hxU⟩
  obtain ⟨x, hxD, hxC⟩ := Set.not_subset.mp hnsub
  obtain ⟨U, hUB, hxU, hUCc⟩ :=
    hℬ.mem_nhds_iff.mp (C.isClosed.isOpen_compl.mem_nhds hxC)
  exact ⟨U, hUB, ⟨x, hxD, hxU⟩, Set.disjoint_left.mpr fun _ hyC hyU ↦ hUCc hyU hyC⟩

private lemma measurableSet_setOf_not_subset {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [SecondCountableTopology E]
    {D C : Ω → TopologicalSpace.ChabautyCloseds E}
    (hD : IsRandomClosedSet D) (hC : IsRandomClosedSet C) :
    MeasurableSet {ω | ¬ ((D ω : Set E) ⊆ (C ω : Set E))} := by
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  have _ : OpensMeasurableSpace (TopologicalSpace.ChabautyCloseds E) := ⟨fun _ h ↦ h⟩
  obtain ⟨ℬ, hℬ_count, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis E
  have heq : {ω | ¬ ((D ω : Set E) ⊆ (C ω : Set E))} =
      ⋃ U ∈ ℬ, ((D ⁻¹' TopologicalSpace.ChabautyCloseds.chabautyHit U) ∩
        (C ⁻¹' TopologicalSpace.ChabautyCloseds.chabautyMiss U)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_subset_iff_exists_mem_basis hℬ_basis, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_preimage, TopologicalSpace.ChabautyCloseds.mem_chabautyHit,
      TopologicalSpace.ChabautyCloseds.mem_chabautyMiss, exists_prop]
  rw [heq]
  refine MeasurableSet.biUnion hℬ_count fun U hU ↦ ?_
  have hU_open : IsOpen U := hℬ_basis.isOpen hU
  have hhit_meas : MeasurableSet (TopologicalSpace.ChabautyCloseds.chabautyHit U) :=
    (TopologicalSpace.ChabautyCloseds.isOpen_chabautyHit hU_open).measurableSet
  have hmiss_meas : MeasurableSet (TopologicalSpace.ChabautyCloseds.chabautyMiss U) := by
    rw [← TopologicalSpace.ChabautyCloseds.compl_chabautyHit]
    exact hhit_meas.compl
  exact (hD hhit_meas).inter (hC hmiss_meas)

private lemma real_isBoundedUnder_ge_of_nonneg {ι : Type*} (l : Filter ι)
    {f : ι → ℝ} (hf : ∀ α, 0 ≤ f α) :
    l.IsBoundedUnder (· ≥ ·) f :=
  ⟨(0 : ℝ), Filter.Eventually.of_forall (f := l) hf⟩

private lemma real_isBoundedUnder_le_of_le_one {ι : Type*} (l : Filter ι)
    {f : ι → ℝ} (hf : ∀ α, f α ≤ 1) :
    l.IsBoundedUnder (· ≤ ·) f :=
  ⟨(1 : ℝ), Filter.Eventually.of_forall (f := l) hf⟩

private lemma real_isCoboundedUnder_le_of_nonneg {ι : Type*} (l : Filter ι) [l.NeBot]
    {f : ι → ℝ} (hf : ∀ α, 0 ≤ f α) :
    l.IsCoboundedUnder (· ≤ ·) f :=
  (real_isBoundedUnder_ge_of_nonneg l hf).isCoboundedUnder_le

private lemma real_add_isBoundedUnder_le_of_le_one {ι : Type*} (l : Filter ι)
    {f g : ι → ℝ} (hf : ∀ α, f α ≤ 1) (hg : ∀ α, g α ≤ 1) :
    l.IsBoundedUnder (· ≤ ·) (fun α ↦ f α + g α) :=
  ⟨(2 : ℝ), Filter.Eventually.of_forall (f := l) fun α ↦
    (add_le_add (hf α) (hg α)).trans (by norm_num)⟩

private lemma prob_toReal_le_one {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ] (S : Set Ω) :
    (ℙ S).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private lemma prob_toReal_mono_union {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {A B E : Set Ω} (hsub : A ⊆ B ∪ E) :
    (ℙ A).toReal ≤ (ℙ B).toReal + (ℙ E).toReal := by
  have h1 : ℙ A ≤ ℙ B + ℙ E :=
    (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le B E)
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top ℙ B, measure_ne_top ℙ E⟩) h1
  rwa [ENNReal.toReal_add (measure_ne_top ℙ B) (measure_ne_top ℙ E)] at h2

/-- **Preservation under asymptotically almost-sure subsets**: if
`limsup_α ℙ_α(¬ (D_α ⊆ C_α)) = 0` and `C_α →^D C` in `upperFellTopology E`, then `D_α →^D C` in
`upperFellTopology E`. -/
theorem lemma_sub {E ι : Type*} {Ωs : ι → Type*} {Ω : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    [∀ α, MeasurableSpace (Ωs α)] [MeasurableSpace Ω]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α)) [∀ α, MeasureTheory.IsProbabilityMeasure (ℙs α)]
    (Cs Ds : ∀ α, Ωs α → TopologicalSpace.ChabautyCloseds E)
    (hCs : ∀ α, IsRandomClosedSet (Cs α)) (hDs : ∀ α, IsRandomClosedSet (Ds α))
    (l : Filter ι) [l.NeBot]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (C : Ω → TopologicalSpace.ChabautyCloseds E) (hC : IsRandomClosedSet C)
    (hsub_lim :
      Filter.limsup (fun α ↦ (ℙs α {ω | ¬ ((Ds α ω : Set E) ⊆ (Cs α ω : Set E))}).toReal) l = 0)
    (hconv : TendstoInDistUpperFell ℙs Cs hCs l ℙ C hC) :
    TendstoInDistUpperFell ℙs Ds hDs l ℙ C hC := by
  have _ : ∀ α, MeasurableSet {ω | ¬ ((Ds α ω : Set E) ⊆ (Cs α ω : Set E))} := fun α ↦
    measurableSet_setOf_not_subset (hDs α) (hCs α)
  refine ((theorem_thm1rcs ℙs Ds hDs l ℙ C hC).1).mpr fun m K hK hKne ↦ ?_
  let fA : ι → ℝ := fun α ↦ (ℙs α {ω | ∀ i, ((Ds α ω : Set E) ∩ K i).Nonempty}).toReal
  let fB : ι → ℝ := fun α ↦ (ℙs α {ω | ∀ i, ((Cs α ω : Set E) ∩ K i).Nonempty}).toReal
  let fN : ι → ℝ := fun α ↦ (ℙs α {ω | ¬ ((Ds α ω : Set E) ⊆ (Cs α ω : Set E))}).toReal
  have hpt : ∀ α, fA α ≤ fB α + fN α := fun α ↦ by
    refine prob_toReal_mono_union (ℙs α) fun ω hωA ↦ ?_
    by_cases hωN : ¬ ((Ds α ω : Set E) ⊆ (Cs α ω : Set E))
    · exact Or.inr hωN
    · left
      intro i
      obtain ⟨y, hyD, hyK⟩ := hωA i
      exact ⟨y, not_not.mp hωN hyD, hyK⟩
  have hsum : Filter.limsup fA l ≤ Filter.limsup fB l + Filter.limsup fN l := by
    refine (Filter.limsup_le_limsup (Filter.Eventually.of_forall hpt)
      (real_isCoboundedUnder_le_of_nonneg l fun _ ↦ ENNReal.toReal_nonneg)
      (real_add_isBoundedUnder_le_of_le_one l
        (fun α ↦ prob_toReal_le_one (ℙs α) _)
        (fun α ↦ prob_toReal_le_one (ℙs α) _))).trans ?_
    exact limsup_add_le
      (real_isBoundedUnder_ge_of_nonneg l fun _ ↦ ENNReal.toReal_nonneg)
      (real_isBoundedUnder_le_of_le_one l fun α ↦ prob_toReal_le_one (ℙs α) _)
      (real_isCoboundedUnder_le_of_nonneg l fun _ ↦ ENNReal.toReal_nonneg)
      (real_isBoundedUnder_le_of_le_one l fun α ↦ prob_toReal_le_one (ℙs α) _)
  have hC_bound := ((theorem_thm1rcs ℙs Cs hCs l ℙ C hC).1).mp hconv m K hK hKne
  change Filter.limsup fA l ≤ _
  rw [show Filter.limsup fN l = 0 from hsub_lim, add_zero] at hsum
  exact hsum.trans hC_bound

end Monotonicity

/-! ### Capacity functionals and convergence of measurable selections -/

section CapacityAndSelections

/-- **Capacity functional** `T_C(B) := ℙ(C ∩ B ≠ ∅)` of a random closed set `C` in `E`. -/
noncomputable def capacityFunctional {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (ℙ : MeasureTheory.Measure Ω)
    (C : Ω → TopologicalSpace.ChabautyCloseds E) (B : Set E) : ℝ :=
  (ℙ {ω | ((C ω : Set E) ∩ B).Nonempty}).toReal

/-- Definitional unfolding of `capacityFunctional`. -/
theorem capacityFunctional_def {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (ℙ : MeasureTheory.Measure Ω)
    (C : Ω → TopologicalSpace.ChabautyCloseds E) (B : Set E) :
    capacityFunctional ℙ C B = (ℙ {ω | ((C ω : Set E) ∩ B).Nonempty}).toReal := by
  unfold capacityFunctional
  rfl

/-- **Distributional convergence of random elements to a random closed set**:
`limsup_α ℙ_α(ξ_α ∈ F) ≤ T_C(F)` for every closed set `F ⊆ E`. -/
def TendstoInDistToRCS {E ι : Type*} {Ωs : ι → Type*} {Ω : Type*}
    [TopologicalSpace E]
    [∀ α, MeasurableSpace (Ωs α)] [MeasurableSpace Ω]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α))
    (ξs : ∀ α, Ωs α → E)
    (l : Filter ι)
    (ℙ : MeasureTheory.Measure Ω)
    (C : Ω → TopologicalSpace.ChabautyCloseds E) : Prop :=
  ∀ F : Set E, IsClosed F →
    Filter.limsup (fun α ↦ (ℙs α {ω | ξs α ω ∈ F}).toReal) l ≤ capacityFunctional ℙ C F

/-- Definitional unfolding of `TendstoInDistToRCS`. -/
theorem tendstoInDistToRCS_def {E ι : Type*} {Ωs : ι → Type*} {Ω : Type*}
    [TopologicalSpace E]
    [∀ α, MeasurableSpace (Ωs α)] [MeasurableSpace Ω]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α))
    (ξs : ∀ α, Ωs α → E)
    (l : Filter ι)
    (ℙ : MeasureTheory.Measure Ω)
    (C : Ω → TopologicalSpace.ChabautyCloseds E) :
    TendstoInDistToRCS ℙs ξs l ℙ C =
      ∀ F : Set E, IsClosed F →
        Filter.limsup (fun α ↦ (ℙs α {ω | ξs α ω ∈ F}).toReal) l ≤ capacityFunctional ℙ C F := by
  unfold TendstoInDistToRCS
  rfl

private lemma continuous_singleton {E : Type*} [TopologicalSpace E] [T2Space E] :
    Continuous (TopologicalSpace.ChabautyCloseds.singleton :
      E → TopologicalSpace.ChabautyCloseds E) := by
  have htop :
      TopologicalSpace.ChabautyCloseds.instTopologicalSpace =
        TopologicalSpace.generateFrom (TopologicalSpace.ChabautyCloseds.chabautySubbasis E) :=
    TopologicalSpace.ChabautyCloseds.topologicalSpace_eq_generateFrom
  rw [htop, continuous_generateFrom_iff]
  rintro S (⟨K, hK, rfl⟩ | ⟨U, hU, rfl⟩)
  · have hpre :
        (TopologicalSpace.ChabautyCloseds.singleton : E → TopologicalSpace.ChabautyCloseds E) ⁻¹'
          TopologicalSpace.ChabautyCloseds.chabautyMiss K = Kᶜ := by
      ext y
      simp [TopologicalSpace.ChabautyCloseds.mem_chabautyMiss,
        TopologicalSpace.ChabautyCloseds.coe_singleton]
    rw [hpre]
    exact hK.isClosed.isOpen_compl
  · have hpre :
        (TopologicalSpace.ChabautyCloseds.singleton : E → TopologicalSpace.ChabautyCloseds E) ⁻¹'
          TopologicalSpace.ChabautyCloseds.chabautyHit U = U := by
      ext y
      simp [TopologicalSpace.ChabautyCloseds.mem_chabautyHit,
        TopologicalSpace.ChabautyCloseds.coe_singleton]
    rw [hpre]
    exact hU

private lemma isRandomClosedSet_singleton {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [T2Space E]
    {ξ : Ω → E} (hξ : @Measurable Ω E _ (borel E) ξ) :
    IsRandomClosedSet (fun ω ↦ TopologicalSpace.ChabautyCloseds.singleton (ξ ω)) := by
  rw [isRandomClosedSet_def]
  exact continuous_singleton.borel_measurable.comp hξ

private lemma measurableSet_chabautyHit_of_isClosed {E : Type*} [TopologicalSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    {F : Set E} (hF : IsClosed F) :
    MeasurableSet[borel _] (TopologicalSpace.ChabautyCloseds.chabautyHit F) := by
  rw [← TopologicalSpace.ChabautyCloseds.compl_chabautyMiss,
    TopologicalSpace.ChabautyCloseds.borel_fell_eq_generateFrom_upperVietorisSubbasis E]
  exact MeasurableSet.compl (MeasurableSpace.measurableSet_generateFrom
    ((TopologicalSpace.ChabautyCloseds.mem_upperVietorisSubbasis).mpr ⟨F, hF, rfl⟩))

/-- **Capacity limit theorem for approximate measurable selections**: if `C_α →^D C` in
`upperFellTopology E`, `limsup_α ℙ_α(ξ_α ∉ C_α) = 0`, and `(ξ_α)` is asymptotically tight, then
`ξ_α →^D C`, i.e., `limsup_α ℙ_α(ξ_α ∈ F) ≤ T_C(F)` for every closed set `F ⊆ E`. -/
theorem theorem_thm3_capacity {E ι : Type*} {Ωs : ι → Type*} {Ω : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    [∀ α, MeasurableSpace (Ωs α)] [MeasurableSpace Ω]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α)) [∀ α, MeasureTheory.IsProbabilityMeasure (ℙs α)]
    (Cs : ∀ α, Ωs α → TopologicalSpace.ChabautyCloseds E) (hCs : ∀ α, IsRandomClosedSet (Cs α))
    (ξs : ∀ α, Ωs α → E) (hξs : ∀ α, @Measurable (Ωs α) E _ (borel E) (ξs α))
    (l : Filter ι) [l.NeBot]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (C : Ω → TopologicalSpace.ChabautyCloseds E) (hC : IsRandomClosedSet C)
    (hconv : TendstoInDistUpperFell ℙs Cs hCs l ℙ C hC)
    (happrox : Filter.limsup (fun α ↦ (ℙs α {ω | ξs α ω ∉ (Cs α ω : Set E)}).toReal) l = 0)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
      1 - ε ≤ Filter.liminf (fun α ↦ (ℙs α {ω | ξs α ω ∈ K}).toReal) l) :
    TendstoInDistToRCS ℙs ξs l ℙ C := by
  let Ds : ∀ α, Ωs α → TopologicalSpace.ChabautyCloseds E :=
    fun α ω ↦ TopologicalSpace.ChabautyCloseds.singleton (ξs α ω)
  have hDs : ∀ α, IsRandomClosedSet (Ds α) := fun α ↦ isRandomClosedSet_singleton (hξs α)
  have hsub_lim :
      Filter.limsup
        (fun α ↦ (ℙs α {ω | ¬ ((Ds α ω : Set E) ⊆ (Cs α ω : Set E))}).toReal) l = 0 := by
    have heq :
        (fun α ↦ (ℙs α {ω | ¬ ((Ds α ω : Set E) ⊆ (Cs α ω : Set E))}).toReal) =
          fun α ↦ (ℙs α {ω | ξs α ω ∉ (Cs α ω : Set E)}).toReal := by
      ext α; congr 2; ext ω; simp [Ds, TopologicalSpace.ChabautyCloseds.coe_singleton]
    rw [heq]; exact happrox
  have hconv_Ds : TendstoInDistUpperFell ℙs Ds hDs l ℙ C hC :=
    lemma_sub ℙs Cs Ds hCs hDs l ℙ C hC hsub_lim hconv
  have hacb : IsAsymptoticallyCompactBounded (fun α ↦ rcsLaw (ℙs α) (hDs α)) l := by
    rw [isAsymptoticallyCompactBounded_def]
    intro ε hε
    obtain ⟨K, hK, hK_liminf⟩ := htight ε hε
    refine ⟨K, hK, ?_⟩
    have hK_meas :
        MeasurableSet[borel _] {F : TopologicalSpace.ChabautyCloseds E | (F : Set E) ⊆ K} := by
      let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
      have _ : OpensMeasurableSpace (TopologicalSpace.ChabautyCloseds E) := ⟨fun _ h ↦ h⟩
      have heq : {F : TopologicalSpace.ChabautyCloseds E | (F : Set E) ⊆ K} =
          (TopologicalSpace.ChabautyCloseds.chabautyHit Kᶜ)ᶜ := by
        ext F; simp [Set.disjoint_compl_right_iff_subset]
      rw [heq]
      exact (TopologicalSpace.ChabautyCloseds.isOpen_chabautyHit
        hK.isClosed.isOpen_compl).measurableSet.compl
    have heq_fun :
        (fun α ↦ (rcsLaw (ℙs α) (hDs α)
          {F : TopologicalSpace.ChabautyCloseds E | (F : Set E) ⊆ K} : ℝ)) =
          fun α ↦ (ℙs α {ω | ξs α ω ∈ K}).toReal := by
      ext α
      rw [rcsLaw_apply (ℙs α) (hDs α) hK_meas]
      congr 2; ext ω; simp [Ds, TopologicalSpace.ChabautyCloseds.coe_singleton]
    rw [heq_fun]; exact hK_liminf
  rw [tendstoInDistToRCS_def]
  intro F hF
  have hhit_meas : MeasurableSet[borel _] (TopologicalSpace.ChabautyCloseds.chabautyHit F) :=
    measurableSet_chabautyHit_of_isClosed hF
  have hcor := corollary_hitF_forward (fun α ↦ rcsLaw (ℙs α) (hDs α)) l (rcsLaw ℙ hC)
    hconv_Ds hacb {F} (by rintro G rfl; exact hF)
  have hsing_inter :
      (⋂ G ∈ ({F} : Set (Set E)), TopologicalSpace.ChabautyCloseds.chabautyHit G) =
        TopologicalSpace.ChabautyCloseds.chabautyHit F := by ext G; simp
  rw [hsing_inter] at hcor
  have hlhs :
      (fun α ↦ (rcsLaw (ℙs α) (hDs α) (TopologicalSpace.ChabautyCloseds.chabautyHit F) : ℝ)) =
        fun α ↦ (ℙs α {ω | ξs α ω ∈ F}).toReal := by
    ext α
    rw [rcsLaw_apply (ℙs α) (hDs α) hhit_meas]
    congr 2; ext ω
    simp [Ds, TopologicalSpace.ChabautyCloseds.mem_chabautyHit,
      TopologicalSpace.ChabautyCloseds.coe_singleton]
  have hrhs :
      (rcsLaw ℙ hC (TopologicalSpace.ChabautyCloseds.chabautyHit F) : ℝ) =
        capacityFunctional ℙ C F := by
    rw [rcsLaw_apply ℙ hC hhit_meas, capacityFunctional_def]; congr 2
  rw [hlhs, hrhs] at hcor
  exact hcor

/-- **Weak convergence in `E` under a subsingleton limit**: under the hypotheses of the capacity
limit theorem, if in addition `C ⊆ {ξ}` `ℙ`-almost surely for a Borel measurable random element
`ξ : Ω → E`, then `ξ_α →^D ξ` in `(E, 𝒢)`. -/
theorem theorem_thm3_singleton {E ι : Type*} {Ωs : ι → Type*} {Ω : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    [∀ α, MeasurableSpace (Ωs α)] [MeasurableSpace Ω]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α)) [∀ α, MeasureTheory.IsProbabilityMeasure (ℙs α)]
    (Cs : ∀ α, Ωs α → TopologicalSpace.ChabautyCloseds E) (hCs : ∀ α, IsRandomClosedSet (Cs α))
    (ξs : ∀ α, Ωs α → E) (hξs : ∀ α, @Measurable (Ωs α) E _ (borel E) (ξs α))
    (l : Filter ι) [l.NeBot]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (C : Ω → TopologicalSpace.ChabautyCloseds E) (hC : IsRandomClosedSet C)
    (hconv : TendstoInDistUpperFell ℙs Cs hCs l ℙ C hC)
    (happrox : Filter.limsup (fun α ↦ (ℙs α {ω | ξs α ω ∉ (Cs α ω : Set E)}).toReal) l = 0)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
      1 - ε ≤ Filter.liminf (fun α ↦ (ℙs α {ω | ξs α ω ∈ K}).toReal) l)
    {ξ : Ω → E} (hξ : @Measurable Ω E _ (borel E) ξ)
    (hC_sub : ∀ᵐ ω ∂ℙ, (C ω : Set E) ⊆ {ξ ω}) :
    TendstoWeakly (fun α ↦ rvLaw (ℙs α) (hξs α)) l (rvLaw ℙ hξ) := by
  have hcap := theorem_thm3_capacity ℙs Cs hCs ξs hξs l ℙ C hC hconv happrox htight
  rw [tendstoWeakly_iff_forall_isClosed_limsup_le]
  intro F hF
  have hF_meas : MeasurableSet[borel E] F := by
    let _ : MeasurableSpace E := borel E
    have _ : OpensMeasurableSpace E := ⟨fun _ h ↦ h⟩
    exact hF.measurableSet
  have hlhs :
      (fun α ↦ (rvLaw (ℙs α) (hξs α) F : ℝ)) =
        fun α ↦ (ℙs α {ω | ξs α ω ∈ F}).toReal := by
    ext α
    exact rvLaw_apply (ℙs α) (hξs α) hF_meas
  rw [hlhs, rvLaw_apply ℙ hξ hF_meas]
  refine (hcap F hF).trans ?_
  rw [capacityFunctional_def]
  refine ENNReal.toReal_mono (measure_ne_top ℙ _) (MeasureTheory.measure_mono_ae ?_)
  filter_upwards [hC_sub] with ω hω_sub ⟨y, hyC, hyF⟩
  have hy_eq : y = ξ ω := Set.mem_singleton_iff.mp (hω_sub hyC)
  change ξ ω ∈ F
  exact hy_eq ▸ hyF

/-- **Almost-sure singleton equality**: under the hypotheses of the capacity limit theorem and
`C ⊆ {ξ}` `ℙ`-almost surely, `C = {ξ}` holds `ℙ`-almost surely. -/
theorem remark_thm3_eq_singleton {E ι : Type*} {Ωs : ι → Type*} {Ω : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    [∀ α, MeasurableSpace (Ωs α)] [MeasurableSpace Ω]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α)) [∀ α, MeasureTheory.IsProbabilityMeasure (ℙs α)]
    (Cs : ∀ α, Ωs α → TopologicalSpace.ChabautyCloseds E) (hCs : ∀ α, IsRandomClosedSet (Cs α))
    (ξs : ∀ α, Ωs α → E) (hξs : ∀ α, @Measurable (Ωs α) E _ (borel E) (ξs α))
    (l : Filter ι) [l.NeBot]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (C : Ω → TopologicalSpace.ChabautyCloseds E) (hC : IsRandomClosedSet C)
    (hconv : TendstoInDistUpperFell ℙs Cs hCs l ℙ C hC)
    (happrox : Filter.limsup (fun α ↦ (ℙs α {ω | ξs α ω ∉ (Cs α ω : Set E)}).toReal) l = 0)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
      1 - ε ≤ Filter.liminf (fun α ↦ (ℙs α {ω | ξs α ω ∈ K}).toReal) l)
    (ξ : Ω → E)
    (hC_sub : ∀ᵐ ω ∂ℙ, (C ω : Set E) ⊆ {ξ ω}) :
    ∀ᵐ ω ∂ℙ, C ω = TopologicalSpace.ChabautyCloseds.singleton (ξ ω) := by
  have hcap :=
    theorem_thm3_capacity ℙs Cs hCs ξs hξs l ℙ C hC hconv happrox htight univ isClosed_univ
  have hlhs :
      Filter.limsup (fun α ↦ (ℙs α {ω | ξs α ω ∈ (Set.univ : Set E)}).toReal) l = 1 := by
    have hfun : (fun α ↦ (ℙs α {ω | ξs α ω ∈ (Set.univ : Set E)}).toReal) = fun _ ↦ (1 : ℝ) := by
      ext α; simp [measure_univ]
    rw [hfun, Filter.limsup_const]
  rw [hlhs, capacityFunctional_def] at hcap
  have heq_one : (ℙ {ω | ((C ω : Set E) ∩ Set.univ).Nonempty}).toReal = 1 :=
    le_antisymm (prob_toReal_le_one ℙ _) hcap
  have hmeas_ne : MeasurableSet {ω | ((C ω : Set E) ∩ Set.univ).Nonempty} := by
    let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
    have _ : OpensMeasurableSpace (TopologicalSpace.ChabautyCloseds E) := ⟨fun _ h ↦ h⟩
    have heq : {ω | ((C ω : Set E) ∩ Set.univ).Nonempty} =
        C ⁻¹' TopologicalSpace.ChabautyCloseds.chabautyHit Set.univ := by
      ext ω; simp [TopologicalSpace.ChabautyCloseds.mem_chabautyHit]
    rw [heq]
    exact hC (TopologicalSpace.ChabautyCloseds.isOpen_chabautyHit isOpen_univ).measurableSet
  have hmeas_eq_one : ℙ {ω | ((C ω : Set E) ∩ Set.univ).Nonempty} = 1 := by
    have h1 := congr_arg ENNReal.ofReal heq_one
    rwa [ENNReal.ofReal_toReal (measure_ne_top ℙ _), ENNReal.ofReal_one] at h1
  have hC_ne : ∀ᵐ ω ∂ℙ, ((C ω : Set E)).Nonempty := by
    rw [ae_iff]
    have hcompl : {ω | ¬ ((C ω : Set E)).Nonempty} =
        {ω | ((C ω : Set E) ∩ Set.univ).Nonempty}ᶜ := by ext ω; simp
    rw [hcompl, MeasureTheory.prob_compl_eq_one_sub hmeas_ne, hmeas_eq_one, tsub_self]
  filter_upwards [hC_sub, hC_ne] with ω hsub ⟨x, hxC⟩
  have hx_eq : x = ξ ω := Set.mem_singleton_iff.mp (hsub hxC)
  refine SetLike.coe_injective ?_
  rw [TopologicalSpace.ChabautyCloseds.coe_singleton]
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (hx_eq ▸ hxC))

/-- A Borel measurable map `ξ : Ω → E` is a **measurable selection** of a random closed set
`C : Ω → ChabautyCloseds E` under `ℙ` if `ξ ω ∈ C ω` holds `ℙ`-almost surely. -/
def IsMeasurableSelection {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (ℙ : MeasureTheory.Measure Ω)
    (C : Ω → TopologicalSpace.ChabautyCloseds E)
    (ξ : Ω → E) : Prop :=
  @Measurable Ω E _ (borel E) ξ ∧ ∀ᵐ ω ∂ℙ, ξ ω ∈ (C ω : Set E)

/-- Definitional unfolding of `IsMeasurableSelection`. -/
theorem isMeasurableSelection_def {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (ℙ : MeasureTheory.Measure Ω)
    (C : Ω → TopologicalSpace.ChabautyCloseds E)
    (ξ : Ω → E) :
    IsMeasurableSelection ℙ C ξ =
      (@Measurable Ω E _ (borel E) ξ ∧ ∀ᵐ ω ∂ℙ, ξ ω ∈ (C ω : Set E)) := by
  unfold IsMeasurableSelection
  rfl

/-- **Asymptotic tightness** of a family of random elements `ξ_α` in `E`: for every `ε > 0`,
there exists a compact set `K ⊆ E` with `liminf_α ℙ_α(ξ_α ∈ K) ≥ 1 - ε`. -/
def IsAsymptoticallyTight {E ι : Type*} {Ωs : ι → Type*}
    [TopologicalSpace E] [∀ α, MeasurableSpace (Ωs α)]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α))
    (ξs : ∀ α, Ωs α → E)
    (l : Filter ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
    1 - ε ≤ Filter.liminf (fun α ↦ (ℙs α {ω | ξs α ω ∈ K}).toReal) l

/-- Definitional unfolding of `IsAsymptoticallyTight`. -/
theorem isAsymptoticallyTight_def {E ι : Type*} {Ωs : ι → Type*}
    [TopologicalSpace E] [∀ α, MeasurableSpace (Ωs α)]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α))
    (ξs : ∀ α, Ωs α → E)
    (l : Filter ι) :
    IsAsymptoticallyTight ℙs ξs l =
      ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
        1 - ε ≤ Filter.liminf (fun α ↦ (ℙs α {ω | ξs α ω ∈ K}).toReal) l := by
  unfold IsAsymptoticallyTight
  rfl

private lemma limsup_notMem_eq_zero_of_isMeasurableSelection {E ι : Type*} {Ωs : ι → Type*}
    [TopologicalSpace E] [∀ α, MeasurableSpace (Ωs α)]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α))
    (Cs : ∀ α, Ωs α → TopologicalSpace.ChabautyCloseds E)
    (ξs : ∀ α, Ωs α → E)
    (l : Filter ι) [l.NeBot]
    (hsel : ∀ α, IsMeasurableSelection (ℙs α) (Cs α) (ξs α)) :
    Filter.limsup (fun α ↦ (ℙs α {ω | ξs α ω ∉ (Cs α ω : Set E)}).toReal) l = 0 := by
  have hfun : (fun α ↦ (ℙs α {ω | ξs α ω ∉ (Cs α ω : Set E)}).toReal) = fun _ ↦ (0 : ℝ) := by
    ext α
    have hae : ∀ᵐ ω ∂ℙs α, ξs α ω ∈ (Cs α ω : Set E) :=
      ((isMeasurableSelection_def _ _ _).mp (hsel α)).2
    have hzero : ℙs α {ω | ξs α ω ∉ (Cs α ω : Set E)} = 0 := ae_iff.mp hae
    rw [hzero, ENNReal.toReal_zero]
  rw [hfun, Filter.limsup_const]

/-- **Capacity limit theorem for asymptotically tight measurable selections**: if `C_α →^D C` in
`upperFellTopology E` and `(ξ_α)` is an asymptotically tight family of measurable selections of
`C_α`, then `ξ_α →^D C`. -/
theorem corollary_corthm3_capacity {E ι : Type*} {Ωs : ι → Type*} {Ω : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    [∀ α, MeasurableSpace (Ωs α)] [MeasurableSpace Ω]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α)) [∀ α, MeasureTheory.IsProbabilityMeasure (ℙs α)]
    (Cs : ∀ α, Ωs α → TopologicalSpace.ChabautyCloseds E) (hCs : ∀ α, IsRandomClosedSet (Cs α))
    (ξs : ∀ α, Ωs α → E)
    (l : Filter ι) [l.NeBot]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (C : Ω → TopologicalSpace.ChabautyCloseds E) (hC : IsRandomClosedSet C)
    (hconv : TendstoInDistUpperFell ℙs Cs hCs l ℙ C hC)
    (hsel : ∀ α, IsMeasurableSelection (ℙs α) (Cs α) (ξs α))
    (htight : IsAsymptoticallyTight ℙs ξs l) :
    TendstoInDistToRCS ℙs ξs l ℙ C :=
  theorem_thm3_capacity ℙs Cs hCs ξs
    (fun α ↦ ((isMeasurableSelection_def _ _ _).mp (hsel α)).1) l ℙ C hC hconv
    (limsup_notMem_eq_zero_of_isMeasurableSelection ℙs Cs ξs l hsel) htight

/-- **Weak convergence in `E` for asymptotically tight measurable selections under a subsingleton
limit**: if `C_α →^D C` in `upperFellTopology E`, `(ξ_α)` is an asymptotically tight family of
measurable selections of `C_α`, and `C ⊆ {ξ}` `ℙ`-almost surely for a Borel measurable random
element `ξ : Ω → E`, then `ξ_α →^D ξ` in `(E, 𝒢)`. -/
theorem corollary_corthm3_singleton {E ι : Type*} {Ωs : ι → Type*} {Ω : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    [∀ α, MeasurableSpace (Ωs α)] [MeasurableSpace Ω]
    (ℙs : ∀ α, MeasureTheory.Measure (Ωs α)) [∀ α, MeasureTheory.IsProbabilityMeasure (ℙs α)]
    (Cs : ∀ α, Ωs α → TopologicalSpace.ChabautyCloseds E) (hCs : ∀ α, IsRandomClosedSet (Cs α))
    (ξs : ∀ α, Ωs α → E)
    (l : Filter ι) [l.NeBot]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (C : Ω → TopologicalSpace.ChabautyCloseds E) (hC : IsRandomClosedSet C)
    (hconv : TendstoInDistUpperFell ℙs Cs hCs l ℙ C hC)
    (hsel : ∀ α, IsMeasurableSelection (ℙs α) (Cs α) (ξs α))
    (htight : IsAsymptoticallyTight ℙs ξs l)
    {ξ : Ω → E} (hξ : @Measurable Ω E _ (borel E) ξ)
    (hC_sub : ∀ᵐ ω ∂ℙ, (C ω : Set E) ⊆ {ξ ω}) :
    TendstoWeakly
      (fun α ↦ rvLaw (ℙs α) ((isMeasurableSelection_def _ _ _).mp (hsel α)).1) l
      (rvLaw ℙ hξ) :=
  theorem_thm3_singleton ℙs Cs hCs ξs
    (fun α ↦ ((isMeasurableSelection_def _ _ _).mp (hsel α)).1) l ℙ C hC hconv
    (limsup_notMem_eq_zero_of_isMeasurableSelection ℙs Cs ξs l hsel) htight hξ hC_sub

end CapacityAndSelections

end

end Papers.arxiv_2403_18798
