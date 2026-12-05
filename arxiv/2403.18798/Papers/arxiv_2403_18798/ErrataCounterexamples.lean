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

public import PaperLib.Topology.Hyperspace.UpperFell
public import PaperLib.SetTheory.Descriptive.BaireCantorEmbedding
public import TauCeti.MeasureTheory.MeasurableSpace.Analytic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Genuine-Carrier Counterexamples and Sharp Repairs for Remark 1 and Remark 3

This module formalizes genuine-carrier counterexamples and sharp repairs for two false claims in
Dietmar Ferger's paper *Weak convergence of probability measures on hyperspaces with the upper
Fell-topology* (`arXiv:2403.18798`):

1. **Eq. (12) and Remark 3 (Borel vs. analytic measurability of hit sets $\mathcal{H}(B)$)**:
   The paper claims that $\mathcal{H}(B) \in \mathcal{B}_F = \sigma(\tau_F)$ for *all* Borel
   sets $B \in \mathcal{B}(E)$ (citing Matheron 1975, p. 30, where $\mathcal{H}(B)$ is actually
   proved to be *analytic* / universally measurable rather than Borel). We construct a concrete
   counterexample on the locally compact, second-countable, Hausdorff carrier
   $E = \mathbb{R} \times (\mathbb{N} \to \mathrm{Bool})$ using a $G_\delta$ subset $B \subseteq E$
   whose first-coordinate projection is a non-Borel analytic set in $\mathbb{R}$, pulled back
   along the continuous vertical-fiber embedding $x \mapsto \{x\} \times (\mathbb{N} \to
   \mathrm{Bool})$ into `ChabautyCloseds E`. We then establish the sharp repairs:
   - `analyticSet_chabautyHit_of_measurableSet` & `nullMeasurableSet_chabautyHit_of_measurableSet`:
     for every Borel set $B \subseteq E$ in a locally compact, second-countable, Hausdorff space
     $E$, `chabautyHit B` is analytic (`MeasureTheory.AnalyticSet`) and hence universally
     (`μ`-null) measurable for every `SFinite` Borel measure `μ` on `ChabautyCloseds E`;
   - `measurableSet_chabautyHit_of_isClosed` & `measurableSet_chabautyHit_of_isOpen`:
     whenever $F \subseteq E$ is closed or $G \subseteq E$ is open, `chabautyHit F` and
     `chabautyHit G` belong strictly to the Chabauty–Fell Borel $\sigma$-algebra $\mathcal{B}_F$.
2. **Remark 1 (upper Vietoris vs. Chabauty–Fell Borel $\sigma$-algebras)**:
   The paper asserts that for a general locally compact, second-countable, Hausdorff space $E$,
   the Borel $\sigma$-algebra $\mathcal{B}_{uV} := \sigma(\tau_{uV})$ of the upper Vietoris
   topology coincides with $\mathcal{B}_F$. On the discrete locally compact, second-countable,
   Hausdorff space $E = \mathbb{N}$, encoding functions $x : \mathbb{N} \to \mathrm{Bool}$ via
   their paired graphs $\{ \mathrm{pair}(n, \mathrm{toNat}(x(n))) \mid n \in \mathbb{N} \}$ yields
   an injection from $\mathrm{Set}(\mathbb{N} \to \mathrm{Bool})$ into $\mathcal{B}_{uV}$, so
   $\#\mathcal{B}_{uV} = 2^{\mathfrak{c}}$, whereas $(2^{\mathbb{N}}, \tau_F)$ is
   second-countable and Polish so $\#\mathcal{B}_F \le \mathfrak{c} < 2^{\mathfrak{c}}$ by
   Cantor's theorem. We state the sharp repairs: $\sigma(\mathcal{S}_{uV}) = \mathcal{B}_F$
   holds in general (`borel_fell_eq_generateFrom_upperVietorisSubbasis_repair`), and
   $\mathcal{B}_{uV} = \mathcal{B}_F$ holds whenever $E$ is compact, second-countable, and
   Hausdorff (`borel_fell_eq_borel_upperVietoris_of_compactSpace`).

## Main declarations

- `Papers.«arxiv-2403.18798».exists_borel_chabautyHit_not_measurableSet_fell`:
  counterexample on `E = ℝ × (ℕ → Bool)` showing `chabautyHit B` need not belong to
  `@borel (ChabautyCloseds E) _` for a $G_\delta$ (Borel) set `B ⊆ E`.
- `Papers.«arxiv-2403.18798».analyticSet_chabautyHit_of_measurableSet`,
  `Papers.«arxiv-2403.18798».nullMeasurableSet_chabautyHit_of_measurableSet`:
  sharp Borel-to-analytic and universal null-measurability repairs for `chabautyHit B`.
- `Papers.«arxiv-2403.18798».measurableSet_chabautyHit_of_isClosed`,
  `Papers.«arxiv-2403.18798».measurableSet_chabautyHit_of_isOpen`:
  strict Borel measurability of `chabautyHit F` for closed `F` and `chabautyHit G` for open `G`.
- `Papers.«arxiv-2403.18798».borel_upperVietoris_ne_borel_fell_nat`,
  `Papers.«arxiv-2403.18798».borel_fell_lt_borel_upperVietoris_nat`:
  counterexample on `E = ℕ` showing `@borel (ChabautyCloseds ℕ) (upperVietorisTopology ℕ)` strictly
  contains and differs from `@borel (ChabautyCloseds ℕ) ChabautyCloseds.instTopologicalSpace`.
- `Papers.«arxiv-2403.18798».borel_fell_eq_generateFrom_upperVietorisSubbasis_repair`,
  `Papers.«arxiv-2403.18798».borel_fell_eq_borel_upperVietoris_of_compactSpace`:
  sharp repairs via the $\sigma$-algebra generated by `upperVietorisSubbasis` and under
  compactness of `E`.

## Source correspondence

- Section 2, Remark 1 (line 313) & eq. (12) (line 311):
  `exists_borel_chabautyHit_not_measurableSet_fell`, `analyticSet_chabautyHit_of_measurableSet`,
  `nullMeasurableSet_chabautyHit_of_measurableSet`, `measurableSet_chabautyHit_of_isClosed`,
  `measurableSet_chabautyHit_of_isOpen`, `borel_upperVietoris_ne_borel_fell_nat`,
  `borel_fell_lt_borel_upperVietoris_nat`,
  `borel_fell_eq_generateFrom_upperVietorisSubbasis_repair`,
  `borel_fell_eq_borel_upperVietoris_of_compactSpace`.
- Section 3, Remark 3 (lines 606–607):
  `exists_borel_chabautyHit_not_measurableSet_fell`, `analyticSet_chabautyHit_of_measurableSet`,
  `nullMeasurableSet_chabautyHit_of_measurableSet`.

## Formalization notes

- **Note 1 (eq. (12) and Remark 3, lines 311 and 606–607 of
  `Weak_convergence_in_hyperspaces.tex`)**: The claim that $\mathcal{H}(B) \in \mathcal{B}_F$ for
  every Borel set $B \in \mathcal{B}(E)$ is false even for $G_\delta$ sets $B$ on the locally
  compact, second-countable, Hausdorff space $E = \mathbb{R} \times (\mathbb{N} \to
  \mathrm{Bool})$ (`exists_borel_chabautyHit_not_measurableSet_fell`). Matheron (1975, p. 30) only
  establishes that $\mathcal{H}(B)$ is analytic (hence universally measurable), which is formalized
  in `analyticSet_chabautyHit_of_measurableSet` and
  `nullMeasurableSet_chabautyHit_of_measurableSet`; for closed or open subsets $B \subseteq E$,
  $\mathcal{H}(B) \in \mathcal{B}_F$ holds (`measurableSet_chabautyHit_of_isClosed`,
  `measurableSet_chabautyHit_of_isOpen`).
- **Note 2 (Remark 1, line 313 of `Weak_convergence_in_hyperspaces.tex`)**: The
  claim that $\mathcal{B}_{uV} := \sigma(\tau_{uV})$ equals $\mathcal{B}_F$ for every locally
  compact, second-countable, Hausdorff space $E$ fails already for $E = \mathbb{N}$
  (`borel_upperVietoris_ne_borel_fell_nat`, `borel_fell_lt_borel_upperVietoris_nat`). The sharp
  repairs are $\sigma(\mathcal{S}_{uV}) = \mathcal{B}_F$ for general locally compact
  second-countable Hausdorff $E$ (`borel_fell_eq_generateFrom_upperVietorisSubbasis_repair`) and
  $\mathcal{B}_{uV} = \mathcal{B}_F$ when $E$ is compact second-countable Hausdorff
  (`borel_fell_eq_borel_upperVietoris_of_compactSpace`).
-/

namespace Papers.arxiv_2403_18798

public section

open Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Cardinal

/-! ### Polish-space helpers for locally compact second-countable Hausdorff spaces -/

section PolishHelpers

private lemma polishSpace_of_compactSpace_t2Space_secondCountableTopology (Y : Type*)
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] :
    PolishSpace Y := by
  have : MetrizableSpace Y := TopologicalSpace.metrizableSpace_of_t3_secondCountable Y
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  exact inferInstance

private lemma secondCountableTopology_onePoint (E : Type*) [TopologicalSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E] :
    SecondCountableTopology (OnePoint E) := by
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis E
  let K : CompactExhaustion E := CompactExhaustion.choice E
  let B₁ : Set (Set (OnePoint E)) :=
    ((fun U : Set E ↦ ((↑) '' U : Set (OnePoint E))) '' B) ∪
      Set.range (fun n : ℕ ↦ ((↑) '' (K n) : Set (OnePoint E))ᶜ)
  have hB₁_count : B₁.Countable := (hB_count.image _).union (Set.countable_range _)
  have hB₁_basis : TopologicalSpace.IsTopologicalBasis B₁ := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ (⟨U, hU, rfl⟩ | ⟨n, rfl⟩)
      · exact OnePoint.isOpen_image_coe.mpr (hB_basis.isOpen hU)
      · exact OnePoint.isOpen_compl_image_coe.mpr ⟨(K.isCompact n).isClosed, K.isCompact n⟩
    · intro z W hzW hW
      induction z using OnePoint.rec with
      | infty =>
        have hW' := (OnePoint.isOpen_iff_of_mem hzW).mp hW
        obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hW'.2
        refine ⟨((↑) '' (K n) : Set (OnePoint E))ᶜ, Or.inr ⟨n, rfl⟩,
          OnePoint.infty_notMem_image_coe, fun y hy ↦ ?_⟩
        induction y using OnePoint.rec with
        | infty => exact hzW
        | coe x =>
          have hxK : x ∉ K n := fun hx ↦ hy ⟨x, hx, rfl⟩
          by_contra hxW
          exact hxK (hn hxW)
      | coe x =>
        have hW_pre : IsOpen (((↑) : E → OnePoint E) ⁻¹' W) :=
          OnePoint.continuous_coe.isOpen_preimage W hW
        obtain ⟨U, hUB, hxU, hUW⟩ := hB_basis.exists_subset_of_mem_open hzW hW_pre
        exact ⟨((↑) '' U : Set (OnePoint E)), Or.inl ⟨U, hUB, rfl⟩, ⟨x, hxU, rfl⟩,
          Set.image_subset_iff.mpr hUW⟩
  exact hB₁_basis.secondCountableTopology hB₁_count

private lemma polishSpace_of_locallyCompactSpace_secondCountableTopology_t2Space (E : Type*)
    [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E] :
    PolishSpace E := by
  have : SecondCountableTopology (OnePoint E) := secondCountableTopology_onePoint E
  have : PolishSpace (OnePoint E) :=
    polishSpace_of_compactSpace_t2Space_secondCountableTopology (OnePoint E)
  have : PolishSpace (Set.range (OnePoint.some : E → OnePoint E)) :=
    OnePoint.isOpenEmbedding_coe.isOpen_range.polishSpace
  exact OnePoint.isOpenEmbedding_coe.toHomeomorph.isClosedEmbedding.polishSpace

end PolishHelpers

/-! ### Item A (eq. (12) & Remark 3): Borel vs. analytic measurability of hit sets -/

section ItemA

private noncomputable def verticalFiber (x : ℝ) : ChabautyCloseds (ℝ × (ℕ → Bool)) :=
  ⟨⟨({x} : Set ℝ) ×ˢ Set.univ, isClosed_singleton.prod isClosed_univ⟩⟩

private lemma preimage_verticalFiber_chabautyMiss (S : Set (ℝ × (ℕ → Bool))) :
    verticalFiber ⁻¹' ChabautyCloseds.chabautyMiss S = (Prod.fst '' S)ᶜ := by
  ext x
  simp only [mem_preimage, ChabautyCloseds.mem_chabautyMiss, verticalFiber,
    ChabautyCloseds.coe_mk, Closeds.coe_mk, mem_compl_iff, mem_image, Prod.exists,
    exists_and_right, exists_eq_right, not_exists, disjoint_left, mem_prod, mem_singleton_iff,
    mem_univ, and_true, Prod.forall]
  exact ⟨fun h ω hxω ↦ h x ω rfl hxω, fun h x' ω hx' hxω ↦ h ω (hx' ▸ hxω)⟩

private lemma preimage_verticalFiber_chabautyHit (S : Set (ℝ × (ℕ → Bool))) :
    verticalFiber ⁻¹' ChabautyCloseds.chabautyHit S = Prod.fst '' S := by
  rw [← compl_compl (verticalFiber ⁻¹' ChabautyCloseds.chabautyHit S), ← preimage_compl,
    ChabautyCloseds.compl_chabautyHit, preimage_verticalFiber_chabautyMiss, compl_compl]

private lemma continuous_verticalFiber : Continuous verticalFiber := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro S (⟨K, hK, rfl⟩ | ⟨U, hU, rfl⟩)
  · rw [preimage_verticalFiber_chabautyMiss]
    exact (hK.image continuous_fst).isClosed.isOpen_compl
  · rw [preimage_verticalFiber_chabautyHit]
    exact isOpenMap_fst U hU

/-- **Counterexample to eq. (12) and Remark 3**: on the locally compact, second-countable,
Hausdorff space `E = ℝ × (ℕ → Bool)`, there exists a Borel-measurable (and $G_\delta$) set
`B ⊆ E` whose hit set `chabautyHit B` does not belong to the Chabauty–Fell Borel $\sigma$-algebra
`@borel (ChabautyCloseds E) ChabautyCloseds.instTopologicalSpace`. -/
theorem exists_borel_chabautyHit_not_measurableSet_fell :
    ∃ B : Set (ℝ × (ℕ → Bool)),
      @MeasurableSet (ℝ × (ℕ → Bool)) (borel (ℝ × (ℕ → Bool))) B ∧ IsGδ B ∧
        ¬ @MeasurableSet (ChabautyCloseds (ℝ × (ℕ → Bool)))
          (@borel (ChabautyCloseds (ℝ × (ℕ → Bool))) ChabautyCloseds.instTopologicalSpace)
          (ChabautyCloseds.chabautyHit B) := by
  obtain ⟨A, B, hA_not_meas, -, hB_gδ, hB_meas, hA_eq⟩ :=
    Descriptive.exists_nontrivial_not_measurableSet_real_cantor_proj
  have hB_borel : @MeasurableSet (ℝ × (ℕ → Bool)) (borel (ℝ × (ℕ → Bool))) B := by
    rwa [← BorelSpace.measurable_eq]
  refine ⟨B, hB_borel, hB_gδ, fun hHit_meas ↦ ?_⟩
  have hfiber_meas :
      @Measurable _ _ (borel ℝ)
        (@borel (ChabautyCloseds (ℝ × (ℕ → Bool))) ChabautyCloseds.instTopologicalSpace)
        verticalFiber :=
    continuous_verticalFiber.borel_measurable
  have hpre : @MeasurableSet ℝ (borel ℝ) (verticalFiber ⁻¹' ChabautyCloseds.chabautyHit B) :=
    hfiber_meas hHit_meas
  rw [preimage_verticalFiber_chabautyHit, ← hA_eq, ← BorelSpace.measurable_eq] at hpre
  exact hA_not_meas hpre

private lemma isClosed_incidence {E : Type*} [TopologicalSpace E] [LocallyCompactSpace E] :
    IsClosed {p : ChabautyCloseds E × E | p.2 ∈ (p.1 : Set E)} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨F, x⟩ hx
  simp only [mem_compl_iff, mem_ofPred_eq] at hx
  obtain ⟨K, hK, hyInt, hKB⟩ := exists_compact_subset F.isClosed.isOpen_compl hx
  refine ⟨ChabautyCloseds.chabautyMiss K ×ˢ interior K, ?_,
    (ChabautyCloseds.isOpen_chabautyMiss hK).prod isOpen_interior,
    ⟨disjoint_compl_right.mono_right hKB, hyInt⟩⟩
  rintro ⟨F', x'⟩ ⟨hF'K, hx'Int⟩ hx'F'
  exact Disjoint.notMem_of_mem_left hF'K hx'F' (interior_subset hx'Int)

/-- **Sharp Borel-to-analytic repair for eq. (12) and Remark 3**: on any locally compact,
second-countable, Hausdorff space `E`, for every Borel set `B ⊆ E`, the hit set
`chabautyHit B ⊆ ChabautyCloseds E` is analytic (`MeasureTheory.AnalyticSet`). -/
theorem analyticSet_chabautyHit_of_measurableSet {E : Type*} [TopologicalSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    {B : Set E} (hB : @MeasurableSet E (borel E) B) :
    MeasureTheory.AnalyticSet (ChabautyCloseds.chabautyHit B) := by
  have : PolishSpace E :=
    polishSpace_of_locallyCompactSpace_secondCountableTopology_t2Space E
  have : PolishSpace (ChabautyCloseds E) :=
    polishSpace_of_compactSpace_t2Space_secondCountableTopology (ChabautyCloseds E)
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let _ : MeasurableSpace (ChabautyCloseds E) :=
    @borel (ChabautyCloseds E) ChabautyCloseds.instTopologicalSpace
  have _ : BorelSpace (ChabautyCloseds E) := ⟨rfl⟩
  let I : Set (ChabautyCloseds E × E) := {p | p.2 ∈ (p.1 : Set E)}
  let S : Set (ChabautyCloseds E × E) := I ∩ (Set.univ ×ˢ B)
  have hI_borel : MeasurableSet I := isClosed_incidence.measurableSet
  have hB_prod : MeasurableSet (Set.univ ×ˢ B) :=
    (MeasurableSet.univ : MeasurableSet (Set.univ : Set (ChabautyCloseds E))).prod hB
  have hS_borel : MeasurableSet S := hI_borel.inter hB_prod
  have hS_an : MeasureTheory.AnalyticSet S := hS_borel.analyticSet
  have hEq : ChabautyCloseds.chabautyHit B = Prod.fst '' S := by
    ext F
    simp only [ChabautyCloseds.mem_chabautyHit, mem_inter_iff, mem_image, Prod.exists,
      exists_and_right, exists_eq_right, S, I, mem_ofPred_eq, mem_prod, mem_univ, true_and,
      Set.inter_nonempty]
  rw [hEq]
  exact hS_an.image_of_continuous continuous_fst

/-- **Universal null-measurability repair for eq. (12) and Remark 3**: for any locally
compact, second-countable, Hausdorff space `E`, any Borel set `B ⊆ E`, and any `SFinite` Borel
measure `μ` on `ChabautyCloseds E` (in particular any probability measure), `chabautyHit B` is
`μ`-null measurable. -/
theorem nullMeasurableSet_chabautyHit_of_measurableSet {E : Type*} [TopologicalSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    {B : Set E} (hB : @MeasurableSet E (borel E) B)
    (μ : @MeasureTheory.Measure (ChabautyCloseds E)
      (@borel (ChabautyCloseds E) ChabautyCloseds.instTopologicalSpace))
    [MeasureTheory.SFinite μ] :
    @MeasureTheory.NullMeasurableSet (ChabautyCloseds E)
      (@borel (ChabautyCloseds E) ChabautyCloseds.instTopologicalSpace)
      (ChabautyCloseds.chabautyHit B) μ := by
  let _ : MeasurableSpace (ChabautyCloseds E) :=
    @borel (ChabautyCloseds E) ChabautyCloseds.instTopologicalSpace
  have _ : BorelSpace (ChabautyCloseds E) := ⟨rfl⟩
  exact (analyticSet_chabautyHit_of_measurableSet hB).nullMeasurableSet μ

/-- For any locally compact, second-countable space `E` and any closed set `F ⊆ E`,
the hit set `chabautyHit F` belongs to the Chabauty–Fell Borel $\sigma$-algebra. -/
theorem measurableSet_chabautyHit_of_isClosed {E : Type*} [TopologicalSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E]
    {F : Set E} (hF : IsClosed F) :
    @MeasurableSet (ChabautyCloseds E)
      (@borel (ChabautyCloseds E) ChabautyCloseds.instTopologicalSpace)
      (ChabautyCloseds.chabautyHit F) := by
  let _ : MeasurableSpace (ChabautyCloseds E) :=
    @borel (ChabautyCloseds E) ChabautyCloseds.instTopologicalSpace
  have _ : BorelSpace (ChabautyCloseds E) := ⟨rfl⟩
  obtain ⟨K, hK_comp, hK_univ⟩ := SigmaCompactSpace.exists_compact_covering (X := E)
  have hF_eq : F = ⋃ n : ℕ, (F ∩ K n) := by
    rw [← inter_iUnion, hK_univ, inter_univ]
  rw [hF_eq, ChabautyCloseds.chabautyHit_iUnion]
  exact MeasurableSet.iUnion fun n ↦
    (ChabautyCloseds.isClosed_chabautyHit ((hK_comp n).inter_left hF)).measurableSet

/-- For any topological space `E` and any open set `G ⊆ E`, the hit set `chabautyHit G` is
open in the Chabauty–Fell topology and hence belongs to its Borel $\sigma$-algebra. -/
theorem measurableSet_chabautyHit_of_isOpen {E : Type*} [TopologicalSpace E]
    {G : Set E} (hG : IsOpen G) :
    @MeasurableSet (ChabautyCloseds E)
      (@borel (ChabautyCloseds E) ChabautyCloseds.instTopologicalSpace)
      (ChabautyCloseds.chabautyHit G) :=
  @MeasurableSpace.measurableSet_generateFrom _
    {s | IsOpen[ChabautyCloseds.instTopologicalSpace] s} _
    (ChabautyCloseds.isOpen_chabautyHit hG)

end ItemA

/-! ### Item B (Remark 1): Upper Vietoris vs. Chabauty–Fell Borel $\sigma$-algebras -/

section ItemB

private def natCantorGraph (x : ℕ → Bool) : ChabautyCloseds ℕ :=
  ⟨⟨{m : ℕ | ∃ n : ℕ, m = Nat.pair n (Bool.toNat (x n))}, isClosed_discrete _⟩⟩

private lemma natCantorGraph_mem_chabautyMiss_compl_iff (x y : ℕ → Bool) :
    natCantorGraph x ∈ ChabautyCloseds.chabautyMiss (natCantorGraph y : Set ℕ)ᶜ ↔ x = y := by
  rw [ChabautyCloseds.mem_chabautyMiss, disjoint_compl_right_iff]
  refine ⟨fun hsub ↦ funext fun n ↦ ?_, fun hxy ↦ hxy ▸ Subset.rfl⟩
  have hmem : Nat.pair n (Bool.toNat (x n)) ∈ (natCantorGraph y : Set ℕ) :=
    hsub ⟨n, rfl⟩
  rcases hmem with ⟨n', hn'⟩
  rcases Iff.mp Nat.pair_eq_pair hn' with ⟨rfl, hbool⟩
  cases hx : x n <;> cases hy : y n <;> simp [hx, hy] at hbool ⊢

private def upperVietorisOpenOfCantorSet (𝒜 : Set (ℕ → Bool)) : Set (ChabautyCloseds ℕ) :=
  ⋃ y ∈ 𝒜, ChabautyCloseds.chabautyMiss (natCantorGraph y : Set ℕ)ᶜ

private lemma isOpen_upperVietorisOpenOfCantorSet (𝒜 : Set (ℕ → Bool)) :
    IsOpen[ChabautyCloseds.upperVietorisTopology ℕ] (upperVietorisOpenOfCantorSet 𝒜) :=
  @isOpen_biUnion _ _ (ChabautyCloseds.upperVietorisTopology ℕ) _ _ fun _ _ ↦
    ChabautyCloseds.isOpen_upperVietoris_chabautyMiss (isClosed_discrete _)

private lemma preimage_natCantorGraph_upperVietorisOpenOfCantorSet (𝒜 : Set (ℕ → Bool)) :
    natCantorGraph ⁻¹' upperVietorisOpenOfCantorSet 𝒜 = 𝒜 := by
  ext x
  simp only [mem_preimage, upperVietorisOpenOfCantorSet, mem_iUnion, exists_prop,
    natCantorGraph_mem_chabautyMiss_compl_iff]
  exact ⟨fun ⟨y, hy𝒜, hxy⟩ ↦ hxy ▸ hy𝒜, fun hx𝒜 ↦ ⟨x, hx𝒜, rfl⟩⟩

private lemma mk_set_cantor_le_borel_upperVietoris_nat :
    #(Set (ℕ → Bool)) ≤
      #{B : Set (ChabautyCloseds ℕ) |
        @MeasurableSet (ChabautyCloseds ℕ)
          (@borel (ChabautyCloseds ℕ) (ChabautyCloseds.upperVietorisTopology ℕ)) B} := by
  let f : Set (ℕ → Bool) →
      {B : Set (ChabautyCloseds ℕ) |
        @MeasurableSet (ChabautyCloseds ℕ)
          (@borel (ChabautyCloseds ℕ) (ChabautyCloseds.upperVietorisTopology ℕ)) B} :=
    fun 𝒜 ↦ ⟨upperVietorisOpenOfCantorSet 𝒜,
      @MeasurableSpace.measurableSet_generateFrom _
        {s | IsOpen[ChabautyCloseds.upperVietorisTopology ℕ] s} _
        (isOpen_upperVietorisOpenOfCantorSet 𝒜)⟩
  refine Cardinal.mk_le_of_injective (f := f) fun 𝒜₁ 𝒜₂ hEq ↦ ?_
  have hSetEq : upperVietorisOpenOfCantorSet 𝒜₁ = upperVietorisOpenOfCantorSet 𝒜₂ :=
    congr_arg Subtype.val hEq
  rw [← preimage_natCantorGraph_upperVietorisOpenOfCantorSet 𝒜₁,
    ← preimage_natCantorGraph_upperVietorisOpenOfCantorSet 𝒜₂, hSetEq]

private lemma exists_surjective_set_nat_isOpen (Y : Type) [TopologicalSpace Y]
    [SecondCountableTopology Y] :
    ∃ g : Set ℕ → {U : Set Y | IsOpen U}, Surjective g := by
  obtain ⟨ℬ, hℬ_count, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis Y
  have : Countable ℬ := hℬ_count.to_subtype
  obtain ⟨ι, hι⟩ := exists_injective_nat ℬ
  let g : Set ℕ → {U : Set Y | IsOpen U} :=
    fun S ↦ ⟨⋃ b ∈ {b : ℬ | ι b ∈ S}, (b : Set Y),
      isOpen_biUnion fun b _ ↦ hℬ_basis.isOpen b.2⟩
  refine ⟨g, fun ⟨U, hU⟩ ↦ ?_⟩
  refine ⟨ι '' {b : ℬ | (b : Set Y) ⊆ U}, Subtype.ext ?_⟩
  have hpre : {b : ℬ | ι b ∈ ι '' {b : ℬ | (b : Set Y) ⊆ U}} = {b : ℬ | (b : Set Y) ⊆ U} :=
    Set.preimage_image_eq _ hι
  dsimp only [g]
  rw [hpre]
  refine Subset.antisymm (iUnion₂_subset fun _ hb ↦ hb) fun y hyU ↦ ?_
  obtain ⟨V, hVℬ, hyV, hVU⟩ := hℬ_basis.exists_subset_of_mem_open hyU hU
  exact mem_iUnion₂.mpr ⟨⟨V, hVℬ⟩, hVU, hyV⟩

private lemma mk_isOpen_le_cantor (Y : Type) [TopologicalSpace Y] [SecondCountableTopology Y] :
    #{U : Set Y | IsOpen U} ≤ #(ℕ → Bool) := by
  obtain ⟨g, hg_surj⟩ := exists_surjective_set_nat_isOpen Y
  have hle1 : #{U : Set Y | IsOpen U} ≤ #(Set ℕ) := Cardinal.mk_le_of_surjective hg_surj
  classical
  have hle2 : #(Set ℕ) ≤ #(ℕ → Bool) :=
    Cardinal.mk_le_of_injective (f := fun (S : Set ℕ) (n : ℕ) ↦ decide (n ∈ S)) fun S₁ S₂ h ↦ by
      ext n
      simpa using congr_fun h n
  exact hle1.trans hle2

private lemma mk_isGδ_le_cantor (Y : Type) [TopologicalSpace Y] [SecondCountableTopology Y] :
    #{F : Set Y | IsGδ F} ≤ #(ℕ → Bool) := by
  let g : (ℕ → {U : Set Y | IsOpen U}) → {F : Set Y | IsGδ F} :=
    fun u ↦ ⟨⋂ n : ℕ, (u n : Set Y), IsGδ.iInter fun n ↦ (u n).2.isGδ⟩
  have hg_surj : Surjective g := by
    rintro ⟨F, ⟨T, hT_open, hT_count, rfl⟩⟩
    by_cases hT_empty : T = ∅
    · subst hT_empty
      refine ⟨fun _ ↦ ⟨Set.univ, isOpen_univ⟩, Subtype.ext ?_⟩
      simp [g]
    · have hT_ne : T.Nonempty := Set.nonempty_iff_ne_empty.mpr hT_empty
      obtain ⟨e, he⟩ := hT_count.exists_surjective hT_ne
      refine ⟨fun n ↦ ⟨(e n).1, hT_open (e n).1 (e n).2⟩, Subtype.ext ?_⟩
      dsimp only [g]
      ext x
      simp only [mem_iInter, mem_sInter]
      refine ⟨fun hx U hU ↦ ?_, fun hx n ↦ hx (e n).1 (e n).2⟩
      obtain ⟨n, hn⟩ := he ⟨U, hU⟩
      simpa [hn] using hx n
  have hle1 : #{F : Set Y | IsGδ F} ≤ #(ℕ → {U : Set Y | IsOpen U}) :=
    Cardinal.mk_le_of_surjective hg_surj
  have hle2 : #(ℕ → {U : Set Y | IsOpen U}) ≤ #(ℕ → (ℕ → Bool)) := by
    rw [← Cardinal.power_def, ← Cardinal.power_def]
    exact Cardinal.power_le_power_right (mk_isOpen_le_cantor Y)
  have heq : #(ℕ → (ℕ → Bool)) = #(ℕ → Bool) := by
    rw [← Cardinal.power_def, ← Cardinal.power_def, ← Cardinal.power_mul, Cardinal.mk_nat,
      Cardinal.aleph0_mul_aleph0]
  exact hle1.trans (hle2.trans heq.le)

private lemma mk_borel_fell_nat_le_cantor :
    #{B : Set (ChabautyCloseds ℕ) |
      @MeasurableSet (ChabautyCloseds ℕ)
        (@borel (ChabautyCloseds ℕ) ChabautyCloseds.instTopologicalSpace) B} ≤
      #(ℕ → Bool) := by
  have : PolishSpace (ChabautyCloseds ℕ) :=
    polishSpace_of_compactSpace_t2Space_secondCountableTopology (ChabautyCloseds ℕ)
  let g : {F : Set (ChabautyCloseds ℕ × (ℕ → Bool)) | IsGδ F} → Set (ChabautyCloseds ℕ) :=
    fun F ↦ Prod.fst '' F.1
  have hsub :
      {B : Set (ChabautyCloseds ℕ) |
        @MeasurableSet (ChabautyCloseds ℕ)
          (@borel (ChabautyCloseds ℕ) ChabautyCloseds.instTopologicalSpace) B} ⊆
        Set.range g := by
    intro B hB
    have hAn : MeasureTheory.AnalyticSet B := by
      let _ : MeasurableSpace (ChabautyCloseds ℕ) :=
        @borel (ChabautyCloseds ℕ) ChabautyCloseds.instTopologicalSpace
      have _ : BorelSpace (ChabautyCloseds ℕ) := ⟨rfl⟩
      exact hB.analyticSet
    obtain ⟨F, hFgδ, hBF⟩ := Descriptive.analyticSet_iff_exists_isGδ_cantor.mp hAn
    exact ⟨⟨F, hFgδ⟩, hBF.symm⟩
  calc
    #{B : Set (ChabautyCloseds ℕ) |
        @MeasurableSet (ChabautyCloseds ℕ)
          (@borel (ChabautyCloseds ℕ) ChabautyCloseds.instTopologicalSpace) B}
      ≤ #(Set.range g) := Cardinal.mk_le_mk_of_subset hsub
    _ ≤ #{F : Set (ChabautyCloseds ℕ × (ℕ → Bool)) | IsGδ F} := Cardinal.mk_range_le
    _ ≤ #(ℕ → Bool) := mk_isGδ_le_cantor (ChabautyCloseds ℕ × (ℕ → Bool))

/-- **Counterexample to Remark 1**: on the locally compact, second-countable,
Hausdorff space `ℕ`, the Borel $\sigma$-algebra
`@borel (ChabautyCloseds ℕ) (upperVietorisTopology ℕ)` of the upper Vietoris topology does not
coincide with the Chabauty–Fell Borel $\sigma$-algebra
`@borel (ChabautyCloseds ℕ) ChabautyCloseds.instTopologicalSpace`. -/
theorem borel_upperVietoris_ne_borel_fell_nat :
    @borel (ChabautyCloseds ℕ) (ChabautyCloseds.upperVietorisTopology ℕ) ≠
      @borel (ChabautyCloseds ℕ) ChabautyCloseds.instTopologicalSpace := by
  intro hEq
  have h1 : #(Set (ℕ → Bool)) ≤
      #{B : Set (ChabautyCloseds ℕ) |
        @MeasurableSet (ChabautyCloseds ℕ)
          (@borel (ChabautyCloseds ℕ) ChabautyCloseds.instTopologicalSpace) B} := by
    rw [← hEq]
    exact mk_set_cantor_le_borel_upperVietoris_nat
  have h2 := h1.trans mk_borel_fell_nat_le_cantor
  rw [Cardinal.mk_set] at h2
  exact (Cardinal.cantor #(ℕ → Bool)).not_ge h2

/-- On `ℕ`, the Chabauty–Fell Borel $\sigma$-algebra is strictly coarser than the upper Vietoris
Borel $\sigma$-algebra. -/
theorem borel_fell_lt_borel_upperVietoris_nat :
    @borel (ChabautyCloseds ℕ) ChabautyCloseds.instTopologicalSpace <
      @borel (ChabautyCloseds ℕ) (ChabautyCloseds.upperVietorisTopology ℕ) := by
  refine lt_of_le_of_ne ?_ borel_upperVietoris_ne_borel_fell_nat.symm
  rw [ChabautyCloseds.borel_fell_eq_generateFrom_upperVietorisSubbasis ℕ,
    MeasurableSpace.generateFrom_le_iff]
  intro S hS
  obtain ⟨F, hF, rfl⟩ := ChabautyCloseds.mem_upperVietorisSubbasis.mp hS
  exact @MeasurableSpace.measurableSet_generateFrom _
    {s | IsOpen[ChabautyCloseds.upperVietorisTopology ℕ] s} _
    (ChabautyCloseds.isOpen_upperVietoris_chabautyMiss hF)

/-- **Sharp subbasis repair for Remark 1**: for every locally compact,
second-countable, Hausdorff space `E`, the Chabauty–Fell Borel $\sigma$-algebra coincides with the
$\sigma$-algebra generated by the upper Vietoris subbasis `upperVietorisSubbasis E`. -/
theorem borel_fell_eq_generateFrom_upperVietorisSubbasis_repair (E : Type*) [TopologicalSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E] :
    @borel (ChabautyCloseds E) ChabautyCloseds.instTopologicalSpace =
      MeasurableSpace.generateFrom (ChabautyCloseds.upperVietorisSubbasis E) :=
  ChabautyCloseds.borel_fell_eq_generateFrom_upperVietorisSubbasis E

/-- **Sharp compactness repair for Remark 1**: when `E` is compact,
second-countable, and Hausdorff, the Chabauty–Fell and upper Vietoris Borel $\sigma$-algebras
coincide. -/
theorem borel_fell_eq_borel_upperVietoris_of_compactSpace (E : Type*) [TopologicalSpace E]
    [CompactSpace E] [SecondCountableTopology E] [T2Space E] :
    @borel (ChabautyCloseds E) ChabautyCloseds.instTopologicalSpace =
      @borel (ChabautyCloseds E) (ChabautyCloseds.upperVietorisTopology E) :=
  ChabautyCloseds.borel_fell_eq_borel_upperVietoris E

end ItemB

end

end Papers.arxiv_2403_18798
