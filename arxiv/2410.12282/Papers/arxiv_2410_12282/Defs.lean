module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shripad Garge, Uday Bhaskar Sharma, "A
   Frobenius-Type Formula for Compact Lie Groups", arXiv:2410.12282,
   https://arxiv.org/abs/2410.12282. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.CommutingProbability
public import TauCeti.RepresentationTheory.Compact.Circle
public import TauCeti.RepresentationTheory.Compact.DegreeSum
public import TauCeti.RepresentationTheory.SU2.Exhaustion

import TauCeti.RepresentationTheory.Continuous.Intertwining
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Core Definitions for the Frobenius-Type Formula on Compact Lie Groups

Definitions of the commutator map, commutator fibers, commutator slices, finite commutator fiber
counts, commuting and commutator probabilities on compact groups, and normalized Frobenius
character sums over finite subsets of the unitary dual `TauCeti.IrrepClass ℂ G`, together with
canonical weight-bounded character sets for compact tori and `SU(2)`.

## Main declarations

* `Papers.«arxiv-2410.12282».commutatorMap`: the commutator map `(x, y) ↦ ⁅x, y⁆` on `G × G`.
* `Papers.«arxiv-2410.12282».commutatorFiber`: the commutator fiber `commutatorMap G ⁻¹' {g}`.
* `Papers.«arxiv-2410.12282».commutatorSlice`: the commutator slice `{y : G | ⁅x, y⁆ = g}`.
* `Papers.«arxiv-2410.12282».commutatorCount`: cardinality of `commutatorFiber G g` for finite `G`.
* `Papers.«arxiv-2410.12282».commutatorProb`, `Papers.«arxiv-2410.12282».commutingProb`:
  normalized product Haar measure of `commutatorFiber G g` and `commutatorFiber G 1`.
* `Papers.«arxiv-2410.12282».frobeniusCharSum`: normalized Frobenius character sum
  `∑ i ∈ S, χ_i(g) / χ_i(1)` over a finite subset `S` of `TauCeti.IrrepClass ℂ G`.
* `Papers.«arxiv-2410.12282».irrepClassFinset`: canonical `Finset (TauCeti.IrrepClass ℂ G)`
  for a finite `T1` topological group `G`.
* `Papers.arxiv_2410_12282.torusIrrepBall`, `Papers.arxiv_2410_12282.torusIrrepL1Ball`,
  `Papers.arxiv_2410_12282.su2IrrepBall`: canonical `ℓ^∞` and `ℓ¹` weight-bounded irreducible
  character sets `Irr(T)_n` and `Irr(SU(2))_n`.
* `Papers.arxiv_2410_12282.infinite_setOf_sum_le_compactTorus`: witness that literal signed
  weight-sum bounds `{m : Fin k → ℤ | ∑ j, m j ≤ n}` are infinite for `0 < k`.

## Source correspondence

* `main.tex` (`arXiv:2410.12282v1`):
  * Section 1 (`lines 77–114`): `commutatorMap`, `commutatorFiber`, `frobeniusCharSum`.
  * Section 2 (`lines 164–170`): `commutatorCount`.
  * Section 3 (`lines 280–321`): `torusIrrepBall`, `torusIrrepL1Ball`, `su2IrrepBall`.
  * Section 5 (`lines 481–483`): `commutatorSlice`.
  * Section 6 (`lines 534–561`): `commutingProb`, `commutatorProb`.

-/

public section

namespace Papers.arxiv_2410_12282

open Function MeasureTheory TauCeti
open scoped commutatorElement

section CommutatorDefinitions

variable (G : Type*) [Group G]

/-- The commutator map `α : G × G → G` sending `(x, y)` to `⁅x, y⁆ = x * y * x⁻¹ * y⁻¹`. -/
def commutatorMap : G × G → G := fun p ↦ ⁅p.1, p.2⁆

/-- Definitional unfolding of `commutatorMap`. -/
theorem commutatorMap_def : commutatorMap G = fun p : G × G ↦ ⁅p.1, p.2⁆ := by rfl

/-- Pointwise evaluation of `commutatorMap`. -/
@[simp, grind =]
theorem commutatorMap_apply (p : G × G) : commutatorMap G p = ⁅p.1, p.2⁆ := by rfl

/-- The commutator fiber `α⁻¹(g) = {(x, y) ∈ G × G | ⁅x, y⁆ = g}`. -/
def commutatorFiber (g : G) : Set (G × G) := commutatorMap G ⁻¹' {g}

/-- Definitional unfolding of `commutatorFiber`. -/
theorem commutatorFiber_def (g : G) :
    commutatorFiber G g = {p : G × G | ⁅p.1, p.2⁆ = g} := by rfl

/-- Membership characterization for `commutatorFiber`. -/
@[simp, grind =]
theorem mem_commutatorFiber_iff {g : G} {p : G × G} :
    p ∈ commutatorFiber G g ↔ ⁅p.1, p.2⁆ = g := by
  rw [commutatorFiber_def]
  rfl

/-- The commutator fiber at `1 : G` is the set of commuting pairs `{(x, y) | Commute x y}`. -/
theorem commutatorFiber_one_eq_commutingPairs :
    commutatorFiber G 1 = {p : G × G | Commute p.1 p.2} := by
  ext p
  simp [commutatorElement_eq_one_iff_commute]

/-- Distinct elements of `G` have pairwise disjoint commutator fibers in `G × G`. -/
theorem pairwiseDisjoint_commutatorFiber :
    Pairwise (Disjoint on commutatorFiber G) := by
  intro g₁ g₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  exact hne (hp₁.symm.trans hp₂)

/-- The union of all commutator fibers covers `G × G`. -/
theorem iUnion_commutatorFiber : (⋃ g : G, commutatorFiber G g) = Set.univ := by
  ext p
  simp

/-- The commutator slice `Z_G^g(x) = {y ∈ G | ⁅x, y⁆ = g}` at `x : G`. -/
def commutatorSlice (g x : G) : Set G := {y : G | ⁅x, y⁆ = g}

/-- Definitional unfolding of `commutatorSlice`. -/
theorem commutatorSlice_def (g x : G) : commutatorSlice G g x = {y : G | ⁅x, y⁆ = g} := by rfl

/-- Membership characterization for `commutatorSlice`. -/
@[simp, grind =]
theorem mem_commutatorSlice_iff {g x y : G} :
    y ∈ commutatorSlice G g x ↔ ⁅x, y⁆ = g := by
  rw [commutatorSlice_def]
  rfl

/-- At `g = 1`, the commutator slice `Z_G^1(x)` coincides with the centralizer of `x`. -/
theorem commutatorSlice_one_eq_centralizer (x : G) :
    commutatorSlice G 1 x = (Subgroup.centralizer ({x} : Set G) : Set G) := by
  ext y
  simp only [mem_commutatorSlice_iff, commutatorElement_eq_one_iff_mul_comm, SetLike.mem_coe,
    Subgroup.mem_centralizer_iff, Set.mem_singleton_iff]
  exact ⟨fun h _ hz ↦ hz ▸ h, fun h ↦ h x rfl⟩

/-- The cardinality `f(g) = |{(x, y) ∈ G × G | ⁅x, y⁆ = g}|` of the commutator fiber at `g`. -/
noncomputable def commutatorCount (g : G) : ℕ := Nat.card (commutatorFiber G g)

/-- Definitional unfolding of `commutatorCount`. -/
theorem commutatorCount_def (g : G) :
    commutatorCount G g = Nat.card (commutatorFiber G g) := by rfl

end CommutatorDefinitions

section TopologicalCommutator

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The commutator map `(x, y) ↦ ⁅x, y⁆` is continuous on a topological group. -/
@[fun_prop]
theorem continuous_commutatorMap : Continuous (commutatorMap G) := by
  change Continuous fun p : G × G ↦ p.1 * p.2 * p.1⁻¹ * p.2⁻¹
  fun_prop

/-- The commutator map is Borel measurable on a second-countable topological group. -/
theorem measurable_commutatorMap [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] :
    Measurable (commutatorMap G) :=
  (continuous_commutatorMap (G := G)).measurable

/-- In a `T1` topological group, every commutator fiber `commutatorFiber G g` is closed. -/
theorem isClosed_commutatorFiber [T1Space G] (g : G) : IsClosed (commutatorFiber G g) := by
  rw [commutatorFiber_def]
  exact isClosed_singleton.preimage (continuous_commutatorMap (G := G))

/-- In a second-countable `T1` topological group with Borel σ-algebra, every commutator fiber is
measurable. -/
theorem measurableSet_commutatorFiber [T1Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (g : G) :
    MeasurableSet (commutatorFiber G g) :=
  (isClosed_commutatorFiber g).measurableSet

/-- In a `T1` topological group, every commutator slice `commutatorSlice G g x` is closed. -/
theorem isClosed_commutatorSlice [T1Space G] (g x : G) : IsClosed (commutatorSlice G g x) := by
  rw [commutatorSlice_def]
  have hcont : Continuous fun y : G ↦ ⁅x, y⁆ := by
    change Continuous fun y : G ↦ x * y * x⁻¹ * y⁻¹
    fun_prop
  exact isClosed_singleton.preimage hcont

/-- In a `T1` topological group with Borel σ-algebra, every commutator slice is measurable. -/
theorem measurableSet_commutatorSlice [T1Space G] [MeasurableSpace G] [BorelSpace G] (g x : G) :
    MeasurableSet (commutatorSlice G g x) :=
  (isClosed_commutatorSlice g x).measurableSet

end TopologicalCommutator

section CommutatorProbability

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The commutator probability `Pr_G(g) = (μ × μ)(α⁻¹(g))` of `g : G` on a compact group `G`
equipped with normalized Haar measure `TauCeti.haarProb G`. -/
noncomputable def commutatorProb (g : G) : ℝ :=
  ((haarProb G).prod (haarProb G)).real (commutatorFiber G g)

/-- Definitional unfolding of `commutatorProb`. -/
theorem commutatorProb_def (g : G) :
    commutatorProb G g = ((haarProb G).prod (haarProb G)).real (commutatorFiber G g) := by rfl

/-- The commuting probability `Pr(G) = Pr_G(1)` of a compact group `G`. -/
noncomputable def commutingProb : ℝ := commutatorProb G 1

/-- Definitional unfolding of `commutingProb`. -/
theorem commutingProb_def : commutingProb G = commutatorProb G 1 := by rfl

/-- Commutator probability is always nonnegative. -/
theorem commutatorProb_nonneg (g : G) : 0 ≤ commutatorProb G g := by
  rw [commutatorProb_def]
  exact measureReal_nonneg

/-- Commutator probability is at most `1`. -/
theorem commutatorProb_le_one (g : G) : commutatorProb G g ≤ 1 := by
  rw [commutatorProb_def]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

variable {G}

/-- For a finite discrete group `G`, `commutatorProb G g = |α⁻¹(g)| / |G|²`. -/
theorem commutatorProb_eq_card_div_sq [Finite G] [DiscreteTopology G] (g : G) :
    commutatorProb G g = (commutatorCount G g : ℝ) / (Nat.card G : ℝ) ^ 2 := by
  have hfin : Fintype G := Fintype.ofFinite G
  have hprod : (haarProb G).prod (haarProb G) = haarProb (G × G) :=
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure
      ((haarProb G).prod (haarProb G)) (haarProb (G × G))
  rw [commutatorProb_def, commutatorCount_def, hprod,
    haarProb_real_apply (G × G) (commutatorFiber G g),
    ← Nat.card_coe_set_eq, Nat.card_prod, Nat.cast_mul, sq]

/-- For a finite discrete group `G`, `commutingProb G` agrees with Mathlib's `commProb G`. -/
theorem commutingProb_eq_commProb [Finite G] [DiscreteTopology G] :
    commutingProb G = (commProb G : ℝ) := by
  have hfin : Fintype G := Fintype.ofFinite G
  rw [commutingProb_def, commutatorProb_eq_card_div_sq, commutatorCount_def,
    commutatorFiber_one_eq_commutingPairs, commProb_def]
  push_cast
  rfl

end CommutatorProbability

section FrobeniusCharacterSum

/-- Normalized Frobenius character sum `∑ i ∈ S, χ_i(g) / χ_i(1)` over a finite subset `S` of
unitary equivalence classes `TauCeti.IrrepClass ℂ G`. -/
noncomputable def frobeniusCharSum {G : Type*} [Group G] [TopologicalSpace G]
    (S : Finset (IrrepClass ℂ G)) (g : G) : ℂ :=
  ∑ i ∈ S,
    ContRepresentation.character (IrrepClass.model i).rep
      (IrrepClass.model i).continuous_rep g /
    ((IrrepClass.model i).dim : ℂ)

/-- Definitional unfolding of `frobeniusCharSum`. -/
theorem frobeniusCharSum_def {G : Type*} [Group G] [TopologicalSpace G]
    (S : Finset (IrrepClass ℂ G)) (g : G) :
    frobeniusCharSum S g =
      ∑ i ∈ S,
        ContRepresentation.character (IrrepClass.model i).rep
          (IrrepClass.model i).continuous_rep g /
        ((IrrepClass.model i).dim : ℂ) := by rfl

/-- At `g = 1`, each normalized character summand `χ_i(1) / χ_i(1)` equals `1`. -/
theorem character_irrepClass_model_one {G : Type*} [Group G] [TopologicalSpace G]
    (i : IrrepClass ℂ G) :
    ContRepresentation.character (IrrepClass.model i).rep
      (IrrepClass.model i).continuous_rep 1 = ((IrrepClass.model i).dim : ℂ) := by
  rw [ContRepresentation.coe_character, Representation.char_one, finrank_euclideanSpace,
    Fintype.card_fin]

/-- At `g = 1`, `frobeniusCharSum S 1` equals the cardinality `S.card`. -/
@[simp]
theorem frobeniusCharSum_one {G : Type*} [Group G] [TopologicalSpace G]
    (S : Finset (IrrepClass ℂ G)) :
    frobeniusCharSum S 1 = (S.card : ℂ) := by
  rw [frobeniusCharSum_def]
  have hterm : ∀ i ∈ S,
      ContRepresentation.character (IrrepClass.model i).rep
        (IrrepClass.model i).continuous_rep 1 /
      ((IrrepClass.model i).dim : ℂ) = 1 := fun i _ ↦ by
    have hpos : ((IrrepClass.model i).dim : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (IrrepClass.model i).dim_pos.ne'
    rw [character_irrepClass_model_one, div_self hpos]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Triangle-inequality bound `‖frobeniusCharSum S g‖ ≤ S.card` for unitary representations. -/
theorem norm_frobeniusCharSum_le {G : Type*} [Group G] [TopologicalSpace G]
    (S : Finset (IrrepClass ℂ G)) (g : G) :
    ‖frobeniusCharSum S g‖ ≤ (S.card : ℝ) := by
  rw [frobeniusCharSum_def]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ S,
      ‖ContRepresentation.character (IrrepClass.model i).rep
          (IrrepClass.model i).continuous_rep g /
        ((IrrepClass.model i).dim : ℂ)‖ ≤ 1 := fun i _ ↦ by
    rw [norm_div, Complex.norm_natCast]
    have hd_pos : (0 : ℝ) < (IrrepClass.model i).dim :=
      Nat.cast_pos.mpr (IrrepClass.model i).dim_pos
    rw [div_le_one hd_pos]
    have hb := ContRepresentation.norm_character_apply_le
      (IrrepClass.model i).rep (IrrepClass.model i).continuous_rep
      (IrrepClass.model i).isUnitary g
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using hb
  exact (Finset.sum_le_sum hterm).trans (by simp)

private lemma discreteTopology_of_finite_t1_defs (X : Type*) [Finite X] [TopologicalSpace X]
    [T1Space X] : DiscreteTopology X :=
  discreteTopology_iff_forall_isOpen.mpr fun s ↦ compl_compl s ▸ sᶜ.toFinite.isClosed.isOpen_compl

/-- Canonical finite set of all irreducible unitary representation classes `IrrepClass ℂ G` for a
finite `T1` topological group `G`, constructed via `TauCeti.finite_irrepClass`. -/
noncomputable def irrepClassFinset (G : Type*) [Group G] [Finite G] [TopologicalSpace G]
    [T1Space G] : Finset (IrrepClass ℂ G) := by
  have _ := discreteTopology_of_finite_t1_defs G
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : Finite (IrrepClass ℂ G) := TauCeti.finite_irrepClass ℂ G
  exact (Set.finite_univ : (Set.univ : Set (IrrepClass ℂ G)).Finite).toFinset

/-- Every `i : IrrepClass ℂ G` belongs to `irrepClassFinset G`. -/
@[simp]
theorem mem_irrepClassFinset {G : Type*} [Group G] [Finite G] [TopologicalSpace G] [T1Space G]
    (i : IrrepClass ℂ G) : i ∈ irrepClassFinset G := by
  simp [irrepClassFinset]

/-- Coercion of `irrepClassFinset G` to `Set` is `Set.univ`. -/
@[simp]
theorem coe_irrepClassFinset (G : Type*) [Group G] [Finite G] [TopologicalSpace G] [T1Space G] :
    (irrepClassFinset G : Set (IrrepClass ℂ G)) = Set.univ := by
  ext i
  simp

/-- Cardinality of `irrepClassFinset G` equals `Nat.card (IrrepClass ℂ G)`. -/
@[simp]
theorem card_irrepClassFinset (G : Type*) [Group G] [Finite G] [TopologicalSpace G] [T1Space G] :
    (irrepClassFinset G).card = Nat.card (IrrepClass ℂ G) := by
  have _ : Finite (IrrepClass ℂ G) := by
    have _ := discreteTopology_of_finite_t1_defs G
    let _ : MeasurableSpace G := borel G
    have _ : BorelSpace G := ⟨rfl⟩
    exact TauCeti.finite_irrepClass ℂ G
  let _ : Fintype (IrrepClass ℂ G) := Fintype.ofFinite _
  have heq : irrepClassFinset G = Finset.univ := Finset.ext fun _ ↦ by simp
  rw [heq, Finset.card_univ, Nat.card_eq_fintype_card]

end FrobeniusCharacterSum

section TorusAndSU2IrrepBalls

/-- Standard `k`-dimensional compact torus `(ℝ / ℤ)^k` in multiplicative form. -/
abbrev CompactTorus (k : ℕ) : Type :=
  Fin k → Multiplicative (AddCircle (1 : ℝ))

private noncomputable def congrToRepEquiv {𝕜 G V W : Type*}
    [NontriviallyNormedField 𝕜] [Monoid G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (e : V ≃L[𝕜] W) (π : ContRepresentation 𝕜 G V) :
    π.toRepresentation.Equiv (ContinuousLinearEquiv.congr e π).toRepresentation :=
  let φ := π.congrEquiv e
  Representation.Equiv.mk φ.toContinuousLinearEquiv.toLinearEquiv fun g ↦
    LinearMap.ext fun v ↦ congr($(φ.isIntertwining g) v)

/-- Two unitary equivalence classes in `IrrepClass ℂ G` coincide whenever their chosen models are
algebraically equivalent representations. -/
theorem irrepClass_eq_of_nonempty_repEquiv {G : Type*} [Group G] [TopologicalSpace G]
    {i j : IrrepClass ℂ G}
    (h : Nonempty ((IrrepClass.model i).rep.toRepresentation.Equiv
      (IrrepClass.model j).rep.toRepresentation)) :
    i = j := by
  by_contra hne
  have hcont : Nonempty (_root_.ContRepresentation.Equiv
      (IrrepClass.model i).rep (IrrepClass.model j).rep) :=
    ContRepresentation.nonempty_equiv_iff.mpr h
  exact ((isIrrepSkeleton_model ℂ G).pairwise_isEmpty_equiv hne).false hcont.some

private lemma fourier_add_apply (n : ℤ) (x y : AddCircle (1 : ℝ)) :
    fourier (T := (1 : ℝ)) n (x + y) =
      fourier (T := (1 : ℝ)) n x * fourier (T := (1 : ℝ)) n y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- The `m`-indexed 1-dimensional Fourier character representation of `CompactTorus k` on `ℂ`. -/
noncomputable def torusFourierRep (k : ℕ) (m : Fin k → ℤ) :
    ContRepresentation ℂ (CompactTorus k) ℂ :=
  .ofMonoidHom
    { toFun := fun t ↦
        (∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j))) •
          (1 : ℂ →L[ℂ] ℂ)
      map_one' := ContinuousLinearMap.ext fun z ↦ by simp
      map_mul' := fun t₁ t₂ ↦ ContinuousLinearMap.ext fun z ↦ by
        simp only [Pi.mul_apply, toAdd_mul, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, smul_eq_mul]
        have hprod :
            (∏ j : Fin k, fourier (T := (1 : ℝ)) (m j)
              (Multiplicative.toAdd (t₁ j) + Multiplicative.toAdd (t₂ j))) =
            (∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t₁ j))) *
              ∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t₂ j)) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ fourier_add_apply (m j) _ _
        rw [hprod]
        ring }

/-- Pointwise action of `torusFourierRep k m`. -/
@[simp, grind =]
theorem torusFourierRep_apply (k : ℕ) (m : Fin k → ℤ) (t : CompactTorus k) (z : ℂ) :
    torusFourierRep k m t z =
      (∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j))) * z := by rfl

/-- Continuity of `torusFourierRep k m`. -/
theorem continuous_torusFourierRep (k : ℕ) (m : Fin k → ℤ) :
    Continuous (torusFourierRep k m) := by
  have heq : ⇑(torusFourierRep k m) = fun t : CompactTorus k ↦
      (∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j))) •
        (1 : ℂ →L[ℂ] ℂ) := by rfl
  have hprod : Continuous fun t : CompactTorus k ↦
      ∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j)) := by
    refine continuous_finsetProd Finset.univ fun j _ ↦ ?_
    have hj : Continuous fun t : CompactTorus k ↦ Multiplicative.toAdd (t j) :=
      continuous_toAdd.comp ((continuous_pi_iff.mp continuous_id) j)
    exact (fourier (T := (1 : ℝ)) (m j)).continuous.comp hj
  rw [heq]
  exact hprod.smul continuous_const

/-- Unitarity of `torusFourierRep k m`. -/
theorem isUnitary_torusFourierRep (k : ℕ) (m : Fin k → ℤ) :
    ContRepresentation.IsUnitary (torusFourierRep k m) := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro t z
  rw [torusFourierRep_apply, norm_mul, norm_prod]
  have h1 : ∏ j : Fin k, ‖fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j))‖ = 1 :=
    Finset.prod_eq_one fun j _ ↦ by rw [fourier_apply, Circle.norm_coe]
  rw [h1, one_mul]

/-- Irreducibility of the 1-dimensional representation `torusFourierRep k m`. -/
theorem isIrreducible_torusFourierRep (k : ℕ) (m : Fin k → ℤ) :
    Representation.IsIrreducible (torusFourierRep k m).toRepresentation := by
  have hlin : (torusFourierRep k m).toRepresentation =
      Representation.ofLinearCharacter
        { toFun := fun t ↦ Units.mk0
            (∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j)))
            (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
              rw [fourier_apply]; exact Circle.coe_ne_zero _)
          map_one' := Units.ext (by simp)
          map_mul' := fun t₁ t₂ ↦ Units.ext (by
            simp only [Units.val_mk0, Units.val_mul, Pi.mul_apply, toAdd_mul]
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun j _ ↦ fourier_add_apply (m j) _ _) } :=
    MonoidHom.ext fun t ↦ LinearMap.ext fun z ↦ by
      change torusFourierRep k m t z = _
      simp [Representation.ofLinearCharacter_apply]
  rw [hlin]
  infer_instance

/-- Standard 1-dimensional `IrrepModel` on `EuclideanSpace ℂ (Fin 1)` for `torusFourierRep k m`. -/
@[expose] noncomputable def torusIrrepModel (k : ℕ) (m : Fin k → ℤ) :
    IrrepModel ℂ (CompactTorus k) where
  dim := 1
  rep := ContinuousLinearEquiv.congr IrrepModel.oneDimensionalEquiv.toContinuousLinearEquiv
    (torusFourierRep k m)
  continuous_rep :=
    ContinuousLinearEquiv.continuous_congr _ (continuous_torusFourierRep k m)
  isUnitary :=
    (isUnitary_torusFourierRep k m).congr IrrepModel.oneDimensionalEquiv
  isIrreducible :=
    ContinuousLinearEquiv.isIrreducible_congr _ (isIrreducible_torusFourierRep k m)

/-- Existence of a class in `IrrepClass ℂ (CompactTorus k)` matching `torusIrrepModel k m`. -/
theorem exists_irrepClass_torus (k : ℕ) (m : Fin k → ℤ) :
    ∃ (i : IrrepClass ℂ (CompactTorus k))
      (e : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (IrrepClass.model i).dim)),
      ContinuousLinearEquiv.congr e.toContinuousLinearEquiv (torusIrrepModel k m).rep =
        (IrrepClass.model i).rep :=
  (isIrrepSkeleton_model ℂ (CompactTorus k)).exists_congr_eq 1
    (torusIrrepModel k m).rep (torusIrrepModel k m).continuous_rep
    (torusIrrepModel k m).isUnitary (torusIrrepModel k m).isIrreducible

/-- Unitary equivalence class of `torusIrrepModel k m` in `IrrepClass ℂ (CompactTorus k)`. -/
noncomputable def torusIrrepClass (k : ℕ) (m : Fin k → ℤ) : IrrepClass ℂ (CompactTorus k) :=
  (exists_irrepClass_torus k m).choose

/-- The character of `IrrepClass.model (torusIrrepClass k m)` evaluates at `t` to
`∏ j, fourier (m j) (t j)`. -/
theorem character_torusIrrepClass_apply (k : ℕ) (m : Fin k → ℤ) (t : CompactTorus k) :
    ContRepresentation.character (IrrepClass.model (torusIrrepClass k m)).rep
      (IrrepClass.model (torusIrrepClass k m)).continuous_rep t =
      ∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j)) := by
  obtain ⟨e, he⟩ := (exists_irrepClass_torus k m).choose_spec
  have h1 : ContRepresentation.character (IrrepClass.model (torusIrrepClass k m)).rep
      (IrrepClass.model (torusIrrepClass k m)).continuous_rep t =
      ContRepresentation.character (torusIrrepModel k m).rep
        (torusIrrepModel k m).continuous_rep t := by
    rw [ContRepresentation.coe_character, ContRepresentation.coe_character]
    have heq : (torusIrrepModel k m).rep.toRepresentation.Equiv
        (IrrepClass.model (torusIrrepClass k m)).rep.toRepresentation := by
      have hcongr := congrToRepEquiv e.toContinuousLinearEquiv (torusIrrepModel k m).rep
      rwa [he] at hcongr
    exact (congrFun (Representation.char_iso heq) t).symm
  have h2 : ContRepresentation.character (torusIrrepModel k m).rep
      (torusIrrepModel k m).continuous_rep t =
      ContRepresentation.character (torusFourierRep k m) (continuous_torusFourierRep k m) t := by
    rw [ContRepresentation.coe_character, ContRepresentation.coe_character]
    have heq : (torusFourierRep k m).toRepresentation.Equiv
        (torusIrrepModel k m).rep.toRepresentation :=
      congrToRepEquiv IrrepModel.oneDimensionalEquiv.toContinuousLinearEquiv (torusFourierRep k m)
    exact (congrFun (Representation.char_iso heq) t).symm
  rw [h1, h2, ContRepresentation.character_apply]
  have hlin : (torusFourierRep k m t : ℂ →ₗ[ℂ] ℂ) =
      (∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j))) • LinearMap.id :=
    LinearMap.ext fun z ↦ by simp
  rw [hlin, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- Every `torusIrrepClass k m` has representation dimension `1`. -/
@[simp]
theorem dim_torusIrrepClass (k : ℕ) (m : Fin k → ℤ) :
    (IrrepClass.model (torusIrrepClass k m)).dim = 1 := by
  have hc := character_irrepClass_model_one (torusIrrepClass k m)
  rw [character_torusIrrepClass_apply] at hc
  have h1 : (∏ j : Fin k, fourier (T := (1 : ℝ)) (m j)
      (Multiplicative.toAdd ((1 : CompactTorus k) j))) = 1 := by simp
  rw [h1] at hc
  exact_mod_cast hc.symm

/-- Injectivity of `m ↦ torusIrrepClass k m` on `Fin k → ℤ`. -/
theorem torusIrrepClass_injective (k : ℕ) : Function.Injective (torusIrrepClass k) := by
  intro m₁ m₂ h
  ext j
  have hchar : ∀ (m : Fin k → ℤ) (x : AddCircle (1 : ℝ)),
      ContRepresentation.character (IrrepClass.model (torusIrrepClass k m)).rep
        (IrrepClass.model (torusIrrepClass k m)).continuous_rep
        (Pi.mulSingle j (Multiplicative.ofAdd x)) = fourier (T := (1 : ℝ)) (m j) x := by
    intro m x
    rw [character_torusIrrepClass_apply]
    have hprod : ∀ l ∈ (Finset.univ : Finset (Fin k)), l ≠ j →
        fourier (T := (1 : ℝ)) (m l) (Multiplicative.toAdd
          ((Pi.mulSingle j (Multiplicative.ofAdd x) : CompactTorus k) l)) = 1 := by
      intro l _ hlj
      simp [Pi.mulSingle_eq_of_ne hlj]
    rw [Finset.prod_eq_single j hprod (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp
  have hf : fourier (T := (1 : ℝ)) (m₁ j) = fourier (T := (1 : ℝ)) (m₂ j) := by
    ext x
    have hx := congrArg (fun c ↦
      ContRepresentation.character (IrrepClass.model c).rep (IrrepClass.model c).continuous_rep
        (Pi.mulSingle j (Multiplicative.ofAdd x))) h
    simpa only [hchar] using hx
  exact fourier_injective (T := (1 : ℝ)) one_ne_zero hf

/-- The weight box `{m : Fin k → ℤ | ∀ j, |m j| ≤ n}` as a `Finset`. -/
def torusWeightBox (k n : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)

/-- Definitional unfolding of `torusWeightBox`. -/
theorem torusWeightBox_def (k n : ℕ) :
    torusWeightBox k n = Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
  rfl

/-- Membership characterization for `torusWeightBox`. -/
@[simp, grind =]
theorem mem_torusWeightBox_iff {k n : ℕ} {m : Fin k → ℤ} :
    m ∈ torusWeightBox k n ↔ ∀ j : Fin k, |m j| ≤ (n : ℤ) := by
  simp only [torusWeightBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

/-- Cardinality `|torusWeightBox k n| = (2 * n + 1) ^ k`. -/
@[simp]
theorem card_torusWeightBox (k n : ℕ) : (torusWeightBox k n).card = (2 * n + 1) ^ k := by
  rw [torusWeightBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

/-- The finite set `Irr(T)_n` of irreducible unitary representations of `CompactTorus k`
with weight coordinates `|m_j| ≤ n`. -/
noncomputable def torusIrrepBall (k n : ℕ) : Finset (IrrepClass ℂ (CompactTorus k)) :=
  (torusWeightBox k n).map ⟨torusIrrepClass k, torusIrrepClass_injective k⟩

/-- Definitional unfolding of `torusIrrepBall`. -/
theorem torusIrrepBall_def (k n : ℕ) :
    torusIrrepBall k n =
      (torusWeightBox k n).map ⟨torusIrrepClass k, torusIrrepClass_injective k⟩ := by rfl

/-- Membership characterization for `torusIrrepBall`. -/
@[simp]
theorem mem_torusIrrepBall_iff {k n : ℕ} {i : IrrepClass ℂ (CompactTorus k)} :
    i ∈ torusIrrepBall k n ↔ ∃ m ∈ torusWeightBox k n, torusIrrepClass k m = i := by
  rw [torusIrrepBall_def, Finset.mem_map]
  rfl

/-- Explicit evaluation of `frobeniusCharSum (torusIrrepBall k n) t`. -/
theorem frobeniusCharSum_torusIrrepBall (k n : ℕ) (t : CompactTorus k) :
    frobeniusCharSum (torusIrrepBall k n) t =
      ∑ m ∈ torusWeightBox k n,
        ∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j)) := by
  rw [frobeniusCharSum_def, torusIrrepBall_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, character_torusIrrepClass_apply, dim_torusIrrepClass,
    Nat.cast_one, div_one]

/-- Cardinality `|Irr(T)_n| = (2 * n + 1) ^ k`. -/
@[simp]
theorem card_torusIrrepBall (k n : ℕ) : (torusIrrepBall k n).card = (2 * n + 1) ^ k := by
  rw [torusIrrepBall, Finset.card_map, card_torusWeightBox]

/-- The `ℓ¹` weight-sum ball `{m : Fin k → ℤ | ∑ j, |m j| ≤ n}` as a `Finset`. -/
def torusWeightL1Ball (k n : ℕ) : Finset (Fin k → ℤ) :=
  (torusWeightBox k n).filter (fun m ↦ (∑ j : Fin k, |m j|) ≤ (n : ℤ))

/-- Definitional unfolding of `torusWeightL1Ball`. -/
theorem torusWeightL1Ball_def (k n : ℕ) :
    torusWeightL1Ball k n =
      (torusWeightBox k n).filter (fun m ↦ (∑ j : Fin k, |m j|) ≤ (n : ℤ)) := by
  rfl

/-- Membership characterization for `torusWeightL1Ball`. -/
@[simp, grind =]
theorem mem_torusWeightL1Ball_iff {k n : ℕ} {m : Fin k → ℤ} :
    m ∈ torusWeightL1Ball k n ↔ (∑ j : Fin k, |m j|) ≤ (n : ℤ) := by
  simp only [torusWeightL1Ball, Finset.mem_filter, mem_torusWeightBox_iff, and_iff_right_iff_imp]
  intro hm j
  exact (Finset.single_le_sum (f := fun l ↦ |m l|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ j)).trans hm

/-- Every weight in the `ℓ¹` ball `torusWeightL1Ball k n` lies in the `ℓ^∞` box
`torusWeightBox k n`. -/
theorem torusWeightL1Ball_subset_torusWeightBox (k n : ℕ) :
    torusWeightL1Ball k n ⊆ torusWeightBox k n :=
  Finset.filter_subset _ _

/-- The `ℓ^∞` box of radius `n / k` sits inside the `ℓ¹` ball of radius `n`. -/
theorem torusWeightBox_div_subset_torusWeightL1Ball (k n : ℕ) :
    torusWeightBox k (n / k) ⊆ torusWeightL1Ball k n := by
  intro m hm
  rw [mem_torusWeightBox_iff] at hm
  rw [mem_torusWeightL1Ball_iff]
  calc (∑ j : Fin k, |m j|)
      ≤ ∑ _j : Fin k, ((n / k : ℕ) : ℤ) := Finset.sum_le_sum fun j _ ↦ hm j
    _ = ((k * (n / k) : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    _ ≤ (n : ℤ) := Int.ofNat_le.mpr (Nat.mul_div_le n k)

/-- The zero weight belongs to `torusWeightL1Ball k n`. -/
theorem zero_mem_torusWeightL1Ball (k n : ℕ) : (0 : Fin k → ℤ) ∈ torusWeightL1Ball k n := by
  simp

/-- The finite set `Irr(T)_n^{ℓ¹}` of irreducible unitary representations of `CompactTorus k`
with `ℓ¹` weight-sum `∑ j, |m_j| ≤ n`. -/
noncomputable def torusIrrepL1Ball (k n : ℕ) : Finset (IrrepClass ℂ (CompactTorus k)) :=
  (torusWeightL1Ball k n).map ⟨torusIrrepClass k, torusIrrepClass_injective k⟩

/-- Definitional unfolding of `torusIrrepL1Ball`. -/
theorem torusIrrepL1Ball_def (k n : ℕ) :
    torusIrrepL1Ball k n =
      (torusWeightL1Ball k n).map ⟨torusIrrepClass k, torusIrrepClass_injective k⟩ := by rfl

/-- Membership characterization for `torusIrrepL1Ball`. -/
@[simp]
theorem mem_torusIrrepL1Ball_iff {k n : ℕ} {i : IrrepClass ℂ (CompactTorus k)} :
    i ∈ torusIrrepL1Ball k n ↔ ∃ m ∈ torusWeightL1Ball k n, torusIrrepClass k m = i := by
  rw [torusIrrepL1Ball_def, Finset.mem_map]
  rfl

/-- Explicit evaluation of `frobeniusCharSum (torusIrrepL1Ball k n) t`. -/
theorem frobeniusCharSum_torusIrrepL1Ball (k n : ℕ) (t : CompactTorus k) :
    frobeniusCharSum (torusIrrepL1Ball k n) t =
      ∑ m ∈ torusWeightL1Ball k n,
        ∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j)) := by
  rw [frobeniusCharSum_def, torusIrrepL1Ball_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, character_torusIrrepClass_apply, dim_torusIrrepClass,
    Nat.cast_one, div_one]

/-- Cardinality of `torusIrrepL1Ball k n` equals `(torusWeightL1Ball k n).card`. -/
theorem card_torusIrrepL1Ball (k n : ℕ) :
    (torusIrrepL1Ball k n).card = (torusWeightL1Ball k n).card := by
  rw [torusIrrepL1Ball, Finset.card_map]

/-- `torusIrrepL1Ball k n` is always nonempty. -/
theorem card_torusIrrepL1Ball_pos (k n : ℕ) : 0 < (torusIrrepL1Ball k n).card := by
  rw [card_torusIrrepL1Ball]
  exact Finset.card_pos.mpr ⟨0, zero_mem_torusWeightL1Ball k n⟩

/-- On any positive-dimensional torus `CompactTorus k` (`0 < k`), the literal signed weight-sum
locus `{m : Fin k → ℤ | ∑ j, m j ≤ n}` is infinite (unlike `torusWeightBox` and
`torusWeightL1Ball`). -/
theorem infinite_setOf_sum_le_compactTorus {k : ℕ} (hk : 0 < k) (n : ℤ) :
    {m : Fin k → ℤ | (∑ j : Fin k, m j) ≤ n}.Infinite := by
  let j₀ : Fin k := ⟨0, hk⟩
  let f : ℕ → (Fin k → ℤ) := fun t j ↦ if j = j₀ then n - (t : ℤ) else 0
  have hinj : Function.Injective f := fun t₁ t₂ h ↦ by
    have h0 : n - (t₁ : ℤ) = n - (t₂ : ℤ) := by simpa [f] using congrFun h j₀
    omega
  refine Set.infinite_of_injective_forall_mem hinj fun t ↦ ?_
  change (∑ j : Fin k, f t j) ≤ n
  rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [f, hj])
    (fun h ↦ absurd (Finset.mem_univ j₀) h)]
  simp only [f, ↓reduceIte]
  omega

/-- Standard unitary `IrrepModel` for the `m`-th symmetric power representation of `SU(2)`. -/
@[expose] noncomputable def su2IrrepModel (m : ℕ) : IrrepModel ℂ SU2 := by
  have hunit := ContRepresentation.exists_isUnitary_congr
    (SU2.symPowerModel m) (SU2.continuous_symPowerModel m)
  let e : EuclideanSpace ℂ (Fin (m + 1)) ≃L[ℂ] EuclideanSpace ℂ (Fin (m + 1)) :=
    hunit.choose
  exact
    { dim := m + 1
      rep := ContinuousLinearEquiv.congr e (SU2.symPowerModel m)
      continuous_rep :=
        ContinuousLinearEquiv.continuous_congr e (SU2.continuous_symPowerModel m)
      isUnitary := hunit.choose_spec
      isIrreducible :=
        ContinuousLinearEquiv.isIrreducible_congr e (SU2.isIrreducible_symPowerModel m) }

/-- Existence of a class in `IrrepClass ℂ SU2` matching `su2IrrepModel m`. -/
theorem exists_irrepClass_su2 (m : ℕ) :
    ∃ (i : IrrepClass ℂ SU2)
      (e : EuclideanSpace ℂ (Fin (m + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (IrrepClass.model i).dim)),
      ContinuousLinearEquiv.congr e.toContinuousLinearEquiv (su2IrrepModel m).rep =
        (IrrepClass.model i).rep :=
  (isIrrepSkeleton_model ℂ SU2).exists_congr_eq (m + 1)
    (su2IrrepModel m).rep (su2IrrepModel m).continuous_rep
    (su2IrrepModel m).isUnitary (su2IrrepModel m).isIrreducible

/-- Unitary equivalence class of `su2IrrepModel m` in `IrrepClass ℂ SU2`. -/
noncomputable def su2IrrepClass (m : ℕ) : IrrepClass ℂ SU2 :=
  (exists_irrepClass_su2 m).choose

/-- The `m`-th symmetric power representation of `SU(2)` is equivalent to the model of
`su2IrrepClass m`. -/
theorem equiv_symPower_su2IrrepClass (m : ℕ) :
    Nonempty ((SU2.symPower m).Equiv
      (IrrepClass.model (su2IrrepClass m)).rep.toRepresentation) := by
  obtain ⟨e, he⟩ := (exists_irrepClass_su2 m).choose_spec
  have hunit := ContRepresentation.exists_isUnitary_congr
    (SU2.symPowerModel m) (SU2.continuous_symPowerModel m)
  have h1 : (SU2.symPowerModel m).toRepresentation.Equiv (su2IrrepModel m).rep.toRepresentation :=
    congrToRepEquiv hunit.choose (SU2.symPowerModel m)
  have h2 : (su2IrrepModel m).rep.toRepresentation.Equiv
      (IrrepClass.model (su2IrrepClass m)).rep.toRepresentation := by
    have hcongr := congrToRepEquiv e.toContinuousLinearEquiv (su2IrrepModel m).rep
    rwa [he] at hcongr
  exact ⟨(SU2.symPowerModelEquiv m).trans (h1.trans h2)⟩

/-- Every `su2IrrepClass m` has representation dimension `m + 1`. -/
@[simp]
theorem dim_su2IrrepClass (m : ℕ) : (IrrepClass.model (su2IrrepClass m)).dim = m + 1 := by
  obtain ⟨heq⟩ := equiv_symPower_su2IrrepClass m
  have hdim := ((SU2.symPowerModelEquiv m).toLinearEquiv.symm.trans heq.toLinearEquiv).finrank_eq
  simpa only [finrank_euclideanSpace, Fintype.card_fin] using hdim.symm

/-- Injectivity of `m ↦ su2IrrepClass m` on `ℕ`. -/
theorem su2IrrepClass_injective : Function.Injective su2IrrepClass := by
  intro m₁ m₂ h
  have h1 := equiv_symPower_su2IrrepClass m₁
  have h2 := equiv_symPower_su2IrrepClass m₂
  rw [h] at h1
  exact (SU2.existsUnique_nonempty_equiv_symPower
    (IrrepClass.model (su2IrrepClass m₂)).rep
    (IrrepClass.model (su2IrrepClass m₂)).continuous_rep
    (IrrepClass.model (su2IrrepClass m₂)).isIrreducible).unique h1 h2

/-- Surjectivity of `m ↦ su2IrrepClass m` onto `IrrepClass ℂ SU2`. -/
theorem su2IrrepClass_surjective : Function.Surjective su2IrrepClass := by
  intro i
  obtain ⟨m, ⟨hm⟩⟩ := SU2.exists_nonempty_equiv_symPower
    (IrrepClass.model i).rep (IrrepClass.model i).continuous_rep
    (IrrepClass.model i).isIrreducible
  obtain ⟨hsym⟩ := equiv_symPower_su2IrrepClass m
  exact ⟨m, irrepClass_eq_of_nonempty_repEquiv ⟨hsym.symm.trans hm⟩⟩

/-- The finite set `Irr(SU(2))_n = {0, 1, …, n}` of irreducible representations of `SU(2)`
of weight at most `n`. -/
noncomputable def su2IrrepBall (n : ℕ) : Finset (IrrepClass ℂ SU2) :=
  (Finset.range (n + 1)).map ⟨su2IrrepClass, su2IrrepClass_injective⟩

/-- Definitional unfolding of `su2IrrepBall`. -/
theorem su2IrrepBall_def (n : ℕ) :
    su2IrrepBall n =
      (Finset.range (n + 1)).map ⟨su2IrrepClass, su2IrrepClass_injective⟩ := by rfl

/-- Membership characterization for `su2IrrepBall`. -/
@[simp]
theorem mem_su2IrrepBall_iff {n : ℕ} {i : IrrepClass ℂ SU2} :
    i ∈ su2IrrepBall n ↔ ∃ m ≤ n, su2IrrepClass m = i := by
  rw [su2IrrepBall_def]
  simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk, Nat.lt_succ_iff]

/-- Cardinality `|Irr(SU(2))_n| = n + 1`. -/
@[simp]
theorem card_su2IrrepBall (n : ℕ) : (su2IrrepBall n).card = n + 1 := by
  rw [su2IrrepBall, Finset.card_map, Finset.card_range]

end TorusAndSU2IrrepBalls

end Papers.arxiv_2410_12282
