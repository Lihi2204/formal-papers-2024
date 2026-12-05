module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Martyn, "The discrete charm of
   iterated function systems. A computer scientist's perspective on approximation of IFS
   invariant sets and measures", arXiv:2410.15139, https://arxiv.org/abs/2410.15139v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15139.DiscreteIFS
public import Papers.arxiv_2410_15139.EuclideanContractivity
public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.Probability.MarkovChain.Examples.Cycle
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.MarkovChain.Stationary

import TauCeti.Probability.Kernel.ClosedClass.Invariance
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.ClosedClass
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Recurrence

/-!
# DIFS Remarks 6.1, 6.2, and General Stationary Decomposition

Formalization of Remark 6.1 (`main.tex` lines 735–737), Remark 6.2 (`\label{rem_ergodic}`,
`main.tex` lines 844–850), and the full countable convex-combination decomposition of stationary
probability measures in Corollary 6.5(c) (`Eq. (6.5)`, `main.tex` lines 815–824) of Tomasz Martyn,
*"The discrete charm of iterated function systems. A computer scientist's perspective on
approximation of IFS invariant sets and measures"*, `arXiv:2410.15139v1`.

## Main declarations

* `singleton_difs_kernel_eq_deterministic`,
  `singleton_difs_recurrentClasses_eq_minimalAbsorbingComponents`,
  `multiAttractorOneMapDIFS`, `multiAttractorOneMapDIFS_multiple_attractors`: Remark 6.1 —
  1-map DIFS equivalence between minimal absorbing components and positive recurrent classes, with
  a 1-map discretized contraction DIFS possessing multiple attractors.
* `swapDIFS`, `swapDIFS_kernel_eq_cycleKernel`, `swapDIFS_transition_matrix`,
  `swapDIFS_isPosIrreducible`, `swapDIFS_period`, `swapDIFS_posRecurrentClasses`,
  `swapDIFS_unique_invariant_prob`, `swapDIFS_not_attractive`,
  `swapDIFS_ergodic_shift`, `swapDIFS_ergodic_birkhoff`: Remark 6.2 —
  2-state chain with matrix `[[0, 1], [1, 0]]`, positive recurrence, period 2 (not aperiodic),
  unique non-attractive stationary law `[1/2, 1/2]`, shift ergodicity, and Birkhoff ergodicity.
* `difs_invariant_probability_eq_sum`, `difs_sum_invariant_probability`: Corollary 6.5(c)
  general countable convex-combination characterization `∑' A, α_A π_A` of DIFS stationary
  probability distributions.

* Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2410_15139

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Fin.NatCast NNReal ProbabilityTheory Topology

/-! ### Remark 6.1: Single-Map DIFSs and Multiple Discretized Attractors -/

section Remark61

lemma singleton_difs_kernel_eq_deterministic {S ι : Type*} [Fintype ι] [Unique ι]
    [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] (d : DIFS S ι) :
    d.kernel = Kernel.deterministic (d.maps default) (measurable_of_countable _) := by
  ext x s hs
  rw [d.kernel_apply x hs, Kernel.deterministic_apply' (measurable_of_countable _) x hs,
    Fintype.sum_unique]
  have hw1 : d.weights default x = 1 := by
    simpa only [Fintype.sum_unique] using d.weights_sum_one x
  rw [hw1, ENNReal.ofReal_one, one_mul]
  rfl

lemma singleton_difs_pow_apply {S ι : Type*} [Fintype ι] [Unique ι]
    [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] (d : DIFS S ι) (k : ℕ)
    (x : S) : (d.kernel ^ k) x = Measure.dirac ((d.maps default)^[k] x) := by
  rw [singleton_difs_kernel_eq_deterministic d, Kernel.deterministic_pow,
    Kernel.deterministic_apply]

private lemma singleton_difs_reaches_iff {S ι : Type*} [Fintype ι] [Unique ι]
    [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] (d : DIFS S ι) (x y : S) :
    d.kernel.Reaches x y ↔ ∃ k : ℕ, (d.maps default)^[k] x = y := by
  rw [Kernel.reaches_def]
  simp only [singleton_difs_pow_apply, Measure.dirac_apply' _ (measurableSet_singleton y)]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, by simp [hk]⟩⟩
  by_contra hne
  simp [hne] at hk

private lemma finite_closed_communicating_isPosRecurrent {S : Type*} [MeasurableSpace S]
    [Countable S] [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {A : Set S} (hA_fin : A.Finite) (hA_closed : κ.IsClosedSet A) {x₀ : S}
    (hA_eq : A = κ.communicatingClass x₀) : A ∈ posRecurrentClasses κ := by
  have hx₀ : x₀ ∈ A := hA_eq ▸ (by simp : x₀ ∈ κ.communicatingClass x₀)
  have hmeas : MeasurableSet A := (Set.to_countable A).measurableSet
  have : IsMarkovKernel (κ.subtype hmeas) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hmeas).mpr hA_closed
  have : Kernel.IsIrreducible Measure.count (κ.subtype hmeas) := by
    rw [Kernel.isIrreducible_subtype_iff _ hA_closed]
    intro x hx y hy
    rw [hA_eq] at hx hy
    exact ((Kernel.mem_communicatingClass_iff x₀ x).mp hx).symm.trans
      ((Kernel.mem_communicatingClass_iff x₀ y).mp hy)
  have : Finite A := hA_fin
  have hx₀_rec_sub : (κ.subtype hmeas).IsRecurrent (⟨x₀, hx₀⟩ : A) :=
    Kernel.isRecurrent_of_finite (κ := κ.subtype hmeas) ⟨x₀, hx₀⟩
  have hx₀_rec : κ.IsRecurrent x₀ :=
    (Kernel.isRecurrent_subtype_iff κ hmeas ⟨x₀, hx₀⟩).mp hx₀_rec_sub
  have hA_rec : A ∈ recurrentClasses κ := ⟨x₀, hx₀_rec, hA_eq⟩
  refine ⟨hA_rec, fun y hyA ↦ ?_⟩
  have hy_sub_rec : (κ.subtype hmeas).IsRecurrent ⟨y, hyA⟩ :=
    (Kernel.isRecurrent_subtype_iff κ hmeas ⟨y, hyA⟩).mpr
      (isRecurrent_of_mem_recurrentClasses hA_rec hyA)
  have hy_sub_pos := hy_sub_rec.isPositiveRecurrent_of_finite
  have hlt_eq := Kernel.lintegral_hittingAfter_markovChainLaw_subtype κ hmeas
    (Measure.dirac (⟨y, hyA⟩ : A)) (measurableSet_singleton y) 1
  have hdirac : (Measure.dirac (⟨y, hyA⟩ : A)).map (Subtype.val : A → S) = Measure.dirac y :=
    Measure.map_dirac' measurable_subtype_coe ⟨y, hyA⟩
  rw [hdirac] at hlt_eq
  have hpre : (Subtype.val : A → S) ⁻¹' {y} = {(⟨y, hyA⟩ : A)} := by
    ext z; simp [Subtype.ext_iff]
  rw [hpre] at hlt_eq
  have hcast (t : WithTop ℕ) :
      ENat.toENNReal t = t.recTopCoe (⊤ : ℝ≥0∞) (fun n ↦ (n : ℝ≥0∞)) := by
    cases t <;> rfl
  rw [Kernel.isPositiveRecurrent_iff, Kernel.meanReturnTime_def] at hy_sub_pos ⊢
  simp_rw [hcast] at hy_sub_pos ⊢
  rwa [← hlt_eq]

/-- Remark 6.1 (`main.tex` lines 735–737): for a 1-map DIFS whose map `f = d.maps default` admits
a minimal absorbing set on `Set.univ`, the recurrent communication classes of `d.kernel` coincide
exactly with the minimal absorbing components of `f`, and every such component is a positive
recurrent communication class. -/
theorem singleton_difs_recurrentClasses_eq_minimalAbsorbingComponents {S ι : Type*} [Fintype ι]
    [Unique ι] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] (d : DIFS S ι)
    (hmin : HasMinimalAbsorbingSet (d.maps default) Set.univ) :
    recurrentClasses d.kernel = minimalAbsorbingComponents (d.maps default) Set.univ ∧
      ∀ A ∈ minimalAbsorbingComponents (d.maps default) Set.univ,
        A ∈ posRecurrentClasses d.kernel := by
  let f := d.maps default
  have hf_map : MapsTo f Set.univ Set.univ := mapsTo_univ f Set.univ
  have horbit_closed_comm : ∀ x ∈ periodicCore f Set.univ,
      d.kernel.IsClosedSet {y : S | ∃ k : ℕ, f^[k] x = y} ∧
      {y : S | ∃ k : ℕ, f^[k] x = y} = d.kernel.communicatingClass x := by
    intro x ⟨_, p, hp0, hpx⟩
    refine ⟨?_, ?_⟩
    · rw [d.isClosedSet_iff_setHutchinsonOp_subset]
      rintro y hy
      obtain ⟨i, z, ⟨k, rfl⟩, rfl⟩ := Dynamics.mem_setHutchinsonOp_iff.mp hy
      dsimp only [f]
      rw [Unique.eq_default i]
      exact ⟨k + 1, iterate_succ_apply' (d.maps default) k x⟩
    · ext y
      rw [Kernel.mem_communicatingClass_iff, Kernel.communicates_def,
        singleton_difs_reaches_iff, singleton_difs_reaches_iff]
      refine ⟨?_, fun ⟨hxy, _⟩ ↦ hxy⟩
      rintro ⟨k, rfl⟩
      refine ⟨⟨k, rfl⟩, ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_gt k
      have hk_le : k ≤ m * p := hm.le.trans (Nat.le_mul_of_pos_right m hp0)
      refine ⟨m * p - k, ?_⟩
      rw [← iterate_add_apply, Nat.sub_add_cancel hk_le, (hpx.const_mul m).eq]
  have hcomp_pos :
      ∀ A ∈ minimalAbsorbingComponents f Set.univ, A ∈ posRecurrentClasses d.kernel := by
    intro A hA
    obtain ⟨x, hx, hA_eq⟩ := eq_orbit_of_mem_minimalAbsorbingComponents hf_map hA
    have hA_fin := (finite_of_mem_minimalAbsorbingComponents hf_map hA).1
    obtain ⟨hclosed, hcomm⟩ := horbit_closed_comm x hx
    rw [hA_eq]
    exact finite_closed_communicating_isPosRecurrent d.kernel (hA_eq ▸ hA_fin) hclosed hcomm
  refine ⟨Set.ext fun A ↦ ⟨fun hA ↦ ?_, fun hA ↦ (hcomp_pos A hA).1⟩, hcomp_pos⟩
  obtain ⟨x₀, hx₀⟩ := nonempty_of_mem_recurrentClasses hA
  obtain ⟨N, hN⟩ := hmin.2.2.2 x₀ trivial
  have hz_core : f^[N] x₀ ∈ periodicCore f Set.univ := hN N le_rfl
  have hz_reach : d.kernel.Reaches x₀ (f^[N] x₀) :=
    (singleton_difs_reaches_iff d x₀ _).mpr ⟨N, rfl⟩
  have hclosedA := isClosedSet_of_mem_recurrentClasses hA
  have hzA : f^[N] x₀ ∈ A := hclosedA.mem_of_reaches (Set.to_countable A).measurableSet hx₀ hz_reach
  have hA_comm := eq_communicatingClass_of_mem_recurrentClasses hA hzA
  obtain ⟨_, hcomm_eq⟩ := horbit_closed_comm (f^[N] x₀) hz_core
  rw [hA_comm, ← hcomm_eq, ← eq_forwardOrbit_of_mem_periodicCore hf_map hz_core]
  exact ⟨f^[N] x₀, hz_core, rfl⟩

/-- Explicit 1-map discretized contraction `DIFS` on the 1D unit lattice (`w(x) = (2/3)x`,
whose continuous hyperbolic IFS has unique attractor `{0}`), exhibiting multiple attractors. -/
noncomputable def multiAttractorOneMapDIFS :
    DIFS (discretizationLattice (euclidBasis 1) 1) Unit :=
  DIFS.ofLattice (euclidBasis 1) 1
    (fun _ x ↦ roundoffMap (euclidBasis 1) 1 (fun y ↦ (2 / 3 : ℝ) • y) x)
    (fun _ ↦ mapsTo_roundoffMap_lattice (euclidBasis 1) 1 _) (fun _ _ ↦ 1)
    (fun _ _ _ ↦ zero_lt_one) (fun _ _ ↦ by simp)

/-- Remark 6.1 (multi-attractor 1-map contraction DIFS): `multiAttractorOneMapDIFS` arises from
the $\delta$-roundoff of a strict contraction `w(x) = (2/3)x` on `EuclideanSpace ℝ (Fin 1)`, yet has
at least three distinct singleton positive recurrent communication classes (`{0}`, `{1}`, `{-1}`).
-/
theorem multiAttractorOneMapDIFS_multiple_attractors :
    let b := euclidBasis 1
    have _ : Countable (discretizationLattice b 1) := DIFS.countable_of_subset_lattice Subset.rfl
    ContractingWith (2 / 3 : ℝ≥0) (fun y : EuclideanSpace ℝ (Fin 1) ↦ (2 / 3 : ℝ) • y) ∧
    (∃ A₁ ∈ posRecurrentClasses multiAttractorOneMapDIFS.kernel,
      ∃ A₂ ∈ posRecurrentClasses multiAttractorOneMapDIFS.kernel,
      ∃ A₃ ∈ posRecurrentClasses multiAttractorOneMapDIFS.kernel,
        A₁ ≠ A₂ ∧ A₁ ≠ A₃ ∧ A₂ ≠ A₃) ∧
    3 ≤ (posRecurrentClasses multiAttractorOneMapDIFS.kernel).ncard := by
  let b := euclidBasis 1
  have _ : Countable (discretizationLattice b 1) := DIFS.countable_of_subset_lattice Subset.rfl
  let w : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun y ↦ (2 / 3 : ℝ) • y
  have hw : ContractingWith (2 / 3 : ℝ≥0) w := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    rfl
  have hmaps_eq : ∀ u : discretizationLattice b 1,
      ((multiAttractorOneMapDIFS.maps () u : EuclideanSpace ℝ (Fin 1))) = roundoffMap b 1 w u.1 :=
    fun _ ↦ rfl
  let x₀ : discretizationLattice b 1 := ⟨gridPoint b 1 0, gridPoint_mem_lattice b 1 _⟩
  let x₁ : discretizationLattice b 1 := ⟨gridPoint b 1 (fun _ ↦ 1), gridPoint_mem_lattice b 1 _⟩
  let x₂ : discretizationLattice b 1 := ⟨gridPoint b 1 (fun _ ↦ -1), gridPoint_mem_lattice b 1 _⟩
  have hfix0 : roundoffMap b 1 w x₀.1 = x₀.1 := by
    rw [roundoffMap_def, roundoff_eq_gridPoint_iff b zero_lt_one]
    intro i
    simp [x₀, w, gridPoint_zero]
  have hfix1 : roundoffMap b 1 w x₁.1 = x₁.1 := by
    rw [roundoffMap_def, roundoff_eq_gridPoint_iff b zero_lt_one]
    intro i
    simp only [x₁, w, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, repr_gridPoint,
      Int.cast_one, mul_one]
    norm_num
  have hfix2 : roundoffMap b 1 w x₂.1 = x₂.1 := by
    rw [roundoffMap_def, roundoff_eq_gridPoint_iff b zero_lt_one]
    intro i
    simp only [x₂, w, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, repr_gridPoint,
      Int.cast_neg, Int.cast_one, mul_neg, mul_one]
    norm_num
  have hsub_fix : ∀ z : discretizationLattice b 1,
      roundoffMap b 1 w z.1 = z.1 → multiAttractorOneMapDIFS.maps () z = z := fun z hz ↦
    Subtype.ext <| (hmaps_eq z).trans hz
  have hmin_lat : HasMinimalAbsorbingSet (roundoffMap b 1 w) (discretizationLattice b 1) :=
    hasMinimalAbsorbingSet_contraction b zero_lt_one hw
  have hit_eq : ∀ (z : discretizationLattice b 1) (t : ℕ),
      ((multiAttractorOneMapDIFS.maps ())^[t] z : EuclideanSpace ℝ (Fin 1)) =
        (roundoffMap b 1 w)^[t] z.1 := fun z t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate_succ_apply', iterate_succ_apply', hmaps_eq, ih]
  have hmin : HasMinimalAbsorbingSet (multiAttractorOneMapDIFS.maps ()) Set.univ := by
    refine ⟨⟨x₀, trivial⟩, mapsTo_univ _ _, Set.subset_univ _, fun z _ ↦ ?_⟩
    obtain ⟨N, hN⟩ := hmin_lat.2.2.2 z.1 z.2
    refine ⟨N, fun k hk ↦ ⟨trivial, ?_⟩⟩
    obtain ⟨p, hp0, hp⟩ := (hN k hk).2
    refine ⟨p, hp0, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Subtype.ext_iff, hit_eq, hit_eq]
    simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hp
  have hident :=
    singleton_difs_recurrentClasses_eq_minimalAbsorbingComponents multiAttractorOneMapDIFS hmin
  have hsingleton_mem : ∀ z : discretizationLattice b 1,
      multiAttractorOneMapDIFS.maps () z = z →
      ({z} : Set (discretizationLattice b 1)) ∈
        posRecurrentClasses multiAttractorOneMapDIFS.kernel :=
    fun z hz ↦ by
    apply hident.2
    have hz_core : z ∈ periodicCore (multiAttractorOneMapDIFS.maps ()) Set.univ :=
      ⟨trivial, 1, one_pos, by simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hz⟩
    refine ⟨z, hz_core, ?_⟩
    rw [eq_forwardOrbit_of_mem_periodicCore (mapsTo_univ _ _) hz_core]
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl; exact ⟨0, rfl⟩
    · rintro ⟨k, rfl⟩; exact Function.IsFixedPt.iterate hz k
  have hA0 := hsingleton_mem x₀ (hsub_fix x₀ hfix0)
  have hA1 := hsingleton_mem x₁ (hsub_fix x₁ hfix1)
  have hA2 := hsingleton_mem x₂ (hsub_fix x₂ hfix2)
  have hne01 : ({x₀} : Set (discretizationLattice b 1)) ≠ {x₁} := by
    intro heq
    have h01 : x₀.1 = x₁.1 := congrArg Subtype.val (Set.singleton_eq_singleton_iff.mp heq)
    have hc := congrFun (gridPoint_injective b one_ne_zero h01) 0
    simp at hc
  have hne02 : ({x₀} : Set (discretizationLattice b 1)) ≠ {x₂} := by
    intro heq
    have h02 : x₀.1 = x₂.1 := congrArg Subtype.val (Set.singleton_eq_singleton_iff.mp heq)
    have hc := congrFun (gridPoint_injective b one_ne_zero h02) 0
    simp at hc
  have hne12 : ({x₁} : Set (discretizationLattice b 1)) ≠ {x₂} := by
    intro heq
    have h12 : x₁.1 = x₂.1 := congrArg Subtype.val (Set.singleton_eq_singleton_iff.mp heq)
    have hc := congrFun (gridPoint_injective b one_ne_zero h12) 0
    simp at hc
  refine ⟨hw, ⟨{x₀}, hA0, {x₁}, hA1, {x₂}, hA2, hne01, hne02, hne12⟩, ?_⟩
  have hsub : ({{x₀}, {x₁}, {x₂}} : Set (Set (discretizationLattice b 1))) ⊆
      posRecurrentClasses multiAttractorOneMapDIFS.kernel := by
    rintro A (rfl | rfl | rfl) <;> assumption
  have hcore_fin : (periodicCore (multiAttractorOneMapDIFS.maps ()) Set.univ).Finite := by
    have hlat_fin := finite_periodicCore_contraction b zero_lt_one hw
    have hpre_sub : periodicCore (multiAttractorOneMapDIFS.maps ()) Set.univ ⊆
        Subtype.val ⁻¹' periodicCore (roundoffMap b 1 w) (discretizationLattice b 1) := by
      rintro z ⟨_, p, hp0, hp⟩
      refine ⟨z.2, p, hp0, ?_⟩
      simpa only [Function.IsPeriodicPt, Function.IsFixedPt, ← hit_eq, Subtype.coe_inj] using hp
    exact (hlat_fin.preimage Subtype.coe_injective.injOn).subset hpre_sub
  have hfin : (posRecurrentClasses multiAttractorOneMapDIFS.kernel).Finite := by
    refine (hcore_fin.finite_subsets.subset fun A hA ↦ ?_).subset
      posRecurrentClasses_subset_recurrentClasses
    rw [hident.1] at hA
    obtain ⟨z, _, rfl⟩ := hA
    exact fun _ hy ↦ hy.1
  have hcard3 : ({{x₀}, {x₁}, {x₂}} : Set (Set (discretizationLattice b 1))).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp [hne12]
    · simp [hne01, hne02]
  exact hcard3 ▸ Set.ncard_le_ncard hsub hfin

end Remark61

/-! ### Remark 6.2: Period-2 Irreducible Positive-Recurrent Ergodic Two-State Chain -/

section Remark62

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by decide +revert

/-- Two-state `DIFS` realizing the transition matrix `[[0, 1], [1, 0]]` (`\label{rem_ergodic}`,
Remark 6.2). -/
noncomputable def swapDIFS : DIFS (Fin 2) Unit where
  maps _ x := x + 1
  weights _ _ := 1
  weights_pos _ _ := zero_lt_one
  weights_sum_one _ := by simp

lemma swapDIFS_kernel_eq_cycleKernel :
    swapDIFS.kernel = TauCeti.Probability.cycleKernel 2 := by
  rw [singleton_difs_kernel_eq_deterministic swapDIFS]
  ext x s hs
  rw [Kernel.deterministic_apply' _ x hs, cycleKernel_apply, Measure.dirac_apply' _ hs]
  rfl

/-- Exact `[[0, 1], [1, 0]]` transition probabilities for `swapDIFS`. -/
theorem swapDIFS_transition_matrix :
    swapDIFS.kernel 0 {0} = 0 ∧ swapDIFS.kernel 0 {1} = 1 ∧
      swapDIFS.kernel 1 {0} = 1 ∧ swapDIFS.kernel 1 {1} = 0 := by
  simp [swapDIFS_kernel_eq_cycleKernel]

/-- `swapDIFS` is irreducible (both in positive steps and wrt counting measure). -/
theorem swapDIFS_isPosIrreducible :
    IsPosIrreducible swapDIFS.kernel ∧ Kernel.IsIrreducible Measure.count swapDIFS.kernel := by
  have hirr : Kernel.IsIrreducible Measure.count swapDIFS.kernel := by
    rw [swapDIFS_kernel_eq_cycleKernel]
    infer_instance
  exact ⟨isPosIrreducible_iff_isIrreducible_of_nontrivial.mpr hirr, hirr⟩

/-- Every state of `swapDIFS` has period `2`, so the chain is not aperiodic. -/
theorem swapDIFS_period :
    (∀ x : Fin 2, swapDIFS.kernel.period x = 2) ∧ ¬ swapDIFS.kernel.IsAperiodic := by
  rw [swapDIFS_kernel_eq_cycleKernel]
  refine ⟨fun x ↦ cycleKernel_period 2 x, ?_⟩
  rw [cycleKernel_isAperiodic_iff]
  decide

/-- The entire state space `Fin 2` is the unique positive recurrent communication class of
`swapDIFS`. -/
theorem swapDIFS_posRecurrentClasses : posRecurrentClasses swapDIFS.kernel = {Set.univ} := by
  have hcomm : ∀ x : Fin 2, swapDIFS.kernel.communicatingClass x = Set.univ := fun x ↦ by
    ext y
    simpa only [Kernel.mem_communicatingClass_iff, Set.mem_univ, iff_true] using
      Kernel.isIrreducible_count_iff_forall_communicates.mp
        swapDIFS_isPosIrreducible.2 x y
  ext A
  rw [posRecurrentClasses_eq_recurrentClasses_of_finite, Set.mem_singleton_iff]
  exact ⟨fun ⟨x, _, h⟩ ↦ h ▸ hcomm x, fun h ↦
    let ⟨y, hy⟩ := Kernel.exists_isRecurrent (κ := swapDIFS.kernel)
    ⟨y, hy, h.trans (hcomm y).symm⟩⟩

/-- `swapDIFS` has the uniform distribution `[1/2, 1/2]` (`uniformOn Set.univ`) as its unique
stationary probability measure. -/
theorem swapDIFS_unique_invariant_prob :
    let π₀ : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
    IsProbabilityMeasure π₀ ∧ swapDIFS.kernel.Invariant π₀ ∧
      π₀ {0} = (1 / 2 : ℝ≥0∞) ∧ π₀ {1} = (1 / 2 : ℝ≥0∞) ∧
      ∀ π : Measure (Fin 2), IsProbabilityMeasure π → swapDIFS.kernel.Invariant π → π = π₀ := by
  intro π₀
  have hprob₀ : IsProbabilityMeasure π₀ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hinv₀ : swapDIFS.kernel.Invariant π₀ := by
    rw [swapDIFS_kernel_eq_cycleKernel]
    exact cycleKernel_invariant_uniformOn 2
  have hval : π₀ {0} = (1 / 2 : ℝ≥0∞) ∧ π₀ {1} = (1 / 2 : ℝ≥0∞) := by
    simp [π₀, uniformOn_univ]
  refine ⟨hprob₀, hinv₀, hval.1, hval.2, fun π hprob hinv ↦ ?_⟩
  obtain ⟨⟨_, ⟨_, _⟩, huniq⟩, _⟩ :=
    swapDIFS.existsUnique_invariant_probability_of_unique_posRecurrentClass
      swapDIFS_posRecurrentClasses
  exact (huniq π ⟨hprob, hinv⟩).trans (huniq π₀ ⟨hprob₀, hinv₀⟩).symm

/-- Non-attractiveness of the stationary distribution `[1/2, 1/2]` for `swapDIFS`: deterministic
starts alternate between `{0}` and `{1}` at even/odd times and stay at total variation distance `1`
from `uniformOn Set.univ`. -/
theorem swapDIFS_not_attractive :
    (∀ k : ℕ,
      ((swapDIFS.kernel ^ (2 * k)) ∘ₘ Measure.dirac (0 : Fin 2)) {0} = 1 ∧
      ((swapDIFS.kernel ^ (2 * k + 1)) ∘ₘ Measure.dirac (0 : Fin 2)) {0} = 0) ∧
    ¬ Tendsto (fun n : ℕ ↦ ((swapDIFS.kernel ^ n) ∘ₘ Measure.dirac (0 : Fin 2)) {0}) atTop
        (𝓝 (uniformOn (Set.univ : Set (Fin 2)) {0})) ∧
    ∀ (k : ℕ) (x : Fin 2),
      tvDist ((swapDIFS.kernel ^ k) ∘ₘ Measure.dirac x)
        (uniformOn (Set.univ : Set (Fin 2))) = 1 := by
  rw [swapDIFS_kernel_eq_cycleKernel]
  have hcomp : ∀ n : ℕ, ((cycleKernel 2 ^ n) ∘ₘ Measure.dirac (0 : Fin 2)) {0} =
      if 2 ∣ n then 1 else 0 := fun n ↦ by
    rw [Measure.dirac_bind (Kernel.measurable _), cycleKernel_pow_apply_singleton_self]
  refine ⟨fun k ↦ ⟨?_, ?_⟩, ?_, fun k x ↦ ?_⟩
  · rw [hcomp (2 * k)]
    simp
  · have hndvd : ¬ 2 ∣ 2 * k + 1 := by omega
    rw [hcomp (2 * k + 1)]
    simp [hndvd]
  · intro htend
    have hmul : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have hev := htend.comp hmul
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop
        (𝓝 (uniformOn (Set.univ : Set (Fin 2)) {0})) :=
      hev.congr fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [hcomp (2 * k)]
        simp
    have hlim : (1 : ℝ≥0∞) = uniformOn (Set.univ : Set (Fin 2)) {0} :=
      tendsto_nhds_unique tendsto_const_nhds h1
    have hval : uniformOn (Set.univ : Set (Fin 2)) {0} = (2 : ℝ≥0∞)⁻¹ := by
      simp [uniformOn_univ]
    rw [hval] at hlim
    have hreal := congrArg ENNReal.toReal hlim
    norm_num at hreal
  · rw [cycleKernel_tvDist_uniformOn 2 k x]
    norm_num

/-- Ergodicity (measure-preserving shift sense, Remark 6.2 footnote 7): the left shift
`shift (Fin 2)` on path space `ℕ → Fin 2` is ergodic under the stationary path law
`markovChainLaw (uniformOn Set.univ) swapDIFS.kernel`. -/
theorem swapDIFS_ergodic_shift :
    _root_.Ergodic (TauCeti.Probability.shift (Fin 2))
      (markovChainLaw (uniformOn (Set.univ : Set (Fin 2))) swapDIFS.kernel) := by
  let π₀ : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
  let μ : Measure (ℕ → Fin 2) := markovChainLaw π₀ swapDIFS.kernel
  have hprob₀ : IsProbabilityMeasure π₀ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hinv₀ : swapDIFS.kernel.Invariant π₀ := swapDIFS_unique_invariant_prob.2.1
  have hmp : MeasurePreserving (shift (Fin 2)) μ μ := hinv₀.measurePreserving_shift_markovChainLaw
  refine Ergodic.of_preimage_eq hmp fun s _ hs_inv ↦ ?_
  have hstep : ∀ n : ℕ, μ {ω : ℕ → Fin 2 | ω (n + 1) ≠ ω n + 1} = 0 := fun n ↦ by
    have hzero : ∀ x₀ : Fin 2, μ {ω : ℕ → Fin 2 | ω n = x₀ ∧ ω (n + 1) ≠ x₀ + 1} = 0 := by
      intro x₀
      let B : Set (ℕ → Fin 2) := {ω | ω n = x₀}
      have hB : MeasurableSet[Filtration.piLE n] B :=
        (measurableSet_singleton x₀).preimage (Filtration.adapted_piLE n)
      have hinter : B ∩ (fun ω : ℕ → Fin 2 ↦ ω (n + 1)) ⁻¹' ({x₀ + 1}ᶜ) =
          {ω : ℕ → Fin 2 | ω n = x₀ ∧ ω (n + 1) ≠ x₀ + 1} := rfl
      rw [← hinter, Measure.markovChainLaw_inter_preimage_eval_succ π₀ swapDIFS.kernel n hB
        (measurableSet_singleton (x₀ + 1)).compl]
      refine setLIntegral_eq_zero ((measurableSet_singleton x₀).preimage (measurable_pi_apply n))
        fun ω hω ↦ ?_
      have hωn : ω n = x₀ := hω
      rw [hωn, swapDIFS_kernel_eq_cycleKernel, cycleKernel_apply,
        Measure.dirac_apply' _ (measurableSet_singleton (x₀ + 1)).compl]
      simp
    have hsub : {ω : ℕ → Fin 2 | ω (n + 1) ≠ ω n + 1} ⊆
        {ω : ℕ → Fin 2 | ω n = 0 ∧ ω (n + 1) ≠ 0 + 1} ∪
          {ω : ℕ → Fin 2 | ω n = 1 ∧ ω (n + 1) ≠ 1 + 1} := by
      intro ω hω
      rcases fin2_eq_zero_or_one (ω n) with h0 | h0
      · exact Or.inl ⟨h0, by simpa [h0] using hω⟩
      · exact Or.inr ⟨h0, by simpa [h0] using hω⟩
    exact measure_mono_null hsub (measure_union_null (hzero 0) (hzero 1))
  have hae_step : ∀ᵐ ω ∂μ, ∀ n : ℕ, ω (n + 1) = ω n + 1 :=
    ae_all_iff.mpr fun n ↦ ae_iff.mpr (by simpa using hstep n)
  let seq0 : ℕ → Fin 2 := fun n ↦ (n : Fin 2)
  let seq1 : ℕ → Fin 2 := fun n ↦ 1 + (n : Fin 2)
  have hae_seq : ∀ᵐ ω ∂μ, ω = seq0 ∨ ω = seq1 := hae_step.mono fun ω hω ↦ by
    have hform : ∀ n : ℕ, ω n = ω 0 + (n : Fin 2) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [hω n, ih, Nat.cast_add, Nat.cast_one, add_assoc]
    rcases fin2_eq_zero_or_one (ω 0) with h0 | h0
    · left; ext n; rw [hform n, h0, zero_add]
    · right; ext n; rw [hform n, h0]
  have hshift0 : shift (Fin 2) seq0 = seq1 := by
    funext n
    simp only [shift_apply, seq0, seq1, Nat.cast_add, Nat.cast_one]
    exact add_comm _ 1
  have hequiv : seq0 ∈ s ↔ seq1 ∈ s := by
    rw [← hshift0]
    exact (Set.ext_iff.mp hs_inv seq0).symm
  rw [eventuallyEmptyOrUniv_iff]
  by_cases h0 : seq0 ∈ s
  · left
    exact hae_seq.mono fun ω hω ↦ hω.elim (fun h ↦ h ▸ h0) (fun h ↦ h ▸ hequiv.mp h0)
  · right
    exact hae_seq.mono fun ω hω ↦ hω.elim (fun h ↦ h ▸ h0) (fun h ↦ h ▸ fun h1 ↦ h0 (hequiv.mpr h1))

/-- Ergodicity (Birkhoff / empirical occupation sense, Remark 6.2): for every initial measure `ν`
on `Fin 2` (in particular, every initial probability law), almost every sample path under
`markovChainLaw ν swapDIFS.kernel` satisfies empirical frequency convergence
`M⁻¹ ∑_{i < M} 1_{y}(X_i) → 1/2` and occupation measure convergence to `uniformOn Set.univ`. -/
theorem swapDIFS_ergodic_birkhoff (ν : Measure (Fin 2)) :
    ∀ᵐ ω ∂markovChainLaw ν swapDIFS.kernel,
      Tendsto (fun M : ℕ ↦ occupationProbMeasure ω M) atTop
        (𝓝 ⟨uniformOn (Set.univ : Set (Fin 2)),
          isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty⟩) ∧
      ∀ y : Fin 2, Tendsto (fun M : ℕ ↦ (visitCount ω y M : ℝ) / M) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hA : (Set.univ : Set (Fin 2)) ∈ posRecurrentClasses swapDIFS.kernel :=
    swapDIFS_posRecurrentClasses ▸ Set.mem_singleton _
  have hprob₀ := swapDIFS_unique_invariant_prob.1
  have hinv₀ := swapDIFS_unique_invariant_prob.2.1
  have hreal : ∀ y : Fin 2, (uniformOn (Set.univ : Set (Fin 2))).real {y} = 1 / 2 := fun y ↦ by
    rcases fin2_eq_zero_or_one y with rfl | rfl
    · rw [Measure.real_def, swapDIFS_unique_invariant_prob.2.2.1]
      norm_num
    · rw [Measure.real_def, swapDIFS_unique_invariant_prob.2.2.2.1]
      norm_num
  have hocc := swapDIFS.ae_tendsto_occupationProbMeasure_of_posRecurrentClass hA hprob₀ hinv₀
    (by simp) ν 0
  have hfreq := swapDIFS.ae_tendsto_visitCount_div_of_posRecurrentClass hA hinv₀
    (by simp) ν 0
  filter_upwards [hocc, hfreq] with ω ho hf
  refine ⟨ho (Set.mem_univ _), fun y ↦ ?_⟩
  simpa only [hreal y] using hf (Set.mem_univ _) y

end Remark62

/-! ### Corollary 6.5(c): Full Countable Convex-Combination Decomposition -/

section StationaryDecomposition

variable {S ι : Type*} [Fintype ι] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

namespace DIFS

/-- Canonical unique invariant probability measure supported on a positive recurrent class `A`. -/
noncomputable def classStationaryProb (d : DIFS S ι) {A : Set S}
    (hA : A ∈ posRecurrentClasses d.kernel) : Measure S :=
  Classical.choose (existsUnique_invariant_probability_on_posRecurrentClass hA)

lemma classStationaryProb_spec (d : DIFS S ι) {A : Set S}
    (hA : A ∈ posRecurrentClasses d.kernel) :
    IsProbabilityMeasure (d.classStationaryProb hA) ∧
      d.kernel.Invariant (d.classStationaryProb hA) ∧
      (d.classStationaryProb hA) Aᶜ = 0 :=
  (Classical.choose_spec (existsUnique_invariant_probability_on_posRecurrentClass hA)).1

lemma eq_classStationaryProb (d : DIFS S ι) {A : Set S}
    (hA : A ∈ posRecurrentClasses d.kernel) {π : Measure S}
    (hprob : IsProbabilityMeasure π) (hinv : d.kernel.Invariant π) (hsupp : π Aᶜ = 0) :
    π = d.classStationaryProb hA :=
  (Classical.choose_spec (existsUnique_invariant_probability_on_posRecurrentClass hA)).2 π
    ⟨hprob, hinv, hsupp⟩

private lemma classStationaryProb_singleton_of_notMem (d : DIFS S ι) {A : Set S}
    (hA : A ∈ posRecurrentClasses d.kernel) {y : S} (hy : y ∉ A) :
    d.classStationaryProb hA {y} = 0 :=
  measure_mono_null (Set.singleton_subset_iff.mpr hy) (d.classStationaryProb_spec hA).2.2

end DIFS

/-- Corollary 6.5(c) (forward decomposition, Eq. (6.5), `main.tex` lines 815–824): every
stationary probability measure `π` of a DIFS is a countable convex combination
`Measure.sum (fun A : posRecurrentClasses d.kernel ↦ π A.1 • d.classStationaryProb A.2)` of the
stationary distributions on the positive recurrent classes, with weights summing to `1`. -/
theorem difs_invariant_probability_eq_sum (d : DIFS S ι) {π : Measure S}
    [IsProbabilityMeasure π] (hinv : d.kernel.Invariant π) :
    (∑' A : posRecurrentClasses d.kernel, π A.1) = 1 ∧
      π = Measure.sum (fun A : posRecurrentClasses d.kernel ↦
        π A.1 • d.classStationaryProb A.2) := by
  have _ : Countable (posRecurrentClasses d.kernel) :=
    (countable_recurrentClasses.mono posRecurrentClasses_subset_recurrentClasses).to_subtype
  have hsupp_all := invariant_probability_support_subset hinv
  have hsum_one : (∑' A : posRecurrentClasses d.kernel, π A.1) = 1 := by
    have hunion_eq : ⋃₀ posRecurrentClasses d.kernel =
        ⋃ A : posRecurrentClasses d.kernel, A.1 := by
      ext x; simp
    have hdisj : Pairwise (Disjoint on fun A : posRecurrentClasses d.kernel ↦ A.1) := by
      rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ hne
      exact pairwiseDisjoint_recurrentClasses (posRecurrentClasses_subset_recurrentClasses h₁)
        (posRecurrentClasses_subset_recurrentClasses h₂) (fun heq ↦ hne (Subtype.ext heq))
    have hmeasA : ∀ A : posRecurrentClasses d.kernel, MeasurableSet A.1 := fun A ↦
      (Set.to_countable A.1).measurableSet
    have huniv : π (⋃₀ posRecurrentClasses d.kernel) = 1 :=
      (prob_compl_eq_zero_iff (Set.to_countable _).measurableSet).mp hsupp_all
    rw [← huniv, hunion_eq, measure_iUnion hdisj hmeasA]
  refine ⟨hsum_one, Measure.ext_iff_singleton.mpr fun y ↦ ?_⟩
  rw [Measure.sum_apply_of_countable _ {y}]
  by_cases hy : y ∈ ⋃₀ posRecurrentClasses d.kernel
  · obtain ⟨A₀, hA₀, hyA₀⟩ := hy
    let idx₀ : posRecurrentClasses d.kernel := ⟨A₀, hA₀⟩
    have htsum : (∑' A : posRecurrentClasses d.kernel,
        (π A.1 • d.classStationaryProb A.2) {y}) = π idx₀.1 * d.classStationaryProb idx₀.2 {y} := by
      rw [tsum_eq_single idx₀]
      · simp
      · intro A hAne
        have hy_not : y ∉ A.1 := fun hyA ↦ hAne <| Subtype.ext <|
          eq_of_mem_recurrentClasses_of_inter_nonempty
            (posRecurrentClasses_subset_recurrentClasses A.2)
            (posRecurrentClasses_subset_recurrentClasses hA₀) ⟨y, hyA, hyA₀⟩
        rw [smul_apply, smul_eq_mul, d.classStationaryProb_singleton_of_notMem A.2 hy_not, mul_zero]
    rw [htsum]
    rcases eq_or_ne (π A₀) 0 with h0 | hpos_ne
    · have hle : π {y} ≤ π A₀ := measure_mono (Set.singleton_subset_iff.mpr hyA₀)
      rw [h0] at hle
      rw [le_antisymm hle bot_le]
      change 0 = π A₀ * d.classStationaryProb idx₀.2 {y}
      rw [h0, zero_mul]
    · have hpos : 0 < π A₀ := pos_iff_ne_zero.mpr hpos_ne
      have htop : π A₀ ≠ ⊤ := measure_ne_top π A₀
      have hmeas₀ : MeasurableSet A₀ := (Set.to_countable A₀).measurableSet
      have hclosed₀ := isClosedSet_of_mem_recurrentClasses
        (posRecurrentClasses_subset_recurrentClasses hA₀)
      rw [Kernel.isClosedSet_def] at hclosed₀
      have hres_inv : d.kernel.Invariant (π.restrict A₀) := by
        rw [Kernel.invariant_iff_singleton]
        intro z
        by_cases hz : z ∈ A₀
        · have heq_sum : π {z} = ∑' x : S, (π.restrict A₀) {x} * d.kernel x {z} := by
            rw [← Kernel.invariant_iff_singleton.mp hinv z]
            refine tsum_congr fun x ↦ ?_
            by_cases hx : x ∈ A₀
            · simp [Measure.restrict_apply (measurableSet_singleton x),
                Set.singleton_inter_of_mem hx]
            · rw [Measure.restrict_apply (measurableSet_singleton x),
                Set.singleton_inter_of_notMem hx, measure_empty, zero_mul]
              by_cases hxU : x ∈ ⋃₀ posRecurrentClasses d.kernel
              · obtain ⟨A₁, hA₁, hxA₁⟩ := hxU
                have hdisj : Disjoint A₁ A₀ := pairwiseDisjoint_recurrentClasses
                  (posRecurrentClasses_subset_recurrentClasses hA₁)
                  (posRecurrentClasses_subset_recurrentClasses hA₀) (fun heq ↦ hx (heq ▸ hxA₁))
                have hclosed₁ := isClosedSet_of_mem_recurrentClasses
                  (posRecurrentClasses_subset_recurrentClasses hA₁)
                rw [Kernel.isClosedSet_def] at hclosed₁
                have hsub₁ : {z} ⊆ A₁ᶜ := Set.singleton_subset_iff.mpr
                  (Set.disjoint_right.mp hdisj hz)
                rw [measure_mono_null hsub₁ (hclosed₁ x hxA₁), mul_zero]
              · have hx0 : π {x} = 0 :=
                  measure_mono_null (Set.singleton_subset_iff.mpr hxU) hsupp_all
                rw [hx0, zero_mul]
          rw [Measure.restrict_apply (measurableSet_singleton z), Set.singleton_inter_of_mem hz]
          exact heq_sum.symm
        · rw [Measure.restrict_apply (measurableSet_singleton z), Set.singleton_inter_of_notMem hz,
            measure_empty]
          refine tsum_eq_zero_iff.mpr fun x ↦ ?_
          by_cases hx : x ∈ A₀
          · have hsub₀ : {z} ⊆ A₀ᶜ := Set.singleton_subset_iff.mpr hz
            rw [measure_mono_null hsub₀ (hclosed₀ x hx), mul_zero]
          · rw [Measure.restrict_apply (measurableSet_singleton x),
              Set.singleton_inter_of_notMem hx, measure_empty, zero_mul]
      let π_norm : Measure S := (π A₀)⁻¹ • (π.restrict A₀)
      have hprob_norm : IsProbabilityMeasure π_norm := ⟨by
        simp [π_norm, Measure.restrict_apply, htop, hpos.ne', ENNReal.inv_mul_cancel]⟩
      have hinv_norm : d.kernel.Invariant π_norm := by
        rw [Kernel.invariant_iff_singleton] at hres_inv ⊢
        intro z
        simp only [π_norm, smul_apply, smul_eq_mul, mul_assoc, ENNReal.tsum_mul_left,
          hres_inv z]
      have hsupp_norm : π_norm A₀ᶜ = 0 := by
        simp [π_norm, Measure.restrict_apply hmeas₀.compl]
      have heq_class := d.eq_classStationaryProb hA₀ hprob_norm hinv_norm hsupp_norm
      have heval := congrArg (fun μ : Measure S ↦ μ {y}) heq_class
      simp only [π_norm, smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurableSet_singleton y),
        Set.singleton_inter_of_mem hyA₀] at heval
      rw [← heval, ← mul_assoc, ENNReal.mul_inv_cancel hpos.ne' htop, one_mul]
  · have hy_zero : π {y} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hy) hsupp_all
    rw [hy_zero]
    symm
    refine tsum_eq_zero_iff.mpr fun A ↦ ?_
    have hyA : y ∉ A.1 := fun hmem ↦ hy ⟨A.1, A.2, hmem⟩
    rw [smul_apply, smul_eq_mul, d.classStationaryProb_singleton_of_notMem A.2 hyA, mul_zero]

/-- Corollary 6.5(c) (converse convex combination, Eq. (6.5), `main.tex` lines 815–824): any
family of weights `α : posRecurrentClasses d.kernel → ℝ≥0∞` summing to `1` defines a
`d.kernel`-invariant probability measure supported on `⋃₀ {A.1 | α A ≠ 0}`. -/
theorem difs_sum_invariant_probability (d : DIFS S ι)
    (α : posRecurrentClasses d.kernel → ℝ≥0∞) (hsum : ∑' A, α A = 1) :
    let π := Measure.sum (fun A : posRecurrentClasses d.kernel ↦ α A • d.classStationaryProb A.2)
    IsProbabilityMeasure π ∧ d.kernel.Invariant π ∧
      π (⋃₀ {A : Set S | ∃ hA : A ∈ posRecurrentClasses d.kernel, α ⟨A, hA⟩ ≠ 0})ᶜ = 0 := by
  intro π
  have _ : Countable (posRecurrentClasses d.kernel) :=
    (countable_recurrentClasses.mono posRecurrentClasses_subset_recurrentClasses).to_subtype
  have hprob : IsProbabilityMeasure π := ⟨by
    rw [Measure.sum_apply_of_countable]
    refine (tsum_congr fun A ↦ ?_).trans hsum
    have := (d.classStationaryProb_spec A.2).1
    simp⟩
  have hinv : d.kernel.Invariant π := by
    rw [Kernel.invariant_iff_singleton]
    intro y
    rw [Measure.sum_apply_of_countable _ {y}]
    calc (∑' x : S, π {x} * d.kernel x {y})
        = ∑' x : S, (∑' A : posRecurrentClasses d.kernel,
            α A * d.classStationaryProb A.2 {x}) * d.kernel x {y} := by
          refine tsum_congr fun x ↦ ?_
          rw [Measure.sum_apply_of_countable _ {x}]
          simp
      _ = ∑' x : S, ∑' A : posRecurrentClasses d.kernel,
            α A * (d.classStationaryProb A.2 {x} * d.kernel x {y}) := by
          refine tsum_congr fun x ↦ ?_
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun A ↦ mul_assoc _ _ _
      _ = ∑' A : posRecurrentClasses d.kernel, ∑' x : S,
            α A * (d.classStationaryProb A.2 {x} * d.kernel x {y}) := tsum_comm
      _ = ∑' A : posRecurrentClasses d.kernel,
            α A * ∑' x : S, d.classStationaryProb A.2 {x} * d.kernel x {y} :=
          tsum_congr fun A ↦ ENNReal.tsum_mul_left
      _ = ∑' A : posRecurrentClasses d.kernel, (α A • d.classStationaryProb A.2) {y} := by
          refine tsum_congr fun A ↦ ?_
          have hinvA := (Kernel.invariant_iff_singleton.mp (d.classStationaryProb_spec A.2).2.1) y
          simp [← hinvA]
  have hsupp :
      π (⋃₀ {A : Set S | ∃ hA : A ∈ posRecurrentClasses d.kernel, α ⟨A, hA⟩ ≠ 0})ᶜ = 0 := by
    rw [Measure.sum_apply_of_countable]
    refine tsum_eq_zero_iff.mpr fun ⟨A, hA⟩ ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    rcases eq_or_ne (α ⟨A, hA⟩) 0 with h0 | hne
    · simp [h0]
    · have hsub : A ⊆ ⋃₀ {B : Set S | ∃ hB : B ∈ posRecurrentClasses d.kernel, α ⟨B, hB⟩ ≠ 0} :=
        Set.subset_sUnion_of_mem ⟨hA, hne⟩
      rw [measure_mono_null (Set.compl_subset_compl.mpr hsub) (d.classStationaryProb_spec hA).2.2,
        mul_zero]
  exact ⟨hprob, hinv, hsupp⟩

end StationaryDecomposition

end Papers.arxiv_2410_15139
