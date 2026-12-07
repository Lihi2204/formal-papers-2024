module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipayan Banerjee, Alan Erera, Alejandro
   Toriello, "On Linear Threshold Policies for Continuous-Time Dynamic Yield Management",
   arXiv:2403.11443, https://arxiv.org/abs/2403.11443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2403_11443.Model
public import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic

import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.RandomMeasure.LaplaceFunctional

/-!
# Multi-Class Arrival Space, Cone Exit Stopping Time, and `β`-LT Policy Model

Formalization of the canonical `K`-class arrival model, merged chronological arrival events,
hindsight optimality via discrete summation by parts, the cone exit stopping time `S > 0`, and the
multi-class `β`-LT policy definition from Section 3 of Banerjee, Erera, and Toriello
(`arXiv:2403.11443v2`, `_main.tex` lines 449–476, using the repaired upper threshold index
`β_{K - 1}` from `Errata.erratum_line471_repaired`) for `K > 2` customer classes under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.11443».canonicalMultiClassMeasure`,
  `Papers.«arxiv-2403.11443».IsSimpleMultiClassConfig`,
  `Papers.«arxiv-2403.11443».ae_isSimpleMultiClassConfig`,
  `Papers.«arxiv-2403.11443».hasLaw_pair_canonicalTwoClass_finsetSum`,
  `Papers.«arxiv-2403.11443».prefixMeasure`, `Papers.«arxiv-2403.11443».multiArrivalEvents`.
- `Papers.«arxiv-2403.11443».multiHindsightCounts`,
  `Papers.«arxiv-2403.11443».multiHindsightRevenue`,
  `Papers.«arxiv-2403.11443».multiHindsightRevenue_optimal`.
- `Papers.«arxiv-2403.11443».coneExitTime`, `Papers.«arxiv-2403.11443».coneExitTime_pos`,
  `Papers.«arxiv-2403.11443».coneExitTime_lt_of_mem_Ioo`,
  `Papers.«arxiv-2403.11443».coneExitTime_spec`.
- `Papers.«arxiv-2403.11443».multiLtStep`, `Papers.«arxiv-2403.11443».multiLtEvalList`,
  `Papers.«arxiv-2403.11443».multiRegimeParams`, `Papers.«arxiv-2403.11443».multiLTPolicy`,
  `Papers.«arxiv-2403.11443».multiPolicyRevenue`, `Papers.«arxiv-2403.11443».multiRegret`.

## Source correspondence

- `_main.tex` (`arXiv:2403.11443v2`, Section 3, lines 449–476).

## Formalization notes

- Section 3 (`_main.tex` line 471): formalized using the repaired threshold index `β_{K - 1}`
  (`β ⟨K - 2, _⟩` in 0-based indexing) from `Errata.erratum_line471_repaired`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_11443

/-! ### 1. Canonical `K`-Class Arrival Space, Regularity & Superposition -/

/-- Canonical product probability measure supporting `K` independent homogeneous Poisson random
measures of rates `lam : Fin K → ℝ≥0` on `ℝ≥0`. -/
noncomputable def canonicalMultiClassMeasure (K : ℕ) (lam : Fin K → ℝ≥0) :
    Measure (Fin K → Measure ℝ≥0) :=
  Measure.pi fun i ↦ Measure.poissonLaw ((lam i : ℝ≥0∞) • nnvolume)

/-- Definitional unfolding of `canonicalMultiClassMeasure`. -/
theorem canonicalMultiClassMeasure_def (K : ℕ) (lam : Fin K → ℝ≥0) :
    canonicalMultiClassMeasure K lam =
      Measure.pi fun i ↦ Measure.poissonLaw ((lam i : ℝ≥0∞) • nnvolume) := by rfl

/-- `canonicalMultiClassMeasure K lam` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalMultiClass (K : ℕ) (lam : Fin K → ℝ≥0) :
    IsProbabilityMeasure (canonicalMultiClassMeasure K lam) := by
  rw [canonicalMultiClassMeasure_def]; infer_instance

private theorem isPoissonRandomMeasure_id_poissonLaw' (r : ℝ≥0) :
    IsPoissonRandomMeasure (Measure.poissonLaw ((r : ℝ≥0∞) • nnvolume)) id
      ((r : ℝ≥0∞) • nnvolume) :=
  isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    (fun _ hf ↦ Measure.laplaceFunctional_poissonLaw _ hf)

/-- Coordinate projections under `canonicalMultiClassMeasure K lam` are Poisson random measures. -/
theorem isPoissonRandomMeasure_coord_canonicalMultiClass (K : ℕ) (lam : Fin K → ℝ≥0)
    (i : Fin K) :
    IsPoissonRandomMeasure (canonicalMultiClassMeasure K lam) (fun ω ↦ ω i)
      ((lam i : ℝ≥0∞) • nnvolume) := by
  refine (isPoissonRandomMeasure_id_poissonLaw' (lam i)).of_identDistrib (measurable_pi_apply i)
    ⟨measurable_id.aemeasurable, (measurable_pi_apply i).aemeasurable, ?_⟩
  rw [Measure.map_id, canonicalMultiClassMeasure_def,
    (measurePreserving_eval (fun j ↦ Measure.poissonLaw ((lam j : ℝ≥0∞) • nnvolume)) i).map_eq]

/-- Coordinate arrival measures are mutually independent under `canonicalMultiClassMeasure`. -/
theorem iIndepFun_coord_canonicalMultiClass (K : ℕ) (lam : Fin K → ℝ≥0) :
    iIndepFun (fun (i : Fin K) (ω : Fin K → Measure ℝ≥0) ↦ ω i)
      (canonicalMultiClassMeasure K lam) :=
  ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)

/-- Pathwise regularity of a `K`-tuple of counting measures `μ : Fin K → Measure ℝ≥0`. -/
def IsSimpleMultiClassConfig (K : ℕ) (μ : Fin K → Measure ℝ≥0) : Prop :=
  (∀ i, IsLocallyFiniteMeasure (μ i)) ∧ (∀ i, (μ i).IsIntegerValued) ∧
    (∀ i, μ i {0} = 0) ∧ (∀ i x, μ i {x} ≤ 1) ∧
    (∀ i j : Fin K, ∀ x, i ≠ j → μ i {x} = 0 ∨ μ j {x} = 0)

/-- Unfolding equivalence for `IsSimpleMultiClassConfig`. -/
@[simp, grind =]
theorem isSimpleMultiClassConfig_iff {K : ℕ} {μ : Fin K → Measure ℝ≥0} :
    IsSimpleMultiClassConfig K μ ↔
      (∀ i, IsLocallyFiniteMeasure (μ i)) ∧ (∀ i, (μ i).IsIntegerValued) ∧
        (∀ i, μ i {0} = 0) ∧ (∀ i x, μ i {x} ≤ 1) ∧
        (∀ i j : Fin K, ∀ x, i ≠ j → μ i {x} = 0 ∨ μ j {x} = 0) :=
  Iff.rfl

/-- Independent homogeneous Poisson random measures almost surely realize
`IsSimpleMultiClassConfig`. -/
theorem ae_isSimpleMultiClassConfig (K : ℕ) (lam : Fin K → ℝ≥0) :
    ∀ᵐ ω ∂canonicalMultiClassMeasure K lam, IsSimpleMultiClassConfig K ω := by
  let P := canonicalMultiClassMeasure K lam
  have hM := isPoissonRandomMeasure_coord_canonicalMultiClass K lam
  have hind := iIndepFun_coord_canonicalMultiClass K lam
  have h0prm : IsPoissonRandomMeasure P (fun _ : Fin K → Measure ℝ≥0 ↦ (0 : Measure ℝ≥0))
      (((0 : ℝ≥0) : ℝ≥0∞) • nnvolume) :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_const fun _ _ ↦ by
      rw [Measure.laplaceFunctional_const]; simp
  have hs := ae_all_iff.mpr fun i : Fin K ↦
    ae_isSimpleDisjointConfig (hM i) h0prm (indepFun_const_right _ 0)
  have hp : ∀ᵐ ω ∂P, ∀ p : Fin K × Fin K, p.1 ≠ p.2 → IsSimpleDisjointConfig (ω p.1) (ω p.2) :=
    ae_all_iff.mpr fun p ↦ if h : p.1 ≠ p.2 then
      (ae_isSimpleDisjointConfig (hM p.1) (hM p.2) (hind.indepFun h)).mono fun _ w _ ↦ w
      else Eventually.of_forall fun _ hc ↦ absurd hc h
  filter_upwards [hs, hp] with ω hs hp
  exact ⟨fun i ↦ (hs i).1, fun i ↦ (hs i).2.2.1, fun i ↦ (hs i).2.2.2.2.1,
    fun i ↦ (hs i).2.2.2.2.2.2.1, fun i j x h ↦ (hp (i, j) h).2.2.2.2.2.2.2.2 x⟩

/-- Superposition of a subset `I : Finset (Fin K)` of classes under `canonicalMultiClassMeasure`
is a homogeneous Poisson random measure of rate `∑ i ∈ I, lam i`. -/
theorem isPoissonRandomMeasure_finsetSum_canonicalMultiClass (K : ℕ) (lam : Fin K → ℝ≥0)
    (I : Finset (Fin K)) :
    IsPoissonRandomMeasure (canonicalMultiClassMeasure K lam) (fun ω ↦ ∑ i ∈ I, ω i)
      (((∑ i ∈ I, lam i : ℝ≥0) : ℝ≥0∞) • nnvolume) := by
  have hsum := isPoissonRandomMeasure_finsetSum (s := I)
    (N := fun (i : Fin K) (ω : Fin K → Measure ℝ≥0) ↦ ω i)
    (Λ := fun i : Fin K ↦ ((lam i : ℝ≥0) : ℝ≥0∞) • nnvolume)
    (fun i _ ↦ isPoissonRandomMeasure_coord_canonicalMultiClass K lam i)
    ((iIndepFun_coord_canonicalMultiClass K lam).precomp Subtype.val_injective)
  rwa [show (∑ i ∈ I, ((lam i : ℝ≥0) : ℝ≥0∞) • nnvolume) =
    (((∑ i ∈ I, lam i : ℝ≥0) : ℝ≥0∞) • nnvolume) by rw [← Finset.sum_smul]; simp] at hsum

/-- Sums over disjoint class subsets are independent under `canonicalMultiClassMeasure`. -/
theorem indepFun_finsetSum_canonicalMultiClass (K : ℕ) (lam : Fin K → ℝ≥0)
    {I J : Finset (Fin K)} (hIJ : Disjoint I J) :
    IndepFun (fun ω : Fin K → Measure ℝ≥0 ↦ ∑ i ∈ I, ω i)
      (fun ω : Fin K → Measure ℝ≥0 ↦ ∑ j ∈ J, ω j) (canonicalMultiClassMeasure K lam) := by
  have hind := (iIndepFun_coord_canonicalMultiClass K lam).indepFun_finset I J hIJ
    (fun i ↦ measurable_pi_apply i)
  simpa only [Function.comp_def, Finset.sum_coe_sort] using hind.comp
    (Finset.measurable_sum Finset.univ fun (i : I) _ ↦ measurable_pi_apply i)
    (Finset.measurable_sum Finset.univ fun (j : J) _ ↦ measurable_pi_apply j)

/-- Disjoint class-subset superpositions have exact law `canonicalTwoClassMeasure`. -/
theorem hasLaw_pair_canonicalTwoClass_finsetSum (K : ℕ) (lam : Fin K → ℝ≥0)
    {I J : Finset (Fin K)} (hIJ : Disjoint I J) :
    HasLaw (fun ω : Fin K → Measure ℝ≥0 ↦ (∑ i ∈ I, ω i, ∑ j ∈ J, ω j))
      (canonicalTwoClassMeasure (∑ i ∈ I, lam i) (∑ j ∈ J, lam j))
      (canonicalMultiClassMeasure K lam) :=
  hasLaw_pair_canonicalTwoClass (isPoissonRandomMeasure_finsetSum_canonicalMultiClass K lam I)
    (isPoissonRandomMeasure_finsetSum_canonicalMultiClass K lam J)
    (indepFun_finsetSum_canonicalMultiClass K lam hIJ)

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => simp [Finset.sum_insert has, add_apply, ih]

/-- Finite sums of locally finite measures on `ℝ≥0` remain locally finite. -/
theorem isLocallyFiniteMeasure_finsetSum {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hlf : ∀ i, IsLocallyFiniteMeasure (μ i)) (I : Finset (Fin K)) :
    IsLocallyFiniteMeasure (∑ i ∈ I, μ i) :=
  ⟨fun x ↦ ⟨Set.Iic (x + 1), Iic_mem_nhds (lt_add_one x), by
    rw [measure_finset_sum_apply]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ (have := hlf i; measure_Iic_lt_top)⟩⟩

private theorem finsetSum_singleton_le_one {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hs : ∀ i x, μ i {x} ≤ 1) (hd : ∀ i j : Fin K, ∀ x, i ≠ j → μ i {x} = 0 ∨ μ j {x} = 0)
    (S : Finset (Fin K)) (x : ℝ≥0) : (∑ i ∈ S, μ i) {x} ≤ 1 := by
  rw [measure_finset_sum_apply]
  by_cases hex : ∃ i ∈ S, μ i {x} ≠ 0
  · obtain ⟨i₀, hi₀, hne⟩ := hex
    rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ (hd j i₀ x hji).resolve_right hne)
      (fun h ↦ absurd hi₀ h)]; exact hs i₀ x
  · push Not at hex; rw [Finset.sum_eq_zero hex]; simp

private theorem finsetSum_singleton_eq_one_iff {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hd : ∀ i j : Fin K, ∀ x, i ≠ j → μ i {x} = 0 ∨ μ j {x} = 0)
    (S : Finset (Fin K)) (u : ℝ≥0) : (∑ i ∈ S, μ i) {u} = 1 ↔ ∃ i ∈ S, μ i {u} = 1 := by
  rw [measure_finset_sum_apply]
  refine ⟨fun hsum ↦ ?_, fun ⟨i, hiS, hi1⟩ ↦ by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ (hd j i u hji).resolve_right (by simp [hi1]))
      (fun h ↦ absurd hiS h), hi1]⟩
  obtain ⟨i, hiS, hi0⟩ : ∃ i ∈ S, μ i {u} ≠ 0 := by
    by_contra! hz; rw [Finset.sum_eq_zero hz] at hsum; simp at hsum
  exact ⟨i, hiS, by rwa [Finset.sum_eq_single i (fun j _ hji ↦ (hd j i u hji).resolve_right hi0)
    (fun h ↦ absurd hiS h)] at hsum⟩

/-- Summing a simple multi-class configuration over disjoint subsets yields
`IsSimpleDisjointConfig`. -/
theorem isSimpleDisjointConfig_finsetSum {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) {I J : Finset (Fin K)} (hIJ : Disjoint I J) :
    IsSimpleDisjointConfig (∑ i ∈ I, μ i) (∑ j ∈ J, μ j) := by
  rcases hcfg with ⟨hlf, hint, h0, hsimple, hdisj⟩
  refine ⟨isLocallyFiniteMeasure_finsetSum hlf I, isLocallyFiniteMeasure_finsetSum hlf J,
    Finset.isIntegerValued_sum I (fun i _ ↦ hint i),
    Finset.isIntegerValued_sum J (fun j _ ↦ hint j), by simp [h0], by simp [h0],
    finsetSum_singleton_le_one hsimple hdisj I, finsetSum_singleton_le_one hsimple hdisj J,
    fun x ↦ ?_⟩
  by_contra! hb; rw [measure_finset_sum_apply, measure_finset_sum_apply] at hb
  obtain ⟨i, hiI, hi0⟩ : ∃ i ∈ I, μ i {x} ≠ 0 := by
    by_contra! hz; exact hb.1 (Finset.sum_eq_zero hz)
  obtain ⟨j, hjJ, hj0⟩ : ∃ j ∈ J, μ j {x} ≠ 0 := by
    by_contra! hz; exact hb.2 (Finset.sum_eq_zero hz)
  exact Finset.disjoint_left.mp hIJ hiI
    ((by_contra fun h ↦ (hdisj i j x h).elim hi0 hj0) ▸ hjJ)

/-- Arrival counts add over a subset of a simple multi-class configuration. -/
theorem arrivalCount_finsetSum {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) (I : Finset (Fin K)) (u : ℝ≥0) :
    arrivalCount (∑ i ∈ I, μ i) u = ∑ i ∈ I, arrivalCount (μ i) u := by
  have := hcfg.1; have := isLocallyFiniteMeasure_finsetSum hcfg.1 I
  have hintI := Finset.isIntegerValued_sum I fun i _ ↦ hcfg.2.1 i
  exact_mod_cast (by
    rw [natCast_arrivalCount_eq hintI u, measure_finset_sum_apply, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (natCast_arrivalCount_eq (hcfg.2.1 i) u).symm :
    ((arrivalCount (∑ i ∈ I, μ i) u : ℕ) : ℝ≥0∞) = ((∑ i ∈ I, arrivalCount (μ i) u : ℕ) : ℝ≥0∞))

/-- Superposed arrival measure of prefix classes `{i : Fin K | i ≤ k}`. -/
noncomputable def prefixMeasure {K : ℕ} (k : ℕ) (μ : Fin K → Measure ℝ≥0) : Measure ℝ≥0 :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ k), μ i

/-- Definitional unfolding of `prefixMeasure`. -/
theorem prefixMeasure_def {K : ℕ} (k : ℕ) (μ : Fin K → Measure ℝ≥0) :
    prefixMeasure k μ = ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ k), μ i := by rfl

/-- Total arrivals in `prefixMeasure k μ` up to `u` equal the prefix sum of class arrivals. -/
theorem arrivalCount_prefixMeasure {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) (k : ℕ) (u : ℝ≥0) :
    arrivalCount (prefixMeasure k μ) u =
      ∑ i : Fin K, if (i : ℕ) ≤ k then arrivalCount (μ i) u else 0 := by
  rw [prefixMeasure, arrivalCount_finsetSum hcfg, Finset.sum_filter]

/-- Chronological arrival list for a single class `c : Fin K` in `(0, T]`. -/
noncomputable def classEvents {K : ℕ} (μ : Measure ℝ≥0) (c : Fin K) (T : ℝ≥0) :
    List (ℝ≥0 × Fin K) :=
  (List.range (arrivalCount μ T)).map fun k ↦ ((μ.occurrenceTime k).toNNReal, c)

/-- Definitional unfolding of `classEvents`. -/
theorem classEvents_def {K : ℕ} (μ : Measure ℝ≥0) (c : Fin K) (T : ℝ≥0) :
    classEvents μ c T =
      (List.range (arrivalCount μ T)).map fun k ↦ ((μ.occurrenceTime k).toNNReal, c) := by rfl

/-- Merged chronological list of all `K`-class arrival events `(u, c)` in `(0, T]`. -/
noncomputable def multiArrivalEvents (K : ℕ) (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) :
    List (ℝ≥0 × Fin K) :=
  ((List.finRange K).flatMap fun c ↦ classEvents (μ c) c T).mergeSort
    (fun a b ↦ decide (a.1 ≤ b.1))

/-- Definitional unfolding of `multiArrivalEvents`. -/
theorem multiArrivalEvents_def (K : ℕ) (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) :
    multiArrivalEvents K μ T =
      ((List.finRange K).flatMap fun c ↦ classEvents (μ c) c T).mergeSort
        (fun a b ↦ decide (a.1 ≤ b.1)) := by rfl

private theorem eq_of_pairwise_lt_mem_iff {α : Type*} {L₁ L₂ : List (ℝ≥0 × α)}
    (hp₁ : L₁.Pairwise (fun a b ↦ a.1 < b.1)) (hp₂ : L₂.Pairwise (fun a b ↦ a.1 < b.1))
    (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ :=
  ((List.perm_ext_iff_of_nodup (hp₁.imp fun h ↦ Prod.ext_iff.not.mpr (not_and.mpr fun h1 _ ↦
    h.ne h1)) (hp₂.imp fun h ↦ Prod.ext_iff.not.mpr (not_and.mpr fun h1 _ ↦
    h.ne h1))).mpr hmem).eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ False.elim (lt_asymm h1 h2)) hp₁ hp₂

private theorem isSimpleDisjointConfig_zero_right {μ : Measure ℝ≥0}
    (hlf : IsLocallyFiniteMeasure μ) (hint : μ.IsIntegerValued) (h0 : μ {0} = 0)
    (hsimple : ∀ x, μ {x} ≤ 1) : IsSimpleDisjointConfig μ 0 :=
  ⟨hlf, inferInstance, hint, Measure.isIntegerValued_zero, h0, rfl, hsimple, by simp,
    fun _ ↦ Or.inr rfl⟩

private theorem classEvents_eq_map_offline {K : ℕ} (μ : Measure ℝ≥0) (c : Fin K) (T : ℝ≥0) :
    classEvents μ c T = (offlineEvents μ T).map (fun x ↦ (x.1, c)) := by
  simp [classEvents, offlineEvents_def, List.map_map, Function.comp_def]

private theorem mem_classEvents_iff {K : ℕ} {μ : Measure ℝ≥0}
    (hlf : IsLocallyFiniteMeasure μ) (hint : μ.IsIntegerValued) (h0 : μ {0} = 0)
    (hsimple : ∀ x, μ {x} ≤ 1) (c : Fin K) (T : ℝ≥0) (ev : ℝ≥0 × Fin K) :
    ev ∈ classEvents μ c T ↔ ev.2 = c ∧ ev.1 ∈ Set.Ioc 0 T ∧ μ {ev.1} = 1 := by
  rcases ev with ⟨u, c'⟩
  have hmem := mem_arrivalEvents_iff (isSimpleDisjointConfig_zero_right hlf hint h0 hsimple) T
    (u, true)
  rw [arrivalEvents_def, show onlineEvents 0 T = [] by simp [onlineEvents_def, arrivalCount_def],
    List.append_nil, List.mem_mergeSort] at hmem
  rw [classEvents_eq_map_offline, List.mem_map]
  refine ⟨fun ⟨⟨v, b⟩, hvb, hmk⟩ ↦ ?_, fun ⟨hc, hu1, hu2⟩ ↦ ?_⟩
  · cases hmk; have hb : b = true := by
      rw [offlineEvents_def, List.mem_map] at hvb
      obtain ⟨_, _, h⟩ := hvb; exact (Prod.mk.inj h).2.symm
    subst hb; exact ⟨rfl, (hmem.mp hvb).1, by simpa using (hmem.mp hvb).2⟩
  · exact ⟨(u, true), hmem.mpr ⟨hu1, by simpa using hu2⟩, Prod.ext rfl hc.symm⟩

/-- Membership characterization for `multiArrivalEvents K μ T` on simple configurations. -/
theorem mem_multiArrivalEvents_iff {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) (T : ℝ≥0) (ev : ℝ≥0 × Fin K) :
    ev ∈ multiArrivalEvents K μ T ↔ ev.1 ∈ Set.Ioc 0 T ∧ μ ev.2 {ev.1} = 1 := by
  rw [multiArrivalEvents_def, List.mem_mergeSort, List.mem_flatMap]
  have hm (c : Fin K) := mem_classEvents_iff (hcfg.1 c) (hcfg.2.1 c) (hcfg.2.2.1 c)
    (hcfg.2.2.2.1 c) c T ev
  exact ⟨fun ⟨c, _, hev⟩ ↦ by obtain ⟨rfl, h⟩ := (hm c).mp hev; exact h,
    fun h ↦ ⟨ev.2, List.mem_finRange ev.2, (hm ev.2).mpr ⟨rfl, h⟩⟩⟩

/-- `multiArrivalEvents K μ T` is strictly ordered by arrival time on simple configurations. -/
theorem pairwise_lt_multiArrivalEvents {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) (T : ℝ≥0) :
    (multiArrivalEvents K μ T).Pairwise (fun a b ↦ a.1 < b.1) := by
  have hsorted : (multiArrivalEvents K μ T).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
    simpa [multiArrivalEvents_def] using
      (List.pairwise_mergeSort (le := fun a b : ℝ≥0 × Fin K ↦ decide (a.1 ≤ b.1))
        (fun _ _ _ ↦ by simp only [decide_eq_true_eq]; exact le_trans)
        (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a.1 b.1)
        ((List.finRange K).flatMap fun c ↦ classEvents (μ c) c T))
  have hpw_flat : ((List.finRange K).flatMap fun c ↦ classEvents (μ c) c T).Pairwise
      (fun a b ↦ a.1 ≠ b.1) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun c _ ↦ ?_, (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange K)).imp
      fun {c₁ c₂} hne a ha b hb heq ↦ ?_⟩
    · have hpw := (pairwise_lt_arrivalEvents
        (isSimpleDisjointConfig_zero_right (hcfg.1 c) (hcfg.2.1 c) (hcfg.2.2.1 c)
          (hcfg.2.2.2.1 c)) T).imp ne_of_lt
      rw [arrivalEvents_def,
        show onlineEvents 0 T = [] by simp [onlineEvents_def, arrivalCount_def],
        List.append_nil] at hpw
      rw [classEvents_eq_map_offline, List.pairwise_map]
      exact ((List.mergeSort_perm (offlineEvents (μ c) T) _).pairwise_iff
        (fun {_ _} (h : _ ≠ _) ↦ h.symm)).mp hpw
    · have ha' := (mem_classEvents_iff (hcfg.1 c₁) (hcfg.2.1 c₁) (hcfg.2.2.1 c₁)
        (hcfg.2.2.2.1 c₁) c₁ T a).mp ha
      have hb' := (mem_classEvents_iff (hcfg.1 c₂) (hcfg.2.1 c₂) (hcfg.2.2.1 c₂)
        (hcfg.2.2.2.1 c₂) c₂ T b).mp hb
      rw [heq] at ha'
      rcases hcfg.2.2.2.2 c₁ c₂ b.1 hne with h | h <;>
        [rw [ha'.2.2] at h; rw [hb'.2.2] at h] <;> exact one_ne_zero h
  exact (hsorted.and (((List.mergeSort_perm _ _).symm.pairwise_iff
    (fun {_ _} h ↦ h.symm)).mp hpw_flat)).imp fun hab ↦ lt_of_le_of_ne hab.1 hab.2

/-- Filtering `multiArrivalEvents K μ T` to timestamps `≤ s` recovers `multiArrivalEvents K μ s`. -/
theorem filter_le_multiArrivalEvents {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) {s T : ℝ≥0} (hsT : s ≤ T) :
    (multiArrivalEvents K μ T).filter (fun ev ↦ decide (ev.1 ≤ s)) = multiArrivalEvents K μ s :=
  eq_of_pairwise_lt_mem_iff ((pairwise_lt_multiArrivalEvents hcfg T).filter _)
    (pairwise_lt_multiArrivalEvents hcfg s) fun ev ↦ by
      simp only [List.mem_filter, decide_eq_true_eq, mem_multiArrivalEvents_iff hcfg]
      exact ⟨fun ⟨⟨⟨h0, _⟩, h1⟩, hs⟩ ↦ ⟨⟨h0, hs⟩, h1⟩,
        fun ⟨⟨h0, hs⟩, h1⟩ ↦ ⟨⟨⟨h0, hs.trans hsT⟩, h1⟩, hs⟩⟩

/-- Number of events of class `i` in `multiArrivalEvents K μ T` equals `arrivalCount (μ i) T`. -/
theorem length_filter_multiArrivalEvents (K : ℕ) (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0)
    (i : Fin K) :
    ((multiArrivalEvents K μ T).filter (fun ev ↦ decide (ev.2 = i))).length =
      arrivalCount (μ i) T := by
  rw [multiArrivalEvents_def, ((List.mergeSort_perm _ _).filter _).length_eq,
    List.filter_flatMap, List.length_flatMap]
  have hsub (c : Fin K) : ((classEvents (μ c) c T).filter (fun ev ↦ decide (ev.2 = i))).length =
      if c = i then arrivalCount (μ i) T else 0 := by
    by_cases hci : c = i
    · subst hci; rw [List.filter_eq_self.mpr fun ev hev ↦ by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hev; simp]; simp [classEvents]
    · rw [List.filter_eq_nil_iff.mpr fun ev hev ↦ by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hev; simpa using hci]; simp [hci]
  simp only [hsub, ← Fin.sum_univ_def, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Total number of events in `multiArrivalEvents K μ T` equals `∑ i, arrivalCount (μ i) T`. -/
theorem length_multiArrivalEvents (K : ℕ) (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) :
    (multiArrivalEvents K μ T).length = ∑ i : Fin K, arrivalCount (μ i) T := by
  rw [multiArrivalEvents_def, (List.mergeSort_perm _ _).length_eq, List.length_flatMap,
    ← Fin.sum_univ_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [classEvents]

private theorem isSimpleMultiClassConfig_shiftMeasure {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) (a : ℝ≥0) :
    IsSimpleMultiClassConfig K (fun i ↦ shiftMeasure (μ i) a) := by
  have hs i := isSimpleDisjointConfig_shiftMeasure
    (isSimpleDisjointConfig_zero_right (hcfg.1 i) (hcfg.2.1 i) (hcfg.2.2.1 i) (hcfg.2.2.2.1 i)) a
  refine ⟨fun i ↦ (hs i).1, fun i ↦ (hs i).2.2.1, fun i ↦ (hs i).2.2.2.2.1,
    fun i ↦ (hs i).2.2.2.2.2.2.1, fun i j x hij ↦ ?_⟩
  by_cases hx : x = 0 <;> simp only [shiftMeasure_singleton, hx, ↓reduceIte, true_or]
  exact hcfg.2.2.2.2 i j (x + a) hij

/-- Splitting `multiArrivalEvents K μ T` at any intermediate time `a ≤ T`. -/
theorem multiArrivalEvents_split {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) {a T : ℝ≥0} (haT : a ≤ T) :
    multiArrivalEvents K μ T = multiArrivalEvents K μ a ++
      (multiArrivalEvents K (fun i ↦ shiftMeasure (μ i) a) (T - a)).map
        (fun ev ↦ (ev.1 + a, ev.2)) := by
  have hcfg_s := isSimpleMultiClassConfig_shiftMeasure hcfg a
  have hp2 : (multiArrivalEvents K μ a ++ (multiArrivalEvents K (fun i ↦ shiftMeasure (μ i) a)
      (T - a)).map (fun ev ↦ (ev.1 + a, ev.2))).Pairwise (fun x y ↦ x.1 < y.1) :=
    List.pairwise_append.mpr ⟨pairwise_lt_multiArrivalEvents hcfg a,
      List.pairwise_map.mpr ((pairwise_lt_multiArrivalEvents hcfg_s (T - a)).imp
        fun h ↦ add_lt_add_left h a), fun x hx y hy ↦ by
        rw [mem_multiArrivalEvents_iff hcfg] at hx
        simp only [List.mem_map, mem_multiArrivalEvents_iff hcfg_s] at hy
        obtain ⟨z, ⟨⟨hz0, _⟩, _⟩, rfl⟩ := hy; exact hx.1.2.trans_lt (lt_add_of_pos_left a hz0)⟩
  refine eq_of_pairwise_lt_mem_iff (pairwise_lt_multiArrivalEvents hcfg T) hp2 fun ⟨u, c⟩ ↦ ?_
  simp only [List.mem_append, List.mem_map, mem_multiArrivalEvents_iff hcfg,
    mem_multiArrivalEvents_iff hcfg_s]
  refine ⟨fun ⟨⟨hu0, huT⟩, h1⟩ ↦ ?_, ?_⟩
  · rcases le_or_gt u a with hua | hau
    · exact Or.inl ⟨⟨hu0, hua⟩, h1⟩
    · exact Or.inr ⟨(u - a, c), ⟨⟨tsub_pos_of_lt hau, tsub_le_tsub_right huT a⟩, by
        simpa [shiftMeasure_singleton, (tsub_pos_of_lt hau).ne',
          tsub_add_cancel_of_le hau.le] using h1⟩, Prod.ext (tsub_add_cancel_of_le hau.le) rfl⟩
  · rintro (⟨⟨hu0, hua⟩, h1⟩ | ⟨⟨v, c'⟩, ⟨⟨hv0, hvT⟩, h1⟩, heq⟩)
    · exact ⟨⟨hu0, hua.trans haT⟩, h1⟩
    · cases heq; exact ⟨⟨lt_of_le_of_lt a.coe_nonneg (lt_add_of_pos_left a hv0),
        (add_le_add_left hvT a).trans_eq (tsub_add_cancel_of_le haT)⟩,
        by simpa [shiftMeasure_singleton, hv0.ne'] using h1⟩

/-- Projecting `multiArrivalEvents K μ T` onto disjoint class sets `I, J` recovers
`arrivalEvents (∑ i ∈ I, μ i) (∑ j ∈ J, μ j) T`. -/
theorem map_filter_multiArrivalEvents_eq_arrivalEvents {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) {I J : Finset (Fin K)} (hIJ : Disjoint I J)
    (T : ℝ≥0) :
    ((multiArrivalEvents K μ T).filter (fun ev ↦ decide (ev.2 ∈ I ∨ ev.2 ∈ J))).map
        (fun ev ↦ (ev.1, decide (ev.2 ∈ I))) =
      arrivalEvents (∑ i ∈ I, μ i) (∑ j ∈ J, μ j) T := by
  have hcfg2 := isSimpleDisjointConfig_finsetSum hcfg hIJ
  refine eq_of_pairwise_lt_mem_iff
    (List.pairwise_map.mpr ((pairwise_lt_multiArrivalEvents hcfg T).filter _))
    (pairwise_lt_arrivalEvents hcfg2 T) fun ⟨u, b⟩ ↦ ?_
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, mem_multiArrivalEvents_iff hcfg,
    mem_arrivalEvents_iff hcfg2]
  have hsum1 S := finsetSum_singleton_eq_one_iff hcfg.2.2.2.2 S u
  cases b <;> constructor
  · rintro ⟨⟨v, c⟩, ⟨⟨hvIoc, hv1⟩, hcIJ⟩, hmk⟩; obtain ⟨rfl, hf⟩ := Prod.mk.inj hmk
    exact ⟨hvIoc, (finsetSum_singleton_eq_one_iff hcfg.2.2.2.2 J v).mpr
      ⟨c, hcIJ.resolve_left (decide_eq_false_iff_not.mp hf), hv1⟩⟩
  · rintro ⟨huIoc, hsum⟩; obtain ⟨c, hcJ, hc1⟩ := (hsum1 J).mp hsum
    exact ⟨(u, c), ⟨⟨huIoc, hc1⟩, Or.inr hcJ⟩,
      Prod.ext rfl (decide_eq_false (Finset.disjoint_right.mp hIJ hcJ))⟩
  · rintro ⟨⟨v, c⟩, ⟨⟨hvIoc, hv1⟩, _⟩, hmk⟩; obtain ⟨rfl, ht⟩ := Prod.mk.inj hmk
    exact ⟨hvIoc, (finsetSum_singleton_eq_one_iff hcfg.2.2.2.2 I v).mpr
      ⟨c, decide_eq_true_eq.mp ht, hv1⟩⟩
  · rintro ⟨huIoc, hsum⟩; obtain ⟨c, hcI, hc1⟩ := (hsum1 I).mp hsum
    exact ⟨(u, c), ⟨⟨huIoc, hc1⟩, Or.inl hcI⟩, Prod.ext rfl (decide_eq_true hcI)⟩

/-! ### 2. `K`-Class Hindsight Optimality, Cone Stopping Time, and `β`-LT Policy -/

/-- Greedy hindsight-optimal accepted customer counts across classes `0, ..., K - 1`. -/
noncomputable def multiHindsightCounts (K : ℕ) (n : ℕ) (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) :
    Fin K → ℕ := fun i ↦
  min (n - ∑ j : Fin K, if (j : ℕ) < (i : ℕ) then arrivalCount (μ j) T else 0)
    (arrivalCount (μ i) T)

/-- Definitional unfolding of `multiHindsightCounts`. -/
theorem multiHindsightCounts_def (K : ℕ) (n : ℕ) (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0)
    (i : Fin K) :
    multiHindsightCounts K n μ T i =
      min (n - ∑ j : Fin K, if (j : ℕ) < (i : ℕ) then arrivalCount (μ j) T else 0)
        (arrivalCount (μ i) T) := by rfl

private theorem sum_fin_lt_succ {K : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin K → α)
    {m : ℕ} (hm : m < K) :
    (∑ i : Fin K, if (i : ℕ) < m + 1 then f i else 0) =
      (∑ i : Fin K, if (i : ℕ) < m then f i else 0) + f ⟨m, hm⟩ := by
  have hite (i : Fin K) : (if (i : ℕ) < m + 1 then f i else 0) =
      (if (i : ℕ) < m then f i else 0) + (if i = ⟨m, hm⟩ then f i else 0) := by
    by_cases he : i = ⟨m, hm⟩
    · subst he; simp
    · have hne : (i : ℕ) ≠ m := fun h ↦ he (Fin.ext h)
      split_ifs <;> first | omega | simp
  simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp

private theorem sum_prefix_multiHindsightCounts (K : ℕ) (n : ℕ) (μ : Fin K → Measure ℝ≥0)
    (T : ℝ≥0) :
    ∀ m : ℕ, m ≤ K →
      (∑ i : Fin K, if (i : ℕ) < m then multiHindsightCounts K n μ T i else 0) =
        min n (∑ i : Fin K, if (i : ℕ) < m then arrivalCount (μ i) T else 0)
  | 0, _ => by simp
  | m + 1, hm => by
    rw [sum_fin_lt_succ (multiHindsightCounts K n μ T) hm,
      sum_prefix_multiHindsightCounts K n μ T m (Nat.le_of_succ_le hm),
      sum_fin_lt_succ (fun i ↦ arrivalCount (μ i) T) hm, multiHindsightCounts_def]
    dsimp only [Fin.val_mk]; omega

/-- Greedy hindsight-optimal counts `multiHindsightCounts` satisfy arrival and capacity bounds. -/
theorem multiHindsightCounts_feasible (K : ℕ) (n : ℕ) (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) :
    (∀ i, multiHindsightCounts K n μ T i ≤ arrivalCount (μ i) T) ∧
      (∑ i : Fin K, multiHindsightCounts K n μ T i) ≤ n := by
  refine ⟨fun i ↦ min_le_right _ _, ?_⟩
  have hsum := sum_prefix_multiHindsightCounts K n μ T K le_rfl
  simp only [Fin.is_lt, ↓reduceIte] at hsum
  exact hsum ▸ min_le_left _ _

/-- Hindsight-optimal revenue over `(0, T]` for `K` customer classes with prices `p`. -/
noncomputable def multiHindsightRevenue (K : ℕ) (p : Fin K → ℝ) (n : ℕ)
    (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) : ℝ :=
  ∑ i : Fin K, p i * (multiHindsightCounts K n μ T i : ℝ)

/-- Definitional unfolding of `multiHindsightRevenue`. -/
theorem multiHindsightRevenue_def (K : ℕ) (p : Fin K → ℝ) (n : ℕ)
    (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) :
    multiHindsightRevenue K p n μ T =
      ∑ i : Fin K, p i * (multiHindsightCounts K n μ T i : ℝ) := by rfl

/-- Discrete Abel summation by parts bound for antitone non-negative weights `p : Fin K → ℝ`. -/
theorem abel_sum_antitone_le {K : ℕ} (hK : 0 < K) {p : Fin K → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_anti : Antitone p) (d : Fin K → ℝ) (B : ℝ)
    (hD : ∀ m : ℕ, m ≤ K → (∑ i : Fin K, if (i : ℕ) < m then d i else 0) ≤ B) :
    (∑ i : Fin K, p i * d i) ≤ p ⟨0, hK⟩ * B := by
  let S : ℕ → ℝ := fun m ↦ ∑ i : Fin K, if (i : ℕ) < m then d i else 0
  have hstep : ∀ (m : ℕ) (hmK : m ≤ K),
      (∑ i : Fin K, if (i : ℕ) < m then p i * d i else 0) ≤
        p ⟨0, hK⟩ * B - p ⟨min (m - 1) (K - 1), by omega⟩ * (B - S m) := by
    intro m; induction m with
    | zero => intro _; simp [S]
    | succ r ih =>
      intro hmK; rcases Nat.eq_zero_or_pos r with rfl | hr0
      · have hS1 : S 1 = d ⟨0, hmK⟩ := by dsimp [S]; rw [sum_fin_lt_succ d hmK]; simp
        rw [sum_fin_lt_succ (fun i ↦ p i * d i) hmK,
          show (⟨min 0 (K - 1), by omega⟩ : Fin K) = ⟨0, hK⟩ from Fin.ext (by simp)]
        simp [hS1]; ring_nf; exact le_rfl
      · have hS : S (r + 1) = S r + d ⟨r, hmK⟩ := sum_fin_lt_succ d hmK
        have hmul : p ⟨r, hmK⟩ * (B - S r) ≤ p ⟨min (r - 1) (K - 1), by omega⟩ * (B - S r) :=
          mul_le_mul_of_nonneg_right (hp_anti (Fin.mk_le_mk.mpr (by omega)))
            (sub_nonneg.mpr (hD r (Nat.le_of_succ_le hmK)))
        rw [sum_fin_lt_succ (fun i ↦ p i * d i) hmK,
          show (⟨min (r + 1 - 1) (K - 1), by omega⟩ : Fin K) = ⟨r, hmK⟩ from
            Fin.ext (by dsimp; omega)]
        linarith [ih (Nat.le_of_succ_le hmK), hmul, show p ⟨r, hmK⟩ * (B - S (r + 1)) =
          p ⟨r, hmK⟩ * (B - S r) - p ⟨r, hmK⟩ * d ⟨r, hmK⟩ by rw [hS]; ring]
  have hK_le := hstep K le_rfl
  simp only [Fin.is_lt, ↓reduceIte, Nat.min_self] at hK_le
  linarith [mul_nonneg (hp_nn ⟨K - 1, by omega⟩) (sub_nonneg.mpr (hD K le_rfl))]

/-- Hindsight optimality of `multiHindsightRevenue`. -/
theorem multiHindsightRevenue_optimal {K : ℕ} {p : Fin K → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_anti : Antitone p) (n : ℕ)
    (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) {h : Fin K → ℕ}
    (hh_arr : ∀ i, h i ≤ arrivalCount (μ i) T) (hh_cap : (∑ i : Fin K, h i) ≤ n) :
    (∑ i : Fin K, p i * (h i : ℝ)) ≤ multiHindsightRevenue K p n μ T := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [multiHindsightRevenue]
  · have hD : ∀ m : ℕ, m ≤ K → (∑ i : Fin K, if (i : ℕ) < m then
        (h i : ℝ) - (multiHindsightCounts K n μ T i : ℝ) else 0) ≤ 0 := fun m hm ↦ by
      have hmin : (∑ i : Fin K, if (i : ℕ) < m then h i else 0) ≤
          ∑ i : Fin K, if (i : ℕ) < m then multiHindsightCounts K n μ T i else 0 := by
        rw [sum_prefix_multiHindsightCounts K n μ T m hm]
        exact le_min ((Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega).trans hh_cap)
          (Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact hh_arr i; exact le_rfl])
      have hcast : ((∑ i : Fin K, if (i : ℕ) < m then h i else 0 : ℕ) : ℝ) ≤
          ((∑ i : Fin K, if (i : ℕ) < m then multiHindsightCounts K n μ T i else 0 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hmin
      simp only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero] at hcast
      have hite (i : Fin K) : (if (i : ℕ) < m then
          (h i : ℝ) - (multiHindsightCounts K n μ T i : ℝ) else 0) =
          (if (i : ℕ) < m then (h i : ℝ) else 0) -
            (if (i : ℕ) < m then (multiHindsightCounts K n μ T i : ℝ) else 0) := by
        by_cases hi : (i : ℕ) < m <;> simp [hi]
      simp_rw [hite, Finset.sum_sub_distrib]; linarith
    have habel := abel_sum_antitone_le hK hp_nn hp_anti
      (fun i ↦ (h i : ℝ) - (multiHindsightCounts K n μ T i : ℝ)) 0 hD
    have hsub : (∑ i : Fin K, p i * (h i : ℝ)) - multiHindsightRevenue K p n μ T =
        ∑ i : Fin K, p i * ((h i : ℝ) - (multiHindsightCounts K n μ T i : ℝ)) := by
      rw [multiHindsightRevenue_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [mul_zero (p ⟨0, hK⟩)]

/-- Cone exit stopping time `S` (in remaining time) for active prefix classes `{0, ..., k}`
relative to the open cone `(β_lo * t, β_hi * t)`. -/
noncomputable def coneExitTime (K : ℕ) (k : ℕ) (β_lo β_hi : ℝ) (n : ℕ)
    (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) : ℝ≥0 :=
  sSup {t : ℝ≥0 | t ≤ T ∧
    ¬ (β_lo * (t : ℝ) <
        (n : ℝ) - (∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) (T - t) : ℝ) else 0) ∧
      (n : ℝ) - (∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) (T - t) : ℝ) else 0) <
        β_hi * (t : ℝ))}

/-- Definitional unfolding of `coneExitTime`. -/
theorem coneExitTime_def (K : ℕ) (k : ℕ) (β_lo β_hi : ℝ) (n : ℕ)
    (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) :
    coneExitTime K k β_lo β_hi n μ T = sSup {t : ℝ≥0 | t ≤ T ∧ ¬ (β_lo * (t : ℝ) <
      (n : ℝ) - (∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) (T - t) : ℝ) else 0) ∧
      (n : ℝ) - (∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) (T - t) : ℝ) else 0) <
        β_hi * (t : ℝ))} := by rfl

/-- `coneExitTime` never exceeds the horizon `T`. -/
theorem coneExitTime_le (K k : ℕ) (β_lo β_hi : ℝ) (n : ℕ) (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) :
    coneExitTime K k β_lo β_hi n μ T ≤ T := by
  change sSup _ ≤ T
  rcases Set.eq_empty_or_nonempty {t : ℝ≥0 | t ≤ T ∧ _} with hA | hA
  · rw [hA, csSup_empty, bot_eq_zero]; exact bot_le
  · exact csSup_le hA fun _ ht ↦ ht.1

/-- On the cone boundaries (`n = β_lo * T` or `n = β_hi * T`), `coneExitTime` equals `T`. -/
theorem coneExitTime_eq_T_of_not_Ioo (K k : ℕ) (β_lo β_hi : ℝ) (n : ℕ) (μ : Fin K → Measure ℝ≥0)
    (T : ℝ≥0) (hnot : ¬ (β_lo * (T : ℝ) < (n : ℝ) ∧ (n : ℝ) < β_hi * (T : ℝ))) :
    coneExitTime K k β_lo β_hi n μ T = T :=
  le_antisymm (coneExitTime_le K k β_lo β_hi n μ T)
    (le_csSup ⟨T, fun _ ht ↦ ht.1⟩ ⟨le_rfl, by simpa using hnot⟩)

/-- Whenever `0 < T` and `0 < β_lo < β_hi`, `coneExitTime` is strictly positive for every `μ`. -/
theorem coneExitTime_pos (K k : ℕ) {β_lo β_hi : ℝ} (hβ_lo : 0 < β_lo) (hβ_hi : β_lo < β_hi)
    (n : ℕ) (μ : Fin K → Measure ℝ≥0) {T : ℝ≥0} (hT : 0 < T) :
    0 < coneExitTime K k β_lo β_hi n μ T := by
  have hpos : 0 < β_hi := lt_trans hβ_lo hβ_hi
  have hinv_pos : 0 < 1 / (2 * β_hi) := div_pos zero_lt_one (mul_pos two_pos hpos)
  let t₀ : ℝ≥0 := min T ⟨1 / (2 * β_hi), hinv_pos.le⟩
  have ht₀_pos : 0 < t₀ := lt_min hT hinv_pos
  refine lt_of_lt_of_le ht₀_pos (le_csSup ⟨T, fun _ ht ↦ ht.1⟩ ⟨min_le_left _ _, fun ⟨h1, h2⟩ ↦ ?_⟩)
  let z : ℤ := (n : ℤ) - ∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) (T - t₀) : ℤ) else 0
  have hzR : (z : ℝ) = (n : ℝ) -
      ∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) (T - t₀) : ℝ) else 0 := by
    simp only [z, Int.cast_sub, Int.cast_natCast, Int.cast_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp)
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by
    exact_mod_cast (Int.cast_pos.mp (hzR ▸
      (mul_pos hβ_lo (NNReal.coe_pos.mpr ht₀_pos)).trans h1) : (1 : ℤ) ≤ z)
  have hhi : β_hi * (t₀ : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le).trans_eq (by field_simp [hpos.ne'])
  linarith

private theorem measure_eq_zero_of_tendsto_iInter {μ : Measure ℝ≥0}
    (hint : μ.IsIntegerValued) {S : ℕ → Set ℝ≥0} (hSm : ∀ m, MeasurableSet (S m))
    (hSa : Antitone S) (hS0 : μ (S 0) ≠ ∞) (hSi : (⋂ m, S m) = ∅) : ∃ m, μ (S m) = 0 := by
  have ht := tendsto_measure_iInter_atTop (fun m ↦ (hSm m).nullMeasurableSet) hSa ⟨0, hS0⟩
  change Tendsto (fun m ↦ μ (S m)) atTop (𝓝 (μ (⋂ m, S m))) at ht; rw [hSi, measure_empty] at ht
  obtain ⟨m, hm⟩ := (ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))).exists
  obtain ⟨c, hc⟩ := hint.exists_eq_natCast (hSm m)
    ((measure_mono (hSa (Nat.zero_le m))).trans_lt hS0.lt_top)
  rw [hc] at hm
  exact ⟨m, by simpa [show c = 0 from Nat.lt_one_iff.mp (by exact_mod_cast hm)] using hc⟩

private theorem arrivalCount_eq_on_Icc_right {μ : Measure ℝ≥0} [IsLocallyFiniteMeasure μ]
    (hint : μ.IsIntegerValued) (u₀ : ℝ≥0) :
    ∃ δ > 0, ∀ u ∈ Set.Icc u₀ (u₀ + δ), arrivalCount μ u = arrivalCount μ u₀ := by
  let S : ℕ → Set ℝ≥0 := fun m ↦ Set.Ioc u₀ (u₀ + 1 / ((m : ℝ≥0) + 1))
  obtain ⟨m, hSm0⟩ := measure_eq_zero_of_tendsto_iInter (S := S) hint (fun _ ↦ measurableSet_Ioc)
    (fun a b hab ↦ Set.Ioc_subset_Ioc_right (by gcongr))
    (lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top).ne (by
      ext x; simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, S]
      intro h; obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr (h 0).1 : (0 : ℝ) < x - u₀)
      have hxle := NNReal.coe_le_coe.mpr (h m).2; push_cast at hxle; linarith)
  refine ⟨1 / ((m : ℝ≥0) + 1), by positivity, fun u ⟨hu0, hu1⟩ ↦ ?_⟩
  rw [arrivalCount_def, arrivalCount_def,
    ← Set.Ioc_union_Ioc_eq_Ioc (by positivity : (0 : ℝ≥0) ≤ u₀) hu0,
    measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    measure_mono_null (Set.Ioc_subset_Ioc_right hu1) hSm0, add_zero]

private theorem arrivalCount_eq_on_Ico_left {μ : Measure ℝ≥0} [IsLocallyFiniteMeasure μ]
    (hint : μ.IsIntegerValued) {u₀ : ℝ≥0} (hu₀ : 0 < u₀) :
    ∃ u_left < u₀, ∀ u ∈ Set.Ico u_left u₀,
      arrivalCount μ u = arrivalCount μ u₀ - ⌊(μ {u₀}).toNNReal⌋₊ := by
  let Tset : ℕ → Set ℝ≥0 := fun m ↦ Set.Ioo (u₀ - 1 / ((m : ℝ≥0) + 1)) u₀
  obtain ⟨m, hTm0⟩ := measure_eq_zero_of_tendsto_iInter (S := Tset) hint (fun _ ↦ measurableSet_Ioo)
    (fun a b hab ↦ Set.Ioo_subset_Ioo_left (tsub_le_tsub_left (by gcongr) u₀))
    (lt_of_le_of_lt (measure_mono (Set.Ioo_subset_Ioc_self.trans Set.Ioc_subset_Iic_self))
      measure_Iic_lt_top).ne (by
      ext x; simp only [Set.mem_iInter, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, Tset]
      intro h; obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr (h 0).2 : (0 : ℝ) < u₀ - x)
      have hxgt := NNReal.coe_lt_coe.mpr (h m).1
      rcases le_or_gt (1 / ((m : ℝ≥0) + 1)) u₀ with hle | hlt
      · rw [NNReal.coe_sub hle] at hxgt; push_cast at hxgt; linarith
      · rw [tsub_eq_zero_of_le hlt.le, NNReal.coe_zero] at hxgt
        exact absurd (by exact_mod_cast hlt : (u₀ : ℝ) < 1 / ((m : ℝ) + 1)) (by linarith))
  refine ⟨max (u₀ / 2) (u₀ - 1 / ((m : ℝ≥0) + 1)),
    max_lt (half_lt_self hu₀) (tsub_lt_self hu₀ (by positivity)), fun u ⟨hu1, hu2⟩ ↦ ?_⟩
  have hMU_eq : μ (Set.Ioc u u₀) = μ {u₀} := by
    rw [← Set.Ioo_union_right hu2, measure_union (by simp) (measurableSet_singleton u₀),
      measure_mono_null (Set.Ioo_subset_Ioo_left ((le_max_right _ _).trans hu1)) hTm0, zero_add]
  have finIoc {b : ℝ≥0} : μ (Set.Ioc 0 b) < ∞ :=
    lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top
  obtain ⟨cU, hcU⟩ := hint.exists_eq_natCast measurableSet_Ioc (finIoc (b := u₀))
  obtain ⟨cu, hcu⟩ := hint.exists_eq_natCast measurableSet_Ioc (finIoc (b := u))
  obtain ⟨cs, hcs⟩ := hint.exists_eq_natCast (measurableSet_singleton u₀)
    (lt_of_le_of_lt (measure_mono (Set.singleton_subset_iff.mpr le_rfl)) measure_Iic_lt_top)
  have hadd : μ (Set.Ioc (0 : ℝ≥0) u₀) = μ (Set.Ioc (0 : ℝ≥0) u) + μ {u₀} := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (by positivity : (0 : ℝ≥0) ≤ u) hu2.le,
      measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, hMU_eq]
  rw [hcU, hcu, hcs, ← Nat.cast_add] at hadd
  have hnat : cU = cu + cs := by exact_mod_cast hadd
  rw [arrivalCount_def, arrivalCount_def, hcU, hcu, hcs]
  simp only [ENNReal.toNNReal_natCast, Nat.floor_natCast]; omega

/-- When `n` lies strictly inside `(β_lo * T, β_hi * T)`, `coneExitTime < T` (`0 < T - S`). -/
theorem coneExitTime_lt_of_mem_Ioo {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) (k : ℕ) {β_lo β_hi : ℝ}
    (hβ_lo : 0 < β_lo) (hβ_hi : β_lo < β_hi) {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (hlo : β_lo * (T : ℝ) < (n : ℝ)) (hhi : (n : ℝ) < β_hi * (T : ℝ)) :
    coneExitTime K k β_lo β_hi n μ T < T := by
  let M : Measure ℝ≥0 := prefixMeasure k μ
  let _ : IsLocallyFiniteMeasure M := isLocallyFiniteMeasure_finsetSum hcfg.1 _
  obtain ⟨δ, hδ_pos, hδ_eq⟩ := arrivalCount_eq_on_Icc_right (μ := M)
    (Finset.isIntegerValued_sum _ fun i _ ↦ hcfg.2.1 i) 0
  have hpos : 0 < β_hi := lt_trans hβ_lo hβ_hi
  have hgap : 0 < (β_hi * (T : ℝ) - (n : ℝ)) / (2 * β_hi) := by positivity
  let u₀ : ℝ≥0 := min δ (min (T / 2) ⟨(β_hi * (T : ℝ) - (n : ℝ)) / (2 * β_hi), hgap.le⟩)
  have hu₀_pos : 0 < u₀ := lt_min hδ_pos (lt_min (half_pos hT) hgap)
  have hu₀_le_T : u₀ ≤ T := (min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self bot_le))
  change sSup {t : ℝ≥0 | t ≤ T ∧ _} < T
  rcases Set.eq_empty_or_nonempty {t : ℝ≥0 | t ≤ T ∧ _} with hA | hA
  · rw [hA, csSup_empty, bot_eq_zero]; exact hT
  · refine lt_of_le_of_lt (csSup_le hA fun t ht ↦ ?_) (tsub_lt_self hT hu₀_pos)
    by_contra! ht_gt
    have hTt_le : T - t ≤ δ := (NNReal.coe_le_coe.mp (by
      rw [NNReal.coe_sub ht.1]; linarith [NNReal.coe_lt_coe.mpr ht_gt,
        NNReal.coe_sub hu₀_le_T])).trans (min_le_left _ _)
    have hcnt0 :
        (∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) (T - t) : ℝ) else 0) = 0 := by
      have h1 := ((arrivalCount_prefixMeasure hcfg k (T - t)).symm.trans
        (hδ_eq (T - t) ⟨bot_le, by simpa using hTt_le⟩)).trans (arrivalCount_zero M)
      simpa [Nat.cast_sum, apply_ite Nat.cast] using congrArg (Nat.cast (R := ℝ)) h1
    have hmul : β_hi * (u₀ : ℝ) ≤ (β_hi * (T : ℝ) - (n : ℝ)) / 2 :=
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        hpos.le).trans_eq (by field_simp [hpos.ne'])
    have hTu₀ : (T : ℝ) - (u₀ : ℝ) < (t : ℝ) := by
      simpa [NNReal.coe_sub hu₀_le_T] using NNReal.coe_lt_coe.mpr ht_gt
    exact ht.2 ⟨by rw [hcnt0, sub_zero]; exact (mul_le_mul_of_nonneg_left
      (NNReal.coe_le_coe.mpr ht.1) hβ_lo.le).trans_lt hlo,
      by rw [hcnt0, sub_zero]; linarith [mul_lt_mul_of_pos_left hTu₀ hpos]⟩

/-- Characterization of `coneExitTime`: attaining the exit boundary, staying strictly inside
the open cone on `(S, T]`, and determining `z_S` and `M_{≤ k}{T - S}`. -/
theorem coneExitTime_spec {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) (k : ℕ) {β_lo β_hi : ℝ}
    (hβ_lo : 0 < β_lo) (hβ_hi : β_lo < β_hi) (n : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    let S := coneExitTime K k β_lo β_hi n μ T
    let U := T - S
    let prefixCnt (u : ℝ≥0) : ℕ :=
      ∑ i : Fin K, if (i : ℕ) ≤ k then arrivalCount (μ i) u else 0
    let zS : ℤ := (n : ℤ) - (prefixCnt U : ℤ)
    0 < S ∧ S ≤ T ∧
    ((zS : ℝ) ≤ β_lo * (S : ℝ) ∨ β_hi * (S : ℝ) ≤ (zS : ℝ)) ∧
    ¬ ((zS : ℝ) ≤ β_lo * (S : ℝ) ∧ β_hi * (S : ℝ) ≤ (zS : ℝ)) ∧
    (∀ t ∈ Set.Ioc S T,
      β_lo * (t : ℝ) < (n : ℝ) - (prefixCnt (T - t) : ℝ) ∧
      (n : ℝ) - (prefixCnt (T - t) : ℝ) < β_hi * (t : ℝ)) ∧
    (0 < U →
      ((zS : ℝ) ≤ β_lo * (S : ℝ) →
        (∑ i : Fin K, if (i : ℕ) ≤ k then μ i else 0) {U} = 1 ∧
        0 ≤ zS ∧ zS = (⌊β_lo * (S : ℝ)⌋₊ : ℤ)) ∧
      (β_hi * (S : ℝ) ≤ (zS : ℝ) →
        (∑ i : Fin K, if (i : ℕ) ≤ k then μ i else 0) {U} = 0 ∧
        1 ≤ zS ∧ (zS : ℝ) = β_hi * (S : ℝ))) := by
  intro S U prefixCnt zS
  have hS_pos : 0 < S := coneExitTime_pos K k hβ_lo hβ_hi n μ hT
  have hS_le : S ≤ T := coneExitTime_le K k β_lo β_hi n μ T
  let A : Set ℝ≥0 := {t : ℝ≥0 | t ≤ T ∧ ¬ (β_lo * (t : ℝ) < (n : ℝ) -
    (∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) (T - t) : ℝ) else 0) ∧
    (n : ℝ) - (∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) (T - t) : ℝ) else 0) <
      β_hi * (t : ℝ))}
  have hBdd : BddAbove A := ⟨T, fun _ ht ↦ ht.1⟩
  have hnot_gt : ∀ t ∈ Set.Ioc S T, β_lo * (t : ℝ) < (n : ℝ) - (prefixCnt (T - t) : ℝ) ∧
      (n : ℝ) - (prefixCnt (T - t) : ℝ) < β_hi * (t : ℝ) := fun t ⟨hSt, htT⟩ ↦ by
    by_contra hneg; exact hSt.not_ge (le_csSup hBdd ⟨htT, by simpa [prefixCnt] using hneg⟩)
  let M : Measure ℝ≥0 := prefixMeasure k μ
  let _ : IsLocallyFiniteMeasure M := isLocallyFiniteMeasure_finsetSum hcfg.1 _
  have hintM : M.IsIntegerValued := Finset.isIntegerValued_sum _ fun i _ ↦ hcfg.2.1 i
  have hM_eq : (∑ i : Fin K, if (i : ℕ) ≤ k then μ i else 0) = M := by
    simp only [M, prefixMeasure, ← Finset.sum_filter]
  have hcntM (u : ℝ≥0) :
      prefixCnt u = arrivalCount M u := (arrivalCount_prefixMeasure hcfg k u).symm
  obtain ⟨δ, hδ_pos, hδ_eq⟩ := arrivalCount_eq_on_Icc_right hintM U
  have hA_ne : A.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hS_pos.ne' (by dsimp [S]; rw [coneExitTime_def]; change sSup A = 0; simp [hemp])
  have hpos : 0 < β_hi := lt_trans hβ_lo hβ_hi
  have hS_lt_cases : (zS : ℝ) ≤ β_lo * (S : ℝ) ∨ β_hi * (S : ℝ) ≤ (zS : ℝ) := by
    by_contra! hboth
    let d : ℝ≥0 := min (min S δ) ⟨(β_hi * (S : ℝ) - (zS : ℝ)) / (2 * β_hi),
      (div_pos (sub_pos.mpr hboth.2) (mul_pos two_pos hpos)).le⟩
    have hd_pos : 0 < d := lt_min (lt_min hS_pos hδ_pos)
      (div_pos (sub_pos.mpr hboth.2) (mul_pos two_pos hpos))
    obtain ⟨t, htA, hlt_t⟩ := exists_lt_of_lt_csSup hA_ne (tsub_lt_self hS_pos hd_pos)
    have ht_le_S : t ≤ S := le_csSup hBdd htA
    have hS_lt_td : (S : ℝ) < (t : ℝ) + (d : ℝ) := by
      have h1 : (S : ℝ) ≤ ((S - d + d : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr le_tsub_add
      have hlt' : ((S - d : ℝ≥0) : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr hlt_t
      rw [NNReal.coe_add] at h1; linarith
    have hU_add : T - t ≤ U + δ := NNReal.coe_le_coe.mp (by
      rw [NNReal.coe_add, NNReal.coe_sub htA.1, NNReal.coe_sub hS_le]
      linarith [NNReal.coe_le_coe.mpr ((min_le_left _ _).trans (min_le_right _ _) : d ≤ δ)])
    have hz_t : (n : ℝ) - (∑ i : Fin K, if (i : ℕ) ≤ k then
        (arrivalCount (μ i) (T - t) : ℝ) else 0) = (zS : ℝ) := by
      have h1 : (∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) (T - t) : ℝ) else 0) =
          (prefixCnt (T - t) : ℝ) := by simp [prefixCnt]
      rw [h1, hcntM, hδ_eq (T - t) ⟨tsub_le_tsub_left ht_le_S T, hU_add⟩, ← hcntM]; simp [zS]
    have hmul_ub : β_hi * (d : ℝ) ≤ (β_hi * (S : ℝ) - (zS : ℝ)) / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le).trans_eq (by field_simp [hpos.ne'])
    exact htA.2 ⟨by rw [hz_t]; exact (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht_le_S)
      hβ_lo.le).trans_lt hboth.1, by rw [hz_t]; linarith [mul_lt_mul_of_pos_left hS_lt_td hpos]⟩
  have hnot_both : ¬ ((zS : ℝ) ≤ β_lo * (S : ℝ) ∧ β_hi * (S : ℝ) ≤ (zS : ℝ)) := fun ⟨h1, h2⟩ ↦ by
    linarith [mul_lt_mul_of_pos_right hβ_hi (NNReal.coe_pos.mpr hS_pos)]
  refine ⟨hS_pos, hS_le, hS_lt_cases, hnot_both, hnot_gt, fun hU_pos ↦ ?_⟩
  obtain ⟨u_left, hu_left_lt, hleft_prop⟩ := arrivalCount_eq_on_Ico_left hintM hU_pos
  have hMU_le1 : M {U} ≤ 1 := by
    simpa [M, prefixMeasure] using finsetSum_singleton_le_one hcfg.2.2.2.1 hcfg.2.2.2.2 _ U
  obtain ⟨cs, hcs⟩ := hintM.exists_eq_natCast (measurableSet_singleton U)
    (lt_of_le_of_lt hMU_le1 (by simp))
  have hcs_le1 : cs ≤ 1 := by rw [hcs] at hMU_le1; exact_mod_cast hMU_le1
  have hzS_eq : (zS : ℝ) = (n : ℝ) - (arrivalCount M U : ℝ) := by
    simp only [zS, Int.cast_sub, Int.cast_natCast, hcntM]
  have hcnt_ge_cs : cs ≤ arrivalCount M U := by
    rcases Nat.eq_zero_or_pos cs with rfl | _
    · exact Nat.zero_le _
    · have h1 : (1 : ℝ≥0∞) ≤ M (Set.Ioc 0 U) :=
        (hcs ▸ show (cs : ℝ≥0∞) = 1 by exact_mod_cast (by omega : cs = 1)) ▸
          measure_mono (Set.singleton_subset_iff.mpr ⟨hU_pos, le_rfl⟩)
      rw [← natCast_arrivalCount_eq hintM U] at h1
      exact le_trans (by omega : cs ≤ 1) (by exact_mod_cast h1)
  refine ⟨fun hlo ↦ ?_, fun hhi ↦ ?_⟩
  · let mid : ℝ≥0 := (u_left + U) / 2
    have hu_mid : u_left ≤ mid := (le_div_iff₀ (two_pos : (0 : ℝ≥0) < 2)).mpr
      (by rw [mul_two]; exact add_le_add le_rfl hu_left_lt.le)
    have hmid_U : mid < U := (div_lt_iff₀ (two_pos : (0 : ℝ≥0) < 2)).mpr
      (by rw [mul_two]; exact add_lt_add_of_lt_of_le hu_left_lt le_rfl)
    have hmid_le_T : mid ≤ T := hmid_U.le.trans tsub_le_self
    have hmid_S : S < T - mid := NNReal.coe_lt_coe.mp (by
      rw [NNReal.coe_sub hmid_le_T]; linarith [NNReal.coe_lt_coe.mpr hmid_U, NNReal.coe_sub hS_le])
    have hcone_mid := hnot_gt (T - mid) ⟨hmid_S, tsub_le_self⟩
    rw [tsub_tsub_cancel_of_le hmid_le_T, hcntM] at hcone_mid
    have hcnt_mid_eq := hleft_prop mid ⟨hu_mid, hmid_U⟩
    rw [hcs, ENNReal.toNNReal_natCast, Nat.floor_natCast] at hcnt_mid_eq
    have hlo_mid : β_lo * (S : ℝ) < (n : ℝ) - (arrivalCount M mid : ℝ) :=
      lt_trans (mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.mpr hmid_S) hβ_lo) hcone_mid.1
    have hcs1 : cs = 1 := by
      by_contra hne; have hcs0 : cs = 0 := by omega
      rw [hcnt_mid_eq, hcs0, tsub_zero, ← hzS_eq] at hlo_mid; linarith
    have hzS_lt_plus1 : β_lo * (S : ℝ) < (zS : ℝ) + 1 := by
      rw [hcnt_mid_eq, hcs1, Nat.cast_sub (hcs1 ▸ hcnt_ge_cs), Nat.cast_one] at hlo_mid; linarith
    have hzS_nn : 0 ≤ zS := Int.le_of_lt_add_one (Int.cast_pos.mp (by
      push_cast; exact lt_trans (mul_pos hβ_lo (NNReal.coe_pos.mpr hS_pos)) hzS_lt_plus1))
    have hfl : ⌊β_lo * (S : ℝ)⌋₊ = zS.toNat := (Nat.floor_eq_iff
      (mul_nonneg hβ_lo.le (NNReal.coe_nonneg S))).mpr ⟨by
        exact_mod_cast (by rwa [Int.toNat_of_nonneg hzS_nn] : ((zS.toNat : ℤ) : ℝ) ≤ _),
        by exact_mod_cast (by rwa [Int.toNat_of_nonneg hzS_nn] : _ < ((zS.toNat : ℤ) : ℝ) + 1)⟩
    exact ⟨by rw [hM_eq, hcs, hcs1, Nat.cast_one], hzS_nn, by rw [hfl, Int.toNat_of_nonneg hzS_nn]⟩
  · have hle' : (zS : ℝ) + (cs : ℝ) ≤ β_hi * (S : ℝ) := le_of_forall_pos_lt_add fun ε hε ↦ by
      have hε_pos : 0 < ε / (2 * β_hi) := div_pos hε (mul_pos two_pos hpos)
      let δ' : ℝ≥0 := min ((U - u_left) / 2) ⟨ε / (2 * β_hi), hε_pos.le⟩
      have hδ'_pos : 0 < δ' :=
        lt_min (half_pos (tsub_pos_of_lt hu_left_lt)) (NNReal.coe_pos.mp hε_pos)
      have hδ'_le : δ' ≤ U - u_left := (min_le_left _ _).trans (half_le_self bot_le)
      let u : ℝ≥0 := U - δ'
      have hu_ge : u_left ≤ u := NNReal.coe_le_coe.mp (by
        rw [NNReal.coe_sub (hδ'_le.trans tsub_le_self)]
        linarith [NNReal.coe_le_coe.mpr hδ'_le, NNReal.coe_sub hu_left_lt.le])
      have hu_lt : u < U := tsub_lt_self hU_pos hδ'_pos
      have hu_le_T : u ≤ T := hu_lt.le.trans tsub_le_self
      have htu_S : S < T - u := NNReal.coe_lt_coe.mp (by
        rw [NNReal.coe_sub hu_le_T]; linarith [NNReal.coe_lt_coe.mpr hu_lt, NNReal.coe_sub hS_le])
      have hcnt_eq := hleft_prop u ⟨hu_ge, hu_lt⟩
      rw [hcs, ENNReal.toNNReal_natCast, Nat.floor_natCast] at hcnt_eq
      have hlt := (hnot_gt (T - u) ⟨htu_S, tsub_le_self⟩).2
      rw [tsub_tsub_cancel_of_le hu_le_T, hcntM, hcnt_eq, Nat.cast_sub hcnt_ge_cs,
        NNReal.coe_sub hu_le_T, NNReal.coe_sub (hδ'_le.trans tsub_le_self)] at hlt
      have hδ'ε : β_hi * (δ' : ℝ) ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le).trans_eq (by field_simp [hpos.ne'])
      rw [show (U : ℝ) = (T : ℝ) - (S : ℝ) from NNReal.coe_sub hS_le] at hlt; linarith
    have hcs0 : cs = 0 := by
      by_contra hne; have hcs1 : cs = 1 := by omega
      rw [hcs1, Nat.cast_one] at hle'; linarith
    rw [hcs0, Nat.cast_zero, add_zero] at hle'
    have hzS_eq_S : (zS : ℝ) = β_hi * (S : ℝ) := le_antisymm hle' hhi
    exact ⟨by rw [hM_eq, hcs, hcs0, Nat.cast_zero],
      Int.cast_pos.mp (hzS_eq_S ▸ mul_pos hpos (NNReal.coe_pos.mpr hS_pos)), hzS_eq_S⟩

/-- Single event transition of the multi-class `β`-LT policy with switch time `U`, pre-exit
cutoff `preCut`, post-exit cutoff `cut`, and post-exit threshold `β_cut`. -/
noncomputable def multiLtStep {K : ℕ} (T U : ℝ≥0) (preCut cut : ℕ) (β_cut : ℝ)
    (st : ℕ × ℤ × (Fin K → ℕ)) (ev : ℝ≥0 × Fin K) : ℕ × ℤ × (Fin K → ℕ) :=
  if ev.1 ≤ U then
    if (ev.2 : ℕ) ≤ preCut then
      if 0 < st.1 then (st.1 - 1, st.2.1 - 1, Function.update st.2.2 ev.2 (st.2.2 ev.2 + 1))
      else (0, st.2.1 - 1, st.2.2)
    else st
  else if (ev.2 : ℕ) ≤ cut then
    if 0 < st.1 then (st.1 - 1, st.2.1 - 1, Function.update st.2.2 ev.2 (st.2.2 ev.2 + 1))
    else (0, st.2.1 - 1, st.2.2)
  else if (ev.2 : ℕ) = cut + 1 then
    if 0 < st.1 ∧ β_cut * ((T : ℝ) - (ev.1 : ℝ)) ≤ (st.2.1 : ℝ) then
      (st.1 - 1, st.2.1 - 1, Function.update st.2.2 ev.2 (st.2.2 ev.2 + 1))
    else st
  else st

/-- Definitional unfolding of `multiLtStep`. -/
theorem multiLtStep_def {K : ℕ} (T U : ℝ≥0) (preCut cut : ℕ) (β_cut : ℝ)
    (st : ℕ × ℤ × (Fin K → ℕ)) (ev : ℝ≥0 × Fin K) :
    multiLtStep T U preCut cut β_cut st ev = if ev.1 ≤ U then
      if (ev.2 : ℕ) ≤ preCut then
        if 0 < st.1 then (st.1 - 1, st.2.1 - 1, Function.update st.2.2 ev.2 (st.2.2 ev.2 + 1))
        else (0, st.2.1 - 1, st.2.2)
      else st
    else if (ev.2 : ℕ) ≤ cut then
      if 0 < st.1 then (st.1 - 1, st.2.1 - 1, Function.update st.2.2 ev.2 (st.2.2 ev.2 + 1))
      else (0, st.2.1 - 1, st.2.2)
    else if (ev.2 : ℕ) = cut + 1 then
      if 0 < st.1 ∧ β_cut * ((T : ℝ) - (ev.1 : ℝ)) ≤ (st.2.1 : ℝ) then
        (st.1 - 1, st.2.1 - 1, Function.update st.2.2 ev.2 (st.2.2 ev.2 + 1))
      else st
    else st := by rfl

/-- Evaluation of `multiLtStep` over a chronological list of `K`-class arrival events starting
from initial extended inventory position `z₀ : ℤ`. -/
noncomputable def multiLtEvalList {K : ℕ} (T U : ℝ≥0) (preCut cut : ℕ) (β_cut : ℝ) (z₀ : ℤ)
    (events : List (ℝ≥0 × Fin K)) : ℕ × ℤ × (Fin K → ℕ) :=
  events.foldl (multiLtStep T U preCut cut β_cut) (z₀.toNat, z₀, fun _ ↦ 0)

/-- Definitional unfolding of `multiLtEvalList`. -/
theorem multiLtEvalList_def {K : ℕ} (T U : ℝ≥0) (preCut cut : ℕ) (β_cut : ℝ) (z₀ : ℤ)
    (events : List (ℝ≥0 × Fin K)) :
    multiLtEvalList T U preCut cut β_cut z₀ events =
      events.foldl (multiLtStep T U preCut cut β_cut) (z₀.toNat, z₀, fun _ ↦ 0) := by rfl

/-- Regime parameters `(U, preCut, cut, β_cut)` for the multi-class `β`-LT policy using the
repaired threshold partition (`β_{K - 1}` = `β ⟨K - 2, _⟩` in 0-based indexing). -/
noncomputable def multiRegimeParams (K : ℕ) (β : Fin (K - 1) → ℝ) (n : ℕ)
    (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) : ℝ≥0 × ℕ × ℕ × ℝ :=
  if hK : 2 < K then
    if (n : ℝ) < β ⟨0, by omega⟩ * (T : ℝ) then ((0 : ℝ≥0), 0, 0, β ⟨0, by omega⟩)
    else if β ⟨K - 2, by omega⟩ * (T : ℝ) < (n : ℝ) then
      ((0 : ℝ≥0), K - 2, K - 2, β ⟨K - 2, by omega⟩)
    else
      let j : Fin (K - 2) :=
        match (List.finRange (K - 2)).find?
            (fun r ↦ decide ((n : ℝ) ≤ β ⟨r.1 + 1, by omega⟩ * (T : ℝ))) with
        | some r => r | none => ⟨K - 3, by omega⟩
      let k : ℕ := j.1 + 1
      let S : ℝ≥0 := coneExitTime K k (β ⟨j.1, by omega⟩) (β ⟨j.1 + 1, by omega⟩) n μ T
      let U : ℝ≥0 := T - S
      let zS : ℤ := (n : ℤ) -
        ∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) U : ℤ) else 0
      if (zS : ℝ) ≤ β ⟨j.1, by omega⟩ * (S : ℝ) then (U, k, k - 1, β ⟨j.1, by omega⟩)
      else (U, k, k, β ⟨j.1 + 1, by omega⟩)
  else ((0 : ℝ≥0), 0, 0, 0)

/-- Definitional unfolding of `multiRegimeParams`. -/
theorem multiRegimeParams_def (K : ℕ) (β : Fin (K - 1) → ℝ) (n : ℕ)
    (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) :
    multiRegimeParams K β n μ T = if hK : 2 < K then
      if (n : ℝ) < β ⟨0, by omega⟩ * (T : ℝ) then ((0 : ℝ≥0), 0, 0, β ⟨0, by omega⟩)
      else if β ⟨K - 2, by omega⟩ * (T : ℝ) < (n : ℝ) then
        ((0 : ℝ≥0), K - 2, K - 2, β ⟨K - 2, by omega⟩)
      else
        let j : Fin (K - 2) := match (List.finRange (K - 2)).find?
            (fun r ↦ decide ((n : ℝ) ≤ β ⟨r.1 + 1, by omega⟩ * (T : ℝ))) with
          | some r => r | none => ⟨K - 3, by omega⟩
        let k : ℕ := j.1 + 1
        let S : ℝ≥0 := coneExitTime K k (β ⟨j.1, by omega⟩) (β ⟨j.1 + 1, by omega⟩) n μ T
        let U : ℝ≥0 := T - S
        let zS : ℤ := (n : ℤ) -
          ∑ i : Fin K, if (i : ℕ) ≤ k then (arrivalCount (μ i) U : ℤ) else 0
        if (zS : ℝ) ≤ β ⟨j.1, by omega⟩ * (S : ℝ) then (U, k, k - 1, β ⟨j.1, by omega⟩)
        else (U, k, k, β ⟨j.1 + 1, by omega⟩)
    else ((0 : ℝ≥0), 0, 0, 0) := by rfl

/-- In the intermediate regime `β₀ * T ≤ n ≤ β_{K - 2} * T`, the selected cone index `j`
satisfies `β_j * T ≤ n ≤ β_{j + 1} * T`. -/
theorem multiRegimeParams_cone_bounds {K : ℕ} (hK : 2 < K) {β : Fin (K - 1) → ℝ}
    {n : ℕ} {T : ℝ≥0} (hlow : ¬ (n : ℝ) < β ⟨0, by omega⟩ * (T : ℝ))
    (hhigh : ¬ β ⟨K - 2, by omega⟩ * (T : ℝ) < (n : ℝ)) :
    let j : Fin (K - 2) :=
      match (List.finRange (K - 2)).find?
          (fun r ↦ decide ((n : ℝ) ≤ β ⟨r.1 + 1, by omega⟩ * (T : ℝ))) with
      | some r => r | none => ⟨K - 3, by omega⟩
    β ⟨j.1, by omega⟩ * (T : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ β ⟨j.1 + 1, by omega⟩ * (T : ℝ) := by
  let fn : Fin (K - 2) → Bool := fun r ↦ decide ((n : ℝ) ≤ β ⟨r.1 + 1, by omega⟩ * (T : ℝ))
  have haux : ∀ opt : Option (Fin (K - 2)), (List.finRange (K - 2)).find? fn = opt →
      let j : Fin (K - 2) := match opt with | some r => r | none => ⟨K - 3, by omega⟩
      β ⟨j.1, by omega⟩ * (T : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ β ⟨j.1 + 1, by omega⟩ * (T : ℝ) := by
    intro opt hopt; cases opt with
    | none =>
      have hnone := List.find?_eq_none.mp hopt ⟨K - 3, by omega⟩ (List.mem_finRange _)
      have hidx : (⟨(⟨K - 3, by omega⟩ : Fin (K - 2)).1 + 1, by omega⟩ : Fin (K - 1)) =
          ⟨K - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      exact absurd (decide_eq_true (by dsimp [fn]; rw [hidx]; exact not_lt.mp hhigh)) hnone
    | some r =>
      refine ⟨?_, decide_eq_true_eq.mp (List.find?_some (p := fn) hopt)⟩
      rcases Nat.eq_zero_or_pos r.1 with hr0 | hr_pos
      · exact (show (⟨r.1, by omega⟩ : Fin (K - 1)) = ⟨0, by omega⟩ from Fin.ext hr0) ▸
          not_lt.mp hlow
      · obtain ⟨_, as, bs, hsplit, hfalse⟩ := List.find?_eq_some_iff_append.mp hopt
        let rprev : Fin (K - 2) := ⟨r.1 - 1, by omega⟩
        have hpw : (List.finRange (K - 2)).Pairwise (· < ·) :=
          List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp [Fin.lt_def, hij]
        have hmem_as : rprev ∈ as := by
          have hmem := List.mem_finRange rprev; rw [hsplit, List.mem_append, List.mem_cons] at hmem
          rcases hmem with ha | heq | hb
          · exact ha
          · exact absurd (congrArg Fin.val heq) (by dsimp [rprev]; omega)
          · rw [hsplit, List.pairwise_append] at hpw
            exact absurd ((List.pairwise_cons.mp hpw.2.1).1 rprev hb)
              (not_lt.mpr (by change rprev.1 ≤ r.1; dsimp [rprev]; omega))
        have hlt_p : β ⟨rprev.1 + 1, by omega⟩ * (T : ℝ) < (n : ℝ) := by
          simpa [fn] using hfalse rprev hmem_as
        exact (show (⟨r.1, by omega⟩ : Fin (K - 1)) = ⟨rprev.1 + 1, by omega⟩ from
          Fin.ext (by dsimp [rprev]; omega)) ▸ hlt_p.le
  exact haux _ rfl

/-- Multi-class `β`-LT policy outcome `(finalPhysInv, finalExtInv, acceptedCounts)` over `[0, T]`.
-/
noncomputable def multiLTPolicy (K : ℕ) (β : Fin (K - 1) → ℝ) (n : ℕ)
    (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) : ℕ × ℤ × (Fin K → ℕ) :=
  let (U, preCut, cut, β_cut) := multiRegimeParams K β n μ T
  multiLtEvalList T U preCut cut β_cut n (multiArrivalEvents K μ T)

/-- Definitional unfolding of `multiLTPolicy`. -/
theorem multiLTPolicy_def (K : ℕ) (β : Fin (K - 1) → ℝ) (n : ℕ)
    (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) :
    multiLTPolicy K β n μ T =
      let (U, preCut, cut, β_cut) := multiRegimeParams K β n μ T
      multiLtEvalList T U preCut cut β_cut n (multiArrivalEvents K μ T) := by rfl

/-- Revenue collected by the multi-class `β`-LT policy over `[0, T]`. -/
noncomputable def multiPolicyRevenue (K : ℕ) (p : Fin K → ℝ) (β : Fin (K - 1) → ℝ)
    (n : ℕ) (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) : ℝ :=
  ∑ i : Fin K, p i * ((multiLTPolicy K β n μ T).2.2 i : ℝ)

/-- Definitional unfolding of `multiPolicyRevenue`. -/
theorem multiPolicyRevenue_def (K : ℕ) (p : Fin K → ℝ) (β : Fin (K - 1) → ℝ)
    (n : ℕ) (μ : Fin K → Measure ℝ≥0) (T : ℝ≥0) :
    multiPolicyRevenue K p β n μ T =
      ∑ i : Fin K, p i * ((multiLTPolicy K β n μ T).2.2 i : ℝ) := by rfl

/-- Expected regret of the multi-class `β`-LT policy relative to `K`-class hindsight optimality. -/
noncomputable def multiRegret (K : ℕ) (p : Fin K → ℝ) (lam : Fin K → ℝ≥0)
    (β : Fin (K - 1) → ℝ) (n : ℕ) (T : ℝ≥0) : ℝ :=
  ∫ ω, (multiHindsightRevenue K p n ω T - multiPolicyRevenue K p β n ω T)
    ∂canonicalMultiClassMeasure K lam

/-- Definitional unfolding of `multiRegret`. -/
theorem multiRegret_def (K : ℕ) (p : Fin K → ℝ) (lam : Fin K → ℝ≥0)
    (β : Fin (K - 1) → ℝ) (n : ℕ) (T : ℝ≥0) :
    multiRegret K p lam β n T =
      ∫ ω, (multiHindsightRevenue K p n ω T - multiPolicyRevenue K p β n ω T)
        ∂canonicalMultiClassMeasure K lam := by rfl

end Papers.arxiv_2403_11443
