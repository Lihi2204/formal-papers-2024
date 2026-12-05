module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Kasper Green Larsen, André
   Nusser, Eva Rotenberg, Yanheng Wang, "Approximating Klee's Measure Problem and a Lower Bound
   for Union Volume Estimation", arXiv:2410.00996, https://arxiv.org/abs/2410.00996. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic

/-!
# Core Definitions for Klee's Measure Problem and Union Volume Estimation

This module formalizes the shared geometric, probabilistic, and query-complexity definitions of
Karl Bringmann, Kasper Green Larsen, André Nusser, Eva Rotenberg, and Yanheng Wang,
*"Approximating Klee's Measure Problem and a Lower Bound for Union Volume Estimation"*
(`arXiv:2410.00996`, `main-arxiv.tex`).

## Main definitions

* `Papers.arxiv_2410_00996.Box`: axis-aligned closed boxes `[a₁, b₁] × ⋯ × [a_d, b_d] ⊆ ℝ^d`,
  with volume, side lengths, intersection, and union volume `kleeVolume` (§1, §4.1).
* `Papers.arxiv_2410_00996.IsEpsApprox` and `IsTwoApprox`: relative `(1 + ε)`-approximation
  and `2`-approximation predicates (§1.1, §4.1, §4.3, §5).
* `Papers.arxiv_2410_00996.IsPSample`: Definition 1 (`main-arxiv.tex:401-404`), homogeneous
  Poisson `p`-samples of measurable subsets `U ⊆ ℝ^d` backed by
  `TauCeti.Probability.IsPoissonRandomMeasure`, together with restriction and disjoint-union
  closure (`main-arxiv.tex:407-410`).
* `Papers.arxiv_2410_00996.HasBoxType`, `BoxClassPartition`, `AreSimilarTypes`,
  `AreDissimilarTypes`: Definition 2 (`main-arxiv.tex:485-488`) and Definition 3
  (`main-arxiv.tex:546-548`) classifying proper boxes by dyadic side-length exponents.
* `Papers.arxiv_2410_00996.SignElem`, `SignVec`, `GapHammingTree`: the `Query-Gap-Hamming`
  promise problem and adaptive query algorithms (§5).
* `Papers.arxiv_2410_00996.RandomizedUnionQueryAlg`, `unitCubeBlowUp`,
  `IsAxisAlignedPolygon2D`, `AreEquiponderous`: the discrete and continuous union volume query
  models and the unit-cube blow-up `φ` (§1.1, §5, §6).
-/

public section

namespace Papers.arxiv_2410_00996

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ## Axis-aligned boxes and Klee's measure in `ℝ^d` (§1, §4.1) -/

/-- An axis-aligned closed box `[lower 0, upper 0] × ⋯ × [lower (d-1), upper (d-1)]` in `ℝ^d`
(`main-arxiv.tex:113, 394`). -/
@[ext]
structure Box (d : ℕ) where
  /-- Lower corner coordinates `(a₁, …, a_d)`. -/
  lower : Fin d → ℝ
  /-- Upper corner coordinates `(b₁, …, b_d)`. -/
  upper : Fin d → ℝ

namespace Box

variable {d : ℕ}

instance : Inhabited (Box d) := ⟨⟨0, 1⟩⟩

/-- Point-set `[a₁, b₁] × ⋯ × [a_d, b_d] ⊆ ℝ^d` represented by `B`. -/
def toSet (B : Box d) : Set (Fin d → ℝ) :=
  Set.Icc B.lower B.upper

/-- Point-set of an explicit `Box.mk`. -/
@[simp]
theorem toSet_mk (lo hi : Fin d → ℝ) : (Box.mk lo hi).toSet = Set.Icc lo hi := by rfl

/-- Membership in `B.toSet` holds iff every coordinate lies in `[B.lower k, B.upper k]`. -/
theorem mem_toSet_iff {B : Box d} {x : Fin d → ℝ} :
    x ∈ B.toSet ↔ ∀ k, B.lower k ≤ x k ∧ x k ≤ B.upper k := by
  simp only [toSet, Set.mem_Icc, Pi.le_def]
  exact ⟨fun h k ↦ ⟨h.1 k, h.2 k⟩, fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩⟩

/-- Every axis-aligned closed box is Borel-measurable. -/
@[measurability]
theorem measurableSet_toSet (B : Box d) : MeasurableSet B.toSet :=
  isClosed_Icc.measurableSet

/-- Side length `b_k - a_k` of box `B` along coordinate `k` (`main-arxiv.tex:394, 487`). -/
def sideLength (B : Box d) (k : Fin d) : ℝ :=
  B.upper k - B.lower k

/-- Side length of an explicit `Box.mk`. -/
@[simp]
theorem sideLength_mk (lo hi : Fin d → ℝ) (k : Fin d) :
    (Box.mk lo hi).sideLength k = hi k - lo k := by rfl

/-- Side length expressed as `B.upper k - B.lower k`. -/
theorem sideLength_eq_sub (B : Box d) (k : Fin d) :
    B.sideLength k = B.upper k - B.lower k := by rfl

/-- A box is proper (non-degenerate with positive volume) if `lower k < upper k` in every
dimension `k`. -/
def IsProper (B : Box d) : Prop :=
  ∀ k, B.lower k < B.upper k

/-- Coordinatewise characterization of `Box.IsProper`. -/
theorem isProper_iff {B : Box d} :
    B.IsProper ↔ ∀ k, B.lower k < B.upper k := by rfl

/-- Strict coordinate inequality for a proper box. -/
theorem IsProper.lt {B : Box d} (h : B.IsProper) (k : Fin d) :
    B.lower k < B.upper k := h k

/-- Non-strict coordinate inequality `lower ≤ upper` for a proper box. -/
theorem IsProper.le {B : Box d} (h : B.IsProper) :
    B.lower ≤ B.upper := fun k ↦ (h k).le

/-- Positive side length along coordinate `k` for a proper box. -/
theorem IsProper.sideLength_pos {B : Box d} (h : B.IsProper) (k : Fin d) :
    0 < B.sideLength k := sub_pos.mpr (h k)

/-- Characterization of `Box.IsProper` in terms of positive side lengths. -/
theorem isProper_iff_sideLength_pos {B : Box d} :
    B.IsProper ↔ ∀ k, 0 < B.sideLength k := by
  simp only [IsProper, sideLength, sub_pos]

/-- Exact `ℝ≥0∞` Lebesgue volume of `B.toSet` as a product of coordinate lengths. -/
theorem volume_toSet (B : Box d) :
    volume B.toSet = ∏ k : Fin d, ENNReal.ofReal (B.sideLength k) :=
  Real.volume_Icc_pi

/-- Every closed box has finite Lebesgue volume. -/
theorem volume_toSet_lt_top (B : Box d) : volume B.toSet < ∞ := by
  rw [volume_toSet]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

/-- Real-valued Lebesgue volume `Vol(B)` of an axis-aligned box (`main-arxiv.tex:394`). -/
noncomputable def vol (B : Box d) : ℝ :=
  (volume B.toSet).toReal

/-- Real volume of `B` as `(volume B.toSet).toReal`. -/
theorem vol_eq_toReal (B : Box d) : B.vol = (volume B.toSet).toReal := by rfl

/-- Box volume is always nonnegative. -/
theorem vol_nonneg (B : Box d) : 0 ≤ B.vol :=
  ENNReal.toReal_nonneg

/-- Box volume equals `∏ k, max 0 (upper k - lower k)`. -/
theorem vol_eq_prod_max (B : Box d) :
    B.vol = ∏ k : Fin d, max 0 (B.sideLength k) := by
  rw [vol, volume_toSet, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun k _ ↦ ENNReal.toReal_ofReal'.trans (max_comm _ _)

/-- When `B.lower ≤ B.upper`, the volume of `B` is the product of its side lengths. -/
theorem vol_eq_prod_of_le {B : Box d} (h : B.lower ≤ B.upper) :
    B.vol = ∏ k : Fin d, B.sideLength k := by
  rw [vol, toSet]
  simpa only [sideLength] using Real.volume_Icc_pi_toReal h

/-- A box has strictly positive volume if and only if it is proper. -/
theorem vol_pos_iff {B : Box d} : 0 < B.vol ↔ B.IsProper := by
  constructor
  · intro hpos k
    by_contra hk
    push Not at hk
    have hzero : ENNReal.ofReal (B.sideLength k) = 0 :=
      ENNReal.ofReal_eq_zero.mpr (by simp [sideLength]; linarith)
    have hvol0 : volume B.toSet = 0 := by
      rw [volume_toSet]
      exact Finset.prod_eq_zero (Finset.mem_univ k) hzero
    simp [vol, hvol0] at hpos
  · intro hprop
    have hle : B.lower ≤ B.upper := fun k ↦ (hprop k).le
    rw [vol_eq_prod_of_le hle]
    exact Finset.prod_pos fun k _ ↦ sub_pos.mpr (hprop k)

/-- Coordinatewise intersection of two axis-aligned boxes. -/
def inter (B₁ B₂ : Box d) : Box d where
  lower := B₁.lower ⊔ B₂.lower
  upper := B₁.upper ⊓ B₂.upper

/-- Point-set of `B₁.inter B₂` is the set intersection `B₁.toSet ∩ B₂.toSet`. -/
@[simp]
theorem toSet_inter (B₁ B₂ : Box d) :
    (B₁.inter B₂).toSet = B₁.toSet ∩ B₂.toSet :=
  Set.Icc_inter_Icc.symm

/-- Side length of `B₁.inter B₂` is at most that of `B₁`. -/
theorem sideLength_inter_le_left (B₁ B₂ : Box d) (k : Fin d) :
    (B₁.inter B₂).sideLength k ≤ B₁.sideLength k :=
  sub_le_sub inf_le_left le_sup_left

/-- Side length of `B₁.inter B₂` is at most that of `B₂`. -/
theorem sideLength_inter_le_right (B₁ B₂ : Box d) (k : Fin d) :
    (B₁.inter B₂).sideLength k ≤ B₂.sideLength k :=
  sub_le_sub inf_le_right le_sup_right

/-- Symmetry of intersection volume `(B₁.inter B₂).vol = (B₂.inter B₁).vol`. -/
theorem vol_inter_comm (B₁ B₂ : Box d) :
    (B₁.inter B₂).vol = (B₂.inter B₁).vol := by
  simp only [vol, toSet_inter, Set.inter_comm]

end Box

/-- Union `⋃ i, O_i ⊆ ℝ^d` of `n` axis-aligned boxes (`main-arxiv.tex:396`). -/
def boxUnion {d n : ℕ} (O : Fin n → Box d) : Set (Fin d → ℝ) :=
  ⋃ i : Fin n, (O i).toSet

/-- Membership in `boxUnion O` holds iff the point lies in some `(O i).toSet`. -/
theorem mem_boxUnion_iff {d n : ℕ} {O : Fin n → Box d} {x : Fin d → ℝ} :
    x ∈ boxUnion O ↔ ∃ i, x ∈ (O i).toSet := by
  simp [boxUnion]

/-- The union of finitely many axis-aligned boxes is measurable. -/
@[measurability]
theorem measurableSet_boxUnion {d n : ℕ} (O : Fin n → Box d) :
    MeasurableSet (boxUnion O) :=
  MeasurableSet.iUnion fun i ↦ (O i).measurableSet_toSet

/-- The union of finitely many axis-aligned boxes has finite Lebesgue measure. -/
theorem volume_boxUnion_lt_top {d n : ℕ} (O : Fin n → Box d) :
    volume (boxUnion O) < ∞ := by
  refine (measure_iUnion_fintype_le volume fun i ↦ (O i).toSet).trans_lt ?_
  exact ENNReal.sum_lt_top.mpr fun i _ ↦ (O i).volume_toSet_lt_top

/-- Klee's measure `V := Vol(⋃_{i=1}^n O_i)` of a family of `n` boxes (`main-arxiv.tex:396`). -/
noncomputable def kleeVolume {d n : ℕ} (O : Fin n → Box d) : ℝ :=
  (volume (boxUnion O)).toReal

/-- Real union volume `kleeVolume O` as `(volume (boxUnion O)).toReal`. -/
theorem kleeVolume_eq_toReal {d n : ℕ} (O : Fin n → Box d) :
    kleeVolume O = (volume (boxUnion O)).toReal := by rfl

/-- Klee's measure is always nonnegative. -/
theorem kleeVolume_nonneg {d n : ℕ} (O : Fin n → Box d) : 0 ≤ kleeVolume O :=
  ENNReal.toReal_nonneg

/-- Every individual box has volume at most the union volume `kleeVolume O`. -/
theorem vol_le_kleeVolume {d n : ℕ} (O : Fin n → Box d) (i : Fin n) :
    (O i).vol ≤ kleeVolume O := by
  exact ENNReal.toReal_mono (volume_boxUnion_lt_top O).ne
    (measure_mono (Set.subset_iUnion (fun j ↦ (O j).toSet) i))

/-! ## Relative approximation predicates (§1.1, §4.1, §4.3, §5) -/

/-- `est` is a `(1 + ε)`-approximation to `V` in the sense of `main-arxiv.tex:630, 712`, i.e.,
`est ∈ [(1 - ε) V, (1 + ε) V]`, equivalently `|est - V| ≤ ε * V`. -/
def IsEpsApprox (ε V est : ℝ) : Prop :=
  |est - V| ≤ ε * V

/-- Absolute-error characterization of `IsEpsApprox`. -/
theorem isEpsApprox_iff {ε V est : ℝ} :
    IsEpsApprox ε V est ↔ |est - V| ≤ ε * V := by rfl

/-- Equivalent interval form of `IsEpsApprox`. -/
theorem isEpsApprox_iff_mem_Icc {ε V est : ℝ} :
    IsEpsApprox ε V est ↔ (1 - ε) * V ≤ est ∧ est ≤ (1 + ε) * V := by
  rw [IsEpsApprox, abs_sub_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- `est` is a multiplicative `2`-approximation to `V` (`est ∈ [V / 2, 2 V]`,
`main-arxiv.tex:430, 478, 665`). -/
def IsTwoApprox (V est : ℝ) : Prop :=
  V / 2 ≤ est ∧ est ≤ 2 * V

/-- Interval characterization of `IsTwoApprox`. -/
theorem isTwoApprox_iff {V est : ℝ} :
    IsTwoApprox V est ↔ V / 2 ≤ est ∧ est ≤ 2 * V := by rfl

/-! ## Definition 1: Homogeneous Poisson `p`-samples (`main-arxiv.tex:401-410`) -/

/-- **Definition 1 (`p`-sample, `main-arxiv.tex:401-404`)**: A random finite point set
`S : Ω → Finset (ℝ^d)` on probability space `(Ω, P)` is a `p`-sample of `U ⊆ ℝ^d` at rate `p ≥ 0`
(generalizing `p ∈ [0, 1]` to arbitrary rates `p : ℝ≥0`, as needed when `p = 8 / (ε² Ṽ)`) if
`S ω ⊆ U` everywhere and its empirical counting measure `∑ x ∈ S ω, δ_x` is a Poisson random
measure with intensity `p · Vol|_U`. -/
structure IsPSample {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set (Fin d → ℝ)) (p : ℝ≥0)
    (S : Ω → Finset (Fin d → ℝ)) : Prop where
  /-- Every sampled point lies inside `U`. -/
  subset_set : ∀ ω, (↑(S ω) : Set (Fin d → ℝ)) ⊆ U
  /-- Empirical Dirac sum forms a Poisson random measure of intensity `p • volume.restrict U`. -/
  isPoisson : TauCeti.Probability.IsPoissonRandomMeasure P
    (fun ω ↦ ∑ x ∈ S ω, Measure.dirac x)
    ((p : ℝ≥0∞) • volume.restrict U)

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

private theorem restrict_biUnion_finset_eq {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    {I : Finset ι} {D : ι → Set α}
    (hD_meas : ∀ i ∈ I, MeasurableSet (D i))
    (hD_disj : (I : Set ι).PairwiseDisjoint D) :
    (∑ i ∈ I, μ.restrict (D i)) = μ.restrict (⋃ i ∈ I, D i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hmeas_s : MeasurableSet (⋃ i ∈ s, D i) :=
        MeasurableSet.biUnion s.countable_toSet fun i hi ↦
          hD_meas i (Finset.mem_insert_of_mem hi)
      have hdisj_as : Disjoint (D a) (⋃ i ∈ s, D i) :=
        Set.disjoint_iUnion₂_right.mpr fun i hi ↦
          hD_disj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
            (ne_of_mem_of_not_mem hi ha).symm
      have hih := ih (fun i hi ↦ hD_meas i (Finset.mem_insert_of_mem hi))
        (hD_disj.subset (Finset.subset_insert a s))
      rw [Finset.sum_insert ha, hih, Finset.set_biUnion_insert]
      ext E hE
      rw [FunLike.coe_add, Pi.add_apply, Measure.restrict_apply hE, Measure.restrict_apply hE,
        Measure.restrict_apply hE, Set.inter_union_distrib_left,
        measure_union (hdisj_as.mono Set.inter_subset_right Set.inter_subset_right)
          (hE.inter hmeas_s)]

private theorem iIndepFun_bool_of_indepFun {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : Ω → β} (h : IndepFun f g P) :
    iIndepFun (fun b : Bool ↦ if b then g else f) P := by
  have hcases_all : ∀ T : Finset Bool,
      T = ∅ ∨ T = {false} ∨ T = {true} ∨ T = {false, true} := by
    decide
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  rcases hcases_all S with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · have hind := h.measure_inter_preimage_eq_mul _ _
      (hsets false (by simp)) (hsets true (by simp))
    have hL : (⋂ i ∈ ({false, true} : Finset Bool),
        (if i then g else f) ⁻¹' sets i) = f ⁻¹' sets false ∩ g ⁻¹' sets true := by
      ext ω
      simp
    have hR : (∏ i ∈ ({false, true} : Finset Bool),
        P ((if i then g else f) ⁻¹' sets i)) = P (f ⁻¹' sets false) * P (g ⁻¹' sets true) := by
      simp
    rw [hL, hR]
    exact hind

namespace IsPSample

/-- Empirical counting measure evaluated on `A` counts points of `S ω` lying in `A`. -/
theorem sum_dirac_apply {d : ℕ} {Ω : Type*} {S : Ω → Finset (Fin d → ℝ)}
    {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) (ω : Ω)
    [DecidablePred (· ∈ A)] :
    (∑ x ∈ S ω, Measure.dirac x) A = (((S ω).filter (· ∈ A)).card : ℝ≥0∞) := by
  rw [measure_finset_sum_apply, Finset.card_filter]
  simp only [Measure.dirac_apply' _ hA, Set.indicator_apply, Pi.one_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {U : Set (Fin d → ℝ)} {p : ℝ≥0} {S : Ω → Finset (Fin d → ℝ)}

/-- **Definition 1 count law (`main-arxiv.tex:402-403`)**: For any measurable subset `U' ⊆ U` of
finite Lebesgue volume, the intersection cardinality `|S ∩ U'|` has law
`Pois(p · Vol(U'))`. -/
theorem hasLaw_card_inter (hS : IsPSample P U p S) {U' : Set (Fin d → ℝ)}
    (hU'sub : U' ⊆ U) (hU'meas : MeasurableSet U') (hU'fin : volume U' < ∞)
    [DecidablePred (· ∈ U')] :
    HasLaw (fun ω ↦ ((S ω).filter (· ∈ U')).card)
      (poissonMeasure (p * (volume U').toNNReal)) P := by
  have hInt : ((p : ℝ≥0∞) • volume.restrict U) U' = (p : ℝ≥0∞) * volume U' := by
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hU'meas,
      Set.inter_eq_self_of_subset_left hU'sub]
  have hfin : ((p : ℝ≥0∞) • volume.restrict U) U' < ∞ := by
    rw [hInt]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hU'fin
  have hlaw := hS.isPoisson.hasLaw_natFloor hU'meas hfin
  have hrate : (((p : ℝ≥0∞) • volume.restrict U) U').toNNReal = p * (volume U').toNNReal := by
    rw [hInt, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
  have hfun : (fun ω ↦ ⌊(((∑ x ∈ S ω, Measure.dirac x) U')).toNNReal⌋₊) =
      fun ω ↦ ((S ω).filter (· ∈ U')).card := by
    ext ω
    rw [sum_dirac_apply hU'meas ω, ENNReal.toNNReal_natCast, Nat.floor_natCast]
  simpa only [hfun, hrate] using hlaw

/-- Total sample count `|S|` follows `Pois(p · Vol(U))` (`main-arxiv.tex:406`). -/
theorem hasLaw_card (hS : IsPSample P U p S) (hUmeas : MeasurableSet U) (hUfin : volume U < ∞) :
    HasLaw (fun ω ↦ (S ω).card) (poissonMeasure (p * (volume U).toNNReal)) P := by
  classical
  have hfilter : (fun ω ↦ ((S ω).filter (· ∈ U)).card) = fun ω ↦ (S ω).card := by
    ext ω
    congr 1
    exact Finset.filter_true_of_mem fun x hx ↦ hS.subset_set ω hx
  simpa only [hfilter] using hS.hasLaw_card_inter Set.Subset.rfl hUmeas hUfin

/-- **Property (i) (`main-arxiv.tex:408`)**: Restricting a `p`-sample `S` of `U` to any measurable
subset `U' ⊆ U` yields a `p`-sample `S ∩ U'` of `U'`. -/
theorem inter (hS : IsPSample P U p S) {U' : Set (Fin d → ℝ)}
    (hU'sub : U' ⊆ U) (hU'meas : MeasurableSet U') [DecidablePred (· ∈ U')] :
    IsPSample P U' p (fun ω ↦ (S ω).filter (· ∈ U')) where
  subset_set _ _ hx := (Finset.mem_filter.mp hx).2
  isPoisson := by
    have hrest := hS.isPoisson.restrict hU'meas
    have hmeas_eq : (fun ω ↦ (∑ x ∈ S ω, Measure.dirac x).restrict U') =
        fun ω ↦ ∑ x ∈ (S ω).filter (· ∈ U'), Measure.dirac x := by
      ext ω A hA
      rw [Measure.restrict_apply hA, measure_finset_sum_apply, measure_finset_sum_apply,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Measure.dirac_apply' _ (hA.inter hU'meas), Measure.dirac_apply' _ hA]
      by_cases hx : x ∈ U'
      · by_cases hxA : x ∈ A <;> simp [hx, hxA]
      · simp [hx]
    have hint_eq : (((p : ℝ≥0∞) • volume.restrict U).restrict U') =
        (p : ℝ≥0∞) • volume.restrict U' := by
      ext A hA
      rw [Measure.restrict_apply hA, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
        smul_eq_mul, Measure.restrict_apply (hA.inter hU'meas), Measure.restrict_apply hA,
        Set.inter_assoc, Set.inter_eq_self_of_subset_left hU'sub]
    simpa only [hmeas_eq, hint_eq] using hrest

/-- **Property (ii) (`main-arxiv.tex:409`, finite pairwise-disjoint form)**: Taking the union of
independent `p`-samples `S_i` on pairwise disjoint measurable sets `D_i` produces a `p`-sample of
`⋃ i ∈ I, D_i`. -/
theorem biUnion_disjoint {ι : Type*} [DecidableEq (Fin d → ℝ)] {I : Finset ι}
    {D : ι → Set (Fin d → ℝ)} {S : ι → Ω → Finset (Fin d → ℝ)}
    (hD_meas : ∀ i ∈ I, MeasurableSet (D i))
    (hD_disj : (I : Set ι).PairwiseDisjoint D)
    (hS : ∀ i ∈ I, IsPSample P (D i) p (S i))
    (hind : ProbabilityTheory.iIndepFun
      (fun (i : I) ω ↦ ∑ x ∈ S i.1 ω, Measure.dirac x) P) :
    IsPSample P (⋃ i ∈ I, D i) p (fun ω ↦ I.biUnion fun i ↦ S i ω) where
  subset_set ω x hx := by
    rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
    exact Set.mem_biUnion hi ((hS i hi).subset_set ω hxi)
  isPoisson := by
    classical
    have hsup := TauCeti.Probability.isPoissonRandomMeasure_finsetSum
      (s := I) (fun i hi ↦ (hS i hi).isPoisson) hind
    have hsum_dirac : (fun ω ↦ ∑ i ∈ I, ∑ x ∈ S i ω, Measure.dirac x) =
        fun ω ↦ ∑ x ∈ I.biUnion (fun i ↦ S i ω), Measure.dirac x := by
      funext ω
      have hpdisj : (I : Set ι).PairwiseDisjoint (fun i ↦ S i ω) := by
        intro i hi j hj hij
        refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
        exact Set.disjoint_left.mp (hD_disj hi hj hij)
          ((hS i hi).subset_set ω hxi) ((hS j hj).subset_set ω hxj)
      exact (Finset.sum_biUnion hpdisj).symm
    have hsum_int : (∑ i ∈ I, (p : ℝ≥0∞) • volume.restrict (D i)) =
        (p : ℝ≥0∞) • volume.restrict (⋃ i ∈ I, D i) := by
      rw [← Finset.smul_sum, restrict_biUnion_finset_eq volume hD_meas hD_disj]
    simpa only [hsum_dirac, hsum_int] using hsup

/-- Binary form of Property (ii) (`main-arxiv.tex:409`): union of independent `p`-samples of two
disjoint measurable sets `U₁, U₂`. -/
theorem union_disjoint [DecidableEq (Fin d → ℝ)] [IsProbabilityMeasure P]
    {U₁ U₂ : Set (Fin d → ℝ)} {S₁ S₂ : Ω → Finset (Fin d → ℝ)}
    (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂) (hdisj : Disjoint U₁ U₂)
    (hS₁ : IsPSample P U₁ p S₁) (hS₂ : IsPSample P U₂ p S₂)
    (hind : ProbabilityTheory.IndepFun
      (fun ω ↦ ∑ x ∈ S₁ ω, Measure.dirac x)
      (fun ω ↦ ∑ x ∈ S₂ ω, Measure.dirac x) P) :
    IsPSample P (U₁ ∪ U₂) p (fun ω ↦ S₁ ω ∪ S₂ ω) := by
  let D : Bool → Set (Fin d → ℝ) := fun b ↦ if b then U₂ else U₁
  let S' : Bool → Ω → Finset (Fin d → ℝ) := fun b ↦ if b then S₂ else S₁
  have hD_meas : ∀ b ∈ (Finset.univ : Finset Bool), MeasurableSet (D b) := by
    intro b _; cases b <;> assumption
  have hD_disj : ((Finset.univ : Finset Bool) : Set Bool).PairwiseDisjoint D := by
    intro a _ b _ hab
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (hab rfl).elim
  have hS' : ∀ b ∈ (Finset.univ : Finset Bool), IsPSample P (D b) p (S' b) := by
    intro b _; cases b <;> assumption
  have hind' : ProbabilityTheory.iIndepFun
      (fun (b : (Finset.univ : Finset Bool)) ω ↦ ∑ x ∈ S' b.1 ω, Measure.dirac x) P := by
    have hfun_eq :
        (fun b : Bool ↦ if b then (fun ω ↦ ∑ x ∈ S₂ ω, Measure.dirac x)
          else (fun ω ↦ ∑ x ∈ S₁ ω, Measure.dirac x)) =
        (fun b : Bool ↦ fun ω ↦ ∑ x ∈ S' b ω, Measure.dirac x) := by
      ext b ω
      cases b <;> rfl
    have hpair : ProbabilityTheory.iIndepFun
        (fun b : Bool ↦ fun ω ↦ ∑ x ∈ S' b ω, Measure.dirac x) P :=
      hfun_eq ▸ iIndepFun_bool_of_indepFun hind
    exact hpair.precomp Subtype.val_injective
  have hbi := biUnion_disjoint hD_meas hD_disj hS' hind'
  have hU_eq : (⋃ b ∈ (Finset.univ : Finset Bool), D b) = U₁ ∪ U₂ := by
    ext x
    simp [D, or_comm]
  have hS_eq : (fun ω ↦ (Finset.univ : Finset Bool).biUnion fun b ↦ S' b ω) =
      fun ω ↦ S₁ ω ∪ S₂ ω := by
    ext ω x
    simp [S', or_comm]
  simpa only [hU_eq, hS_eq] using hbi

end IsPSample

/-! ## Definitions 2 & 3: Classifying boxes by shapes (`main-arxiv.tex:485-490, 546-548`) -/

/-- **Definition 2 (`main-arxiv.tex:485-488`)**: A box `B ⊆ ℝ^d` has dyadic type
`(L₁, …, L_d) ∈ ℤ^d` if its side length in each dimension `k` lies in `[2^{L_k}, 2^{L_k + 1})`. -/
def HasBoxType {d : ℕ} (B : Box d) (L : Fin d → ℤ) : Prop :=
  ∀ k : Fin d, (2 : ℝ) ^ (L k) ≤ B.sideLength k ∧ B.sideLength k < (2 : ℝ) ^ (L k + 1)

/-- Coordinatewise characterization of `HasBoxType`. -/
theorem hasBoxType_iff {d : ℕ} {B : Box d} {L : Fin d → ℤ} :
    HasBoxType B L ↔ ∀ k : Fin d,
      (2 : ℝ) ^ (L k) ≤ B.sideLength k ∧ B.sideLength k < (2 : ℝ) ^ (L k + 1) := by
  rfl

/-- Lower dyadic bound `2^{L_k} ≤ B.sideLength k` from `HasBoxType`. -/
theorem HasBoxType.lower_le {d : ℕ} {B : Box d} {L : Fin d → ℤ}
    (h : HasBoxType B L) (k : Fin d) : (2 : ℝ) ^ (L k) ≤ B.sideLength k :=
  (h k).1

/-- Upper dyadic bound `B.sideLength k < 2^{L_k + 1}` from `HasBoxType`. -/
theorem HasBoxType.upper_lt {d : ℕ} {B : Box d} {L : Fin d → ℤ}
    (h : HasBoxType B L) (k : Fin d) : B.sideLength k < (2 : ℝ) ^ (L k + 1) :=
  (h k).2

/-- Canonical dyadic type `k ↦ ⌊log₂(b_k - a_k)⌋` of a box. -/
noncomputable def boxType {d : ℕ} (B : Box d) : Fin d → ℤ :=
  fun k ↦ ⌊Real.logb 2 (B.sideLength k)⌋

/-- Any box having a dyadic type `L ∈ ℤ^d` is proper (`2^{L_k} > 0`). -/
theorem HasBoxType.isProper {d : ℕ} {B : Box d} {L : Fin d → ℤ} (h : HasBoxType B L) :
    B.IsProper := by
  rw [Box.isProper_iff_sideLength_pos]
  intro k
  exact lt_of_lt_of_le (zpow_pos two_pos (L k)) (h k).1

/-- Every proper box `B` has dyadic type `boxType B`. -/
theorem hasBoxType_boxType {d : ℕ} {B : Box d} (hB : B.IsProper) :
    HasBoxType B (boxType B) := by
  intro k
  have hpos : 0 < B.sideLength k := sub_pos.mpr (hB k)
  set m : ℤ := ⌊Real.logb 2 (B.sideLength k)⌋
  have hm_le : (m : ℝ) ≤ Real.logb 2 (B.sideLength k) := Int.floor_le _
  have hm_lt : Real.logb 2 (B.sideLength k) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_intCast 2 m).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 (B.sideLength k) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hm_le
      _ = B.sideLength k := Real.rpow_logb zero_lt_two (by norm_num) hpos
  · calc B.sideLength k = (2 : ℝ) ^ Real.logb 2 (B.sideLength k) :=
        (Real.rpow_logb zero_lt_two (by norm_num) hpos).symm
      _ < (2 : ℝ) ^ ((m : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hm_lt
      _ = (2 : ℝ) ^ ((m + 1 : ℤ) : ℝ) := by push_cast; rfl
      _ = (2 : ℝ) ^ (m + 1) := Real.rpow_intCast 2 (m + 1)

/-- The dyadic type of a box is unique. -/
theorem HasBoxType.eq {d : ℕ} {B : Box d} {L₁ L₂ : Fin d → ℤ}
    (h₁ : HasBoxType B L₁) (h₂ : HasBoxType B L₂) : L₁ = L₂ := by
  ext k
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : L₁ k + 1 ≤ L₂ k := Int.add_one_le_iff.mpr hlt
    have hpow : (2 : ℝ) ^ (L₁ k + 1) ≤ (2 : ℝ) ^ (L₂ k) :=
      zpow_le_zpow_right₀ one_le_two hle
    linarith [(h₁ k).2, (h₂ k).1]
  · have hle : L₂ k + 1 ≤ L₁ k := Int.add_one_le_iff.mpr hgt
    have hpow : (2 : ℝ) ^ (L₂ k + 1) ≤ (2 : ℝ) ^ (L₁ k) :=
      zpow_le_zpow_right₀ one_le_two hle
    linarith [(h₂ k).2, (h₁ k).1]

/-- Partition of the proper boxes among `O₁, …, O_n` into non-empty classes `C₁, …, C_m` indexed
by distinct dyadic types (`main-arxiv.tex:490`). -/
structure BoxClassPartition {d n : ℕ} (O : Fin n → Box d) where
  /-- Number `m` of non-empty shape classes. -/
  numClasses : ℕ
  /-- Index set `C_t ⊆ [n]` of boxes in class `t`. -/
  classes : Fin numClasses → Finset (Fin n)
  /-- Dyadic type `(L₁, …, L_d)` of class `t`. -/
  classType : Fin numClasses → (Fin d → ℤ)
  /-- Every class is non-empty. -/
  classes_nonempty : ∀ t, (classes t).Nonempty
  /-- Distinct classes are disjoint. -/
  classes_disjoint : Pairwise fun s t ↦ Disjoint (classes s) (classes t)
  /-- Every proper input box belongs to some class, and every classified box is proper. -/
  mem_classes_iff_proper : ∀ i, (∃ t, i ∈ classes t) ↔ (O i).IsProper
  /-- Distinct classes have distinct dyadic types. -/
  classType_injective : Function.Injective classType
  /-- Every box in class `t` has dyadic type `classType t`. -/
  hasBoxType_of_mem : ∀ {t i}, i ∈ classes t → HasBoxType (O i) (classType t)

namespace BoxClassPartition

variable {d n : ℕ} {O : Fin n → Box d}

/-- Point-set union `U_t := ⋃_{i ∈ C_t} O_i ⊆ ℝ^d` of boxes in class `t` (`main-arxiv.tex:490`). -/
def classUnion (P : BoxClassPartition O) (t : Fin P.numClasses) : Set (Fin d → ℝ) :=
  ⋃ i ∈ P.classes t, (O i).toSet

/-- Membership in `P.classUnion t` holds iff the point lies in some box `O i` with `i ∈ C_t`. -/
theorem mem_classUnion_iff (P : BoxClassPartition O) (t : Fin P.numClasses) {x : Fin d → ℝ} :
    x ∈ P.classUnion t ↔ ∃ i ∈ P.classes t, x ∈ (O i).toSet := by
  simp [classUnion]

/-- Every class union `U_t` is measurable. -/
@[measurability]
theorem measurableSet_classUnion (P : BoxClassPartition O) (t : Fin P.numClasses) :
    MeasurableSet (P.classUnion t) :=
  MeasurableSet.biUnion (P.classes t).countable_toSet fun i _ ↦ (O i).measurableSet_toSet

/-- Every class union `U_t` is contained in `boxUnion O`. -/
theorem classUnion_subset_boxUnion (P : BoxClassPartition O) (t : Fin P.numClasses) :
    P.classUnion t ⊆ boxUnion O := by
  intro x hx
  rcases Set.mem_iUnion₂.mp hx with ⟨i, _, hxi⟩
  exact Set.mem_iUnion.mpr ⟨i, hxi⟩

/-- Every class union `U_t` has finite Lebesgue measure. -/
theorem volume_classUnion_lt_top (P : BoxClassPartition O) (t : Fin P.numClasses) :
    volume (P.classUnion t) < ∞ :=
  (measure_mono (P.classUnion_subset_boxUnion t)).trans_lt (volume_boxUnion_lt_top O)

/-- Real volume `Vol(U_t)` of class `t`. -/
noncomputable def classVol (P : BoxClassPartition O) (t : Fin P.numClasses) : ℝ :=
  (volume (P.classUnion t)).toReal

/-- Real class volume expressed as `(volume (P.classUnion t)).toReal`. -/
theorem classVol_eq_toReal (P : BoxClassPartition O) (t : Fin P.numClasses) :
    P.classVol t = (volume (P.classUnion t)).toReal := by rfl

/-- Every class volume `Vol(U_t)` is nonnegative. -/
theorem classVol_nonneg (P : BoxClassPartition O) (t : Fin P.numClasses) :
    0 ≤ P.classVol t := ENNReal.toReal_nonneg

/-- Every class volume `Vol(U_t)` is bounded above by `kleeVolume O`. -/
theorem classVol_le_kleeVolume (P : BoxClassPartition O) (t : Fin P.numClasses) :
    P.classVol t ≤ kleeVolume O :=
  ENNReal.toReal_mono (volume_boxUnion_lt_top O).ne
    (measure_mono (P.classUnion_subset_boxUnion t))

/-- Sum of class cardinalities is at most `n` (with equality when all boxes are proper). -/
theorem sum_card_classes_le (P : BoxClassPartition O) :
    (∑ t : Fin P.numClasses, (P.classes t).card) ≤ n := by
  have hpdisj :
      ((Finset.univ : Finset (Fin P.numClasses)) : Set (Fin P.numClasses)).PairwiseDisjoint
        P.classes := fun s _ t _ hst ↦ P.classes_disjoint hst
  rw [← Finset.card_biUnion hpdisj]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Number of non-empty classes is at most `n`. -/
theorem numClasses_le (P : BoxClassPartition O) : P.numClasses ≤ n := by
  calc P.numClasses = ∑ _t : Fin P.numClasses, 1 := by simp
    _ ≤ ∑ t : Fin P.numClasses, (P.classes t).card :=
      Finset.sum_le_sum fun t _ ↦ Finset.Nonempty.card_pos (P.classes_nonempty t)
    _ ≤ n := P.sum_card_classes_le

/-- Lebesgue measure of `⋃ t, U_t` equals `volume (boxUnion O)` because improper boxes have zero
Lebesgue volume. -/
theorem volume_iUnion_classUnion_eq (P : BoxClassPartition O) :
    volume (⋃ t : Fin P.numClasses, P.classUnion t) = volume (boxUnion O) := by
  refine le_antisymm
    (measure_mono (Set.iUnion_subset fun t ↦ P.classUnion_subset_boxUnion t)) ?_
  have hcov : boxUnion O ⊆ (⋃ t : Fin P.numClasses, P.classUnion t) ∪
      ⋃ (i : Fin n) (_ : ¬(O i).IsProper), (O i).toSet := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    by_cases hp : (O i).IsProper
    · rcases (P.mem_classes_iff_proper i).mpr hp with ⟨t, hit⟩
      exact Or.inl (Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion₂.mpr ⟨i, hit, hxi⟩⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, hp, hxi⟩)
  have hnull : volume (⋃ (i : Fin n) (_ : ¬(O i).IsProper), (O i).toSet) = 0 := by
    refine measure_iUnion_null fun i ↦ measure_iUnion_null fun hnp ↦ ?_
    have hvol0 : ¬ 0 < (O i).vol := mt Box.vol_pos_iff.mp hnp
    have hv : (O i).vol = 0 := le_antisymm (not_lt.mp hvol0) (O i).vol_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp hv |>.resolve_right (O i).volume_toSet_lt_top.ne
  calc volume (boxUnion O)
      ≤ volume ((⋃ t : Fin P.numClasses, P.classUnion t) ∪
          ⋃ (i : Fin n) (_ : ¬(O i).IsProper), (O i).toSet) := measure_mono hcov
    _ ≤ volume (⋃ t : Fin P.numClasses, P.classUnion t) +
          volume (⋃ (i : Fin n) (_ : ¬(O i).IsProper), (O i).toSet) := measure_union_le _ _
    _ = volume (⋃ t : Fin P.numClasses, P.classUnion t) := by rw [hnull, add_zero]

end BoxClassPartition

/-- Canonical dyadic class partition of any family `O : Fin n → Box d`. -/
noncomputable def canonicalBoxClassPartition {d n : ℕ} (O : Fin n → Box d) :
    BoxClassPartition O := by
  classical
  let properIdx : Finset (Fin n) := Finset.univ.filter fun i ↦ (O i).IsProper
  let typeSet : Finset (Fin d → ℤ) := properIdx.image fun i ↦ boxType (O i)
  let e : typeSet ≃ Fin typeSet.card := typeSet.equivFin
  refine
    { numClasses := typeSet.card
      classes := fun t ↦ properIdx.filter fun i ↦ boxType (O i) = (e.symm t).1
      classType := fun t ↦ (e.symm t).1
      classes_nonempty := fun t ↦ by
        rcases Finset.mem_image.mp (e.symm t).2 with ⟨i, hip, hiL⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨hip, hiL⟩⟩
      classes_disjoint := fun s t hst ↦ by
        refine Finset.disjoint_left.mpr fun i his hit ↦ hst ?_
        have hs := (Finset.mem_filter.mp his).2
        have ht := (Finset.mem_filter.mp hit).2
        exact e.symm.injective (Subtype.ext (hs.symm.trans ht))
      mem_classes_iff_proper := fun i ↦ by
        constructor
        · rintro ⟨t, hit⟩
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hit).1).2
        · intro hip
          have hmemP : i ∈ properIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hip⟩
          have hmemT : boxType (O i) ∈ typeSet := Finset.mem_image_of_mem _ hmemP
          refine ⟨e ⟨boxType (O i), hmemT⟩, Finset.mem_filter.mpr ⟨hmemP, ?_⟩⟩
          simp
      classType_injective := fun s t hst ↦ e.symm.injective (Subtype.ext hst)
      hasBoxType_of_mem := fun {t i} hit ↦ by
        have h := Finset.mem_filter.mp hit
        have hip : (O i).IsProper := (Finset.mem_filter.mp h.1).2
        simpa only [h.2] using hasBoxType_boxType hip }

/-- **Definition 3 (`main-arxiv.tex:546-548`)**: Two dyadic class types `L, L' ∈ ℤ^d` are
*similar* (with respect to `n`) if `2^{|L_k - L'_k|} < n^4` in every coordinate `k ∈ [d]`. -/
def AreSimilarTypes {d : ℕ} (n : ℕ) (L L' : Fin d → ℤ) : Prop :=
  ∀ k : Fin d, (2 : ℝ) ^ (L k - L' k).natAbs < (n : ℝ) ^ 4

/-- Coordinatewise characterization of `AreSimilarTypes`. -/
theorem areSimilarTypes_iff {d : ℕ} {n : ℕ} {L L' : Fin d → ℤ} :
    AreSimilarTypes n L L' ↔ ∀ k : Fin d, (2 : ℝ) ^ (L k - L' k).natAbs < (n : ℝ) ^ 4 := by
  rfl

/-- Equivalent `ℕ`-inequality characterization of `AreSimilarTypes`. -/
theorem areSimilarTypes_iff_nat {d : ℕ} {n : ℕ} {L L' : Fin d → ℤ} :
    AreSimilarTypes n L L' ↔ ∀ k : Fin d, 2 ^ (L k - L' k).natAbs < n ^ 4 := by
  simp only [AreSimilarTypes]
  refine forall_congr' fun k ↦ ?_
  exact_mod_cast Iff.rfl

/-- Computable decidability of `AreSimilarTypes`. -/
instance instDecidableAreSimilarTypes {d n : ℕ} (L L' : Fin d → ℤ) :
    Decidable (AreSimilarTypes n L L') :=
  decidable_of_iff (∀ k : Fin d, 2 ^ (L k - L' k).natAbs < n ^ 4) areSimilarTypes_iff_nat.symm

/-- Equivalent `zpow` formulation of `AreSimilarTypes` matching `2^{|L_k - L'_k|} < n^4`. -/
theorem areSimilarTypes_iff_zpow {d : ℕ} {n : ℕ} {L L' : Fin d → ℤ} :
    AreSimilarTypes n L L' ↔ ∀ k : Fin d, (2 : ℝ) ^ |L k - L' k| < (n : ℝ) ^ 4 := by
  simp only [AreSimilarTypes]
  refine forall_congr' fun k ↦ ?_
  rw [← Int.natCast_natAbs, zpow_natCast]

/-- Reflexivity of `AreSimilarTypes` for `n ≥ 2`. -/
theorem AreSimilarTypes.refl {d n : ℕ} (hn : 2 ≤ n) (L : Fin d → ℤ) :
    AreSimilarTypes n L L := by
  rw [areSimilarTypes_iff_nat]
  intro k
  simp only [sub_self, Int.natAbs_zero, pow_zero]
  have h1 : 1 ^ 4 < n ^ 4 := Nat.pow_lt_pow_left (by omega) (by decide)
  simpa using h1

/-- Symmetry of `AreSimilarTypes`. -/
theorem AreSimilarTypes.symm {d n : ℕ} {L L' : Fin d → ℤ}
    (h : AreSimilarTypes n L L') : AreSimilarTypes n L' L := by
  intro k
  have hk := h k
  have heq : (L' k - L k).natAbs = (L k - L' k).natAbs := by omega
  rwa [heq]

/-- Two dyadic class types are *dissimilar* if they are not similar (`main-arxiv.tex:547-548`). -/
def AreDissimilarTypes {d : ℕ} (n : ℕ) (L L' : Fin d → ℤ) : Prop :=
  ¬ AreSimilarTypes n L L'

/-- Characterization of `AreDissimilarTypes` as `¬ AreSimilarTypes`. -/
theorem areDissimilarTypes_iff_not_similar {d n : ℕ} {L L' : Fin d → ℤ} :
    AreDissimilarTypes n L L' ↔ ¬ AreSimilarTypes n L L' := by rfl

/-- Negation of `AreDissimilarTypes` recovers `AreSimilarTypes`. -/
theorem not_areDissimilarTypes_iff {d n : ℕ} {L L' : Fin d → ℤ} :
    ¬ AreDissimilarTypes n L L' ↔ AreSimilarTypes n L L' := Classical.not_not

/-- Computable decidability of `AreDissimilarTypes`. -/
instance instDecidableAreDissimilarTypes {d n : ℕ} (L L' : Fin d → ℤ) :
    Decidable (AreDissimilarTypes n L L') :=
  decidable_of_iff (¬ AreSimilarTypes n L L') areDissimilarTypes_iff_not_similar.symm

/-- Symmetry of `AreDissimilarTypes`. -/
theorem AreDissimilarTypes.symm {d n : ℕ} {L L' : Fin d → ℤ}
    (h : AreDissimilarTypes n L L') : AreDissimilarTypes n L' L :=
  fun hsim ↦ h hsim.symm

/-! ## Section 5: `Query-Gap-Hamming` definitions (`main-arxiv.tex:683-688`) -/

/-- Element of the sign alphabet `{-1, +1} ⊆ ℤ`. -/
abbrev SignElem : Type :=
  { v : ℤ // v = -1 ∨ v = 1 }

/-- `-1` in `SignElem`. -/
def negSign : SignElem := ⟨-1, Or.inl rfl⟩

/-- `+1` in `SignElem`. -/
def posSign : SignElem := ⟨1, Or.inr rfl⟩

/-- Underlying integer value of `negSign`. -/
@[simp]
theorem val_negSign : (negSign : ℤ) = -1 := by rfl

/-- Underlying integer value of `posSign`. -/
@[simp]
theorem val_posSign : (posSign : ℤ) = 1 := by rfl

instance : Fintype SignElem where
  elems := {negSign, posSign}
  complete x := by
    rcases x with ⟨v, rfl | rfl⟩ <;> simp [negSign, posSign]

/-- Equivalence between `Bool` and `SignElem = {-1, +1}`. -/
def boolEquivSignElem : Bool ≃ SignElem where
  toFun b := if b then posSign else negSign
  invFun s := decide (s.1 = 1)
  left_inv b := by cases b <;> rfl
  right_inv s := by
    rcases s with ⟨v, rfl | rfl⟩ <;> rfl

/-- Vector in `{-1, +1}^ℓ` (`main-arxiv.tex:683`). -/
abbrev SignVec (ℓ : ℕ) : Type :=
  Fin ℓ → SignElem

/-- Real inner product `⟨x, y⟩ = ∑_{j=1}^ℓ x_j y_j` of two sign vectors (`main-arxiv.tex:683`). -/
def signInnerProd {ℓ : ℕ} (x y : SignVec ℓ) : ℝ :=
  ∑ j : Fin ℓ, ((x j : ℤ) * (y j : ℤ) : ℝ)

/-- Sum representation of `signInnerProd`. -/
theorem signInnerProd_eq_sum {ℓ : ℕ} (x y : SignVec ℓ) :
    signInnerProd x y = ∑ j : Fin ℓ, ((x j : ℤ) * (y j : ℤ) : ℝ) := by rfl

/-- Every coordinate product `(x j) * (y j)` has absolute value `1`, so `|⟨x, y⟩| ≤ ℓ`. -/
theorem abs_signInnerProd_le {ℓ : ℕ} (x y : SignVec ℓ) :
    |signInnerProd x y| ≤ ℓ := by
  calc |signInnerProd x y|
      ≤ ∑ j : Fin ℓ, |((x j : ℤ) * (y j : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _j : Fin ℓ, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases (x j).2 with hx | hx <;> rcases (y j).2 with hy | hy <;>
          simp [hx, hy]
    _ = ℓ := by simp

/-- Positive promise `⟨x, y⟩ ≥ √ℓ` of `Query-Gap-Hamming` (`main-arxiv.tex:683`). -/
def IsGapHammingYes {ℓ : ℕ} (x y : SignVec ℓ) : Prop :=
  Real.sqrt ℓ ≤ signInnerProd x y

/-- Characterization of `IsGapHammingYes`. -/
theorem isGapHammingYes_iff {ℓ : ℕ} {x y : SignVec ℓ} :
    IsGapHammingYes x y ↔ Real.sqrt ℓ ≤ signInnerProd x y := by rfl

/-- Negative promise `⟨x, y⟩ ≤ -√ℓ` of `Query-Gap-Hamming` (`main-arxiv.tex:683`). -/
def IsGapHammingNo {ℓ : ℕ} (x y : SignVec ℓ) : Prop :=
  signInnerProd x y ≤ -Real.sqrt ℓ

/-- Characterization of `IsGapHammingNo`. -/
theorem isGapHammingNo_iff {ℓ : ℕ} {x y : SignVec ℓ} :
    IsGapHammingNo x y ↔ signInnerProd x y ≤ -Real.sqrt ℓ := by rfl

/-- Deterministic adaptive query tree for `Query-Gap-Hamming` accessing one coordinate of `x` or
`y` at a time (`main-arxiv.tex:683`). -/
inductive GapHammingTree (ℓ : ℕ) : Type
  /-- Output `true` (`⟨x, y⟩ ≥ √ℓ`) or `false` (`⟨x, y⟩ ≤ -√ℓ`). -/
  | leaf (ans : Bool) : GapHammingTree ℓ
  /-- Query `x_j ∈ {-1, +1}` and branch on `-1` vs `+1`. -/
  | queryX (j : Fin ℓ) (onNeg onPos : GapHammingTree ℓ) : GapHammingTree ℓ
  /-- Query `y_j ∈ {-1, +1}` and branch on `-1` vs `+1`. -/
  | queryY (j : Fin ℓ) (onNeg onPos : GapHammingTree ℓ) : GapHammingTree ℓ
  deriving DecidableEq

namespace GapHammingTree

variable {ℓ : ℕ}

instance : MeasurableSpace (GapHammingTree ℓ) := ⊤
instance : MeasurableSingletonClass (GapHammingTree ℓ) := ⟨fun _ ↦ trivial⟩

/-- Boolean output of `t` on input `(x, y) ∈ {-1, +1}^ℓ × {-1, +1}^ℓ`. -/
def eval : GapHammingTree ℓ → SignVec ℓ → SignVec ℓ → Bool
  | .leaf ans, _, _ => ans
  | .queryX j onNeg onPos, x, y =>
      if (x j : ℤ) = 1 then onPos.eval x y else onNeg.eval x y
  | .queryY j onNeg onPos, x, y =>
      if (y j : ℤ) = 1 then onPos.eval x y else onNeg.eval x y

@[simp]
theorem eval_leaf (ans : Bool) (x y : SignVec ℓ) :
    (leaf ans).eval x y = ans := by rfl

@[simp]
theorem eval_queryX (j : Fin ℓ) (onNeg onPos : GapHammingTree ℓ) (x y : SignVec ℓ) :
    (queryX j onNeg onPos).eval x y =
      if (x j : ℤ) = 1 then onPos.eval x y else onNeg.eval x y := by rfl

@[simp]
theorem eval_queryY (j : Fin ℓ) (onNeg onPos : GapHammingTree ℓ) (x y : SignVec ℓ) :
    (queryY j onNeg onPos).eval x y =
      if (y j : ℤ) = 1 then onPos.eval x y else onNeg.eval x y := by rfl

/-- Exact number of coordinate accesses made by `t` on `(x, y)`. -/
def accesses : GapHammingTree ℓ → SignVec ℓ → SignVec ℓ → ℕ
  | .leaf _, _, _ => 0
  | .queryX j onNeg onPos, x, y =>
      1 + if (x j : ℤ) = 1 then onPos.accesses x y else onNeg.accesses x y
  | .queryY j onNeg onPos, x, y =>
      1 + if (y j : ℤ) = 1 then onPos.accesses x y else onNeg.accesses x y

@[simp]
theorem accesses_leaf (ans : Bool) (x y : SignVec ℓ) :
    (leaf ans).accesses x y = 0 := by rfl

@[simp]
theorem accesses_queryX (j : Fin ℓ) (onNeg onPos : GapHammingTree ℓ) (x y : SignVec ℓ) :
    (queryX j onNeg onPos).accesses x y =
      1 + if (x j : ℤ) = 1 then onPos.accesses x y else onNeg.accesses x y := by rfl

@[simp]
theorem accesses_queryY (j : Fin ℓ) (onNeg onPos : GapHammingTree ℓ) (x y : SignVec ℓ) :
    (queryY j onNeg onPos).accesses x y =
      1 + if (y j : ℤ) = 1 then onPos.accesses x y else onNeg.accesses x y := by rfl

/-- Worst-case query depth of `t`. -/
def depth : GapHammingTree ℓ → ℕ
  | .leaf _ => 0
  | .queryX _ onNeg onPos => 1 + max onNeg.depth onPos.depth
  | .queryY _ onNeg onPos => 1 + max onNeg.depth onPos.depth

@[simp]
theorem depth_leaf (ans : Bool) : (leaf (ℓ := ℓ) ans).depth = 0 := by rfl

@[simp]
theorem depth_queryX (j : Fin ℓ) (onNeg onPos : GapHammingTree ℓ) :
    (queryX j onNeg onPos).depth = 1 + max onNeg.depth onPos.depth := by rfl

@[simp]
theorem depth_queryY (j : Fin ℓ) (onNeg onPos : GapHammingTree ℓ) :
    (queryY j onNeg onPos).depth = 1 + max onNeg.depth onPos.depth := by rfl

/-- Pathwise accesses never exceed worst-case `depth`. -/
theorem accesses_le_depth (t : GapHammingTree ℓ) (x y : SignVec ℓ) :
    t.accesses x y ≤ t.depth := by
  induction t with
  | leaf _ => simp [accesses, depth]
  | queryX j onNeg onPos ihN ihP =>
      simp only [accesses, depth]
      split_ifs
      · exact Nat.add_le_add_left (ihP.trans (le_max_right _ _)) 1
      · exact Nat.add_le_add_left (ihN.trans (le_max_left _ _)) 1
  | queryY j onNeg onPos ihN ihP =>
      simp only [accesses, depth]
      split_ifs
      · exact Nat.add_le_add_left (ihP.trans (le_max_right _ _)) 1
      · exact Nat.add_le_add_left (ihN.trans (le_max_left _ _)) 1

end GapHammingTree

/-- A randomized query algorithm `(P, S)` solves `Query-Gap-Hamming` on length `ℓ` (with success
probability `≥ 2 / 3`, `main-arxiv.tex:674, 685-688`) if `S` is measurable and outputs `true`
with probability `≥ 2/3` when `⟨x, y⟩ ≥ √ℓ` and `false` with probability `≥ 2/3` when
`⟨x, y⟩ ≤ -√ℓ`. -/
structure SolvesQueryGapHamming {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ℓ : ℕ}
    (S : Ω → GapHammingTree ℓ) : Prop where
  /-- Measurability of the randomized query tree selector. -/
  measurable_tree : Measurable S
  /-- Success probability `≥ 2/3` on every `YES` instance `⟨x, y⟩ ≥ √ℓ`. -/
  yes_prob : ∀ x y : SignVec ℓ, IsGapHammingYes x y →
    ENNReal.ofReal (2 / 3) ≤ P {ω | (S ω).eval x y = true}
  /-- Success probability `≥ 2/3` on every `NO` instance `⟨x, y⟩ ≤ -√ℓ`. -/
  no_prob : ∀ x y : SignVec ℓ, IsGapHammingNo x y →
    ENNReal.ofReal (2 / 3) ≤ P {ω | (S ω).eval x y = false}

/-! ## Sections 1.1, 5 & 6: Union Volume Estimation Query Model & Unit-Cube Blow-Up -/

/-- Query command issued to a family of `N` objects in `Point` (`main-arxiv.tex:102, 676-680`):
(i) `askVolume i`, (ii) `askSample i`, or (iii) `askContains pt i`. -/
inductive UnionQueryCmd (N : ℕ) (Point : Type*) : Type _
  /-- Query `Volume(O_i)`. -/
  | askVolume (i : Fin N) : UnionQueryCmd N Point
  /-- Query `Sample(O_i)` for a uniform random point in `O_i`. -/
  | askSample (i : Fin N) : UnionQueryCmd N Point
  /-- Query `Contains(pt, O_i)` for an arbitrary point `pt`. -/
  | askContains (pt : Point) (i : Fin N) : UnionQueryCmd N Point

/-- Response returned by the union volume oracle (`main-arxiv.tex:102, 676-680`). -/
inductive UnionQueryResp (Point : Type*) : Type _
  /-- Volume response `v ∈ ℝ`. -/
  | volResp (v : ℝ) : UnionQueryResp Point
  /-- Sampled point `pt ∈ Point`. -/
  | sampleResp (pt : Point) : UnionQueryResp Point
  /-- Containment boolean `b ∈ Bool`. -/
  | containsResp (b : Bool) : UnionQueryResp Point

/-- Equivalence `UnionQueryCmd N Point ≃ Fin N ⊕ Fin N ⊕ (Point × Fin N)` equipping commands with
their canonical Borel measurable space. -/
@[expose]
def unionQueryCmdEquiv (N : ℕ) (Point : Type*) :
    UnionQueryCmd N Point ≃ Fin N ⊕ Fin N ⊕ (Point × Fin N) where
  toFun
    | .askVolume i => Sum.inl i
    | .askSample i => Sum.inr (Sum.inl i)
    | .askContains pt i => Sum.inr (Sum.inr (pt, i))
  invFun
    | Sum.inl i => .askVolume i
    | Sum.inr (Sum.inl i) => .askSample i
    | Sum.inr (Sum.inr (pt, i)) => .askContains pt i
  left_inv c := by cases c <;> rfl
  right_inv s := by rcases s with i | (i | ⟨pt, i⟩) <;> rfl

@[simp]
theorem unionQueryCmdEquiv_askVolume {N : ℕ} {Point : Type*} (i : Fin N) :
    unionQueryCmdEquiv N Point (.askVolume i) = Sum.inl i := by rfl

@[simp]
theorem unionQueryCmdEquiv_askSample {N : ℕ} {Point : Type*} (i : Fin N) :
    unionQueryCmdEquiv N Point (.askSample i) = Sum.inr (Sum.inl i) := by rfl

@[simp]
theorem unionQueryCmdEquiv_askContains {N : ℕ} {Point : Type*} (pt : Point) (i : Fin N) :
    unionQueryCmdEquiv N Point (.askContains pt i) = Sum.inr (Sum.inr (pt, i)) := by rfl

instance {N : ℕ} {Point : Type*} [MeasurableSpace Point] :
    MeasurableSpace (UnionQueryCmd N Point) :=
  let _ : MeasurableSpace (Fin N) := ⊤
  MeasurableSpace.comap (unionQueryCmdEquiv N Point) inferInstance

/-- Equivalence `UnionQueryResp Point ≃ ℝ ⊕ Point ⊕ Bool` equipping responses with their
canonical Borel measurable space. -/
@[expose]
def unionQueryRespEquiv (Point : Type*) :
    UnionQueryResp Point ≃ ℝ ⊕ Point ⊕ Bool where
  toFun
    | .volResp v => Sum.inl v
    | .sampleResp pt => Sum.inr (Sum.inl pt)
    | .containsResp b => Sum.inr (Sum.inr b)
  invFun
    | Sum.inl v => .volResp v
    | Sum.inr (Sum.inl pt) => .sampleResp pt
    | Sum.inr (Sum.inr b) => .containsResp b
  left_inv r := by cases r <;> rfl
  right_inv s := by rcases s with v | (pt | b) <;> rfl

instance {Point : Type*} [MeasurableSpace Point] :
    MeasurableSpace (UnionQueryResp Point) :=
  let _ : MeasurableSpace Bool := ⊤
  MeasurableSpace.comap (unionQueryRespEquiv Point) inferInstance

/-- A `q`-query adaptive randomized algorithm for union volume estimation over `(Ω, P)` with
arbitrary unbounded computation over transcripts (`main-arxiv.tex:102-104, 143-148`). -/
structure RandomizedUnionQueryAlg (Ω : Type*) [MeasurableSpace Ω]
    (N : ℕ) (Point : Type*) [MeasurableSpace Point] (q : ℕ) where
  /-- Adaptive `t`-th query selector given `ω` and the `t` previous responses. -/
  step : (t : Fin q) → Ω × (Fin t → UnionQueryResp Point) → UnionQueryCmd N Point
  /-- Measurability of each adaptive query step. -/
  measurable_step : ∀ t, Measurable (step t)
  /-- Final volume estimator computed from `ω` and all `q` query responses. -/
  finish : Ω × (Fin q → UnionQueryResp Point) → ℝ
  /-- Measurability of the final estimator. -/
  measurable_finish : Measurable finish

/-- Continuous closed unit cube `φ(z) = [z₁, z₁ + 1] × ⋯ × [z_d, z_d + 1] ⊆ ℝ^d` associated to a
lattice point `z ∈ ℤ^d` (`main-arxiv.tex:782`). -/
def unitCubeAt {d : ℕ} (z : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.Icc (fun k ↦ (z k : ℝ)) (fun k ↦ (z k : ℝ) + 1)

/-- Coordinatewise characterization of `unitCubeAt z`. -/
theorem mem_unitCubeAt_iff {d : ℕ} {z : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ unitCubeAt z ↔ ∀ k, (z k : ℝ) ≤ x k ∧ x k ≤ (z k : ℝ) + 1 := by
  simp only [unitCubeAt, Set.mem_Icc, Pi.le_def]
  exact ⟨fun h k ↦ ⟨h.1 k, h.2 k⟩, fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩⟩

/-- Realization of `unitCubeAt z` as `(Box.mk ...).toSet`. -/
theorem unitCubeAt_eq_box_toSet {d : ℕ} (z : Fin d → ℤ) :
    unitCubeAt z = (Box.mk (fun k ↦ (z k : ℝ)) (fun k ↦ (z k : ℝ) + 1)).toSet := by rfl

/-- Continuous blow-up `φ(X) = ⋃_{z ∈ X} φ(z) ⊆ ℝ^d` of a finite lattice set `X ⊆ ℤ^d`
(`main-arxiv.tex:782-783`). -/
def unitCubeBlowUp {d : ℕ} (X : Finset (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  ⋃ z ∈ X, unitCubeAt z

/-- Membership in `unitCubeBlowUp X`. -/
theorem mem_unitCubeBlowUp_iff {d : ℕ} {X : Finset (Fin d → ℤ)} {x : Fin d → ℝ} :
    x ∈ unitCubeBlowUp X ↔ ∃ z ∈ X, x ∈ unitCubeAt z := by
  simp [unitCubeBlowUp]

/-- An axis-aligned polygon in `ℝ^2` (finite union of non-degenerate closed axis-aligned
rectangles `[a₁, b₁] × [a₂, b₂] ⊆ ℝ^2`, `main-arxiv.tex:149, 789`). -/
def IsAxisAlignedPolygon2D (S : Set (Fin 2 → ℝ)) : Prop :=
  ∃ (m : ℕ) (R : Fin m → Box 2), 0 < m ∧ (∀ j, (R j).IsProper) ∧ S = boxUnion R

/-- Characterization of `IsAxisAlignedPolygon2D`. -/
theorem isAxisAlignedPolygon2D_iff {S : Set (Fin 2 → ℝ)} :
    IsAxisAlignedPolygon2D S ↔
      ∃ (m : ℕ) (R : Fin m → Box 2), 0 < m ∧ (∀ j, (R j).IsProper) ∧ S = boxUnion R := by
  rfl

/-- A family of `N` measurable subsets `O : Fin N → Set (ℝ^d)` is *equiponderous* if all objects
have the same finite strictly positive volume (`main-arxiv.tex:72, 149`). -/
def AreEquiponderous {d N : ℕ} (O : Fin N → Set (Fin d → ℝ)) : Prop :=
  ∃ v : ℝ, 0 < v ∧ ∀ i : Fin N, MeasurableSet (O i) ∧ volume (O i) < ∞ ∧ (volume (O i)).toReal = v

/-- Characterization of `AreEquiponderous`. -/
theorem areEquiponderous_iff {d N : ℕ} {O : Fin N → Set (Fin d → ℝ)} :
    AreEquiponderous O ↔
      ∃ v : ℝ, 0 < v ∧ ∀ i : Fin N,
        MeasurableSet (O i) ∧ volume (O i) < ∞ ∧ (volume (O i)).toReal = v := by
  rfl

end Papers.arxiv_2410_00996
