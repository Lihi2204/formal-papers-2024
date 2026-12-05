module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Bertrand Mathis, "Democratic
   sequences", arXiv:2401.03866, https://arxiv.org/abs/2401.03866. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03866.Convergence
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Democratic Sequences: Measures on the Torus and Exponential Sequences

This module formalizes Section 2.1 ("Approximation of measures on the torus $\mathbb{R}/\mathbb{Z}$
by measures associated with sequences $(\beta^n)_{n\geq 1}$ modulo one") of Anne Bertrand Mathis,
*"Democratic sequences"* (`arXiv:2401.03866`), under standard Lean axioms.

## Main declarations

- `torusEmpiricalMeasure`: empirical probability measure on `UnitAddCircle` (`ℝ ⧸ ℤ`) formed by
  the first `N` terms of a real sequence (explicitly guarded at `N = 0`).
- `IsDistributedAccordingTo`, `IsAssociatedMeasure`, `exists_isAssociatedMeasure`: weak
  distribution limits, associated weak cluster-point measures, and compactness existence of an
  associated measure on `UnitAddCircle`.
- `torusClosedInterval`, `prop4_exists_pow_mem_torusClosedInterval`: closed intervals on
  `UnitAddCircle` and existence of `β > 1` whose powers `β^m` hit any sequence of closed torus
  intervals of uniformly positive length (`Proposition 4` [1]).
- `exists_shift_grid_measure_zero`, `theorem2_tendsto_associatedMeasure`,
  `theorem2_dense_associatedMeasures`: atom-avoiding equispaced partitions of `UnitAddCircle`, weak
  approximation of any Borel probability measure by associated measures of `(β_k^n)_{n ≥ 1}`, and
  weak density of such associated measures (`Theorem 2`).
- `erratum_thm2_proof_boundary_mass`: concrete counterexample to the intermediate endpoint-mass
  identity asserted in the proof of `Theorem 2`.

## Source correspondence

- Empirical, distribution, and associated measures on `ℝ / ℤ`: Section 2.1 (`main.tex` lines
  426–440).
- Proposition 4 [1]: Section 2.1 (`main.tex` lines 456–460).
- Theorem 2 and weak density: Section 2.1 (`main.tex` lines 441–448, 462–495).

## Formalization Notes

- **Endpoint-mass claim in the proof of Theorem 2 (`main.tex` lines 486–490)**: the proof asserts
  that an associated measure `ν_k` of `({β_k^n})_{n ≥ 1}` satisfies `ν_k(I_i^k) = μ(I_i^k)` for
  every closed interval `I_i^k` of the partition on the ground that the `I_i^k` are disjoint up to
  `μ`-null endpoints. This fails when empirical mass accumulates on shared boundary points:
  `erratum_thm2_proof_boundary_mass` exhibits `μ = haarAddCircle`, `I₀ = [0, 1/2]`, `I₁ = [1/2, 1]`,
  `β = 2`, and `ν = δ₀`, where `2^n ≡ 0 (mod 1)` for all `n ≥ 1` so `ν(I₀) = 1 ≠ 1/2 = μ(I₀)`.
  Nevertheless, `Theorem 2` itself holds unconditionally (`theorem2_tendsto_associatedMeasure`,
  `theorem2_dense_associatedMeasures`) by approximating continuous test functions uniformly on the
  partition intervals of length `1 / (k + 1)`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03866

open Filter Finset Function MeasureTheory Topology
open scoped ENNReal NNReal BoundedContinuousFunction

section EmpiricalMeasures

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

/-- Empirical probability measure on `UnitAddCircle` associated with the prefix `u 1, …, u N`.
For `N = 0`, returns `Measure.dirac 0` to avoid division by zero. -/
noncomputable def torusEmpiricalMeasure (u : ℕ → ℝ) (N : ℕ) :
    ProbabilityMeasure UnitAddCircle :=
  if hN : N = 0 then
    ⟨Measure.dirac 0, inferInstance⟩
  else
    ⟨(N : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.Icc 1 N, Measure.dirac ((u n : ℝ) : UnitAddCircle),
      isProbabilityMeasure_iff.mpr (by
        rw [smul_apply, measure_finset_sum_apply, smul_eq_mul]
        have hsum : ∑ n ∈ Finset.Icc 1 N, Measure.dirac ((u n : ℝ) : UnitAddCircle) Set.univ =
            (N : ℝ≥0∞) := by
          simp
        rw [hsum]
        exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN) (ENNReal.natCast_ne_top N))⟩

@[simp]
theorem torusEmpiricalMeasure_zero (u : ℕ → ℝ) :
    torusEmpiricalMeasure u 0 = ⟨Measure.dirac 0, inferInstance⟩ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [torusEmpiricalMeasure]

theorem torusEmpiricalMeasure_coe_of_pos (u : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (torusEmpiricalMeasure u N : Measure UnitAddCircle) =
      (N : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.Icc 1 N, Measure.dirac ((u n : ℝ) : UnitAddCircle) := by
  have hne : N ≠ 0 := by omega
  simp [torusEmpiricalMeasure, hne]

theorem torusEmpiricalMeasure_apply_of_pos (u : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (s : Set UnitAddCircle) :
    (torusEmpiricalMeasure u N : Measure UnitAddCircle) s =
      (N : ℝ≥0∞)⁻¹ * ∑ n ∈ Finset.Icc 1 N, s.indicator 1 ((u n : ℝ) : UnitAddCircle) := by
  rw [torusEmpiricalMeasure_coe_of_pos u hN, smul_apply, measure_finset_sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact Measure.dirac_apply ((u n : ℝ) : UnitAddCircle) s

theorem torusEmpiricalMeasure_real_apply_of_pos (u : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (s : Set UnitAddCircle) :
    (torusEmpiricalMeasure u N : Measure UnitAddCircle).real s =
      (∑ n ∈ Finset.Icc 1 N, s.indicator (fun _ ↦ (1 : ℝ)) ((u n : ℝ) : UnitAddCircle)) /
        (N : ℝ) := by
  rw [Measure.real, torusEmpiricalMeasure_apply_of_pos u hN s, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
  congr 1
  have hne : ∀ n ∈ Finset.Icc 1 N,
      s.indicator (1 : UnitAddCircle → ℝ≥0∞) ((u n : ℝ) : UnitAddCircle) ≠ ∞ := by
    intro n _
    classical
    by_cases hn : ((u n : ℝ) : UnitAddCircle) ∈ s <;> simp [hn]
  rw [ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  classical
  by_cases hn : ((u n : ℝ) : UnitAddCircle) ∈ s <;> simp [hn]

theorem integral_torusEmpiricalMeasure (u : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (f : C(UnitAddCircle, ℝ)) :
    ∫ x, f x ∂(torusEmpiricalMeasure u N : Measure UnitAddCircle) =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f ((u n : ℝ) : UnitAddCircle) := by
  rw [torusEmpiricalMeasure_coe_of_pos u hN, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  have hint : ∀ n ∈ Finset.Icc 1 N,
      Integrable (f : UnitAddCircle → ℝ) (Measure.dirac ((u n : ℝ) : UnitAddCircle)) :=
    fun n _ ↦ f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_dirac]

theorem integral_torusEmpiricalMeasure_bcf (u : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (f : UnitAddCircle →ᵇ ℝ) :
    ∫ x, f x ∂(torusEmpiricalMeasure u N : Measure UnitAddCircle) =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f ((u n : ℝ) : UnitAddCircle) :=
  integral_torusEmpiricalMeasure u hN f.toContinuousMap

theorem torusEmpiricalMeasure_eq_fract (u : ℕ → ℝ) (N : ℕ) :
    torusEmpiricalMeasure u N = torusEmpiricalMeasure (fun n ↦ Int.fract (u n)) N := by
  rcases eq_or_ne N 0 with rfl | hN
  · apply ProbabilityMeasure.toMeasure_injective
    simp
  · have hpos : 1 ≤ N := Nat.pos_of_ne_zero hN
    apply ProbabilityMeasure.toMeasure_injective
    rw [torusEmpiricalMeasure_coe_of_pos u hpos,
      torusEmpiricalMeasure_coe_of_pos (fun n ↦ Int.fract (u n)) hpos]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [AddCircle.coe_fract]

/-- A real sequence `u` is distributed according to a probability measure `ν` on `UnitAddCircle`
if its empirical measures `torusEmpiricalMeasure u N` converge weakly to `ν`. -/
def IsDistributedAccordingTo (u : ℕ → ℝ) (ν : ProbabilityMeasure UnitAddCircle) : Prop :=
  Filter.Tendsto (torusEmpiricalMeasure u) Filter.atTop (𝓝 ν)

theorem isDistributedAccordingTo_def (u : ℕ → ℝ) (ν : ProbabilityMeasure UnitAddCircle) :
    IsDistributedAccordingTo u ν ↔
      Filter.Tendsto (torusEmpiricalMeasure u) Filter.atTop (𝓝 ν) :=
  Iff.rfl

@[simp, grind =]
theorem isDistributedAccordingTo_iff {u : ℕ → ℝ} {ν : ProbabilityMeasure UnitAddCircle} :
    IsDistributedAccordingTo u ν ↔
      Filter.Tendsto (torusEmpiricalMeasure u) Filter.atTop (𝓝 ν) :=
  Iff.rfl

theorem isDistributedAccordingTo_iff_forall_integral_tendsto {u : ℕ → ℝ}
    {ν : ProbabilityMeasure UnitAddCircle} :
    IsDistributedAccordingTo u ν ↔
      ∀ f : UnitAddCircle →ᵇ ℝ,
        Filter.Tendsto
          (fun N ↦ ∫ x, f x ∂(torusEmpiricalMeasure u N : Measure UnitAddCircle))
          Filter.atTop (𝓝 (∫ x, f x ∂(ν : Measure UnitAddCircle))) := by
  rw [isDistributedAccordingTo_iff, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]

theorem isDistributedAccordingTo_iff_forall_continuousMap_integral_tendsto {u : ℕ → ℝ}
    {ν : ProbabilityMeasure UnitAddCircle} :
    IsDistributedAccordingTo u ν ↔
      ∀ f : C(UnitAddCircle, ℝ),
        Filter.Tendsto
          (fun N ↦ ∫ x, f x ∂(torusEmpiricalMeasure u N : Measure UnitAddCircle))
          Filter.atTop (𝓝 (∫ x, f x ∂(ν : Measure UnitAddCircle))) := by
  rw [isDistributedAccordingTo_iff_forall_integral_tendsto]
  exact (ContinuousMap.equivBoundedOfCompact UnitAddCircle ℝ).symm.forall_congr_left

/-- A Borel probability measure `γ` on `UnitAddCircle` is associated with a real sequence `u` if
there is an infinite subset `B ⊆ ℕ` along which `torusEmpiricalMeasure u N` converges weakly to
`γ`. -/
def IsAssociatedMeasure (u : ℕ → ℝ) (γ : ProbabilityMeasure UnitAddCircle) : Prop :=
  ∃ B : Set ℕ, B.Infinite ∧
    Filter.Tendsto (torusEmpiricalMeasure u) (Filter.atTop ⊓ Filter.principal B) (𝓝 γ)

theorem isAssociatedMeasure_def (u : ℕ → ℝ) (γ : ProbabilityMeasure UnitAddCircle) :
    IsAssociatedMeasure u γ ↔
      ∃ B : Set ℕ, B.Infinite ∧
        Filter.Tendsto (torusEmpiricalMeasure u) (Filter.atTop ⊓ Filter.principal B) (𝓝 γ) :=
  Iff.rfl

@[simp, grind =]
theorem isAssociatedMeasure_iff {u : ℕ → ℝ} {γ : ProbabilityMeasure UnitAddCircle} :
    IsAssociatedMeasure u γ ↔
      ∃ B : Set ℕ, B.Infinite ∧
        Filter.Tendsto (torusEmpiricalMeasure u) (Filter.atTop ⊓ Filter.principal B) (𝓝 γ) :=
  Iff.rfl

theorem IsDistributedAccordingTo.isAssociatedMeasure {u : ℕ → ℝ}
    {ν : ProbabilityMeasure UnitAddCircle} (h : IsDistributedAccordingTo u ν) :
    IsAssociatedMeasure u ν := by
  rw [isAssociatedMeasure_iff]
  rw [isDistributedAccordingTo_iff] at h
  refine ⟨Set.univ, Set.infinite_univ, ?_⟩
  simpa only [Filter.principal_univ, inf_top_eq] using h

theorem isAssociatedMeasure_iff_exists_strictMono {u : ℕ → ℝ}
    {γ : ProbabilityMeasure UnitAddCircle} :
    IsAssociatedMeasure u γ ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto (fun k ↦ torusEmpiricalMeasure u (φ k)) Filter.atTop (𝓝 γ) := by
  constructor
  · rintro ⟨B, hB, ht⟩
    let φ : ℕ → ℕ := Nat.nth (· ∈ B)
    have hB' : (Set.ofPred fun n ↦ n ∈ B).Infinite := hB
    have hmono : StrictMono φ := Nat.nth_strictMono hB'
    have hmem : ∀ k, φ k ∈ B := fun k ↦ Nat.nth_mem_of_infinite hB' k
    refine ⟨φ, hmono, ht.comp ?_⟩
    exact Filter.tendsto_inf.mpr ⟨hmono.tendsto_atTop, Filter.tendsto_principal.mpr
      (Filter.Eventually.of_forall hmem)⟩
  · rintro ⟨φ, hmono, ht⟩
    refine ⟨Set.range φ, Set.infinite_range_of_injective hmono.injective, ?_⟩
    rw [Filter.tendsto_iff_eventually] at ht ⊢
    intro p hp
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht hp)
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
    refine ⟨φ N, fun n hn hrange ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hrange
    have hNk : N ≤ k := by
      by_contra hlt
      exact absurd (hmono (not_le.mp hlt)) (not_lt_of_ge hn)
    exact hN k hNk

theorem isAssociatedMeasure_iff_mapClusterPt {u : ℕ → ℝ}
    {γ : ProbabilityMeasure UnitAddCircle} :
    IsAssociatedMeasure u γ ↔
      MapClusterPt γ Filter.atTop (torusEmpiricalMeasure u) := by
  constructor
  · intro h
    obtain ⟨φ, hmono, ht⟩ := isAssociatedMeasure_iff_exists_strictMono.mp h
    rw [mapClusterPt_iff_frequently]
    intro s hs
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht hs)
    rw [Filter.frequently_atTop]
    intro M
    refine ⟨φ (max M N), le_trans (le_max_left M N) (hmono.id_le _), ?_⟩
    exact hN (max M N) (le_max_right M N)
  · intro hcl
    obtain ⟨φ, hmono, ht⟩ := hcl.tendsto_subseq
    exact isAssociatedMeasure_iff_exists_strictMono.mpr ⟨φ, hmono, ht⟩

/-- Every real sequence admits at least one associated Borel probability measure on `UnitAddCircle`.
-/
theorem exists_isAssociatedMeasure (u : ℕ → ℝ) :
    ∃ γ : ProbabilityMeasure UnitAddCircle, IsAssociatedMeasure u γ := by
  obtain ⟨γ, φ, hmono, ht⟩ :=
    SeqCompactSpace.tendsto_subseq (torusEmpiricalMeasure u)
  exact ⟨γ, isAssociatedMeasure_iff_exists_strictMono.mpr ⟨φ, hmono, ht⟩⟩

end EmpiricalMeasures

section ClosedIntervalsAndProp4

/-- Image in `UnitAddCircle` of the closed real interval `[a, b]`. -/
def torusClosedInterval (a b : ℝ) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Set.Icc a b

theorem torusClosedInterval_def (a b : ℝ) :
    torusClosedInterval a b = ((↑) : ℝ → UnitAddCircle) '' Set.Icc a b :=
  rfl

@[simp, grind =]
theorem mem_torusClosedInterval_iff {a b : ℝ} {x : UnitAddCircle} :
    x ∈ torusClosedInterval a b ↔ ∃ y ∈ Set.Icc a b, (y : UnitAddCircle) = x :=
  Iff.rfl

theorem isCompact_torusClosedInterval (a b : ℝ) :
    IsCompact (torusClosedInterval a b) :=
  isCompact_Icc.image (AddCircle.continuous_mk' 1)

theorem isClosed_torusClosedInterval (a b : ℝ) :
    IsClosed (torusClosedInterval a b) :=
  (isCompact_torusClosedInterval a b).isClosed

theorem measurableSet_torusClosedInterval (a b : ℝ) :
    MeasurableSet (torusClosedInterval a b) :=
  (isClosed_torusClosedInterval a b).measurableSet

theorem torusClosedInterval_add_int (a b : ℝ) (k : ℤ) :
    torusClosedInterval (a + k) (b + k) = torusClosedInterval a b := by
  have hcoe : ((k : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simp⟩
  ext x
  simp only [mem_torusClosedInterval_iff, Set.mem_Icc]
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    refine ⟨y - k, ⟨by linarith, by linarith⟩, ?_⟩
    calc
      ((y - (k : ℝ) : ℝ) : UnitAddCircle) = ((y - (k : ℝ) : ℝ) : UnitAddCircle) + 0 := by
        rw [add_zero]
      _ = ((y - (k : ℝ) : ℝ) : UnitAddCircle) + ((k : ℝ) : UnitAddCircle) := by rw [hcoe]
      _ = ((y : ℝ) : UnitAddCircle) := by
        rw [← AddCircle.coe_add, sub_add_cancel]
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    refine ⟨y + k, ⟨by linarith, by linarith⟩, ?_⟩
    rw [AddCircle.coe_add, hcoe, add_zero]

private noncomputable def prop4Step (r : ℕ → ℝ) (c' : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let k : ℤ := ⌈p.1 ^ (n + 2) - r (n + 2)⌉
  (((k : ℝ) + r (n + 2)) ^ (1 / ((n + 2 : ℕ) : ℝ)),
   ((k : ℝ) + r (n + 2) + c') ^ (1 / ((n + 2 : ℕ) : ℝ)))

private noncomputable def prop4Seq (r : ℕ → ℝ) (c' : ℝ) (K : ℕ) : ℕ → ℝ × ℝ
  | 0 => ((K : ℝ) + r 1, (K : ℝ) + r 1 + c')
  | n + 1 => prop4Step r c' n (prop4Seq r c' K n)

/-- Given any sequence of closed intervals `[a m, b m]` on `UnitAddCircle` (`m ≥ 1`) of length at
least `c > 0`, there exists `β > 1` such that `((β ^ m : ℝ) : UnitAddCircle)` lies in
`torusClosedInterval (a m) (b m)` for all `m ≥ 1`. -/
theorem prop4_exists_pow_mem_torusClosedInterval {a b : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlen : ∀ m, 1 ≤ m → a m + c ≤ b m) :
    ∃ β : ℝ, 1 < β ∧
      ∀ m, 1 ≤ m → ((β ^ m : ℝ) : UnitAddCircle) ∈ torusClosedInterval (a m) (b m) := by
  let c' : ℝ := min c 1
  have hc'pos : 0 < c' := lt_min hc zero_lt_one
  have hc'le_c : c' ≤ c := min_le_left c 1
  have hc'le_one : c' ≤ 1 := min_le_right c 1
  let r : ℕ → ℝ := fun m ↦ Int.fract (a m)
  have hr_nonneg : ∀ m, 0 ≤ r m := fun m ↦ Int.fract_nonneg (a m)
  let K : ℕ := max 2 ⌈3 / c'⌉₊
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left 2 ⌈3 / c'⌉₊
  have hKc' : 3 ≤ (K : ℝ) * c' := by
    have hceil : 3 / c' ≤ (⌈3 / c'⌉₊ : ℝ) := Nat.le_ceil (3 / c')
    have hle : (⌈3 / c'⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 2 ⌈3 / c'⌉₊
    exact (div_le_iff₀ hc'pos).mp (hceil.trans hle)
  let uv := prop4Seq r c' K
  have hinv : ∀ n : ℕ,
      (K : ℝ) ≤ (uv n).1 ∧ (uv n).1 ≤ (uv n).2 ∧
        (uv n).2 ^ (n + 1) - (uv n).1 ^ (n + 1) = c' ∧
        ∃ k : ℤ, (uv n).1 ^ (n + 1) = (k : ℝ) + r (n + 1) ∧
          (uv n).2 ^ (n + 1) = (k : ℝ) + r (n + 1) + c' := by
    intro n
    induction n with
    | zero =>
      have huv0_1 : (uv 0).1 = (K : ℝ) + r 1 := rfl
      have huv0_2 : (uv 0).2 = (K : ℝ) + r 1 + c' := rfl
      refine ⟨by rw [huv0_1]; linarith [hr_nonneg 1], by rw [huv0_1, huv0_2]; linarith,
        by rw [huv0_1, huv0_2]; ring, K, ?_, ?_⟩
      · simp [huv0_1]
      · simp [huv0_2]
    | succ n ih =>
      rcases ih with ⟨hKu, huv, hlen_pow, _⟩
      let u := (uv n).1
      let v := (uv n).2
      let k : ℤ := ⌈u ^ (n + 2) - r (n + 2)⌉
      let A : ℝ := (k : ℝ) + r (n + 2)
      let B : ℝ := (k : ℝ) + r (n + 2) + c'
      have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) hKu
      have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
      have hceil_le : u ^ (n + 2) - r (n + 2) ≤ (k : ℝ) := Int.le_ceil _
      have hceil_lt : (k : ℝ) < u ^ (n + 2) - r (n + 2) + 1 := Int.ceil_lt_add_one _
      have hA_ge : u ^ (n + 2) ≤ A := by dsimp [A]; linarith
      have hA_pos : 0 < A := lt_of_lt_of_le (pow_pos hu_pos _) hA_ge
      have hB_pos : 0 < B := by dsimp [B, A] at hA_pos ⊢; linarith
      have hgap : 3 ≤ v ^ (n + 2) - u ^ (n + 2) := by
        have hv_pow_nonneg : 0 ≤ v ^ (n + 1) := pow_nonneg hv_pos.le _
        have hstep1 : u * (v ^ (n + 1) - u ^ (n + 1)) ≤ v ^ (n + 2) - u ^ (n + 2) := by
          have h1 : u * v ^ (n + 1) ≤ v * v ^ (n + 1) :=
            mul_le_mul_of_nonneg_right huv hv_pow_nonneg
          calc
            u * (v ^ (n + 1) - u ^ (n + 1)) = u * v ^ (n + 1) - u ^ (n + 2) := by
              rw [mul_sub, ← pow_succ']
            _ ≤ v * v ^ (n + 1) - u ^ (n + 2) := by linarith
            _ = v ^ (n + 2) - u ^ (n + 2) := by rw [← pow_succ']
        have hstep2 : (K : ℝ) * c' ≤ u * c' := mul_le_mul_of_nonneg_right hKu hc'pos.le
        rw [hlen_pow] at hstep1
        linarith
      have hexp_pos : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
      have hexp_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hu_eq_rpow : u = (u ^ (n + 2)) ^ (1 / ((n + 2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast u (n + 2), ← Real.rpow_mul hu_pos.le,
          mul_one_div_cancel hexp_ne, Real.rpow_one]
      have hu1_eq : (uv (n + 1)).1 = A ^ (1 / ((n + 2 : ℕ) : ℝ)) := rfl
      have hv1_eq : (uv (n + 1)).2 = B ^ (1 / ((n + 2 : ℕ) : ℝ)) := rfl
      have hu_le_u1 : u ≤ (uv (n + 1)).1 := by
        rw [hu1_eq, hu_eq_rpow]
        exact Real.rpow_le_rpow (pow_nonneg hu_pos.le _) hA_ge hexp_pos.le
      have hu1_le_v1 : (uv (n + 1)).1 ≤ (uv (n + 1)).2 := by
        rw [hu1_eq, hv1_eq]
        exact Real.rpow_le_rpow hA_pos.le (by dsimp [A, B]; linarith) hexp_pos.le
      have hu1_pow : (uv (n + 1)).1 ^ (n + 2) = A := by
        rw [hu1_eq, ← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le,
          one_div_mul_cancel hexp_ne, Real.rpow_one]
      have hv1_pow : (uv (n + 1)).2 ^ (n + 2) = B := by
        rw [hv1_eq, ← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le,
          one_div_mul_cancel hexp_ne, Real.rpow_one]
      refine ⟨hKu.trans hu_le_u1, hu1_le_v1, ?_, k, hu1_pow, hv1_pow⟩
      rw [hu1_pow, hv1_pow]
      dsimp [A, B]
      ring
  have hmono_nested :
      ∀ n : ℕ, Set.Icc (uv (n + 1)).1 (uv (n + 1)).2 ⊆ Set.Icc (uv n).1 (uv n).2 := by
    intro n
    rcases hinv n with ⟨hKu, huv, hlen_pow, _⟩
    let u := (uv n).1
    let v := (uv n).2
    let k : ℤ := ⌈u ^ (n + 2) - r (n + 2)⌉
    let A : ℝ := (k : ℝ) + r (n + 2)
    let B : ℝ := (k : ℝ) + r (n + 2) + c'
    have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) hKu
    have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    have hceil_le : u ^ (n + 2) - r (n + 2) ≤ (k : ℝ) := Int.le_ceil _
    have hceil_lt : (k : ℝ) < u ^ (n + 2) - r (n + 2) + 1 := Int.ceil_lt_add_one _
    have hA_ge : u ^ (n + 2) ≤ A := by dsimp [A]; linarith
    have hv_pow_nonneg : 0 ≤ v ^ (n + 1) := pow_nonneg hv_pos.le _
    have hstep1 : u * (v ^ (n + 1) - u ^ (n + 1)) ≤ v ^ (n + 2) - u ^ (n + 2) := by
      have h1 : u * v ^ (n + 1) ≤ v * v ^ (n + 1) := mul_le_mul_of_nonneg_right huv hv_pow_nonneg
      calc
        u * (v ^ (n + 1) - u ^ (n + 1)) = u * v ^ (n + 1) - u ^ (n + 2) := by
          rw [mul_sub, ← pow_succ']
        _ ≤ v * v ^ (n + 1) - u ^ (n + 2) := by linarith
        _ = v ^ (n + 2) - u ^ (n + 2) := by rw [← pow_succ']
    have hstep2 : (K : ℝ) * c' ≤ u * c' := mul_le_mul_of_nonneg_right hKu hc'pos.le
    rw [hlen_pow] at hstep1
    have hgap : 3 ≤ v ^ (n + 2) - u ^ (n + 2) := by linarith
    have hB_le : B ≤ v ^ (n + 2) := by dsimp [B]; linarith
    have hA_pos : 0 < A := lt_of_lt_of_le (pow_pos hu_pos _) hA_ge
    have hB_pos : 0 < B := by dsimp [B, A] at hA_pos ⊢; linarith
    have hexp_pos : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
    have hexp_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hu_eq_rpow : u = (u ^ (n + 2)) ^ (1 / ((n + 2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast u (n + 2), ← Real.rpow_mul hu_pos.le,
        mul_one_div_cancel hexp_ne, Real.rpow_one]
    have hv_eq_rpow : v = (v ^ (n + 2)) ^ (1 / ((n + 2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast v (n + 2), ← Real.rpow_mul hv_pos.le,
        mul_one_div_cancel hexp_ne, Real.rpow_one]
    have hu_le : u ≤ (uv (n + 1)).1 := by
      change u ≤ A ^ (1 / ((n + 2 : ℕ) : ℝ))
      rw [hu_eq_rpow]
      exact Real.rpow_le_rpow (pow_nonneg hu_pos.le _) hA_ge hexp_pos.le
    have hv_le : (uv (n + 1)).2 ≤ v := by
      change B ^ (1 / ((n + 2 : ℕ) : ℝ)) ≤ v
      rw [hv_eq_rpow]
      exact Real.rpow_le_rpow hB_pos.le hB_le hexp_pos.le
    exact Set.Icc_subset_Icc hu_le hv_le
  obtain ⟨β, hβ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ Set.Icc (uv n).1 (uv n).2) hmono_nested
    (fun n ↦ Set.nonempty_Icc.mpr (hinv n).2.1)
    isCompact_Icc (fun n ↦ isClosed_Icc)
  rw [Set.mem_iInter] at hβ
  refine ⟨β, ?_, ?_⟩
  · have h0 := hβ 0
    have hK0 := (hinv 0).1
    linarith [h0.1]
  · intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hn := hβ n
    rcases hinv n with ⟨hKu, _, _, k, huk, hvk⟩
    have hu_nonneg : 0 ≤ (uv n).1 := by linarith
    have hpow_le_1 : (uv n).1 ^ (n + 1) ≤ β ^ (n + 1) := pow_le_pow_left₀ hu_nonneg hn.1 _
    have hpow_le_2 : β ^ (n + 1) ≤ (uv n).2 ^ (n + 1) :=
      pow_le_pow_left₀ (hu_nonneg.trans hn.1) hn.2 _
    have hmem_k : β ^ (n + 1) ∈ Set.Icc ((k : ℝ) + r (n + 1)) ((k : ℝ) + r (n + 1) + c') :=
      ⟨huk ▸ hpow_le_1, hvk ▸ hpow_le_2⟩
    have hmem_circ : ((β ^ (n + 1) : ℝ) : UnitAddCircle) ∈
        torusClosedInterval ((k : ℝ) + r (n + 1)) ((k : ℝ) + r (n + 1) + c') :=
      ⟨β ^ (n + 1), hmem_k, rfl⟩
    rw [add_comm (k : ℝ) (r (n + 1)), add_assoc (r (n + 1)) (k : ℝ) c',
      add_comm (k : ℝ) c', ← add_assoc (r (n + 1)) c' (k : ℝ),
      torusClosedInterval_add_int] at hmem_circ
    rw [← torusClosedInterval_add_int (r (n + 1)) (r (n + 1) + c') ⌊a (n + 1)⌋] at hmem_circ
    rcases hmem_circ with ⟨y, hy, hy_eq⟩
    refine ⟨y, ⟨?_, ?_⟩, hy_eq⟩
    · have hfl : (⌊a (n + 1)⌋ : ℝ) + r (n + 1) = a (n + 1) := Int.floor_add_fract (a (n + 1))
      linarith [hy.1]
    · have hfl : (⌊a (n + 1)⌋ : ℝ) + r (n + 1) = a (n + 1) := Int.floor_add_fract (a (n + 1))
      linarith [hy.2, hlen (n + 1) hm]

end ClosedIntervalsAndProp4

section Theorem2

private def shiftGrid (m : ℕ) (t : ℝ) : Set UnitAddCircle :=
  {x | ∃ j : Fin m, x = ((t + (j : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle)}

private theorem measurableSet_shiftGrid (m : ℕ) (t : ℝ) :
    MeasurableSet (shiftGrid m t) := by
  have hrange : shiftGrid m t =
      Set.range (fun j : Fin m ↦ ((t + (j : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle)) := by
    ext x
    simp [shiftGrid, eq_comm]
  rw [hrange]
  exact (Set.finite_range _).measurableSet

private theorem shiftGrid_disjoint {m : ℕ} (hm : 1 ≤ m) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) (1 / (m : ℝ)))
    (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) (1 / (m : ℝ))) (hne : t₁ ≠ t₂) :
    Disjoint (shiftGrid m t₁) (shiftGrid m t₂) := by
  rw [Set.disjoint_left]
  rintro x ⟨j₁, rfl⟩ ⟨j₂, hx₂⟩
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hy₁ : t₁ + (j₁ : ℝ) / (m : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    refine ⟨add_nonneg ht₁.1.le (by positivity), ?_⟩
    have hj : (j₁ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j₁.isLt
    have hdiv : (j₁ : ℝ) / (m : ℝ) + 1 / (m : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hmpos]
      exact hj
    linarith [ht₁.2]
  have hy₂ : t₂ + (j₂ : ℝ) / (m : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    refine ⟨add_nonneg ht₂.1.le (by positivity), ?_⟩
    have hj : (j₂ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j₂.isLt
    have hdiv : (j₂ : ℝ) / (m : ℝ) + 1 / (m : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hmpos]
      exact hj
    linarith [ht₂.2]
  have heq : t₁ + (j₁ : ℝ) / (m : ℝ) = t₂ + (j₂ : ℝ) / (m : ℝ) :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hy₁ hy₂).mp hx₂
  rcases lt_trichotomy (j₁ : ℕ) (j₂ : ℕ) with hlt | heq_nat | hgt
  · have hsucc : ((j₁ : ℝ) + 1) / (m : ℝ) ≤ (j₂ : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hmpos.le
    rw [add_div] at hsucc
    linarith [ht₁.2, ht₂.1]
  · have hj_eq : (j₁ : ℝ) = (j₂ : ℝ) := congrArg Nat.cast heq_nat
    rw [hj_eq] at heq
    exact hne (add_right_cancel heq)
  · have hsucc : ((j₂ : ℝ) + 1) / (m : ℝ) ≤ (j₁ : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hmpos.le
    rw [add_div] at hsucc
    linarith [ht₂.2, ht₁.1]

/-- For every Borel probability measure on `UnitAddCircle` and every `m ≥ 1`, there is a shift
`t ∈ (0, 1 / m)` whose equispaced `m`-point grid has `μ`-measure `0`. -/
theorem exists_shift_grid_measure_zero (μ : ProbabilityMeasure UnitAddCircle) {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ t ∈ Set.Ioo (0 : ℝ) (1 / (m : ℝ)),
      (μ : Measure UnitAddCircle)
        {x | ∃ j : Fin m, x = ((t + (j : ℝ) / m : ℝ) : UnitAddCircle)} = 0 := by
  classical
  change ∃ t ∈ Set.Ioo (0 : ℝ) (1 / (m : ℝ)), (μ : Measure UnitAddCircle) (shiftGrid m t) = 0
  by_contra hnone
  push Not at hnone
  let S : ℕ → Set ℝ := fun k ↦
    {t ∈ Set.Ioo (0 : ℝ) (1 / (m : ℝ)) |
      1 / ((k : ℝ) + 1) ≤ (μ : Measure UnitAddCircle).real (shiftGrid m t)}
  have hcover : Set.Ioo (0 : ℝ) (1 / (m : ℝ)) ⊆ ⋃ k : ℕ, S k := by
    intro t ht
    have hne : (μ : Measure UnitAddCircle) (shiftGrid m t) ≠ 0 := hnone t ht
    have htop : (μ : Measure UnitAddCircle) (shiftGrid m t) ≠ ∞ := measure_ne_top _ _
    have hpos : 0 < (μ : Measure UnitAddCircle).real (shiftGrid m t) :=
      ENNReal.toReal_pos hne htop
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.mpr ⟨k, ht, hk.le⟩
  have hfin : ∀ k : ℕ, (S k).Finite := by
    intro k
    by_contra hinf
    have hinf' : (S k).Infinite := Set.not_finite.mp hinf
    obtain ⟨F, hFS, hcard⟩ := hinf'.exists_subset_card_eq (k + 2)
    have hdisj : (F : Set ℝ).PairwiseDisjoint (shiftGrid m) := by
      intro t₁ ht₁ t₂ ht₂ hne
      exact shiftGrid_disjoint hm (hFS ht₁).1 (hFS ht₂).1 hne
    have hsum_eq : ∑ t ∈ F, (μ : Measure UnitAddCircle) (shiftGrid m t) =
        (μ : Measure UnitAddCircle) (⋃ t ∈ F, shiftGrid m t) :=
      (MeasureTheory.measure_biUnion_finset hdisj fun t _ ↦ measurableSet_shiftGrid m t).symm
    have hle_one : ∑ t ∈ F, (μ : Measure UnitAddCircle) (shiftGrid m t) ≤ 1 := by
      rw [hsum_eq]
      exact prob_le_one
    have hreal_le : ∑ t ∈ F, (μ : Measure UnitAddCircle).real (shiftGrid m t) ≤ 1 := by
      have htop : ∀ t ∈ F, (μ : Measure UnitAddCircle) (shiftGrid m t) ≠ ∞ :=
        fun t _ ↦ measure_ne_top _ _
      simp only [Measure.real]
      rw [← ENNReal.toReal_sum htop]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa only [ENNReal.ofReal_one] using hle_one)
    have hlower : (F.card : ℝ) * (1 / ((k : ℝ) + 1)) ≤
        ∑ t ∈ F, (μ : Measure UnitAddCircle).real (shiftGrid m t) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun t ht ↦ (hFS ht).2
    rw [hcard] at hlower
    have hcontra : 1 < (((k + 2 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1))) := by
      push_cast
      rw [mul_one_div, lt_div_iff₀ (by positivity)]
      linarith
    linarith
  have hcount_iUnion : (⋃ k : ℕ, S k).Countable :=
    Set.countable_iUnion fun k ↦ (hfin k).countable
  have hcount_Ioo : (Set.Ioo (0 : ℝ) (1 / (m : ℝ))).Countable :=
    hcount_iUnion.mono hcover
  rw [Cardinal.Real.Ioo_countable_iff] at hcount_Ioo
  have hmpos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  linarith

private theorem torusClosedInterval_dist_le {a b : ℝ} {x y : UnitAddCircle}
    (hx : x ∈ torusClosedInterval a b) (hy : y ∈ torusClosedInterval a b) :
    dist x y ≤ b - a := by
  rcases hx with ⟨x₀, hx₀, rfl⟩
  rcases hy with ⟨y₀, hy₀, rfl⟩
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  have hround := round_le (x₀ - y₀) 0
  simp only [Int.cast_zero, sub_zero] at hround
  have habs : |x₀ - y₀| ≤ b - a := abs_sub_le_iff.mpr ⟨by linarith [hx₀.2, hy₀.1],
    by linarith [hx₀.1, hy₀.2]⟩
  exact hround.trans habs

private theorem partition_torus_of_shift_grid (μ : ProbabilityMeasure UnitAddCircle)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (hgrid : (μ : Measure UnitAddCircle) (shiftGrid m t) = 0) :
    let a : Fin m → ℝ := fun j ↦ t + (j : ℝ) / (m : ℝ)
    let b : Fin m → ℝ := fun j ↦ t + ((j : ℝ) + 1) / (m : ℝ)
    let I : Fin m → Set UnitAddCircle := fun j ↦ torusClosedInterval (a j) (b j)
    let J : Fin m → Set UnitAddCircle := fun j ↦ ((↑) : ℝ → UnitAddCircle) '' Set.Ico (a j) (b j)
    (∀ j : Fin m, MeasurableSet (J j)) ∧
      (∀ j : Fin m, J j ⊆ I j) ∧
      (Pairwise fun j₁ j₂ : Fin m ↦ Disjoint (J j₁) (J j₂)) ∧
      (⋃ j : Fin m, J j) = Set.univ ∧
      (∀ j : Fin m, (μ : Measure UnitAddCircle) (I j) = (μ : Measure UnitAddCircle) (J j)) ∧
      ∑ j : Fin m, (μ : Measure UnitAddCircle).real (I j) = 1 := by
  intro a b I J
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsub_Ico : ∀ j : Fin m, Set.Ico (a j) (b j) ⊆ Set.Ico t (t + 1) := by
    intro j x hx
    have hj0 : (0 : ℝ) ≤ (j : ℝ) / (m : ℝ) := by positivity
    have hj1 : ((j : ℝ) + 1) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hmpos]
      exact_mod_cast j.isLt
    exact ⟨by dsimp [a] at hx; linarith [hx.1], by dsimp [b] at hx; linarith [hx.2]⟩
  have hJ_pre : ∀ j : Fin m,
      J j = AddCircle.equivIco (1 : ℝ) t ⁻¹'
        {y : Set.Ico t (t + 1) | (y : ℝ) ∈ Set.Ico (a j) (b j)} := by
    intro j
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, J]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy_big : y ∈ Set.Ico t (t + 1) := hsub_Ico j hy
      rw [AddCircle.equivIco_coe_of_mem hy_big]
      exact hy
    · intro hx
      refine ⟨(AddCircle.equivIco (1 : ℝ) t x : ℝ), hx, ?_⟩
      exact AddCircle.coe_equivIco
  have hJ_meas : ∀ j : Fin m, MeasurableSet (J j) := by
    intro j
    rw [hJ_pre j]
    have hm1 : Measurable (AddCircle.equivIco (1 : ℝ) t) :=
      (AddCircle.measurableEquivIco (1 : ℝ) t).measurable
    have hm2 : MeasurableSet {y : Set.Ico t (t + 1) | (y : ℝ) ∈ Set.Ico (a j) (b j)} :=
      measurableSet_Ico.preimage measurable_subtype_coe
    exact hm2.preimage hm1
  have hJ_sub_I : ∀ j : Fin m, J j ⊆ I j := by
    intro j x hx
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨y, Set.Ico_subset_Icc_self hy, rfl⟩
  have hJ_disj : Pairwise fun j₁ j₂ : Fin m ↦ Disjoint (J j₁) (J j₂) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hy_eq⟩
    have hy_eq_real : y₂ = y₁ :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (hsub_Ico j₂ hy₂) (hsub_Ico j₁ hy₁)).mp hy_eq
    subst hy_eq_real
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hle : ((j₁ : ℝ) + 1) / (m : ℝ) ≤ (j₂ : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hmpos.le
      dsimp [a, b] at hy₁ hy₂
      linarith [hy₁.2, hy₂.1]
    · have hle : ((j₂ : ℝ) + 1) / (m : ℝ) ≤ (j₁ : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hmpos.le
      dsimp [a, b] at hy₁ hy₂
      linarith [hy₁.1, hy₂.2]
  have hIco_union : (⋃ j : Fin m, Set.Ico (a j) (b j)) = Set.Ico t (t + 1) := by
    ext x
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hx⟩
      exact hsub_Ico j hx
    · intro hx
      have hscaled : 0 ≤ (x - t) * (m : ℝ) ∧ (x - t) * (m : ℝ) < (m : ℝ) := by
        constructor
        · exact mul_nonneg (sub_nonneg.mpr hx.1) hmpos.le
        · have : x - t < 1 := by linarith [hx.2]
          exact (mul_lt_iff_lt_one_left hmpos).mpr this
      let jNat : ℕ := Nat.floor ((x - t) * (m : ℝ))
      have hj_lt : jNat < m := by
        have hfl_le : (jNat : ℝ) ≤ (x - t) * (m : ℝ) := Nat.floor_le hscaled.1
        have hlt_real : (jNat : ℝ) < (m : ℝ) := hfl_le.trans_lt hscaled.2
        exact_mod_cast hlt_real
      let j : Fin m := ⟨jNat, hj_lt⟩
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      have hfl1 : (jNat : ℝ) ≤ (x - t) * (m : ℝ) := Nat.floor_le hscaled.1
      have hfl2 : (x - t) * (m : ℝ) < (jNat : ℝ) + 1 := Nat.lt_floor_add_one _
      refine ⟨?_, ?_⟩
      · dsimp [a, j]
        linarith [(div_le_iff₀ hmpos).mpr hfl1]
      · dsimp [b, j]
        linarith [(lt_div_iff₀ hmpos).mpr hfl2]
  have hJ_univ : (⋃ j : Fin m, J j) = Set.univ := by
    calc
      (⋃ j : Fin m, J j) = ((↑) : ℝ → UnitAddCircle) '' (⋃ j : Fin m, Set.Ico (a j) (b j)) := by
        simp only [J, Set.image_iUnion]
      _ = ((↑) : ℝ → UnitAddCircle) '' Set.Ico t (t + 1) := by rw [hIco_union]
      _ = Set.univ := AddCircle.coe_image_Ico_eq 1 t
  have hI_eq_J :
      ∀ j : Fin m, (μ : Measure UnitAddCircle) (I j) = (μ : Measure UnitAddCircle) (J j) := by
    intro j
    have hdiff_sub : I j ⊆ J j ∪ shiftGrid m t := by
      intro x hx
      rcases hx with ⟨y, hy, rfl⟩
      rcases eq_or_lt_of_le hy.2 with rfl | hlt
      · right
        by_cases hj : (j : ℕ) + 1 < m
        · refine ⟨⟨(j : ℕ) + 1, hj⟩, ?_⟩
          simp [b]
        · have hj_eq : (j : ℕ) + 1 = m := by omega
          refine ⟨⟨0, hm⟩, ?_⟩
          have hb_eq : b j = t + 1 := by
            dsimp [b]
            have : ((j : ℝ) + 1) / (m : ℝ) = 1 := by
              rw [div_eq_one_iff_eq hmpos.ne']
              exact_mod_cast hj_eq
            rw [this]
          rw [hb_eq, AddCircle.coe_add_period]
          simp
      · left
        exact ⟨y, ⟨hy.1, hlt⟩, rfl⟩
    refine le_antisymm ?_ (measure_mono (hJ_sub_I j))
    calc
      (μ : Measure UnitAddCircle) (I j) ≤ (μ : Measure UnitAddCircle) (J j ∪ shiftGrid m t) :=
        measure_mono hdiff_sub
      _ ≤ (μ : Measure UnitAddCircle) (J j) + (μ : Measure UnitAddCircle) (shiftGrid m t) :=
        measure_union_le _ _
      _ = (μ : Measure UnitAddCircle) (J j) := by rw [hgrid, add_zero]
  have hsum_real : ∑ j : Fin m, (μ : Measure UnitAddCircle).real (I j) = 1 := by
    have hsum_meas : ∑ j : Fin m, (μ : Measure UnitAddCircle) (J j) = 1 := by
      rw [← measure_biUnion_finset (s := Finset.univ)
        (fun j₁ _ j₂ _ hne ↦ hJ_disj hne) (fun j _ ↦ hJ_meas j)]
      have hbi : (⋃ j ∈ (Finset.univ : Finset (Fin m)), J j) = Set.univ := by
        simpa only [Finset.mem_univ, Set.iUnion_true] using hJ_univ
      rw [hbi, measure_univ]
    have htop : ∀ j ∈ (Finset.univ : Finset (Fin m)), (μ : Measure UnitAddCircle) (I j) ≠ ∞ :=
      fun j _ ↦ measure_ne_top _ _
    simp only [Measure.real]
    rw [← ENNReal.toReal_sum htop]
    simp_rw [hI_eq_J]
    rw [hsum_meas, ENNReal.toReal_one]
  exact ⟨hJ_meas, hJ_sub_I, hJ_disj, hJ_univ, hI_eq_J, hsum_real⟩

/-- Every Borel probability measure `μ` on `UnitAddCircle` is the weak limit of a sequence of
measures `γ k`, each associated with `((β k) ^ n)_{n ≥ 1}` for some `β k > 1`. -/
theorem theorem2_tendsto_associatedMeasure (μ : ProbabilityMeasure UnitAddCircle) :
    ∃ (β : ℕ → ℝ) (γ : ℕ → ProbabilityMeasure UnitAddCircle),
      (∀ k, 1 < β k) ∧
        (∀ k, IsAssociatedMeasure (fun n ↦ (β k) ^ n) (γ k)) ∧
        Filter.Tendsto γ Filter.atTop (𝓝 μ) := by
  classical
  have hstep : ∀ k : ℕ, ∃ (bk : ℝ) (gk : ProbabilityMeasure UnitAddCircle),
      1 < bk ∧ IsAssociatedMeasure (fun n ↦ bk ^ n) gk ∧
        let m := k + 1
        ∀ f : C(UnitAddCircle, ℝ), ∀ ε > 0,
          (∀ x y : UnitAddCircle, dist x y ≤ 1 / (m : ℝ) → |f x - f y| ≤ ε) →
          |∫ x, f x ∂(gk : Measure UnitAddCircle) -
            ∫ x, f x ∂(μ : Measure UnitAddCircle)| ≤ 2 * ε := by
    intro k
    let m : ℕ := k + 1
    have hm : 1 ≤ m := Nat.succ_pos k
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    obtain ⟨t, _, hgrid⟩ := exists_shift_grid_measure_zero μ hm
    let a : Fin m → ℝ := fun j ↦ t + (j : ℝ) / (m : ℝ)
    let b : Fin m → ℝ := fun j ↦ t + ((j : ℝ) + 1) / (m : ℝ)
    let I : Fin m → Set UnitAddCircle := fun j ↦ torusClosedInterval (a j) (b j)
    let J : Fin m → Set UnitAddCircle :=
      fun j ↦ ((↑) : ℝ → UnitAddCircle) '' Set.Ico (a j) (b j)
    obtain ⟨hJ_meas, hJ_sub_I, hJ_disj, hJ_univ, hI_eq_J, hsum_real⟩ :=
      partition_torus_of_shift_grid μ hm hgrid
    let α := {j : Fin m // 0 < (μ : Measure UnitAddCircle).real (I j)}
    have hα_ne : Nonempty α := by
      by_contra hno
      rw [not_nonempty_iff] at hno
      have hzero : ∀ j : Fin m, (μ : Measure UnitAddCircle).real (I j) = 0 := by
        intro j
        refine le_antisymm ?_ MeasureTheory.measureReal_nonneg
        by_contra hlt
        exact hno.false ⟨j, not_le.mp hlt⟩
      have hsum0 : ∑ j : Fin m, (μ : Measure UnitAddCircle).real (I j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ hzero j
      linarith
    let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
    let w : Fin (Fintype.card α) → ℝ :=
      fun idx ↦ (μ : Measure UnitAddCircle).real (I (e.symm idx).1)
    have hα_univ :
        (Finset.univ : Finset α) =
          (Finset.univ : Finset (Fin m)).subtype
            (fun j ↦ 0 < (μ : Measure UnitAddCircle).real (I j)) := by
      ext ⟨j, hj⟩
      simp
    have hw : IsWeightFamily w := by
      rw [isWeightFamily_iff]
      refine ⟨fun idx ↦ (e.symm idx).2, ?_⟩
      have hsum_w : ∑ idx : Fin (Fintype.card α), w idx = 1 := by
        dsimp [w]
        calc
          ∑ idx : Fin (Fintype.card α), (μ : Measure UnitAddCircle).real (I (e.symm idx).1)
            = ∑ x : α, (μ : Measure UnitAddCircle).real (I x.1) :=
              Equiv.sum_comp e.symm (fun x : α ↦ (μ : Measure UnitAddCircle).real (I x.1))
          _ = ∑ j ∈ (Finset.univ : Finset (Fin m)) with
                0 < (μ : Measure UnitAddCircle).real (I j),
                (μ : Measure UnitAddCircle).real (I j) := by
              rw [hα_univ,
                Finset.sum_subtype_eq_sum_filter (fun j ↦ (μ : Measure UnitAddCircle).real (I j))]
          _ = ∑ j : Fin m, (μ : Measure UnitAddCircle).real (I j) := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjf ↦ ?_
              have hnot : ¬ 0 < (μ : Measure UnitAddCircle).real (I j) := by simpa using hjf
              exact le_antisymm (not_lt.mp hnot) MeasureTheory.measureReal_nonneg
          _ = 1 := hsum_real
      have hsf := hasSum_fintype w
      rwa [hsum_w] at hsf
    have hcard_pos : 0 < Fintype.card α := Fintype.card_pos
    let idx₀ : Fin (Fintype.card α) := ⟨0, hcard_pos⟩
    let d : ℕ → Fin (Fintype.card α) := democraticFinSeq w hw idx₀
    let u : ℕ → Fin m := fun n ↦ (e.symm (d n)).1
    have hlen : ∀ n, 1 ≤ n → a (u n) + 1 / (m : ℝ) ≤ b (u n) := by
      intro n _
      dsimp [a, b]
      have heq : (t + (u n : ℝ) / (m : ℝ)) + 1 / (m : ℝ) = t + ((u n : ℝ) + 1) / (m : ℝ) := by
        ring
      linarith [heq]
    obtain ⟨bk, hbk, hmem⟩ :=
      prop4_exists_pow_mem_torusClosedInterval (by positivity : (0 : ℝ) < 1 / (m : ℝ)) hlen
    obtain ⟨gk, hgk⟩ := exists_isAssociatedMeasure (fun n ↦ bk ^ n)
    refine ⟨bk, gk, hbk, hgk, fun f ε hεpos hosc ↦ ?_⟩
    let p : Fin m → UnitAddCircle := fun j ↦ ((a j : ℝ) : UnitAddCircle)
    have hp_mem : ∀ j : Fin m, p j ∈ I j := fun j ↦
      ⟨a j, ⟨le_rfl, by
        dsimp [a, b]
        have hle : (j : ℝ) / (m : ℝ) ≤ ((j : ℝ) + 1) / (m : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hmpos.le
        linarith⟩, rfl⟩
    have hlen_ab : ∀ j : Fin m, b j - a j = 1 / (m : ℝ) := by
      intro j
      dsimp [a, b]
      ring
    let rsum : ℝ := ∑ j : Fin m, (μ : Measure UnitAddCircle).real (J j) * f (p j)
    have hreal_I_eq_J : ∀ j : Fin m,
        (μ : Measure UnitAddCircle).real (I j) = (μ : Measure UnitAddCircle).real (J j) := by
      intro j
      rw [Measure.real, Measure.real, hI_eq_J j]
    have hrsum_eq : rsum = ∑ idx : Fin (Fintype.card α), w idx * f (p (e.symm idx).1) := by
      dsimp [rsum, w]
      simp_rw [← hreal_I_eq_J]
      rw [Equiv.sum_comp e.symm
        (fun x : α ↦ (μ : Measure UnitAddCircle).real (I x.1) * f (p x.1)),
        hα_univ,
        Finset.sum_subtype_eq_sum_filter (fun j ↦ (μ : Measure UnitAddCircle).real (I j) * f (p j))]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjf ↦ ?_
      have hnot : ¬ 0 < (μ : Measure UnitAddCircle).real (I j) := by simpa using hjf
      have h0 : (μ : Measure UnitAddCircle).real (I j) = 0 :=
        le_antisymm (not_lt.mp hnot) MeasureTheory.measureReal_nonneg
      rw [h0, zero_mul]
    have hbound_mu : |∫ x, f x ∂(μ : Measure UnitAddCircle) - rsum| ≤ ε := by
      have hf_int : Integrable (f : UnitAddCircle → ℝ) (μ : Measure UnitAddCircle) :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsplit : ∫ x, f x ∂(μ : Measure UnitAddCircle) =
          ∑ j : Fin m, ∫ x in J j, f x ∂(μ : Measure UnitAddCircle) := by
        rw [← setIntegral_univ (μ := (μ : Measure UnitAddCircle)), ← hJ_univ]
        have hbi : (⋃ j : Fin m, J j) = ⋃ j ∈ (Finset.univ : Finset (Fin m)), J j := by
          simp
        rw [hbi, integral_biUnion_finset Finset.univ (fun j _ ↦ hJ_meas j)
          (fun j₁ _ j₂ _ hne ↦ hJ_disj hne) (fun j _ ↦ hf_int.integrableOn)]
      have hconst : ∀ j : Fin m,
          ∫ _x in J j, f (p j) ∂(μ : Measure UnitAddCircle) =
            (μ : Measure UnitAddCircle).real (J j) * f (p j) := by
        intro j
        rw [setIntegral_const, smul_eq_mul]
      have hdiff_sum : ∫ x, f x ∂(μ : Measure UnitAddCircle) - rsum =
          ∑ j : Fin m, ∫ x in J j, (f x - f (p j)) ∂(μ : Measure UnitAddCircle) := by
        rw [hsplit]
        dsimp [rsum]
        simp_rw [← hconst]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← integral_sub hf_int.integrableOn (integrableOn_const (C := f (p j)))]
      have hterm_le : ∀ j : Fin m,
          |∫ x in J j, (f x - f (p j)) ∂(μ : Measure UnitAddCircle)| ≤
            (μ : Measure UnitAddCircle).real (J j) * ε := by
        intro j
        have habs_int : |∫ x in J j, (f x - f (p j)) ∂(μ : Measure UnitAddCircle)| ≤
            ∫ x in J j, |f x - f (p j)| ∂(μ : Measure UnitAddCircle) :=
          abs_integral_le_integral_abs
        have hmono : ∫ x in J j, |f x - f (p j)| ∂(μ : Measure UnitAddCircle) ≤
            ∫ _x in J j, ε ∂(μ : Measure UnitAddCircle) := by
          refine setIntegral_mono_on ?_ ?_ (hJ_meas j) fun x hx ↦ ?_
          · exact (hf_int.integrableOn.sub integrableOn_const).abs
          · exact integrableOn_const
          · have hdist : dist x (p j) ≤ 1 / (m : ℝ) := by
              rw [← hlen_ab j]
              exact torusClosedInterval_dist_le (hJ_sub_I j hx) (hp_mem j)
            exact hosc x (p j) hdist
        have hconst_eps : ∫ _x in J j, ε ∂(μ : Measure UnitAddCircle) =
            (μ : Measure UnitAddCircle).real (J j) * ε := by
          rw [setIntegral_const, smul_eq_mul]
        exact habs_int.trans (hmono.trans_eq hconst_eps)
      calc
        |∫ x, f x ∂(μ : Measure UnitAddCircle) - rsum|
          = |∑ j : Fin m, ∫ x in J j, (f x - f (p j)) ∂(μ : Measure UnitAddCircle)| := by
            rw [hdiff_sum]
        _ ≤ ∑ j : Fin m, |∫ x in J j, (f x - f (p j)) ∂(μ : Measure UnitAddCircle)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, (μ : Measure UnitAddCircle).real (J j) * ε :=
            Finset.sum_le_sum fun j _ ↦ hterm_le j
        _ = (∑ j : Fin m, (μ : Measure UnitAddCircle).real (I j)) * ε := by
            rw [← Finset.sum_mul]
            simp_rw [hreal_I_eq_J]
        _ = ε := by rw [hsum_real, one_mul]
    have hbound_gk : |∫ x, f x ∂(gk : Measure UnitAddCircle) - rsum| ≤ ε := by
      obtain ⟨φ, hφ_mono, hφ_lim⟩ := isAssociatedMeasure_iff_exists_strictMono.mp hgk
      have hint_lim : Tendsto
          (fun r ↦ ∫ x, f x ∂(torusEmpiricalMeasure (fun n ↦ bk ^ n) (φ r) :
            Measure UnitAddCircle))
          atTop (𝓝 (∫ x, f x ∂(gk : Measure UnitAddCircle))) :=
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim)
          (ContinuousMap.equivBoundedOfCompact UnitAddCircle ℝ f)
      have hemp_lim : Tendsto
          (fun r ↦ ∑ idx : Fin (Fintype.card α), empFreq d (φ r) idx * f (p (e.symm idx).1))
          atTop (𝓝 rsum) := by
        rw [hrsum_eq]
        refine tendsto_finsetSum Finset.univ fun idx _ ↦ ?_
        have hfreq := (democraticFinSeq_tendsto w hw idx₀ idx).comp hφ_mono.tendsto_atTop
        simpa only [Function.comp_def] using hfreq.mul_const (f (p (e.symm idx).1))
      have hdiff_lim : Tendsto
          (fun r ↦ |∫ x, f x ∂(torusEmpiricalMeasure (fun n ↦ bk ^ n) (φ r) :
              Measure UnitAddCircle) -
            ∑ idx : Fin (Fintype.card α), empFreq d (φ r) idx * f (p (e.symm idx).1)|)
          atTop
          (𝓝 |∫ x, f x ∂(gk : Measure UnitAddCircle) - rsum|) :=
        (hint_lim.sub hemp_lim).abs
      refine le_of_tendsto hdiff_lim ?_
      rw [Filter.eventually_atTop]
      refine ⟨1, fun r hr ↦ ?_⟩
      let N : ℕ := φ r
      have hN : 1 ≤ N := hr.trans (hφ_mono.id_le r)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hfib : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (p (u n)) =
          ∑ idx : Fin (Fintype.card α), empFreq d N idx * f (p (e.symm idx).1) := by
        have hsum_eq : ∑ n ∈ Finset.Icc 1 N, f (p (u n)) =
            ∑ idx : Fin (Fintype.card α),
              ∑ n ∈ Finset.Icc 1 N with d n = idx, f (p (u n)) := by
          symm
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
        rw [hsum_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        have hinner : ∑ n ∈ Finset.Icc 1 N with d n = idx, f (p (u n)) =
            (occCount d N idx : ℝ) * f (p (e.symm idx).1) := by
          have hcongr : ∑ n ∈ Finset.Icc 1 N with d n = idx, f (p (u n)) =
              ∑ n ∈ Finset.Icc 1 N with d n = idx, f (p (e.symm idx).1) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            have hdn : d n = idx := (Finset.mem_filter.mp hn).2
            dsimp [u]
            rw [hdn]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, occCount_eq_card_filter]
        rw [hinner, ← mul_assoc, empFreq_def, div_eq_inv_mul]
      rw [← hfib, integral_torusEmpiricalMeasure _ hN f, ← mul_sub]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le), ← Finset.sum_sub_distrib]
      calc
        (N : ℝ)⁻¹ * |∑ n ∈ Finset.Icc 1 N, (f ((bk ^ n : ℝ) : UnitAddCircle) - f (p (u n)))|
          ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, |f ((bk ^ n : ℝ) : UnitAddCircle) - f (p (u n))| := by
            refine mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr hN_pos.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, ε := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn ↦ ?_)
              (inv_nonneg.mpr hN_pos.le)
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have hdist : dist ((bk ^ n : ℝ) : UnitAddCircle) (p (u n)) ≤ 1 / (m : ℝ) := by
              rw [← hlen_ab (u n)]
              exact torusClosedInterval_dist_le (hmem n hn1) (hp_mem (u n))
            exact hosc _ _ hdist
        _ = ε := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hN_pos.ne', one_mul]
    calc
      |∫ x, f x ∂(gk : Measure UnitAddCircle) - ∫ x, f x ∂(μ : Measure UnitAddCircle)|
        = |(∫ x, f x ∂(gk : Measure UnitAddCircle) - rsum) -
            (∫ x, f x ∂(μ : Measure UnitAddCircle) - rsum)| := by ring_nf
      _ ≤ |∫ x, f x ∂(gk : Measure UnitAddCircle) - rsum| +
            |∫ x, f x ∂(μ : Measure UnitAddCircle) - rsum| := abs_sub _ _
      _ ≤ ε + ε := add_le_add hbound_gk hbound_mu
      _ = 2 * ε := by ring
  choose β γ hβ_gt hγ_assoc hγ_close using hstep
  refine ⟨β, γ, hβ_gt, hγ_assoc, ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f_bcf
  let f : C(UnitAddCircle, ℝ) := f_bcf.toContinuousMap
  change Tendsto (fun k ↦ ∫ x, f x ∂(γ k : Measure UnitAddCircle)) atTop
    (𝓝 (∫ x, f x ∂(μ : Measure UnitAddCircle)))
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := δ / 3
  have hε_eq : ε = δ / 3 := rfl
  have hεpos : 0 < ε := by positivity
  have hunif : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuous_iff.mp hunif ε hεpos
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hηpos
  refine ⟨K, fun k hk ↦ ?_⟩
  have hosc : ∀ x y : UnitAddCircle, dist x y ≤ 1 / ((k + 1 : ℕ) : ℝ) → |f x - f y| ≤ ε := by
    intro x y hxy
    have hlt : 1 / ((k + 1 : ℕ) : ℝ) < η := by
      have hk1 : (K : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
        push_cast
        exact_mod_cast Nat.succ_le_succ hk
      exact (one_div_le_one_div_of_le (by positivity) hk1).trans_lt hK
    have hfx := hη (hxy.trans_lt hlt)
    rw [Real.dist_eq] at hfx
    exact hfx.le
  have hclose := hγ_close k f ε hεpos hosc
  rw [Real.dist_eq]
  linarith [hclose, hε_eq]

/-- The set of Borel probability measures associated with exponential sequences `(β ^ n)_{n ≥ 1}`
for `β > 1` is weakly dense in `ProbabilityMeasure UnitAddCircle`. -/
theorem theorem2_dense_associatedMeasures :
    Dense {γ : ProbabilityMeasure UnitAddCircle |
      ∃ β : ℝ, 1 < β ∧ IsAssociatedMeasure (fun n ↦ β ^ n) γ} := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro μ
  obtain ⟨β, γ, hβ, hγ, hlim⟩ := theorem2_tendsto_associatedMeasure μ
  exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ ⟨β k, hβ k, hγ k⟩)

end Theorem2

section Erratum

/-- Uniform two-letter weight family `(1/2, 1/2)` on `Fin 2`. -/
theorem isWeightFamily_half_fin2 : IsWeightFamily (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  rw [isWeightFamily_iff]
  refine ⟨fun _ ↦ by norm_num, ?_⟩
  have hsum : ∑ _i : Fin 2, (1 / 2 : ℝ) = 1 := by norm_num
  have hsf := hasSum_fintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
  rwa [hsum] at hsf

private theorem volume_unitAddCircle_singleton (x : UnitAddCircle) :
    (volume : Measure UnitAddCircle) {x} = 0 := by
  have hsub : ({x} : Set UnitAddCircle) ⊆ Metric.closedBall x 0 :=
    Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self le_rfl)
  refine le_antisymm ((measure_mono hsub).trans ?_) (zero_le)
  rw [AddCircle.volume_closedBall]
  simp

/-- Counterexample showing that the partition-interval equality `ν(I_i) = μ(I_i)` fails when
empirical mass accumulates on shared boundary points of closed intervals. -/
theorem erratum_thm2_proof_boundary_mass :
    let μ : ProbabilityMeasure UnitAddCircle := ⟨AddCircle.haarAddCircle, inferInstance⟩
    let I₀ := torusClosedInterval 0 (1 / 2)
    let I₁ := torusClosedInterval (1 / 2) 1
    let β : ℝ := 2
    let ν : ProbabilityMeasure UnitAddCircle := ⟨Measure.dirac 0, inferInstance⟩
    let u := democraticFinSeq (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) isWeightFamily_half_fin2 0
    I₀ ∪ I₁ = Set.univ ∧
      (μ : Measure UnitAddCircle) (I₀ ∩ I₁) = 0 ∧
      (μ : Measure UnitAddCircle).real I₀ = 1 / 2 ∧
      (μ : Measure UnitAddCircle).real I₁ = 1 / 2 ∧
      1 < β ∧
      IsDistributedAccordingTo (fun n ↦ β ^ n) ν ∧
      IsAssociatedMeasure (fun n ↦ β ^ n) ν ∧
      (∀ n, 1 ≤ n → ((β ^ n : ℝ) : UnitAddCircle) ∈ if u n = 0 then I₀ else I₁) ∧
      (ν : Measure UnitAddCircle).real I₀ = 1 ∧
      (ν : Measure UnitAddCircle).real I₀ ≠ (μ : Measure UnitAddCircle).real I₀ := by
  intro μ I₀ I₁ β ν u
  have hvol :
      (AddCircle.haarAddCircle : Measure UnitAddCircle) = (volume : Measure UnitAddCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hμ_eq_vol : (μ : Measure UnitAddCircle) = (volume : Measure UnitAddCircle) := by
    simpa [μ] using hvol
  have h0_mem_I₀ : (0 : UnitAddCircle) ∈ I₀ :=
    ⟨0, ⟨le_rfl, by norm_num⟩, AddCircle.coe_zero _⟩
  have h0_mem_I₁ : (0 : UnitAddCircle) ∈ I₁ :=
    ⟨1, ⟨by norm_num, le_rfl⟩, AddCircle.coe_period 1⟩
  have hunion : I₀ ∪ I₁ = Set.univ := by
    have hIcc : Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 / 2 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
      ext y
      simp only [Set.mem_union, Set.mem_Icc]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        rcases le_total y (1 / 2) with hy | hy
        · exact Or.inl ⟨h1, hy⟩
        · exact Or.inr ⟨hy, h2⟩
    calc
      I₀ ∪ I₁ = ((↑) : ℝ → UnitAddCircle) '' (Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 / 2 : ℝ) 1) :=
        (Set.image_union _ _ _).symm
      _ = ((↑) : ℝ → UnitAddCircle) '' Set.Icc (0 : ℝ) 1 := by rw [hIcc]
      _ = Set.univ := by simpa only [zero_add] using AddCircle.coe_image_Icc_eq (1 : ℝ) 0
  have hinter_sub : I₀ ∩ I₁ ⊆ {(0 : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)} := by
    rintro x ⟨⟨y₀, hy₀, rfl⟩, ⟨y₁, hy₁, hy_eq⟩⟩
    have hy₀_Ico : y₀ ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hy₀.1, by linarith [hy₀.2]⟩
    rcases eq_or_lt_of_le hy₁.2 with rfl | hy₁_lt
    · left
      rw [← hy_eq, AddCircle.coe_period]
    · have hy₁_Ico : y₁ ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨by linarith [hy₁.1], by linarith⟩
      have hy_real : y₁ = y₀ := (AddCircle.coe_eq_coe_iff_of_mem_Ico hy₁_Ico hy₀_Ico).mp hy_eq
      right
      have hy₀_half : y₀ = 1 / 2 := by linarith [hy₀.2, hy₁.1, hy_real]
      rw [hy₀_half]
      exact Set.mem_singleton _
  have hinter_zero : (μ : Measure UnitAddCircle) (I₀ ∩ I₁) = 0 := by
    rw [hμ_eq_vol]
    refine le_antisymm ((measure_mono hinter_sub).trans ?_) (zero_le)
    rw [Set.insert_eq]
    calc
      (volume : Measure UnitAddCircle) ({0} ∪ {((1 / 2 : ℝ) : UnitAddCircle)})
        ≤ (volume : Measure UnitAddCircle) {0} +
            (volume : Measure UnitAddCircle) {((1 / 2 : ℝ) : UnitAddCircle)} :=
          measure_union_le _ _
      _ = 0 := by rw [volume_unitAddCircle_singleton, volume_unitAddCircle_singleton, add_zero]
  have hI₀_vol : (μ : Measure UnitAddCircle) I₀ = ENNReal.ofReal (1 / 2) := by
    rw [hμ_eq_vol]
    have hmp := (UnitAddCircle.measurePreserving_mk 0).measure_preimage
      (measurableSet_torusClosedInterval 0 (1 / 2)).nullMeasurableSet
    rw [Measure.restrict_apply (((AddCircle.measurable_mk' (a := (1 : ℝ)))
      (measurableSet_torusClosedInterval 0 (1 / 2))))] at hmp
    rw [← hmp]
    have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' I₀ ∩ Set.Ioc 0 (0 + 1) =
        insert (1 : ℝ) (Set.Ioc 0 (1 / 2)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, zero_add, Set.mem_insert_iff]
      constructor
      · rintro ⟨⟨y, hy, hyx⟩, hx0, hx1⟩
        rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
        · left
          rw [AddCircle.coe_zero] at hyx
          have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) (0 + 1) := by norm_num
          have hx' : x ∈ Set.Ioc (0 : ℝ) (0 + 1) := ⟨hx0, by linarith⟩
          exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc hx' h1).mp
            (by rw [← hyx, AddCircle.coe_period])
        · right
          have hy' : y ∈ Set.Ioc (0 : ℝ) (0 + 1) := ⟨hy_pos, by linarith [hy.2]⟩
          have hx' : x ∈ Set.Ioc (0 : ℝ) (0 + 1) := ⟨hx0, by linarith⟩
          have hxy : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ioc hy' hx').mp hyx
          exact ⟨by linarith, by linarith [hy.2]⟩
      · rintro (rfl | ⟨hx0, hx1⟩)
        · exact ⟨⟨0, ⟨le_rfl, by norm_num⟩, by rw [AddCircle.coe_zero, AddCircle.coe_period]⟩,
            by norm_num, by norm_num⟩
        · exact ⟨⟨x, ⟨hx0.le, hx1⟩, rfl⟩, hx0, by linarith⟩
    rw [hpre]
    have hins_eq : (volume : Measure ℝ) (insert (1 : ℝ) (Set.Ioc 0 (1 / 2))) =
        volume (Set.Ioc (0 : ℝ) (1 / 2)) := by
      refine le_antisymm ?_ (measure_mono (Set.subset_insert _ _))
      rw [Set.insert_eq]
      calc
        volume ({(1 : ℝ)} ∪ Set.Ioc 0 (1 / 2))
          ≤ volume {(1 : ℝ)} + volume (Set.Ioc (0 : ℝ) (1 / 2)) := measure_union_le _ _
        _ = volume (Set.Ioc (0 : ℝ) (1 / 2)) := by rw [measure_singleton, zero_add]
    rw [hins_eq, Real.volume_Ioc]
    norm_num
  have hI₁_vol : (μ : Measure UnitAddCircle) I₁ = ENNReal.ofReal (1 / 2) := by
    rw [hμ_eq_vol]
    have hmp := (UnitAddCircle.measurePreserving_mk 0).measure_preimage
      (measurableSet_torusClosedInterval (1 / 2) 1).nullMeasurableSet
    rw [Measure.restrict_apply (((AddCircle.measurable_mk' (a := (1 : ℝ)))
      (measurableSet_torusClosedInterval (1 / 2) 1)))] at hmp
    rw [← hmp]
    have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' I₁ ∩ Set.Ioc 0 (0 + 1) = Set.Icc (1 / 2 : ℝ) 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, zero_add, Set.mem_Icc]
      constructor
      · rintro ⟨⟨y, hy, hyx⟩, hx0, hx1⟩
        have hy' : y ∈ Set.Ioc (0 : ℝ) (0 + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hx' : x ∈ Set.Ioc (0 : ℝ) (0 + 1) := ⟨hx0, by linarith⟩
        have hxy : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ioc hy' hx').mp hyx
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · rintro ⟨hx0, hx1⟩
        exact ⟨⟨x, ⟨hx0, hx1⟩, rfl⟩, by linarith, hx1⟩
    rw [hpre, Real.volume_Icc]
    norm_num
  have hI₀_real : (μ : Measure UnitAddCircle).real I₀ = 1 / 2 := by
    rw [Measure.real, hI₀_vol, ENNReal.toReal_ofReal (by norm_num)]
  have hI₁_real : (μ : Measure UnitAddCircle).real I₁ = 1 / 2 := by
    rw [Measure.real, hI₁_vol, ENNReal.toReal_ofReal (by norm_num)]
  have hpow_zero : ∀ n : ℕ, (((2 : ℝ) ^ n : ℝ) : UnitAddCircle) = 0 := by
    intro n
    have hcast : ((2 : ℝ) ^ n : ℝ) = ((2 ^ n : ℕ) : ℝ) := by norm_cast
    rw [hcast, ← mul_one ((2 ^ n : ℕ) : ℝ), ← nsmul_eq_mul, AddCircle.coe_nsmul,
      AddCircle.coe_period, smul_zero]
  have hemp_eq : ∀ N : ℕ, torusEmpiricalMeasure (fun n ↦ β ^ n) N = ν := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN
    · rfl
    · have hpos : 1 ≤ N := Nat.pos_of_ne_zero hN
      apply ProbabilityMeasure.toMeasure_injective
      rw [torusEmpiricalMeasure_coe_of_pos _ hpos]
      have hsum : ∑ n ∈ Finset.Icc 1 N, Measure.dirac (((2 : ℝ) ^ n : ℝ) : UnitAddCircle) =
          (N : ℝ≥0∞) • Measure.dirac (0 : UnitAddCircle) := by
        have hcongr : ∑ n ∈ Finset.Icc 1 N, Measure.dirac (((2 : ℝ) ^ n : ℝ) : UnitAddCircle) =
            ∑ _n ∈ Finset.Icc 1 N, Measure.dirac (0 : UnitAddCircle) :=
          Finset.sum_congr rfl fun n _ ↦ by rw [hpow_zero n]
        rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
      rw [hsum, smul_smul,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN) (ENNReal.natCast_ne_top N), one_smul]
      rfl
  have hdist : IsDistributedAccordingTo (fun n ↦ β ^ n) ν := by
    rw [isDistributedAccordingTo_iff]
    have hfun : torusEmpiricalMeasure (fun n ↦ β ^ n) = fun _ ↦ ν := funext hemp_eq
    rw [hfun]
    exact tendsto_const_nhds
  have hassoc : IsAssociatedMeasure (fun n ↦ β ^ n) ν := hdist.isAssociatedMeasure
  have hmem : ∀ n, 1 ≤ n → ((β ^ n : ℝ) : UnitAddCircle) ∈ if u n = 0 then I₀ else I₁ := by
    intro n _
    dsimp [β]
    rw [hpow_zero n]
    split_ifs
    · exact h0_mem_I₀
    · exact h0_mem_I₁
  have hν_real : (ν : Measure UnitAddCircle).real I₀ = 1 := by
    dsimp [ν]
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_torusClosedInterval 0 (1 / 2)),
      Set.indicator_of_mem h0_mem_I₀, Pi.one_apply, ENNReal.toReal_one]
  refine ⟨hunion, hinter_zero, hI₀_real, hI₁_real, by norm_num, hdist, hassoc, hmem, hν_real, ?_⟩
  rw [hν_real, hI₀_real]
  norm_num

end Erratum

end Papers.arxiv_2401_03866
