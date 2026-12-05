module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, "The
   Bohr radius for operator valued functions on simply connected domain", arXiv:2411.04000 (v1),
   https://arxiv.org/abs/2411.04000v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.BanachHolomorphic.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Order.IntermediateValue

/-!
# Locally Uniformly Summable Weight Sequences and Weighted Bohr--Rogosinski Inequalities

This module formalizes under standard Lean axioms the weight-sequence framework, generalized and
refined weighted Bohr radii, and real-analytic power inequalities from Ahammed and Ahamed,
*The Bohr radius for operator valued functions on simply connected domain* (`arXiv:2411.04000v1`).
The operator-valued weighted Bohr--Rogosinski inequality and its specializations live in
`Papers.arxiv_2411_04000.WeightedBohrRogosinski`.

## Main declarations

- `Papers.arxiv_2411_04000.IsBohrWeightSeq`, `Papers.arxiv_2411_04000.weightTailSum`,
  `Papers.arxiv_2411_04000.refinedBohrTerm`: the class $\mathcal{F}$ of locally uniformly
  summable non-negative continuous weight sequences on $[0, 1)$, its tail series $\Phi_N(r)$, and
  the refined remainder functional $\mathcal{A}(f_m, \varphi, r)$.
- `Papers.arxiv_2411_04000.geomWeightSeq`, `Papers.arxiv_2411_04000.succMulGeomWeightSeq`,
  `Papers.arxiv_2411_04000.sqMulGeomWeightSeq`, `Papers.arxiv_2411_04000.evenGeomWeightSeq`,
  `Papers.arxiv_2411_04000.oddGeomWeightSeq`, `Papers.arxiv_2411_04000.evenPowerWeightSeq`,
  `Papers.arxiv_2411_04000.oddPowerWeightSeq`: canonical concrete members of $\mathcal{F}$ and
  their closed-form tail sums on $[0, 1)$.
- `Papers.arxiv_2411_04000.weightedBohrFuncRadius`,
  `Papers.arxiv_2411_04000.weightedBohrRadius`,
  `Papers.arxiv_2411_04000.refinedWeightedBohrFuncRadius`,
  `Papers.arxiv_2411_04000.refinedWeightedBohrRadius`: generalized and $\mu$-refined weighted
  Bohr radii on domains in $\mathbb{C}$, monotonicity in $(p, q)$, and reduction at $\mu = 0$,
  $m = 0$.
- `Papers.arxiv_2411_04000.one_sub_rpow_ge_half_add`,
  `Papers.arxiv_2411_04000.div_one_sub_rpow_ge_half`: sharp second-order power inequality on
  $[0, 1]$ for $p \in (0, 2]$ and its ratio corollary $(1 - t^p) / (1 - t^2) \ge p / 2$ on
  $[0, 1)$.

## Source correspondence

- Subsection 2.2 (`main.tex` lines 419--429): `IsBohrWeightSeq`, `weightTailSum`,
  `refinedBohrTerm`, `refinedBohrTerm_zero_geomWeightSeq`.
- Definitions in Subsection 2.2 (`main.tex` lines 446--475): `weightedBohrFuncRadius`,
  `weightedBohrRadius`, `weightedBohrRadius_mono`, `refinedWeightedBohrFuncRadius`,
  `refinedWeightedBohrRadius`, `refinedWeightedBohrRadius_zero_eq`.
- Equation `\label{eee-2.5}` (`main.tex` line 771): `one_sub_rpow_ge_half_add`,
  `div_one_sub_rpow_ge_half`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Metric Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2411_04000

/-! ### Part 1: Weight sequences in class $\mathcal{F}$, tail sums, and concrete instances -/

section WeightSequences

/-- A sequence `φ : ℕ → ℝ → ℝ` belongs to the Bohr weight class $\mathcal{F}$ if each `φ n` is
continuous and non-negative on `[0, 1)` and the partial sums `∑_{n < N} φ n r` converge uniformly
to `∑' n, φ n r` on every compact subset of `[0, 1)`. -/
def IsBohrWeightSeq (φ : ℕ → ℝ → ℝ) : Prop :=
  (∀ n, ContinuousOn (φ n) (Set.Ico 0 1)) ∧
    (∀ n, ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ φ n r) ∧
    ∀ K ⊆ Set.Ico (0 : ℝ) 1, IsCompact K →
      TendstoUniformlyOn (fun N r ↦ ∑ n ∈ Finset.range N, φ n r)
        (fun r ↦ ∑' n : ℕ, φ n r) Filter.atTop K

/-- Definitional unfolding of `IsBohrWeightSeq`. -/
theorem isBohrWeightSeq_def (φ : ℕ → ℝ → ℝ) :
    IsBohrWeightSeq φ =
      ((∀ n, ContinuousOn (φ n) (Set.Ico 0 1)) ∧
        (∀ n, ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ φ n r) ∧
        ∀ K ⊆ Set.Ico (0 : ℝ) 1, IsCompact K →
          TendstoUniformlyOn (fun N r ↦ ∑ n ∈ Finset.range N, φ n r)
            (fun r ↦ ∑' n : ℕ, φ n r) Filter.atTop K) :=
  rfl

@[simp, grind =]
theorem isBohrWeightSeq_iff (φ : ℕ → ℝ → ℝ) :
    IsBohrWeightSeq φ ↔
      (∀ n, ContinuousOn (φ n) (Set.Ico 0 1)) ∧
        (∀ n, ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ φ n r) ∧
        ∀ K ⊆ Set.Ico (0 : ℝ) 1, IsCompact K →
          TendstoUniformlyOn (fun N r ↦ ∑ n ∈ Finset.range N, φ n r)
            (fun r ↦ ∑' n : ℕ, φ n r) Filter.atTop K :=
  Iff.rfl

/-- Each term of an `IsBohrWeightSeq` is continuous on `[0, 1)`. -/
theorem IsBohrWeightSeq.continuousOn_term {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ) (n : ℕ) :
    ContinuousOn (φ n) (Set.Ico 0 1) :=
  hφ.1 n

/-- Each term of an `IsBohrWeightSeq` is non-negative on `[0, 1)`. -/
theorem IsBohrWeightSeq.nonneg {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ) (n : ℕ) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ φ n r :=
  hφ.2.1 n r hr

/-- Pointwise summability of an `IsBohrWeightSeq` at every `r ∈ [0, 1)`. -/
theorem IsBohrWeightSeq.summable {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : Summable (fun n : ℕ ↦ φ n r) := by
  have hunif := hφ.2.2 {r} (Set.singleton_subset_iff.mpr hr) isCompact_singleton
  have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, φ n r) atTop
      (𝓝 (∑' n : ℕ, φ n r)) :=
    hunif.tendsto_at (Set.mem_singleton r)
  exact ((hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ hφ.nonneg n hr) _).mpr htend).summable

/-- Continuity of the total series `r ↦ ∑' n, φ n r` on `[0, 1)` for `IsBohrWeightSeq φ`. -/
theorem IsBohrWeightSeq.continuousOn_tsum {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ) :
    ContinuousOn (fun r ↦ ∑' n : ℕ, φ n r) (Set.Ico 0 1) := by
  intro r hr
  let R : ℝ := (r + 1) / 2
  have hrR : r < R := by dsimp [R]; linarith [hr.2]
  have hR1 : R < 1 := by dsimp [R]; linarith [hr.2]
  have hsub : Set.Icc (0 : ℝ) R ⊆ Set.Ico 0 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hR1⟩
  have hunif := hφ.2.2 (Set.Icc 0 R) hsub isCompact_Icc
  have hcont_Icc : ContinuousOn (fun x ↦ ∑' n : ℕ, φ n x) (Set.Icc 0 R) :=
    hunif.continuousOn <| Filter.Frequently.of_forall fun N ↦
      continuousOn_finsetSum (Finset.range N) fun n _ ↦ (hφ.continuousOn_term n).mono hsub
  have hmem : Set.Icc (0 : ℝ) R ∈ 𝓝[Set.Ico 0 1] r := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio R, isOpen_Iio, hrR, fun x hx ↦ ⟨hx.2.1, hx.1.le⟩⟩
  exact (hcont_Icc r ⟨hr.1, hrR.le⟩).mono_of_mem_nhdsWithin hmem

/-- Sufficient Weierstrass M-test criterion for `IsBohrWeightSeq`: if each `φ n` is continuous and
non-negative on `[0, 1)` and on every `[0, R]` (`0 ≤ R < 1`) is dominated by a summable sequence,
then `IsBohrWeightSeq φ`. -/
theorem isBohrWeightSeq_of_locally_dominated {φ : ℕ → ℝ → ℝ}
    (hcont : ∀ n, ContinuousOn (φ n) (Set.Ico 0 1))
    (hnn : ∀ n, ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ φ n r)
    (hdom : ∀ R ∈ Set.Ico (0 : ℝ) 1, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n, ∀ r ∈ Set.Icc (0 : ℝ) R, φ n r ≤ u n) :
    IsBohrWeightSeq φ := by
  refine ⟨hcont, hnn, fun K hK hKcomp ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  · obtain ⟨r₀, hr₀K, hr₀max⟩ := hKcomp.exists_isMaxOn hKne continuousOn_id
    have hr₀ : r₀ ∈ Set.Ico (0 : ℝ) 1 := hK hr₀K
    obtain ⟨u, hu_sum, hu_le⟩ := hdom r₀ hr₀
    have hK_sub : K ⊆ Set.Icc (0 : ℝ) r₀ := fun r hr ↦ ⟨(hK hr).1, hr₀max hr⟩
    exact tendstoUniformlyOn_tsum_nat hu_sum fun n r hr ↦ by
      rw [Real.norm_of_nonneg (hnn n r (hK hr))]
      exact hu_le n r (hK_sub hr)

/-- The tail sum $\Phi_N(r) := \sum_{n=N}^{\infty} \varphi_n(r)$ of a weight sequence `φ`. -/
def weightTailSum (φ : ℕ → ℝ → ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, φ (N + n) r

/-- Definitional unfolding of `weightTailSum`. -/
theorem weightTailSum_def (φ : ℕ → ℝ → ℝ) (N : ℕ) (r : ℝ) :
    weightTailSum φ N r = ∑' n : ℕ, φ (N + n) r :=
  rfl

@[simp, grind =]
theorem weightTailSum_zero (φ : ℕ → ℝ → ℝ) (r : ℝ) :
    weightTailSum φ 0 r = ∑' n : ℕ, φ n r := by
  simp [weightTailSum]

/-- Non-negativity of `weightTailSum φ N r` on `[0, 1)` for `IsBohrWeightSeq φ`. -/
theorem IsBohrWeightSeq.weightTailSum_nonneg {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ)
    (N : ℕ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ weightTailSum φ N r :=
  tsum_nonneg fun n ↦ hφ.nonneg (N + n) hr

/-- Decomposition of the total weight series into its initial `N` terms plus `weightTailSum`. -/
theorem IsBohrWeightSeq.sum_range_add_weightTailSum {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ)
    (N : ℕ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (∑ n ∈ Finset.range N, φ n r) + weightTailSum φ N r = ∑' n : ℕ, φ n r := by
  have hsum := (hφ.summable hr).sum_add_tsum_nat_add N
  simpa [weightTailSum, add_comm] using hsum

/-- Formula expressing `weightTailSum φ N r` as total sum minus finite prefix on `[0, 1)`. -/
theorem IsBohrWeightSeq.weightTailSum_eq_tsum_sub_sum {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ)
    (N : ℕ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    weightTailSum φ N r = (∑' n : ℕ, φ n r) - ∑ n ∈ Finset.range N, φ n r := by
  linarith [hφ.sum_range_add_weightTailSum N hr]

/-- Continuity of `weightTailSum φ N` on `[0, 1)` for `IsBohrWeightSeq φ`. -/
theorem IsBohrWeightSeq.continuousOn_weightTailSum {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ)
    (N : ℕ) : ContinuousOn (weightTailSum φ N) (Set.Ico 0 1) := by
  refine (hφ.continuousOn_tsum.sub
    (continuousOn_finsetSum (Finset.range N) fun n _ ↦ hφ.continuousOn_term n)).congr ?_
  intro r hr
  exact hφ.weightTailSum_eq_tsum_sub_sum N hr

/-- Shifting an `IsBohrWeightSeq` by `m` indices preserves `IsBohrWeightSeq`. -/
theorem IsBohrWeightSeq.shift {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ) (m : ℕ) :
    IsBohrWeightSeq (fun k r ↦ φ (m + k) r) := by
  refine ⟨fun k ↦ hφ.continuousOn_term (m + k), fun k r hr ↦ hφ.nonneg (m + k) hr,
    fun K hK hKcomp ↦ ?_⟩
  have hunif_shift : TendstoUniformlyOn (fun N r ↦ ∑ n ∈ Finset.range (N + m), φ n r)
      (fun r ↦ ∑' n : ℕ, φ n r) atTop K :=
    fun u hu ↦ (tendsto_add_atTop_nat m).eventually (hφ.2.2 K hK hKcomp u hu)
  have hpref : TendstoUniformlyOn (fun _ : ℕ ↦ fun r ↦ ∑ n ∈ Finset.range m, φ n r)
      (fun r ↦ ∑ n ∈ Finset.range m, φ n r) atTop K := by
    intro u hu
    exact Filter.Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu
  have hdiff := hunif_shift.sub hpref
  refine (hdiff.congr_right fun r hr ↦ (hφ.weightTailSum_eq_tsum_sub_sum m (hK hr)).symm).congr ?_
  refine Filter.Eventually.of_forall fun N r _ ↦ ?_
  change ∑ n ∈ Finset.range (N + m), φ n r - ∑ n ∈ Finset.range m, φ n r =
    ∑ k ∈ Finset.range N, φ (m + k) r
  rw [add_comm N m, Finset.sum_range_add, add_sub_cancel_left]

/-- Classical geometric weight sequence `φ_n(r) = r^n`. -/
def geomWeightSeq (n : ℕ) (r : ℝ) : ℝ :=
  r ^ n

/-- Definitional unfolding of `geomWeightSeq`. -/
theorem geomWeightSeq_def (n : ℕ) (r : ℝ) : geomWeightSeq n r = r ^ n :=
  rfl

@[simp, grind =]
theorem geomWeightSeq_apply (n : ℕ) (r : ℝ) : geomWeightSeq n r = r ^ n :=
  rfl

/-- Derivative-weighted geometric sequence `φ_n(r) = (n + 1) r^n`. -/
def succMulGeomWeightSeq (n : ℕ) (r : ℝ) : ℝ :=
  (n + 1 : ℝ) * r ^ n

/-- Definitional unfolding of `succMulGeomWeightSeq`. -/
theorem succMulGeomWeightSeq_def (n : ℕ) (r : ℝ) :
    succMulGeomWeightSeq n r = (n + 1 : ℝ) * r ^ n :=
  rfl

@[simp, grind =]
theorem succMulGeomWeightSeq_apply (n : ℕ) (r : ℝ) :
    succMulGeomWeightSeq n r = (n + 1 : ℝ) * r ^ n :=
  rfl

/-- Square-weighted geometric sequence `φ_0(r) = 1` and `φ_n(r) = n^2 r^n` for `n ≥ 1`. -/
def sqMulGeomWeightSeq (n : ℕ) (r : ℝ) : ℝ :=
  if n = 0 then 1 else (n : ℝ) ^ 2 * r ^ n

/-- Definitional unfolding of `sqMulGeomWeightSeq`. -/
theorem sqMulGeomWeightSeq_def (n : ℕ) (r : ℝ) :
    sqMulGeomWeightSeq n r = if n = 0 then 1 else (n : ℝ) ^ 2 * r ^ n :=
  rfl

@[simp, grind =]
theorem sqMulGeomWeightSeq_zero (r : ℝ) : sqMulGeomWeightSeq 0 r = 1 :=
  rfl

@[simp, grind =]
theorem sqMulGeomWeightSeq_succ (n : ℕ) (r : ℝ) :
    sqMulGeomWeightSeq (n + 1) r = (n + 1 : ℝ) ^ 2 * r ^ (n + 1) := by
  simp [sqMulGeomWeightSeq]

/-- Even-index geometric weight sequence `φ_{2k}(r) = r^{2k}` and `φ_{2k+1}(r) = 0`. -/
def evenGeomWeightSeq (n : ℕ) (r : ℝ) : ℝ :=
  if Even n then r ^ n else 0

/-- Definitional unfolding of `evenGeomWeightSeq`. -/
theorem evenGeomWeightSeq_def (n : ℕ) (r : ℝ) :
    evenGeomWeightSeq n r = if Even n then r ^ n else 0 :=
  rfl

@[simp, grind =]
theorem evenGeomWeightSeq_zero (r : ℝ) : evenGeomWeightSeq 0 r = 1 := by
  simp [evenGeomWeightSeq]

/-- Odd-index geometric weight sequence `φ_0(r) = 1`, `φ_{2k}(r) = 0` (`k ≥ 1`), and
`φ_{2k+1}(r) = r^{2k+1}`. -/
def oddGeomWeightSeq (n : ℕ) (r : ℝ) : ℝ :=
  if n = 0 then 1 else if Odd n then r ^ n else 0

/-- Definitional unfolding of `oddGeomWeightSeq`. -/
theorem oddGeomWeightSeq_def (n : ℕ) (r : ℝ) :
    oddGeomWeightSeq n r = if n = 0 then 1 else if Odd n then r ^ n else 0 :=
  rfl

@[simp, grind =]
theorem oddGeomWeightSeq_zero (r : ℝ) : oddGeomWeightSeq 0 r = 1 :=
  rfl

/-- Full even-power weight sequence `φ_0(r) = 1` and `φ_n(r) = r^{2n}` for `n ≥ 1`. -/
def evenPowerWeightSeq (n : ℕ) (r : ℝ) : ℝ :=
  r ^ (2 * n)

/-- Definitional unfolding of `evenPowerWeightSeq`. -/
theorem evenPowerWeightSeq_def (n : ℕ) (r : ℝ) : evenPowerWeightSeq n r = r ^ (2 * n) :=
  rfl

@[simp, grind =]
theorem evenPowerWeightSeq_apply (n : ℕ) (r : ℝ) : evenPowerWeightSeq n r = r ^ (2 * n) :=
  rfl

/-- Full odd-power weight sequence `φ_0(r) = 1` and `φ_n(r) = r^{2n-1}` for `n ≥ 1`. -/
def oddPowerWeightSeq (n : ℕ) (r : ℝ) : ℝ :=
  if n = 0 then 1 else r ^ (2 * n - 1)

/-- Definitional unfolding of `oddPowerWeightSeq`. -/
theorem oddPowerWeightSeq_def (n : ℕ) (r : ℝ) :
    oddPowerWeightSeq n r = if n = 0 then 1 else r ^ (2 * n - 1) :=
  rfl

@[simp, grind =]
theorem oddPowerWeightSeq_zero (r : ℝ) : oddPowerWeightSeq 0 r = 1 :=
  rfl

@[simp, grind =]
theorem oddPowerWeightSeq_succ (n : ℕ) (r : ℝ) :
    oddPowerWeightSeq (n + 1) r = r ^ (2 * n + 1) := by
  simp [oddPowerWeightSeq, Nat.mul_add]

/-- `geomWeightSeq` belongs to `IsBohrWeightSeq`. -/
theorem isBohrWeightSeq_geomWeightSeq : IsBohrWeightSeq geomWeightSeq := by
  refine isBohrWeightSeq_of_locally_dominated
    (fun n ↦ (continuous_pow n).continuousOn)
    (fun n r hr ↦ pow_nonneg hr.1 n)
    fun R hR ↦ ⟨fun n ↦ R ^ n, summable_geometric_of_lt_one hR.1 hR.2, fun n r hr ↦ ?_⟩
  exact pow_le_pow_left₀ hr.1 hr.2 n

/-- `succMulGeomWeightSeq` belongs to `IsBohrWeightSeq`. -/
theorem isBohrWeightSeq_succMulGeomWeightSeq : IsBohrWeightSeq succMulGeomWeightSeq := by
  refine isBohrWeightSeq_of_locally_dominated
    (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn)
    (fun n r hr ↦ mul_nonneg (by positivity) (pow_nonneg hr.1 n))
    fun R hR ↦ ?_
  have hnorm : ‖R‖ < 1 := by rw [Real.norm_of_nonneg hR.1]; exact hR.2
  have hsum : Summable (fun n : ℕ ↦ (n + 1 : ℝ) * R ^ n) := by
    have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * R ^ n) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
    have h2 : Summable (fun n : ℕ ↦ R ^ n) := summable_geometric_of_lt_one hR.1 hR.2
    exact (h1.add h2).congr fun n ↦ by ring
  refine ⟨fun n ↦ (n + 1 : ℝ) * R ^ n, hsum, fun n r hr ↦ ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 n) (by positivity)

/-- `sqMulGeomWeightSeq` belongs to `IsBohrWeightSeq`. -/
theorem isBohrWeightSeq_sqMulGeomWeightSeq : IsBohrWeightSeq sqMulGeomWeightSeq := by
  refine isBohrWeightSeq_of_locally_dominated
    (fun n ↦ by
      cases n with
      | zero => exact continuousOn_const
      | succ k =>
        have hcont : Continuous fun r : ℝ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ (k + 1) :=
          continuous_const.mul (continuous_pow (k + 1))
        refine hcont.continuousOn.congr fun r _ ↦ ?_
        simp [sqMulGeomWeightSeq])
    (fun n r hr ↦ by
      dsimp [sqMulGeomWeightSeq]
      split_ifs
      · exact zero_le_one
      · exact mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 n))
    fun R hR ↦ ?_
  have hnorm : ‖R‖ < 1 := by rw [Real.norm_of_nonneg hR.1]; exact hR.2
  have hsq : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * R ^ n) :=
    (hasSum_sq_mul_geometric_of_norm_lt_one hnorm).summable
  have hsum : Summable (fun n : ℕ ↦ sqMulGeomWeightSeq n R) := by
    refine hsq.of_norm_bounded_eventually_nat ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hne : n ≠ 0 := by omega
    simp [sqMulGeomWeightSeq, hne, Real.norm_of_nonneg (pow_nonneg hR.1 n)]
  refine ⟨fun n ↦ sqMulGeomWeightSeq n R, hsum, fun n r hr ↦ ?_⟩
  dsimp [sqMulGeomWeightSeq]
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 n) (sq_nonneg _)

/-- `evenGeomWeightSeq` belongs to `IsBohrWeightSeq`. -/
theorem isBohrWeightSeq_evenGeomWeightSeq : IsBohrWeightSeq evenGeomWeightSeq := by
  refine isBohrWeightSeq_of_locally_dominated
    (fun n ↦ by
      by_cases h : Even n
      · exact (continuous_pow n).continuousOn.congr fun r _ ↦ by simp [evenGeomWeightSeq, h]
      · exact (continuousOn_const (c := (0 : ℝ))).congr fun r _ ↦ by
          simp [evenGeomWeightSeq, h])
    (fun n r hr ↦ by
      dsimp [evenGeomWeightSeq]
      split_ifs
      · exact pow_nonneg hr.1 n
      · exact le_rfl)
    fun R hR ↦ ⟨fun n ↦ R ^ n, summable_geometric_of_lt_one hR.1 hR.2, fun n r hr ↦ ?_⟩
  dsimp [evenGeomWeightSeq]
  split_ifs
  · exact pow_le_pow_left₀ hr.1 hr.2 n
  · exact pow_nonneg hR.1 n

/-- `oddGeomWeightSeq` belongs to `IsBohrWeightSeq`. -/
theorem isBohrWeightSeq_oddGeomWeightSeq : IsBohrWeightSeq oddGeomWeightSeq := by
  refine isBohrWeightSeq_of_locally_dominated
    (fun n ↦ by
      cases n with
      | zero => exact continuousOn_const
      | succ k =>
        by_cases h : Odd (k + 1)
        · exact (continuous_pow (k + 1)).continuousOn.congr fun r _ ↦ by
            simp [oddGeomWeightSeq, h]
        · exact (continuousOn_const (c := (0 : ℝ))).congr fun r _ ↦ by
            simp [oddGeomWeightSeq, h])
    (fun n r hr ↦ by
      dsimp [oddGeomWeightSeq]
      split_ifs
      · exact zero_le_one
      · exact pow_nonneg hr.1 n
      · exact le_rfl)
    fun R hR ↦ ⟨fun n ↦ R ^ n, summable_geometric_of_lt_one hR.1 hR.2, fun n r hr ↦ ?_⟩
  dsimp [oddGeomWeightSeq]
  split_ifs with h0
  · subst h0; simp
  · exact pow_le_pow_left₀ hr.1 hr.2 n
  · exact pow_nonneg hR.1 n

/-- `evenPowerWeightSeq` belongs to `IsBohrWeightSeq`. -/
theorem isBohrWeightSeq_evenPowerWeightSeq : IsBohrWeightSeq evenPowerWeightSeq := by
  refine isBohrWeightSeq_of_locally_dominated
    (fun n ↦ (continuous_pow (2 * n)).continuousOn)
    (fun n r hr ↦ pow_nonneg hr.1 (2 * n))
    fun R hR ↦ ?_
  have hR2 : R ^ 2 < 1 := by nlinarith [hR.1, hR.2]
  refine ⟨fun n ↦ (R ^ 2) ^ n, summable_geometric_of_lt_one (sq_nonneg R) hR2, fun n r hr ↦ ?_⟩
  rw [evenPowerWeightSeq, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg r) (pow_le_pow_left₀ hr.1 hr.2 2) n

/-- `oddPowerWeightSeq` belongs to `IsBohrWeightSeq`. -/
theorem isBohrWeightSeq_oddPowerWeightSeq : IsBohrWeightSeq oddPowerWeightSeq := by
  refine isBohrWeightSeq_of_locally_dominated
    (fun n ↦ by
      cases n with
      | zero => exact continuousOn_const
      | succ k => exact (continuous_pow (2 * k + 1)).continuousOn)
    (fun n r hr ↦ by
      cases n with
      | zero => exact zero_le_one
      | succ k => exact pow_nonneg hr.1 (2 * k + 1))
    fun R hR ↦ ⟨fun n ↦ if n = 0 then 1 else R ^ (2 * n - 1), ?_, fun n r hr ↦ ?_⟩
  · have hR2 : R ^ 2 < 1 := by nlinarith [hR.1, hR.2]
    have hshift : Summable (fun k : ℕ ↦ R * (R ^ 2) ^ k) :=
      (summable_geometric_of_lt_one (sq_nonneg R) hR2).mul_left R
    rw [← summable_nat_add_iff 1]
    refine hshift.congr fun k ↦ ?_
    have hk_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    rw [ite_eq_right hk_ne, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_add, pow_one, pow_mul,
      mul_comm]
  · cases n with
    | zero => simp
    | succ k =>
      simp only [oddPowerWeightSeq_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.mul_add]
      exact pow_le_pow_left₀ hr.1 hr.2 (2 * k + 1)

/-- Closed form of the geometric tail sum: `weightTailSum geomWeightSeq N r = r^N / (1 - r)` on
`[0, 1)`. -/
theorem weightTailSum_geomWeightSeq (N : ℕ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    weightTailSum geomWeightSeq N r = r ^ N / (1 - r) := by
  have hfun : (fun n : ℕ ↦ geomWeightSeq (N + n) r) = fun n : ℕ ↦ r ^ N * r ^ n := by
    ext n; simp [geomWeightSeq, pow_add]
  rw [weightTailSum, hfun, tsum_mul_left, tsum_geometric_of_lt_one hr.1 hr.2, div_eq_mul_inv]

/-- Closed form of the derivative-weighted tail sum at `N = 1`:
`weightTailSum succMulGeomWeightSeq 1 r = r * (2 - r) / (1 - r)^2` on `[0, 1)`. -/
theorem weightTailSum_succMulGeomWeightSeq_one {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    weightTailSum succMulGeomWeightSeq 1 r = r * (2 - r) / (1 - r) ^ 2 := by
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr.1]; exact hr.2
  have hs1 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hs2 := hasSum_geometric_of_lt_one hr.1 hr.2
  have htot : ∑' n : ℕ, succMulGeomWeightSeq n r = 1 / (1 - r) ^ 2 := by
    have hadd : HasSum (fun n : ℕ ↦ succMulGeomWeightSeq n r)
        (r / (1 - r) ^ 2 + (1 - r)⁻¹) := by
      refine (hs1.add hs2).congr_fun fun n ↦ ?_
      simp [succMulGeomWeightSeq]; ring
    rw [hadd.tsum_eq]
    have h1r : 1 - r ≠ 0 := by linarith [hr.2]
    field_simp [h1r]
    ring
  rw [isBohrWeightSeq_succMulGeomWeightSeq.weightTailSum_eq_tsum_sub_sum 1 hr, htot]
  simp only [Finset.sum_range_one, succMulGeomWeightSeq, Nat.cast_zero, zero_add, pow_zero, mul_one]
  have h1r : 1 - r ≠ 0 := by linarith [hr.2]
  field_simp [h1r]
  ring

/-- Closed form of the square-weighted tail sum at `N = 1`:
`weightTailSum sqMulGeomWeightSeq 1 r = r * (1 + r) / (1 - r)^3` on `[0, 1)`. -/
theorem weightTailSum_sqMulGeomWeightSeq_one {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    weightTailSum sqMulGeomWeightSeq 1 r = r * (1 + r) / (1 - r) ^ 3 := by
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr.1]; exact hr.2
  have hsq := hasSum_sq_mul_geometric_of_norm_lt_one hnorm
  have hshift := (hasSum_nat_add_iff' 1).mpr hsq
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, pow_zero, zero_mul, sub_zero] at hshift
  have hcongr : HasSum (fun n : ℕ ↦ sqMulGeomWeightSeq (1 + n) r) (r * (1 + r) / (1 - r) ^ 3) :=
    hshift.congr_fun fun n ↦ by simp [sqMulGeomWeightSeq, add_comm]
  exact hcongr.tsum_eq

/-- Closed form of the even geometric tail sum at `N = 1`:
`weightTailSum evenGeomWeightSeq 1 r = r^2 / (1 - r^2)` on `[0, 1)`. -/
theorem weightTailSum_evenGeomWeightSeq_one {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    weightTailSum evenGeomWeightSeq 1 r = r ^ 2 / (1 - r ^ 2) := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have htot : HasSum (fun n : ℕ ↦ evenGeomWeightSeq n r) (1 / (1 - r ^ 2)) := by
    have hgeom : HasSum (fun k : ℕ ↦ (r ^ 2) ^ k) (1 / (1 - r ^ 2)) := by
      simpa [one_div] using hasSum_geometric_of_lt_one (sq_nonneg r) hr2
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by
      dsimp at h; omega
    refine (Function.Injective.hasSum_iff hinj ?_).mp (hgeom.congr_fun fun k ↦ ?_)
    · intro n hn
      have hnot : ¬ Even n := by
        rintro ⟨k, rfl⟩
        exact hn ⟨k, by dsimp; ring⟩
      simp [evenGeomWeightSeq, hnot]
    · simp [evenGeomWeightSeq, pow_mul]
  rw [isBohrWeightSeq_evenGeomWeightSeq.weightTailSum_eq_tsum_sub_sum 1 hr, htot.tsum_eq]
  simp only [Finset.sum_range_one, evenGeomWeightSeq_zero]
  have h1r2 : 1 - r ^ 2 ≠ 0 := by linarith
  field_simp [h1r2]
  ring

/-- Closed form of the odd geometric tail sum at `N = 1`:
`weightTailSum oddGeomWeightSeq 1 r = r / (1 - r^2)` on `[0, 1)`. -/
theorem weightTailSum_oddGeomWeightSeq_one {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    weightTailSum oddGeomWeightSeq 1 r = r / (1 - r ^ 2) := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hgeom : HasSum (fun k : ℕ ↦ r * (r ^ 2) ^ k) (r / (1 - r ^ 2)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one (sq_nonneg r) hr2).mul_left r
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by
    dsimp at h; omega
  have htail : HasSum (fun n : ℕ ↦ oddGeomWeightSeq (1 + n) r) (r / (1 - r ^ 2)) := by
    refine (Function.Injective.hasSum_iff hinj ?_).mp (hgeom.congr_fun fun k ↦ ?_)
    · intro n hn
      have hnot : ¬ Odd (1 + n) := by
        intro hodd
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · exact hn ⟨k, rfl⟩
        · obtain ⟨m, hm⟩ := hodd
          omega
      simp [oddGeomWeightSeq, hnot]
    · have hodd : Odd (1 + 2 * k) := ⟨k, by ring⟩
      change oddGeomWeightSeq (1 + 2 * k) r = r * (r ^ 2) ^ k
      rw [oddGeomWeightSeq_def, ite_eq_right (by omega), ite_eq_left hodd, pow_add, pow_one,
        pow_mul]
  exact htail.tsum_eq

/-- Closed form of the full even-power tail sum at `N = 1`:
`weightTailSum evenPowerWeightSeq 1 r = r^2 / (1 - r^2)` on `[0, 1)`. -/
theorem weightTailSum_evenPowerWeightSeq_one {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    weightTailSum evenPowerWeightSeq 1 r = r ^ 2 / (1 - r ^ 2) := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hfun : (fun n : ℕ ↦ evenPowerWeightSeq (1 + n) r) = fun n : ℕ ↦ r ^ 2 * (r ^ 2) ^ n := by
    ext n
    simp only [evenPowerWeightSeq_apply, Nat.mul_add, mul_one, pow_add, pow_mul]
  rw [weightTailSum, hfun, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r) hr2,
    div_eq_mul_inv]

/-- Closed form of the full odd-power tail sum at `N = 1`:
`weightTailSum oddPowerWeightSeq 1 r = r / (1 - r^2)` on `[0, 1)`. -/
theorem weightTailSum_oddPowerWeightSeq_one {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    weightTailSum oddPowerWeightSeq 1 r = r / (1 - r ^ 2) := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hfun : (fun n : ℕ ↦ oddPowerWeightSeq (1 + n) r) = fun n : ℕ ↦ r * (r ^ 2) ^ n := by
    ext n
    rw [add_comm 1 n, oddPowerWeightSeq_succ, pow_add, pow_one, pow_mul, mul_comm]
  rw [weightTailSum, hfun, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r) hr2,
    div_eq_mul_inv]

end WeightSequences

/-! ### Part 2: Refined remainder functional and generalized weighted Bohr radii -/

section WeightedBohrRadii

/-- The refined remainder functional
$\mathcal{A}(f_m, \varphi, r) := \sum_{n=m+1}^{\infty} \|A_n\|^{2n}
\left(\frac{\varphi_{2n}(r)}{1 + \|A_m\|} + \Phi_{2n+1}(r)\right)$,
where $A_n = (n!)^{-1} f^{(n)}(0)$ is the $n$-th Maclaurin coefficient of $f$ at $0$. -/
def refinedBohrTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (m : ℕ) (φ : ℕ → ℝ → ℝ) (r : ℝ) : ℝ :=
  ∑' k : ℕ,
    ‖(Nat.factorial (m + 1 + k) : ℂ)⁻¹ • iteratedDeriv (m + 1 + k) f 0‖ ^ (2 * (m + 1 + k)) *
      (φ (2 * (m + 1 + k)) r /
        (1 + ‖(Nat.factorial m : ℂ)⁻¹ • iteratedDeriv m f 0‖) +
        weightTailSum φ (2 * (m + 1 + k) + 1) r)

/-- Definitional unfolding of `refinedBohrTerm`. -/
theorem refinedBohrTerm_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (m : ℕ) (φ : ℕ → ℝ → ℝ) (r : ℝ) :
    refinedBohrTerm f m φ r =
      ∑' k : ℕ,
        ‖(Nat.factorial (m + 1 + k) : ℂ)⁻¹ • iteratedDeriv (m + 1 + k) f 0‖ ^ (2 * (m + 1 + k)) *
          (φ (2 * (m + 1 + k)) r /
            (1 + ‖(Nat.factorial m : ℂ)⁻¹ • iteratedDeriv m f 0‖) +
            weightTailSum φ (2 * (m + 1 + k) + 1) r) :=
  rfl

/-- Non-negativity of `refinedBohrTerm` on `[0, 1)` for `IsBohrWeightSeq φ`. -/
theorem IsBohrWeightSeq.refinedBohrTerm_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ) (f : ℂ → E) (m : ℕ) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ refinedBohrTerm f m φ r := by
  refine tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) ?_
  exact add_nonneg (div_nonneg (hφ.nonneg _ hr) (by positivity))
    (hφ.weightTailSum_nonneg _ hr)

/-- At `m = 0` and `φ = geomWeightSeq`, `refinedBohrTerm` simplifies on `[0, 1)` to
`(1 / (1 + ‖f 0‖) + r / (1 - r)) * ∑' n, ‖((n + 1)!)⁻¹ • f^{(n+1)}(0)‖^{2(n+1)} * r^{2(n+1)}`. -/
theorem refinedBohrTerm_zero_geomWeightSeq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    refinedBohrTerm f 0 geomWeightSeq r =
      (1 / (1 + ‖f 0‖) + r / (1 - r)) *
        ∑' n : ℕ,
          ‖((n + 1).factorial : ℂ)⁻¹ • iteratedDeriv (n + 1) f 0‖ ^ (2 * (n + 1)) *
            r ^ (2 * (n + 1)) := by
  have hterm : ∀ n : ℕ,
      ‖(Nat.factorial (0 + 1 + n) : ℂ)⁻¹ • iteratedDeriv (0 + 1 + n) f 0‖ ^ (2 * (0 + 1 + n)) *
        (geomWeightSeq (2 * (0 + 1 + n)) r /
          (1 + ‖(Nat.factorial 0 : ℂ)⁻¹ • iteratedDeriv 0 f 0‖) +
          weightTailSum geomWeightSeq (2 * (0 + 1 + n) + 1) r) =
      (1 / (1 + ‖f 0‖) + r / (1 - r)) *
        (‖((n + 1).factorial : ℂ)⁻¹ • iteratedDeriv (n + 1) f 0‖ ^ (2 * (n + 1)) *
          r ^ (2 * (n + 1))) := by
    intro n
    rw [zero_add, add_comm 1 n, weightTailSum_geomWeightSeq _ hr]
    simp only [geomWeightSeq_apply, Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero,
      one_smul, pow_succ]
    ring
  rw [refinedBohrTerm_def, tsum_congr hterm, tsum_mul_left]

/-- The per-function weighted Bohr radius $R_{p, q, \varphi}(f, \Omega, X)$ on $[0, 1)$. -/
def weightedBohrFuncRadius {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p q : ℝ) (φ : ℕ → ℝ → ℝ) (f : ℂ → X) : ℝ :=
  sSup {r : ℝ | r ∈ Set.Ico (0 : ℝ) 1 ∧
    ‖f 0‖ ^ p * φ 0 r +
      (∑' n : ℕ, ‖((n + 1).factorial : ℂ)⁻¹ • iteratedDeriv (n + 1) f 0‖ * φ (n + 1) r) ^ q ≤
      φ 0 r}

/-- Definitional unfolding of `weightedBohrFuncRadius`. -/
theorem weightedBohrFuncRadius_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p q : ℝ) (φ : ℕ → ℝ → ℝ) (f : ℂ → X) :
    weightedBohrFuncRadius p q φ f =
      sSup {r : ℝ | r ∈ Set.Ico (0 : ℝ) 1 ∧
        ‖f 0‖ ^ p * φ 0 r +
          (∑' n : ℕ, ‖((n + 1).factorial : ℂ)⁻¹ • iteratedDeriv (n + 1) f 0‖ * φ (n + 1) r) ^ q ≤
          φ 0 r} :=
  rfl

/-- The generalized weighted Bohr radius $R_{p, q, \varphi}(\Omega, X)$ over all holomorphic maps
`f : ℂ → X` on `Ω` bounded by `1` in norm on `Ω`. -/
def weightedBohrRadius (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p q : ℝ) (φ : ℕ → ℝ → ℝ) (Ω : Set ℂ) : ℝ :=
  sInf {R : ℝ | ∃ f : ℂ → X, DifferentiableOn ℂ f Ω ∧ (∀ z ∈ Ω, ‖f z‖ ≤ 1) ∧
    R = weightedBohrFuncRadius p q φ f}

/-- Definitional unfolding of `weightedBohrRadius`. -/
theorem weightedBohrRadius_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p q : ℝ) (φ : ℕ → ℝ → ℝ) (Ω : Set ℂ) :
    weightedBohrRadius X p q φ Ω =
      sInf {R : ℝ | ∃ f : ℂ → X, DifferentiableOn ℂ f Ω ∧ (∀ z ∈ Ω, ‖f z‖ ≤ 1) ∧
        R = weightedBohrFuncRadius p q φ f} :=
  rfl

/-- Monotonicity of `weightedBohrFuncRadius` in `(p, q)` when `0 ≤ p₁ ≤ p₂`, `1 ≤ q₁ ≤ q₂`,
`‖f 0‖ ≤ 1`, and `0 ≤ φ 0 r ≤ 1` on `[0, 1)`. -/
theorem weightedBohrFuncRadius_mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {p₁ p₂ q₁ q₂ : ℝ} (hp₀ : 0 ≤ p₁) (hp : p₁ ≤ p₂) (hq₁ : 1 ≤ q₁) (hq : q₁ ≤ q₂)
    {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ) (hφ0_le : ∀ r ∈ Set.Ico (0 : ℝ) 1, φ 0 r ≤ 1)
    {f : ℂ → X} (hf0 : ‖f 0‖ ≤ 1) :
    weightedBohrFuncRadius p₁ q₁ φ f ≤ weightedBohrFuncRadius p₂ q₂ φ f := by
  let S₁ := {r : ℝ | r ∈ Set.Ico (0 : ℝ) 1 ∧
    ‖f 0‖ ^ p₁ * φ 0 r +
      (∑' n : ℕ, ‖((n + 1).factorial : ℂ)⁻¹ • iteratedDeriv (n + 1) f 0‖ * φ (n + 1) r) ^ q₁ ≤
      φ 0 r}
  let S₂ := {r : ℝ | r ∈ Set.Ico (0 : ℝ) 1 ∧
    ‖f 0‖ ^ p₂ * φ 0 r +
      (∑' n : ℕ, ‖((n + 1).factorial : ℂ)⁻¹ • iteratedDeriv (n + 1) f 0‖ * φ (n + 1) r) ^ q₂ ≤
      φ 0 r}
  have hsub : S₁ ⊆ S₂ := by
    rintro r ⟨hr, hineq⟩
    refine ⟨hr, ?_⟩
    have hφ0_nn : 0 ≤ φ 0 r := hφ.nonneg 0 hr
    have hpow_a : ‖f 0‖ ^ p₂ ≤ ‖f 0‖ ^ p₁ :=
      Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hf0 hp₀ hp
    let T : ℝ := ∑' n : ℕ,
      ‖((n + 1).factorial : ℂ)⁻¹ • iteratedDeriv (n + 1) f 0‖ * φ (n + 1) r
    have hT_nn : 0 ≤ T := tsum_nonneg fun n ↦ mul_nonneg (norm_nonneg _) (hφ.nonneg (n + 1) hr)
    have hTq₁_le_one : T ^ q₁ ≤ 1 := by
      have h1 : 0 ≤ ‖f 0‖ ^ p₁ * φ 0 r := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hφ0_nn
      have h2 : T ^ q₁ ≤ φ 0 r := by linarith
      exact h2.trans (hφ0_le r hr)
    have hT_le_one : T ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hgt' : 1 < T ^ q₁ := Real.one_lt_rpow hgt (by linarith)
      linarith
    have hpow_T : T ^ q₂ ≤ T ^ q₁ :=
      Real.rpow_le_rpow_of_exponent_ge' hT_nn hT_le_one (by linarith) hq
    calc ‖f 0‖ ^ p₂ * φ 0 r + T ^ q₂
        ≤ ‖f 0‖ ^ p₁ * φ 0 r + T ^ q₁ :=
          add_le_add (mul_le_mul_of_nonneg_right hpow_a hφ0_nn) hpow_T
      _ ≤ φ 0 r := hineq
  have hbdd₂ : BddAbove S₂ := ⟨1, fun r hr ↦ hr.1.2.le⟩
  rcases S₁.eq_empty_or_nonempty with hS₁e | hS₁ne
  · rw [weightedBohrFuncRadius_def, weightedBohrFuncRadius_def]
    change sSup S₁ ≤ sSup S₂
    rw [hS₁e, Real.sSup_empty]
    exact Real.sSup_nonneg fun r hr ↦ hr.1.1
  · exact csSup_le_csSup hbdd₂ hS₁ne hsub

/-- Inclusion monotonicity $R_{p_1, q_1, \varphi}(\Omega, X) \le R_{p_2, q_2, \varphi}(\Omega, X)$
for `0 ≤ p₁ ≤ p₂` and `1 ≤ q₁ ≤ q₂` when `0 ∈ Ω` and `φ 0 r ≤ 1` on `[0, 1)`. -/
theorem weightedBohrRadius_mono (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    {p₁ p₂ q₁ q₂ : ℝ} (hp₀ : 0 ≤ p₁) (hp : p₁ ≤ p₂) (hq₁ : 1 ≤ q₁) (hq : q₁ ≤ q₂)
    {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ) (hφ0_le : ∀ r ∈ Set.Ico (0 : ℝ) 1, φ 0 r ≤ 1)
    {Ω : Set ℂ} (h0Ω : (0 : ℂ) ∈ Ω) :
    weightedBohrRadius X p₁ q₁ φ Ω ≤ weightedBohrRadius X p₂ q₂ φ Ω := by
  let A₁ := {R : ℝ | ∃ f : ℂ → X, DifferentiableOn ℂ f Ω ∧ (∀ z ∈ Ω, ‖f z‖ ≤ 1) ∧
    R = weightedBohrFuncRadius p₁ q₁ φ f}
  let A₂ := {R : ℝ | ∃ f : ℂ → X, DifferentiableOn ℂ f Ω ∧ (∀ z ∈ Ω, ‖f z‖ ≤ 1) ∧
    R = weightedBohrFuncRadius p₂ q₂ φ f}
  have hA₂_ne : A₂.Nonempty :=
    ⟨weightedBohrFuncRadius p₂ q₂ φ 0, 0, differentiableOn_const 0,
      fun _ _ ↦ by simp, rfl⟩
  have hbdd₁ : BddBelow A₁ := ⟨0, by
    rintro R ⟨f, -, -, rfl⟩
    exact Real.sSup_nonneg fun r hr ↦ hr.1.1⟩
  refine le_csInf hA₂_ne ?_
  rintro R ⟨f, hf_diff, hf_le, rfl⟩
  exact csInf_le_of_le hbdd₁ ⟨f, hf_diff, hf_le, rfl⟩
    (weightedBohrFuncRadius_mono hp₀ hp hq₁ hq hφ hφ0_le (hf_le 0 h0Ω))

/-- The per-function $\mu$-refined weighted Bohr radius $R^\mu_{p, q, m, \varphi}(f, \Omega, X)$
on $[0, 1)$. -/
def refinedWeightedBohrFuncRadius {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (μ : ℝ → ℝ) (p q : ℝ) (m : ℕ) (φ : ℕ → ℝ → ℝ) (f : ℂ → X) : ℝ :=
  sSup {r : ℝ | r ∈ Set.Ico (0 : ℝ) 1 ∧
    ‖(Nat.factorial m : ℂ)⁻¹ • iteratedDeriv m f 0‖ ^ p * φ m r +
      ((∑' k : ℕ,
        ‖(Nat.factorial (m + 1 + k) : ℂ)⁻¹ • iteratedDeriv (m + 1 + k) f 0‖ * φ (m + 1 + k) r) +
        μ r * refinedBohrTerm f m φ r) ^ q ≤ φ m r}

/-- Definitional unfolding of `refinedWeightedBohrFuncRadius`. -/
theorem refinedWeightedBohrFuncRadius_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (μ : ℝ → ℝ) (p q : ℝ) (m : ℕ) (φ : ℕ → ℝ → ℝ) (f : ℂ → X) :
    refinedWeightedBohrFuncRadius μ p q m φ f =
      sSup {r : ℝ | r ∈ Set.Ico (0 : ℝ) 1 ∧
        ‖(Nat.factorial m : ℂ)⁻¹ • iteratedDeriv m f 0‖ ^ p * φ m r +
          ((∑' k : ℕ,
            ‖(Nat.factorial (m + 1 + k) : ℂ)⁻¹ • iteratedDeriv (m + 1 + k) f 0‖ *
              φ (m + 1 + k) r) +
            μ r * refinedBohrTerm f m φ r) ^ q ≤ φ m r} :=
  rfl

/-- The $\mu$-refined weighted Bohr radius $R^\mu_{p, q, m, \varphi}(\Omega, X)$ over all
holomorphic maps `f : ℂ → X` on `Ω` with `∀ j < m, iteratedDeriv j f 0 = 0` and norm bounded by
`1` on `Ω`. -/
def refinedWeightedBohrRadius (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (μ : ℝ → ℝ) (p q : ℝ) (m : ℕ) (φ : ℕ → ℝ → ℝ) (Ω : Set ℂ) : ℝ :=
  sInf {R : ℝ | ∃ f : ℂ → X, DifferentiableOn ℂ f Ω ∧ (∀ z ∈ Ω, ‖f z‖ ≤ 1) ∧
    (∀ j < m, iteratedDeriv j f 0 = 0) ∧
    R = refinedWeightedBohrFuncRadius μ p q m φ f}

/-- Definitional unfolding of `refinedWeightedBohrRadius`. -/
theorem refinedWeightedBohrRadius_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (μ : ℝ → ℝ) (p q : ℝ) (m : ℕ) (φ : ℕ → ℝ → ℝ) (Ω : Set ℂ) :
    refinedWeightedBohrRadius X μ p q m φ Ω =
      sInf {R : ℝ | ∃ f : ℂ → X, DifferentiableOn ℂ f Ω ∧ (∀ z ∈ Ω, ‖f z‖ ≤ 1) ∧
        (∀ j < m, iteratedDeriv j f 0 = 0) ∧
        R = refinedWeightedBohrFuncRadius μ p q m φ f} :=
  rfl

/-- At `μ = 0` and `m = 0`, `refinedWeightedBohrFuncRadius` agrees identically with
`weightedBohrFuncRadius`. -/
@[simp, grind =]
theorem refinedWeightedBohrFuncRadius_zero_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p q : ℝ) (φ : ℕ → ℝ → ℝ) (f : ℂ → X) :
    refinedWeightedBohrFuncRadius (fun _ ↦ 0) p q 0 φ f = weightedBohrFuncRadius p q φ f := by
  simp only [refinedWeightedBohrFuncRadius_def, weightedBohrFuncRadius_def, Nat.factorial_zero,
    Nat.cast_one, inv_one, iteratedDeriv_zero, one_smul, zero_add, zero_mul, add_zero]
  congr 1
  ext r
  simp [add_comm 1]

/-- Reduction $R^0_{p, q, 0, \varphi}(\Omega, X) = R_{p, q, \varphi}(\Omega, X)$ (including
$q = 1$). -/
@[simp, grind =]
theorem refinedWeightedBohrRadius_zero_eq (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p q : ℝ) (φ : ℕ → ℝ → ℝ) (Ω : Set ℂ) :
    refinedWeightedBohrRadius X (fun _ ↦ 0) p q 0 φ Ω = weightedBohrRadius X p q φ Ω := by
  simp [refinedWeightedBohrRadius_def, weightedBohrRadius_def]

end WeightedBohrRadii

/-! ### Part 3: Sharp real-analytic power inequalities on `[0, 1]` -/

section PowerInequalities

/-- Sharp second-order power inequality: for all `t ∈ [0, 1]` and `p ∈ (0, 2]`,
`1 - t ^ p ≥ (p / 2) * (1 - t ^ 2) + (p * (2 - p) / 4) * (1 - t) ^ 2 * (1 + t)`. -/
theorem one_sub_rpow_ge_half_add {p t : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (p / 2) * (1 - t ^ 2) + (p * (2 - p) / 4) * (1 - t) ^ 2 * (1 + t) ≤ 1 - t ^ p := by
  let g : ℝ → ℝ := fun x ↦
    1 - x ^ p - (p / 2) * (1 - x ^ 2) - (p * (2 - p) / 4) * (1 - x) ^ 2 * (1 + x)
  suffices hgnn : 0 ≤ g t by dsimp [g] at hgnn; linarith
  have hg0 : g 0 = (2 - p) ^ 2 / 4 := by
    dsimp [g]
    rw [Real.zero_rpow hp.1.ne']
    ring
  have hg1 : g 1 = 0 := by dsimp [g]; simp
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [hg0]; positivity
  rcases eq_or_lt_of_le hp.2 with rfl | hp2
  · dsimp [g]; rw [Real.rpow_two]; ring_nf; exact le_rfl
  let h : ℝ → ℝ := fun x ↦
    -1 + x ^ (2 - p) + ((2 - p) / 4) * (x ^ (1 - p) + 2 * x ^ (2 - p) - 3 * x ^ (3 - p))
  have hh1 : h 1 = 0 := by dsimp [h]; simp only [Real.one_rpow]; ring
  have hderiv_h : ∀ x > 0, HasDerivAt h
      (((2 - p) / 4) * x ^ (-p) * (1 - x) * ((1 - p) + (9 - 3 * p) * x)) x := by
    intro x hx
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ (2 - p)) ((2 - p) * x ^ (2 - p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ (1 - p)) ((1 - p) * x ^ (1 - p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hd3 : HasDerivAt (fun y : ℝ ↦ y ^ (3 - p)) ((3 - p) * x ^ (3 - p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have htot := (hd1.const_add (-1)).add
      (((hd2.add (hd1.const_mul 2)).sub (hd3.const_mul 3)).const_mul ((2 - p) / 4))
    refine htot.congr_deriv ?_
    have hx1 : x ^ (2 - p - 1) = x ^ (-p) * x := by
      rw [show x ^ (-p) * x = x ^ (-p) * x ^ (1 : ℝ) by simp, ← Real.rpow_add hx]
      congr 1; ring
    have hx2 : x ^ (1 - p - 1) = x ^ (-p) := by congr 1; ring
    have hx3 : x ^ (3 - p - 1) = x ^ (-p) * x ^ 2 := by
      rw [show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hx]
      congr 1; ring
    rw [hx1, hx2, hx3]
    ring
  have hderiv_g : ∀ x > 0, HasDerivAt g (p * x ^ (p - 1) * h x) x := by
    intro x hx
    have hd_rp : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hd_poly : HasDerivAt
        (fun y : ℝ ↦ (p / 2) * (1 - y ^ 2) + (p * (2 - p) / 4) * (1 - y) ^ 2 * (1 + y))
        (-(p * x) - (p * (2 - p) / 4) * (1 + 2 * x - 3 * x ^ 2)) x := by
      have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 2
      have hp2' : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) (2 * (1 - x) * (-1)) x := by
        simpa [Pi.pow_def] using ((hasDerivAt_id' x).const_sub 1).pow 2
      have hp3 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
      have hsub1 := ((hp1.const_sub 1).const_mul (p / 2))
      have hmul2 := ((hp2'.const_mul (p * (2 - p) / 4)).mul hp3)
      exact (hsub1.add hmul2).congr_deriv (by ring)
    have htot := ((hd_rp.const_sub 1).sub hd_poly)
    have heq_g : (fun y : ℝ ↦ (1 - y ^ p) -
        ((p / 2) * (1 - y ^ 2) + (p * (2 - p) / 4) * (1 - y) ^ 2 * (1 + y))) = g := by
      ext y; dsimp [g]; ring
    change HasDerivAt (fun y : ℝ ↦ (1 - y ^ p) -
        ((p / 2) * (1 - y ^ 2) + (p * (2 - p) / 4) * (1 - y) ^ 2 * (1 + y))) _ x at htot
    rw [heq_g] at htot
    refine htot.congr_deriv ?_
    have hm1 : x ^ (p - 1) * x ^ (2 - p) = x := by
      rw [← Real.rpow_add hx, show p - 1 + (2 - p) = 1 by ring, Real.rpow_one]
    have hm2 : x ^ (p - 1) * x ^ (1 - p) = 1 := by
      rw [← Real.rpow_add hx, show p - 1 + (1 - p) = 0 by ring, Real.rpow_zero]
    have hm3 : x ^ (p - 1) * x ^ (3 - p) = x ^ 2 := by
      rw [← Real.rpow_add hx, show p - 1 + (3 - p) = 2 by ring, Real.rpow_two]
    dsimp [h]
    calc -(p * x ^ (p - 1)) - (-(p * x) - p * (2 - p) / 4 * (1 + 2 * x - 3 * x ^ 2))
        = p * (-x ^ (p - 1) + (x ^ (p - 1) * x ^ (2 - p)) +
            ((2 - p) / 4) * ((x ^ (p - 1) * x ^ (1 - p)) +
              2 * (x ^ (p - 1) * x ^ (2 - p)) - 3 * (x ^ (p - 1) * x ^ (3 - p)))) := by
          rw [hm1, hm2, hm3]; ring
      _ = p * x ^ (p - 1) *
            (-1 + x ^ (2 - p) + (2 - p) / 4 *
              (x ^ (1 - p) + 2 * x ^ (2 - p) - 3 * x ^ (3 - p))) := by
          ring
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Icc 0 1) :=
      (Real.continuous_rpow_const hp.1.le).continuousOn
    exact (continuousOn_const.sub h1).sub
      ((continuous_const.mul (continuous_const.sub (continuous_pow 2))).continuousOn)
      |>.sub (((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).mul
        (continuous_const.add continuous_id)).continuousOn)
  rcases le_or_gt p 1 with hp1 | hp1
  · have hh_nonpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, h x ≤ 0 := by
      have hmono : MonotoneOn h (Set.Ioc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
          (fun x hx ↦ (hderiv_h x hx.1).continuousAt.continuousWithinAt)
          (fun x hx ↦ by
            rw [interior_Ioc] at hx
            exact (hderiv_h x hx.1).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        rw [interior_Ioc] at hx
        rw [(hderiv_h x hx.1).deriv]
        have hlin : 0 ≤ (1 - p) + (9 - 3 * p) * x := by nlinarith [hx.1, hp2]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx.1.le _))
          (by linarith [hx.2])) hlin
      exact fun x hx ↦ (hmono ⟨hx.1, hx.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx.2.le).trans_eq hh1
    have hanti : AntitoneOn g (Set.Ioc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) (hg_cont.mono Set.Ioc_subset_Icc_self)
        (fun x hx ↦ by
          rw [interior_Ioc] at hx
          exact (hderiv_g x hx.1).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      rw [interior_Ioc] at hx
      rw [(hderiv_g x hx.1).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hp.1.le (Real.rpow_nonneg hx.1.le _)) (hh_nonpos x hx)
    exact hg1 ▸ hanti ⟨ht0, ht.2⟩ ⟨zero_lt_one, le_rfl⟩ ht.2
  · let t₀ : ℝ := (p - 1) / (9 - 3 * p)
    have hden_pos : 0 < 9 - 3 * p := by linarith
    have ht₀_pos : 0 < t₀ := div_pos (by linarith) hden_pos
    have ht₀_lt1 : t₀ < 1 := (div_lt_one hden_pos).mpr (by linarith)
    have hh_mono_right : MonotoneOn h (Set.Icc t₀ 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ 1)
        (fun x hx ↦ (hderiv_h x (ht₀_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact (hderiv_h x (ht₀_pos.trans hx.1)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hderiv_h x (ht₀_pos.trans hx.1)).deriv]
      have hlin : 0 ≤ (1 - p) + (9 - 3 * p) * x := by
        have := (div_le_iff₀ hden_pos).mp hx.1.le
        linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
        (Real.rpow_nonneg (ht₀_pos.trans hx.1).le _)) (by linarith [hx.2])) hlin
    have hh_anti_left : AntitoneOn h (Set.Ioc 0 t₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 t₀)
        (fun x hx ↦ (hderiv_h x hx.1).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Ioc] at hx
          exact (hderiv_h x hx.1).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      rw [interior_Ioc] at hx
      rw [(hderiv_h x hx.1).deriv]
      have hlin : (1 - p) + (9 - 3 * p) * x ≤ 0 := by
        have := (le_div_iff₀ hden_pos).mp hx.2.le
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (by linarith)
        (Real.rpow_nonneg hx.1.le _)) (by linarith [hx.2, ht₀_lt1])) hlin
    have hg_anti_right : AntitoneOn g (Set.Icc t₀ 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ 1)
        (hg_cont.mono (Set.Icc_subset_Icc ht₀_pos.le le_rfl))
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact (hderiv_g x (ht₀_pos.trans hx.1)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hderiv_g x (ht₀_pos.trans hx.1)).deriv]
      have hhx : h x ≤ 0 :=
        (hh_mono_right ⟨hx.1.le, hx.2.le⟩ ⟨ht₀_lt1.le, le_rfl⟩ hx.2.le).trans_eq hh1
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hp.1.le (Real.rpow_nonneg (ht₀_pos.trans hx.1).le _)) hhx
    rcases le_or_gt t₀ t with htt₀ | htt₀
    · exact hg1 ▸ hg_anti_right ⟨htt₀, ht.2⟩ ⟨ht₀_lt1.le, le_rfl⟩ ht.2
    · rcases le_or_gt (h t) 0 with hht | hht
      · have hg_anti_t : AntitoneOn g (Set.Icc t t₀) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc t t₀)
            (hg_cont.mono (Set.Icc_subset_Icc ht0.le ht₀_lt1.le))
            (fun x hx ↦ by
              rw [interior_Icc] at hx
              exact (hderiv_g x (ht0.trans hx.1)).differentiableAt.differentiableWithinAt)
            fun x hx ↦ ?_
          rw [interior_Icc] at hx
          rw [(hderiv_g x (ht0.trans hx.1)).deriv]
          have hhx : h x ≤ 0 :=
            (hh_anti_left ⟨ht0, htt₀.le⟩ ⟨ht0.trans hx.1, hx.2.le⟩ hx.1.le).trans hht
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg hp.1.le (Real.rpow_nonneg (ht0.trans hx.1).le _)) hhx
        have hgt₀ : 0 ≤ g t₀ :=
          hg1 ▸ hg_anti_right ⟨le_rfl, ht₀_lt1.le⟩ ⟨ht₀_lt1.le, le_rfl⟩ ht₀_lt1.le
        exact hgt₀.trans (hg_anti_t ⟨le_rfl, htt₀.le⟩ ⟨htt₀.le, le_rfl⟩ htt₀.le)
      · have hg_mono_t : MonotoneOn g (Set.Icc 0 t) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
            (hg_cont.mono (Set.Icc_subset_Icc le_rfl ht.2))
            (fun x hx ↦ by
              rw [interior_Icc] at hx
              exact (hderiv_g x hx.1).differentiableAt.differentiableWithinAt)
            fun x hx ↦ ?_
          rw [interior_Icc] at hx
          rw [(hderiv_g x hx.1).deriv]
          have hhx : 0 ≤ h x :=
            hht.le.trans (hh_anti_left ⟨hx.1, hx.2.le.trans htt₀.le⟩ ⟨ht0, htt₀.le⟩ hx.2.le)
          exact mul_nonneg (mul_nonneg hp.1.le (Real.rpow_nonneg hx.1.le _)) hhx
        have hg0_nn : 0 ≤ g 0 := by rw [hg0]; positivity
        exact hg0_nn.trans (hg_mono_t ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0.le)

/-- Power-ratio inequality `(1 - t ^ p) / (1 - t ^ 2) ≥ p / 2` for all `t ∈ [0, 1)` and
`p ∈ (0, 2]`. -/
theorem div_one_sub_rpow_ge_half {p t : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    p / 2 ≤ (1 - t ^ p) / (1 - t ^ 2) := by
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [le_div_iff₀ h1t2]
  have hq := one_sub_rpow_ge_half_add hp ⟨ht.1, ht.2.le⟩
  have hextra : 0 ≤ (p * (2 - p) / 4) * (1 - t) ^ 2 * (1 + t) :=
    mul_nonneg (mul_nonneg (by nlinarith [hp.1, hp.2]) (sq_nonneg _)) (by linarith [ht.1])
  linarith

end PowerInequalities

end Papers.arxiv_2411_04000

end
