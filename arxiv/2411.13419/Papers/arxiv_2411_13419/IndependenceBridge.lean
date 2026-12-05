module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Forest fire model on $\\mathbb{Z}_+$ with delays", arXiv:2411.13419v2,
   https://arxiv.org/abs/2411.13419v2, DOI: https://doi.org/10.1017/jpr.2025.10040. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2411_13419.ForestFireProcess

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Independence, Prefix Truncation, and Spatial Filtrations

Probability-space, prefix-locality, and spatial-filtration bridge connecting mutually independent
driving coordinates `(ξ, θ, Δ)` on `(Ω, P)` with the pathwise and measure-theoretic forest fire
constructions in `Papers.arxiv-2411.13419.ForestFire`,
`Papers.arxiv-2411.13419.ForestFireOccupancy`, and `Papers.arxiv-2411.13419.ForestFireProcess`:

1. **Canonical driving coordinate family and `IsIndepForestFire`**:
   `driverCoord` encodes `(ξ, θ, Δ)` as a single `Fin 3 × ℕ × ℕ`-indexed family, and
   `IsIndepForestFire` extends `IsForestFireProcess` with joint coordinate independence and
   unit-rate exponential regrowth laws `expMeasure 1`.
2. **Prefix truncation and sharp first-hit locality**:
   `truncDriver` restricts driving arrays to sites `y ≤ x`, and `firstHit_succ_congr` proves that
   propagation and arrival at `m + 1` up to and including the first fire reaching `m + 1` depend
   only on sites `y ≤ m` together with `ξ (m + 1) 0`.
3. **Spatial filtrations and disjoint-coordinate independence**:
   `siteSigma` / `siteFiltration` and `recordSpatialSigma` / `recordSpatialFiltration` package the
   prefix and first-hit spatial σ-algebras together with measurability and disjoint-coordinate
   `IndepFun` theorems.

## Main declarations

* `driverCoord`, `IsIndepForestFire`, `isIndepForestFire_of_iIndepFun`,
  `not_isIndepForestFire_zero_xi`
* `truncDriver`, `firstHit_succ_congr`
* `prefixCoord`, `siteSigma`, `siteFiltration`
* `recordSpatialCoord`, `recordSpatialSigma`, `recordSpatialFiltration`
* `indepFun_driverCoord_set`, `indepFun_of_measurable_siteSigma`,
  `indepFun_of_measurable_recordSpatialSigma`,
  `indepFun_xi_and_delta_of_measurable_recordSpatialSigma`

## Source correspondence

`revision1__1_.tex`:
* Driving family independence setup (lines 76–90): `driverCoord`, `IsIndepForestFire`,
  `isIndepForestFire_of_iIndepFun`.
* Spatial filtrations and disjoint-coordinate independence in `\label{t:infirexists}`
  (lines 186–212) and Section 4 (lines 593–612, 672–698, 713–777): `firstHit_succ_congr`,
  `siteFiltration`, `recordSpatialFiltration`,
  `indepFun_xi_and_delta_of_measurable_recordSpatialSigma`.
-/

public section

namespace Papers.arxiv_2411_13419

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function NNReal Topology

/-! ### 1. Canonical Driving Encoding (`driverCoord`) and `IsIndepForestFire` -/

section DriverEncoding

/-- Unified `Fin 3 × ℕ × ℕ`-indexed coordinate family encoding `(ξ, θ, Δ)` via
`(0, x, i) ↦ ξ · x i`, `(1, x, i) ↦ θ · x i`, and `(2, x, i) ↦ Δ · x i`. -/
def driverCoord {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (p : Fin 3 × ℕ × ℕ) (ω : Ω) : ℝ :=
  if p.1 = 0 then ξ ω p.2.1 p.2.2
  else if p.1 = 1 then θ ω p.2.1 p.2.2
  else Δ ω p.2.1 p.2.2

/-- Definitional expansion of `driverCoord`. -/
theorem driverCoord_def {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) :
    driverCoord ξ θ Δ = fun p ω ↦
      if p.1 = 0 then ξ ω p.2.1 p.2.2
      else if p.1 = 1 then θ ω p.2.1 p.2.2
      else Δ ω p.2.1 p.2.2 := by
  unfold driverCoord; rfl

@[simp, grind =]
theorem driverCoord_zero {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (x i : ℕ) (ω : Ω) :
    driverCoord ξ θ Δ (0, x, i) ω = ξ ω x i := by
  unfold driverCoord; rfl

@[simp, grind =]
theorem driverCoord_one {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (x i : ℕ) (ω : Ω) :
    driverCoord ξ θ Δ (1, x, i) ω = θ ω x i := by
  unfold driverCoord; rfl

@[simp, grind =]
theorem driverCoord_two {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (x i : ℕ) (ω : Ω) :
    driverCoord ξ θ Δ (2, x, i) ω = Δ ω x i := by
  unfold driverCoord; rfl

/-- Function-level evaluation of `driverCoord` at tag `0`. -/
theorem driverCoord_zero_eq {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (x i : ℕ) :
    driverCoord ξ θ Δ (0, x, i) = fun ω ↦ ξ ω x i := by
  unfold driverCoord; rfl

/-- Function-level evaluation of `driverCoord` at tag `1`. -/
theorem driverCoord_one_eq {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (x i : ℕ) :
    driverCoord ξ θ Δ (1, x, i) = fun ω ↦ θ ω x i := by
  unfold driverCoord; rfl

/-- Function-level evaluation of `driverCoord` at tag `2`. -/
theorem driverCoord_two_eq {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (x i : ℕ) :
    driverCoord ξ θ Δ (2, x, i) = fun ω ↦ Δ ω x i := by
  unfold driverCoord; rfl

/-- Coordinatewise measurability of `driverCoord` from measurability of `(ξ, θ, Δ)`. -/
theorem measurable_driverCoord {Ω : Type*} [MeasurableSpace Ω] {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i)
    (hθ : ∀ x i, Measurable fun ω ↦ θ ω x i)
    (hΔ : ∀ x i, Measurable fun ω ↦ Δ ω x i) (p : Fin 3 × ℕ × ℕ) :
    Measurable (driverCoord ξ θ Δ p) := by
  rcases p with ⟨⟨c, hc⟩, x, i⟩
  rcases c with _ | _ | _
  · exact hξ x i
  · exact hθ x i
  · have hc2 : (⟨_ + 2, hc⟩ : Fin 3) = 2 := by ext; simp; omega
    rw [hc2]
    exact hΔ x i

/-- Probabilistic forest fire process with mutually independent driving coordinates `(ξ, θ, Δ)`
and unit-rate exponential regrowth waiting times `HasLaw (ξ · x i) (expMeasure 1) P`. -/
structure IsIndepForestFire {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ θ Δ : Ω → ℕ → ℕ → ℝ) : Prop extends IsForestFireProcess P ξ θ Δ where
  indep_driver : iIndepFun (driverCoord ξ θ Δ) P
  hasLaw_xi : ∀ x i, HasLaw (fun ω ↦ ξ ω x i) (expMeasure 1) P

/-- Every coordinate of `driverCoord` is measurable under `IsForestFireProcess P ξ θ Δ`. -/
theorem IsForestFireProcess.measurable_driverCoord {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (hff : IsForestFireProcess P ξ θ Δ)
    (p : Fin 3 × ℕ × ℕ) : Measurable (driverCoord ξ θ Δ p) :=
  Papers.arxiv_2411_13419.measurable_driverCoord
    hff.measurable_xi hff.measurable_theta hff.measurable_delta p

/-- Any injectively indexed subfamily of `driverCoord` is mutually independent under
`IsIndepForestFire P ξ θ Δ`. -/
theorem IsIndepForestFire.iIndepFun_precomp {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ)
    {g : ι → Fin 3 × ℕ × ℕ} (hg : Function.Injective g) :
    iIndepFun (fun a ω ↦ driverCoord ξ θ Δ (g a) ω) P :=
  h.indep_driver.precomp hg

/-- At each site `x`, the regrowth sequence `(ξ · x i)_{i : ℕ}` is mutually independent. -/
theorem IsIndepForestFire.iIndepFun_xi_site {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ) (x : ℕ) :
    iIndepFun (fun i ω ↦ ξ ω x i) P :=
  h.iIndepFun_precomp (g := fun i ↦ (0, x, i)) fun _ _ heq ↦ by simpa using heq

/-- Starting from any site `m`, the initial regrowth sequence `(ξ · (m + k) 0)_{k : ℕ}` is
mutually independent. -/
theorem IsIndepForestFire.iIndepFun_xi_first_from {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ) (m : ℕ) :
    iIndepFun (fun k ω ↦ ξ ω (m + k) 0) P :=
  h.iIndepFun_precomp (g := fun k ↦ (0, m + k, 0)) fun _ _ heq ↦ by simpa using heq

/-- Starting from any site `m`, the initial burning-duration sequence `(θ · (m + k) 0)_{k : ℕ}`
is mutually independent. -/
theorem IsIndepForestFire.iIndepFun_theta_first_from {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ) (m : ℕ) :
    iIndepFun (fun k ω ↦ θ ω (m + k) 0) P :=
  h.iIndepFun_precomp (g := fun k ↦ (1, m + k, 0)) fun _ _ heq ↦ by simpa using heq

/-- Starting from any site `m`, the initial delay sequence `(Δ · (m + k) 0)_{k : ℕ}` is
mutually independent. -/
theorem IsIndepForestFire.iIndepFun_delta_first_from {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ) (m : ℕ) :
    iIndepFun (fun k ω ↦ Δ ω (m + k) 0) P :=
  h.iIndepFun_precomp (g := fun k ↦ (2, m + k, 0)) fun _ _ heq ↦ by simpa using heq

/-- Constructor deriving `IsIndepForestFire P ξ θ Δ` from coordinate measurability, joint
independence `iIndepFun (driverCoord ξ θ Δ) P`, unit-rate exponential laws on `ξ`, and almost-sure
nonnegativity of `θ` and `Δ` (proving positivity and SLLN divergence of `ξ` automatically). -/
theorem isIndepForestFire_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i)
    (hθ : ∀ x i, Measurable fun ω ↦ θ ω x i)
    (hΔ : ∀ x i, Measurable fun ω ↦ Δ ω x i)
    (hind : iIndepFun (driverCoord ξ θ Δ) P)
    (hlaw : ∀ x i, HasLaw (fun ω ↦ ξ ω x i) (expMeasure 1) P)
    (hθ_nn : ∀ x i, ∀ᵐ ω ∂P, 0 ≤ θ ω x i)
    (hΔ_nn : ∀ x i, ∀ᵐ ω ∂P, 0 ≤ Δ ω x i) :
    IsIndepForestFire P ξ θ Δ := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h_xi_pos : ∀ x i, ∀ᵐ ω ∂P, 0 < ξ ω x i := by
    intro x i
    have hmp : ∀ᵐ t ∂(P.map (fun ω ↦ ξ ω x i)), 0 < t := by
      rw [(hlaw x i).map_eq]
      exact TauCeti.Probability.ae_pos_expMeasure 1
    exact ae_of_ae_map (hξ x i).aemeasurable hmp
  have h_div : ∀ x, ∀ᵐ ω ∂P, Tendsto (fun N ↦ ∑ i ∈ Finset.range N, ξ ω x i) atTop atTop := by
    intro x
    let X : ℕ → Ω → ℝ := fun i ω ↦ ξ ω x i
    have hX_indep : Pairwise (fun i j ↦ IndepFun (X i) (X j) P) := by
      intro i j hij
      have hne : ((0 : Fin 3), x, i) ≠ (0, x, j) := by simp [hij]
      exact hind.indepFun hne
    have hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
      ⟨(hξ x i).aemeasurable, (hξ x 0).aemeasurable, by rw [(hlaw x i).map_eq, (hlaw x 0).map_eq]⟩
    have hX0_int : Integrable (X 0) P :=
      (hlaw x 0).integrable
        ((TauCeti.Probability.memLp_id_expMeasure one_pos).integrable one_le_two)
    have hslln := ProbabilityTheory.strong_law_ae_real X hX0_int hX_indep hX_ident
    have hmean_pos : 0 < ∫ ω, X 0 ω ∂P := by
      rw [(hlaw x 0).integral_eq, TauCeti.Probability.integral_id_expMeasure one_pos]
      norm_num
    filter_upwards [hslln] with ω hω
    have hm : Tendsto (fun N : ℕ ↦ (N : ℝ) * ((∑ i ∈ Finset.range N, X i ω) / (N : ℝ)))
        atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_pos hmean_pos hω
    refine hm.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
    rfl
  exact
    { isProbabilityMeasure := hP
      measurable_xi := hξ
      measurable_theta := hθ
      measurable_delta := hΔ
      ae_xi_pos := h_xi_pos
      ae_theta_nonneg := hθ_nn
      ae_delta_nonneg := hΔ_nn
      ae_tendsto_sum_xi := h_div
      indep_driver := hind
      hasLaw_xi := hlaw }

/-- **Negative witness**: the constant `ξ = 0` process on `PUnit` does not satisfy
`IsIndepForestFire`. -/
theorem not_isIndepForestFire_zero_xi :
    ¬ IsIndepForestFire (Measure.dirac PUnit.unit)
      (fun _ _ _ ↦ (0 : ℝ)) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) :=
  fun h ↦ not_isForestFireProcess_zero_xi h.toIsForestFireProcess

end DriverEncoding

/-! ### 2. Prefix Truncation and Sharp First-Hit Locality -/

section PrefixLocality

/-- Spatial truncation of a driving array `d : ℕ → ℕ → ℝ` to sites `y ≤ x` (setting sites
`y > x` to `0`). -/
def truncDriver (d : ℕ → ℕ → ℝ) (x y i : ℕ) : ℝ :=
  if y ≤ x then d y i else 0

/-- Definitional expansion of `truncDriver`. -/
theorem truncDriver_def (d : ℕ → ℕ → ℝ) (x : ℕ) :
    truncDriver d x = fun y i ↦ if y ≤ x then d y i else 0 := by
  unfold truncDriver; rfl

@[simp, grind =]
theorem truncDriver_apply (d : ℕ → ℕ → ℝ) (x y i : ℕ) :
    truncDriver d x y i = if y ≤ x then d y i else 0 := by
  unfold truncDriver; rfl

theorem truncDriver_of_le {y x : ℕ} (hy : y ≤ x) (d : ℕ → ℕ → ℝ) (i : ℕ) :
    truncDriver d x y i = d y i :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hy)

theorem truncDriver_of_gt {x y : ℕ} (hy : x < y) (d : ℕ → ℕ → ℝ) (i : ℕ) :
    truncDriver d x y i = 0 :=
  ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le_of_gt hy) h)

@[simp]
theorem fireReaches_truncDriver_iff {y x : ℕ} (hy : y ≤ x) (ξ θ Δ : ℕ → ℕ → ℝ) (k : ℕ) :
    fireReaches (truncDriver ξ x) (truncDriver θ x) (truncDriver Δ x) y k ↔
      fireReaches ξ θ Δ y k :=
  ((fireReaches_and_arrival_congr (x := x) (k := k)
    (fun _ hz _ _ ↦ truncDriver_of_le hz ξ _)
    (fun _ hz _ _ ↦ truncDriver_of_le hz θ _)
    (fun _ hz _ _ ↦ truncDriver_of_le hz Δ _)).1 y hy k le_rfl).1

@[simp]
theorem fireArrivalTime_truncDriver {y x : ℕ} (hy : y ≤ x) (ξ θ Δ : ℕ → ℕ → ℝ) (k : ℕ) :
    fireArrivalTime (truncDriver ξ x) (truncDriver θ x) (truncDriver Δ x) y k =
      fireArrivalTime ξ θ Δ y k :=
  ((fireReaches_and_arrival_congr (x := x) (k := k)
    (fun _ hz _ _ ↦ truncDriver_of_le hz ξ _)
    (fun _ hz _ _ ↦ truncDriver_of_le hz θ _)
    (fun _ hz _ _ ↦ truncDriver_of_le hz Δ _)).1 y hy k le_rfl).2

@[simp]
theorem siteFireCount_truncDriver {y x : ℕ} (hy : y ≤ x) (ξ θ Δ : ℕ → ℕ → ℝ) (k : ℕ) :
    siteFireCount (truncDriver ξ x) (truncDriver θ x) (truncDriver Δ x) y k =
      siteFireCount ξ θ Δ y k :=
  (fireReaches_and_arrival_congr (x := x) (k := k)
    (fun _ hz _ _ ↦ truncDriver_of_le hz ξ _)
    (fun _ hz _ _ ↦ truncDriver_of_le hz θ _)
    (fun _ hz _ _ ↦ truncDriver_of_le hz Δ _)).2 y hy k (Nat.le_succ k)

@[simp]
theorem siteFireTime_truncDriver {y x : ℕ} (hy : y ≤ x) (ξ θ Δ : ℕ → ℕ → ℝ) (i : ℕ) :
    siteFireTime (truncDriver ξ x) (truncDriver θ x) (truncDriver Δ x) y i =
      siteFireTime ξ θ Δ y i := by
  classical
  rw [siteFireTime_def, siteFireTime_def]
  simp_rw [siteFireCount_truncDriver hy, fireReaches_truncDriver_iff hy,
    fireArrivalTime_truncDriver hy]

@[simp]
theorem treeAppearanceTime_truncDriver {y x : ℕ} (hy : y ≤ x) (ξ θ Δ : ℕ → ℕ → ℝ) (j : ℕ) :
    treeAppearanceTime (truncDriver ξ x) (truncDriver θ x) (truncDriver Δ x) y j =
      treeAppearanceTime ξ θ Δ y j := by
  cases j with
  | zero => simp [hy]
  | succ j => simp [siteFireTime_truncDriver hy, hy]

@[simp]
theorem siteOccupancy_truncDriver {y x : ℕ} (hy : y ≤ x) (ξ θ Δ : ℕ → ℕ → ℝ) (t : ℝ) :
    siteOccupancy (truncDriver ξ x) (truncDriver θ x) (truncDriver Δ x) y t =
      siteOccupancy ξ θ Δ y t := by
  have hiff :
      (∃ j : ℕ,
        (∀ i < j, ∃ k : ℕ,
          siteFireCount (truncDriver ξ x) (truncDriver θ x) (truncDriver Δ x) y k = i ∧
          fireReaches (truncDriver ξ x) (truncDriver θ x) (truncDriver Δ x) y k) ∧
        treeAppearanceTime (truncDriver ξ x) (truncDriver θ x) (truncDriver Δ x) y j ≤ t ∧
        ((∀ k : ℕ, ¬ (siteFireCount (truncDriver ξ x) (truncDriver θ x) (truncDriver Δ x) y k = j ∧
            fireReaches (truncDriver ξ x) (truncDriver θ x) (truncDriver Δ x) y k)) ∨
          t < siteFireTime (truncDriver ξ x) (truncDriver θ x) (truncDriver Δ x) y j)) ↔
      (∃ j : ℕ,
        (∀ i < j, ∃ k : ℕ, siteFireCount ξ θ Δ y k = i ∧ fireReaches ξ θ Δ y k) ∧
        treeAppearanceTime ξ θ Δ y j ≤ t ∧
        ((∀ k : ℕ, ¬ (siteFireCount ξ θ Δ y k = j ∧ fireReaches ξ θ Δ y k)) ∨
          t < siteFireTime ξ θ Δ y j)) := by
    simp_rw [siteFireCount_truncDriver hy, fireReaches_truncDriver_iff hy,
      treeAppearanceTime_truncDriver hy, siteFireTime_truncDriver hy]
  classical
  rw [siteOccupancy_def, siteOccupancy_def]
  by_cases h : ∃ j : ℕ, (∀ i < j, ∃ k : ℕ, siteFireCount ξ θ Δ y k = i ∧ fireReaches ξ θ Δ y k) ∧
      treeAppearanceTime ξ θ Δ y j ≤ t ∧
      ((∀ k : ℕ, ¬ (siteFireCount ξ θ Δ y k = j ∧ fireReaches ξ θ Δ y k)) ∨
        t < siteFireTime ξ θ Δ y j)
  · rw [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc (hiff.mpr h)),
      ite_eq_left_iff.mpr fun hc ↦ False.elim (hc h)]
  · rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (h (hiff.mp hc)),
      ite_eq_right_iff.mpr fun hc ↦ False.elim (h hc)]

/-- Origin fire `k` stops on or before `x` iff it does not reach `x + 1`. -/
theorem fireReach_le_coe_iff (ξ θ Δ : ℕ → ℕ → ℝ) (k x : ℕ) :
    fireReach ξ θ Δ k ≤ (x : ℕ∞) ↔ ¬ fireReaches ξ θ Δ (x + 1) k := by
  rw [← coe_le_fireReach_iff]
  rcases eq_or_ne (fireReach ξ θ Δ k) ⊤ with htop | hne
  · rw [htop]
    simp
  · obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hN]
    norm_cast
    omega

/-- For `N + 1 ≤ x`, the event `fireReach ξ θ Δ k = (N : ℕ∞)` is invariant under
`truncDriver · x`. -/
theorem fireReach_eq_coe_truncDriver_iff {N x : ℕ} (hNx : N + 1 ≤ x) (ξ θ Δ : ℕ → ℕ → ℝ)
    (k : ℕ) :
    fireReach (truncDriver ξ x) (truncDriver θ x) (truncDriver Δ x) k = (N : ℕ∞) ↔
      fireReach ξ θ Δ k = (N : ℕ∞) := by
  rw [fireReach_eq_coe_iff, fireReach_eq_coe_iff,
    fireReaches_truncDriver_iff (Nat.le_of_succ_le hNx), fireReaches_truncDriver_iff hNx]

private lemma siteFireCount_eq_zero_iff_forall_lt_not_fireReaches (ξ θ Δ : ℕ → ℕ → ℝ)
    (x k : ℕ) :
    siteFireCount ξ θ Δ x k = 0 ↔ ∀ r < k, ¬ fireReaches ξ θ Δ x r := by
  classical
  rw [siteFireCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

private lemma firstHit_step_congr {ξ₁ θ₁ Δ₁ ξ₂ θ₂ Δ₂ : ℕ → ℕ → ℝ} {m k : ℕ}
    (hξ : ∀ y ≤ m, ∀ i, ξ₁ y i = ξ₂ y i)
    (hθ : ∀ y ≤ m, ∀ i, θ₁ y i = θ₂ y i)
    (hΔ : ∀ y ≤ m, ∀ i, Δ₁ y i = Δ₂ y i)
    (hξ0 : ξ₁ (m + 1) 0 = ξ₂ (m + 1) 0)
    (hnone₁ : ∀ r < k, ¬ fireReaches ξ₁ θ₁ Δ₁ (m + 1) r)
    (hnone₂ : ∀ r < k, ¬ fireReaches ξ₂ θ₂ Δ₂ (m + 1) r) :
    (fireReaches ξ₁ θ₁ Δ₁ (m + 1) k ↔ fireReaches ξ₂ θ₂ Δ₂ (m + 1) k) ∧
      fireArrivalTime ξ₁ θ₁ Δ₁ (m + 1) k = fireArrivalTime ξ₂ θ₂ Δ₂ (m + 1) k := by
  have hbase_r : ∀ r, (fireReaches ξ₁ θ₁ Δ₁ m r ↔ fireReaches ξ₂ θ₂ Δ₂ m r) ∧
      fireArrivalTime ξ₁ θ₁ Δ₁ m r = fireArrivalTime ξ₂ θ₂ Δ₂ m r := fun r ↦
    (fireReaches_and_arrival_congr (x := m) (k := r)
      (fun y hy i _ ↦ hξ y hy i) (fun y hy i _ ↦ hθ y hy i) (fun y hy i _ ↦ hΔ y hy i)).1
      m le_rfl r le_rfl
  have hbase_c : ∀ r, siteFireCount ξ₁ θ₁ Δ₁ m r = siteFireCount ξ₂ θ₂ Δ₂ m r := fun r ↦
    (fireReaches_and_arrival_congr (x := m) (k := r)
      (fun y hy i _ ↦ hξ y hy i) (fun y hy i _ ↦ hθ y hy i) (fun y hy i _ ↦ hΔ y hy i)).2
      m le_rfl r (Nat.le_succ r)
  have hsft : ∀ i, siteFireTime ξ₁ θ₁ Δ₁ m i = siteFireTime ξ₂ θ₂ Δ₂ m i := by
    intro i
    classical
    rw [siteFireTime_def, siteFireTime_def]
    simp_rw [hbase_c, (hbase_r _).1, (hbase_r _).2]
  have heff : ∀ i, effectiveSpreadStart ξ₁ θ₁ Δ₁ m i = effectiveSpreadStart ξ₂ θ₂ Δ₂ m i := by
    intro i
    simp only [effectiveSpreadStart_def, hsft, hΔ m le_rfl, hθ m le_rfl]
  have hc₁ : siteFireCount ξ₁ θ₁ Δ₁ (m + 1) k = 0 :=
    (siteFireCount_eq_zero_iff_forall_lt_not_fireReaches ξ₁ θ₁ Δ₁ (m + 1) k).mpr hnone₁
  have hc₂ : siteFireCount ξ₂ θ₂ Δ₂ (m + 1) k = 0 :=
    (siteFireCount_eq_zero_iff_forall_lt_not_fireReaches ξ₂ θ₂ Δ₂ (m + 1) k).mpr hnone₂
  have hiff : fireReaches ξ₁ θ₁ Δ₁ (m + 1) k ↔ fireReaches ξ₂ θ₂ Δ₂ (m + 1) k := by
    have hs1 := fireReaches_succ_iff ξ₁ θ₁ Δ₁ m k
    have hs2 := fireReaches_succ_iff ξ₂ θ₂ Δ₂ m k
    dsimp only at hs1 hs2
    rw [hs1, hs2, hc₁, hc₂, treeAppearanceTime_zero, treeAppearanceTime_zero, hξ0]
    simp_rw [(hbase_r k).1, hbase_c k, hsft, hθ m le_rfl, hΔ m le_rfl]
  refine ⟨hiff, ?_⟩
  by_cases hr₁ : fireReaches ξ₁ θ₁ Δ₁ (m + 1) k
  · have hr₂ : fireReaches ξ₂ θ₂ Δ₂ (m + 1) k := hiff.mp hr₁
    rw [fireArrivalTime_succ_of_fireReaches hr₁, fireArrivalTime_succ_of_fireReaches hr₂,
      hc₁, hc₂, treeAppearanceTime_zero, treeAppearanceTime_zero, hξ0, hbase_c k, heff]
  · have hr₂ : ¬ fireReaches ξ₂ θ₂ Δ₂ (m + 1) k := fun h ↦ hr₁ (hiff.mpr h)
    rw [fireArrivalTime_eq_zero_of_not_fireReaches hr₁,
      fireArrivalTime_eq_zero_of_not_fireReaches hr₂]

/-- **Sharp first-hit locality at site `m + 1`**: if two driving triples agree on all sites
`y ≤ m` and satisfy `ξ₁ (m + 1) 0 = ξ₂ (m + 1) 0`, then they agree on whether no origin fire
before `k` reaches `m + 1`, on propagation and arrival time at `m + 1` at the first reaching step,
and on `siteFireTime · (m + 1) 0`. -/
theorem firstHit_succ_congr {ξ₁ θ₁ Δ₁ ξ₂ θ₂ Δ₂ : ℕ → ℕ → ℝ} {m : ℕ}
    (hξ : ∀ y ≤ m, ∀ i, ξ₁ y i = ξ₂ y i)
    (hθ : ∀ y ≤ m, ∀ i, θ₁ y i = θ₂ y i)
    (hΔ : ∀ y ≤ m, ∀ i, Δ₁ y i = Δ₂ y i)
    (hξ0 : ξ₁ (m + 1) 0 = ξ₂ (m + 1) 0) :
    (∀ k, (∀ r < k, ¬ fireReaches ξ₁ θ₁ Δ₁ (m + 1) r) ↔
      (∀ r < k, ¬ fireReaches ξ₂ θ₂ Δ₂ (m + 1) r)) ∧
    (∀ k, (∀ r < k, ¬ fireReaches ξ₁ θ₁ Δ₁ (m + 1) r) →
      (fireReaches ξ₁ θ₁ Δ₁ (m + 1) k ↔ fireReaches ξ₂ θ₂ Δ₂ (m + 1) k) ∧
        fireArrivalTime ξ₁ θ₁ Δ₁ (m + 1) k = fireArrivalTime ξ₂ θ₂ Δ₂ (m + 1) k) ∧
    siteFireTime ξ₁ θ₁ Δ₁ (m + 1) 0 = siteFireTime ξ₂ θ₂ Δ₂ (m + 1) 0 := by
  have hnone_iff : ∀ k, (∀ r < k, ¬ fireReaches ξ₁ θ₁ Δ₁ (m + 1) r) ↔
      (∀ r < k, ¬ fireReaches ξ₂ θ₂ Δ₂ (m + 1) r) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      constructor
      · intro h₁ r hr
        have hnone₁ : ∀ q < k, ¬ fireReaches ξ₁ θ₁ Δ₁ (m + 1) q :=
          fun q hq ↦ h₁ q (Nat.lt_succ_of_lt hq)
        have hnone₂ : ∀ q < k, ¬ fireReaches ξ₂ θ₂ Δ₂ (m + 1) q := ih.mp hnone₁
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · exact hnone₂ r hlt
        · exact fun hreach₂ ↦ h₁ r (Nat.lt_succ_self r)
            ((firstHit_step_congr hξ hθ hΔ hξ0 hnone₁ hnone₂).1.mpr hreach₂)
      · intro h₂ r hr
        have hnone₂ : ∀ q < k, ¬ fireReaches ξ₂ θ₂ Δ₂ (m + 1) q :=
          fun q hq ↦ h₂ q (Nat.lt_succ_of_lt hq)
        have hnone₁ : ∀ q < k, ¬ fireReaches ξ₁ θ₁ Δ₁ (m + 1) q := ih.mpr hnone₂
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · exact hnone₁ r hlt
        · exact fun hreach₁ ↦ h₂ r (Nat.lt_succ_self r)
            ((firstHit_step_congr hξ hθ hΔ hξ0 hnone₁ hnone₂).1.mp hreach₁)
  have hstep : ∀ k, (∀ r < k, ¬ fireReaches ξ₁ θ₁ Δ₁ (m + 1) r) →
      (fireReaches ξ₁ θ₁ Δ₁ (m + 1) k ↔ fireReaches ξ₂ θ₂ Δ₂ (m + 1) k) ∧
        fireArrivalTime ξ₁ θ₁ Δ₁ (m + 1) k = fireArrivalTime ξ₂ θ₂ Δ₂ (m + 1) k :=
    fun k h₁ ↦ firstHit_step_congr hξ hθ hΔ hξ0 h₁ ((hnone_iff k).mp h₁)
  refine ⟨hnone_iff, hstep, ?_⟩
  rw [siteFireTime_def, siteFireTime_def]
  have hpred : ∀ k, (siteFireCount ξ₁ θ₁ Δ₁ (m + 1) k = 0 ∧ fireReaches ξ₁ θ₁ Δ₁ (m + 1) k) ↔
      (siteFireCount ξ₂ θ₂ Δ₂ (m + 1) k = 0 ∧ fireReaches ξ₂ θ₂ Δ₂ (m + 1) k) := by
    intro k
    rw [siteFireCount_eq_zero_iff_forall_lt_not_fireReaches,
      siteFireCount_eq_zero_iff_forall_lt_not_fireReaches]
    constructor
    · rintro ⟨h₁, hr₁⟩
      exact ⟨(hnone_iff k).mp h₁, (hstep k h₁).1.mp hr₁⟩
    · rintro ⟨h₂, hr₂⟩
      have h₁ := (hnone_iff k).mpr h₂
      exact ⟨h₁, (hstep k h₁).1.mpr hr₂⟩
  have hex_iff : (∃ k, siteFireCount ξ₁ θ₁ Δ₁ (m + 1) k = 0 ∧ fireReaches ξ₁ θ₁ Δ₁ (m + 1) k) ↔
      (∃ k, siteFireCount ξ₂ θ₂ Δ₂ (m + 1) k = 0 ∧ fireReaches ξ₂ θ₂ Δ₂ (m + 1) k) :=
    exists_congr hpred
  by_cases hex₁ : ∃ k, siteFireCount ξ₁ θ₁ Δ₁ (m + 1) k = 0 ∧ fireReaches ξ₁ θ₁ Δ₁ (m + 1) k
  · have hex₂ : ∃ k, siteFireCount ξ₂ θ₂ Δ₂ (m + 1) k = 0 ∧ fireReaches ξ₂ θ₂ Δ₂ (m + 1) k :=
      hex_iff.mp hex₁
    rw [dite_eq_left hex₁, dite_eq_left hex₂]
    set k₁ := Classical.choose hex₁
    set k₂ := Classical.choose hex₂
    obtain ⟨hc₁, hr₁⟩ := Classical.choose_spec hex₁
    obtain ⟨hc₂, hr₂⟩ := Classical.choose_spec hex₂
    have hk₁_on_2 : siteFireCount ξ₂ θ₂ Δ₂ (m + 1) k₁ = 0 ∧ fireReaches ξ₂ θ₂ Δ₂ (m + 1) k₁ :=
      (hpred k₁).mp ⟨hc₁, hr₁⟩
    have hk_eq : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
      · exact absurd (hk₁_on_2.1.trans hc₂.symm) (siteFireCount_lt_of_lt hlt hk₁_on_2.2).ne
      · exact heq
      · exact absurd (hc₂.trans hk₁_on_2.1.symm) (siteFireCount_lt_of_lt hgt hr₂).ne
    rw [← hk_eq]
    exact (hstep k₁
      ((siteFireCount_eq_zero_iff_forall_lt_not_fireReaches ξ₁ θ₁ Δ₁ (m + 1) k₁).mp hc₁)).2
  · have hex₂ : ¬ ∃ k, siteFireCount ξ₂ θ₂ Δ₂ (m + 1) k = 0 ∧ fireReaches ξ₂ θ₂ Δ₂ (m + 1) k :=
      fun h ↦ hex₁ (hex_iff.mpr h)
    rw [dite_eq_right hex₁, dite_eq_right hex₂]

end PrefixLocality

/-! ### 3. Spatial σ-Algebras, Filtrations, Measurability, and Disjoint Independence -/

section SpatialFiltrations

private noncomputable def reconstructDriver (c : Fin 3) (S : Set (Fin 3 × ℕ × ℕ))
    (z : S → ℝ) (y i : ℕ) : ℝ := by
  classical
  exact if h : (c, y, i) ∈ S then z ⟨(c, y, i), h⟩ else 0

private lemma measurable_reconstructDriver (c : Fin 3) (S : Set (Fin 3 × ℕ × ℕ)) (y i : ℕ) :
    Measurable fun z : S → ℝ ↦ reconstructDriver c S z y i := by
  classical
  by_cases h : (c, y, i) ∈ S
  · have heq : (fun z : S → ℝ ↦ reconstructDriver c S z y i) =
        fun z ↦ z ⟨(c, y, i), h⟩ := by
      ext z; simp [reconstructDriver, h]
    rw [heq]; exact measurable_pi_apply (⟨(c, y, i), h⟩ : S)
  · have heq : (fun z : S → ℝ ↦ reconstructDriver c S z y i) = fun _ ↦ 0 := by
      ext z; simp [reconstructDriver, h]
    rw [heq]; exact measurable_const

/-- Prefix coordinate restriction `(p : {p : Fin 3 × ℕ × ℕ // p.2.1 ≤ x}) ↦ driverCoord ξ θ Δ p.1 ω`
collecting all driving coordinates at sites `y ≤ x`. -/
def prefixCoord {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (x : ℕ) (ω : Ω)
    (q : {p : Fin 3 × ℕ × ℕ // p.2.1 ≤ x}) : ℝ :=
  driverCoord ξ θ Δ q.1 ω

/-- Definitional expansion of `prefixCoord`. -/
theorem prefixCoord_def {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (x : ℕ) :
    prefixCoord ξ θ Δ x = fun ω q ↦ driverCoord ξ θ Δ q.1 ω := by
  unfold prefixCoord; rfl

@[simp, grind =]
theorem prefixCoord_apply {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (x : ℕ) (ω : Ω)
    (q : {p : Fin 3 × ℕ × ℕ // p.2.1 ≤ x}) :
    prefixCoord ξ θ Δ x ω q = driverCoord ξ θ Δ q.1 ω := by
  unfold prefixCoord; rfl

/-- Spatial σ-algebra generated by all driving coordinates `(ξ y i, θ y i, Δ y i)` at sites
`y ≤ x`. -/
@[instance_reducible]
def siteSigma {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (x : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (prefixCoord ξ θ Δ x) inferInstance

/-- Definitional expansion of `siteSigma`. -/
theorem siteSigma_def {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (x : ℕ) :
    siteSigma ξ θ Δ x = MeasurableSpace.comap (prefixCoord ξ θ Δ x) inferInstance := by
  unfold siteSigma; rfl

/-- `siteSigma` is monotone in the site cutoff `x`. -/
theorem siteSigma_mono {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) {x y : ℕ} (hxy : x ≤ y) :
    siteSigma ξ θ Δ x ≤ siteSigma ξ θ Δ y := by
  let proj : ({p : Fin 3 × ℕ × ℕ // p.2.1 ≤ y} → ℝ) → ({p : Fin 3 × ℕ × ℕ // p.2.1 ≤ x} → ℝ) :=
    fun z q ↦ z ⟨q.1, q.2.trans hxy⟩
  have hproj : Measurable proj := measurable_pi_iff.mpr fun q ↦
    measurable_pi_apply (⟨q.1, q.2.trans hxy⟩ : {p : Fin 3 × ℕ × ℕ // p.2.1 ≤ y})
  have hcomp : prefixCoord ξ θ Δ x = proj ∘ prefixCoord ξ θ Δ y := by
    unfold prefixCoord; rfl
  rw [siteSigma, siteSigma, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hproj.comap_le

/-- Under coordinatewise measurability of `(ξ, θ, Δ)`, `siteSigma ξ θ Δ x` is a sub-σ-algebra of
the ambient measurable space on `Ω`. -/
theorem siteSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ y i, Measurable fun ω ↦ ξ ω y i)
    (hθ : ∀ y i, Measurable fun ω ↦ θ ω y i)
    (hΔ : ∀ y i, Measurable fun ω ↦ Δ ω y i) (x : ℕ) :
    siteSigma ξ θ Δ x ≤ mΩ := by
  rw [siteSigma]
  have hm : Measurable (prefixCoord ξ θ Δ x) :=
    measurable_pi_iff.mpr fun q : {p : Fin 3 × ℕ × ℕ // p.2.1 ≤ x} ↦ by
      change Measurable (driverCoord ξ θ Δ q.1)
      exact measurable_driverCoord hξ hθ hΔ q.1
  exact hm.comap_le

/-- Spatial filtration `x ↦ siteSigma ξ θ Δ x` on `(Ω, mΩ)` associated with an
`IsForestFireProcess`. -/
def siteFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (hff : IsForestFireProcess P ξ θ Δ) : Filtration ℕ mΩ where
  seq := siteSigma ξ θ Δ
  mono' _ _ hxy := siteSigma_mono ξ θ Δ hxy
  le' := siteSigma_le hff.measurable_xi hff.measurable_theta hff.measurable_delta

/-- Definitional sequence of `siteFiltration`. -/
theorem siteFiltration_def {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (hff : IsForestFireProcess P ξ θ Δ) :
    (siteFiltration ξ θ Δ hff : ℕ → MeasurableSpace Ω) = siteSigma ξ θ Δ := by
  unfold siteFiltration; rfl

@[simp, grind =]
theorem siteFiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (hff : IsForestFireProcess P ξ θ Δ) (x : ℕ) :
    siteFiltration ξ θ Δ hff x = siteSigma ξ θ Δ x := by
  unfold siteFiltration; rfl

private lemma reconstruct_prefixCoord_eq_truncDriver {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ)
    (x : ℕ) (ω : Ω) :
    let S : Set (Fin 3 × ℕ × ℕ) := {p | p.2.1 ≤ x}
    reconstructDriver 0 S (prefixCoord ξ θ Δ x ω) = truncDriver (ξ ω) x ∧
      reconstructDriver 1 S (prefixCoord ξ θ Δ x ω) = truncDriver (θ ω) x ∧
      reconstructDriver 2 S (prefixCoord ξ θ Δ x ω) = truncDriver (Δ ω) x := by
  classical
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext y i
    by_cases hy : y ≤ x <;> simp [reconstructDriver, hy]

theorem measurable_xi_siteSigma {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) {y x : ℕ} (hy : y ≤ x)
    (i : ℕ) : Measurable[siteSigma ξ θ Δ x] fun ω ↦ ξ ω y i := by
  have heq : (fun ω ↦ ξ ω y i) =
      (fun z : {p : Fin 3 × ℕ × ℕ // p.2.1 ≤ x} → ℝ ↦ z ⟨(0, y, i), hy⟩) ∘
        prefixCoord ξ θ Δ x := by
    ext ω; simp
  rw [heq, siteSigma]
  exact (measurable_pi_apply _).comp (comap_measurable _)

theorem measurable_theta_siteSigma {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) {y x : ℕ} (hy : y ≤ x)
    (i : ℕ) : Measurable[siteSigma ξ θ Δ x] fun ω ↦ θ ω y i := by
  have heq : (fun ω ↦ θ ω y i) =
      (fun z : {p : Fin 3 × ℕ × ℕ // p.2.1 ≤ x} → ℝ ↦ z ⟨(1, y, i), hy⟩) ∘
        prefixCoord ξ θ Δ x := by
    ext ω; simp
  rw [heq, siteSigma]
  exact (measurable_pi_apply _).comp (comap_measurable _)

theorem measurable_delta_siteSigma {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) {y x : ℕ} (hy : y ≤ x)
    (i : ℕ) : Measurable[siteSigma ξ θ Δ x] fun ω ↦ Δ ω y i := by
  have heq : (fun ω ↦ Δ ω y i) =
      (fun z : {p : Fin 3 × ℕ × ℕ // p.2.1 ≤ x} → ℝ ↦ z ⟨(2, y, i), hy⟩) ∘
        prefixCoord ξ θ Δ x := by
    ext ω; simp
  rw [heq, siteSigma]
  exact (measurable_pi_apply _).comp (comap_measurable _)

theorem measurableSet_fireReaches_siteSigma {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) {y x : ℕ}
    (hy : y ≤ x) (k : ℕ) :
    MeasurableSet[siteSigma ξ θ Δ x] {ω | fireReaches (ξ ω) (θ ω) (Δ ω) y k} := by
  let S : Set (Fin 3 × ℕ × ℕ) := {p | p.2.1 ≤ x}
  have hm : MeasurableSet {z : S → ℝ | fireReaches (reconstructDriver 0 S z)
      (reconstructDriver 1 S z) (reconstructDriver 2 S z) y k} :=
    measurableSet_fireReaches (measurable_reconstructDriver 0 S)
      (measurable_reconstructDriver 1 S) (measurable_reconstructDriver 2 S) y k
  have hpre : {ω | fireReaches (ξ ω) (θ ω) (Δ ω) y k} =
      prefixCoord ξ θ Δ x ⁻¹' {z : S → ℝ | fireReaches (reconstructDriver 0 S z)
        (reconstructDriver 1 S z) (reconstructDriver 2 S z) y k} := by
    ext ω
    obtain ⟨h0, h1, h2⟩ := reconstruct_prefixCoord_eq_truncDriver ξ θ Δ x ω
    change fireReaches (ξ ω) (θ ω) (Δ ω) y k ↔
      fireReaches (reconstructDriver 0 S (prefixCoord ξ θ Δ x ω))
        (reconstructDriver 1 S (prefixCoord ξ θ Δ x ω))
        (reconstructDriver 2 S (prefixCoord ξ θ Δ x ω)) y k
    rw [h0, h1, h2, fireReaches_truncDriver_iff hy]
  rw [siteSigma, hpre]
  exact ⟨_, hm, rfl⟩

theorem measurable_fireArrivalTime_siteSigma {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) {y x : ℕ}
    (hy : y ≤ x) (k : ℕ) :
    Measurable[siteSigma ξ θ Δ x] fun ω ↦ fireArrivalTime (ξ ω) (θ ω) (Δ ω) y k := by
  let S : Set (Fin 3 × ℕ × ℕ) := {p | p.2.1 ≤ x}
  have hm : Measurable fun z : S → ℝ ↦ fireArrivalTime (reconstructDriver 0 S z)
      (reconstructDriver 1 S z) (reconstructDriver 2 S z) y k :=
    measurable_fireArrivalTime (measurable_reconstructDriver 0 S)
      (measurable_reconstructDriver 1 S) (measurable_reconstructDriver 2 S) y k
  have heq : (fun ω ↦ fireArrivalTime (ξ ω) (θ ω) (Δ ω) y k) =
      (fun z : S → ℝ ↦ fireArrivalTime (reconstructDriver 0 S z)
        (reconstructDriver 1 S z) (reconstructDriver 2 S z) y k) ∘ prefixCoord ξ θ Δ x := by
    ext ω
    obtain ⟨h0, h1, h2⟩ := reconstruct_prefixCoord_eq_truncDriver ξ θ Δ x ω
    dsimp only [Function.comp_apply]
    rw [h0, h1, h2, fireArrivalTime_truncDriver hy]
  rw [heq, siteSigma]
  exact hm.comp (comap_measurable _)

theorem measurable_siteFireCount_siteSigma {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) {y x : ℕ}
    (hy : y ≤ x) (k : ℕ) :
    Measurable[siteSigma ξ θ Δ x] fun ω ↦ siteFireCount (ξ ω) (θ ω) (Δ ω) y k := by
  let S : Set (Fin 3 × ℕ × ℕ) := {p | p.2.1 ≤ x}
  have hm : Measurable fun z : S → ℝ ↦ siteFireCount (reconstructDriver 0 S z)
      (reconstructDriver 1 S z) (reconstructDriver 2 S z) y k :=
    measurable_siteFireCount (measurable_reconstructDriver 0 S)
      (measurable_reconstructDriver 1 S) (measurable_reconstructDriver 2 S) y k
  have heq : (fun ω ↦ siteFireCount (ξ ω) (θ ω) (Δ ω) y k) =
      (fun z : S → ℝ ↦ siteFireCount (reconstructDriver 0 S z)
        (reconstructDriver 1 S z) (reconstructDriver 2 S z) y k) ∘ prefixCoord ξ θ Δ x := by
    ext ω
    obtain ⟨h0, h1, h2⟩ := reconstruct_prefixCoord_eq_truncDriver ξ θ Δ x ω
    dsimp only [Function.comp_apply]
    rw [h0, h1, h2, siteFireCount_truncDriver hy]
  rw [heq, siteSigma]
  exact hm.comp (comap_measurable _)

theorem measurable_siteFireTime_siteSigma {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) {y x : ℕ}
    (hy : y ≤ x) (i : ℕ) :
    Measurable[siteSigma ξ θ Δ x] fun ω ↦ siteFireTime (ξ ω) (θ ω) (Δ ω) y i := by
  let S : Set (Fin 3 × ℕ × ℕ) := {p | p.2.1 ≤ x}
  have hm : Measurable fun z : S → ℝ ↦ siteFireTime (reconstructDriver 0 S z)
      (reconstructDriver 1 S z) (reconstructDriver 2 S z) y i :=
    measurable_siteFireTime (measurable_reconstructDriver 0 S)
      (measurable_reconstructDriver 1 S) (measurable_reconstructDriver 2 S) y i
  have heq : (fun ω ↦ siteFireTime (ξ ω) (θ ω) (Δ ω) y i) =
      (fun z : S → ℝ ↦ siteFireTime (reconstructDriver 0 S z)
        (reconstructDriver 1 S z) (reconstructDriver 2 S z) y i) ∘ prefixCoord ξ θ Δ x := by
    ext ω
    obtain ⟨h0, h1, h2⟩ := reconstruct_prefixCoord_eq_truncDriver ξ θ Δ x ω
    dsimp only [Function.comp_apply]
    rw [h0, h1, h2, siteFireTime_truncDriver hy]
  rw [heq, siteSigma]
  exact hm.comp (comap_measurable _)

theorem measurable_treeAppearanceTime_siteSigma {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) {y x : ℕ}
    (hy : y ≤ x) (j : ℕ) :
    Measurable[siteSigma ξ θ Δ x] fun ω ↦ treeAppearanceTime (ξ ω) (θ ω) (Δ ω) y j := by
  let S : Set (Fin 3 × ℕ × ℕ) := {p | p.2.1 ≤ x}
  have hm : Measurable fun z : S → ℝ ↦ treeAppearanceTime (reconstructDriver 0 S z)
      (reconstructDriver 1 S z) (reconstructDriver 2 S z) y j :=
    measurable_treeAppearanceTime (measurable_reconstructDriver 0 S)
      (measurable_reconstructDriver 1 S) (measurable_reconstructDriver 2 S) y j
  have heq : (fun ω ↦ treeAppearanceTime (ξ ω) (θ ω) (Δ ω) y j) =
      (fun z : S → ℝ ↦ treeAppearanceTime (reconstructDriver 0 S z)
        (reconstructDriver 1 S z) (reconstructDriver 2 S z) y j) ∘ prefixCoord ξ θ Δ x := by
    ext ω
    obtain ⟨h0, h1, h2⟩ := reconstruct_prefixCoord_eq_truncDriver ξ θ Δ x ω
    dsimp only [Function.comp_apply]
    rw [h0, h1, h2, treeAppearanceTime_truncDriver hy]
  rw [heq, siteSigma]
  exact hm.comp (comap_measurable _)

theorem measurable_siteOccupancy_siteSigma {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) {y x : ℕ}
    (hy : y ≤ x) (t : ℝ) :
    Measurable[siteSigma ξ θ Δ x] fun ω ↦ siteOccupancy (ξ ω) (θ ω) (Δ ω) y t := by
  let S : Set (Fin 3 × ℕ × ℕ) := {p | p.2.1 ≤ x}
  have hm : Measurable fun z : S → ℝ ↦ siteOccupancy (reconstructDriver 0 S z)
      (reconstructDriver 1 S z) (reconstructDriver 2 S z) y t :=
    measurable_siteOccupancy (measurable_reconstructDriver 0 S)
      (measurable_reconstructDriver 1 S) (measurable_reconstructDriver 2 S) y t
  have heq : (fun ω ↦ siteOccupancy (ξ ω) (θ ω) (Δ ω) y t) =
      (fun z : S → ℝ ↦ siteOccupancy (reconstructDriver 0 S z)
        (reconstructDriver 1 S z) (reconstructDriver 2 S z) y t) ∘ prefixCoord ξ θ Δ x := by
    ext ω
    obtain ⟨h0, h1, h2⟩ := reconstruct_prefixCoord_eq_truncDriver ξ θ Δ x ω
    dsimp only [Function.comp_apply]
    rw [h0, h1, h2, siteOccupancy_truncDriver hy]
  rw [heq, siteSigma]
  exact hm.comp (comap_measurable _)

theorem measurableSet_fireReach_eq_coe_siteSigma {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) {N x : ℕ}
    (hNx : N < x) (k : ℕ) :
    MeasurableSet[siteSigma ξ θ Δ x] {ω | fireReach (ξ ω) (θ ω) (Δ ω) k = (N : ℕ∞)} := by
  have heq : {ω | fireReach (ξ ω) (θ ω) (Δ ω) k = (N : ℕ∞)} =
      {ω | fireReaches (ξ ω) (θ ω) (Δ ω) N k} ∩
        {ω | fireReaches (ξ ω) (θ ω) (Δ ω) (N + 1) k}ᶜ := by
    ext ω; simp [fireReach_eq_coe_iff]
  rw [heq]
  exact (measurableSet_fireReaches_siteSigma ξ θ Δ hNx.le k).inter
    (measurableSet_fireReaches_siteSigma ξ θ Δ hNx k).compl

/-- First-hit spatial coordinate restriction collecting `(ξ y i, θ y i, Δ y i)` for `y ≤ m`
together with `ξ (m + 1) 0`. -/
def recordSpatialCoord {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (m : ℕ) (ω : Ω)
    (q : {p : Fin 3 × ℕ × ℕ // p.2.1 ≤ m ∨ p = (0, m + 1, 0)}) : ℝ :=
  driverCoord ξ θ Δ q.1 ω

/-- Definitional expansion of `recordSpatialCoord`. -/
theorem recordSpatialCoord_def {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (m : ℕ) :
    recordSpatialCoord ξ θ Δ m = fun ω q ↦ driverCoord ξ θ Δ q.1 ω := by
  unfold recordSpatialCoord; rfl

@[simp, grind =]
theorem recordSpatialCoord_apply {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (m : ℕ) (ω : Ω)
    (q : {p : Fin 3 × ℕ × ℕ // p.2.1 ≤ m ∨ p = (0, m + 1, 0)}) :
    recordSpatialCoord ξ θ Δ m ω q = driverCoord ξ θ Δ q.1 ω := by
  unfold recordSpatialCoord; rfl

/-- Spatial σ-algebra generated by all driving coordinates at sites `y ≤ m` together with
`ξ (m + 1) 0`. -/
@[instance_reducible]
def recordSpatialSigma {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (m : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (recordSpatialCoord ξ θ Δ m) inferInstance

/-- Definitional expansion of `recordSpatialSigma`. -/
theorem recordSpatialSigma_def {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (m : ℕ) :
    recordSpatialSigma ξ θ Δ m =
      MeasurableSpace.comap (recordSpatialCoord ξ θ Δ m) inferInstance := by
  unfold recordSpatialSigma; rfl

/-- `siteSigma ξ θ Δ m` is contained in `recordSpatialSigma ξ θ Δ m`. -/
theorem siteSigma_le_recordSpatialSigma {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (m : ℕ) :
    siteSigma ξ θ Δ m ≤ recordSpatialSigma ξ θ Δ m := by
  let proj : ({p : Fin 3 × ℕ × ℕ // p.2.1 ≤ m ∨ p = (0, m + 1, 0)} → ℝ) →
      ({p : Fin 3 × ℕ × ℕ // p.2.1 ≤ m} → ℝ) :=
    fun z q ↦ z ⟨q.1, Or.inl q.2⟩
  have hproj : Measurable proj := measurable_pi_iff.mpr fun q ↦
    measurable_pi_apply
      (⟨q.1, Or.inl q.2⟩ : {p : Fin 3 × ℕ × ℕ // p.2.1 ≤ m ∨ p = (0, m + 1, 0)})
  have hcomp : prefixCoord ξ θ Δ m = proj ∘ recordSpatialCoord ξ θ Δ m := by
    unfold prefixCoord recordSpatialCoord; rfl
  rw [siteSigma, recordSpatialSigma, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hproj.comap_le

/-- `recordSpatialSigma ξ θ Δ m` is contained in `siteSigma ξ θ Δ (m + 1)`. -/
theorem recordSpatialSigma_le_siteSigma_succ {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (m : ℕ) :
    recordSpatialSigma ξ θ Δ m ≤ siteSigma ξ θ Δ (m + 1) := by
  have hsub : ∀ p : Fin 3 × ℕ × ℕ, p.2.1 ≤ m ∨ p = (0, m + 1, 0) → p.2.1 ≤ m + 1 := by
    rintro p (hle | rfl)
    · omega
    · simp
  let proj : ({p : Fin 3 × ℕ × ℕ // p.2.1 ≤ m + 1} → ℝ) →
      ({p : Fin 3 × ℕ × ℕ // p.2.1 ≤ m ∨ p = (0, m + 1, 0)} → ℝ) :=
    fun z q ↦ z ⟨q.1, hsub q.1 q.2⟩
  have hproj : Measurable proj := measurable_pi_iff.mpr fun q ↦
    measurable_pi_apply (⟨q.1, hsub q.1 q.2⟩ : {p : Fin 3 × ℕ × ℕ // p.2.1 ≤ m + 1})
  have hcomp : recordSpatialCoord ξ θ Δ m = proj ∘ prefixCoord ξ θ Δ (m + 1) := by
    unfold recordSpatialCoord prefixCoord; rfl
  rw [recordSpatialSigma, siteSigma, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hproj.comap_le

/-- `recordSpatialSigma` is monotone in `m`. -/
theorem recordSpatialSigma_mono {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) {m m' : ℕ}
    (hmm' : m ≤ m') :
    recordSpatialSigma ξ θ Δ m ≤ recordSpatialSigma ξ θ Δ m' := by
  rcases eq_or_lt_of_le hmm' with rfl | hlt
  · exact le_rfl
  · exact (recordSpatialSigma_le_siteSigma_succ ξ θ Δ m).trans
      ((siteSigma_mono ξ θ Δ hlt).trans (siteSigma_le_recordSpatialSigma ξ θ Δ m'))

/-- Under coordinatewise measurability of `(ξ, θ, Δ)`, `recordSpatialSigma ξ θ Δ m` is a
sub-σ-algebra of `mΩ`. -/
theorem recordSpatialSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ y i, Measurable fun ω ↦ ξ ω y i)
    (hθ : ∀ y i, Measurable fun ω ↦ θ ω y i)
    (hΔ : ∀ y i, Measurable fun ω ↦ Δ ω y i) (m : ℕ) :
    recordSpatialSigma ξ θ Δ m ≤ mΩ :=
  (recordSpatialSigma_le_siteSigma_succ ξ θ Δ m).trans (siteSigma_le hξ hθ hΔ (m + 1))

/-- Spatial filtration `m ↦ recordSpatialSigma ξ θ Δ m` associated with an
`IsForestFireProcess`. -/
def recordSpatialFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (hff : IsForestFireProcess P ξ θ Δ) : Filtration ℕ mΩ where
  seq := recordSpatialSigma ξ θ Δ
  mono' _ _ hmm' := recordSpatialSigma_mono ξ θ Δ hmm'
  le' := recordSpatialSigma_le hff.measurable_xi hff.measurable_theta hff.measurable_delta

/-- Definitional sequence of `recordSpatialFiltration`. -/
theorem recordSpatialFiltration_def {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (hff : IsForestFireProcess P ξ θ Δ) :
    (recordSpatialFiltration ξ θ Δ hff : ℕ → MeasurableSpace Ω) =
      recordSpatialSigma ξ θ Δ := by
  unfold recordSpatialFiltration; rfl

@[simp, grind =]
theorem recordSpatialFiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (hff : IsForestFireProcess P ξ θ Δ) (m : ℕ) :
    recordSpatialFiltration ξ θ Δ hff m = recordSpatialSigma ξ θ Δ m := by
  unfold recordSpatialFiltration; rfl

theorem measurable_xi_succ_zero_recordSpatialSigma {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (m : ℕ) :
    Measurable[recordSpatialSigma ξ θ Δ m] fun ω ↦ ξ ω (m + 1) 0 := by
  have heq : (fun ω ↦ ξ ω (m + 1) 0) =
      (fun z : {p : Fin 3 × ℕ × ℕ // p.2.1 ≤ m ∨ p = (0, m + 1, 0)} → ℝ ↦
        z ⟨(0, m + 1, 0), Or.inr rfl⟩) ∘ recordSpatialCoord ξ θ Δ m := by
    ext ω; simp
  rw [heq, recordSpatialSigma]
  exact (measurable_pi_apply _).comp (comap_measurable _)

theorem measurable_siteFireTime_recordSpatialSigma {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ)
    {y m : ℕ} (hy : y ≤ m) (i : ℕ) :
    Measurable[recordSpatialSigma ξ θ Δ m] fun ω ↦ siteFireTime (ξ ω) (θ ω) (Δ ω) y i :=
  (measurable_siteFireTime_siteSigma ξ θ Δ hy i).mono
    (siteSigma_le_recordSpatialSigma ξ θ Δ m) le_rfl

/-- `siteFireTime · (m + 1) 0` is `recordSpatialSigma ξ θ Δ m`-measurable. -/
theorem measurable_siteFireTime_succ_zero_recordSpatialSigma {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ)
    (m : ℕ) :
    Measurable[recordSpatialSigma ξ θ Δ m] fun ω ↦ siteFireTime (ξ ω) (θ ω) (Δ ω) (m + 1) 0 := by
  let S : Set (Fin 3 × ℕ × ℕ) := {p | p.2.1 ≤ m ∨ p = (0, m + 1, 0)}
  have hm : Measurable fun z : S → ℝ ↦ siteFireTime (reconstructDriver 0 S z)
      (reconstructDriver 1 S z) (reconstructDriver 2 S z) (m + 1) 0 :=
    measurable_siteFireTime (measurable_reconstructDriver 0 S)
      (measurable_reconstructDriver 1 S) (measurable_reconstructDriver 2 S) (m + 1) 0
  have heq : (fun ω ↦ siteFireTime (ξ ω) (θ ω) (Δ ω) (m + 1) 0) =
      (fun z : S → ℝ ↦ siteFireTime (reconstructDriver 0 S z)
        (reconstructDriver 1 S z) (reconstructDriver 2 S z) (m + 1) 0) ∘
        recordSpatialCoord ξ θ Δ m := by
    ext ω
    classical
    refine (firstHit_succ_congr
      (fun y hy i ↦ by simp [reconstructDriver, S, hy])
      (fun y hy i ↦ by simp [reconstructDriver, S, hy])
      (fun y hy i ↦ by simp [reconstructDriver, S, hy])
      (by simp [reconstructDriver, S])).2.2
  rw [heq, recordSpatialSigma]
  exact hm.comp (comap_measurable _)

/-- Disjoint subsets of `Fin 3 × ℕ × ℕ` induce independent coordinate restrictions under
`IsIndepForestFire P ξ θ Δ`. -/
theorem indepFun_driverCoord_set {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ)
    (S T : Set (Fin 3 × ℕ × ℕ)) (hST : Disjoint S T) :
    IndepFun (fun ω (p : S) ↦ driverCoord ξ θ Δ p.1 ω)
      (fun ω (q : T) ↦ driverCoord ξ θ Δ q.1 ω) P :=
  h.indep_driver.indepFun_set S T hST h.measurable_driverCoord

/-- Tail coordinate restriction collecting all driving coordinates on sites `y > x`. -/
def siteTailCoord {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (x : ℕ) (ω : Ω)
    (q : {p : Fin 3 × ℕ × ℕ // ¬ p.2.1 ≤ x}) : ℝ :=
  driverCoord ξ θ Δ q.1 ω

/-- Definitional expansion of `siteTailCoord`. -/
theorem siteTailCoord_def {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (x : ℕ) :
    siteTailCoord ξ θ Δ x = fun ω q ↦ driverCoord ξ θ Δ q.1 ω := by
  unfold siteTailCoord; rfl

@[simp, grind =]
theorem siteTailCoord_apply {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (x : ℕ) (ω : Ω)
    (q : {p : Fin 3 × ℕ × ℕ // ¬ p.2.1 ≤ x}) :
    siteTailCoord ξ θ Δ x ω q = driverCoord ξ θ Δ q.1 ω := by
  unfold siteTailCoord; rfl

/-- `prefixCoord ξ θ Δ x` and `siteTailCoord ξ θ Δ x` are independent under
`IsIndepForestFire P ξ θ Δ`. -/
theorem indepFun_prefixCoord_siteTailCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ) (x : ℕ) :
    IndepFun (prefixCoord ξ θ Δ x) (siteTailCoord ξ θ Δ x) P := by
  unfold prefixCoord siteTailCoord
  exact indepFun_driverCoord_set h {p | p.2.1 ≤ x} {p | ¬ p.2.1 ≤ x} disjoint_compl_right

/-- Complementary coordinate restriction to `recordSpatialCoord ξ θ Δ m`, collecting all
coordinates in `{p | ¬ (p.2.1 ≤ m ∨ p = (0, m + 1, 0))}` (including `ξ · (m + 1) (j + 1)`,
`θ · (m + 1) j`, `Δ · (m + 1) j`, and all `(ξ, θ, Δ)` at sites `y ≥ m + 2`). -/
def recordSpatialComplCoord {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (m : ℕ) (ω : Ω)
    (q : {p : Fin 3 × ℕ × ℕ // ¬ (p.2.1 ≤ m ∨ p = (0, m + 1, 0))}) : ℝ :=
  driverCoord ξ θ Δ q.1 ω

/-- Definitional expansion of `recordSpatialComplCoord`. -/
theorem recordSpatialComplCoord_def {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (m : ℕ) :
    recordSpatialComplCoord ξ θ Δ m = fun ω q ↦ driverCoord ξ θ Δ q.1 ω := by
  unfold recordSpatialComplCoord; rfl

@[simp, grind =]
theorem recordSpatialComplCoord_apply {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (m : ℕ) (ω : Ω)
    (q : {p : Fin 3 × ℕ × ℕ // ¬ (p.2.1 ≤ m ∨ p = (0, m + 1, 0))}) :
    recordSpatialComplCoord ξ θ Δ m ω q = driverCoord ξ θ Δ q.1 ω := by
  unfold recordSpatialComplCoord; rfl

/-- `recordSpatialCoord ξ θ Δ m` and `recordSpatialComplCoord ξ θ Δ m` are independent under
`IsIndepForestFire P ξ θ Δ`. -/
theorem indepFun_recordSpatialCoord_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ) (m : ℕ) :
    IndepFun (recordSpatialCoord ξ θ Δ m) (recordSpatialComplCoord ξ θ Δ m) P := by
  unfold recordSpatialCoord recordSpatialComplCoord
  exact indepFun_driverCoord_set h {p | p.2.1 ≤ m ∨ p = (0, m + 1, 0)}
    {p | ¬ (p.2.1 ≤ m ∨ p = (0, m + 1, 0))} disjoint_compl_right

private lemma indepFun_of_comap_le {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    [mγ : MeasurableSpace γ] [mδ : MeasurableSpace δ]
    {P : Measure Ω} {U : Ω → α} {V : Ω → β} {Z : Ω → γ} {W : Ω → δ}
    (hUV : IndepFun U V P) (hZ : Measurable[mα.comap U] Z) (hW : Measurable[mβ.comap V] W) :
    IndepFun Z W P := by
  rw [IndepFun_iff] at hUV ⊢
  intro t₁ t₂ ⟨s₁, hs₁, ht₁⟩ ⟨s₂, hs₂, ht₂⟩
  rw [← ht₁, ← ht₂]
  exact hUV (Z ⁻¹' s₁) (W ⁻¹' s₂) (hZ hs₁) (hW hs₂)

/-- Any `siteSigma ξ θ Δ x`-measurable random element `Z` is independent of any random element
`W` measurable with respect to `siteTailCoord ξ θ Δ x`. -/
theorem indepFun_of_measurable_siteSigma {Ω γ δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [MeasurableSpace δ] {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (h : IsIndepForestFire P ξ θ Δ) {x : ℕ} {Z : Ω → γ} {W : Ω → δ}
    (hZ : Measurable[siteSigma ξ θ Δ x] Z)
    (hW : Measurable[MeasurableSpace.comap (siteTailCoord ξ θ Δ x) inferInstance] W) :
    IndepFun Z W P := by
  rw [siteSigma] at hZ
  exact indepFun_of_comap_le (indepFun_prefixCoord_siteTailCoord h x) hZ hW

/-- Any `recordSpatialSigma ξ θ Δ m`-measurable random element `Z` is independent of any random
element `W` measurable with respect to `recordSpatialComplCoord ξ θ Δ m`. -/
theorem indepFun_of_measurable_recordSpatialSigma {Ω γ δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [MeasurableSpace δ] {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (h : IsIndepForestFire P ξ θ Δ) {m : ℕ} {Z : Ω → γ} {W : Ω → δ}
    (hZ : Measurable[recordSpatialSigma ξ θ Δ m] Z)
    (hW : Measurable[MeasurableSpace.comap (recordSpatialComplCoord ξ θ Δ m) inferInstance] W) :
    IndepFun Z W P := by
  rw [recordSpatialSigma] at hZ
  exact indepFun_of_comap_le (indepFun_recordSpatialCoord_compl h m) hZ hW

/-- For any `recordSpatialSigma ξ θ Δ m`-measurable `Z`, the tail initial regrowth sequence
`(ξ · (m + 2 + k) 0)_{k : ℕ}` is independent of `Z`. -/
theorem indepFun_xi_from_succ_of_measurable_recordSpatialSigma {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (h : IsIndepForestFire P ξ θ Δ) {m : ℕ} {Z : Ω → γ}
    (hZ : Measurable[recordSpatialSigma ξ θ Δ m] Z) :
    IndepFun (fun ω k ↦ ξ ω (m + 2 + k) 0) Z P := by
  have hmem : ∀ k : ℕ, ¬ (((0 : Fin 3), m + 2 + k, 0).2.1 ≤ m ∨
      ((0 : Fin 3), m + 2 + k, 0) = (0, m + 1, 0)) := by
    intro k; simp; omega
  have hW : Measurable[MeasurableSpace.comap (recordSpatialComplCoord ξ θ Δ m) inferInstance]
      (fun ω k ↦ ξ ω (m + 2 + k) 0) := by
    have heq : (fun ω k ↦ ξ ω (m + 2 + k) 0) =
        (fun (u : {p : Fin 3 × ℕ × ℕ // ¬ (p.2.1 ≤ m ∨ p = (0, m + 1, 0))} → ℝ) (k : ℕ) ↦
          u ⟨(0, m + 2 + k, 0), hmem k⟩) ∘ recordSpatialComplCoord ξ θ Δ m := by
      ext ω k; simp
    rw [heq]
    exact (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _).comp (comap_measurable _)
  exact (indepFun_of_measurable_recordSpatialSigma h hZ hW).symm

/-- For any `recordSpatialSigma ξ θ Δ m`-measurable `Z`, the delay sequence
`(Δ · (m + 1 + k) 0)_{k : ℕ}` is independent of `Z`. -/
theorem indepFun_delta_from_succ_of_measurable_recordSpatialSigma {Ω γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace γ] {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (h : IsIndepForestFire P ξ θ Δ) {m : ℕ} {Z : Ω → γ}
    (hZ : Measurable[recordSpatialSigma ξ θ Δ m] Z) :
    IndepFun (fun ω k ↦ Δ ω (m + 1 + k) 0) Z P := by
  have hmem : ∀ k : ℕ, ¬ (((2 : Fin 3), m + 1 + k, 0).2.1 ≤ m ∨
      ((2 : Fin 3), m + 1 + k, 0) = (0, m + 1, 0)) := by
    intro k; simp; omega
  have hW : Measurable[MeasurableSpace.comap (recordSpatialComplCoord ξ θ Δ m) inferInstance]
      (fun ω k ↦ Δ ω (m + 1 + k) 0) := by
    have heq : (fun ω k ↦ Δ ω (m + 1 + k) 0) =
        (fun (u : {p : Fin 3 × ℕ × ℕ // ¬ (p.2.1 ≤ m ∨ p = (0, m + 1, 0))} → ℝ) (k : ℕ) ↦
          u ⟨(2, m + 1 + k, 0), hmem k⟩) ∘ recordSpatialComplCoord ξ θ Δ m := by
      ext ω k; simp
    rw [heq]
    exact (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _).comp (comap_measurable _)
  exact (indepFun_of_measurable_recordSpatialSigma h hZ hW).symm

/-- For any `recordSpatialSigma ξ θ Δ m`-measurable `Z`, the burning-duration sequence
`(θ · (m + 1 + k) 0)_{k : ℕ}` is independent of `Z`. -/
theorem indepFun_theta_from_succ_of_measurable_recordSpatialSigma {Ω γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace γ] {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (h : IsIndepForestFire P ξ θ Δ) {m : ℕ} {Z : Ω → γ}
    (hZ : Measurable[recordSpatialSigma ξ θ Δ m] Z) :
    IndepFun (fun ω k ↦ θ ω (m + 1 + k) 0) Z P := by
  have hmem : ∀ k : ℕ, ¬ (((1 : Fin 3), m + 1 + k, 0).2.1 ≤ m ∨
      ((1 : Fin 3), m + 1 + k, 0) = (0, m + 1, 0)) := by
    intro k; simp; omega
  have hW : Measurable[MeasurableSpace.comap (recordSpatialComplCoord ξ θ Δ m) inferInstance]
      (fun ω k ↦ θ ω (m + 1 + k) 0) := by
    have heq : (fun ω k ↦ θ ω (m + 1 + k) 0) =
        (fun (u : {p : Fin 3 × ℕ × ℕ // ¬ (p.2.1 ≤ m ∨ p = (0, m + 1, 0))} → ℝ) (k : ℕ) ↦
          u ⟨(1, m + 1 + k, 0), hmem k⟩) ∘ recordSpatialComplCoord ξ θ Δ m := by
      ext ω k; simp
    rw [heq]
    exact (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _).comp (comap_measurable _)
  exact (indepFun_of_measurable_recordSpatialSigma h hZ hW).symm

/-- Joint independence for Theorem `t:infirexists`: for any `recordSpatialSigma ξ θ Δ m`-measurable
`Z : Ω → γ`, the initial regrowth sequence `(ξ · (m + 2 + k) 0)_{k : ℕ}` is independent of the
pair `(Z, (Δ · (m + 1 + k) 0)_{k : ℕ})`. -/
theorem indepFun_xi_and_delta_of_measurable_recordSpatialSigma {Ω γ : Type*} [MeasurableSpace Ω]
    [mγ : MeasurableSpace γ] {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (h : IsIndepForestFire P ξ θ Δ) {m : ℕ} {Z : Ω → γ}
    (hZ : Measurable[recordSpatialSigma ξ θ Δ m] Z) :
    IndepFun (fun ω k ↦ ξ ω (m + 2 + k) 0) (fun ω ↦ (Z ω, fun k ↦ Δ ω (m + 1 + k) 0)) P := by
  let S : Set (Fin 3 × ℕ × ℕ) := {p | ∃ k : ℕ, p = (0, m + 2 + k, 0)}
  let T : Set (Fin 3 × ℕ × ℕ) :=
    {p | (p.2.1 ≤ m ∨ p = (0, m + 1, 0)) ∨ ∃ k : ℕ, p = (2, m + 1 + k, 0)}
  have hST : Disjoint S T := by
    refine Set.disjoint_left.mpr ?_
    rintro p ⟨k, rfl⟩ (hrec | ⟨j, hj⟩)
    · rcases hrec with hle | heq
      · simp at hle; omega
      · simp at heq; omega
    · simp at hj
  have h_ind := indepFun_driverCoord_set h S T hST
  have hU : Measurable[MeasurableSpace.comap
      (fun ω (p : S) ↦ driverCoord ξ θ Δ p.1 ω) inferInstance]
      (fun ω k ↦ ξ ω (m + 2 + k) 0) := by
    have heq : (fun ω k ↦ ξ ω (m + 2 + k) 0) =
        (fun (u : S → ℝ) (k : ℕ) ↦ u (⟨(0, m + 2 + k, 0), ⟨k, rfl⟩⟩ : S)) ∘
          (fun ω (p : S) ↦ driverCoord ξ θ Δ p.1 ω) := by
      ext ω k; simp
    rw [heq]
    exact (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _).comp (comap_measurable _)
  have hle_rec : recordSpatialSigma ξ θ Δ m ≤
      MeasurableSpace.comap (fun ω (q : T) ↦ driverCoord ξ θ Δ q.1 ω) inferInstance := by
    let proj : (T → ℝ) → ({p : Fin 3 × ℕ × ℕ // p.2.1 ≤ m ∨ p = (0, m + 1, 0)} → ℝ) :=
      fun u q ↦ u (⟨q.1, Or.inl q.2⟩ : T)
    have hproj : Measurable proj := measurable_pi_iff.mpr fun q ↦
      measurable_pi_apply (⟨q.1, Or.inl q.2⟩ : T)
    have hcomp : recordSpatialCoord ξ θ Δ m =
        proj ∘ (fun ω (q : T) ↦ driverCoord ξ θ Δ q.1 ω) := by
      unfold recordSpatialCoord; rfl
    rw [recordSpatialSigma, hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hproj.comap_le
  have hZ_T : Measurable[MeasurableSpace.comap
      (fun ω (q : T) ↦ driverCoord ξ θ Δ q.1 ω) inferInstance] Z :=
    hZ.mono hle_rec le_rfl
  have hΔ_T : Measurable[MeasurableSpace.comap
      (fun ω (q : T) ↦ driverCoord ξ θ Δ q.1 ω) inferInstance]
      (fun ω k ↦ Δ ω (m + 1 + k) 0) := by
    have heq : (fun ω k ↦ Δ ω (m + 1 + k) 0) =
        (fun (u : T → ℝ) (k : ℕ) ↦ u (⟨(2, m + 1 + k, 0), Or.inr ⟨k, rfl⟩⟩ : T)) ∘
          (fun ω (q : T) ↦ driverCoord ξ θ Δ q.1 ω) := by
      ext ω k; simp
    rw [heq]
    exact (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _).comp (comap_measurable _)
  exact indepFun_of_comap_le h_ind hU (hZ_T.prodMk hΔ_T)

end SpatialFiltrations

end Papers.arxiv_2411_13419
