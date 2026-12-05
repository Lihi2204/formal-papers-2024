module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schreier-Aigner, "Growth diagram
   proofs for the Littlewood identities", arXiv:2404.04014, https://arxiv.org/abs/2404.04014,
   DOI: https://doi.org/10.5070/c66165695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPowerSeries.Module
public import Mathlib.Order.Grade
public import Mathlib.Order.Filter.TendstoCofinite
public import Mathlib.RingTheory.MvPowerSeries.Equiv

/-!
# Ranked-Poset Weights, Basis Pairing, Locally Finite Sums, and Variable Renaming

Foundational ranked-poset module infrastructure for Florian Schreier-Aigner, *Growth diagram proofs
for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Section 4, `\label{sec:vier}`), under
standard Lean axioms.

## Main declarations

- Ranked and dual transition weights: `IsRankedWeight`, `IsDualRankedWeight`,
  `isRankedWeight_grade_iff`, `isDualRankedWeight_grade_iff`, `IsRankedWeight.of_finite`,
  `IsDualRankedWeight.of_finite`.
- Poset basis and coordinate pairing: `posetBasis`, `posetCoeffLinear`, `posetInner`,
  `coeff_posetInner`, `posetInner_posetBasis`, `posetInner_seriesSMul`, `ext_posetInner`.
- Coefficientwise locally finite formal sums: `IsCoeffLocallyFinite`, `seriesFinsum`,
  `mul_seriesFinsum`, `isCoeffLocallyFinite_mul_posetInner`, `liftSeriesLinear_eq_seriesFinsum`,
  `isCoeffLocallyFinite_smul_posetInner`, `liftLinear_eq_seriesFinsum`.
- Variable renaming and `liftSeriesLinear` API: `seriesSMul_comp_liftSeriesLinear`,
  `renameModuleSeries`, `moduleCoeff_renameModuleSeries`, `liftLinear_renameModuleSeries`,
  `posetInner_renameModuleSeries`, `renameModuleSeries_posetBasis`,
  `renameModuleSeries_seriesSMul`, `renameModuleSeries_liftSeriesLinear`,
  `liftSeriesLinear_posetBasis_ext`.
-/

public section

namespace Papers.arxiv_2404_04014

/-! ### Ranked transition weights and `[GradeOrder ℕ P]` bridge -/

/-- Transition weight `ψ : P → P → K` (`ψ ν lam = ψ_{ν/λ}`) compatible with `rk : P → ℕ`:
nonzero weights satisfy `lam ≤ ν` and `rk lam ≤ rk ν`, with finite fiber at each rank jump. -/
def IsRankedWeight {P K : Type*} [PartialOrder P] [CommRing K] (rk : P → ℕ) (ψ : P → P → K) :
    Prop :=
  (∀ ν lam, ψ ν lam ≠ 0 → lam ≤ ν ∧ rk lam ≤ rk ν) ∧
    ∀ lam k, {ν : P | ψ ν lam ≠ 0 ∧ rk ν - rk lam = k}.Finite

theorem isRankedWeight_def {P K : Type*} [PartialOrder P] [CommRing K] (rk : P → ℕ)
    (ψ : P → P → K) : IsRankedWeight rk ψ = ((∀ ν lam, ψ ν lam ≠ 0 → lam ≤ ν ∧ rk lam ≤ rk ν) ∧
      ∀ lam k, {ν : P | ψ ν lam ≠ 0 ∧ rk ν - rk lam = k}.Finite) := by rfl

@[simp, grind =] theorem isRankedWeight_iff {P K : Type*} [PartialOrder P] [CommRing K]
    {rk : P → ℕ} {ψ : P → P → K} : IsRankedWeight rk ψ ↔
      (∀ ν lam, ψ ν lam ≠ 0 → lam ≤ ν ∧ rk lam ≤ rk ν) ∧
        ∀ lam k, {ν : P | ψ ν lam ≠ 0 ∧ rk ν - rk lam = k}.Finite := by rfl

/-- Dual transition weight `ψPerp : P → P → K` (`ψPerp lam μ = ψ^⊥_{λ/μ}`) compatible with
`rk : P → ℕ`: nonzero weights satisfy `μ ≤ lam` and `rk μ ≤ rk lam`, with finite rank-drop
fibers. -/
def IsDualRankedWeight {P K : Type*} [PartialOrder P] [CommRing K] (rk : P → ℕ)
    (ψPerp : P → P → K) : Prop :=
  (∀ lam μ, ψPerp lam μ ≠ 0 → μ ≤ lam ∧ rk μ ≤ rk lam) ∧
    ∀ lam k, {μ : P | ψPerp lam μ ≠ 0 ∧ rk lam - rk μ = k}.Finite

theorem isDualRankedWeight_def {P K : Type*} [PartialOrder P] [CommRing K] (rk : P → ℕ)
    (ψPerp : P → P → K) :
    IsDualRankedWeight rk ψPerp = ((∀ lam μ, ψPerp lam μ ≠ 0 → μ ≤ lam ∧ rk μ ≤ rk lam) ∧
      ∀ lam k, {μ : P | ψPerp lam μ ≠ 0 ∧ rk lam - rk μ = k}.Finite) := by rfl

@[simp, grind =] theorem isDualRankedWeight_iff {P K : Type*} [PartialOrder P] [CommRing K]
    {rk : P → ℕ} {ψPerp : P → P → K} : IsDualRankedWeight rk ψPerp ↔
      (∀ lam μ, ψPerp lam μ ≠ 0 → μ ≤ lam ∧ rk μ ≤ rk lam) ∧
        ∀ lam k, {μ : P | ψPerp lam μ ≠ 0 ∧ rk lam - rk μ = k}.Finite := by rfl

/-- On an `ℕ`-graded poset `[GradeOrder ℕ P]`, rank monotonicity follows from `grade_mono`. -/
theorem isRankedWeight_grade_iff {P K : Type*} [PartialOrder P] [GradeOrder ℕ P] [CommRing K]
    {ψ : P → P → K} : IsRankedWeight (grade ℕ : P → ℕ) ψ ↔ (∀ ν lam, ψ ν lam ≠ 0 → lam ≤ ν) ∧
      ∀ lam k, {ν : P | ψ ν lam ≠ 0 ∧ grade ℕ ν - grade ℕ lam = k}.Finite :=
  and_congr_left fun _ ↦
    ⟨fun h ν lam hne ↦ (h ν lam hne).1, fun h ν lam hne ↦ ⟨h ν lam hne, grade_mono (h ν lam hne)⟩⟩

/-- Dual version of `isRankedWeight_grade_iff` for `[GradeOrder ℕ P]`. -/
theorem isDualRankedWeight_grade_iff {P K : Type*} [PartialOrder P] [GradeOrder ℕ P] [CommRing K]
    {ψPerp : P → P → K} :
    IsDualRankedWeight (grade ℕ : P → ℕ) ψPerp ↔ (∀ lam μ, ψPerp lam μ ≠ 0 → μ ≤ lam) ∧
      ∀ lam k, {μ : P | ψPerp lam μ ≠ 0 ∧ grade ℕ lam - grade ℕ μ = k}.Finite :=
  and_congr_left fun _ ↦ ⟨fun h lam μ hne ↦ (h lam μ hne).1,
    fun h lam μ hne ↦ ⟨h lam μ hne, grade_mono (h lam μ hne)⟩⟩

/-- On a finite poset, any order- and rank-monotone transition weight is ranked. -/
theorem IsRankedWeight.of_finite {P K : Type*} [PartialOrder P] [Finite P] [CommRing K]
    {rk : P → ℕ} {ψ : P → P → K} (h : ∀ ν lam, ψ ν lam ≠ 0 → lam ≤ ν ∧ rk lam ≤ rk ν) :
    IsRankedWeight rk ψ := ⟨h, fun _ _ ↦ Set.toFinite _⟩

/-- On a finite poset, any order- and rank-monotone dual transition weight is dual ranked. -/
theorem IsDualRankedWeight.of_finite {P K : Type*} [PartialOrder P] [Finite P] [CommRing K]
    {rk : P → ℕ} {ψPerp : P → P → K} (h : ∀ lam μ, ψPerp lam μ ≠ 0 → μ ≤ lam ∧ rk μ ≤ rk lam) :
    IsDualRankedWeight rk ψPerp := ⟨h, fun _ _ ↦ Set.toFinite _⟩

/-! ### Poset basis, inner pairing, and locally finite formal sums -/

/-- Basis embedding sending `lam : P` to `[lam] ∈ MvPowerSeries σ (P →₀ K)` in degree `0`. -/
noncomputable def posetBasis {P K σ : Type*} [CommRing K] (lam : P) :
    MvPowerSeries σ (P →₀ K) := MvPowerSeries.moduleSingle K 0 (Finsupp.single lam 1)

theorem posetBasis_def {P K σ : Type*} [CommRing K] (lam : P) :
    posetBasis (K := K) (σ := σ) lam =
      MvPowerSeries.moduleSingle K 0 (Finsupp.single lam 1) := by rfl

/-- Coordinate functional `⟨·, rho⟩ : (P →₀ K) →ₗ[K] K`. -/
noncomputable def posetCoeffLinear {P K : Type*} [CommRing K] (rho : P) : (P →₀ K) →ₗ[K] K :=
  Finsupp.lapply (R := K) rho

@[simp, grind =] theorem posetCoeffLinear_apply {P K : Type*} [CommRing K] (rho : P)
    (v : P →₀ K) : posetCoeffLinear (K := K) rho v = v rho := by rfl

/-- Series-lifted coordinate pairing `⟨F, rho⟩ ∈ MvPowerSeries σ K`. -/
noncomputable def posetInner {P K σ : Type*} [CommRing K] (F : MvPowerSeries σ (P →₀ K))
    (rho : P) : MvPowerSeries σ K := MvPowerSeries.liftLinear (Finsupp.lapply (R := K) rho) F

theorem posetInner_def {P K σ : Type*} [CommRing K] (F : MvPowerSeries σ (P →₀ K)) (rho : P) :
    posetInner F rho = MvPowerSeries.liftLinear (Finsupp.lapply (R := K) rho) F := by rfl

@[simp, grind =] theorem coeff_posetInner {P K σ : Type*} [CommRing K] (e : σ →₀ ℕ)
    (F : MvPowerSeries σ (P →₀ K)) (rho : P) :
    MvPowerSeries.coeff e (posetInner F rho) = (MvPowerSeries.moduleCoeff K e F) rho := by rfl

@[simp] theorem posetInner_zero {P K σ : Type*} [CommRing K] (rho : P) :
    posetInner (0 : MvPowerSeries σ (P →₀ K)) rho = 0 := by simp only [posetInner_def, map_zero]

@[simp] theorem posetInner_add {P K σ : Type*} [CommRing K]
    (F G : MvPowerSeries σ (P →₀ K)) (rho : P) :
    posetInner (F + G) rho = posetInner F rho + posetInner G rho := by
  simp only [posetInner_def, map_add]

@[simp] theorem posetInner_smul {P K σ : Type*} [CommRing K]
    (c : K) (F : MvPowerSeries σ (P →₀ K)) (rho : P) :
    posetInner (c • F) rho = c • posetInner F rho := by simp only [posetInner_def, map_smul]

@[simp, grind =] theorem posetInner_posetBasis {P K σ : Type*} [CommRing K] [DecidableEq P]
    (lam rho : P) : posetInner (posetBasis (K := K) (σ := σ) lam) rho =
      MvPowerSeries.C (if lam = rho then (1 : K) else 0) := by
  classical
  ext e; rw [coeff_posetInner, posetBasis_def, MvPowerSeries.moduleCoeff_moduleSingle,
    MvPowerSeries.coeff_C]; split_ifs <;> simp_all

@[simp, grind =] theorem posetInner_seriesSMul {P K σ : Type*} [CommRing K]
    (f : MvPowerSeries σ K) (F : MvPowerSeries σ (P →₀ K)) (rho : P) :
    posetInner (MvPowerSeries.seriesSMul f F) rho = f * posetInner F rho := by
  simp only [posetInner_def, MvPowerSeries.liftLinear_seriesSMul,
    MvPowerSeries.seriesSMul_eq_mul_self]

/-- Two formal series in `MvPowerSeries σ (P →₀ K)` coincide if all `posetInner` pairings agree. -/
theorem ext_posetInner {P K σ : Type*} [CommRing K] {F G : MvPowerSeries σ (P →₀ K)}
    (h : ∀ rho : P, posetInner F rho = posetInner G rho) : F = G :=
  MvPowerSeries.ext_moduleCoeff K fun e ↦ Finsupp.ext fun rho ↦ by
    simpa only [coeff_posetInner] using congrArg (MvPowerSeries.coeff e) (h rho)

/-- Extensionality characterization of equality in `MvPowerSeries σ (P →₀ K)` via `posetInner`. -/
theorem ext_posetInner_iff {P K σ : Type*} [CommRing K] {F G : MvPowerSeries σ (P →₀ K)} :
    F = G ↔ ∀ rho : P, posetInner F rho = posetInner G rho :=
  ⟨fun h _ ↦ h ▸ rfl, ext_posetInner⟩

/-- A family of multivariate power series is coefficientwise locally finite if only finitely many
terms have nonzero `e`-th coefficient at each multi-index `e`. -/
def IsCoeffLocallyFinite {ι σ K : Type*} [CommRing K] (F : ι → MvPowerSeries σ K) : Prop :=
  ∀ e : σ →₀ ℕ, {i : ι | MvPowerSeries.coeff e (F i) ≠ 0}.Finite

@[simp, grind =] theorem isCoeffLocallyFinite_iff {ι σ K : Type*} [CommRing K]
    {F : ι → MvPowerSeries σ K} : IsCoeffLocallyFinite F ↔
      ∀ e : σ →₀ ℕ, {i : ι | MvPowerSeries.coeff e (F i) ≠ 0}.Finite := by rfl

/-- Coefficientwise finite formal sum `∑_i F_i` of a family of multivariate power series. -/
noncomputable def seriesFinsum {ι σ K : Type*} [CommRing K] (F : ι → MvPowerSeries σ K) :
    MvPowerSeries σ K := fun e ↦ ∑ᶠ i : ι, MvPowerSeries.coeff e (F i)

theorem seriesFinsum_def {ι σ K : Type*} [CommRing K] (F : ι → MvPowerSeries σ K) :
    seriesFinsum F = ((fun e ↦ ∑ᶠ i : ι, MvPowerSeries.coeff e (F i)) : MvPowerSeries σ K) :=
  by rfl

@[simp, grind =] theorem coeff_seriesFinsum {ι σ K : Type*} [CommRing K] (e : σ →₀ ℕ)
    (F : ι → MvPowerSeries σ K) :
    MvPowerSeries.coeff e (seriesFinsum F) = ∑ᶠ i : ι, MvPowerSeries.coeff e (F i) := by rfl

/-- Left multiplication by a multivariate power series preserves `IsCoeffLocallyFinite`. -/
theorem IsCoeffLocallyFinite.mul_left {ι σ K : Type*} [CommRing K] {F : ι → MvPowerSeries σ K}
    (hF : IsCoeffLocallyFinite F) (a : MvPowerSeries σ K) :
    IsCoeffLocallyFinite (fun i ↦ a * F i) := fun e ↦ by
  classical
  refine ((Finset.antidiagonal e).biUnion fun p ↦ (hF p.2).toFinset).finite_toSet.subset
    fun i hi ↦ ?_
  rw [Set.mem_ofPred_eq, MvPowerSeries.coeff_mul] at hi
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact Finset.mem_coe.mpr <| Finset.mem_biUnion.mpr
    ⟨p, hp, (hF p.2).mem_toFinset.mpr fun hz ↦ hne (by simp [hz])⟩

/-- Left multiplication distributes over a coefficientwise locally finite `seriesFinsum`. -/
theorem mul_seriesFinsum {ι σ K : Type*} [CommRing K] {F : ι → MvPowerSeries σ K}
    (hF : IsCoeffLocallyFinite F) (a : MvPowerSeries σ K) :
    a * seriesFinsum F = seriesFinsum (fun i ↦ a * F i) := by
  classical
  ext e
  let S : Finset ι := (Finset.antidiagonal e).biUnion fun p ↦ (hF p.2).toFinset
  have h1 : ∀ p ∈ Finset.antidiagonal e,
      (Function.support fun i ↦ MvPowerSeries.coeff p.2 (F i)) ⊆ ↑S := fun p hp _ hi ↦
    Finset.mem_coe.mpr <| Finset.mem_biUnion.mpr ⟨p, hp, (hF p.2).mem_toFinset.mpr hi⟩
  have h2 : (Function.support fun i ↦ MvPowerSeries.coeff e (a * F i)) ⊆ ↑S := fun _ hi ↦ by
    rw [Function.mem_support, MvPowerSeries.coeff_mul] at hi
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact h1 p hp fun hz ↦ hne (by simp [hz])
  rw [MvPowerSeries.coeff_mul, coeff_seriesFinsum, finsum_eq_sum_of_support_subset _ h2]
  simp_rw [coeff_seriesFinsum, MvPowerSeries.coeff_mul]
  rw [Finset.sum_congr rfl fun p hp ↦
    congrArg _ (finsum_eq_sum_of_support_subset _ (h1 p hp))]
  simp_rw [Finset.mul_sum]; exact Finset.sum_comm

/-- For any family `Φ : P → MvPowerSeries σ K` and series `H : MvPowerSeries σ (P →₀ K)`, the
product family `ν ↦ Φ ν * posetInner H ν` is coefficientwise locally finite. -/
theorem isCoeffLocallyFinite_mul_posetInner {P K σ : Type*} [CommRing K]
    (Φ : P → MvPowerSeries σ K) (H : MvPowerSeries σ (P →₀ K)) :
    IsCoeffLocallyFinite (fun ν : P ↦ Φ ν * posetInner H ν) := fun e ↦ by
  classical
  refine ((Finset.antidiagonal e).biUnion fun p ↦
    (MvPowerSeries.moduleCoeff K p.2 H).support).finite_toSet.subset fun ν hν ↦ ?_
  rw [Set.mem_ofPred_eq, MvPowerSeries.coeff_mul] at hν
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
  exact Finset.mem_coe.mpr <| Finset.mem_biUnion.mpr
    ⟨p, hp, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)⟩

/-- Expansion of `MvPowerSeries.liftSeriesLinear T H` as a locally finite formal sum over `P`. -/
theorem liftSeriesLinear_eq_seriesFinsum {P K σ : Type*} [CommRing K]
    (T : (P →₀ K) →ₗ[K] MvPowerSeries σ K) (H : MvPowerSeries σ (P →₀ K)) :
    MvPowerSeries.liftSeriesLinear T H =
      seriesFinsum (fun ν : P ↦ T (Finsupp.single ν 1) * posetInner H ν) := by
  classical
  ext e
  let S : Finset P := (Finset.antidiagonal e).biUnion fun p ↦
    (MvPowerSeries.moduleCoeff K p.1 H).support
  have hsub : (Function.support fun ν : P ↦
      MvPowerSeries.coeff e (T (Finsupp.single ν 1) * posetInner H ν)) ⊆ ↑S := fun ν hν ↦ by
    rw [Function.mem_support, MvPowerSeries.coeff_mul] at hν
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
    exact Finset.mem_coe.mpr <| Finset.mem_biUnion.mpr ⟨(p.2, p.1),
      Finset.mem_antidiagonal.mpr ((add_comm p.2 p.1).trans (Finset.mem_antidiagonal.mp hp)),
      Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)⟩
  rw [← MvPowerSeries.moduleCoeff_eq_coeff (R := K), MvPowerSeries.moduleCoeff_liftSeriesLinear,
    coeff_seriesFinsum, finsum_eq_sum_of_support_subset _ hsub]
  simp_rw [MvPowerSeries.coeff_mul]; rw [Finset.sum_comm]
  refine Finset.sum_equiv (Equiv.prodComm _ _)
    (fun _ ↦ by simp [Finset.mem_antidiagonal, add_comm]) fun p hp ↦ ?_
  let v : P →₀ K := MvPowerSeries.moduleCoeff K p.1 H
  have hvS : v.support ⊆ S := fun ν hν ↦ Finset.mem_biUnion.mpr ⟨p, hp, hν⟩
  dsimp only [Equiv.prodComm_apply]
  change MvPowerSeries.moduleCoeff K p.2 (T v) =
    ∑ ν ∈ S, MvPowerSeries.coeff p.2 (T (Finsupp.single ν 1)) * v ν
  rw [← Finset.sum_subset hvS fun ν _ hnot ↦ by rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]]
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [show Finsupp.single ν (v ν) = v ν • Finsupp.single ν (1 : K) by simp, map_smul, map_smul,
    MvPowerSeries.moduleCoeff_eq_coeff, smul_eq_mul, mul_comm]

/-- Scalar-lifted family `ν ↦ φ (Finsupp.single ν 1) • posetInner H ν` is locally finite. -/
theorem isCoeffLocallyFinite_smul_posetInner {P K σ : Type*} [CommRing K]
    (φ : (P →₀ K) →ₗ[K] K) (H : MvPowerSeries σ (P →₀ K)) :
    IsCoeffLocallyFinite (fun ν : P ↦ φ (Finsupp.single ν 1) • posetInner H ν) := fun e ↦
  (MvPowerSeries.moduleCoeff K e H).support.finite_toSet.subset fun _ hν ↦ by
    rw [Set.mem_ofPred_eq, MvPowerSeries.coeff_smul, coeff_posetInner] at hν
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hν)

/-- Expansion of `MvPowerSeries.liftLinear φ H` as a locally finite formal sum over `P`. -/
theorem liftLinear_eq_seriesFinsum {P K σ : Type*} [CommRing K] (φ : (P →₀ K) →ₗ[K] K)
    (H : MvPowerSeries σ (P →₀ K)) : MvPowerSeries.liftLinear φ H =
      seriesFinsum (fun ν : P ↦ φ (Finsupp.single ν 1) • posetInner H ν) := by
  rw [← MvPowerSeries.liftSeriesLinear_eq_liftLinear, liftSeriesLinear_eq_seriesFinsum]
  refine congrArg seriesFinsum (funext fun ν ↦ ?_)
  rw [LinearMap.comp_apply, MvPowerSeries.toMvPowerSeriesConst_def,
    MvPowerSeries.moduleSingle_eq_monomial, MvPowerSeries.monomial_zero_eq_C_apply,
    ← MvPowerSeries.seriesSMul_eq_mul_self, MvPowerSeries.seriesSMul_C]

/-! ### Variable renaming and `liftSeriesLinear` API -/

/-- `MvPowerSeries.seriesSMul a` commutes past `MvPowerSeries.liftSeriesLinear T`. -/
theorem seriesSMul_comp_liftSeriesLinear {K σ M N : Type*} [CommRing K]
    [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K N]
    (a : MvPowerSeries σ K) (T : M →ₗ[K] MvPowerSeries σ N) :
    (MvPowerSeries.seriesSMul a).comp (MvPowerSeries.liftSeriesLinear T) =
      MvPowerSeries.liftSeriesLinear ((MvPowerSeries.seriesSMul a).comp T) := by
  classical
  have ha : MvPowerSeries.seriesSMul (σ := σ) (M := N) a = MvPowerSeries.liftSeriesLinear
      ((MvPowerSeries.seriesSMul a).comp (MvPowerSeries.moduleSingle K 0)) := by
    refine LinearMap.ext fun G ↦ MvPowerSeries.ext_moduleCoeff K fun e ↦ ?_
    rw [MvPowerSeries.moduleCoeff_seriesSMul, MvPowerSeries.moduleCoeff_liftSeriesLinear]
    refine (Finset.sum_equiv (Equiv.prodComm _ _)
      (fun _ ↦ by simp [Finset.mem_antidiagonal, add_comm]) fun p _ ↦ ?_).symm
    simp only [LinearMap.comp_apply, Equiv.prodComm_apply, MvPowerSeries.seriesSMul_moduleSingle,
      zero_le, ite_true, tsub_zero]; rfl
  rw [ha, MvPowerSeries.liftSeriesLinear_comp, ← ha]

/-- Variable renaming `MvPowerSeries τ M →ₗ[K] MvPowerSeries σ M` along `g : τ → σ` satisfying
`[Filter.TendstoCofinite g]`. -/
noncomputable def renameModuleSeries {K τ σ M : Type*} [CommRing K]
    [AddCommMonoid M] [Module K M] (g : τ → σ) [Filter.TendstoCofinite g] :
    MvPowerSeries τ M →ₗ[K] MvPowerSeries σ M := by
  classical
  exact
    { toFun := fun F d ↦
        (Filter.TendstoCofinite.finite_preimage_singleton (Finsupp.mapDomain g) d).toFinset.sum
          fun e ↦ MvPowerSeries.moduleCoeff K e F
      map_add' := fun _ _ ↦ funext fun _ ↦ Finset.sum_add_distrib
      map_smul' := fun c F ↦ funext fun d ↦ by
        change (∑ e ∈ _, c • MvPowerSeries.moduleCoeff K e F) = c • ∑ e ∈ _, _
        exact Finset.smul_sum.symm }

/-- Explicit coefficient formula for `renameModuleSeries g F` as a finite preimage sum. -/
theorem moduleCoeff_renameModuleSeries {K τ σ M : Type*} [CommRing K]
    [AddCommMonoid M] [Module K M] (g : τ → σ) [Filter.TendstoCofinite g]
    (F : MvPowerSeries τ M) (d : σ →₀ ℕ) :
    MvPowerSeries.moduleCoeff K d (renameModuleSeries (K := K) g F) =
      (Filter.TendstoCofinite.finite_preimage_singleton (Finsupp.mapDomain g) d).toFinset.sum
        fun e ↦ MvPowerSeries.moduleCoeff K e F := by
  classical
  change (Filter.TendstoCofinite.finite_preimage_singleton
    (Finsupp.mapDomain g) d).toFinset.sum _ = _
  exact Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun _ _ ↦ rfl

/-- `MvPowerSeries.liftLinear φ` intertwines `renameModuleSeries g` with `MvPowerSeries.rename g`.
-/
theorem liftLinear_renameModuleSeries {K τ σ M : Type*} [CommRing K]
    [AddCommMonoid M] [Module K M] (φ : M →ₗ[K] K) (g : τ → σ) [Filter.TendstoCofinite g]
    (F : MvPowerSeries τ M) :
    MvPowerSeries.liftLinear φ (renameModuleSeries (K := K) g F) =
      MvPowerSeries.rename g (MvPowerSeries.liftLinear φ F) := by
  classical
  ext d; rw [← MvPowerSeries.moduleCoeff_eq_coeff (R := K), MvPowerSeries.moduleCoeff_liftLinear,
    moduleCoeff_renameModuleSeries, map_sum, MvPowerSeries.coeff_rename]; rfl

/-- Coordinate pairing `posetInner` intertwines `renameModuleSeries g` with
`MvPowerSeries.rename g`. -/
theorem posetInner_renameModuleSeries {P K τ σ : Type*} [CommRing K]
    (g : τ → σ) [Filter.TendstoCofinite g] (F : MvPowerSeries τ (P →₀ K)) (rho : P) :
    posetInner (renameModuleSeries (K := K) g F) rho =
      MvPowerSeries.rename g (posetInner F rho) :=
  liftLinear_renameModuleSeries (Finsupp.lapply (R := K) rho) g F

/-- `renameModuleSeries g` fixes the degree-`0` basis element `posetBasis lam`. -/
theorem renameModuleSeries_posetBasis {P K τ σ : Type*} [CommRing K]
    (g : τ → σ) [Filter.TendstoCofinite g] (lam : P) :
    renameModuleSeries (K := K) g (posetBasis (K := K) (σ := τ) lam) =
      posetBasis (K := K) (σ := σ) lam := by
  classical
  exact ext_posetInner fun rho ↦ by
    rw [posetInner_renameModuleSeries, posetInner_posetBasis, MvPowerSeries.rename_C,
      posetInner_posetBasis]

/-- `renameModuleSeries g` is semilinear over `MvPowerSeries.seriesSMul` with respect to
`MvPowerSeries.rename g`. -/
theorem renameModuleSeries_seriesSMul {P K τ σ : Type*} [CommRing K]
    (g : τ → σ) [Filter.TendstoCofinite g] (a : MvPowerSeries τ K)
    (F : MvPowerSeries τ (P →₀ K)) :
    renameModuleSeries (K := K) g (MvPowerSeries.seriesSMul a F) =
      MvPowerSeries.seriesSMul (MvPowerSeries.rename g a) (renameModuleSeries (K := K) g F) :=
  ext_posetInner fun rho ↦ by
    rw [posetInner_renameModuleSeries, posetInner_seriesSMul, map_mul,
      ← posetInner_renameModuleSeries, posetInner_seriesSMul]

/-- Naturality of `MvPowerSeries.liftSeriesLinear` under variable renaming `renameModuleSeries g`.
-/
theorem renameModuleSeries_liftSeriesLinear {K τ σ M N : Type*} [CommRing K]
    [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K N]
    (g : τ → σ) [Filter.TendstoCofinite g]
    (Tτ : M →ₗ[K] MvPowerSeries τ N) (Tσ : M →ₗ[K] MvPowerSeries σ N)
    (hT : ∀ m, renameModuleSeries (K := K) g (Tτ m) = Tσ m) (F : MvPowerSeries τ M) :
    renameModuleSeries (K := K) g (MvPowerSeries.liftSeriesLinear Tτ F) =
      MvPowerSeries.liftSeriesLinear Tσ (renameModuleSeries (K := K) g F) := by
  classical
  refine MvPowerSeries.ext_moduleCoeff K fun d ↦ ?_
  let S : (σ →₀ ℕ) → Finset (τ →₀ ℕ) := fun x ↦
    (Filter.TendstoCofinite.finite_preimage_singleton (Finsupp.mapDomain g) x).toFinset
  have hRHS : ∀ q : (σ →₀ ℕ) × (σ →₀ ℕ),
      MvPowerSeries.moduleCoeff K q.2 (Tσ (MvPowerSeries.moduleCoeff K q.1
          (renameModuleSeries (K := K) g F))) =
        ∑ p ∈ S q.1 ×ˢ S q.2,
          MvPowerSeries.moduleCoeff K p.2 (Tτ (MvPowerSeries.moduleCoeff K p.1 F)) := fun q ↦ by
    rw [moduleCoeff_renameModuleSeries, map_sum, map_sum, Finset.sum_product]
    exact Finset.sum_congr rfl fun p₁ _ ↦ by
      rw [← hT (MvPowerSeries.moduleCoeff K p₁ F), moduleCoeff_renameModuleSeries]
  rw [moduleCoeff_renameModuleSeries, MvPowerSeries.moduleCoeff_liftSeriesLinear]
  simp only [MvPowerSeries.moduleCoeff_liftSeriesLinear, hRHS]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x ↦ ⟨(Finsupp.mapDomain g x.2.1, Finsupp.mapDomain g x.2.2), x.2⟩)
    (fun y ↦ ⟨y.2.1 + y.2.2, y.2⟩)
    (fun ⟨_, ⟨_, _⟩⟩ hx ↦ by
      simp only [S, Finset.mem_sigma, Set.Finite.mem_toFinset, Set.mem_preimage,
        Set.mem_singleton_iff, Finset.mem_antidiagonal, Finset.mem_product] at hx ⊢
      exact ⟨by rw [← Finsupp.mapDomain_add, hx.2, hx.1], trivial, trivial⟩)
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ hy ↦ by
      simp only [S, Finset.mem_sigma, Set.Finite.mem_toFinset, Set.mem_preimage,
        Set.mem_singleton_iff, Finset.mem_antidiagonal, Finset.mem_product] at hy ⊢
      exact ⟨by rw [Finsupp.mapDomain_add, hy.2.1, hy.2.2, hy.1], trivial⟩)
    (fun ⟨_, ⟨_, _⟩⟩ hx ↦ Sigma.ext (Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).2)
      (heq_of_eq rfl))
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ hy ↦ by
      simp only [S, Finset.mem_sigma, Finset.mem_product, Set.Finite.mem_toFinset,
        Set.mem_preimage, Set.mem_singleton_iff] at hy
      exact Sigma.ext (Prod.ext hy.2.1 hy.2.2) (heq_of_eq rfl))
    (fun _ _ ↦ rfl)

/-- Extensionality for `MvPowerSeries.liftSeriesLinear` on the basis elements `posetBasis lam`. -/
theorem liftSeriesLinear_posetBasis_ext {P K σ M : Type*} [CommRing K]
    [AddCommMonoid M] [Module K M] {T₁ T₂ : (P →₀ K) →ₗ[K] MvPowerSeries σ M}
    (h : ∀ lam : P, MvPowerSeries.liftSeriesLinear T₁ (posetBasis lam) =
        MvPowerSeries.liftSeriesLinear T₂ (posetBasis lam)) :
    MvPowerSeries.liftSeriesLinear T₁ = MvPowerSeries.liftSeriesLinear T₂ := by
  rw [MvPowerSeries.liftSeriesLinear_inj]
  refine Finsupp.lhom_ext' fun lam ↦ LinearMap.ext_ring ?_
  simpa [posetBasis_def] using h lam

end Papers.arxiv_2404_04014
