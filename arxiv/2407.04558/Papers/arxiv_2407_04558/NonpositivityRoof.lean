module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Langrenez, Stephan De Bièvre,
   David R. M. Arvidsson-Shukur, "Convex roofs witnessing Kirkwood-Dirac nonpositivity",
   arXiv:2407.04558 (v1), https://arxiv.org/abs/2407.04558v1, DOI:
   https://doi.org/10.1088/1751-8121/add58f. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04558.Defs
public import PaperLib.Analysis.Convex.ConvexRoof
public import PaperLib.Analysis.Matrix.DensityMatrixExtreme
public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Total KD Nonpositivity Convex Roof and Bipartite Entanglement Comparison

Formalization of Section 4 of `Convex_Roof_arXiv.tex` (`arXiv:2407.04558v1`):
the convex roof `totalKDNonpositivityRoof` as a faithful witness of
`convexHull ℝ (pureKDPositiveSet a b)`, strict separation on
`kdPositiveSet a b \ convexHull ℝ (pureKDPositiveSet a b)`, and the structural comparison with
bipartite entanglement of formation `entanglementOfFormation` and `vonNeumannEntropyRoof`.

## Main declarations

- `totalKDNonpositivity_le_roof`, `one_le_totalKDNonpositivityRoof`,
  `convexOn_totalKDNonpositivityRoof`, `totalKDNonpositivityRoof_eq_one_iff`,
  `one_lt_totalKDNonpositivityRoof_iff`, `totalKDNonpositivity_lt_roof_of_mem_sdiff`.
- `reducedEntropyLeft`, `reducedEntropyLeft_def`, `reducedEntropyLeft_nonneg`,
  `concaveOn_reducedEntropyLeft`,
  `pure_bipartite_partialTraceRight_eq_partialTraceLeft_vonNeumannEntropy`.
- `entanglementOfFormation`, `entanglementOfFormation_def`, `entanglementOfFormation_nonneg`,
  `entanglementOfFormation_eq_sInf_pureComb`, `entanglementOfFormation_le_reducedEntropyLeft`.
- `vonNeumannEntropyRoof`, `vonNeumannEntropyRoof_def`, `vonNeumannEntropyRoof_eq_zero`,
  `vonNeumannEntropyRoof_le_vonNeumannEntropy`.
- `maximallyMixed_bipartite_entanglement_separation`,
  `exists_maximallyMixed_bipartite_entanglement_separation`.

## Source correspondence

Corresponds to `Convex_Roof_arXiv.tex` (`arXiv:2407.04558v1`), Section 4 (`\label{s:NCroof}`,
lines 518–558), including `\label{eq:NCroof1}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_04558

open InnerProductSpace (rankOne rankOne_apply)
open Matrix (HermFrobenius)
open QuantumInformation (IsDensityOperator)
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Faithfulness of the Total KD Nonpositivity Convex Roof -/

section TotalKDNonpositivityRoof

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- Since `totalKDNonpositivity a b` is convex, its convex roof dominates it on every density
operator: `N(ρ) ≤ N^{CR}(ρ)`. -/
theorem totalKDNonpositivity_le_roof (a b : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) :
    totalKDNonpositivity a b ρ ≤ totalKDNonpositivityRoof a b ρ := by
  have : FiniteDimensional ℂ H := Module.Finite.of_basis a.toBasis
  have hhull : convexHull ℝ (({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ) =
      {σ : H →ₗ[ℂ] H | IsDensityOperator σ} :=
    HermFrobenius.convexHull_extremePoints_setOf_isDensityOperator H
  have hρ_hull : ρ ∈ convexHull ℝ
      (({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ) := by
    rw [hhull]; exact hρ
  have hmin : Convex.IsConvexMinorantOf
      (({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ)
      (totalKDNonpositivity a b) (totalKDNonpositivity a b) :=
    ⟨(convexOn_totalKDNonpositivity a b).subset (Set.subset_univ _) (convex_convexHull ℝ _),
      fun _ _ ↦ le_rfl⟩
  rw [totalKDNonpositivityRoof_def]
  exact Convex.le_convexEnvelopeOf_of_mem hmin hρ_hull

/-- For every density operator `ρ`, the convex roof `totalKDNonpositivityRoof a b ρ` is at least
`1`. -/
theorem one_le_totalKDNonpositivityRoof (a b : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) :
    1 ≤ totalKDNonpositivityRoof a b ρ :=
  (one_le_totalKDNonpositivity a b hρ).trans (totalKDNonpositivity_le_roof a b hρ)

/-- The convex roof `totalKDNonpositivityRoof a b` is convex on the set of density operators. -/
theorem convexOn_totalKDNonpositivityRoof (a b : OrthonormalBasis ι ℂ H) :
    ConvexOn ℝ {ρ : H →ₗ[ℂ] H | IsDensityOperator ρ} (totalKDNonpositivityRoof a b) := by
  have : FiniteDimensional ℂ H := Module.Finite.of_basis a.toBasis
  have hconv := Convex.convexOn_convexEnvelopeOf
    (S := ({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ)
    (f := totalKDNonpositivity a b)
    ⟨0, by rintro _ ⟨σ, -, rfl⟩; exact totalKDNonpositivity_nonneg a b σ⟩
  rw [HermFrobenius.convexHull_extremePoints_setOf_isDensityOperator H] at hconv
  have heq : totalKDNonpositivityRoof a b =
      Convex.convexEnvelopeOf (({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ)
        (totalKDNonpositivity a b) :=
    funext (totalKDNonpositivityRoof_def a b)
  rwa [heq]

private lemma extremePoints_inter_totalKDNonpositivity_eq_pureKDPositiveHermSet
    (a b : OrthonormalBasis ι ℂ H) :
    {Y ∈ (HermFrobenius.densityStateSet ι).extremePoints ℝ |
        totalKDNonpositivity a b (HermFrobenius.toLinearMap a Y) = 1} =
      pureKDPositiveHermSet a b := by
  ext Y
  rw [Set.mem_ofPred_eq, mem_pureKDPositiveHermSet_iff]
  refine ⟨fun ⟨hY_ext, hY_one⟩ ↦ ?_, fun ⟨ψ, hψ, hY_eq, hkd⟩ ↦ ?_⟩
  · have hY_dense : IsDensityOperator (HermFrobenius.toLinearMap a Y) :=
      (HermFrobenius.isDensityOperator_toLinearMap_iff a Y).mpr (extremePoints_subset hY_ext)
    have hkd : IsKDPositive a b (HermFrobenius.toLinearMap a Y) :=
      (totalKDNonpositivity_eq_one_iff a b hY_dense).mp hY_one
    rw [HermFrobenius.extremePoints_densityStateSet] at hY_ext
    obtain ⟨v, hv, rfl⟩ := hY_ext
    rw [Metric.mem_sphere, dist_zero_right] at hv
    exact ⟨a.repr.symm v, by simpa using hv, by rw [a.repr.apply_symm_apply], hkd⟩
  · have hY_ext : Y ∈ (HermFrobenius.densityStateSet ι).extremePoints ℝ := by
      rw [HermFrobenius.extremePoints_densityStateSet]
      exact ⟨a.repr ψ, by simpa [Metric.mem_sphere, dist_zero_right] using hψ, hY_eq.symm⟩
    have hY_dense : IsDensityOperator (HermFrobenius.toLinearMap a Y) :=
      (HermFrobenius.isDensityOperator_toLinearMap_iff a Y).mpr (extremePoints_subset hY_ext)
    exact ⟨hY_ext, (totalKDNonpositivity_eq_one_iff a b hY_dense).mpr hkd⟩

/-- **Faithfulness of the total KD nonpositivity roof**: for every density
operator `ρ`, `totalKDNonpositivityRoof a b ρ = 1 ↔ ρ ∈ convexHull ℝ (pureKDPositiveSet a b)`. -/
theorem totalKDNonpositivityRoof_eq_one_iff (a b : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) :
    totalKDNonpositivityRoof a b ρ = 1 ↔ ρ ∈ convexHull ℝ (pureKDPositiveSet a b) := by
  have : FiniteDimensional ℂ H := Module.Finite.of_basis a.toBasis
  obtain ⟨X, hX, rfl⟩ :=
    (HermFrobenius.isDensityOperator_iff_exists_mem_densityStateSet a ρ).mp hρ
  rw [totalKDNonpositivityRoof_toLinearMap a b hX]
  let s : HermFrobenius ι → ℝ := fun Y ↦ totalKDNonpositivity a b (HermFrobenius.toLinearMap a Y)
  have hmin_eq := Convex.minimizers_convexEnvelopeOf_eq_convexHull_continuousOn
    (HermFrobenius.convexHull_extremePoints_densityStateSet ι)
    (HermFrobenius.isCompact_extremePoints_densityStateSet ι)
    (s := s) (continuous_totalKDNonpositivityHerm a b).continuousOn (m := 1)
    fun Y hY ↦ one_le_totalKDNonpositivity a b
      ((HermFrobenius.isDensityOperator_toLinearMap_iff a Y).mpr (extremePoints_subset hY))
  have hX_iff :
      Convex.convexEnvelopeOf ((HermFrobenius.densityStateSet ι).extremePoints ℝ) s X = 1 ↔
      X ∈ {Y ∈ HermFrobenius.densityStateSet ι |
        Convex.convexEnvelopeOf ((HermFrobenius.densityStateSet ι).extremePoints ℝ) s Y = 1} :=
    ⟨fun h ↦ ⟨hX, h⟩, fun h ↦ h.2⟩
  rw [hX_iff, hmin_eq, extremePoints_inter_totalKDNonpositivity_eq_pureKDPositiveHermSet a b]
  rw [← (HermFrobenius.toLinearMap_injective a).mem_set_image, LinearMap.image_convexHull,
    image_toLinearMap_pureKDPositiveHermSet a b]

/-- Strict witness formulation: for a density operator `ρ`, `1 < totalKDNonpositivityRoof a b ρ`
iff `ρ ∉ convexHull ℝ (pureKDPositiveSet a b)`. -/
theorem one_lt_totalKDNonpositivityRoof_iff (a b : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) :
    1 < totalKDNonpositivityRoof a b ρ ↔ ρ ∉ convexHull ℝ (pureKDPositiveSet a b) := by
  rw [← totalKDNonpositivityRoof_eq_one_iff a b hρ]
  exact ⟨fun h h1 ↦ h.ne' h1, fun hne ↦ (one_le_totalKDNonpositivityRoof a b hρ).lt_of_ne' hne⟩

/-- **Strict separation on `kdPositiveSet a b \ convexHull ℝ (pureKDPositiveSet a b)`**: if `ρ`
is KD-positive but not a mixture of pure KD-positive states, then `totalKDNonpositivity a b ρ = 1`
while `1 < totalKDNonpositivityRoof a b ρ`. -/
theorem totalKDNonpositivity_lt_roof_of_mem_sdiff (a b : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H}
    (hρ : ρ ∈ kdPositiveSet a b \ convexHull ℝ (pureKDPositiveSet a b)) :
    totalKDNonpositivity a b ρ = 1 ∧ 1 < totalKDNonpositivityRoof a b ρ := by
  obtain ⟨hρ_kd, hρ_not⟩ := hρ
  obtain ⟨hρ_dens, hkd⟩ := (mem_kdPositiveSet_iff a b ρ).mp hρ_kd
  exact ⟨(totalKDNonpositivity_eq_one_iff a b hρ_dens).mpr hkd,
    (one_lt_totalKDNonpositivityRoof_iff a b hρ_dens).mpr hρ_not⟩

end TotalKDNonpositivityRoof

/-! ### 2. Bipartite Entanglement of Formation and Convex Roof Comparison -/

section BipartiteComparison

/-- The reduced von Neumann entropy `S(Tr_B X)` of the left subsystem of a bipartite Hermitian
matrix `X : HermFrobenius (m × n)`. -/
def reducedEntropyLeft (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n]
    (X : HermFrobenius (m × n)) : ℝ :=
  X.toMatrix.partialTraceRight.vonNeumannEntropy

/-- Definitional expansion of `reducedEntropyLeft`. -/
lemma reducedEntropyLeft_def (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n]
    (X : HermFrobenius (m × n)) :
    reducedEntropyLeft m n X = X.toMatrix.partialTraceRight.vonNeumannEntropy := by rfl

/-- For any bipartite density state `X`, `0 ≤ reducedEntropyLeft m n X`. -/
lemma reducedEntropyLeft_nonneg {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {X : HermFrobenius (m × n)} (hX : X ∈ HermFrobenius.densityStateSet (m × n)) :
    0 ≤ reducedEntropyLeft m n X := by
  rw [reducedEntropyLeft_def]
  exact (Matrix.IsDensityMatrix.partialTraceRight hX).vonNeumannEntropy_nonneg

/-- **Schmidt symmetry for bipartite pure states**: `S(Tr_B |ψ⟩⟨ψ|) = S(Tr_A |ψ⟩⟨ψ|)`. -/
theorem pure_bipartite_partialTraceRight_eq_partialTraceLeft_vonNeumannEntropy
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ψ : EuclideanSpace ℂ (m × n)) :
    (Matrix.pureStateDensity ψ).partialTraceRight.vonNeumannEntropy =
      (Matrix.pureStateDensity ψ).partialTraceLeft.vonNeumannEntropy :=
  Matrix.vonNeumannEntropy_partialTraceRight_pureStateDensity ψ

/-- **Concavity of the reduced von Neumann entropy** on `HermFrobenius.densityStateSet (m × n)`. -/
theorem concaveOn_reducedEntropyLeft (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n] :
    ConcaveOn ℝ (HermFrobenius.densityStateSet (m × n)) (reducedEntropyLeft m n) := by
  refine ⟨HermFrobenius.convex_densityStateSet (m × n), fun X hX Y hY a b ha hb hab ↦ ?_⟩
  have hXp : X.toMatrix.partialTraceRight.PosSemidef :=
    (HermFrobenius.posSemidef_of_mem_densityStateSet hX).partialTraceRight
  have hYp : Y.toMatrix.partialTraceRight.PosSemidef :=
    (HermFrobenius.posSemidef_of_mem_densityStateSet hY).partialTraceRight
  have hconc := Matrix.concaveOn_vonNeumannEntropy.2 hXp hYp ha hb hab
  simpa only [reducedEntropyLeft_def, map_add, map_smul, Matrix.partialTraceRight_add,
    Matrix.partialTraceRight_smul] using hconc

/-- The **entanglement of formation** `E_f(X) = S^{CR}(X)`: the convex roof over pure bipartite
states of the reduced von Neumann entropy `reducedEntropyLeft m n`. -/
def entanglementOfFormation (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n]
    (X : HermFrobenius (m × n)) : ℝ :=
  Convex.convexEnvelopeOf ((HermFrobenius.densityStateSet (m × n)).extremePoints ℝ)
    (reducedEntropyLeft m n) X

/-- Definitional expansion of `entanglementOfFormation`. -/
lemma entanglementOfFormation_def (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n]
    (X : HermFrobenius (m × n)) :
    entanglementOfFormation m n X =
      Convex.convexEnvelopeOf ((HermFrobenius.densityStateSet (m × n)).extremePoints ℝ)
        (reducedEntropyLeft m n) X := by rfl

/-- Entanglement of formation is nonnegative on every bipartite density state. -/
theorem entanglementOfFormation_nonneg {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {X : HermFrobenius (m × n)} (hX : X ∈ HermFrobenius.densityStateSet (m × n)) :
    0 ≤ entanglementOfFormation m n X := by
  have hx : X ∈ convexHull ℝ ((HermFrobenius.densityStateSet (m × n)).extremePoints ℝ) := by
    rw [HermFrobenius.convexHull_extremePoints_densityStateSet]; exact hX
  rw [entanglementOfFormation_def]
  exact Convex.le_convexEnvelopeOf_of_mem
    (Convex.IsConvexMinorantOf.const fun _ hY ↦ reducedEntropyLeft_nonneg (extremePoints_subset hY))
    hx

/-- Pure-state convex-decomposition infimum representation of `entanglementOfFormation`. -/
theorem entanglementOfFormation_eq_sInf_pureComb
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {X : HermFrobenius (m × n)} (hX : X ∈ HermFrobenius.densityStateSet (m × n)) :
    entanglementOfFormation m n X =
      sInf {y : ℝ | ∃ (k : ℕ) (w : Fin (k + 1) → ℝ)
        (φ : Fin (k + 1) → EuclideanSpace ℂ (m × n)),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, ‖φ i‖ = 1) ∧
          ∑ i, w i • Matrix.pureStateDensity (φ i) = X.toMatrix ∧
          ∑ i, w i *
            (Matrix.pureStateDensity (φ i)).partialTraceRight.vonNeumannEntropy = y} := by
  have hb : BddBelow (reducedEntropyLeft m n ''
      (HermFrobenius.densityStateSet (m × n)).extremePoints ℝ) :=
    ⟨0, by rintro _ ⟨Y, hY, rfl⟩; exact reducedEntropyLeft_nonneg (extremePoints_subset hY)⟩
  have hx : X ∈ convexHull ℝ ((HermFrobenius.densityStateSet (m × n)).extremePoints ℝ) := by
    rw [HermFrobenius.convexHull_extremePoints_densityStateSet]; exact hX
  rw [entanglementOfFormation_def, Convex.convexEnvelopeOf_eq_sInf_convexComb hb hx]
  congr 1; ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨k, w, p, hw0, hw1, hp_ext, hcomb, hy⟩
    have hp_pure : ∀ i, ∃ φ : EuclideanSpace ℂ (m × n), ‖φ‖ = 1 ∧
        p i = HermFrobenius.outerSelf φ := fun i ↦ by
      have hi := hp_ext i
      rw [HermFrobenius.extremePoints_densityStateSet] at hi
      obtain ⟨φ, hφ, hpEq⟩ := hi
      exact ⟨φ, by simpa [Metric.mem_sphere, dist_zero_right] using hφ, hpEq.symm⟩
    choose φ hφ hpeq using hp_pure
    refine ⟨k, w, φ, hw0, hw1, hφ, ?_, ?_⟩
    · have hcomb_m := congrArg HermFrobenius.toMatrix hcomb
      rw [map_sum] at hcomb_m
      simp only [map_smul, hpeq, HermFrobenius.toMatrix_outerSelf_eq_pureStateDensity] at hcomb_m
      exact hcomb_m
    · simpa only [reducedEntropyLeft_def, hpeq,
        HermFrobenius.toMatrix_outerSelf_eq_pureStateDensity] using hy
  · rintro ⟨k, w, φ, hw0, hw1, hφ, hcomb, hy⟩
    refine ⟨k, w, fun i ↦ HermFrobenius.outerSelf (φ i), hw0, hw1, fun i ↦ ?_, ?_, ?_⟩
    · rw [HermFrobenius.extremePoints_densityStateSet]
      exact ⟨φ i, by simpa [Metric.mem_sphere, dist_zero_right] using hφ i, rfl⟩
    · apply HermFrobenius.toMatrix_injective
      rw [map_sum]
      simp only [map_smul, HermFrobenius.toMatrix_outerSelf_eq_pureStateDensity]
      exact hcomb
    · simpa only [reducedEntropyLeft_def, HermFrobenius.toMatrix_outerSelf_eq_pureStateDensity]
        using hy

/-- **Entanglement of formation is bounded above by reduced von Neumann entropy**: for every
bipartite density state `X`, `entanglementOfFormation m n X ≤ reducedEntropyLeft m n X`. -/
theorem entanglementOfFormation_le_reducedEntropyLeft
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {X : HermFrobenius (m × n)} (hX : X ∈ HermFrobenius.densityStateSet (m × n)) :
    entanglementOfFormation m n X ≤ reducedEntropyLeft m n X := by
  classical
  have : Nonempty (m × n) := hX.nonempty
  set hXh := X.isHermitian_toMatrix
  let w : m × n → ℝ := hXh.eigenvalues
  let p : m × n → HermFrobenius (m × n) := fun k ↦
    HermFrobenius.outerSelf (hXh.eigenvectorBasis k)
  obtain ⟨hw_nn, hw_sum⟩ :=
    HermFrobenius.eigenvalues_nonneg_and_sum_eq_one_of_mem_densityStateSet hX
  have hcomb : ∑ k : m × n, w k • p k = X :=
    (HermFrobenius.eq_sum_eigenvalues_smul_outerSelf X).symm
  have hp_ext : ∀ k : m × n, p k ∈ (HermFrobenius.densityStateSet (m × n)).extremePoints ℝ :=
    fun k ↦ by
      rw [HermFrobenius.extremePoints_densityStateSet]
      exact ⟨hXh.eigenvectorBasis k, by simp, rfl⟩
  have hb : BddBelow (reducedEntropyLeft m n ''
      (HermFrobenius.densityStateSet (m × n)).extremePoints ℝ) :=
    ⟨0, by rintro _ ⟨Y, hY, rfl⟩; exact reducedEntropyLeft_nonneg (extremePoints_subset hY)⟩
  have hroof_le : entanglementOfFormation m n X ≤ ∑ k : m × n, w k * reducedEntropyLeft m n (p k) :=
    by rw [entanglementOfFormation_def, ← hcomb]
       exact Convex.convexEnvelopeOf_le_sum_of_convexComb hb (fun k _ ↦ hw_nn k) hw_sum
         fun k _ ↦ hp_ext k
  have hconc : ∑ k : m × n, w k * reducedEntropyLeft m n (p k) ≤ reducedEntropyLeft m n X := by
    have hmem : ∀ k ∈ (Finset.univ : Finset (m × n)),
        p k ∈ HermFrobenius.densityStateSet (m × n) := fun k _ ↦ extremePoints_subset (hp_ext k)
    have hle := (concaveOn_reducedEntropyLeft m n).le_map_sum (w := w) (p := p)
      (fun k _ ↦ hw_nn k) hw_sum hmem
    simpa only [smul_eq_mul, hcomb] using hle
  exact hroof_le.trans hconc

/-- Convex roof extension of the full-state von Neumann entropy on `HermFrobenius ι`. -/
def vonNeumannEntropyRoof {ι : Type*} [Fintype ι] [DecidableEq ι] (X : HermFrobenius ι) : ℝ :=
  Convex.convexEnvelopeOf ((HermFrobenius.densityStateSet ι).extremePoints ℝ)
    (fun Y ↦ Y.toMatrix.vonNeumannEntropy) X

/-- Definitional expansion of `vonNeumannEntropyRoof`. -/
lemma vonNeumannEntropyRoof_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : HermFrobenius ι) :
    vonNeumannEntropyRoof X =
      Convex.convexEnvelopeOf ((HermFrobenius.densityStateSet ι).extremePoints ℝ)
        (fun Y ↦ Y.toMatrix.vonNeumannEntropy) X := by rfl

/-- The convex roof of the full-state von Neumann entropy vanishes identically on every density
matrix, because every pure state has zero von Neumann entropy. -/
theorem vonNeumannEntropyRoof_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : HermFrobenius ι} (hX : X ∈ HermFrobenius.densityStateSet ι) :
    vonNeumannEntropyRoof X = 0 := by
  have hpure_zero : ∀ Y ∈ (HermFrobenius.densityStateSet ι).extremePoints ℝ,
      Y.toMatrix.vonNeumannEntropy = 0 := by
    intro Y hY
    rw [HermFrobenius.extremePoints_densityStateSet] at hY
    obtain ⟨ψ, hψ, rfl⟩ := hY
    rw [Metric.mem_sphere, dist_zero_right] at hψ
    rw [HermFrobenius.toMatrix_outerSelf_eq_pureStateDensity]
    exact Matrix.vonNeumannEntropy_pureStateDensity hψ
  have hsub := Convex.convexHull_minimizers_subset_minimizers_convexEnvelopeOf
    (HermFrobenius.convex_densityStateSet ι)
    (s := fun Y : HermFrobenius ι ↦ Y.toMatrix.vonNeumannEntropy) (m := 0)
    fun Y hY ↦ (hpure_zero Y hY).ge
  have hext_eq : {Y ∈ (HermFrobenius.densityStateSet ι).extremePoints ℝ |
      Y.toMatrix.vonNeumannEntropy = 0} = (HermFrobenius.densityStateSet ι).extremePoints ℝ := by
    ext Y; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hpure_zero Y h⟩⟩
  rw [hext_eq, HermFrobenius.convexHull_extremePoints_densityStateSet] at hsub
  exact (hsub hX).2

/-- Consequently, `0 = vonNeumannEntropyRoof X ≤ X.toMatrix.vonNeumannEntropy` for every density
state `X`. -/
theorem vonNeumannEntropyRoof_le_vonNeumannEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : HermFrobenius ι} (hX : X ∈ HermFrobenius.densityStateSet ι) :
    vonNeumannEntropyRoof X ≤ X.toMatrix.vonNeumannEntropy := by
  rw [vonNeumannEntropyRoof_eq_zero hX]
  exact hX.vonNeumannEntropy_nonneg

private lemma partialTraceRight_outerSelf_single {m n : Type*} [DecidableEq m]
    [Fintype n] [DecidableEq n] (i : m) (j : n) :
    (HermFrobenius.outerSelf (EuclideanSpace.single (i, j) (1 : ℂ))).toMatrix.partialTraceRight =
      Matrix.pureStateDensity (EuclideanSpace.single i (1 : ℂ)) := by
  rw [HermFrobenius.toMatrix_outerSelf_eq_pureStateDensity]
  let v : m → ℂ := fun k ↦ if k = i then 1 else 0
  let w : n → ℂ := fun l ↦ if l = j then 1 else 0
  have hprod : (EuclideanSpace.single (i, j) (1 : ℂ)).ofLp = fun p : m × n ↦ v p.1 * w p.2 := by
    ext ⟨k, l⟩
    change (EuclideanSpace.single (i, j) (1 : ℂ)) (k, l) = v k * w l
    by_cases hk : k = i <;> by_cases hl : l = j <;> simp [v, w, hk, hl, PiLp.single_apply]
  have hw : ∑ l : n, ‖w l‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single j]
    · simp [w]
    · intro l _ hne; simp [w, hne]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hv : v = (EuclideanSpace.single i (1 : ℂ)).ofLp := by
    ext k
    by_cases hk : k = i <;> simp [v, hk, PiLp.single_apply]
  rw [Matrix.pureStateDensity_def, hprod, Matrix.partialTraceRight_pureVecDensity_prod w hw, hv,
    ← Matrix.pureStateDensity_def]

/-- **Maximally mixed bipartite separation** (`L547`): for `2 ≤ d`, the maximally mixed
bipartite state `X_mm` on `Fin d × Fin d` has `reducedEntropyLeft (Fin d) (Fin d) X_mm = log d > 0`
and `X_mm.toMatrix.vonNeumannEntropy = 2 * log d > 0`, whereas `entanglementOfFormation` vanishes.
-/
theorem maximallyMixed_bipartite_entanglement_separation (d : ℕ) (hd : 2 ≤ d)
    (X_mm : HermFrobenius (Fin d × Fin d))
    (hX_mm : X_mm.toMatrix =
      (Fintype.card (Fin d × Fin d) : ℝ)⁻¹ • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) :
    X_mm ∈ HermFrobenius.densityStateSet (Fin d × Fin d) ∧
      X_mm.toMatrix.partialTraceRight = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
      reducedEntropyLeft (Fin d) (Fin d) X_mm = Real.log d ∧
      0 < reducedEntropyLeft (Fin d) (Fin d) X_mm ∧
      X_mm.toMatrix.vonNeumannEntropy = 2 * Real.log d ∧
      0 < X_mm.toMatrix.vonNeumannEntropy ∧
      entanglementOfFormation (Fin d) (Fin d) X_mm = 0 := by
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hmem : X_mm ∈ HermFrobenius.densityStateSet (Fin d × Fin d) := by
    rw [HermFrobenius.mem_densityStateSet_iff, hX_mm]
    exact Matrix.isDensityMatrix_inv_card_smul_one
  have htrR : X_mm.toMatrix.partialTraceRight = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [hX_mm, Matrix.partialTraceRight_smul, Matrix.partialTraceRight_one]
    have hsm : (Fintype.card (Fin d) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        (Fintype.card (Fin d) : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hsm, smul_smul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    congr 1
    field_simp [hd_pos.ne']
  have hred : reducedEntropyLeft (Fin d) (Fin d) X_mm = Real.log d := by
    rw [reducedEntropyLeft_def, htrR]
    simpa [Fintype.card_fin] using
      (Matrix.vonNeumannEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin d))
  have hvn : X_mm.toMatrix.vonNeumannEntropy = 2 * Real.log d := by
    rw [hX_mm, Matrix.vonNeumannEntropy_inv_card_smul_one, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, Real.log_mul hd_pos.ne' hd_pos.ne', two_mul]
  have heof_zero : entanglementOfFormation (Fin d) (Fin d) X_mm = 0 := by
    refine le_antisymm ?_ (entanglementOfFormation_nonneg hmem)
    let w : Fin d × Fin d → ℝ := fun _ ↦ (Fintype.card (Fin d × Fin d) : ℝ)⁻¹
    let p : Fin d × Fin d → HermFrobenius (Fin d × Fin d) := fun q ↦
      HermFrobenius.outerSelf (EuclideanSpace.single q (1 : ℂ))
    have hb : BddBelow (reducedEntropyLeft (Fin d) (Fin d) ''
        (HermFrobenius.densityStateSet (Fin d × Fin d)).extremePoints ℝ) :=
      ⟨0, by rintro _ ⟨Y, hY, rfl⟩; exact reducedEntropyLeft_nonneg (extremePoints_subset hY)⟩
    have hw0 : ∀ q ∈ (Finset.univ : Finset (Fin d × Fin d)), 0 ≤ w q := fun _ _ ↦ by
      dsimp only [w]; positivity
    have hw1 : ∑ q : Fin d × Fin d, w q = 1 := by
      simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hp_ext : ∀ q ∈ (Finset.univ : Finset (Fin d × Fin d)),
        p q ∈ (HermFrobenius.densityStateSet (Fin d × Fin d)).extremePoints ℝ := fun q _ ↦ by
      rw [HermFrobenius.extremePoints_densityStateSet]
      exact ⟨EuclideanSpace.single q (1 : ℂ), by simp, rfl⟩
    have hcomb : ∑ q : Fin d × Fin d, w q • p q = X_mm := by
      apply HermFrobenius.toMatrix_injective
      rw [hX_mm, map_sum]
      ext q₁ q₂
      rw [Matrix.sum_apply]
      have hsingle : ∀ q : Fin d × Fin d,
          (w q • p q).toMatrix q₁ q₂ =
            if q = q₁ ∧ q = q₂ then ((Fintype.card (Fin d × Fin d) : ℝ)⁻¹ : ℂ) else 0 := by
        intro q
        rw [map_smul, Matrix.smul_apply, HermFrobenius.toMatrix_outerSelf,
          Matrix.vecMulVec_apply, Complex.real_smul]
        by_cases h1 : q₁ = q <;> by_cases h2 : q₂ = q
        · subst h1; subst h2; simp [w]
        · subst h1; simp [w, h2, Ne.symm h2]
        · simp [w, h1, Ne.symm h1]
        · simp [w, h1, Ne.symm h1]
      simp_rw [hsingle]
      by_cases h12 : q₁ = q₂
      · subst h12
        rw [Finset.sum_eq_single q₁]
        · simp [Complex.real_smul]
        · intro q _ hne; simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ q₁))
      · have hzero : ∑ q : Fin d × Fin d,
            (if q = q₁ ∧ q = q₂ then ((Fintype.card (Fin d × Fin d) : ℝ)⁻¹ : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun q _ ↦ by
            split_ifs with h
            · exact False.elim (h12 (h.1.symm.trans h.2))
            · rfl
        rw [hzero]
        simp [h12]
    have hsum_zero : ∑ q : Fin d × Fin d, w q * reducedEntropyLeft (Fin d) (Fin d) (p q) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hred_q : reducedEntropyLeft (Fin d) (Fin d) (p q) = 0 := by
        rw [reducedEntropyLeft_def, partialTraceRight_outerSelf_single q.1 q.2]
        exact Matrix.vonNeumannEntropy_pureStateDensity (by simp)
      rw [hred_q, mul_zero]
    calc entanglementOfFormation (Fin d) (Fin d) X_mm
        = entanglementOfFormation (Fin d) (Fin d) (∑ q : Fin d × Fin d, w q • p q) := by
            rw [hcomb]
      _ ≤ ∑ q : Fin d × Fin d, w q * reducedEntropyLeft (Fin d) (Fin d) (p q) := by
            rw [entanglementOfFormation_def]
            exact Convex.convexEnvelopeOf_le_sum_of_convexComb hb hw0 hw1 hp_ext
      _ = 0 := hsum_zero
  exact ⟨hmem, htrR, hred, hred ▸ hlog_pos, hvn, hvn ▸ by linarith, heof_zero⟩

/-- Non-vacuity witness for `maximallyMixed_bipartite_entanglement_separation`: for every `2 ≤ d`,
there exists a maximally mixed bipartite density state `X_mm` with strictly positive reduced and
full entropies and zero entanglement of formation. -/
theorem exists_maximallyMixed_bipartite_entanglement_separation (d : ℕ) (hd : 2 ≤ d) :
    ∃ X_mm : HermFrobenius (Fin d × Fin d),
      X_mm ∈ HermFrobenius.densityStateSet (Fin d × Fin d) ∧
      X_mm.toMatrix.partialTraceRight = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
      reducedEntropyLeft (Fin d) (Fin d) X_mm = Real.log d ∧
      0 < reducedEntropyLeft (Fin d) (Fin d) X_mm ∧
      X_mm.toMatrix.vonNeumannEntropy = 2 * Real.log d ∧
      0 < X_mm.toMatrix.vonNeumannEntropy ∧
      entanglementOfFormation (Fin d) (Fin d) X_mm = 0 := by
  let M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    (Fintype.card (Fin d × Fin d) : ℝ)⁻¹ • 1
  have hM : M.IsHermitian := by
    have : NeZero d := ⟨by omega⟩
    exact (Matrix.isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin d × Fin d)).isHermitian
  refine ⟨HermFrobenius.ofIsHermitian M hM, ?_⟩
  exact maximallyMixed_bipartite_entanglement_separation d hd _ rfl

end BipartiteComparison

end Papers.arxiv_2407_04558
