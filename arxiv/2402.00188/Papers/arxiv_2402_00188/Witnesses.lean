module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee M Gunderson, Gecia Bravo-Hermsdorff,
   Peter Orbanz, "The Graph Pencil Method: Mapping Subgraph Densities to Stochastic Block
   Models", arXiv:2402.00188 (v1), https://arxiv.org/abs/2402.00188v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00188.Defs
public import Papers.arxiv_2402_00188.GluingAlgebra
public import Papers.arxiv_2402_00188.BirootedAlgebra
public import Papers.arxiv_2402_00188.TootsieRollDensities
public import Papers.arxiv_2402_00188.StarPencil
public import Papers.arxiv_2402_00188.BistarPencil
public import Papers.arxiv_2402_00188.CountingRecursion

/-!
# Sufficiency of Star and Bistar Densities, Joint Non-Vacuity Witnesses, and Sharpness

Combines the star matrix pencil (`StarPencil`) and bistar matrix pencil (`BistarPencil`) to
establish Remark 2 (full identifiability / sufficiency of star and bistar densities for
degree-separated `K`-block SBMs), provides unconditional non-degenerate joint-hypothesis
witnesses on concrete `2 × 2` and `3 × 3` SBMs, and proves sharpness of the degree-separation
assumption (Remark 1).

## Main declarations

- `Papers.arxiv_2402_00188.sbm_identifiable_from_stars_and_bistars`: Remark 2 complete
  identifiability of `(π, B)` (up to unique block permutation) and all graph homomorphism
  densities from stars with `≤ 2K - 1` edges and bistars with maximum degree `≤ K`.
- `Papers.arxiv_2402_00188.witness_K2_sbm_all_hypotheses`: unconditional joint-hypothesis
  witness on the concrete `2 × 2` degree-separated SBM `π = [1/4, 3/4]`,
  `B = [[17/20, 3/8], [3/8, 2/5]]`.
- `Papers.arxiv_2402_00188.witness_K3_sbm_all_hypotheses`: unconditional joint-hypothesis
  witness on a concrete `3 × 3` degree-separated SBM.
- `Papers.arxiv_2402_00188.remark1_sharpness_non_degree_separated_K2`: explicit symmetric
  `2 × 2` SBM with equal block degrees where `pencilVandermonde` and `starBaseMatrix` are
  singular and all star densities coincide with those of a distinct Erdős–Rényi SBM.

## Source correspondence

- `060themethodSubgraphToSBM.tex:232-235`:
  `remark1_sharpness_non_degree_separated_K2`.
- `060themethodSubgraphToSBM.tex:724-731`:
  `sbm_identifiable_from_stars_and_bistars`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2402_00188

open SimpleGraph
open scoped Matrix

/-! ### Remark 2: Full SBM Identifiability from Stars and Bistars -/

section Remark2Sufficiency

/-- Remark 2 (`060themethodSubgraphToSBM.tex:724-731`, ):
for degree-separated `K`-block SBMs with nonzero block weights summing to `1`, the `2K - 1`
star densities (`1 ≤ r ≤ 2K - 1`) together with the densities of all bistars of maximum degree
at most `K` (`max a b + 1 ≤ K`, cf. `bistarPattern_degree_le`) uniquely determine both the block
weights `π` and the connectivity matrix `B` up to a unique block permutation `σ`, and hence
determine the homomorphism density `sbmHomDensity` of every finite simple graph `g`. -/
theorem sbm_identifiable_from_stars_and_bistars {K : ℕ}
    {π₁ π₂ : Fin K → ℝ} {B₁ B₂ : Matrix (Fin K) (Fin K) ℝ}
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    (hπ₁ : ∀ k, π₁ k ≠ 0) (hπ₂ : ∀ k, π₂ k ≠ 0)
    (hπ₁_sum : ∑ k, π₁ k = 1) (hπ₂_sum : ∑ k, π₂ k = 1)
    (hd₁ : Function.Injective (blockDegree π₁ B₁))
    (hd₂ : Function.Injective (blockDegree π₂ B₂))
    (hstars : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * K - 1 →
      sbmHomDensity π₁ B₁ hB₁ (starPattern r) = sbmHomDensity π₂ B₂ hB₂ (starPattern r))
    (hbistars : ∀ a b : ℕ, max a b + 1 ≤ K →
      sbmHomDensity π₁ B₁ hB₁ (bistarPattern a b) =
        sbmHomDensity π₂ B₂ hB₂ (bistarPattern a b)) :
    (∃! σ : Equiv.Perm (Fin K),
      (∀ k, π₂ (σ k) = π₁ k) ∧ (∀ i j, B₂ (σ i) (σ j) = B₁ i j)) ∧
      (∀ {V : Type*} [Fintype V] [DecidableEq V] (g : SimpleGraph V) [DecidableRel g.Adj],
        sbmHomDensity π₁ B₁ hB₁ g = sbmHomDensity π₂ B₂ hB₂ g) := by
  obtain ⟨σ, ⟨hd_σ, hπ_σ⟩, huniq⟩ :=
    starDensities_determine_degrees_and_weights hB₁ hB₂ hπ₁ hπ₂ hπ₁_sum hπ₂_sum hd₁ hd₂ hstars
  have hπ_comp : π₂ ∘ σ = π₁ := funext hπ_σ
  have hB₂_sub_symm : (B₂.submatrix σ σ).IsSymm := hB₂.submatrix σ
  have hd_sub : blockDegree π₁ (B₂.submatrix σ σ) = blockDegree π₁ B₁ := by
    funext k
    rw [← hπ_comp, blockDegree_reindex]
    simp only [hd_σ k, hπ_comp]
  have hbistars_sub : ∀ a b : ℕ, max a b + 1 ≤ K →
      sbmHomDensity π₁ B₁ hB₁ (bistarPattern a b) =
        sbmHomDensity π₁ (B₂.submatrix σ σ) hB₂_sub_symm (bistarPattern a b) := by
    intro a b hab
    rw [hbistars a b hab, ← sbmHomDensity_reindex π₂ B₂ hB₂ σ (bistarPattern a b)]
    congr 1
  have hB_eq : B₁ = B₂.submatrix σ σ :=
    bistarDensities_determine_connectivity hB₁ hB₂_sub_symm hπ₁ hd_sub.symm hd₁ hbistars_sub
  refine ⟨⟨σ, ⟨hπ_σ, fun i j ↦ (congr_fun (congr_fun hB_eq i) j).symm⟩, ?_⟩, ?_⟩
  · rintro τ ⟨hπ_τ, hB_τ⟩
    refine huniq τ ⟨fun k ↦ ?_, hπ_τ⟩
    have hB_eq_τ : B₂.submatrix τ τ = B₁ := by
      ext i j
      exact hB_τ i j
    have hπ_comp_τ : π₂ ∘ τ = π₁ := funext hπ_τ
    rw [← blockDegree_reindex π₂ B₂ τ k, hπ_comp_τ, hB_eq_τ]
  · intro V _ _ g _
    rw [← sbmHomDensity_reindex π₂ B₂ hB₂ σ g]
    have hπ_eq : π₁ = π₂ ∘ σ := hπ_comp.symm
    subst hπ_eq
    subst hB_eq
    rfl

end Remark2Sufficiency

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses (`K = 2` and `K = 3`) -/

section NonVacuityWitnesses

/-- Concrete `2 × 2` SBM block weights `π = [1/4, 3/4]`. -/
noncomputable def witnessPi2 : Fin 2 → ℝ := ![1 / 4, 3 / 4]

/-- Definitional unfolding of `witnessPi2`. -/
theorem witnessPi2_def : witnessPi2 = ![1 / 4, 3 / 4] := (rfl)

/-- Concrete `2 × 2` symmetric SBM connectivity matrix
`B = [[17/20, 3/8], [3/8, 2/5]]`. -/
noncomputable def witnessB2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![17 / 20, 3 / 8], ![3 / 8, 2 / 5]]

/-- Definitional unfolding of `witnessB2`. -/
theorem witnessB2_def : witnessB2 = Matrix.of ![![17 / 20, 3 / 8], ![3 / 8, 2 / 5]] := (rfl)

/-- `witnessB2` is symmetric. -/
theorem witnessB2_isSymm : witnessB2.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessB2]

/-- Joint non-vacuity witness on the concrete `2 × 2` SBM `(witnessPi2, witnessB2)`:
block weights are strictly positive and sum to `1`, connectivity entries lie in `[0, 1]`,
the normalized block degrees `79/160` and `63/160` are distinct and nonzero, and the star,
bistar, two-hop pseudoinverse, and sample-graph unbiasedness theorems all apply
simultaneously. -/
theorem witness_K2_sbm_all_hypotheses :
    (∀ k, 0 < witnessPi2 k) ∧
      (∑ k, witnessPi2 k = 1) ∧
      witnessB2.IsSymm ∧
      (∀ i j, witnessB2 i j ∈ Set.Icc (0 : ℝ) 1) ∧
      blockDegree witnessPi2 witnessB2 0 = 79 / 160 ∧
      blockDegree witnessPi2 witnessB2 1 = 63 / 160 ∧
      Function.Injective (blockDegree witnessPi2 witnessB2) ∧
      IsUnit (starBaseMatrix witnessPi2 witnessB2 witnessB2_isSymm) ∧
      IsUnit (bistarBaseMatrix witnessPi2 witnessB2 witnessB2_isSymm) ∧
      (∀ p : SymPair 2,
        (symEigenvector (blockDegree witnessPi2 witnessB2) p ⬝ᵥ
          ((bistarExtEdgeMatrix witnessPi2 witnessB2 witnessB2_isSymm *
            (bistarExtBaseMatrix witnessPi2 witnessB2 witnessB2_isSymm).pinv) *ᵥ
            symEigenvector (blockDegree witnessPi2 witnessB2) p)) /
          (symEigenvector (blockDegree witnessPi2 witnessB2) p ⬝ᵥ
            symEigenvector (blockDegree witnessPi2 witnessB2) p) =
          witnessB2 p.1.1 p.1.2) := by
  have hπpos : ∀ k, 0 < witnessPi2 k := by
    intro k; fin_cases k <;> norm_num [witnessPi2]
  have hπne : ∀ k, witnessPi2 k ≠ 0 := fun k ↦ (hπpos k).ne'
  have hπsum : ∑ k, witnessPi2 k = 1 := by
    simp [Fin.sum_univ_two, witnessPi2]; norm_num
  have hB01 : ∀ i j, witnessB2 i j ∈ Set.Icc (0 : ℝ) 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [witnessB2] <;> norm_num
  have hd0 : blockDegree witnessPi2 witnessB2 0 = 79 / 160 := by
    simp [blockDegree_apply, Fin.sum_univ_two, witnessPi2, witnessB2]; norm_num
  have hd1 : blockDegree witnessPi2 witnessB2 1 = 63 / 160 := by
    simp [blockDegree_apply, Fin.sum_univ_two, witnessPi2, witnessB2]; norm_num
  have hd_inj : Function.Injective (blockDegree witnessPi2 witnessB2) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp only [Fin.zero_eta, Fin.mk_one] at hij; rw [hd0, hd1] at hij; norm_num at hij
    · simp only [Fin.zero_eta, Fin.mk_one] at hij; rw [hd1, hd0] at hij; norm_num at hij
    · rfl
  refine ⟨hπpos, hπsum, witnessB2_isSymm, hB01, hd0, hd1, hd_inj,
    isUnit_starBaseMatrix witnessB2_isSymm hπne hd_inj,
    isUnit_bistarBaseMatrix witnessB2_isSymm hπne hd_inj,
    fun p ↦ bistarExtPencil_rayleigh_recovery witnessB2_isSymm hπne hd_inj p⟩

/-- Unbiasedness witness on the `2 × 2` SBM `(witnessPi2, witnessB2)` for sampling a `5`-vertex
graph and estimating the triangle (`tootsieRollGraph true 0 1 0`) density via
`tootsieInjDensity`. -/
theorem witness_K2_unbiased_triangle :
    let hπ₀ : ∀ k, 0 ≤ witnessPi2 k := fun k ↦ by fin_cases k <;> norm_num [witnessPi2]
    let hπ₁ : ∑ k, witnessPi2 k = 1 := by simp [Fin.sum_univ_two, witnessPi2]; norm_num
    let hB₀₁ : ∀ i j, witnessB2 i j ∈ Set.Icc (0 : ℝ) 1 := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [witnessB2] <;> norm_num
    ∫ G : SimpleGraph (Fin 5),
        (@tootsieInjDensity _ _ _ G (Classical.decRel G.Adj) true 0 1 0)
        ∂TauCeti.DenseGraphLimits.sampleGraph
          (sbmGraphon witnessPi2 hπ₀ hπ₁ witnessB2 witnessB2_isSymm hB₀₁) 5 =
      sbmHomDensity witnessPi2 witnessB2 witnessB2_isSymm (tootsieRollGraph true 0 1 0) := by
  intro hπ₀ hπ₁ hB₀₁
  exact integral_tootsieInjDensity_sampleGraph_eq_sbmHomDensity witnessPi2 hπ₀ hπ₁
    witnessB2 witnessB2_isSymm hB₀₁ true 0 1 0 5 (by decide)

/-- Concrete `3 × 3` SBM block weights `π = [1/6, 1/3, 1/2]`. -/
noncomputable def witnessPi3 : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]

/-- Definitional unfolding of `witnessPi3`. -/
theorem witnessPi3_def : witnessPi3 = ![1 / 6, 1 / 3, 1 / 2] := (rfl)

/-- Concrete `3 × 3` symmetric SBM connectivity matrix
`B = [[4/5, 1/2, 1/5], [1/2, 2/5, 1/10], [1/5, 1/10, 3/10]]`. -/
noncomputable def witnessB3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![4 / 5, 1 / 2, 1 / 5], ![1 / 2, 2 / 5, 1 / 10], ![1 / 5, 1 / 10, 3 / 10]]

/-- Definitional unfolding of `witnessB3`. -/
theorem witnessB3_def : witnessB3 =
    Matrix.of ![![4 / 5, 1 / 2, 1 / 5], ![1 / 2, 2 / 5, 1 / 10], ![1 / 5, 1 / 10, 3 / 10]] := (rfl)

/-- `witnessB3` is symmetric. -/
theorem witnessB3_isSymm : witnessB3.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessB3]

/-- Joint non-vacuity witness on the concrete `3 × 3` SBM `(witnessPi3, witnessB3)`:
all weights are positive and sum to `1`, connectivity entries lie in `[0, 1]`, the three
normalized block degrees `2/5`, `4/15`, `13/60` are pairwise distinct, and the `3 × 3` star
pencil, `6 × 6` bistar pencil, and `6 × 12` two-hop pseudoinverse pencil all apply
simultaneously. -/
theorem witness_K3_sbm_all_hypotheses :
    (∀ k, 0 < witnessPi3 k) ∧
      (∑ k, witnessPi3 k = 1) ∧
      witnessB3.IsSymm ∧
      (∀ i j, witnessB3 i j ∈ Set.Icc (0 : ℝ) 1) ∧
      blockDegree witnessPi3 witnessB3 0 = 2 / 5 ∧
      blockDegree witnessPi3 witnessB3 1 = 4 / 15 ∧
      blockDegree witnessPi3 witnessB3 2 = 13 / 60 ∧
      Function.Injective (blockDegree witnessPi3 witnessB3) ∧
      IsUnit (starBaseMatrix witnessPi3 witnessB3 witnessB3_isSymm) ∧
      IsUnit (bistarBaseMatrix witnessPi3 witnessB3 witnessB3_isSymm) ∧
      (∀ p : SymPair 3,
        (symEigenvector (blockDegree witnessPi3 witnessB3) p ⬝ᵥ
          ((bistarExtEdgeMatrix witnessPi3 witnessB3 witnessB3_isSymm *
            (bistarExtBaseMatrix witnessPi3 witnessB3 witnessB3_isSymm).pinv) *ᵥ
            symEigenvector (blockDegree witnessPi3 witnessB3) p)) /
          (symEigenvector (blockDegree witnessPi3 witnessB3) p ⬝ᵥ
            symEigenvector (blockDegree witnessPi3 witnessB3) p) =
          witnessB3 p.1.1 p.1.2) := by
  have hπpos : ∀ k, 0 < witnessPi3 k := by
    intro k; fin_cases k <;> norm_num [witnessPi3]
  have hπne : ∀ k, witnessPi3 k ≠ 0 := fun k ↦ (hπpos k).ne'
  have hπsum : ∑ k, witnessPi3 k = 1 := by
    simp [Fin.sum_univ_three, witnessPi3]; norm_num
  have hB01 : ∀ i j, witnessB3 i j ∈ Set.Icc (0 : ℝ) 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [witnessB3] <;> norm_num
  have hd0 : blockDegree witnessPi3 witnessB3 0 = 2 / 5 := by
    simp [blockDegree_apply, Fin.sum_univ_three, witnessPi3, witnessB3]; norm_num
  have hd1 : blockDegree witnessPi3 witnessB3 1 = 4 / 15 := by
    simp [blockDegree_apply, Fin.sum_univ_three, witnessPi3, witnessB3]; norm_num
  have hd2 : blockDegree witnessPi3 witnessB3 2 = 13 / 60 := by
    simp [blockDegree_apply, Fin.sum_univ_three, witnessPi3, witnessB3]; norm_num
  have hd_inj : Function.Injective (blockDegree witnessPi3 witnessB3) := by
    intro i j hij
    have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    fin_cases i <;> fin_cases j
    · rfl
    · simp only [Fin.zero_eta, Fin.mk_one] at hij; rw [hd0, hd1] at hij; norm_num at hij
    · simp only [Fin.zero_eta, h2] at hij; rw [hd0, hd2] at hij; norm_num at hij
    · simp only [Fin.zero_eta, Fin.mk_one] at hij; rw [hd1, hd0] at hij; norm_num at hij
    · rfl
    · simp only [Fin.mk_one, h2] at hij; rw [hd1, hd2] at hij; norm_num at hij
    · simp only [Fin.zero_eta, h2] at hij; rw [hd2, hd0] at hij; norm_num at hij
    · simp only [Fin.mk_one, h2] at hij; rw [hd2, hd1] at hij; norm_num at hij
    · rfl
  refine ⟨hπpos, hπsum, witnessB3_isSymm, hB01, hd0, hd1, hd2, hd_inj,
    isUnit_starBaseMatrix witnessB3_isSymm hπne hd_inj,
    isUnit_bistarBaseMatrix witnessB3_isSymm hπne hd_inj,
    fun p ↦ bistarExtPencil_rayleigh_recovery witnessB3_isSymm hπne hd_inj p⟩

end NonVacuityWitnesses

/-! ### Remark 1 Sharpness: Failure without Degree Separation -/

section DegreeSeparationSharpness

/-- Equal-weight `2`-block vector `π = [1/2, 1/2]`. -/
noncomputable def symPi2 : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Symmetric `2`-block SBM connectivity matrix `[[4/5, 1/5], [1/5, 4/5]]`. -/
noncomputable def symB2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![4 / 5, 1 / 5], ![1 / 5, 4 / 5]]

/-- Constant Erdős–Rényi `2`-block connectivity matrix `[[1/2, 1/2], [1/2, 1/2]]`. -/
noncomputable def erB2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]

/-- `symB2` is symmetric. -/
theorem symB2_isSymm : symB2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symB2]

/-- `erB2` is symmetric. -/
theorem erB2_isSymm : erB2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [erB2]

/-- Remark 1 sharpness (`060themethodSubgraphToSBM.tex:232-235`): when blocks are not
degree-separated (e.g. `symB2` vs `erB2` with equal weights `symPi2`, both having constant
block degree `1/2`), both `pencilVandermonde` and `starBaseMatrix` are singular (`det = 0`),
all star and bistar densities coincide identically across all parameters, yet the two SBMs
are not related by any block permutation (and have distinct triangle densities). -/
theorem remark1_sharpness_non_degree_separated_K2 :
    (∀ k, blockDegree symPi2 symB2 k = 1 / 2) ∧
      ¬ Function.Injective (blockDegree symPi2 symB2) ∧
      (pencilVandermonde (blockDegree symPi2 symB2)).det = 0 ∧
      (starBaseMatrix symPi2 symB2 symB2_isSymm).det = 0 ∧
      (∀ r : ℕ, sbmHomDensity symPi2 symB2 symB2_isSymm (starPattern r) =
        sbmHomDensity symPi2 erB2 erB2_isSymm (starPattern r)) ∧
      (∀ a b : ℕ, sbmHomDensity symPi2 symB2 symB2_isSymm (bistarPattern a b) =
        sbmHomDensity symPi2 erB2 erB2_isSymm (bistarPattern a b)) ∧
      (¬ ∃ σ : Equiv.Perm (Fin 2), ∀ i j, erB2 (σ i) (σ j) = symB2 i j) ∧
      sbmHomDensity symPi2 symB2 symB2_isSymm (⊤ : SimpleGraph (Fin 3)) ≠
        sbmHomDensity symPi2 erB2 erB2_isSymm (⊤ : SimpleGraph (Fin 3)) := by
  have hdsym : ∀ k, blockDegree symPi2 symB2 k = 1 / 2 := by
    intro k; fin_cases k <;> simp [blockDegree_apply, Fin.sum_univ_two, symPi2, symB2] <;> norm_num
  have hder : ∀ k, blockDegree symPi2 erB2 k = 1 / 2 := by
    intro k; fin_cases k <;> simp [blockDegree_apply, Fin.sum_univ_two, symPi2, erB2] <;> norm_num
  have hnotinj : ¬ Function.Injective (blockDegree symPi2 symB2) := by
    intro hinj
    have h01 : (0 : Fin 2) = 1 := hinj (by rw [hdsym 0, hdsym 1])
    exact absurd h01 (by decide)
  have hdetV : (pencilVandermonde (blockDegree symPi2 symB2)).det = 0 := by
    by_contra hne
    exact hnotinj ((det_pencilVandermonde_ne_zero_iff (blockDegree symPi2 symB2)).mp hne)
  have hdetC : (starBaseMatrix symPi2 symB2 symB2_isSymm).det = 0 := by
    rw [starBaseMatrix_eq_vandermonde, Matrix.det_mul, Matrix.det_mul, hdetV]
    ring
  have hstars : ∀ r : ℕ, sbmHomDensity symPi2 symB2 symB2_isSymm (starPattern r) =
      sbmHomDensity symPi2 erB2 erB2_isSymm (starPattern r) := by
    intro r
    simp only [sbmHomDensity_starPattern, hdsym, hder]
  have hbistars : ∀ a b : ℕ, sbmHomDensity symPi2 symB2 symB2_isSymm (bistarPattern a b) =
      sbmHomDensity symPi2 erB2 erB2_isSymm (bistarPattern a b) := by
    intro a b
    simp only [sbmHomDensity_bistarPattern, Fin.sum_univ_two]
    rw [hdsym 0, hdsym 1, hder 0, hder 1]
    simp only [symPi2, symB2, erB2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hnoperm : ¬ ∃ σ : Equiv.Perm (Fin 2), ∀ i j, erB2 (σ i) (σ j) = symB2 i j := by
    rintro ⟨σ, hσ⟩
    have h00 := hσ 0 0
    have her : erB2 (σ 0) (σ 0) = 1 / 2 := by
      generalize σ 0 = x; fin_cases x <;> simp [erB2]
    have hsym : symB2 0 0 = 4 / 5 := by simp [symB2]
    rw [her, hsym] at h00
    norm_num at h00
  have htri : sbmHomDensity symPi2 symB2 symB2_isSymm (⊤ : SimpleGraph (Fin 3)) ≠
      sbmHomDensity symPi2 erB2 erB2_isSymm (⊤ : SimpleGraph (Fin 3)) := by
    rw [sbmHomDensity_triangle_eq_twoHop, sbmHomDensity_triangle_eq_twoHop]
    simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, sbmTwoHopMatrix_apply,
      Fin.sum_univ_two, symPi2, symB2, erB2, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  exact ⟨hdsym, hnotinj, hdetV, hdetC, hstars, hbistars, hnoperm, htri⟩

end DegreeSeparationSharpness

end Papers.arxiv_2402_00188
