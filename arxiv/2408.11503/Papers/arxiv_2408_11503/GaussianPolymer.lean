module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Eleutério, R. Vilela Mendes,
   "Brownian and fractional polymers with self-repulsion", arXiv:2408.11503 (v1),
   https://arxiv.org/abs/2408.11503v1, DOI: https://doi.org/10.1063/5.0234625. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11503.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Papers.arxiv_2408_11503.GaussianDeterminant
import Papers.arxiv_2408_11503.StepFactorAndErrata
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Closed-Form Gaussian Polymer Partition Function and Average Squared Length (`arXiv:2408.11503v1`)

Formalizes the discrete white-noise reduction (Section 3, Eqs. `(2.2)`–`(2.8)`), the
inclusion–exclusion expansion of the Gaussian Gibbs weight (Section 4.1, Eqs. `(GF2)`–`(GF3)`), the
closed-form determinant formulas for the partition function and average squared end-to-end length
(Eqs. `(GF5)`–`(GF6)`), and positivity of the Gaussian partition function.

All results are proved strictly under standard Lean axioms.

## Main declarations

- `stdGaussian_polymerConfig_eq_withDensity`, `integral_stdGaussian_eq_unnormalized`,
  `polymerPartition_eq_stdGaussian`, `avgSqLength_eq_stdGaussian` — exact identity between the
  discrete white-noise Gaussian measure `stdGaussian (PolymerConfig L n)` and the Lebesgue density
  `(2π)^{-Ln/2} exp(-(1/2) ‖y‖^2)`, plus equality of Eqs. `(2.2)`–`(2.3)` and Eqs. `(2.7)`–`(2.8)`
  (with `(2π)^{Ln/2}` cancelling in `𝔼[x^2(L)]`).
- `gaussianPartition_eq_polymerPartition`, `gaussianAvgSqLength_eq_avgSqLength` — equality between
  the Gaussian Gibbs factor observables (Eqs. `(GF0)`–`(GF0a)`) and the general potential
  observables specialized to `gaussianPotential β` (Eqs. `(3.4)`, `(3.2)`).
- `gaussianGibbsWeight_eq_sum_powerset`, `gaussianGibbsWeight_eq_one_add_sum_powersetCard` —
  inclusion–exclusion expansions of the pairwise Gaussian Gibbs weight (Eqs. `(GF2)`–`(GF3)`).
- `normalizedGaussianPartition`, `gaussianPartition_pos`, `normalizedGaussianPartition_pos`,
  `gaussianPartition_half_pos`, `normalizedGaussianPartition_eq_sum_powerset`,
  `normalizedGaussianPartition_eq_one_add_sum_powersetCard` — positivity and closed-form determinant
  sum for the normalized partition function (Eq. `(GF6)`).
- `gaussianAvgSqLength_eq_deriv_sum_powerset`,
  `gaussianAvgSqLength_eq_deriv_one_add_sum_powersetCard` — closed-form derivative formula at
  `γ = 0` for `𝔼[x^2(L)]_G` (Eq. `(GF5)` with the spurious `n` factor repaired).

## Source correspondence

- `Poly_repul_F.tex`: Eqs. `(2.2)`–`(2.3)`, `(2.7)`–`(2.8)`,
  `(3.4)`, `(3.2)`, `(GF0)`–`(GF6)`.

## Formalization Notes

- In `Poly_repul_F.tex:581` (Eq. `(GF3)`) and `Poly_repul_F.tex:605` (Eq. `(GF5)`), an extraneous
  spatial-dimension factor `n` multiplies `β^2 ∑ A_{α,α'}` (`e^{-β^2 n ∑ y · A y}` and
  `det(1 - 2Bγ + 2β^2 n ∑ A)^{-1/2}`), whereas Eqs. `(GF2)` and `(GF6)` omit `n`. Because `A_{α,α'}`
  is already block-diagonal across all `n` coordinates (`δ_{ij}` in Eq. `(GF4)`), no extra factor
  `n` arises.
-/

namespace Papers.arxiv_2408_11503

open scoped InnerProductSpace Real
open MeasureTheory

public section

/-! ### Section 3: Discrete White-Noise Measure vs. Unnormalized Gaussian Integrals -/

private lemma stdGaussian_euclideanSpace_eq_withDensity {ι : Type*} [Fintype ι] :
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι) =
      volume.withDensity fun y : EuclideanSpace ℝ ι ↦
        ENNReal.ofReal ((2 * Real.pi) ^ (-((Fintype.card ι : ℝ) / 2)) *
          Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)) := by
  let e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin ι)
  have he_mp : MeasurePreserving e volume volume := e.measurePreserving
  have h1 : ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (Fintype.card ι))) =
      volume.withDensity fun z : EuclideanSpace ℝ (Fin (Fintype.card ι)) ↦
        ENNReal.ofReal (separationDensity (Fintype.card ι) 1 z) := by
    have hmap := map_smul_stdGaussian_eq_withDensity_separationDensity (Fintype.card ι) zero_lt_one
    simpa [one_smul] using hmap
  have hstd_map : ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι) =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (Fintype.card ι)))).map e.symm := by
    simpa using (ProbabilityTheory.stdGaussian_map e.symm).symm
  rw [hstd_map, h1]
  ext s hs
  rw [Measure.map_apply e.symm.continuous.measurable hs,
    withDensity_apply _ (e.symm.continuous.measurable hs), withDensity_apply _ hs]
  have hpre : ⇑e.symm ⁻¹' s = ⇑e '' s := by
    ext z
    constructor
    · intro hz
      exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  rw [hpre, ← he_mp.setLIntegral_comp_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  congr 1
  rw [separationDensity_apply]
  have hnorm : ‖e y‖ = ‖y‖ := e.norm_map y
  rw [hnorm]
  ring_nf

/-- The canonical discrete white-noise measure `stdGaussian (PolymerConfig L n)` equals Lebesgue
measure with density `(2π)^{-Ln/2} exp(-(1/2) ‖y‖^2)` (`Poly_repul_F.tex:297-317`). -/
theorem stdGaussian_polymerConfig_eq_withDensity (L n : ℕ) :
    ProbabilityTheory.stdGaussian (PolymerConfig L n) =
      volume.withDensity fun y : PolymerConfig L n ↦
        ENNReal.ofReal ((2 * Real.pi) ^ (-((L * n : ℕ) : ℝ) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)) := by
  rw [stdGaussian_euclideanSpace_eq_withDensity]
  have hcard : (Fintype.card (Fin L × Fin n) : ℝ) = ((L * n : ℕ) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  simp_rw [hcard, neg_div]

/-- Every integral against the canonical discrete white-noise measure
`stdGaussian (PolymerConfig L n)` equals `(2π)^{-Ln/2}` times the unnormalized Lebesgue integral
with weight `exp(-(1/2) ‖y‖^2)` (`Poly_repul_F.tex:297-317`). -/
theorem integral_stdGaussian_eq_unnormalized (L n : ℕ) (f : PolymerConfig L n → ℝ) :
    ∫ y : PolymerConfig L n, f y ∂(ProbabilityTheory.stdGaussian (PolymerConfig L n)) =
      (2 * Real.pi) ^ (-((L * n : ℕ) : ℝ) / 2) *
        ∫ y : PolymerConfig L n, Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * f y := by
  have hmeas : Measurable fun y : PolymerConfig L n ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-((L * n : ℕ) : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp (Continuous.measurable (by fun_prop))
  have hlt : ∀ᵐ y : PolymerConfig L n ∂volume,
      ENNReal.ofReal ((2 * Real.pi) ^ (-((L * n : ℕ) : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [stdGaussian_polymerConfig_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul hmeas hlt, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hnn : 0 ≤ (2 * Real.pi) ^ (-((L * n : ℕ) : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) :=
    by positivity
  rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_assoc]

/-- Relation between the unnormalized partition function `polymerPartition` (Eq. `(2.8)`) and the
expectation under the discrete white-noise probability measure (Eq. `(2.2)`). -/
theorem polymerPartition_eq_stdGaussian (H : ℝ) (L n : ℕ) (Φ : ℝ → ℝ) :
    polymerPartition H L n Φ =
      (2 * Real.pi) ^ (((L * n : ℕ) : ℝ) / 2) *
        ∫ y : PolymerConfig L n, generalGibbsWeight H L n Φ y
          ∂(ProbabilityTheory.stdGaussian (PolymerConfig L n)) := by
  rw [integral_stdGaussian_eq_unnormalized, ← mul_assoc,
    ← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]
  have hexp : ((L * n : ℕ) : ℝ) / 2 + -((L * n : ℕ) : ℝ) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, one_mul, ← polymerPartition_def]

/-- Exact cancellation of `(2π)^{Ln/2}` between Eqs. `(2.2)`–`(2.3)` and Eqs. `(2.7)`–`(2.8)`:
`avgSqLength` equals the normalized expectation under `stdGaussian (PolymerConfig L n)`
(`Poly_repul_F.tex:316-317`). -/
theorem avgSqLength_eq_stdGaussian (H : ℝ) {L : ℕ} (hL : 0 < L) (n : ℕ) (Φ : ℝ → ℝ) :
    avgSqLength H L n Φ =
      (∫ y : PolymerConfig L n,
        ‖monomerPos H y ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩‖ ^ 2 * generalGibbsWeight H L n Φ y
        ∂(ProbabilityTheory.stdGaussian (PolymerConfig L n))) /
      (∫ y : PolymerConfig L n, generalGibbsWeight H L n Φ y
        ∂(ProbabilityTheory.stdGaussian (PolymerConfig L n))) := by
  rw [avgSqLength_def]
  split_ifs
  rw [integral_stdGaussian_eq_unnormalized, integral_stdGaussian_eq_unnormalized,
    ← polymerPartition_def]
  have hpi : (2 * Real.pi) ^ (-((L * n : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hnum : (∫ y : PolymerConfig L n, Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
      (‖monomerPos H y ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩‖ ^ 2 *
        generalGibbsWeight H L n Φ y)) =
      ∫ y : PolymerConfig L n, Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
        ‖monomerPos H y ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩‖ ^ 2 *
        generalGibbsWeight H L n Φ y := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    ring
  rw [hnum, mul_div_mul_left _ _ hpi]

/-! ### Section 4 & 4.1: Equivalence Between `gaussianPotential` and `gaussianGibbsFactor` -/

private lemma ae_monomerPos_sub_ne_zero_of_pairWeight_ne_zero {H : ℝ} {L n : ℕ} (hn : 0 < n)
    (e : InteractionPair L) (hw : ∃ k : Fin L, pairWeight H L e k ≠ 0) :
    ∀ᵐ y : PolymerConfig L n ∂volume, monomerPos H y e.1.1 - monomerPos H y e.1.2 ≠ 0 := by
  rcases hw with ⟨k₀, hk₀⟩
  let j₀ : Fin n := ⟨0, hn⟩
  let φ : PolymerConfig L n →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ monomerPos H y e.1.1 j₀ - monomerPos H y e.1.2 j₀
      map_add' := fun x y ↦ by
        simp only [monomerPos_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x ↦ by
        simp only [monomerPos_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [← mul_assoc, mul_comm _ c, mul_assoc, ← Finset.mul_sum]
        ring }
  have hker_ne_top : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    let y₀ : PolymerConfig L n :=
      (WithLp.equiv 2 (Fin L × Fin n → ℝ)).symm fun p ↦ if p = (k₀, j₀) then 1 else 0
    have hy₀ : y₀ ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hy₀
    have hval : φ y₀ = pairWeight H L e k₀ := by
      change monomerPos H y₀ e.1.1 j₀ - monomerPos H y₀ e.1.2 j₀ = pairWeight H L e k₀
      simp only [monomerPos_apply, ← Finset.sum_sub_distrib, ← sub_mul, ← pairWeight_def]
      have hterm : ∀ i : Fin L, pairWeight H L e i * y₀ (i, j₀) =
          if i = k₀ then pairWeight H L e k₀ else 0 := by
        intro i
        by_cases hi : i = k₀
        · subst hi; simp [y₀]
        · have hp : (i, j₀) ≠ (k₀, j₀) := fun h ↦ hi (Prod.mk.inj h).1
          simp [y₀, hp, hi]
      simp_rw [hterm]
      simp
    exact hk₀ (hval ▸ hy₀)
  have hnull : volume (LinearMap.ker φ : Set (PolymerConfig L n)) = 0 :=
    MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker φ) hker_ne_top
  rw [ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_) hnull
  simp only [Set.mem_ofPred_eq, Classical.not_not] at hy
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  have hj0 : (monomerPos H y e.1.1 - monomerPos H y e.1.2) j₀ = 0 := by
    rw [hy]; rfl
  simpa [φ, PiLp.sub_apply] using hj0

/-- For Brownian polymers (`H = 1/2`), every ordered pair `e = (α, α')` has a nonzero difference
weight at index `k = α'` (`pairWeight (1/2) L e e.1.2 = -1`). -/
lemma exists_pairWeight_ne_zero_half {L : ℕ} (e : InteractionPair L) :
    ∃ k : Fin L, pairWeight (1 / 2) L e k ≠ 0 := by
  refine ⟨e.1.2, ?_⟩
  rw [pairWeight_def, discreteMolchanKernel_half, discreteMolchanKernel_half]
  have hge : e.1.1.1 + 1 ≤ e.1.2.1 := e.2
  have hlt : e.1.2.1 < e.1.2.1 + 1 := Nat.lt_succ_self _
  rw [brownianDiscreteKernel_of_ge hge, brownianDiscreteKernel_of_lt hlt]
  norm_num

/-- Under non-vanishing pair weights (`∃ k, pairWeight H L e k ≠ 0` for each `e`, which holds
automatically for `H = 1/2`), the Gaussian Gibbs factor `1 - exp(-β^2 ‖z‖^2)` agrees almost
everywhere with `exp(-gaussianPotential β ‖z‖)`, so `gaussianPartition` equals `polymerPartition`
specialized to `gaussianPotential β` (`Poly_repul_F.tex:397-404, 459-464`). -/
theorem gaussianPartition_eq_polymerPartition {H β : ℝ} (hβ : β ≠ 0) {L n : ℕ} (hn : 0 < n)
    (hw : ∀ e : InteractionPair L, ∃ k : Fin L, pairWeight H L e k ≠ 0) :
    gaussianPartition H β L n = polymerPartition H L n (gaussianPotential β) := by
  rw [gaussianPartition_def, polymerPartition_def]
  have hae_all : ∀ᵐ y : PolymerConfig L n ∂volume,
      ∀ e : InteractionPair L, monomerPos H y e.1.1 - monomerPos H y e.1.2 ≠ 0 := by
    rw [ae_all_iff]
    exact fun e ↦ ae_monomerPos_sub_ne_zero_of_pairWeight_ne_zero hn e (hw e)
  refine integral_congr_ae ?_
  filter_upwards [hae_all] with y hy
  congr 1
  rw [gaussianGibbsWeight_def, generalGibbsWeight_def]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  exact gaussianGibbsFactor_eq_exp_neg_gaussianPotential hβ (hy e)

/-- Under non-vanishing pair weights, `gaussianAvgSqLength` equals `avgSqLength` specialized to
`gaussianPotential β` (`Poly_repul_F.tex:450-457`). -/
theorem gaussianAvgSqLength_eq_avgSqLength {H β : ℝ} (hβ : β ≠ 0) {L n : ℕ} (hn : 0 < n)
    (hw : ∀ e : InteractionPair L, ∃ k : Fin L, pairWeight H L e k ≠ 0) :
    gaussianAvgSqLength H β L n = avgSqLength H L n (gaussianPotential β) := by
  rw [gaussianAvgSqLength_def, avgSqLength_def]
  split_ifs with hL
  · rw [gaussianPartition_eq_polymerPartition hβ hn hw]
    congr 1
    have hae_all : ∀ᵐ y : PolymerConfig L n ∂volume,
        ∀ e : InteractionPair L, monomerPos H y e.1.1 - monomerPos H y e.1.2 ≠ 0 := by
      rw [ae_all_iff]
      exact fun e ↦ ae_monomerPos_sub_ne_zero_of_pairWeight_ne_zero hn e (hw e)
    refine integral_congr_ae ?_
    filter_upwards [hae_all] with y hy
    congr 1
    rw [gaussianGibbsWeight_def, generalGibbsWeight_def]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    exact gaussianGibbsFactor_eq_exp_neg_gaussianPotential hβ (hy e)
  · rfl

/-! ### Section 4.1: Inclusion–Exclusion Expansion & Closed-Form Determinant Formulas -/

/-- Normalized Gaussian partition function `(2π)^{-Ln/2} Z_G` (matching Eq. `(GF6)` after
discarding the `(2π)^{Ln/2}` prefactor as stated at `Poly_repul_F.tex:316-317, 610-616`). -/
noncomputable def normalizedGaussianPartition (H β : ℝ) (L n : ℕ) : ℝ :=
  (2 * Real.pi) ^ (-((L * n : ℕ) : ℝ) / 2) * gaussianPartition H β L n

theorem normalizedGaussianPartition_def (H β : ℝ) (L n : ℕ) :
    normalizedGaussianPartition H β L n =
      (2 * Real.pi) ^ (-((L * n : ℕ) : ℝ) / 2) * gaussianPartition H β L n := by
  rw [normalizedGaussianPartition]

/-- `normalizedGaussianPartition` equals the expectation of `gaussianGibbsWeight` under the
standard Gaussian white-noise measure `stdGaussian (PolymerConfig L n)`. -/
theorem normalizedGaussianPartition_eq_stdGaussian (H β : ℝ) (L n : ℕ) :
    normalizedGaussianPartition H β L n =
      ∫ y : PolymerConfig L n, gaussianGibbsWeight H β L n y
        ∂(ProbabilityTheory.stdGaussian (PolymerConfig L n)) := by
  rw [integral_stdGaussian_eq_unnormalized, ← gaussianPartition_def,
    ← normalizedGaussianPartition_def]

private lemma sum_powerset_eq_zero_add_sum_powersetCard {L : ℕ}
    (f : Finset (InteractionPair L) → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (InteractionPair L)).powerset, f S =
      f ∅ + ∑ p ∈ Finset.Icc 1 (L * (L - 1) / 2),
        ∑ S ∈ (Finset.univ : Finset (InteractionPair L)).powersetCard p, f S := by
  classical
  rw [Finset.powerset_card_biUnion,
    Finset.sum_biUnion (fun i _ j _ hij ↦ Finset.disjoint_powersetCard_of_ne hij _ _),
    Finset.card_univ, card_interactionPair]
  set M := L * (L - 1) / 2
  have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext p
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp [Finset.powersetCard_zero]

/-- Inclusion–exclusion expansion of `gaussianGibbsWeight` over all subsets `S` of interaction
pairs (Eqs. `(GF2)`–`(GF3)` with the erroneous factor `n` in Eq. `(GF3)` omitted). -/
theorem gaussianGibbsWeight_eq_sum_powerset (H β : ℝ) (L n : ℕ) (y : PolymerConfig L n) :
    gaussianGibbsWeight H β L n y =
      ∑ S ∈ (Finset.univ : Finset (InteractionPair L)).powerset,
        (-1 : ℝ) ^ S.card *
          Real.exp (-β ^ 2 * ∑ e ∈ S, ⟪y, Matrix.toEuclideanLin (pairMatrix H L n e) y⟫_ℝ) := by
  classical
  rw [gaussianGibbsWeight_def]
  have hfac : ∀ e : InteractionPair L,
      gaussianGibbsFactor β (monomerPos H y e.1.1 - monomerPos H y e.1.2) =
        1 - Real.exp (-β ^ 2 * ⟪y, Matrix.toEuclideanLin (pairMatrix H L n e) y⟫_ℝ) := by
    intro e
    rw [gaussianGibbsFactor_def, inner_pairMatrix_eq_norm_sq]
  simp_rw [hfac]
  rw [Finset.prod_sub (fun _ ↦ (1 : ℝ))
    (fun e ↦ Real.exp (-β ^ 2 * ⟪y, Matrix.toEuclideanLin (pairMatrix H L n e) y⟫_ℝ)) Finset.univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_const_one, mul_one, ← Real.exp_sum, Finset.mul_sum]

/-- Stratified inclusion–exclusion expansion of `gaussianGibbsWeight` grouped by subset size
`1 ≤ p ≤ M = L(L - 1)/2`, matching the `1 + ∑_{p=1}^M (-1)^p ∑_{|S|=p} ...` form of Eq. `(GF2)`. -/
theorem gaussianGibbsWeight_eq_one_add_sum_powersetCard (H β : ℝ) (L n : ℕ)
    (y : PolymerConfig L n) :
    gaussianGibbsWeight H β L n y =
      1 + ∑ p ∈ Finset.Icc 1 (L * (L - 1) / 2),
        (-1 : ℝ) ^ p *
          ∑ S ∈ (Finset.univ : Finset (InteractionPair L)).powersetCard p,
            Real.exp (-β ^ 2 * ∑ e ∈ S, ⟪y, Matrix.toEuclideanLin (pairMatrix H L n e) y⟫_ℝ) := by
  rw [gaussianGibbsWeight_eq_sum_powerset, sum_powerset_eq_zero_add_sum_powersetCard]
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.sum_empty, mul_zero, Real.exp_zero]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [(Finset.mem_powersetCard.mp hS).2]

private lemma inner_one_add_two_sq_sum_pairMatrix (H β : ℝ) {L n : ℕ}
    (S : Finset (InteractionPair L)) (y : PolymerConfig L n) :
    -(1 / 2 : ℝ) * ‖y‖ ^ 2 +
        (-β ^ 2 * ∑ e ∈ S, ⟪y, Matrix.toEuclideanLin (pairMatrix H L n e) y⟫_ℝ) =
      -(1 / 2 : ℝ) *
        ⟪y, Matrix.toEuclideanLin (1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e) y⟫_ℝ := by
  have hlin1 : Matrix.toEuclideanLin (1 : Matrix (Fin L × Fin n) (Fin L × Fin n) ℝ) y = y := by
    ext p
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    simp [Matrix.toEuclideanCLM]
  have hlin : Matrix.toEuclideanLin (1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e) y =
      y + (2 * β ^ 2) • ∑ e ∈ S, Matrix.toEuclideanLin (pairMatrix H L n e) y := by
    simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, hlin1]
  rw [hlin, inner_add_right, real_inner_self_eq_norm_sq, inner_smul_right, inner_sum]
  ring

private lemma integrable_exp_neg_half_norm_sq_polymer (L n : ℕ) :
    Integrable fun y : PolymerConfig L n ↦ Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) := by
  let iso := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (Fin L × Fin n))
  have hmp : MeasurePreserving iso volume volume := iso.measurePreserving
  have heq : (fun y : PolymerConfig L n ↦ Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)) =
      fun y ↦ (2 * Real.pi) ^ (((L * n : ℕ) : ℝ) / 2) *
        separationDensity (Fintype.card (Fin L × Fin n)) 1 (iso y) := by
    ext y
    rw [separationDensity_apply, iso.norm_map y, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    simp only [one_pow, mul_one, ← mul_assoc, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]
    have hexp0 : ((L * n : ℕ) : ℝ) / 2 + -((L * n : ℕ) : ℝ) / 2 = 0 := by ring
    rw [hexp0, Real.rpow_zero, one_mul]
    ring_nf
  rw [heq]
  exact ((hmp.integrable_comp_emb iso.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr
    (integrable_separationDensity _ zero_lt_one)).const_mul _

private lemma integrable_exp_neg_half_inner_pairMatrix_subset (H β : ℝ) (L n : ℕ)
    (S : Finset (InteractionPair L)) :
    Integrable fun y : PolymerConfig L n ↦
      Real.exp (-(1 / 2 : ℝ) *
        ⟪y, Matrix.toEuclideanLin (1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e) y⟫_ℝ) := by
  refine (integrable_exp_neg_half_norm_sq_polymer L n).mono'
    (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall fun y ↦ ?_)
  · simp_rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    fun_prop
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← inner_one_add_two_sq_sum_pairMatrix]
    apply Real.exp_le_exp.mpr
    have hnn : 0 ≤ β ^ 2 * ∑ e ∈ S, ⟪y, Matrix.toEuclideanLin (pairMatrix H L n e) y⟫_ℝ := by
      refine mul_nonneg (sq_nonneg β) (Finset.sum_nonneg fun e _ ↦ ?_)
      rw [inner_pairMatrix_eq_norm_sq]
      positivity
    linarith

/-- Closed-form determinant sum for the unnormalized Gaussian partition function `gaussianPartition`
over the powerset of interaction pairs (unnormalized form of Eq. `(GF6)`). -/
theorem gaussianPartition_eq_sum_powerset (H β : ℝ) (L n : ℕ) :
    gaussianPartition H β L n =
      (2 * Real.pi) ^ (((L * n : ℕ) : ℝ) / 2) *
        ∑ S ∈ (Finset.univ : Finset (InteractionPair L)).powerset,
          (-1 : ℝ) ^ S.card *
            (1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e).det ^ (-(1 / 2 : ℝ)) := by
  classical
  rw [gaussianPartition_def]
  have hexp_sum : (fun y : PolymerConfig L n ↦
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * gaussianGibbsWeight H β L n y) =
      fun y ↦ ∑ S ∈ (Finset.univ : Finset (InteractionPair L)).powerset,
        (-1 : ℝ) ^ S.card *
          Real.exp (-(1 / 2 : ℝ) *
            ⟪y, Matrix.toEuclideanLin (1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e) y⟫_ℝ) := by
    ext y
    rw [gaussianGibbsWeight_eq_sum_powerset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hmul : Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * ((-1 : ℝ) ^ S.card *
        Real.exp (-β ^ 2 * ∑ e ∈ S, ⟪y, Matrix.toEuclideanLin (pairMatrix H L n e) y⟫_ℝ)) =
        (-1 : ℝ) ^ S.card * (Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
        Real.exp (-β ^ 2 * ∑ e ∈ S, ⟪y, Matrix.toEuclideanLin (pairMatrix H L n e) y⟫_ℝ)) := by
      ring
    rw [hmul, ← Real.exp_add, inner_one_add_two_sq_sum_pairMatrix]
  rw [hexp_sum, MeasureTheory.integral_finsetSum _ (fun S _ ↦
    (integrable_exp_neg_half_inner_pairMatrix_subset H β L n S).const_mul _)]
  simp_rw [MeasureTheory.integral_const_mul]
  have hdet : ∀ S : Finset (InteractionPair L),
      ∫ y : PolymerConfig L n,
        Real.exp (-(1 / 2 : ℝ) *
          ⟪y, Matrix.toEuclideanLin (1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e) y⟫_ℝ) =
      (2 * Real.pi) ^ (((L * n : ℕ) : ℝ) / 2) *
        (1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e).det ^ (-(1 / 2 : ℝ)) := by
    intro S
    rw [integral_exp_neg_half_inner_posDef (posDef_one_add_two_mul_sq_sum_pairMatrix H β L n S),
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  simp_rw [hdet]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  ring

/-- Closed-form determinant sum for `normalizedGaussianPartition` over the powerset of
interaction pairs. -/
theorem normalizedGaussianPartition_eq_sum_powerset (H β : ℝ) (L n : ℕ) :
    normalizedGaussianPartition H β L n =
      ∑ S ∈ (Finset.univ : Finset (InteractionPair L)).powerset,
        (-1 : ℝ) ^ S.card *
          (1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e).det ^ (-(1 / 2 : ℝ)) := by
  rw [normalizedGaussianPartition_def, gaussianPartition_eq_sum_powerset, ← mul_assoc,
    ← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]
  have hexp0 : -((L * n : ℕ) : ℝ) / 2 + ((L * n : ℕ) : ℝ) / 2 = 0 := by ring
  rw [hexp0, Real.rpow_zero, one_mul]

/-- Exact closed-form partition function `Z` grouped by interaction-pair cardinality `1 ≤ p ≤ M`,
formalizing Eq. `(GF6)` (`Poly_repul_F.tex:610-616`). -/
theorem normalizedGaussianPartition_eq_one_add_sum_powersetCard (H β : ℝ) (L n : ℕ) :
    normalizedGaussianPartition H β L n =
      1 + ∑ p ∈ Finset.Icc 1 (L * (L - 1) / 2),
        (-1 : ℝ) ^ p *
          ∑ S ∈ (Finset.univ : Finset (InteractionPair L)).powersetCard p,
            (1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e).det ^ (-(1 / 2 : ℝ)) := by
  rw [normalizedGaussianPartition_eq_sum_powerset, sum_powerset_eq_zero_add_sum_powersetCard]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_powersetCard.mp hS).2]

/-! ### Positivity of the Gaussian Partition Function -/

lemma gaussianGibbsWeight_nonneg (H β : ℝ) (L n : ℕ) (y : PolymerConfig L n) :
    0 ≤ gaussianGibbsWeight H β L n y := by
  rw [gaussianGibbsWeight_def]
  exact Finset.prod_nonneg fun e _ ↦ gaussianGibbsFactor_nonneg β _

lemma gaussianGibbsWeight_le_one (H β : ℝ) (L n : ℕ) (y : PolymerConfig L n) :
    gaussianGibbsWeight H β L n y ≤ 1 := by
  rw [gaussianGibbsWeight_def]
  exact Finset.prod_le_one₀ (fun e _ ↦ gaussianGibbsFactor_nonneg β _)
    (fun e _ ↦ gaussianGibbsFactor_le_one β _)

/-- Positivity of `gaussianPartition H β L n` whenever `β ≠ 0`, `n ≥ 1`, and every ordered monomer
pair has a non-vanishing difference weight (`Poly_repul_F.tex:459-464`). -/
theorem gaussianPartition_pos {H β : ℝ} (hβ : β ≠ 0) {L n : ℕ} (hn : 0 < n)
    (hw : ∀ e : InteractionPair L, ∃ k : Fin L, pairWeight H L e k ≠ 0) :
    0 < gaussianPartition H β L n := by
  rw [gaussianPartition_def]
  have hint : Integrable fun y : PolymerConfig L n ↦
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * gaussianGibbsWeight H β L n y := by
    refine (integrable_exp_neg_half_norm_sq_polymer L n).mono' ?_ ?_
    · refine (Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Continuous.aestronglyMeasurable ?_)
      have hfn : gaussianGibbsWeight H β L n = fun y : PolymerConfig L n ↦
          ∏ e : InteractionPair L,
            gaussianGibbsFactor β (monomerPos H y e.1.1 - monomerPos H y e.1.2) :=
        funext (gaussianGibbsWeight_def H β L n)
      rw [hfn]
      simp_rw [gaussianGibbsFactor_def]
      have hcont_e : ∀ e : InteractionPair L, Continuous fun y : PolymerConfig L n ↦
          1 - Real.exp (-β ^ 2 * ‖monomerPos H y e.1.1 - monomerPos H y e.1.2‖ ^ 2) := by
        intro e
        have hpos : Continuous fun y : PolymerConfig L n ↦
            monomerPos H y e.1.1 - monomerPos H y e.1.2 :=
          (continuous_monomerPos H L n e.1.1).sub (continuous_monomerPos H L n e.1.2)
        exact continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul (hpos.norm.pow 2)))
      fun_prop
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
        (gaussianGibbsWeight_nonneg H β L n y))]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (gaussianGibbsWeight_le_one H β L n y)
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun y ↦
      mul_nonneg (Real.exp_nonneg _) (gaussianGibbsWeight_nonneg H β L n y)) hint]
  have hae_pos : ∀ᵐ y : PolymerConfig L n ∂volume,
      y ∈ Function.support fun z : PolymerConfig L n ↦
        Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) * gaussianGibbsWeight H β L n z := by
    have hae_all : ∀ᵐ y : PolymerConfig L n ∂volume,
        ∀ e : InteractionPair L, monomerPos H y e.1.1 - monomerPos H y e.1.2 ≠ 0 := by
      rw [ae_all_iff]
      exact fun e ↦ ae_monomerPos_sub_ne_zero_of_pairWeight_ne_zero hn e (hw e)
    filter_upwards [hae_all] with y hy
    rw [Function.mem_support, ne_eq, mul_eq_zero, not_or]
    refine ⟨(Real.exp_pos _).ne', ?_⟩
    rw [gaussianGibbsWeight_def, Finset.prod_eq_zero_iff]
    push Not
    intro e _
    rw [gaussianGibbsFactor_def, sub_ne_zero, ne_comm, ne_eq, Real.exp_eq_one_iff]
    have hnorm_pos : 0 < ‖monomerPos H y e.1.1 - monomerPos H y e.1.2‖ :=
      norm_pos_iff.mpr (hy e)
    have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
    nlinarith [sq_pos_of_pos hnorm_pos]
  rw [ae_iff] at hae_pos
  have hcompl : volume (Function.support fun z : PolymerConfig L n ↦
      Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) * gaussianGibbsWeight H β L n z)ᶜ = 0 := hae_pos
  have huniv : volume (Set.univ : Set (PolymerConfig L n)) ≠ 0 :=
    isOpen_univ.measure_ne_zero volume Set.univ_nonempty
  by_contra hle
  rw [not_lt, nonpos_iff_eq_zero] at hle
  apply huniv
  have hsub : (Set.univ : Set (PolymerConfig L n)) ⊆
      (Function.support fun z : PolymerConfig L n ↦
        Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) * gaussianGibbsWeight H β L n z) ∪
      (Function.support fun z : PolymerConfig L n ↦
        Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) * gaussianGibbsWeight H β L n z)ᶜ :=
    fun y _ ↦ Classical.em _
  exact measure_mono_null hsub (measure_union_null hle hcompl)

/-- Unconditional positivity of the Brownian (`H = 1/2`) Gaussian partition function for all
`β ≠ 0`, `L ≥ 0`, and `n ≥ 1`. -/
theorem gaussianPartition_half_pos {β : ℝ} (hβ : β ≠ 0) (L : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < gaussianPartition (1 / 2) β L n :=
  gaussianPartition_pos hβ hn fun e ↦ exists_pairWeight_ne_zero_half e

theorem normalizedGaussianPartition_pos {H β : ℝ} (hβ : β ≠ 0) {L n : ℕ} (hn : 0 < n)
    (hw : ∀ e : InteractionPair L, ∃ k : Fin L, pairWeight H L e k ≠ 0) :
    0 < normalizedGaussianPartition H β L n := by
  rw [normalizedGaussianPartition_def]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (gaussianPartition_pos hβ hn hw)

/-! ### Section 4.1: Generating-Function Derivative Formula for `𝔼[x^2(L)]_G` (Eq. `(GF5)`) -/

/-- Generating function `𝒵_G(γ)` obtained by perturbing each subset matrix
`1 + 2 β^2 ∑_{e ∈ S} A_e` by `-2 γ B`, whose derivative at `γ = 0` gives the numerator of
`𝔼[x^2(L)]_G` in Eq. `(GF5)`. -/
noncomputable def gaussianGeneratingFn (H β : ℝ) (L n : ℕ) (γ : ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (InteractionPair L)).powerset,
    (-1 : ℝ) ^ S.card *
      ((1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e) -
        (2 * γ) • endToEndMatrix H L n).det ^ (-(1 / 2 : ℝ))

theorem gaussianGeneratingFn_def (H β : ℝ) (L n : ℕ) (γ : ℝ) :
    gaussianGeneratingFn H β L n γ =
      ∑ S ∈ (Finset.univ : Finset (InteractionPair L)).powerset,
        (-1 : ℝ) ^ S.card *
          ((1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e) -
            (2 * γ) • endToEndMatrix H L n).det ^ (-(1 / 2 : ℝ)) := by
  rw [gaussianGeneratingFn]

/-- Stratified form of `gaussianGeneratingFn` matching the `det(1 - 2 B γ)^{-1/2} + ∑_{p=1}^M
(-1)^p ∑_{|S|=p} det(1 - 2 B γ + 2 β^2 ∑_{e ∈ S} A_e)^{-1/2}` expansion of Eq. `(GF5)`. -/
theorem gaussianGeneratingFn_eq_det_add_sum_powersetCard (H β : ℝ) (L n : ℕ) (γ : ℝ) :
    gaussianGeneratingFn H β L n γ =
      (1 - (2 * γ) • endToEndMatrix H L n).det ^ (-(1 / 2 : ℝ)) +
        ∑ p ∈ Finset.Icc 1 (L * (L - 1) / 2),
          (-1 : ℝ) ^ p *
            ∑ S ∈ (Finset.univ : Finset (InteractionPair L)).powersetCard p,
              ((1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e) -
                (2 * γ) • endToEndMatrix H L n).det ^ (-(1 / 2 : ℝ)) := by
  rw [gaussianGeneratingFn_def, sum_powerset_eq_zero_add_sum_powersetCard]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_powersetCard.mp hS).2]

private lemma integrable_inner_endToEnd_mul_exp_neg_half_inner_subset (H β : ℝ) (L n : ℕ)
    (S : Finset (InteractionPair L)) :
    Integrable fun y : PolymerConfig L n ↦
      ⟪y, Matrix.toEuclideanLin (endToEndMatrix H L n) y⟫_ℝ *
        Real.exp (-(1 / 2 : ℝ) *
          ⟪y, Matrix.toEuclideanLin (1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e) y⟫_ℝ) :=
  integrable_inner_mul_exp_neg_half_inner_posDef
    (posDef_one_add_two_mul_sq_sum_pairMatrix H β L n S) (endToEndMatrix H L n)

/-- Closed-form derivative formula for the average squared end-to-end length `𝔼[x^2(L)]_G`
over the powerset of interaction pairs (Eq. `(GF5)` with the extraneous `n` factor repaired). -/
theorem gaussianAvgSqLength_eq_deriv_sum_powerset (H β : ℝ) {L : ℕ} (hL : 0 < L) (n : ℕ) :
    gaussianAvgSqLength H β L n =
      deriv (gaussianGeneratingFn H β L n) 0 / normalizedGaussianPartition H β L n := by
  classical
  have hderiv : deriv (gaussianGeneratingFn H β L n) 0 =
      (2 * Real.pi) ^ (-((L * n : ℕ) : ℝ) / 2) *
        ∫ y : PolymerConfig L n,
          Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
            ‖monomerPos H y ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩‖ ^ 2 *
            gaussianGibbsWeight H β L n y := by
    have hfn : gaussianGeneratingFn H β L n = fun γ : ℝ ↦
        ∑ S ∈ (Finset.univ : Finset (InteractionPair L)).powerset,
          (-1 : ℝ) ^ S.card *
            ((1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e) -
              (2 * γ) • endToEndMatrix H L n).det ^ (-(1 / 2 : ℝ)) :=
      funext (gaussianGeneratingFn_def H β L n)
    rw [hfn, deriv_sum_const_mul_det_sub_two_smul_rpow_neg_half
      (Finset.univ : Finset (InteractionPair L)).powerset
      (fun S ↦ (-1 : ℝ) ^ S.card)
      (fun S ↦ 1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e)
      (fun S _ ↦ posDef_one_add_two_mul_sq_sum_pairMatrix H β L n S)
      (isHermitian_endToEndMatrix H L n)]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hfactor : ∀ S ∈ (Finset.univ : Finset (InteractionPair L)).powerset,
        (-1 : ℝ) ^ S.card * ((2 * Real.pi) ^ (-(((L * n : ℕ) : ℝ) / 2)) *
          ∫ y : PolymerConfig L n,
            ⟪y, Matrix.toEuclideanLin (endToEndMatrix H L n) y⟫_ℝ *
              Real.exp (-(1 / 2 : ℝ) *
                ⟪y, Matrix.toEuclideanLin (1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e) y⟫_ℝ)) =
        (2 * Real.pi) ^ (-((L * n : ℕ) : ℝ) / 2) *
          ((-1 : ℝ) ^ S.card *
            ∫ y : PolymerConfig L n,
              ⟪y, Matrix.toEuclideanLin (endToEndMatrix H L n) y⟫_ℝ *
                Real.exp (-(1 / 2 : ℝ) *
                  ⟪y, Matrix.toEuclideanLin
                    (1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e) y⟫_ℝ)) := by
      intro S _
      have hexp : -(((L * n : ℕ) : ℝ) / 2) = -((L * n : ℕ) : ℝ) / 2 := by ring
      rw [hexp]
      ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    congr 1
    simp_rw [← MeasureTheory.integral_const_mul]
    rw [← MeasureTheory.integral_finsetSum _ (fun S _ ↦
      (integrable_inner_endToEnd_mul_exp_neg_half_inner_subset H β L n S).const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [gaussianGibbsWeight_eq_sum_powerset, ← inner_endToEndMatrix_eq_norm_sq H hL,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hmul : Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
        ⟪y, Matrix.toEuclideanLin (endToEndMatrix H L n) y⟫_ℝ *
        ((-1 : ℝ) ^ S.card *
          Real.exp (-β ^ 2 * ∑ e ∈ S, ⟪y, Matrix.toEuclideanLin (pairMatrix H L n e) y⟫_ℝ)) =
        (-1 : ℝ) ^ S.card * (⟪y, Matrix.toEuclideanLin (endToEndMatrix H L n) y⟫_ℝ *
          (Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
            Real.exp (-β ^ 2 * ∑ e ∈ S, ⟪y, Matrix.toEuclideanLin (pairMatrix H L n e) y⟫_ℝ))) := by
      ring
    rw [hmul, ← Real.exp_add, inner_one_add_two_sq_sum_pairMatrix]
  rw [gaussianAvgSqLength_def]
  split_ifs
  rw [hderiv, normalizedGaussianPartition_def]
  have hpi : (2 * Real.pi) ^ (-((L * n : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [mul_div_mul_left _ _ hpi]

/-- Closed-form stratified derivative formula for `𝔼[x^2(L)]_G`, matching Eq. `(GF5)`
(`Poly_repul_F.tex:599-608`, with the extraneous factor `n` removed). -/
theorem gaussianAvgSqLength_eq_deriv_one_add_sum_powersetCard (H β : ℝ) {L : ℕ} (hL : 0 < L)
    (n : ℕ) :
    gaussianAvgSqLength H β L n =
      deriv (fun γ : ℝ ↦
        (1 - (2 * γ) • endToEndMatrix H L n).det ^ (-(1 / 2 : ℝ)) +
          ∑ p ∈ Finset.Icc 1 (L * (L - 1) / 2),
            (-1 : ℝ) ^ p *
              ∑ S ∈ (Finset.univ : Finset (InteractionPair L)).powersetCard p,
                ((1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e) -
                  (2 * γ) • endToEndMatrix H L n).det ^ (-(1 / 2 : ℝ))) 0 /
        normalizedGaussianPartition H β L n := by
  have hfn : gaussianGeneratingFn H β L n = fun γ : ℝ ↦
      (1 - (2 * γ) • endToEndMatrix H L n).det ^ (-(1 / 2 : ℝ)) +
        ∑ p ∈ Finset.Icc 1 (L * (L - 1) / 2),
          (-1 : ℝ) ^ p *
            ∑ S ∈ (Finset.univ : Finset (InteractionPair L)).powersetCard p,
              ((1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e) -
                (2 * γ) • endToEndMatrix H L n).det ^ (-(1 / 2 : ℝ)) :=
    funext (gaussianGeneratingFn_eq_det_add_sum_powersetCard H β L n)
  rw [gaussianAvgSqLength_eq_deriv_sum_powerset H β hL n, hfn]

end

end Papers.arxiv_2408_11503
