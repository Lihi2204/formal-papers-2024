module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryeh Kontorovich, "On the tensorization of
   the variational distance", arXiv:2409.10368, https://arxiv.org/abs/2409.10368, DOI:
   https://doi.org/10.1214/25-ecp680. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.ProductTV
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Product-Measure Total-Variation and Symmetrized Bernoulli Definitions

Core definitions and elementary API for the marginal total-variation vector of two product-measure
families, finite product Bernoulli distributions on `ι → Fin 2`, and the symmetrized Bernoulli
parameters used in total-variation tensorization lower bounds (`arXiv:2409.10368`).

## Main declarations

* `Papers.arxiv_2409_10368.marginalTvSeq`, `Papers.arxiv_2409_10368.marginalTvSeq_def`,
  `Papers.arxiv_2409_10368.marginalTvSeq_ofLp`, `Papers.arxiv_2409_10368.marginalTvSeq_comm`,
  `Papers.arxiv_2409_10368.marginalTvSeq_self`, `Papers.arxiv_2409_10368.marginalTvSeq_nonneg`:
  Euclidean marginal total-variation sequence `(probTvDist (P i) (Q i))_i` over an arbitrary
  index type `ι`, with coordinatewise evaluation, symmetry, self-vanishing, and nonnegativity.
* `Papers.arxiv_2409_10368.norm_marginalTvSeq_sq`,
  `Papers.arxiv_2409_10368.norm_marginalTvSeq_eq`,
  `Papers.arxiv_2409_10368.norm_toLp_one_marginalTvSeq`,
  `Papers.arxiv_2409_10368.probTvDist_le_norm_toLp_top_marginalTvSeq`,
  `Papers.arxiv_2409_10368.norm_toLp_top_marginalTvSeq_le`:
  `ℓ²`, `ℓ¹`, and `ℓ∞` norm identities and bounds for `marginalTvSeq` over a finite index type
  `[Fintype ι]`.
* `Papers.arxiv_2409_10368.bernoulliProductMeasure`,
  `Papers.arxiv_2409_10368.bernoulliProductMeasure_def`,
  `Papers.arxiv_2409_10368.instIsProbabilityMeasureBernoulliProductMeasure`,
  `Papers.arxiv_2409_10368.bernoulliMeasure_fin2_real_one`,
  `Papers.arxiv_2409_10368.bernoulliMeasure_fin2_real_zero`,
  `Papers.arxiv_2409_10368.bernoulliMeasure_fin2_real_singleton`,
  `Papers.arxiv_2409_10368.bernoulliProductMeasure_real_singleton`,
  `Papers.arxiv_2409_10368.probTvDist_bernoulliMeasure_fin2`,
  `Papers.arxiv_2409_10368.marginalTvSeq_bernoulli`:
  finite product Bernoulli measure on `ι → Fin 2` with `1`-mass `p i` and `0`-mass `1 - p i`,
  singleton real-measure formulas, binary Bernoulli total-variation distance `|p - q|`, and
  identification of the marginal TV sequence of Bernoulli families.
* `Papers.arxiv_2409_10368.symmetrizedGamma`, `Papers.arxiv_2409_10368.symmetrizedGamma_def`,
  `Papers.arxiv_2409_10368.symmetrizedGamma_coe`,
  `Papers.arxiv_2409_10368.symmetrizedGamma_comm`,
  `Papers.arxiv_2409_10368.symmetrizedGamma_self`,
  `Papers.arxiv_2409_10368.symmetrizedUpperParam`,
  `Papers.arxiv_2409_10368.symmetrizedUpperParam_def`,
  `Papers.arxiv_2409_10368.symmetrizedUpperParam_coe`,
  `Papers.arxiv_2409_10368.symmetrizedUpperParam_self`,
  `Papers.arxiv_2409_10368.symmetrizedLowerParam`,
  `Papers.arxiv_2409_10368.symmetrizedLowerParam_def`,
  `Papers.arxiv_2409_10368.symmetrizedLowerParam_coe`,
  `Papers.arxiv_2409_10368.symmetrizedLowerParam_self`,
  `Papers.arxiv_2409_10368.symmetrizedGamma_symm_symm`,
  `Papers.arxiv_2409_10368.symmetrizedLowerParam_eq_symm`,
  `Papers.arxiv_2409_10368.symmetrizedUpperParam_sub_symmetrizedLowerParam`,
  `Papers.arxiv_2409_10368.symmetrizedUpperParam_add_symmetrizedLowerParam`,
  `Papers.arxiv_2409_10368.half_le_symmetrizedUpperParam`,
  `Papers.arxiv_2409_10368.symmetrizedLowerParam_le_half`,
  `Papers.arxiv_2409_10368.symmetrizedGamma_eq_one_iff`,
  `Papers.arxiv_2409_10368.symmetrizedUpperParam_lt_one_iff`,
  `Papers.arxiv_2409_10368.symmetrizedLowerParam_pos_iff`:
  symmetrized Bernoulli bias `γ̂ = |p - q| / (1 + |p + q - 1|)` and conjugate parameters
  `p̂ = 1/2 + γ̂/2`, `q̂ = 1/2 - γ̂/2` in `unitInterval`, with symmetry, algebraic, and boundary
  characterizations.

## Source correspondence

In `ell2tv-arxiv.tex` (`arXiv:2409.10368`):
* `\label{eq:berp}`: `bernoulliProductMeasure`, `bernoulliProductMeasure_def`,
  `instIsProbabilityMeasureBernoulliProductMeasure`, `bernoulliMeasure_fin2_real_one`,
  `bernoulliMeasure_fin2_real_zero`, `bernoulliMeasure_fin2_real_singleton`,
  `bernoulliProductMeasure_real_singleton`, `probTvDist_bernoulliMeasure_fin2`,
  `marginalTvSeq_bernoulli`.
* `\label{eq:mtv}`: `marginalTvSeq`, `marginalTvSeq_def`, `marginalTvSeq_ofLp`,
  `marginalTvSeq_comm`, `marginalTvSeq_self`, `marginalTvSeq_nonneg`, `norm_marginalTvSeq_sq`,
  `norm_marginalTvSeq_eq`, `norm_toLp_one_marginalTvSeq`,
  `probTvDist_le_norm_toLp_top_marginalTvSeq`, `norm_toLp_top_marginalTvSeq_le`.
* `\label{eq:gpq}`: `symmetrizedGamma`, `symmetrizedGamma_def`, `symmetrizedGamma_coe`,
  `symmetrizedGamma_comm`, `symmetrizedGamma_self`, `symmetrizedUpperParam`,
  `symmetrizedUpperParam_def`, `symmetrizedUpperParam_coe`, `symmetrizedUpperParam_self`,
  `symmetrizedLowerParam`, `symmetrizedLowerParam_def`, `symmetrizedLowerParam_coe`,
  `symmetrizedLowerParam_self`, `symmetrizedGamma_symm_symm`, `symmetrizedLowerParam_eq_symm`,
  `symmetrizedUpperParam_sub_symmetrizedLowerParam`,
  `symmetrizedUpperParam_add_symmetrizedLowerParam`, `half_le_symmetrizedUpperParam`,
  `symmetrizedLowerParam_le_half`, `symmetrizedGamma_eq_one_iff`,
  `symmetrizedUpperParam_lt_one_iff`, `symmetrizedLowerParam_pos_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_10368

open MeasureTheory ProbabilityTheory Set

/-! ### Marginal total-variation sequence -/

section MarginalTV

/-- **Marginal total-variation sequence** of two indexed families of measures `P` and `Q`: the
vector in `EuclideanSpace ℝ ι` whose `i`-th coordinate is `probTvDist (P i) (Q i)`. -/
noncomputable def marginalTvSeq {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P Q : ∀ i, Measure (Ω i)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ probTvDist (P i) (Q i)

/-- Definitional unfolding of `marginalTvSeq`. -/
theorem marginalTvSeq_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P Q : ∀ i, Measure (Ω i)) :
    marginalTvSeq P Q = WithLp.toLp 2 fun i ↦ probTvDist (P i) (Q i) := by
  rfl

/-- Coordinatewise evaluation of `marginalTvSeq`. -/
@[simp, grind =] theorem marginalTvSeq_ofLp {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P Q : ∀ i, Measure (Ω i)) (i : ι) :
    (marginalTvSeq P Q).ofLp i = probTvDist (P i) (Q i) := by
  rfl

/-- Symmetry of `marginalTvSeq` in its measure arguments. -/
theorem marginalTvSeq_comm {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P Q : ∀ i, Measure (Ω i)) :
    marginalTvSeq Q P = marginalTvSeq P Q := by
  ext i
  exact probTvDist_comm (Q i) (P i)

/-- Self-distance property: `marginalTvSeq P P = 0`. -/
theorem marginalTvSeq_self {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) :
    marginalTvSeq P P = 0 := by
  ext i
  simp

/-- Every coordinate of `marginalTvSeq` is nonnegative. -/
theorem marginalTvSeq_nonneg {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P Q : ∀ i, Measure (Ω i)) (i : ι) :
    0 ≤ (marginalTvSeq P Q).ofLp i :=
  probTvDist_nonneg (P i) (Q i)

end MarginalTV

section MarginalTVFintype

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- Squared Euclidean norm of `marginalTvSeq`:
`‖marginalTvSeq P Q‖ ^ 2 = ∑ i, probTvDist (P i) (Q i) ^ 2`. -/
theorem norm_marginalTvSeq_sq (P Q : ∀ i, Measure (Ω i)) :
    ‖marginalTvSeq P Q‖ ^ 2 = ∑ i, probTvDist (P i) (Q i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_of_nonneg (probTvDist_nonneg _ _)]

/-- Euclidean norm of `marginalTvSeq`:
`‖marginalTvSeq P Q‖ = √(∑ i, probTvDist (P i) (Q i) ^ 2)`. -/
theorem norm_marginalTvSeq_eq (P Q : ∀ i, Measure (Ω i)) :
    ‖marginalTvSeq P Q‖ = √(∑ i, probTvDist (P i) (Q i) ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  simp [Real.norm_of_nonneg (probTvDist_nonneg _ _)]

/-- `ℓ¹` norm of `marginalTvSeq`:
`‖WithLp.toLp 1 (WithLp.ofLp (marginalTvSeq P Q))‖ = ∑ i, probTvDist (P i) (Q i)`. -/
theorem norm_toLp_one_marginalTvSeq (P Q : ∀ i, Measure (Ω i)) :
    ‖WithLp.toLp 1 (WithLp.ofLp (marginalTvSeq P Q))‖ = ∑ i, probTvDist (P i) (Q i) := by
  rw [PiLp.norm_eq_of_L1]
  simp [Real.norm_of_nonneg (probTvDist_nonneg _ _)]

/-- Coordinate lower bound on the `ℓ∞` norm of `marginalTvSeq`. -/
theorem probTvDist_le_norm_toLp_top_marginalTvSeq (P Q : ∀ i, Measure (Ω i)) (i : ι) :
    probTvDist (P i) (Q i) ≤ ‖WithLp.toLp ⊤ (WithLp.ofLp (marginalTvSeq P Q))‖ := by
  rw [PiLp.norm_eq_ciSup]
  have hmem : ∀ j, ‖(WithLp.toLp ⊤ (WithLp.ofLp (marginalTvSeq P Q))).ofLp j‖ =
      probTvDist (P j) (Q j) := fun j ↦ by
    simp [Real.norm_of_nonneg (probTvDist_nonneg _ _)]
  simp_rw [hmem]
  exact le_ciSup (Finite.bddAbove_range (fun j ↦ probTvDist (P j) (Q j))) i

/-- Upper bound on the `ℓ∞` norm of `marginalTvSeq`, guarded by `0 ≤ c` so it
remains valid when `ι` is empty. -/
theorem norm_toLp_top_marginalTvSeq_le (P Q : ∀ i, Measure (Ω i)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, probTvDist (P i) (Q i) ≤ c) :
    ‖WithLp.toLp ⊤ (WithLp.ofLp (marginalTvSeq P Q))‖ ≤ c := by
  rw [PiLp.norm_eq_ciSup]
  refine Real.iSup_le (fun i ↦ ?_) hc
  simpa [Real.norm_of_nonneg (probTvDist_nonneg _ _)] using h i

end MarginalTVFintype

/-! ### Product Bernoulli measures -/

section ProductBernoulli

/-- **Product Bernoulli measure** $\mathrm{Ber}(p) = \bigotimes_{i \in \iota} \mathrm{Ber}(p_i)$
on `ι → Fin 2`, where each coordinate `i` assigns probability `(p i : ℝ)` to `1` and `1 - (p i : ℝ)`
to `0`. -/
noncomputable def bernoulliProductMeasure {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    Measure (ι → Fin 2) :=
  Measure.pi fun i ↦ bernoulliMeasure (1 : Fin 2) (0 : Fin 2) (p i)

/-- Definitional unfolding of `bernoulliProductMeasure`. -/
theorem bernoulliProductMeasure_def {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    bernoulliProductMeasure p =
      Measure.pi fun i ↦ bernoulliMeasure (1 : Fin 2) (0 : Fin 2) (p i) := by
  rfl

/-- `bernoulliProductMeasure p` is a probability measure for every parameter
family `p : ι → unitInterval`. -/
instance instIsProbabilityMeasureBernoulliProductMeasure {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) : IsProbabilityMeasure (bernoulliProductMeasure p) := by
  rw [bernoulliProductMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

/-- Real probability of `{1}` under `bernoulliMeasure (1 : Fin 2) (0 : Fin 2) p`. -/
theorem bernoulliMeasure_fin2_real_one (p : unitInterval) :
    (bernoulliMeasure (1 : Fin 2) (0 : Fin 2) p).real {1} = (p : ℝ) := by
  rw [measureReal_def, bernoulliMeasure_apply p (measurableSet_singleton 1)]
  simp [unitInterval.coe_toNNReal]

/-- Real probability of `{0}` under `bernoulliMeasure (1 : Fin 2) (0 : Fin 2) p`. -/
theorem bernoulliMeasure_fin2_real_zero (p : unitInterval) :
    (bernoulliMeasure (1 : Fin 2) (0 : Fin 2) p).real {0} = 1 - (p : ℝ) := by
  rw [measureReal_def, bernoulliMeasure_apply p (measurableSet_singleton 0)]
  simp [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- Singleton real probability under `bernoulliMeasure (1 : Fin 2) (0 : Fin 2) p`. -/
theorem bernoulliMeasure_fin2_real_singleton (p : unitInterval) (b : Fin 2) :
    (bernoulliMeasure (1 : Fin 2) (0 : Fin 2) p).real {b} =
      if b = 1 then (p : ℝ) else 1 - (p : ℝ) := by
  fin_cases b
  · change (bernoulliMeasure (1 : Fin 2) (0 : Fin 2) p).real {0} = if (0 : Fin 2) = 1 then _ else _
    rw [bernoulliMeasure_fin2_real_zero]
    simp
  · change (bernoulliMeasure (1 : Fin 2) (0 : Fin 2) p).real {1} = if (1 : Fin 2) = 1 then _ else _
    rw [bernoulliMeasure_fin2_real_one]
    simp

/-- Singleton real probability under `bernoulliProductMeasure` factors as the
product of coordinate Bernoulli singleton probabilities. -/
theorem bernoulliProductMeasure_real_singleton {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (x : ι → Fin 2) :
    (bernoulliProductMeasure p).real {x} =
      ∏ i, (bernoulliMeasure (1 : Fin 2) (0 : Fin 2) (p i)).real {x i} := by
  rw [bernoulliProductMeasure_def, measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi,
    ENNReal.toReal_prod]
  rfl

/-- Normalized total-variation distance between two Bernoulli distributions on `Fin 2` equals
`|(p : ℝ) - q|`. -/
@[scoped simp] theorem probTvDist_bernoulliMeasure_fin2 (p q : unitInterval) :
    probTvDist (bernoulliMeasure (1 : Fin 2) 0 p) (bernoulliMeasure (1 : Fin 2) 0 q) =
      |(p : ℝ) - q| := by
  classical
  rw [probTvDist_eq_measureReal_sub_singleton_lt]
  have hmem0 : ((0 : Fin 2) ∈ {x : Fin 2 | (bernoulliMeasure (1 : Fin 2) 0 q).real {x} <
      (bernoulliMeasure (1 : Fin 2) 0 p).real {x}}) ↔ (p : ℝ) < q := by
    rw [Set.mem_ofPred, bernoulliMeasure_fin2_real_zero, bernoulliMeasure_fin2_real_zero]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmem1 : ((1 : Fin 2) ∈ {x : Fin 2 | (bernoulliMeasure (1 : Fin 2) 0 q).real {x} <
      (bernoulliMeasure (1 : Fin 2) 0 p).real {x}}) ↔ (q : ℝ) < p := by
    rw [Set.mem_ofPred, bernoulliMeasure_fin2_real_one, bernoulliMeasure_fin2_real_one]
  rcases lt_trichotomy (p : ℝ) q with hpq | hpq | hpq
  · have hH : {x : Fin 2 | (bernoulliMeasure (1 : Fin 2) 0 q).real {x} <
        (bernoulliMeasure (1 : Fin 2) 0 p).real {x}} = {0} := by
      ext x
      fin_cases x
      · exact hmem0.trans (iff_of_true hpq (mem_singleton _))
      · exact hmem1.trans (iff_of_false (not_lt_of_ge hpq.le) (by decide))
    rw [hH, bernoulliMeasure_fin2_real_zero, bernoulliMeasure_fin2_real_zero,
      abs_of_neg (by linarith)]
    ring
  · have hH : {x : Fin 2 | (bernoulliMeasure (1 : Fin 2) 0 q).real {x} <
        (bernoulliMeasure (1 : Fin 2) 0 p).real {x}} = ∅ := by
      ext x
      fin_cases x
      · exact hmem0.trans (iff_of_false (by linarith) (notMem_empty _))
      · exact hmem1.trans (iff_of_false (by linarith) (notMem_empty _))
    rw [hH, measureReal_empty, measureReal_empty, hpq]
    simp
  · have hH : {x : Fin 2 | (bernoulliMeasure (1 : Fin 2) 0 q).real {x} <
        (bernoulliMeasure (1 : Fin 2) 0 p).real {x}} = {1} := by
      ext x
      fin_cases x
      · exact hmem0.trans (iff_of_false (not_lt_of_ge hpq.le) (by decide))
      · exact hmem1.trans (iff_of_true hpq (mem_singleton _))
    rw [hH, bernoulliMeasure_fin2_real_one, bernoulliMeasure_fin2_real_one,
      abs_of_pos (by linarith)]

/-- Marginal total-variation sequence of two indexed families of Bernoulli measures on `Fin 2`. -/
theorem marginalTvSeq_bernoulli {ι : Type*} (p q : ι → unitInterval) :
    marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i)) =
      WithLp.toLp 2 fun i ↦ |(p i : ℝ) - q i| := by
  ext i
  simp

end ProductBernoulli

/-! ### Symmetrized Bernoulli parameters -/

section SymmetrizedBernoulli

/-- **Symmetrized bias parameter** $\hat\gamma(p, q) = \frac{|p - q|}{1 + |p + q - 1|} \in [0, 1]$
for `p, q : unitInterval`. -/
noncomputable def symmetrizedGamma (p q : unitInterval) : unitInterval :=
  ⟨|(p : ℝ) - q| / (1 + |(p : ℝ) + q - 1|), by
    have hp := p.prop
    have hq := q.prop
    refine ⟨div_nonneg (abs_nonneg _) (by positivity), (div_le_one (by positivity)).mpr ?_⟩
    rw [abs_le]
    constructor
    · rcases abs_cases ((p : ℝ) + q - 1) with ⟨habs, _⟩ | ⟨habs, _⟩
      · linarith [hp.1, hp.2, hq.1, hq.2]
      · linarith [hp.1, hp.2, hq.1, hq.2]
    · rcases abs_cases ((p : ℝ) + q - 1) with ⟨habs, _⟩ | ⟨habs, _⟩
      · linarith [hp.1, hp.2, hq.1, hq.2]
      · linarith [hp.1, hp.2, hq.1, hq.2]⟩

/-- Definitional unfolding of `symmetrizedGamma`. -/
theorem symmetrizedGamma_def (p q : unitInterval) :
    symmetrizedGamma p q =
      ⟨|(p : ℝ) - q| / (1 + |(p : ℝ) + q - 1|),
        ⟨div_nonneg (abs_nonneg _) (by positivity), (div_le_one (by positivity)).mpr (by
          have hp := p.prop
          have hq := q.prop
          rw [abs_le]
          constructor
          · rcases abs_cases ((p : ℝ) + q - 1) with ⟨habs, _⟩ | ⟨habs, _⟩
            · linarith [hp.1, hp.2, hq.1, hq.2]
            · linarith [hp.1, hp.2, hq.1, hq.2]
          · rcases abs_cases ((p : ℝ) + q - 1) with ⟨habs, _⟩ | ⟨habs, _⟩
            · linarith [hp.1, hp.2, hq.1, hq.2]
            · linarith [hp.1, hp.2, hq.1, hq.2])⟩⟩ := by
  rfl

/-- Real value of `symmetrizedGamma`. -/
@[simp, grind =] theorem symmetrizedGamma_coe (p q : unitInterval) :
    (symmetrizedGamma p q : ℝ) = |(p : ℝ) - q| / (1 + |(p : ℝ) + q - 1|) := by
  rfl

/-- Symmetry of `symmetrizedGamma`. -/
@[grind =] theorem symmetrizedGamma_comm (p q : unitInterval) :
    symmetrizedGamma q p = symmetrizedGamma p q := by
  ext
  simp only [symmetrizedGamma_coe]
  rw [abs_sub_comm, add_comm (q : ℝ) p]

/-- Diagonal vanishing: `symmetrizedGamma p p = 0`. -/
@[simp, grind =] theorem symmetrizedGamma_self (p : unitInterval) :
    symmetrizedGamma p p = 0 := by
  ext
  simp

/-- **Symmetrized upper Bernoulli parameter** $\hat p = \frac{1}{2} + \frac{\hat\gamma(p, q)}{2}$
in `unitInterval`. -/
noncomputable def symmetrizedUpperParam (p q : unitInterval) : unitInterval :=
  ⟨1 / 2 + (symmetrizedGamma p q : ℝ) / 2, by
    have hg := (symmetrizedGamma p q).prop
    exact ⟨by linarith [hg.1], by linarith [hg.2]⟩⟩

/-- Definitional unfolding of `symmetrizedUpperParam`. -/
theorem symmetrizedUpperParam_def (p q : unitInterval) :
    symmetrizedUpperParam p q =
      ⟨1 / 2 + (symmetrizedGamma p q : ℝ) / 2,
        ⟨by linarith [unitInterval.nonneg (symmetrizedGamma p q)],
          by linarith [unitInterval.le_one (symmetrizedGamma p q)]⟩⟩ := by
  rfl

/-- Real value of `symmetrizedUpperParam`. -/
@[simp, grind =] theorem symmetrizedUpperParam_coe (p q : unitInterval) :
    (symmetrizedUpperParam p q : ℝ) = 1 / 2 + (symmetrizedGamma p q : ℝ) / 2 := by
  rfl

/-- Diagonal value of `symmetrizedUpperParam`: `symmetrizedUpperParam p p = 1/2`. -/
@[simp, grind =] theorem symmetrizedUpperParam_self (p : unitInterval) :
    symmetrizedUpperParam p p = ⟨1 / 2, by norm_num⟩ := by
  ext
  simp

/-- **Symmetrized lower Bernoulli parameter** $\hat q = 1 - \hat p = \frac{1}{2} -
\frac{\hat\gamma(p, q)}{2}$ in `unitInterval`, defined as
`unitInterval.symm (symmetrizedUpperParam p q)`. -/
noncomputable def symmetrizedLowerParam (p q : unitInterval) : unitInterval :=
  unitInterval.symm (symmetrizedUpperParam p q)

/-- Definitional unfolding of `symmetrizedLowerParam`. -/
theorem symmetrizedLowerParam_def (p q : unitInterval) :
    symmetrizedLowerParam p q = unitInterval.symm (symmetrizedUpperParam p q) := by
  rfl

/-- Real value of `symmetrizedLowerParam`: `1 / 2 - (symmetrizedGamma p q : ℝ) / 2`. -/
@[simp, grind =] theorem symmetrizedLowerParam_coe (p q : unitInterval) :
    (symmetrizedLowerParam p q : ℝ) = 1 / 2 - (symmetrizedGamma p q : ℝ) / 2 := by
  rw [symmetrizedLowerParam_def, unitInterval.coe_symm_eq, symmetrizedUpperParam_coe]
  ring

/-- Diagonal value of `symmetrizedLowerParam`: `symmetrizedLowerParam p p = 1/2`. -/
@[simp, grind =] theorem symmetrizedLowerParam_self (p : unitInterval) :
    symmetrizedLowerParam p p = ⟨1 / 2, by norm_num⟩ := by
  ext
  simp

/-- Invariance of `symmetrizedGamma` under parameter reflection `p ↦ unitInterval.symm p`,
`q ↦ unitInterval.symm q`. -/
theorem symmetrizedGamma_symm_symm (p q : unitInterval) :
    symmetrizedGamma (unitInterval.symm p) (unitInterval.symm q) = symmetrizedGamma p q := by
  ext
  simp only [symmetrizedGamma_coe, unitInterval.coe_symm_eq]
  rw [show (1 - (p : ℝ)) - (1 - (q : ℝ)) = -((p : ℝ) - q) by ring, abs_neg,
    show (1 - (p : ℝ)) + (1 - (q : ℝ)) - 1 = -((p : ℝ) + q - 1) by ring, abs_neg]

/-- Conjugate identity `symmetrizedLowerParam p q = unitInterval.symm (symmetrizedUpperParam p q)`.
-/
theorem symmetrizedLowerParam_eq_symm (p q : unitInterval) :
    symmetrizedLowerParam p q = unitInterval.symm (symmetrizedUpperParam p q) := by
  rfl

/-- Difference of the symmetrized parameters equals `symmetrizedGamma`:
`(symmetrizedUpperParam p q : ℝ) - symmetrizedLowerParam p q = symmetrizedGamma p q`. -/
theorem symmetrizedUpperParam_sub_symmetrizedLowerParam (p q : unitInterval) :
    (symmetrizedUpperParam p q : ℝ) - symmetrizedLowerParam p q = symmetrizedGamma p q := by
  simp only [symmetrizedUpperParam_coe, symmetrizedLowerParam_coe]
  ring

/-- Sum of the symmetrized parameters equals `1`:
`(symmetrizedUpperParam p q : ℝ) + symmetrizedLowerParam p q = 1`. -/
theorem symmetrizedUpperParam_add_symmetrizedLowerParam (p q : unitInterval) :
    (symmetrizedUpperParam p q : ℝ) + symmetrizedLowerParam p q = 1 := by
  simp only [symmetrizedUpperParam_coe, symmetrizedLowerParam_coe]
  ring

/-- The symmetrized upper parameter satisfies `1 / 2 ≤ (symmetrizedUpperParam p q : ℝ)`. -/
theorem half_le_symmetrizedUpperParam (p q : unitInterval) :
    1 / 2 ≤ (symmetrizedUpperParam p q : ℝ) := by
  rw [symmetrizedUpperParam_coe]
  linarith [unitInterval.nonneg (symmetrizedGamma p q)]

/-- The symmetrized lower parameter satisfies `(symmetrizedLowerParam p q : ℝ) ≤ 1 / 2`. -/
theorem symmetrizedLowerParam_le_half (p q : unitInterval) :
    (symmetrizedLowerParam p q : ℝ) ≤ 1 / 2 := by
  rw [symmetrizedLowerParam_coe]
  linarith [unitInterval.nonneg (symmetrizedGamma p q)]

/-- Characterization of extreme bias `symmetrizedGamma p q = 1`: this holds if and only if
`(p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1)`. -/
theorem symmetrizedGamma_eq_one_iff (p q : unitInterval) :
    symmetrizedGamma p q = 1 ↔ (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) := by
  constructor
  · intro h
    have hcoe : (symmetrizedGamma p q : ℝ) = 1 := by simpa using congrArg Subtype.val h
    rw [symmetrizedGamma_coe, div_eq_one_iff_eq (by positivity)] at hcoe
    have hp := p.prop
    have hq := q.prop
    cases abs_cases ((p : ℝ) - q) with
    | inl h1 =>
      have hp_eq : (p : ℝ) = 1 := by
        rcases abs_cases ((p : ℝ) + q - 1) with ⟨habs, _⟩ | ⟨habs, _⟩
        · linarith [hp.1, hp.2, hq.1, hq.2]
        · linarith [hp.1, hp.2, hq.1, hq.2]
      have hq_eq : (q : ℝ) = 0 := by
        rcases abs_cases ((p : ℝ) + q - 1) with ⟨habs, _⟩ | ⟨habs, _⟩
        · linarith [hp.1, hp.2, hq.1, hq.2]
        · linarith [hp.1, hp.2, hq.1, hq.2]
      exact Or.inl ⟨Subtype.ext hp_eq, Subtype.ext hq_eq⟩
    | inr h1 =>
      have hp_eq : (p : ℝ) = 0 := by
        rcases abs_cases ((p : ℝ) + q - 1) with ⟨habs, _⟩ | ⟨habs, _⟩
        · linarith [hp.1, hp.2, hq.1, hq.2]
        · linarith [hp.1, hp.2, hq.1, hq.2]
      have hq_eq : (q : ℝ) = 1 := by
        rcases abs_cases ((p : ℝ) + q - 1) with ⟨habs, _⟩ | ⟨habs, _⟩
        · linarith [hp.1, hp.2, hq.1, hq.2]
        · linarith [hp.1, hp.2, hq.1, hq.2]
      exact Or.inr ⟨Subtype.ext hp_eq, Subtype.ext hq_eq⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · ext
      norm_num
    · ext
      norm_num

/-- Strict upper bound characterization: `symmetrizedUpperParam p q < 1 ↔ symmetrizedGamma p q ≠ 1`.
-/
theorem symmetrizedUpperParam_lt_one_iff (p q : unitInterval) :
    symmetrizedUpperParam p q < 1 ↔ symmetrizedGamma p q ≠ 1 := by
  rw [← unitInterval.coe_lt_one, symmetrizedUpperParam_coe, ne_eq, Subtype.ext_iff]
  have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [h1]
  have hg1 : (symmetrizedGamma p q : ℝ) ≤ 1 := unitInterval.le_one _
  refine ⟨fun h ↦ by linarith, fun h ↦ ?_⟩
  have hlt : (symmetrizedGamma p q : ℝ) < 1 := lt_of_le_of_ne hg1 h
  linarith

/-- Strict positivity characterization: `0 < symmetrizedLowerParam p q ↔ symmetrizedGamma p q ≠ 1`.
-/
theorem symmetrizedLowerParam_pos_iff (p q : unitInterval) :
    0 < symmetrizedLowerParam p q ↔ symmetrizedGamma p q ≠ 1 := by
  rw [← unitInterval.coe_pos, symmetrizedLowerParam_coe, ne_eq, Subtype.ext_iff]
  have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [h1]
  have hg1 : (symmetrizedGamma p q : ℝ) ≤ 1 := unitInterval.le_one _
  refine ⟨fun h ↦ by linarith, fun h ↦ ?_⟩
  have hlt : (symmetrizedGamma p q : ℝ) < 1 := lt_of_le_of_ne hg1 h
  linarith

end SymmetrizedBernoulli

end Papers.arxiv_2409_10368
