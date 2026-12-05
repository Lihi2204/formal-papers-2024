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

public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Papers.arxiv_2409_10368.Defs

import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Total-Variation Preliminaries, Hellinger/KL Bounds, Scheffé's Identity, and Bernoulli Reduction

Preliminary inequalities, sharpness witnesses, and structural reductions for normalized
total-variation distance `ProbabilityTheory.probTvDist` on finite product probability spaces
(`arXiv:2409.10368`): trivial `ℓ∞`/`ℓ¹` tensorization bounds, achievability, `n`-gap vs. `√n`-gap
comparisons, finite-sum and product tensorization identities for Hellinger distance and
Kullback–Leibler divergence, the shared-carrier counterexample and sharp `Q_min` repair for the
reverse Pinsker bound `\label{eq:kl}`, failure of the bounded-ratio property `\label{eq:brp}` for
both Hellinger and KL bounds, Scheffé's finite subset-supremum identity, and the coordinatewise
data-processing reduction of heterogeneous product-TV lower bounds to product Bernoulli measures.

## Main declarations

* `Papers.arxiv_2409_10368.norm_toLp_top_marginalTvSeq_le_probTvDist_pi`,
  `Papers.arxiv_2409_10368.probTvDist_pi_le_min_one_norm_toLp_one_marginalTvSeq`,
  `Papers.arxiv_2409_10368.probTvDist_pi_trivial_bounds`,
  `Papers.arxiv_2409_10368.probTvDist_pi_trivial_lower_achievable`,
  `Papers.arxiv_2409_10368.probTvDist_pi_trivial_upper_achievable`,
  `Papers.arxiv_2409_10368.min_one_norm_toLp_one_le_card_mul_norm_toLp_top`,
  `Papers.arxiv_2409_10368.norm_toLp_one_le_sqrt_card_mul_norm`,
  `Papers.arxiv_2409_10368.min_one_norm_toLp_one_le_sqrt_card_mul_min_one_norm`:
  trivial `ℓ∞` lower and clamped `ℓ¹` upper product-TV tensorization bounds, achievability of each
  bound, factor-of-`n` bounded-ratio bound for `\label{eq:triv}`, and Cauchy–Schwarz `√n` clamped
  ratio bound.
* `Papers.arxiv_2409_10368.hellingerSq_eq_sum_sq_sqrt`,
  `Papers.arxiv_2409_10368.one_sub_half_hellingerSq_pi`,
  `Papers.arxiv_2409_10368.probTvDist_hellingerSq_bounds`,
  `Papers.arxiv_2409_10368.hellingerSq_bounds_ratio_unbounded`:
  finite-sum formula and product tensorization of `InformationTheory.hellingerSq`, two-sided Le Cam
  Hellinger–TV bounds `\label{eq:H2}`, and unboundedness of their upper-to-lower ratio
  `\label{eq:brp}`.
* `Papers.arxiv_2409_10368.klDiv_pi_eq_sum`,
  `Papers.arxiv_2409_10368.probTvDist_klDiv_pmin_counterexample`,
  `Papers.arxiv_2409_10368.toReal_klDiv_le_neg_log_div_one_sub_mul_probTvDist`,
  `Papers.arxiv_2409_10368.probTvDist_klDiv_qmin_bounds`,
  `Papers.arxiv_2409_10368.klDiv_qmin_bounds_ratio_unbounded`:
  product additivity of `InformationTheory.klDiv`, shared-carrier `Fin 2` counterexample refuting
  the `P_min` reverse-Pinsker transcription in `\label{eq:kl}`, sharp Csiszár–Talata and `Q_min`
  repaired `\label{eq:kl}` bounds, and unboundedness of their upper-to-lower ratio `\label{eq:brp}`.
* `Papers.arxiv_2409_10368.probTvDist_eq_sup_measureReal_sub_finset`:
  Scheffé's finite subset-supremum formula.
* `Papers.arxiv_2409_10368.exists_bernoulliProduct_le_pi`,
  `Papers.arxiv_2409_10368.probTvDist_pi_lower_of_bernoulli`:
  coordinatewise Bernoulli data-processing reduction preserving `marginalTvSeq`.

## Source correspondence

In `ell2tv-arxiv.tex` (`arXiv:2409.10368`):
* `\label{eq:tv-def}`: `InformationTheory.probTvDist_eq_half_sum_abs`
  (`PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation`).
* `\label{eq:triv}`, tightness, and `n`-to-`√n` ratio comparison:
  `norm_toLp_top_marginalTvSeq_le_probTvDist_pi`,
  `probTvDist_pi_le_min_one_norm_toLp_one_marginalTvSeq`,
  `probTvDist_pi_trivial_bounds`,
  `probTvDist_pi_trivial_lower_achievable`,
  `probTvDist_pi_trivial_upper_achievable`,
  `min_one_norm_toLp_one_le_card_mul_norm_toLp_top`,
  `norm_toLp_one_le_sqrt_card_mul_norm`,
  `min_one_norm_toLp_one_le_sqrt_card_mul_min_one_norm`, together with binary coupling
  `ProbabilityTheory.probTvDist_prod_le` (`PaperLib.Probability.Coupling.ProductTV`).
* `\label{eq:H2}` and Hellinger tensorization: `hellingerSq_eq_sum_sq_sqrt`,
  `one_sub_half_hellingerSq_pi`, `probTvDist_hellingerSq_bounds`.
* `\label{eq:kl}` and KL tensorization: `klDiv_pi_eq_sum`,
  `probTvDist_klDiv_pmin_counterexample`,
  `toReal_klDiv_le_neg_log_div_one_sub_mul_probTvDist`,
  `probTvDist_klDiv_qmin_bounds`, and `InformationTheory.probTvDist_le_sqrt_half_klDiv`.
* `\label{eq:brp}`: `min_one_norm_toLp_one_le_card_mul_norm_toLp_top`,
  `hellingerSq_bounds_ratio_unbounded`, `klDiv_qmin_bounds_ratio_unbounded`.
* `\label{eq:scheffe}`: `probTvDist_eq_sup_measureReal_sub_finset` (finite subset-supremum form)
  and `InformationTheory.probTvDist_eq_one_sub_sum_min` (sum-of-min form).
* `\label{lem:data-proc}`: `ProbabilityTheory.probTvDist_comp_le`
  (`PaperLib.Probability.Coupling.ProductTV`).
* `\label{lem:red-ber}`: `exists_bernoulliProduct_le_pi`, `probTvDist_pi_lower_of_bernoulli`.

## Formalization Notes

* **`\label{eq:kl}` (`ell2tv-arxiv.tex`, lines 741–762)**:
  The background display writes `D_KL(P ‖ Q) / (2 log P_min) ≤ d_TV(P, Q)` with
  `P_min = min_ω P(ω) < 1 / 2`. When `0 < P_min < 1 / 2` and `0 < D_KL(P ‖ Q) < ∞`,
  `log P_min < 0` makes `D_KL(P ‖ Q) / (2 log P_min) < 0` unusable as a positive lower bound in
  `\label{eq:brp}`, and even replacing `log P_min` by `log (1 / P_min) > 0` fails because
  `D_KL(P ‖ Q)` diverges as `Q_min → 0` at fixed `P` (`probTvDist_klDiv_pmin_counterexample`).
  Replacing `P_min` by `Q_min = min_ω Q(ω) ∈ (0, 1 / 2]` and `log Q_min` by `log (1 / Q_min) > 0`
  (as in the cited Polyanskiy–Wu Theorem 7.10) yields the sharp repaired inequality
  `probTvDist_klDiv_qmin_bounds`.
-/

public section

namespace Papers.arxiv_2409_10368

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

/-! ### Trivial tensorization bounds and Cauchy–Schwarz `ℓ¹`/`ℓ²` inequality -/

section TrivialTensorization

/-- **Trivial `ℓ∞` lower bound** for product total-variation distance: the `ℓ∞` norm of the
marginal total-variation sequence is at most `probTvDist (Measure.pi P) (Measure.pi Q)`. -/
theorem norm_toLp_top_marginalTvSeq_le_probTvDist_pi
    {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P Q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    ‖WithLp.toLp ⊤ (WithLp.ofLp (marginalTvSeq P Q))‖ ≤
      probTvDist (Measure.pi P) (Measure.pi Q) :=
  norm_toLp_top_marginalTvSeq_le P Q (probTvDist_nonneg (Measure.pi P) (Measure.pi Q))
    (probTvDist_le_probTvDist_pi P Q)

/-- **Trivial clamped `ℓ¹` upper bound** for product total-variation distance:
`probTvDist (Measure.pi P) (Measure.pi Q)` is at most
`min 1 ‖WithLp.toLp 1 (WithLp.ofLp (marginalTvSeq P Q))‖`. -/
theorem probTvDist_pi_le_min_one_norm_toLp_one_marginalTvSeq
    {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P Q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    probTvDist (Measure.pi P) (Measure.pi Q) ≤
      min 1 ‖WithLp.toLp 1 (WithLp.ofLp (marginalTvSeq P Q))‖ := by
  rw [norm_toLp_one_marginalTvSeq]
  exact probTvDist_pi_le_min_one_sum P Q

/-- **Trivial product total-variation tensorization bounds**: sandwiches
`probTvDist (Measure.pi P) (Measure.pi Q)` between the `ℓ∞` norm and the clamped `ℓ¹` norm of
`marginalTvSeq P Q`. -/
theorem probTvDist_pi_trivial_bounds
    {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P Q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    ‖WithLp.toLp ⊤ (WithLp.ofLp (marginalTvSeq P Q))‖ ≤
        probTvDist (Measure.pi P) (Measure.pi Q) ∧
      probTvDist (Measure.pi P) (Measure.pi Q) ≤
        min 1 ‖WithLp.toLp 1 (WithLp.ofLp (marginalTvSeq P Q))‖ :=
  ⟨norm_toLp_top_marginalTvSeq_le_probTvDist_pi P Q,
    probTvDist_pi_le_min_one_norm_toLp_one_marginalTvSeq P Q⟩

/-- **Cauchy–Schwarz `ℓ¹`/`ℓ²` comparison** on `EuclideanSpace ℝ ι`:
`‖WithLp.toLp 1 (WithLp.ofLp x)‖ ≤ √(Fintype.card ι) * ‖x‖`. -/
theorem norm_toLp_one_le_sqrt_card_mul_norm {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) :
    ‖WithLp.toLp 1 (WithLp.ofLp x)‖ ≤ √(Fintype.card ι) * ‖x‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖x.ofLp i‖)
  have h1 : (∑ i : ι, (1 : ℝ) * ‖x.ofLp i‖) = ‖WithLp.toLp 1 (WithLp.ofLp x)‖ := by
    rw [PiLp.norm_eq_of_L1]
    simp
  have h2 : (∑ _i : ι, (1 : ℝ) ^ 2) = (Fintype.card ι : ℝ) := by
    simp
  have h3 : (∑ i : ι, ‖x.ofLp i‖ ^ 2) = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
  rw [h1, h2, h3] at hcs
  calc
    ‖WithLp.toLp 1 (WithLp.ofLp x)‖
        = √(‖WithLp.toLp 1 (WithLp.ofLp x)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((Fintype.card ι : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hcs
    _ = √(Fintype.card ι) * √(‖x‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg _) _
    _ = √(Fintype.card ι) * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]

/-- **Clamped `√n` ratio bound**: on any nonempty finite index type `ι`, the clamped `ℓ¹` upper
bound `min 1 ‖x‖₁` is at most `√(Fintype.card ι) * min 1 ‖x‖₂`. -/
theorem min_one_norm_toLp_one_le_sqrt_card_mul_min_one_norm {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : EuclideanSpace ℝ ι) :
    min 1 ‖WithLp.toLp 1 (WithLp.ofLp x)‖ ≤ √(Fintype.card ι) * min 1 ‖x‖ := by
  have hcard_one : (1 : ℝ) ≤ √(Fintype.card ι) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos)
  rw [mul_min_of_nonneg _ _ (Real.sqrt_nonneg _), mul_one]
  exact min_le_min hcard_one (norm_toLp_one_le_sqrt_card_mul_norm x)

/-- **Bounded-ratio bound of `n` for `\label{eq:triv}`**: for any finite index type `ι` and vector
`x : EuclideanSpace ℝ ι`, `min 1 ‖x‖₁ ≤ (Fintype.card ι : ℝ) * ‖x‖_∞`. -/
theorem min_one_norm_toLp_one_le_card_mul_norm_toLp_top {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) :
    min 1 ‖WithLp.toLp 1 (WithLp.ofLp x)‖ ≤
      (Fintype.card ι : ℝ) * ‖WithLp.toLp ⊤ (WithLp.ofLp x)‖ := by
  refine (min_le_right 1 _).trans ?_
  rw [PiLp.norm_eq_of_L1]
  have hle (i : ι) : ‖(WithLp.toLp 1 (WithLp.ofLp x)).ofLp i‖ ≤
      ‖WithLp.toLp ⊤ (WithLp.ofLp x)‖ := by
    rw [PiLp.norm_eq_ciSup]
    exact le_ciSup (Finite.bddAbove_range fun j ↦ ‖(WithLp.toLp ⊤ (WithLp.ofLp x)).ofLp j‖) i
  calc
    ∑ i : ι, ‖(WithLp.toLp 1 (WithLp.ofLp x)).ofLp i‖
        ≤ ∑ _i : ι, ‖WithLp.toLp ⊤ (WithLp.ofLp x)‖ := Finset.sum_le_sum fun i _ ↦ hle i
    _ = (Fintype.card ι : ℝ) * ‖WithLp.toLp ⊤ (WithLp.ofLp x)‖ := by simp

/-- **Achievability of the `ℓ∞` lower bound in `\label{eq:triv}`**: for every `1 ≤ n` and every
target distance `r : unitInterval`, a single-coordinate product Bernoulli pair on `Fin n` achieves
`probTvDist (Ber(p)) (Ber(q)) = ‖marginalTvSeq‖_∞ = r`. -/
theorem probTvDist_pi_trivial_lower_achievable {n : ℕ} (hn : 1 ≤ n) (r : unitInterval) :
    ∃ p q : Fin n → unitInterval,
      ‖WithLp.toLp ⊤ (WithLp.ofLp
        (marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))))‖ = (r : ℝ) ∧
      probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) =
        ‖WithLp.toLp ⊤ (WithLp.ofLp
          (marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
            (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))))‖ := by
  let i₀ : Fin n := ⟨0, hn⟩
  let p : Fin n → unitInterval := fun i ↦ if i = i₀ then r else 0
  let q : Fin n → unitInterval := 0
  have hcoord (i : Fin n) :
      probTvDist (bernoulliMeasure (1 : Fin 2) 0 (p i))
        (bernoulliMeasure (1 : Fin 2) 0 (q i)) = if i = i₀ then (r : ℝ) else 0 := by
    rw [probTvDist_bernoulliMeasure_fin2]
    dsimp [p, q]
    split_ifs
    · simp [abs_of_nonneg (unitInterval.nonneg r)]
    · simp
  have htop : ‖WithLp.toLp ⊤ (WithLp.ofLp
      (marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))))‖ = (r : ℝ) := by
    refine le_antisymm ?_ ?_
    · refine norm_toLp_top_marginalTvSeq_le _ _ (unitInterval.nonneg r) fun i ↦ ?_
      rw [hcoord i]
      split_ifs
      · exact le_rfl
      · exact unitInterval.nonneg r
    · have hle := probTvDist_le_norm_toLp_top_marginalTvSeq
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i)) i₀
      simpa [hcoord i₀] using hle
  have hsum : ‖WithLp.toLp 1 (WithLp.ofLp
      (marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))))‖ = (r : ℝ) := by
    rw [norm_toLp_one_marginalTvSeq]
    simp_rw [hcoord]
    simp [i₀]
  have hbounds := probTvDist_pi_trivial_bounds
    (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
    (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))
  rw [← bernoulliProductMeasure_def, ← bernoulliProductMeasure_def, htop, hsum,
    min_eq_right (unitInterval.le_one r)] at hbounds
  exact ⟨p, q, htop, (le_antisymm hbounds.2 hbounds.1).trans htop.symm⟩

/-- **Achievability of the clamped `ℓ¹` upper bound in `\label{eq:triv}`**: for every `1 ≤ n` and
every target `r : unitInterval`, there exist product Bernoulli distributions on `Fin n` achieving
`probTvDist (Ber(p)) (Ber(q)) = min 1 ‖marginalTvSeq‖₁ = r`; moreover, for `p = 1` and `q = 0` all
`n` coordinates are nonzero (`‖marginalTvSeq‖₁ = n`) while `probTvDist (Ber(1)) (Ber(0)) = 1 =
min 1 ‖marginalTvSeq‖₁`. -/
theorem probTvDist_pi_trivial_upper_achievable {n : ℕ} (hn : 1 ≤ n) (r : unitInterval) :
    (∃ p q : Fin n → unitInterval,
      min 1 ‖WithLp.toLp 1 (WithLp.ofLp
        (marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))))‖ = (r : ℝ) ∧
      probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) =
        min 1 ‖WithLp.toLp 1 (WithLp.ofLp
          (marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
            (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))))‖) ∧
    (‖WithLp.toLp 1 (WithLp.ofLp
        (marginalTvSeq (fun _ : Fin n ↦ bernoulliMeasure (1 : Fin 2) 0 1)
          (fun _ : Fin n ↦ bernoulliMeasure (1 : Fin 2) 0 0)))‖ = (n : ℝ) ∧
      probTvDist (bernoulliProductMeasure (1 : Fin n → unitInterval))
          (bernoulliProductMeasure (0 : Fin n → unitInterval)) =
        min 1 ‖WithLp.toLp 1 (WithLp.ofLp
          (marginalTvSeq (fun _ : Fin n ↦ bernoulliMeasure (1 : Fin 2) 0 1)
            (fun _ : Fin n ↦ bernoulliMeasure (1 : Fin 2) 0 0)))‖) := by
  refine ⟨?_, ?_⟩
  · let i₀ : Fin n := ⟨0, hn⟩
    let p : Fin n → unitInterval := fun i ↦ if i = i₀ then r else 0
    let q : Fin n → unitInterval := 0
    have hcoord (i : Fin n) :
        probTvDist (bernoulliMeasure (1 : Fin 2) 0 (p i))
          (bernoulliMeasure (1 : Fin 2) 0 (q i)) = if i = i₀ then (r : ℝ) else 0 := by
      rw [probTvDist_bernoulliMeasure_fin2]
      dsimp [p, q]
      split_ifs
      · simp [abs_of_nonneg (unitInterval.nonneg r)]
      · simp
    have hmin1 : min 1 ‖WithLp.toLp 1 (WithLp.ofLp
        (marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))))‖ = (r : ℝ) := by
      rw [norm_toLp_one_marginalTvSeq]
      simp_rw [hcoord]
      simp [i₀, min_eq_right (unitInterval.le_one r)]
    have hlow : (r : ℝ) ≤ probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) := by
      have hm := probTvDist_le_probTvDist_pi
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i)) i₀
      rw [← bernoulliProductMeasure_def, ← bernoulliProductMeasure_def, hcoord i₀] at hm
      simp only [↓reduceIte] at hm
      exact hm
    have hhigh : probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) ≤ (r : ℝ) := by
      have hb := probTvDist_pi_le_min_one_norm_toLp_one_marginalTvSeq
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))
      rwa [← bernoulliProductMeasure_def, ← bernoulliProductMeasure_def, hmin1] at hb
    exact ⟨p, q, hmin1, (le_antisymm hhigh hlow).trans hmin1.symm⟩
  · have hl1 : ‖WithLp.toLp 1 (WithLp.ofLp
        (marginalTvSeq (fun _ : Fin n ↦ bernoulliMeasure (1 : Fin 2) 0 1)
          (fun _ : Fin n ↦ bernoulliMeasure (1 : Fin 2) 0 0)))‖ = (n : ℝ) := by
      rw [norm_toLp_one_marginalTvSeq]
      simp
    refine ⟨hl1, ?_⟩
    rw [hl1, min_eq_left (by exact_mod_cast hn)]
    refine le_antisymm (probTvDist_le_one _ _) ?_
    have hm := probTvDist_le_probTvDist_pi
      (fun _ : Fin n ↦ bernoulliMeasure (1 : Fin 2) 0 1)
      (fun _ : Fin n ↦ bernoulliMeasure (1 : Fin 2) 0 0) ⟨0, hn⟩
    rw [probTvDist_bernoulliMeasure_fin2] at hm
    change |(1 : ℝ) - 0| ≤ _ at hm
    rw [show |(1 : ℝ) - 0| = 1 by norm_num] at hm
    rwa [bernoulliProductMeasure_def, bernoulliProductMeasure_def]

end TrivialTensorization

/-! ### Hellinger and KL tensorization, reverse Pinsker repair, and `\label{eq:brp}` -/

section HellingerBounds

/-- Finite-sum formula for squared Hellinger distance on a finite measurable space with measurable
singletons: `hellingerSq P Q = ∑ ω, (√(P.real {ω}) - √(Q.real {ω})) ^ 2`. -/
theorem hellingerSq_eq_sum_sq_sqrt
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    InformationTheory.hellingerSq P Q =
      ∑ ω : Ω, (√(P.real {ω}) - √(Q.real {ω})) ^ 2 := by
  have hsumP : ∑ ω : Ω, P.real {ω} = 1 := by simp
  have hsumQ : ∑ ω : Ω, Q.real {ω} = 1 := by simp
  have hterm (ω : Ω) :
      (√(P.real {ω}) - √(Q.real {ω})) ^ 2 =
        P.real {ω} + Q.real {ω} - 2 * √(P.real {ω} * Q.real {ω}) := by
    rw [sub_sq, Real.sq_sqrt measureReal_nonneg, Real.sq_sqrt measureReal_nonneg,
      mul_assoc, ← Real.sqrt_mul measureReal_nonneg]
    ring
  rw [InformationTheory.hellingerSq_eq_two_mul_one_sub_hellingerAffinity,
    InformationTheory.hellingerAffinity_eq_sum_sqrt]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsumP, hsumQ]
  ring

/-- **Product tensorization of squared Hellinger distance** on finite heterogeneous product spaces:
`1 - (1 / 2) * H²(Measure.pi P, Measure.pi Q) = ∏ i, (1 - (1 / 2) * H²(P i, Q i))`. -/
theorem one_sub_half_hellingerSq_pi
    {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, Finite (Ω i)]
    [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
    (P Q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    1 - (1 / 2 : ℝ) * InformationTheory.hellingerSq (Measure.pi P) (Measure.pi Q) =
      ∏ i : ι, (1 - (1 / 2 : ℝ) * InformationTheory.hellingerSq (P i) (Q i)) := by
  classical
  let _ : ∀ i, Fintype (Ω i) := fun i ↦ Fintype.ofFinite (Ω i)
  have hrel_pi :
      1 - (1 / 2 : ℝ) * InformationTheory.hellingerSq (Measure.pi P) (Measure.pi Q) =
        InformationTheory.hellingerAffinity (Measure.pi P) (Measure.pi Q) := by
    rw [InformationTheory.hellingerSq_eq_two_mul_one_sub_hellingerAffinity]
    ring
  have hrel_coord (i : ι) :
      1 - (1 / 2 : ℝ) * InformationTheory.hellingerSq (P i) (Q i) =
        InformationTheory.hellingerAffinity (P i) (Q i) := by
    rw [InformationTheory.hellingerSq_eq_two_mul_one_sub_hellingerAffinity]
    ring
  have hpi_sing (R : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (R i)] (x : ∀ i, Ω i) :
      (Measure.pi R).real {x} = ∏ i : ι, (R i).real {x i} := by
    rw [measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  rw [hrel_pi, InformationTheory.hellingerAffinity_eq_sum_sqrt]
  calc
    ∑ x : (∀ i, Ω i), √((Measure.pi P).real {x} * (Measure.pi Q).real {x})
        = ∑ x : (∀ i, Ω i), ∏ i : ι, √((P i).real {x i} * (Q i).real {x i}) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hpi_sing P x, hpi_sing Q x, ← Finset.prod_mul_distrib,
            Real.sqrt_prod _ fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg]
    _ = ∏ i : ι, ∑ ω : Ω i, √((P i).real {ω} * (Q i).real {ω}) :=
          (Fintype.prod_sum fun i (ω : Ω i) ↦ √((P i).real {ω} * (Q i).real {ω})).symm
    _ = ∏ i : ι, (1 - (1 / 2 : ℝ) * InformationTheory.hellingerSq (P i) (Q i)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hrel_coord i, InformationTheory.hellingerAffinity_eq_sum_sqrt]

/-- **Normalized Hellinger–TV inequalities**: for probability measures `P` and `Q`,
`(1 / 2) * H²(P, Q) ≤ d_TV(P, Q) ≤ √(H²(P, Q)) * √(1 - H²(P, Q) / 4)`. -/
theorem probTvDist_hellingerSq_bounds {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (1 / 2 : ℝ) * InformationTheory.hellingerSq P Q ≤ probTvDist P Q ∧
      probTvDist P Q ≤
        √(InformationTheory.hellingerSq P Q) *
          √(1 - InformationTheory.hellingerSq P Q / 4) := by
  refine ⟨?_, ?_⟩
  · rw [probTvDist_def]
    exact mul_le_mul_of_nonneg_left (InformationTheory.hellingerSq_le_tvDist P Q) (by norm_num)
  · have hnonneg : 0 ≤ InformationTheory.hellingerSq P Q :=
      InformationTheory.hellingerSq_nonneg P Q
    have hsub_nonneg : 0 ≤ 1 - InformationTheory.hellingerSq P Q / 4 := by
      linarith [InformationTheory.hellingerSq_le_two P Q]
    have hupper := InformationTheory.tvDist_sq_le_hellingerSq_mul_four_sub P Q
    have hsq : probTvDist P Q ^ 2 ≤
        (√(InformationTheory.hellingerSq P Q) *
          √(1 - InformationTheory.hellingerSq P Q / 4)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnonneg, Real.sq_sqrt hsub_nonneg, probTvDist_def]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)

/-- **Failure of the bounded-ratio property `\label{eq:brp}` for `\label{eq:H2}`**: for every real
threshold `M`, there exist probability measures `P, Q` on `Fin 2` with strictly positive Hellinger
lower bound `(1 / 2) * H²(P, Q) > 0` whose upper-to-lower ratio exceeds `M`. -/
theorem hellingerSq_bounds_ratio_unbounded (M : ℝ) :
    ∃ P Q : Measure (Fin 2), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      0 < (1 / 2 : ℝ) * InformationTheory.hellingerSq P Q ∧
      M < (√(InformationTheory.hellingerSq P Q) *
            √(1 - InformationTheory.hellingerSq P Q / 4)) /
          ((1 / 2 : ℝ) * InformationTheory.hellingerSq P Q) := by
  let K : ℝ := max 4 ((|M| + 1) ^ 2)
  have hK4 : 4 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  let ε : ℝ := 1 / K
  have hε_pos : 0 < ε := div_pos one_pos hK_pos
  have hε_le : ε ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hK4
  let p : unitInterval := ⟨ε, ⟨hε_pos.le, by linarith⟩⟩
  let P : Measure (Fin 2) := bernoulliMeasure (1 : Fin 2) 0 p
  let Q : Measure (Fin 2) := bernoulliMeasure (1 : Fin 2) 0 0
  have haff : InformationTheory.hellingerAffinity P Q = √(1 - ε) := by
    rw [InformationTheory.hellingerAffinity_eq_sum_sqrt, Fin.sum_univ_two]
    change √(P.real {0} * Q.real {0}) + √(P.real {1} * Q.real {1}) = √(1 - ε)
    rw [bernoulliMeasure_fin2_real_zero, bernoulliMeasure_fin2_real_zero,
      bernoulliMeasure_fin2_real_one, bernoulliMeasure_fin2_real_one]
    change √((1 - ε) * (1 - 0)) + √(ε * 0) = √(1 - ε)
    simp
  have hsq_eq : InformationTheory.hellingerSq P Q = 2 * (1 - √(1 - ε)) := by
    rw [InformationTheory.hellingerSq_eq_two_mul_one_sub_hellingerAffinity, haff]
  have hsqrt_lt : √(1 - ε) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hh_pos : 0 < InformationTheory.hellingerSq P Q := by
    rw [hsq_eq]
    linarith
  have hsqrt_ge : 1 - ε ≤ √(1 - ε) := by
    have h1 : (1 - ε) ^ 2 ≤ 1 - ε := by nlinarith
    calc
      1 - ε = √((1 - ε) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ √(1 - ε) := Real.sqrt_le_sqrt h1
  have hh_le : InformationTheory.hellingerSq P Q ≤ 2 * ε := by
    rw [hsq_eq]
    linarith
  have hsub_ge : 1 / 2 ≤ 1 - InformationTheory.hellingerSq P Q / 4 := by
    linarith
  have hsqrt_h_pos : 0 < √(InformationTheory.hellingerSq P Q) := Real.sqrt_pos.mpr hh_pos
  have hratio_eq :
      (√(InformationTheory.hellingerSq P Q) * √(1 - InformationTheory.hellingerSq P Q / 4)) /
          ((1 / 2 : ℝ) * InformationTheory.hellingerSq P Q) =
        (2 * √(1 - InformationTheory.hellingerSq P Q / 4)) /
          √(InformationTheory.hellingerSq P Q) := by
    have hden_pos : 0 < (1 / 2 : ℝ) * InformationTheory.hellingerSq P Q := by positivity
    rw [div_eq_div_iff hden_pos.ne' hsqrt_h_pos.ne']
    have hsq_self : √(InformationTheory.hellingerSq P Q) *
        √(InformationTheory.hellingerSq P Q) = InformationTheory.hellingerSq P Q :=
      Real.mul_self_sqrt hh_pos.le
    calc
      √(InformationTheory.hellingerSq P Q) * √(1 - InformationTheory.hellingerSq P Q / 4) *
          √(InformationTheory.hellingerSq P Q)
          = (√(InformationTheory.hellingerSq P Q) * √(InformationTheory.hellingerSq P Q)) *
              √(1 - InformationTheory.hellingerSq P Q / 4) := by ring
      _ = InformationTheory.hellingerSq P Q *
            √(1 - InformationTheory.hellingerSq P Q / 4) := by rw [hsq_self]
      _ = 2 * √(1 - InformationTheory.hellingerSq P Q / 4) *
            ((1 / 2 : ℝ) * InformationTheory.hellingerSq P Q) := by ring
  have hnum_ge : √2 ≤ 2 * √(1 - InformationTheory.hellingerSq P Q / 4) := by
    have h1 : √(1 / 2 : ℝ) ≤ √(1 - InformationTheory.hellingerSq P Q / 4) :=
      Real.sqrt_le_sqrt hsub_ge
    have h2 : 2 * √(1 / 2 : ℝ) = √2 := by
      calc
        2 * √(1 / 2 : ℝ) = √((2 * √(1 / 2 : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ = √2 := by
          congr 1
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          norm_num
    linarith
  have hden_le : √(InformationTheory.hellingerSq P Q) ≤ √2 * √ε := by
    calc
      √(InformationTheory.hellingerSq P Q) ≤ √(2 * ε) := Real.sqrt_le_sqrt hh_le
      _ = √2 * √ε := Real.sqrt_mul (by norm_num) ε
  have hsqrtK_gt : M < √K := by
    have habs : |M| + 1 ≤ √K := by
      calc
        |M| + 1 = √((|M| + 1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √K := Real.sqrt_le_sqrt (le_max_right _ _)
    linarith [le_abs_self M]
  have hinv_sqrtε : (√ε)⁻¹ = √K := by
    dsimp [ε]
    rw [one_div, Real.sqrt_inv, inv_inv]
  refine ⟨P, Q, inferInstance, inferInstance, by linarith, ?_⟩
  rw [hratio_eq]
  have hstep : √K ≤ (2 * √(1 - InformationTheory.hellingerSq P Q / 4)) /
      √(InformationTheory.hellingerSq P Q) := by
    rw [← hinv_sqrtε, ← one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hε_pos) hsqrt_h_pos]
    calc
      1 * √(InformationTheory.hellingerSq P Q)
          ≤ √2 * √ε := by
            rw [one_mul]
            exact hden_le
      _ ≤ (2 * √(1 - InformationTheory.hellingerSq P Q / 4)) * √ε :=
            mul_le_mul_of_nonneg_right hnum_ge (Real.sqrt_nonneg ε)
  exact lt_of_lt_of_le hsqrtK_gt hstep

end HellingerBounds

section KullbackLeiblerBounds

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) ?_
  have hμ : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have hν : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have hback := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [hμ, hν] at hback

private lemma klDiv_prod_eq_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) (μ' ν' : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] :
    InformationTheory.klDiv (μ.prod μ') (ν.prod ν') =
      InformationTheory.klDiv μ ν + InformationTheory.klDiv μ' ν' := by
  have h1 : μ ⊗ₘ Kernel.const α μ' = μ.prod μ' := Measure.compProd_const
  have h2 : ν ⊗ₘ Kernel.const α ν' = ν.prod ν' := Measure.compProd_const
  have h3 : μ ⊗ₘ Kernel.const α ν' = μ.prod ν' := Measure.compProd_const
  have hchain := InformationTheory.klDiv_compProd_eq_add μ ν
    (Kernel.const α μ') (Kernel.const α ν')
  rw [h1, h2, h3] at hchain
  have hright : InformationTheory.klDiv (μ.prod μ') (μ.prod ν') =
      InformationTheory.klDiv μ' ν' := by
    have hswap1 : (μ.prod μ').map MeasurableEquiv.prodComm = μ'.prod μ := Measure.prod_swap
    have hswap2 : (μ.prod ν').map MeasurableEquiv.prodComm = ν'.prod μ := Measure.prod_swap
    rw [← klDiv_map_measurableEquiv MeasurableEquiv.prodComm (μ.prod μ') (μ.prod ν'),
      hswap1, hswap2]
    have hc1 : μ' ⊗ₘ Kernel.const β μ = μ'.prod μ := Measure.compProd_const
    have hc2 : ν' ⊗ₘ Kernel.const β μ = ν'.prod μ := Measure.compProd_const
    rw [← hc1, ← hc2, InformationTheory.klDiv_compProd_left]
  rw [hchain, hright]

private lemma klDiv_pi_fin_eq_sum :
    ∀ (n : ℕ) {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
      (P Q : ∀ i, Measure (Ω i))
      [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)],
      InformationTheory.klDiv (Measure.pi P) (Measure.pi Q) =
        ∑ i : Fin n, InformationTheory.klDiv (P i) (Q i)
  | 0, _, _, P, Q, _, _ => by
    rw [Measure.pi_of_empty P, Measure.pi_of_empty Q, InformationTheory.klDiv_self]
    simp
  | n + 1, Ω, _, P, Q, _, _ => by
    let i₀ : Fin (n + 1) := 0
    let e := MeasurableEquiv.piFinSuccAbove Ω i₀
    let P' : ∀ j : Fin n, Measure (Ω (i₀.succAbove j)) := fun j ↦ P (i₀.succAbove j)
    let Q' : ∀ j : Fin n, Measure (Ω (i₀.succAbove j)) := fun j ↦ Q (i₀.succAbove j)
    have hP_map : (Measure.pi P).map e = (P i₀).prod (Measure.pi P') :=
      (measurePreserving_piFinSuccAbove P i₀).map_eq
    have hQ_map : (Measure.pi Q).map e = (Q i₀).prod (Measure.pi Q') :=
      (measurePreserving_piFinSuccAbove Q i₀).map_eq
    rw [← klDiv_map_measurableEquiv e (Measure.pi P) (Measure.pi Q), hP_map, hQ_map,
      klDiv_prod_eq_add, klDiv_pi_fin_eq_sum n P' Q', Fin.sum_univ_succAbove _ i₀]

/-- **Product tensorization (additivity) of Kullback–Leibler divergence**: for any finite family of
probability measures `P, Q` on measurable spaces `Ω i`,
`klDiv (Measure.pi P) (Measure.pi Q) = ∑ i, klDiv (P i) (Q i)`. -/
theorem klDiv_pi_eq_sum {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P Q : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    InformationTheory.klDiv (Measure.pi P) (Measure.pi Q) =
      ∑ i : ι, InformationTheory.klDiv (P i) (Q i) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let em := MeasurableEquiv.piCongrLeft Ω e
  have hP : (Measure.pi fun j ↦ P (e j)).map em = Measure.pi P := Measure.pi_map_piCongrLeft e P
  have hQ : (Measure.pi fun j ↦ Q (e j)).map em = Measure.pi Q := Measure.pi_map_piCongrLeft e Q
  rw [← hP, ← hQ, klDiv_map_measurableEquiv em,
    klDiv_pi_fin_eq_sum (Fintype.card ι) (fun j ↦ P (e j)) (fun j ↦ Q (e j)),
    e.sum_comp (fun i ↦ InformationTheory.klDiv (P i) (Q i))]

private lemma mul_log_div_le_of_lt {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p ≤ 1) :
    p * Real.log (p / q) ≤ (-Real.log q / (1 - q)) * (p - q) := by
  have h1q : 0 < 1 - q := by linarith
  have hp0 : 0 < p := hq0.trans hqp
  let t : ℝ := (p - q) / (1 - q)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hqp.le) h1q.le
  have ht1 : 0 ≤ 1 - t := by
    have hsub : 1 - t = (1 - p) / (1 - q) := by
      dsimp [t]
      field_simp [h1q.ne']
      ring
    rw [hsub]
    exact div_nonneg (sub_nonneg.mpr hp1) h1q.le
  have hcomb : (1 - t) • q + t • (1 : ℝ) = p := by
    simp only [smul_eq_mul]
    dsimp [t]
    field_simp [h1q.ne']
    ring
  have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hq0.le) (Set.mem_Ici.mpr zero_le_one)
    ht1 ht0 (by ring)
  rw [hcomb] at hconv
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hconv
  have hp_log_q : p * Real.log q = (1 - t) * (q * Real.log q) + t * Real.log q := by
    have hp_eq : p = (1 - t) * q + t := by
      dsimp [t]
      field_simp [h1q.ne']
      ring
    conv_lhs => rw [hp_eq]
    ring
  rw [Real.log_div hp0.ne' hq0.ne', mul_sub, hp_log_q]
  have hgoal : -t * Real.log q = (-Real.log q / (1 - q)) * (p - q) := by
    dsimp [t]
    ring
  linarith

private lemma neg_log_div_one_sub_antitone {q₀ q : ℝ} (hq₀ : 0 < q₀) (hle : q₀ ≤ q) (hq1 : q < 1) :
    -Real.log q / (1 - q) ≤ -Real.log q₀ / (1 - q₀) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1q₀ : 0 < 1 - q₀ := by linarith
  have hq0 : 0 < q := hq₀.trans_le hle
  let θ : ℝ := (1 - q) / (1 - q₀)
  have hθ0 : 0 ≤ θ := div_nonneg h1q.le h1q₀.le
  have hθ1 : 0 ≤ 1 - θ := by
    have hsub : 1 - θ = (q - q₀) / (1 - q₀) := by
      dsimp [θ]
      field_simp [h1q₀.ne']
      ring
    rw [hsub]
    exact div_nonneg (sub_nonneg.mpr hle) h1q₀.le
  have hcomb : θ • q₀ + (1 - θ) • (1 : ℝ) = q := by
    simp only [smul_eq_mul]
    dsimp [θ]
    field_simp [h1q₀.ne']
    ring
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hq₀)
    (Set.mem_Ioi.mpr one_pos) hθ0 hθ1 (by ring)
  rw [hcomb] at hconc
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hconc
  rw [div_le_iff₀ h1q]
  have hrew : (-Real.log q₀ / (1 - q₀)) * (1 - q) = -(θ * Real.log q₀) := by
    dsimp [θ]
    ring
  linarith

/-- **Shared-carrier counterexample for `\label{eq:kl}` (`P_min` vs. `Q_min`)**: on `Fin 2`,
taking `P = Ber(1 / 4)` (`P_min = 1 / 4 < 1 / 2`) and `Q = Ber(1 / 1000)`
(`Q_min = 1 / 1000 < 1 / 2`) yields finite strictly positive `klDiv P Q`, makes the literal ratio
`(klDiv P Q).toReal / (2 * log P_min)` strictly negative, and also violates
`(klDiv P Q).toReal / (2 * log (1 / P_min)) ≤ probTvDist P Q`. -/
theorem probTvDist_klDiv_pmin_counterexample :
    ∃ P Q : Measure (Fin 2), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      let pMin := min (P.real {0}) (P.real {1})
      let qMin := min (Q.real {0}) (Q.real {1})
      0 < pMin ∧ pMin < 1 / 2 ∧ 0 < qMin ∧ qMin < 1 / 2 ∧
      InformationTheory.klDiv P Q ≠ ⊤ ∧
      0 < (InformationTheory.klDiv P Q).toReal ∧
      (InformationTheory.klDiv P Q).toReal / (2 * Real.log pMin) < 0 ∧
      ¬ (InformationTheory.klDiv P Q).toReal / (2 * Real.log (1 / pMin)) ≤ probTvDist P Q := by
  let p : unitInterval := ⟨1 / 4, by norm_num⟩
  let q : unitInterval := ⟨1 / 1000, by norm_num⟩
  let P : Measure (Fin 2) := bernoulliMeasure (1 : Fin 2) 0 p
  let Q : Measure (Fin 2) := bernoulliMeasure (1 : Fin 2) 0 q
  have hP0 : P.real {0} = 3 / 4 := by
    rw [bernoulliMeasure_fin2_real_zero]
    norm_num [p]
  have hP1 : P.real {1} = 1 / 4 := by
    rw [bernoulliMeasure_fin2_real_one]
  have hQ0 : Q.real {0} = 999 / 1000 := by
    rw [bernoulliMeasure_fin2_real_zero]
    norm_num [q]
  have hQ1 : Q.real {1} = 1 / 1000 := by
    rw [bernoulliMeasure_fin2_real_one]
  have hQ_ne : ∀ b : Fin 2, Q {b} ≠ 0 := by
    intro b h0
    have hr : Q.real {b} = 0 := by
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    by_cases hb : b = 0
    · rw [hb, hQ0] at hr
      norm_num at hr
    · have hb1 : b = 1 := by omega
      rw [hb1, hQ1] at hr
      norm_num at hr
  have hkl_eq : InformationTheory.klDiv P Q =
      ENNReal.ofReal ((3 / 4 : ℝ) * Real.log (750 / 999) + (1 / 4 : ℝ) * Real.log 250) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ_ne, Fin.sum_univ_two, hP0, hP1, hQ0, hQ1,
      probReal_univ, probReal_univ]
    norm_num
  have hlog250_gt : 5 < Real.log 250 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have he5 : Real.exp 5 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul 1 5]
      norm_num
    have hpow : Real.exp 1 ^ 5 < (272 / 100 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)
    linarith [show ((272 / 100 : ℝ) ^ 5) < 250 by norm_num]
  have hlog_first_ge : -(249 / 750 : ℝ) ≤ Real.log (750 / 999) := by
    have hinv : (750 / 999 : ℝ) = (999 / 750 : ℝ)⁻¹ := by norm_num
    rw [hinv, Real.log_inv]
    have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 999 / 750)
    linarith
  have hS_gt : 1 < (3 / 4 : ℝ) * Real.log (750 / 999) + (1 / 4 : ℝ) * Real.log 250 := by
    linarith
  have hkl_real : (InformationTheory.klDiv P Q).toReal =
      (3 / 4 : ℝ) * Real.log (750 / 999) + (1 / 4 : ℝ) * Real.log 250 := by
    rw [hkl_eq, ENNReal.toReal_ofReal (by linarith)]
  have hpMin : min (P.real {0}) (P.real {1}) = 1 / 4 := by
    rw [hP0, hP1]
    norm_num
  have hqMin : min (Q.real {0}) (Q.real {1}) = 1 / 1000 := by
    rw [hQ0, hQ1]
    norm_num
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_lt : Real.log 4 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he1 : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul 1 2]
      norm_num
    rw [he2]
    nlinarith
  have htv : probTvDist P Q = 249 / 1000 := by
    dsimp [P, Q]
    rw [probTvDist_bernoulliMeasure_fin2]
    norm_num [p, q]
  refine ⟨P, Q, inferInstance, inferInstance, ?_⟩
  dsimp only
  rw [hpMin, hqMin]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hkl_eq]
    exact ENNReal.ofReal_ne_top
  · linarith
  · have hlog_neg : 2 * Real.log (1 / 4 : ℝ) < 0 := by
      have h1 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
        rw [one_div, Real.log_inv]
      linarith
    exact div_neg_of_pos_of_neg (by linarith) hlog_neg
  · rw [show (1 : ℝ) / (1 / 4) = 4 by norm_num, htv, div_le_iff₀ (by positivity)]
    linarith

/-- **Csiszár–Talata reverse Pinsker inequality** on finite probability spaces: if every atom mass
of `Q` is at least `qMin` with `0 < qMin < 1`, then `klDiv P Q ≠ ⊤` and
`(klDiv P Q).toReal ≤ (-Real.log qMin / (1 - qMin)) * probTvDist P Q`. -/
theorem toReal_klDiv_le_neg_log_div_one_sub_mul_probTvDist
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {qMin : ℝ} (hq0 : 0 < qMin) (hq1 : qMin < 1) (hq : ∀ ω : Ω, qMin ≤ Q.real {ω}) :
    InformationTheory.klDiv P Q ≠ ⊤ ∧
      (InformationTheory.klDiv P Q).toReal ≤
        (-Real.log qMin / (1 - qMin)) * probTvDist P Q := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hQ_pos : ∀ ω : Ω, 0 < Q.real {ω} := fun ω ↦ hq0.trans_le (hq ω)
  have hQ_ne : ∀ ω : Ω, Q {ω} ≠ 0 := by
    intro ω h0
    have hr : Q.real {ω} = 0 := by simp [measureReal_def, h0]
    exact (hQ_pos ω).ne' hr
  have hkl_eq : InformationTheory.klDiv P Q =
      ENNReal.ofReal (∑ ω : Ω, P.real {ω} * Real.log (P.real {ω} / Q.real {ω})) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ_ne, probReal_univ, probReal_univ]
    ring_nf
  refine ⟨hkl_eq ▸ ENNReal.ofReal_ne_top, ?_⟩
  have hcoeff_nn : 0 ≤ -Real.log qMin / (1 - qMin) :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hq0.le hq1.le)) (sub_pos.mpr hq1).le
  have hterm (ω : Ω) :
      P.real {ω} * Real.log (P.real {ω} / Q.real {ω}) ≤
        (-Real.log qMin / (1 - qMin)) * max 0 (P.real {ω} - Q.real {ω}) := by
    by_cases hlt : Q.real {ω} < P.real {ω}
    · have hp_le1 : P.real {ω} ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      have hq_lt1 : Q.real {ω} < 1 := lt_of_lt_of_le hlt hp_le1
      have h1 := mul_log_div_le_of_lt (hQ_pos ω) hlt hp_le1
      have h2 := neg_log_div_one_sub_antitone hq0 (hq ω) hq_lt1
      rw [max_eq_right (sub_nonneg.mpr hlt.le)]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hlt.le))
    · have hle : P.real {ω} ≤ Q.real {ω} := le_of_not_gt hlt
      rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
      rcases (measureReal_nonneg (μ := P) (s := {ω})).eq_or_lt with hp0 | hp_pos
      · rw [← hp0, zero_mul]
      · have hlog_np : Real.log (P.real {ω} / Q.real {ω}) ≤ 0 :=
          Real.log_nonpos (div_pos hp_pos (hQ_pos ω)).le ((div_le_one (hQ_pos ω)).mpr hle)
        exact mul_nonpos_of_nonneg_of_nonpos hp_pos.le hlog_np
  have hsum_le :
      (∑ ω : Ω, P.real {ω} * Real.log (P.real {ω} / Q.real {ω})) ≤
        (-Real.log qMin / (1 - qMin)) * probTvDist P Q := by
    calc
      (∑ ω : Ω, P.real {ω} * Real.log (P.real {ω} / Q.real {ω}))
          ≤ ∑ ω : Ω, (-Real.log qMin / (1 - qMin)) * max 0 (P.real {ω} - Q.real {ω}) :=
            Finset.sum_le_sum fun ω _ ↦ hterm ω
      _ = (-Real.log qMin / (1 - qMin)) * ∑ ω : Ω, max 0 (P.real {ω} - Q.real {ω}) :=
            (Finset.mul_sum _ _ _).symm
      _ = (-Real.log qMin / (1 - qMin)) * probTvDist P Q := by
            rw [← InformationTheory.probTvDist_eq_sum_pos_part Q P, probTvDist_comm]
  rw [hkl_eq]
  by_cases hS : 0 ≤ ∑ ω : Ω, P.real {ω} * Real.log (P.real {ω} / Q.real {ω})
  · rwa [ENNReal.toReal_ofReal hS]
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hS), ENNReal.toReal_zero]
    exact mul_nonneg hcoeff_nn (probTvDist_nonneg P Q)

/-- **Sharp repaired two-sided KL–TV inequality (`\label{eq:kl}` with `Q_min`)**: on any finite
nonempty measurable space `Ω` with measurable singletons, if `Q_min = min_ω Q(ω)` satisfies
`0 < Q_min ≤ 1 / 2`, then `klDiv P Q ≠ ⊤` and
`(klDiv P Q).toReal / (2 * log (1 / Q_min)) ≤ probTvDist P Q ≤ √((klDiv P Q).toReal / 2)`. -/
theorem probTvDist_klDiv_qmin_bounds
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hq0 : 0 < Finset.univ.inf' Finset.univ_nonempty fun ω : Ω ↦ Q.real {ω})
    (hq_half : (Finset.univ.inf' Finset.univ_nonempty fun ω : Ω ↦ Q.real {ω}) ≤ 1 / 2) :
    let qMin := Finset.univ.inf' Finset.univ_nonempty fun ω : Ω ↦ Q.real {ω}
    InformationTheory.klDiv P Q ≠ ⊤ ∧
      (InformationTheory.klDiv P Q).toReal / (2 * Real.log (1 / qMin)) ≤ probTvDist P Q ∧
      probTvDist P Q ≤ √((InformationTheory.klDiv P Q).toReal / 2) := by
  let qMin := Finset.univ.inf' Finset.univ_nonempty fun ω : Ω ↦ Q.real {ω}
  have hq_le : ∀ ω : Ω, qMin ≤ Q.real {ω} :=
    fun ω ↦ Finset.inf'_le (fun x : Ω ↦ Q.real {x}) (Finset.mem_univ ω)
  obtain ⟨hfin, hrev⟩ := toReal_klDiv_le_neg_log_div_one_sub_mul_probTvDist P Q hq0
    (by linarith : qMin < 1) hq_le
  have hlog_inv : Real.log (1 / qMin) = -Real.log qMin := by
    rw [one_div, Real.log_inv]
  have h1_lt : 1 < 1 / qMin := (one_lt_div hq0).mpr (by linarith)
  have hlog_pos : 0 < Real.log (1 / qMin) := Real.log_pos h1_lt
  have hden_le : -Real.log qMin / (1 - qMin) ≤ 2 * Real.log (1 / qMin) := by
    rw [← hlog_inv, div_le_iff₀ (by linarith : 0 < 1 - qMin)]
    nlinarith
  have hkl_le : (InformationTheory.klDiv P Q).toReal ≤
      (2 * Real.log (1 / qMin)) * probTvDist P Q :=
    hrev.trans (mul_le_mul_of_nonneg_right hden_le (probTvDist_nonneg P Q))
  exact ⟨hfin, (div_le_iff₀ (by positivity)).mpr (by linarith),
    InformationTheory.probTvDist_le_sqrt_half_klDiv hfin⟩

/-- **Failure of the bounded-ratio property `\label{eq:brp}` for `\label{eq:kl}`**: even with the
repaired `Q_min` lower bound `(klDiv P Q).toReal / (2 * log (1 / Q_min))`, for every threshold `M`
there exist probability measures `P, Q` on `Fin 2` with `0 < Q_min < 1 / 2`, finite strictly
positive `klDiv P Q`, and upper-to-lower bound ratio strictly exceeding `M`. -/
theorem klDiv_qmin_bounds_ratio_unbounded (M : ℝ) :
    ∃ P Q : Measure (Fin 2), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      let qMin := min (Q.real {0}) (Q.real {1})
      0 < qMin ∧ qMin < 1 / 2 ∧
      InformationTheory.klDiv P Q ≠ ⊤ ∧
      0 < (InformationTheory.klDiv P Q).toReal / (2 * Real.log (1 / qMin)) ∧
      M < √((InformationTheory.klDiv P Q).toReal / 2) /
          ((InformationTheory.klDiv P Q).toReal / (2 * Real.log (1 / qMin))) := by
  let K : ℝ := max 1 (|M| + 1)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  let δ : ℝ := 1 / (4 * K)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp [δ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let p : unitInterval := ⟨1 / 4 + δ, ⟨by linarith, by linarith⟩⟩
  let q : unitInterval := ⟨1 / 4, by norm_num⟩
  let P : Measure (Fin 2) := bernoulliMeasure (1 : Fin 2) 0 p
  let Q : Measure (Fin 2) := bernoulliMeasure (1 : Fin 2) 0 q
  have hQ0 : Q.real {0} = 3 / 4 := by
    rw [bernoulliMeasure_fin2_real_zero]
    norm_num [q]
  have hQ1 : Q.real {1} = 1 / 4 := by
    rw [bernoulliMeasure_fin2_real_one]
  have hP0 : P.real {0} = 3 / 4 - δ := by
    rw [bernoulliMeasure_fin2_real_zero]
    change 1 - (1 / 4 + δ) = 3 / 4 - δ
    ring
  have hP1 : P.real {1} = 1 / 4 + δ := by
    rw [bernoulliMeasure_fin2_real_one]
  have hQ_ne : ∀ b : Fin 2, Q {b} ≠ 0 := by
    intro b h0
    have hr : Q.real {b} = 0 := by
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    by_cases hb : b = 0
    · rw [hb, hQ0] at hr
      norm_num at hr
    · have hb1 : b = 1 := by omega
      rw [hb1, hQ1] at hr
      norm_num at hr
  have hne : P ≠ Q := by
    intro heq
    have h1 := congrArg (fun μ : Measure (Fin 2) ↦ μ.real {1}) heq
    rw [hP1, hQ1] at h1
    linarith
  have hkl_eq : InformationTheory.klDiv P Q =
      ENNReal.ofReal ((3 / 4 - δ) * Real.log ((3 / 4 - δ) / (3 / 4)) +
        (1 / 4 + δ) * Real.log ((1 / 4 + δ) / (1 / 4))) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ_ne, Fin.sum_univ_two, hP0, hP1, hQ0, hQ1,
      probReal_univ, probReal_univ]
    ring_nf
  have hkl_fin : InformationTheory.klDiv P Q ≠ ⊤ := hkl_eq ▸ ENNReal.ofReal_ne_top
  have hkl_ne0 : InformationTheory.klDiv P Q ≠ 0 :=
    fun h0 ↦ hne (InformationTheory.klDiv_eq_zero_iff.mp h0)
  have hd_pos : 0 < (InformationTheory.klDiv P Q).toReal :=
    ENNReal.toReal_pos hkl_ne0 hkl_fin
  have hlog1 : Real.log ((3 / 4 - δ) / (3 / 4)) ≤ -(4 / 3 : ℝ) * δ := by
    have hpos : 0 < (3 / 4 - δ) / (3 / 4) := div_pos (by linarith) (by norm_num)
    have hle := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlog2 : Real.log ((1 / 4 + δ) / (1 / 4)) ≤ 4 * δ := by
    have hpos : 0 < (1 / 4 + δ) / (1 / 4) := div_pos (by linarith) (by norm_num)
    have hle := Real.log_le_sub_one_of_pos hpos
    linarith
  have hsum_le : (3 / 4 - δ) * Real.log ((3 / 4 - δ) / (3 / 4)) +
      (1 / 4 + δ) * Real.log ((1 / 4 + δ) / (1 / 4)) ≤ 16 * δ ^ 2 := by
    have ht1 : (3 / 4 - δ) * Real.log ((3 / 4 - δ) / (3 / 4)) ≤ (3 / 4 - δ) * (-(4 / 3 : ℝ) * δ) :=
      mul_le_mul_of_nonneg_left hlog1 (by linarith)
    have ht2 : (1 / 4 + δ) * Real.log ((1 / 4 + δ) / (1 / 4)) ≤ (1 / 4 + δ) * (4 * δ) :=
      mul_le_mul_of_nonneg_left hlog2 (by linarith)
    nlinarith
  have hd_le : (InformationTheory.klDiv P Q).toReal ≤ 16 * δ ^ 2 := by
    rw [hkl_eq]
    by_cases hS : 0 ≤ (3 / 4 - δ) * Real.log ((3 / 4 - δ) / (3 / 4)) +
        (1 / 4 + δ) * Real.log ((1 / 4 + δ) / (1 / 4))
    · rwa [ENNReal.toReal_ofReal hS]
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hS), ENNReal.toReal_zero]
      positivity
  have hsqrtd_le : √((InformationTheory.klDiv P Q).toReal) ≤ 4 * δ := by
    calc
      √((InformationTheory.klDiv P Q).toReal) ≤ √(16 * δ ^ 2) := Real.sqrt_le_sqrt hd_le
      _ = √((4 * δ) ^ 2) := by ring_nf
      _ = 4 * δ := Real.sqrt_sq (by positivity)
  have hqMin : min (Q.real {0}) (Q.real {1}) = 1 / 4 := by
    rw [hQ0, hQ1]
    norm_num
  have hlog4_ge1 : 1 ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  refine ⟨P, Q, inferInstance, inferInstance, ?_⟩
  dsimp only
  rw [hqMin, show (1 : ℝ) / (1 / 4) = 4 by norm_num]
  have hlb_pos : 0 < (InformationTheory.klDiv P Q).toReal / (2 * Real.log 4) :=
    div_pos hd_pos (by linarith)
  refine ⟨by norm_num, by norm_num, hkl_fin, hlb_pos, ?_⟩
  have hsqrtd_pos : 0 < √((InformationTheory.klDiv P Q).toReal) := Real.sqrt_pos.mpr hd_pos
  have hratio_eq :
      √((InformationTheory.klDiv P Q).toReal / 2) /
          ((InformationTheory.klDiv P Q).toReal / (2 * Real.log 4)) =
        (√2 * Real.log 4) / √((InformationTheory.klDiv P Q).toReal) := by
    rw [Real.sqrt_div hd_pos.le, div_eq_div_iff hlb_pos.ne' hsqrtd_pos.ne']
    have hs2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hl4 : Real.log 4 ≠ 0 := by linarith
    field_simp [hsqrtd_pos.ne', hs2, hl4]
    rw [Real.sq_sqrt hd_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hsqrt2_ge1 : (1 : ℝ) ≤ √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hnum_ge1 : 1 ≤ √2 * Real.log 4 := by nlinarith
  have h4δ : 4 * δ = K⁻¹ := by
    dsimp [δ]
    field_simp [hK_pos.ne']
  have hK_le : K ≤ (√2 * Real.log 4) / √((InformationTheory.klDiv P Q).toReal) := by
    rw [le_div_iff₀ hsqrtd_pos]
    calc
      K * √((InformationTheory.klDiv P Q).toReal)
          ≤ K * (4 * δ) := mul_le_mul_of_nonneg_left hsqrtd_le hK_pos.le
      _ = 1 := by rw [h4δ, mul_inv_cancel₀ hK_pos.ne']
      _ ≤ √2 * Real.log 4 := hnum_ge1
  have hM_lt : M < K := by
    have habs : |M| + 1 ≤ K := le_max_right _ _
    linarith [le_abs_self M]
  rw [hratio_eq]
  exact lt_of_lt_of_le hM_lt hK_le

end KullbackLeiblerBounds

/-! ### Scheffé's finite subset-supremum identity -/

section Scheffe

/-- **Scheffé's finite subset-supremum identity**: on a finite measurable space with measurable
singletons, `probTvDist P Q` equals the maximum of `P.real A - Q.real A` over all `A : Finset Ω`.
-/
theorem probTvDist_eq_sup_measureReal_sub_finset
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTvDist P Q =
      Finset.univ.sup' Finset.univ_nonempty fun A : Finset Ω ↦
        P.real (A : Set Ω) - Q.real (A : Set Ω) := by
  classical
  refine le_antisymm ?_ ?_
  · let H : Finset Ω := Finset.univ.filter fun ω : Ω ↦ Q.real {ω} < P.real {ω}
    have hH : (H : Set Ω) = {ω : Ω | Q.real {ω} < P.real {ω}} := by
      ext ω
      simp [H]
    rw [probTvDist_eq_measureReal_sub_singleton_lt P Q, ← hH]
    exact Finset.le_sup' (fun A : Finset Ω ↦ P.real (A : Set Ω) - Q.real (A : Set Ω))
      (Finset.mem_univ H)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun A _ ↦ ?_
    exact (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist P Q A.measurableSet)

end Scheffe

/-! ### Coordinatewise data-processing reduction to product Bernoulli measures -/

section BernoulliReduction

private lemma map_ite_mem_eq_bernoulliMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] :
    μ.map (fun ω ↦ if ω ∈ A then (1 : Fin 2) else 0) =
      bernoulliMeasure (1 : Fin 2) 0 ⟨μ.real A, by simp⟩ := by
  let f : α → Fin 2 := fun ω ↦ if ω ∈ A then (1 : Fin 2) else 0
  have hf : Measurable f := Measurable.ite hA measurable_const measurable_const
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  have hreal : (μ.map f).real {b} =
      (bernoulliMeasure (1 : Fin 2) 0 ⟨μ.real A, by simp⟩).real {b} := by
    rw [measureReal_def, Measure.map_apply hf (measurableSet_singleton b), ← measureReal_def]
    fin_cases b
    · dsimp
      have hpre : f ⁻¹' {(0 : Fin 2)} = Aᶜ := by
        ext ω
        simp [f]
      rw [hpre, probReal_compl_eq_one_sub hA, bernoulliMeasure_fin2_real_zero]
    · dsimp
      have hpre : f ⁻¹' {(1 : Fin 2)} = A := by
        ext ω
        simp [f]
      rw [hpre, bernoulliMeasure_fin2_real_one]
  calc
    (μ.map f) {b} = ENNReal.ofReal ((μ.map f).real {b}) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ = ENNReal.ofReal ((bernoulliMeasure (1 : Fin 2) 0 ⟨μ.real A, by simp⟩).real {b}) := by
      rw [hreal]
    _ = bernoulliMeasure (1 : Fin 2) 0 ⟨μ.real A, by simp⟩ {b} := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **Coordinatewise Bernoulli reduction** for heterogeneous product measures: for any finite
families of probability measures `P, Q`, there exist Bernoulli parameters `p, q : ι → unitInterval`
having the exact same `marginalTvSeq` and product TV at most `probTvDist (Measure.pi P)
(Measure.pi Q)`. -/
theorem exists_bernoulliProduct_le_pi
    {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P Q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    ∃ p q : ι → unitInterval,
      marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i)) =
        marginalTvSeq P Q ∧
      probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) ≤
        probTvDist (Measure.pi P) (Measure.pi Q) := by
  classical
  choose A hA_meas hA_eq using fun i ↦ exists_measurableSet_probTvDist_eq (P i) (Q i)
  let p : ι → unitInterval := fun i ↦ ⟨(P i).real (A i), by simp⟩
  let q : ι → unitInterval := fun i ↦ ⟨(Q i).real (A i), by simp⟩
  let f : ∀ i, Ω i → Fin 2 := fun i ω ↦ if ω ∈ A i then (1 : Fin 2) else 0
  have hf : ∀ i, Measurable (f i) :=
    fun i ↦ Measurable.ite (hA_meas i) measurable_const measurable_const
  let κ : ∀ i, Kernel (Ω i) (Fin 2) := fun i ↦ Kernel.deterministic (f i) (hf i)
  have hcompP : ∀ i, κ i ∘ₘ P i = bernoulliMeasure (1 : Fin 2) 0 (p i) := fun i ↦ by
    rw [Measure.deterministic_comp_eq_map]
    exact map_ite_mem_eq_bernoulliMeasure (P i) (hA_meas i)
  have hcompQ : ∀ i, κ i ∘ₘ Q i = bernoulliMeasure (1 : Fin 2) 0 (q i) := fun i ↦ by
    rw [Measure.deterministic_comp_eq_map]
    exact map_ite_mem_eq_bernoulliMeasure (Q i) (hA_meas i)
  refine ⟨p, q, ?_, ?_⟩
  · ext i
    rw [marginalTvSeq_ofLp, marginalTvSeq_ofLp, probTvDist_bernoulliMeasure_fin2]
    change |(P i).real (A i) - (Q i).real (A i)| = probTvDist (P i) (Q i)
    rw [← hA_eq i, abs_of_nonneg (probTvDist_nonneg (P i) (Q i))]
  · rw [bernoulliProductMeasure_def, bernoulliProductMeasure_def]
    simp_rw [← hcompP, ← hcompQ]
    exact probTvDist_pi_comp_le κ P Q

/-- **Reduction to `Fin n` product Bernoulli measures**: any lower bound
`φ ‖marginalTvSeq ...‖ ≤ probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q)` valid
for all `n : ℕ` and `p, q : Fin n → unitInterval` extends unconditionally to arbitrary finite
families of probability measures on heterogeneous measurable spaces. -/
theorem probTvDist_pi_lower_of_bernoulli (φ : ℝ → ℝ)
    (hber : ∀ (n : ℕ) (p q : Fin n → unitInterval),
      φ ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))‖ ≤
        probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q))
    {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P Q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    φ ‖marginalTvSeq P Q‖ ≤ probTvDist (Measure.pi P) (Measure.pi Q) := by
  classical
  obtain ⟨p, q, hmtv, htv⟩ := exists_bernoulliProduct_le_pi P Q
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let p' : Fin (Fintype.card ι) → unitInterval := p ∘ e
  let q' : Fin (Fintype.card ι) → unitInterval := q ∘ e
  have hnorm :
      ‖marginalTvSeq (fun j ↦ bernoulliMeasure (1 : Fin 2) 0 (p' j))
          (fun j ↦ bernoulliMeasure (1 : Fin 2) 0 (q' j))‖ =
        ‖marginalTvSeq P Q‖ := by
    rw [← hmtv, norm_marginalTvSeq_eq, norm_marginalTvSeq_eq]
    congr 1
    exact e.sum_comp fun i ↦
      probTvDist (bernoulliMeasure (1 : Fin 2) 0 (p i))
        (bernoulliMeasure (1 : Fin 2) 0 (q i)) ^ 2
  let em := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Fin 2) e
  have hPmap : (bernoulliProductMeasure p').map em = bernoulliProductMeasure p := by
    rw [bernoulliProductMeasure_def, bernoulliProductMeasure_def]
    exact Measure.pi_map_piCongrLeft e (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
  have hQmap : (bernoulliProductMeasure q').map em = bernoulliProductMeasure q := by
    rw [bernoulliProductMeasure_def, bernoulliProductMeasure_def]
    exact Measure.pi_map_piCongrLeft e (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))
  have hber_tv :
      probTvDist (bernoulliProductMeasure p') (bernoulliProductMeasure q') =
        probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) := by
    rw [← hPmap, ← hQmap, probTvDist_map_eq_of_measurableEquiv em]
  calc
    φ ‖marginalTvSeq P Q‖
        = φ ‖marginalTvSeq (fun j ↦ bernoulliMeasure (1 : Fin 2) 0 (p' j))
            (fun j ↦ bernoulliMeasure (1 : Fin 2) 0 (q' j))‖ := by rw [hnorm]
    _ ≤ probTvDist (bernoulliProductMeasure p') (bernoulliProductMeasure q') :=
          hber (Fintype.card ι) p' q'
    _ = probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) := hber_tv
    _ ≤ probTvDist (Measure.pi P) (Measure.pi Q) := htv

end BernoulliReduction

end Papers.arxiv_2409_10368
