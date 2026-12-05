module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beatrice Bertolotti, Matteo Russo, Chris
   Schwiegelshohn, Sudarshan Shyam, "Simple and Optimal Sublinear Algorithms for Mean
   Estimation", arXiv:2406.05254, https://arxiv.org/abs/2406.05254. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.IID
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Preliminaries for Sublinear Mean Estimation

Core definitions and Section 2 preliminaries for Beatrice Bertolotti, Matteo Russo,
Chris Schwiegelshohn, and Sudarshan Shyam, *Simple and Optimal Sublinear Algorithms for Mean
Estimation* (`arXiv:2406.05254`, `main.tex`).

## Main definitions

* `Papers.arxiv_2406_05254.pointMean`: exact mean of a finite indexed family of points in a real
  inner product space (`main.tex:225`).
* `Papers.arxiv_2406_05254.sqCost`, `Papers.arxiv_2406_05254.optCost`: sum of squared
  Euclidean distances and optimal cost (`main.tex:174,226`).
* `Papers.arxiv_2406_05254.IsApproxMean`: `(1 + ε)`-approximate Euclidean mean (`main.tex:176`).
* `Papers.arxiv_2406_05254.empiricalMean`, `Papers.arxiv_2406_05254.meanEstimatePMF`:
  empirical mean and Algorithm 1 (`\label{alg:empirical}`, `main.tex:186-196`).
* `Papers.arxiv_2406_05254.goodRadius`, `Papers.arxiv_2406_05254.EventE`,
  `Papers.arxiv_2406_05254.IsGammaGood`: good empirical mean predicates and event `E`
  (`main.tex:303-311,639`).

## Main results

* `Papers.arxiv_2406_05254.mean_variance_decomposition`: High Dimensional Mean-Variance
  Decomposition (`\label{lem:magic}`, `main.tex:234-251`).
* `Papers.arxiv_2406_05254.isApproxMean_iff_norm_sub_le`: characterization of `(1 + ε)`-approx
  means (`main.tex:240`).
* `Papers.arxiv_2406_05254.inaba_expected_sq_dist`: Lemma 1 of Inaba–Katoh–Imai
  (`\label{lem:inaba}`, `main.tex:227-230`).
* `Papers.arxiv_2406_05254.markov_empiricalMean_gt`: Markov bound on the failure probability of a
  single empirical mean (`main.tex:320-324,706`).
-/

public section

namespace Papers.arxiv_2406_05254

open scoped RealInnerProductSpace BigOperators ENNReal
open Finset

section PointSet

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The mean `μ(A) = (1 / |A|) ∑_{p ∈ A} p` of a finite indexed point family (`main.tex:225`). -/
@[expose] noncomputable def pointMean (A : ι → E) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, A i

/-- The 1-means objective `∑_{p ∈ A} ‖p - c‖^2` at candidate center `c` (`main.tex:174`). -/
@[expose] noncomputable def sqCost (A : ι → E) (c : E) : ℝ :=
  ∑ i, ‖A i - c‖ ^ 2

/-- The optimal 1-means cost `OPT = ∑_{p ∈ A} ‖p - μ(A)‖^2` (`main.tex:226`). -/
@[expose] noncomputable def optCost (A : ι → E) : ℝ :=
  sqCost A (pointMean A)

/-- `c` is a `(1 + ε)`-approximate Euclidean mean of `A` (`main.tex:176`). -/
@[expose] def IsApproxMean (A : ι → E) (ε : ℝ) (c : E) : Prop :=
  sqCost A c ≤ (1 + ε) * optCost A

/-- The empirical mean `μ̂(S) = (1 / |S|) ∑_{j} A (S j)` of an `s`-point sample (`main.tex:191`). -/
@[expose] noncomputable def empiricalMean (A : ι → E) {s : ℕ} (S : Fin s → ι) : E :=
  (s : ℝ)⁻¹ • ∑ j, A (S j)

/-- The target radius `r = (1 / 11) √(ε · OPT / n)` used in Section 3 (`main.tex:303`). -/
@[expose] noncomputable def goodRadius (A : ι → E) (ε : ℝ) : ℝ :=
  (1 / 11 : ℝ) * √(ε * optCost A / Fintype.card ι)

/-- An estimate `x` is `γ`-good if `‖x - μ(A)‖ ≤ γ √(ε · OPT / n)` (`main.tex:639`). -/
@[expose] def IsGammaGood (A : ι → E) (ε γ : ℝ) (x : E) : Prop :=
  ‖x - pointMean A‖ ≤ γ * √(ε * optCost A / Fintype.card ι)

/-- The number of empirical means in `P` within distance `r` of `pointMean A`. -/
noncomputable def goodCount (A : ι → E) (r : ℝ) {m : ℕ} (P : Fin m → E) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => ‖P j - pointMean A‖ ≤ r).card

/-- Event `E`: at least `(7 / 10) * m` empirical means are within `goodRadius A ε` of `μ(A)`
(`eq:eventE`, `main.tex:309-311`). -/
@[expose] def EventE (A : ι → E) (ε : ℝ) {m : ℕ} (P : Fin m → E) : Prop :=
  (7 / 10 : ℝ) * m ≤ goodCount A (goodRadius A ε) P

/-- Algorithm 1 (`\label{alg:empirical}`, `MeanEstimate`): draw `m` independent uniform subsamples
of size `s`, compute each empirical mean, and apply `agg` (`main.tex:186-196`). -/
@[expose] noncomputable def meanEstimatePMF [Nonempty ι] (A : ι → E) (m s : ℕ)
    (agg : (Fin m → E) → E) : PMF E :=
  (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype (Fin s → ι)) m).map
    fun ω => agg (fun i => empiricalMean A (ω i))

/-- Explicit average formula for `pointMean A`. -/
theorem pointMean_eq_inv_card_smul_sum (A : ι → E) :
    pointMean A = (Fintype.card ι : ℝ)⁻¹ • ∑ i, A i :=
  rfl

omit [InnerProductSpace ℝ E] in
/-- Explicit squared-distance sum formula for `sqCost A c`. -/
theorem sqCost_eq_sum_norm_sq (A : ι → E) (c : E) :
    sqCost A c = ∑ i, ‖A i - c‖ ^ 2 :=
  rfl

/-- `optCost A` is the squared-distance cost at `pointMean A`. -/
theorem optCost_eq_sqCost_pointMean (A : ι → E) :
    optCost A = sqCost A (pointMean A) :=
  rfl

/-- Characterization of `(1 + ε)`-approximate means by squared-distance cost. -/
theorem isApproxMean_iff_sqCost_le (A : ι → E) (ε : ℝ) (c : E) :
    IsApproxMean A ε c ↔ sqCost A c ≤ (1 + ε) * optCost A :=
  Iff.rfl

omit [Fintype ι] in
/-- Explicit average formula for `empiricalMean A S`. -/
theorem empiricalMean_eq_inv_smul_sum (A : ι → E) {s : ℕ} (S : Fin s → ι) :
    empiricalMean A S = (s : ℝ)⁻¹ • ∑ j, A (S j) :=
  rfl

/-- Explicit square-root formula for `goodRadius A ε`. -/
theorem goodRadius_eq_sqrt (A : ι → E) (ε : ℝ) :
    goodRadius A ε = (1 / 11 : ℝ) * √(ε * optCost A / Fintype.card ι) :=
  rfl

/-- Characterization of `IsGammaGood` by Euclidean distance to `pointMean A`. -/
theorem isGammaGood_iff_norm_sub_le (A : ι → E) (ε γ : ℝ) (x : E) :
    IsGammaGood A ε γ x ↔ ‖x - pointMean A‖ ≤ γ * √(ε * optCost A / Fintype.card ι) :=
  Iff.rfl

/-- Being `(1 / 11)`-good is equivalent to lying within `goodRadius A ε` of `pointMean A`. -/
theorem isGammaGood_one_eleventh_iff (A : ι → E) (ε : ℝ) (x : E) :
    IsGammaGood A ε (1 / 11) x ↔ ‖x - pointMean A‖ ≤ goodRadius A ε :=
  Iff.rfl

/-- `goodCount A r P` equals the filtered cardinality under any decidability instance. -/
theorem goodCount_eq_card_filter (A : ι → E) (r : ℝ) {m : ℕ} (P : Fin m → E)
    [DecidablePred fun j : Fin m => ‖P j - pointMean A‖ ≤ r] :
    goodCount A r P = (Finset.univ.filter fun j : Fin m => ‖P j - pointMean A‖ ≤ r).card := by
  unfold goodCount
  congr 1
  ext j
  simp

/-- Characterization of `EventE` as a cardinality lower bound under any decidability instance. -/
theorem eventE_iff_card_filter_ge (A : ι → E) (ε : ℝ) {m : ℕ} (P : Fin m → E)
    [DecidablePred fun j : Fin m => ‖P j - pointMean A‖ ≤ goodRadius A ε] :
    EventE A ε P ↔
      (7 / 10 : ℝ) * m ≤
        (Finset.univ.filter fun j : Fin m => ‖P j - pointMean A‖ ≤ goodRadius A ε).card := by
  unfold EventE
  rw [goodCount_eq_card_filter]

/-- `meanEstimatePMF` as the pushforward of `m` i.i.d. uniform `s`-subsamples. -/
theorem meanEstimatePMF_eq_map_iid [Nonempty ι] (A : ι → E) (m s : ℕ)
    (agg : (Fin m → E) → E) :
    meanEstimatePMF A m s agg =
      (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype (Fin s → ι)) m).map
        fun ω => agg (fun i => empiricalMean A (ω i)) :=
  rfl

/-- Sum of centered points vanishes for any nonempty finite family. -/
theorem sum_sub_pointMean [Nonempty ι] (A : ι → E) :
    ∑ i, (A i - pointMean A) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    pointMean, smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]

/-- `optCost A` is always nonnegative. -/
theorem optCost_nonneg (A : ι → E) : 0 ≤ optCost A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `goodRadius A ε` is always nonnegative. -/
theorem goodRadius_nonneg (A : ι → E) (ε : ℝ) : 0 ≤ goodRadius A ε := by
  unfold goodRadius
  positivity

/-- **High Dimensional Mean-Variance Decomposition** (`\label{lem:magic}`, `main.tex:234-251`):
for any finite point family `A` and center `c`,
`∑_{p ∈ A} ‖p - c‖^2 = ∑_{p ∈ A} ‖p - μ(A)‖^2 + |A| · ‖μ(A) - c‖^2`. -/
theorem mean_variance_decomposition [Nonempty ι] (A : ι → E) (c : E) :
    sqCost A c = optCost A + (Fintype.card ι : ℝ) * ‖pointMean A - c‖ ^ 2 := by
  have hzero : ∑ i, ⟪A i - pointMean A, pointMean A - c⟫ = 0 := by
    rw [← sum_inner, sum_sub_pointMean, inner_zero_left]
  unfold optCost sqCost
  have hexp : ∀ i, ‖A i - c‖ ^ 2 =
      ‖A i - pointMean A‖ ^ 2 + 2 * ⟪A i - pointMean A, pointMean A - c⟫ +
        ‖pointMean A - c‖ ^ 2 := fun i => by
    have hsplit : A i - c = (A i - pointMean A) + (pointMean A - c) := by abel
    rw [hsplit, norm_add_sq_real]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The mean uniquely minimizes `sqCost A`. -/
theorem optCost_le_sqCost [Nonempty ι] (A : ι → E) (c : E) :
    optCost A ≤ sqCost A c := by
  rw [mean_variance_decomposition]
  have h : 0 ≤ (Fintype.card ι : ℝ) * ‖pointMean A - c‖ ^ 2 := by positivity
  linarith

/-- Characterization of `(1 + ε)`-approximate means (`main.tex:240`): `c` is a
`(1 + ε)`-approximate mean of `A` iff `‖c - μ(A)‖ ≤ √(ε · OPT / |A|)`. -/
theorem isApproxMean_iff_norm_sub_le [Nonempty ι] (A : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (c : E) :
    IsApproxMean A ε c ↔ ‖c - pointMean A‖ ≤ √(ε * optCost A / Fintype.card ι) := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hnonneg : 0 ≤ ε * optCost A / Fintype.card ι :=
    div_nonneg (mul_nonneg hε (optCost_nonneg A)) hcard.le
  unfold IsApproxMean
  rw [mean_variance_decomposition, norm_sub_rev (pointMean A) c]
  constructor
  · intro h
    have hsq : ‖c - pointMean A‖ ^ 2 ≤ ε * optCost A / Fintype.card ι := by
      rw [le_div_iff₀ hcard]
      linarith
    calc ‖c - pointMean A‖ = √(‖c - pointMean A‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(ε * optCost A / Fintype.card ι) := Real.sqrt_le_sqrt hsq
  · intro h
    have hsq : ‖c - pointMean A‖ ^ 2 ≤ ε * optCost A / Fintype.card ι := by
      calc ‖c - pointMean A‖ ^ 2 ≤ (√(ε * optCost A / Fintype.card ι)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = ε * optCost A / Fintype.card ι := Real.sq_sqrt hnonneg
    have hmul : (Fintype.card ι : ℝ) * ‖c - pointMean A‖ ^ 2 ≤ ε * optCost A := by
      rwa [le_div_iff₀ hcard, mul_comm] at hsq
    linarith

/-- `IsGammaGood A ε 1 c` is equivalent to `IsApproxMean A ε c` for `0 ≤ ε`. -/
theorem isGammaGood_one_iff [Nonempty ι] (A : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (c : E) :
    IsGammaGood A ε 1 c ↔ IsApproxMean A ε c := by
  rw [IsGammaGood, one_mul, isApproxMean_iff_norm_sub_le A hε]

/-- Being within `11 * goodRadius A ε` of the mean implies `(1 + ε)`-approximation. -/
theorem isApproxMean_of_le_eleven_goodRadius [Nonempty ι] (A : ι → E) {ε : ℝ} (hε : 0 ≤ ε)
    {c : E} (hc : ‖c - pointMean A‖ ≤ 11 * goodRadius A ε) :
    IsApproxMean A ε c := by
  rw [isApproxMean_iff_norm_sub_le A hε]
  unfold goodRadius at hc
  linarith

/-- **Lemma 1 of Inaba–Katoh–Imai** (`\label{lem:inaba}`, `main.tex:227-230`): for `s ≥ 1`
independent uniform samples `S` from `A`,
`𝔼 [‖μ(A) - μ̂(S)‖^2] = (1 / s) · (OPT / |A|)`. -/
theorem inaba_expected_sq_dist [Nonempty ι] (A : ι → E) {s : ℕ} (hs : 0 < s) :
    (𝔼 S : Fin s → ι, ‖pointMean A - empiricalMean A S‖ ^ 2) =
      (s : ℝ)⁻¹ * (optCost A / Fintype.card ι) := by
  classical
  have hs' : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiff : ∀ S : Fin s → ι,
      pointMean A - empiricalMean A S =
        -((s : ℝ)⁻¹ • ∑ j : Fin s, (A (S j) - pointMean A)) := by
    intro S
    rw [empiricalMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hs',
      one_smul, neg_sub]
  have hnorm : ∀ S : Fin s → ι,
      ‖pointMean A - empiricalMean A S‖ ^ 2 =
        (s : ℝ)⁻¹ ^ 2 * ∑ j : Fin s, ∑ l : Fin s,
          ⟪A (S j) - pointMean A, A (S l) - pointMean A⟫ := by
    intro S
    rw [hdiff S, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg s)),
      mul_pow, ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
  simp_rw [hnorm]
  rw [← Finset.mul_expect, Finset.expect_sum_comm]
  have hpair : ∀ j : Fin s,
      (𝔼 S : Fin s → ι, ∑ l : Fin s, ⟪A (S j) - pointMean A, A (S l) - pointMean A⟫) =
        optCost A / Fintype.card ι := by
    intro j
    rw [Finset.expect_sum_comm]
    have hdiag : (𝔼 S : Fin s → ι, ⟪A (S j) - pointMean A, A (S j) - pointMean A⟫) =
        optCost A / Fintype.card ι := by
      have heq : (𝔼 S : Fin s → ι, ⟪A (S j) - pointMean A, A (S j) - pointMean A⟫) =
          𝔼 a : ι, ⟪A a - pointMean A, A a - pointMean A⟫ := by
        rw [← Fintype.expect_expect_update (fun S : Fin s → ι =>
          ⟪A (S j) - pointMean A, A (S j) - pointMean A⟫) j]
        simp only [Function.update_self, Finset.expect_const, Finset.univ_nonempty]
      rw [heq]
      simp_rw [real_inner_self_eq_norm_sq]
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, optCost, sqCost]
    have hoff : ∀ l : Fin s, l ≠ j →
        (𝔼 S : Fin s → ι, ⟪A (S j) - pointMean A, A (S l) - pointMean A⟫) = 0 := by
      intro l hlj
      rw [Fintype.expect_apply_pair (F := fun a b => ⟪A a - pointMean A, A b - pointMean A⟫)
        hlj.symm]
      have hinner : ∀ a : ι,
          (𝔼 b : ι, ⟪A a - pointMean A, A b - pointMean A⟫) = 0 := by
        intro a
        rw [Finset.expect_eq_sum_div_card, ← inner_sum, sum_sub_pointMean, inner_zero_right,
          zero_div]
      simp_rw [hinner]
      simp
    rw [Finset.sum_eq_single j (fun l _ hlj => hoff l hlj) (fun hj => absurd (mem_univ j) hj),
      hdiag]
  simp_rw [hpair]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- PMF form of Lemma 1 of Inaba–Katoh–Imai. -/
theorem inaba_pmf_sum_sq_dist [Nonempty ι] (A : ι → E) {s : ℕ} (hs : 0 < s) :
    (∑ S : Fin s → ι,
      (Cslib.Probability.PMF.uniformOfFintype (Fin s → ι) S).toReal *
        ‖pointMean A - empiricalMean A S‖ ^ 2) =
      (s : ℝ)⁻¹ * (optCost A / Fintype.card ι) := by
  have hunif : ∀ S : Fin s → ι,
      (Cslib.Probability.PMF.uniformOfFintype (Fin s → ι) S).toReal =
        (Fintype.card (Fin s → ι) : ℝ)⁻¹ := by
    intro S
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hunif, ← Finset.mul_sum]
  rw [← div_eq_inv_mul, ← Finset.card_univ, ← Finset.expect_eq_sum_div_card,
    inaba_expected_sq_dist A hs]

/-- If `optCost A = 0`, every point in `A` equals `pointMean A`. -/
theorem eq_pointMean_of_optCost_eq_zero {A : ι → E} (hopt : optCost A = 0)
    (i : ι) : A i = pointMean A := by
  have hsum : ∑ k : ι, ‖A k - pointMean A‖ ^ 2 = 0 := hopt
  have hsq : ‖A i - pointMean A‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hsum i (mem_univ i)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- If `optCost A = 0`, every empirical mean of `s ≥ 1` points equals `pointMean A`. -/
theorem empiricalMean_eq_pointMean_of_optCost_eq_zero {A : ι → E}
    (hopt : optCost A = 0) {s : ℕ} (hs : 0 < s) (S : Fin s → ι) :
    empiricalMean A S = pointMean A := by
  have hs' : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [empiricalMean]
  simp_rw [eq_pointMean_of_optCost_eq_zero hopt]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hs', one_smul]

/-- Markov's inequality combined with `inaba_expected_sq_dist`: for `s ≥ 1` and `ε, γ > 0`,
the probability that an empirical mean fails to be `γ`-good is at most `1 / (s * ε * γ ^ 2)`. -/
theorem prob_not_isGammaGood_le [Nonempty ι] (A : ι → E) {s : ℕ} (hs : 0 < s)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin s → ι)).toOuterMeasure
      {S | ¬ IsGammaGood A ε γ (empiricalMean A S)}).toReal ≤
      1 / ((s : ℝ) * ε * γ ^ 2) := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_lt_of_le (optCost_nonneg A) with hopt0 | hopt_pos
  · have hzero : optCost A = 0 := hopt0.symm
    have hempty : {S : Fin s → ι | ¬ IsGammaGood A ε γ (empiricalMean A S)} = ∅ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, IsGammaGood]
      rw [empiricalMean_eq_pointMean_of_optCost_eq_zero hzero hs S, sub_self, norm_zero, hzero,
        mul_zero, zero_div, Real.sqrt_zero, mul_zero]
    rw [hempty, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    simp only [Set.mem_empty_iff_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    positivity
  · set Rsq : ℝ := γ ^ 2 * (ε * optCost A / Fintype.card ι)
    have hRsq_pos : 0 < Rsq := by positivity
    have hmarkov : Rsq * ((Cslib.Probability.PMF.uniformOfFintype (Fin s → ι)).toOuterMeasure
        {S | ¬ IsGammaGood A ε γ (empiricalMean A S)}).toReal ≤
        ∑ S : Fin s → ι,
          (Cslib.Probability.PMF.uniformOfFintype (Fin s → ι) S).toReal *
            ‖pointMean A - empiricalMean A S‖ ^ 2 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hS : S ∈ {S | ¬ IsGammaGood A ε γ (empiricalMean A S)}
      · simp only [hS, ↓reduceIte, mul_one]
        have hgt : γ * √(ε * optCost A / Fintype.card ι) < ‖empiricalMean A S - pointMean A‖ := by
          simpa [IsGammaGood, not_le] using hS
        have hsq : Rsq ≤ ‖pointMean A - empiricalMean A S‖ ^ 2 := by
          rw [norm_sub_rev]
          have h1 : (γ * √(ε * optCost A / Fintype.card ι)) ^ 2 ≤
              ‖empiricalMean A S - pointMean A‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hgt.le 2
          rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
        rw [mul_comm Rsq]
        exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
      · simp only [hS, ↓reduceIte, mul_zero]
        positivity
    rw [inaba_pmf_sum_sq_dist A hs] at hmarkov
    have hle : ((Cslib.Probability.PMF.uniformOfFintype (Fin s → ι)).toOuterMeasure
        {S | ¬ IsGammaGood A ε γ (empiricalMean A S)}).toReal ≤
        ((s : ℝ)⁻¹ * (optCost A / Fintype.card ι)) / Rsq :=
      (le_div_iff₀' hRsq_pos).mpr hmarkov
    refine hle.trans_eq ?_
    have hs' : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
    have hopt' : optCost A ≠ 0 := hopt_pos.ne'
    have hcard' : (Fintype.card ι : ℝ) ≠ 0 := hcard_pos.ne'
    have hε' : ε ≠ 0 := hε.ne'
    have hγ' : γ ≠ 0 := hγ.ne'
    dsimp only [Rsq]
    field_simp

/-- Pushing forward a probabilistic guarantee on the empirical means through an aggregation
routine `agg` in Algorithm 1 (`meanEstimatePMF`). -/
theorem meanEstimatePMF_prob_ge [Nonempty ι] (A : ι → E) (m s : ℕ)
    (agg : (Fin m → E) → E) (G : Set (Fin m → E)) (Q : Set E)
    (hagg : ∀ P ∈ G, agg P ∈ Q) :
    ((Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.uniformOfFintype (Fin s → ι)) m).toOuterMeasure
        {ω | (fun i => empiricalMean A (ω i)) ∈ G}).toReal ≤
      ((meanEstimatePMF A m s agg).toOuterMeasure Q).toReal := by
  have hsub : {ω : Fin m → Fin s → ι | (fun i => empiricalMean A (ω i)) ∈ G} ⊆
      (fun ω => agg (fun i => empiricalMean A (ω i))) ⁻¹' Q := fun _ hω => hagg _ hω
  rw [meanEstimatePMF, PMF.toOuterMeasure_map_apply]
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.OuterMeasure.mono _ hsub)

end PointSet

end Papers.arxiv_2406_05254
