/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shai Ben-David, Alex Bie, Gautam Kamath,
   Tosca Lechner, "Distribution Learnability and Robustness", arXiv:2406.17814 (v1),
   https://arxiv.org/abs/2406.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2406_17814.Defs
public import Papers.arxiv_2406_17814.KnownCorruption
public import Papers.arxiv_2406_17814.LowerBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Source Statement-Adjustment Counterexamples and Witnesses (`arXiv:2406.17814v1`)

This module records formal counterexamples and non-vacuity witnesses for the minor statement
discrepancies in Shai Ben-David, Alex Bie, Gautam Kamath, and Tosca Lechner,
*Distribution Learnability and Robustness* (`arXiv:2406.17814v1`), explaining the sharp repairs
used in `Defs.lean`, `LowerBound.lean`, `SampleCompression.lean`, and `KnownCorruption.lean`:

1. `def:robust-learnability` (`Arxiv_version.tex:158-166`): `∃ α : ℝ` (including `α ≤ 0`) fails
   even on singleton classes, motivating `0 < α` (`L159`, `IsRobustlyLearnable`).
2. `claim:Q_grealizable` (`Arxiv_version.tex:449-454`): omitting the ceiling in
   `log(1 / δ) * g(⌊1 / ε⌋)` gives sample size `0` when `log 2 * g 1 < 1`.
3. `def:weak-learn` (`Arxiv_version.tex:581-585`): the literal `< δ` typo accepts bogus constant
   learners and contradicts realizable learners.
4. `thm:knowncorruptionsubtractive` (`Arxiv_version.tex:1353-1356`) and Claims (`L640-642`,
   `L1375-1377`): `0 ≤ η ≤ 1 / (16 * α)` fails at the endpoint `η = 0`, where `Q_g` is
   learnable.
5. `JainOR22` adaptation proof (`Arxiv_version.tex:1336-1344`): the unclamped grid hits `η_j ≥ 1`
   and `∅` satisfies known-additive/subtractive vacuously while failing `IsAlphaRobustlyLearnable`.
6. `def_robustcompression` (`Arxiv_version.tex:1896-1904`): both literal `distToClass ... C ≤ r+ε`
   and fixed-radius `probTvDist ... p ≤ r + ε` hold for `Q_g` at `r = 1`, breaking ABHLMP20 Thm 4.5.
7. Size-1 compression sample size (`Arxiv_version.tex:1931`): `10 / g(ε)` shrinks to `0`, making
   the literal claim false on `Q_g (fun t ↦ t ^ 2)`.

All declarations are encapsulated inside `namespace Papers.«arxiv-2406.17814»`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_17814

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped BigOperators ENNReal NNReal

/-! ### 1. `def:robust-learnability` (`L158-166`): `α ≤ 0` fails on `{δ_{(0,0)}}` -/

section DefRobustLearnabilityErratum

private lemma probTvDist_dirac_ne {z w : ℕ × ℕ} (hzw : z ≠ w) :
    probTvDist (diracNatPair z : Measure (ℕ × ℕ)) (diracNatPair w : Measure (ℕ × ℕ)) = 1 := by
  rw [toMeasure_diracNatPair, toMeasure_diracNatPair, probTvDist_dirac_left,
    Measure.real_def, Measure.dirac_apply' _ (measurableSet_singleton z)]
  simp [hzw]

/-- Witness and counterexample for `def:robust-learnability` (`Arxiv_version.tex:165`):
the singleton class `C = {diracNatPair (0, 0)}` is `1`-robustly learnable (non-vacuity), yet fails
`IsAlphaRobustlyLearnable C α` for every `α ≤ 0` (even `α = 0`). -/
theorem literalRobustNonpos_witness :
    let C : Set (ProbabilityMeasure (ℕ × ℕ)) := {diracNatPair (0, 0)}
    IsAlphaRobustlyLearnable C 1 ∧ ∀ α : ℝ, α ≤ 0 → ¬ IsAlphaRobustlyLearnable C α := by
  intro C
  refine ⟨?_, fun α hα hlearn ↦ ?_⟩
  · refine (isAlphaRobustlyLearnable_iff C 1).mpr ⟨⟨diracNatPair (0, 0), rfl⟩,
      fun _ _ n ↦ Kernel.deterministic (fun _ ↦ diracNatPair (0, 0)) measurable_const,
      fun _ _ _ ↦ inferInstance, fun _ _ ↦ 0, fun p ε δ hε0 _ hδ0 _ n _ ↦ ?_⟩
    rw [learnsDist_deterministic_iff]
    have hdist : distToClass p C =
        probTvDist (p : Measure (ℕ × ℕ)) (diracNatPair (0, 0) : Measure (ℕ × ℕ)) := by
      rw [distToClass_def, Set.image_singleton, csInf_singleton]
    have huniv : {S : Fin n → ℕ × ℕ |
        probTvDist (diracNatPair (0, 0) : Measure (ℕ × ℕ)) (p : Measure (ℕ × ℕ)) ≤
          1 * distToClass p C + ε} = Set.univ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [hdist, probTvDist_comm]
      linarith
    rw [huniv, probReal_univ]
    linarith
  · rw [isAlphaRobustlyLearnable_iff] at hlearn
    rcases hlearn with ⟨_, A, hK, nC, hspec⟩
    by_cases hα0 : α < 0
    · let ε : ℝ := min (1 / 4 : ℝ) (-α / 2)
      have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
      have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have _ := hK ε (1 / 2) (nC ε (1 / 2))
      have hL := hspec (diracNatPair (1, 0)) hε0 hε1 (δ := 1 / 2)
        (by norm_num) (by norm_num) le_rfl
      have hdist1 : distToClass (diracNatPair (1, 0)) C = 1 := by
        rw [distToClass_def, Set.image_singleton, csInf_singleton]
        exact probTvDist_dirac_ne (by decide)
      rw [learnsDist_iff, hdist1] at hL
      have hemp : {q : ProbabilityMeasure (ℕ × ℕ) |
          probTvDist (q : Measure (ℕ × ℕ)) (diracNatPair (1, 0) : Measure (ℕ × ℕ)) ≤
            α * 1 + ε} = ∅ := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have h1 : ε ≤ -α / 2 := min_le_right _ _
        linarith [probTvDist_nonneg (q : Measure (ℕ × ℕ)) (diracNatPair (1, 0) : Measure (ℕ × ℕ))]
      rw [hemp, measureReal_empty] at hL
      linarith
    · have hα_eq : α = 0 := le_antisymm hα (le_of_not_gt hα0)
      subst hα_eq
      let n := nC (1 / 8) (1 / 7)
      have _ := hK (1 / 8) (1 / 7) n
      obtain ⟨p, _, hp_fail⟩ := lemma_lowerbound (γ := 1) zero_lt_one le_rfl (n + 1) 0
        (Nat.lt_succ_self n) (A (1 / 8) (1 / 7) n)
      have hL := hspec p (by norm_num) (by norm_num) (by norm_num) (by norm_num) (n := n) le_rfl
      simp only [zero_mul, zero_add] at hL
      exact hp_fail hL

end DefRobustLearnabilityErratum

/-! ### 2. `claim:Q_grealizable` (`Arxiv_version.tex:449-454`): missing ceiling -/

section ClaimQgRealizableErratum

/-- Disproof of the unceiled sample-complexity bound in `claim:Q_grealizable`
(`Arxiv_version.tex:452`): for `g t = t ^ 2` (which satisfies `Monotone g`), replacing
`⌈log(1 / δ) * g ⌊1 / ε⌋₊⌉₊` by `⌊log(1 / δ) * g ⌊1 / ε⌋₊⌋₊` makes
`IsRealizablyLearnableWith (Q_g g)` false. -/
theorem literalClaimQgRealizable_false :
    let g : ℕ → ℕ := fun t ↦ t ^ 2
    ¬ IsRealizablyLearnableWith (Q_g g)
        (fun ε δ ↦ Nat.floor (Real.log (1 / δ) * (g (Nat.floor (1 / ε)) : ℝ))) := by
  intro g hlearn
  rw [isRealizablyLearnableWith_iff] at hlearn
  rcases hlearn with ⟨A, hK, hspec⟩
  let ε : ℝ := 5 / 9
  let δ : ℝ := 1 / 2
  have hε0 : 0 < ε := by norm_num
  have hε1 : ε < 1 := by norm_num
  have hδ0 : 0 < δ := by norm_num
  have hδ1 : δ < 1 := by norm_num
  have hfloor_inv : Nat.floor (1 / ε) = 1 := by
    rw [show (1 / ε : ℝ) = 9 / 5 by norm_num]
    exact Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  have hlog2 : Real.log (1 / δ) * (g (Nat.floor (1 / ε)) : ℝ) < 1 := by
    rw [hfloor_inv, show g 1 = 1 by rfl, show (1 / δ : ℝ) = 2 by norm_num]
    norm_num
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hn0 : Nat.floor (Real.log (1 / δ) * (g (Nat.floor (1 / ε)) : ℝ)) = 0 :=
    Nat.floor_eq_zero.mpr hlog2
  let μ₀ : Measure (ProbabilityMeasure (ℕ × ℕ)) :=
    (Measure.pi fun _ : Fin 0 ↦ (qDist 0 1 1 le_rfl (by norm_num) : Measure (ℕ × ℕ))).bind
      (A ε δ 0 ·)
  have h_const_bind : ∀ i : ℕ,
      (Measure.pi fun _ : Fin 0 ↦ (qDist i 1 1 le_rfl (by norm_num) : Measure (ℕ × ℕ))).bind
        (A ε δ 0 ·) = μ₀ := by
    intro i
    have hpi : ∀ p : ProbabilityMeasure (ℕ × ℕ),
        (Measure.pi fun _ : Fin 0 ↦ (p : Measure (ℕ × ℕ))) = Measure.dirac Fin.elim0 := by
      intro p
      ext s hs
      have huniv : (Measure.pi fun _ : Fin 0 ↦ (p : Measure (ℕ × ℕ))) Set.univ = 1 :=
        measure_univ
      by_cases hmem : Fin.elim0 ∈ s
      · have hs_univ : s = Set.univ := by
          ext f
          simp only [Set.mem_univ, iff_true]
          rwa [Subsingleton.elim f Fin.elim0]
        simp [hs_univ, huniv]
      · have hs_emp : s = ∅ := by
          ext f
          simp only [Set.mem_empty_iff_false, iff_false]
          rwa [Subsingleton.elim f Fin.elim0]
        simp [hs_emp]
    rw [hpi (qDist i 1 1 le_rfl (by norm_num)),
      show μ₀ = (Measure.dirac Fin.elim0).bind (A ε δ 0 ·) by simp [μ₀, hpi]]
  let B : Fin 5 → Set (ProbabilityMeasure (ℕ × ℕ)) := fun i ↦
    {q : ProbabilityMeasure (ℕ × ℕ) |
      probTvDist (q : Measure (ℕ × ℕ)) (qDist i.1 1 1 le_rfl (by norm_num) : Measure (ℕ × ℕ)) ≤ ε}
  have hq_dirac : ∀ i : ℕ,
      (qDist i 1 1 le_rfl (by norm_num) : Measure (ℕ × ℕ)) = Measure.dirac (i, 4) := by
    intro i
    rw [toMeasure_qDist]
    norm_num
  have hB_mem : ∀ (q : ProbabilityMeasure (ℕ × ℕ)) (i : Fin 5),
      q ∈ B i ↔ (4 / 9 : ℝ) ≤ (q : Measure (ℕ × ℕ)).real {(i.1, 4)} := by
    intro q i
    simp only [B, Set.mem_ofPred_eq, hq_dirac]
    rw [probTvDist_comm, probTvDist_dirac_left]
    norm_num [ε]
    constructor <;> intro h <;> linarith
  have hB_meas : ∀ i : Fin 5, MeasurableSet (B i) := fun i ↦
    measurableSet_ball_probTvDist (qDist i.1 1 1 le_rfl (by norm_num)) ε
  have h_sum_le : ∑ i : Fin 5, μ₀.real (B i) ≤ 2 := by
    have _ := hK ε δ 0
    have hprob : IsProbabilityMeasure μ₀ := inferInstance
    have hpt : ∀ q : ProbabilityMeasure (ℕ × ℕ),
        ∑ i : Fin 5, (B i).indicator (1 : ProbabilityMeasure (ℕ × ℕ) → ℝ) q ≤ 2 := by
      intro q
      let S_hit : Finset (Fin 5) := Finset.univ.filter fun i ↦ q ∈ B i
      have hcard_lt : S_hit.card < 3 := by
        by_contra hge
        push Not at hge
        have hmass :
            (3 : ℝ) * (4 / 9 : ℝ) ≤ ∑ i ∈ S_hit, (q : Measure (ℕ × ℕ)).real {(i.1, 4)} := by
          calc (3 : ℝ) * (4 / 9 : ℝ) ≤ (S_hit.card : ℝ) * (4 / 9 : ℝ) := by
                gcongr; exact_mod_cast hge
            _ = ∑ _i ∈ S_hit, (4 / 9 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ i ∈ S_hit, (q : Measure (ℕ × ℕ)).real {(i.1, 4)} :=
                Finset.sum_le_sum fun i hi ↦
                  (hB_mem q i).mp (Finset.mem_filter.mp hi).2
        have hdisj : (S_hit : Set (Fin 5)).PairwiseDisjoint fun i ↦ ({(i.1, 4)} : Set (ℕ × ℕ)) :=
          fun i _ j _ hij ↦ Set.disjoint_singleton.mpr fun heq ↦
            hij (Fin.ext (Prod.mk.inj heq).1)
        have hsum_eq := measureReal_biUnion_finset hdisj (fun i _ ↦ measurableSet_singleton _)
          (μ := (q : Measure (ℕ × ℕ)))
        have hle1 : (q : Measure (ℕ × ℕ)).real (⋃ i ∈ S_hit, {(i.1, 4)}) ≤ 1 :=
          measureReal_le_one
        linarith
      calc ∑ i : Fin 5, (B i).indicator (1 : ProbabilityMeasure (ℕ × ℕ) → ℝ) q
          = ∑ i ∈ S_hit, (1 : ℝ) := by
            simp only [Set.indicator_apply, Pi.one_apply, S_hit, Finset.sum_filter]
        _ = (S_hit.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp hcard_lt
    have hi : ∀ i : Fin 5,
        Integrable ((B i).indicator (1 : ProbabilityMeasure (ℕ × ℕ) → ℝ)) μ₀ :=
      fun i ↦ (integrable_const (1 : ℝ)).indicator (hB_meas i)
    let fsum : ProbabilityMeasure (ℕ × ℕ) → ℝ :=
      fun q ↦ (B 0).indicator 1 q + (B 1).indicator 1 q + (B 2).indicator 1 q +
        (B 3).indicator 1 q + (B 4).indicator 1 q
    have hfsum_int : Integrable fsum μ₀ :=
      ((((hi 0).add (hi 1)).add (hi 2)).add (hi 3)).add (hi 4)
    have h_ind : ∀ i : Fin 5,
        μ₀.real (B i) = ∫ q, (B i).indicator (1 : ProbabilityMeasure (ℕ × ℕ) → ℝ) q ∂μ₀ :=
      fun i ↦ (integral_indicator_one (hB_meas i)).symm
    have h_sum_int : ∑ i : Fin 5, μ₀.real (B i) = ∫ q, fsum q ∂μ₀ := by
      simp_rw [h_ind, Fin.sum_univ_five]
      have h01 := integral_add (hi 0) (hi 1)
      have h012 := integral_add ((hi 0).add (hi 1)) (hi 2)
      have h0123 := integral_add (((hi 0).add (hi 1)).add (hi 2)) (hi 3)
      have h01234 := integral_add ((((hi 0).add (hi 1)).add (hi 2)).add (hi 3)) (hi 4)
      exact (by simpa only [Pi.add_apply] using
        h01.symm ▸ h012.symm ▸ h0123.symm ▸ h01234.symm : _)
    have hfsum_le : ∀ q : ProbabilityMeasure (ℕ × ℕ), fsum q ≤ 2 := fun q ↦ by
      have hq := hpt q
      rw [Fin.sum_univ_five] at hq
      exact hq
    rw [h_sum_int]
    exact (integral_mono hfsum_int (integrable_const 2) hfsum_le).trans (by simp [probReal_univ])
  have hex : ∃ i : Fin 5, μ₀.real (B i) < 1 / 2 := by
    by_contra hall
    push Not at hall
    have hge : (5 / 2 : ℝ) ≤ ∑ i : Fin 5, μ₀.real (B i) := by
      calc (5 / 2 : ℝ) = ∑ _i : Fin 5, (1 / 2 : ℝ) := by norm_num
        _ ≤ ∑ i : Fin 5, μ₀.real (B i) := Finset.sum_le_sum fun i _ ↦ hall i
    linarith
  obtain ⟨i, hi⟩ := hex
  have hmem : qDist i.1 1 1 le_rfl (by norm_num) ∈ Q_g g :=
    qDist_mem_Q_g (g := g) i.1 1 le_rfl (by decide)
  have hL := hspec hmem hε0 hε1 hδ0 hδ1 (n := 0) (hn0 ▸ le_rfl)
  rw [learnsDist_iff, h_const_bind i.1] at hL
  have h1d : (1 - δ : ℝ) = 1 / 2 := by norm_num [δ]
  exact absurd (h1d ▸ hL) (not_le_of_gt hi)

end ClaimQgRealizableErratum

/-! ### 3. `def:weak-learn` (`Arxiv_version.tex:581-585`): `< δ` typo vs `≥ 1 - δ` -/

section DefWeakLearnErratum

/-- Literal wording of `def:weak-learn` (`Arxiv_version.tex:581-585`) using `< δ` instead of
`≥ 1 - δ`. -/
def IsWeaklyLearnableLiteral {X : Type*} [MeasurableSpace X]
    (C : Set (ProbabilityMeasure X)) (ε : ℝ) : Prop :=
  ∃ (A : ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
    (_ : ∀ δ n, IsMarkovKernel (A δ n)) (nC : ℝ → ℕ),
    ∀ ⦃p : ProbabilityMeasure X⦄, p ∈ C →
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
        ∀ ⦃n : ℕ⦄, nC δ ≤ n →
          ((Measure.pi fun _ : Fin n ↦ (p : Measure X)).bind (A δ n ·)).real
            {q : ProbabilityMeasure X | probTvDist (q : Measure X) (p : Measure X) ≤ ε} < δ

/-- Witness showing why `def:weak-learn`'s literal `< δ` condition fails (`Arxiv_version.tex:584`):
1. The singleton class `{diracNatPair (0, 0)}` satisfies `IsWeaklyLearnableLiteral` for every
   `ε < 1` via the completely wrong constant kernel `diracNatPair (1, 0)` (which fails `LearnsDist`
   at every `ε < 1, δ < 1`).
2. Conversely, any valid realizable learner violates `< δ` at `δ = 1 / 3` on every `p ∈ C`. -/
theorem literalWeakLearn_erratum :
    let C : Set (ProbabilityMeasure (ℕ × ℕ)) := {diracNatPair (0, 0)}
    (∀ ε : ℝ, ε < 1 → IsWeaklyLearnableLiteral C ε) ∧
      ∀ (C' : Set (ProbabilityMeasure (ℕ × ℕ))), C'.Nonempty →
        ∀ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → ℕ × ℕ) (ProbabilityMeasure (ℕ × ℕ)))
          (nC : ℝ → ℝ → ℕ),
          (∀ ⦃p : ProbabilityMeasure (ℕ × ℕ)⦄, p ∈ C' →
            ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
              ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p ε δ) →
          ¬ ∀ p ∈ C', ∀ n, nC (1 / 2) (1 / 3) ≤ n →
            ((Measure.pi fun _ : Fin n ↦ (p : Measure (ℕ × ℕ))).bind
              (A (1 / 2) (1 / 3) n ·)).real
              {q | probTvDist (q : Measure (ℕ × ℕ)) (p : Measure (ℕ × ℕ)) ≤ 1 / 2} < 1 / 3 := by
  intro C
  refine ⟨fun ε hε ↦ ?_, fun C' ⟨p, hp⟩ A nC hA hbad ↦ ?_⟩
  · refine ⟨fun _ _ ↦ Kernel.deterministic (fun _ ↦ diracNatPair (1, 0)) measurable_const,
      fun _ _ ↦ inferInstance, fun _ ↦ 0, fun p hp δ hδ0 _ n _ ↦ ?_⟩
    rcases Set.mem_singleton_iff.mp hp with rfl
    let fK : Kernel (Fin n → ℕ × ℕ) (ProbabilityMeasure (ℕ × ℕ)) :=
      Kernel.deterministic (fun _ ↦ diracNatPair (1, 0)) measurable_const
    have hbind :
        (Measure.pi fun _ : Fin n ↦ (diracNatPair (0, 0) : Measure (ℕ × ℕ))).bind
            (fun S : Fin n → ℕ × ℕ ↦ fK S) =
          Measure.dirac (diracNatPair (1, 0)) := by
      have hconst : (fun S : Fin n → ℕ × ℕ ↦ fK S) =
          fun _ ↦ Measure.dirac (diracNatPair (1, 0)) := by
        ext S s hs
        simp [fK, Kernel.deterministic_apply]
      rw [hconst, Measure.bind_const, measure_univ, one_smul]
    have hnot : diracNatPair (1, 0) ∉
        {q : ProbabilityMeasure (ℕ × ℕ) |
          probTvDist (q : Measure (ℕ × ℕ)) (diracNatPair (0, 0) : Measure (ℕ × ℕ)) ≤ ε} := by
      simp only [Set.mem_ofPred_eq, not_le]
      rw [probTvDist_dirac_ne (by decide)]
      exact hε
    rw [hbind, Measure.real_def,
      Measure.dirac_apply' _ (measurableSet_ball_probTvDist (diracNatPair (0, 0)) ε)]
    simp only [Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
    exact hδ0
  · have hgood := hA hp (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
      (n := nC (1 / 2) (1 / 3)) le_rfl
    have hlt := hbad p hp (nC (1 / 2) (1 / 3)) le_rfl
    rw [learnsDist_iff] at hgood
    linarith

end DefWeakLearnErratum

/-! ### 4. `thm:knowncorruptionsubtractive` (`L1355`, `L641`, `L1376`): `η = 0` endpoint -/

section KnownCorruptionZeroEndpointErratum

/-- Disproof of the `0 ≤ η` lower endpoint in `thm:knowncorruptionsubtractive`
(`Arxiv_version.tex:1355`) and Claims (`L641`, `L1376`): for every `α > 0` and every monotone
`g : ℕ → ℕ` (including `knownCorrG α`), `Q_g g` IS `(0, α)`-subtractively robustly learnable
because `mixProb 0 _ _ q p = p`. -/
theorem literalKnownCorrSubtractive_zero_endpoint {α : ℝ} (hα : 0 < α)
    {g : ℕ → ℕ} (hg_mono : Monotone g) :
    IsKnownSubtractivelyRobustlyLearnable (Q_g g) 0 α := by
  obtain ⟨A, hK, hlearn⟩ :=
    (isRealizablyLearnableWith_iff (Q_g g) _).mp (claim_Q_grealizable hg_mono)
  refine (isKnownSubtractivelyRobustlyLearnable_iff (Q_g g) 0 α).mpr
    ⟨le_rfl, zero_le_one, hα, A, hK,
      fun ε δ ↦ Nat.ceil (Real.log (1 / δ) * (g (Nat.floor (1 / ε)) : ℝ)),
      fun p ⟨q, hq⟩ ε δ hε0 hε1 hδ0 hδ1 n hn ↦ ?_⟩
  have hmix : mixProb 0 le_rfl zero_le_one q p = p := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [toMeasure_mixProb]
  rw [hmix] at hq
  have _ := hK ε δ n
  exact (hlearn hq hε0 hε1 hδ0 hδ1 hn).mono (by simp) le_rfl

/-- Explicit refutation of `∀ η, 0 ≤ η → η ≤ 1 / (16 * α) → ¬ IsKnownSubtractivelyRobustlyLearnable
(Q_g (knownCorrG α)) η α` at `η = 0` (`Arxiv_version.tex:641`, `1376`). -/
theorem literalKnownCorrSubtractive_neg_false {α : ℝ} (hα : 0 < α) :
    ¬ ∀ η : ℝ, 0 ≤ η → η ≤ 1 / (16 * α) →
      ¬ IsKnownSubtractivelyRobustlyLearnable (Q_g (knownCorrG α)) η α := by
  intro hall
  exact hall 0 le_rfl (by positivity)
    (literalKnownCorrSubtractive_zero_endpoint hα (knownCorrG_monotone α))

end KnownCorruptionZeroEndpointErratum

/-! ### 5. `JainOR22` adaptation proof (`Arxiv_version.tex:1336-1344`): unclamped grid & `C = ∅` -/

section JainOR22GridErratum

/-- In the proof of the JOR22 adaptation (`Arxiv_version.tex:1336-1344`), the literal unclamped
grid point `j * ε / (8 * α)` at `j = ⌈8 * α / ε⌉` reaches `≥ 1` (shown at `α = 1, ε = 1 / 2`),
outside the domain `(0, 1)` of known-corruption hypotheses, and `⌈4 * α / ε⌉ < ⌈8 * α / ε⌉`.
Moreover, for `C = ∅`, known additive/subtractive learnability hold vacuously while
`IsAlphaRobustlyLearnable ∅ (3 * α)` fails. -/
theorem literalJor22_grid_and_empty_erratum :
    let α : ℝ := 1
    let ε : ℝ := 1 / 2
    1 ≤ ((Nat.ceil (8 * α / ε) : ℝ) * ε / (8 * α)) ∧
      Nat.ceil (4 * α / ε) < Nat.ceil (8 * α / ε) ∧
      (∀ η : ℝ, 0 < η → η < 1 →
        IsKnownSubtractivelyRobustlyLearnable (∅ : Set (ProbabilityMeasure (ℕ × ℕ))) η α) ∧
      ¬ IsAlphaRobustlyLearnable (∅ : Set (ProbabilityMeasure (ℕ × ℕ))) (3 * α) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : Nat.ceil (8 * (1 : ℝ) / (1 / 2 : ℝ)) = 16 := by norm_num
    rw [hc]
    norm_num
  · norm_num
  · intro η hη0 hη1
    refine (isKnownSubtractivelyRobustlyLearnable_iff ∅ η 1).mpr
      ⟨hη0.le, hη1.le, zero_lt_one,
        fun _ _ _ ↦ Kernel.deterministic (fun _ ↦ diracNatPair (0, 0)) measurable_const,
        fun _ _ _ ↦ inferInstance, fun _ _ ↦ 0, fun p ⟨q, hq⟩ ↦ absurd hq (Set.notMem_empty _)⟩
  · intro h
    exact (isAlphaRobustlyLearnable_iff ∅ _).mp h |>.1.elim fun _ hx ↦ hx

end JainOR22GridErratum

/-! ### 6. `def_robustcompression` (`Arxiv_version.tex:1896-1904`): `distToClass ... C` and `r` -/

section DefRobustCompressionErratum

/-- Literal wording of `def_robustcompression` (`Arxiv_version.tex:1902`) measuring distance to
the class `C` (`distToClass (J.decode L B) C ≤ r + ε`) instead of `p`. -/
def HasRobustCompressionWithLiteralDistToClass {X : Type*} [MeasurableSpace X]
    (C : Set (ProbabilityMeasure X)) (τ t n : ℝ → ℕ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ J : SampleDecoder X,
    ∀ ⦃q : ProbabilityMeasure X⦄, q ∈ C →
      ∀ (p : ProbabilityMeasure X), probTvDist (p : Measure X) (q : Measure X) ≤ r →
        ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 →
          (2 / 3 : ℝ) ≤ (Measure.pi fun _ : Fin (n ε) ↦ (p : Measure X)).real
            {S : Fin (n ε) → X | ∃ (L : List X) (B : List Bool),
              L.length ≤ τ ε ∧ B.length ≤ t ε ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
                distToClass (J.decode L B) C ≤ r + ε}

/-- Intermediate fixed-radius variant of `def_robustcompression` replacing `C` by `p` while keeping
fixed `r + ε` instead of `probTvDist p q + ε`. -/
def HasRobustCompressionWithFixedRadius {X : Type*} [MeasurableSpace X]
    (C : Set (ProbabilityMeasure X)) (τ t n : ℝ → ℕ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ J : SampleDecoder X,
    ∀ ⦃q : ProbabilityMeasure X⦄, q ∈ C →
      ∀ (p : ProbabilityMeasure X), probTvDist (p : Measure X) (q : Measure X) ≤ r →
        ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 →
          (2 / 3 : ℝ) ≤ (Measure.pi fun _ : Fin (n ε) ↦ (p : Measure X)).real
            {S : Fin (n ε) → X | ∃ (L : List X) (B : List Bool),
              L.length ≤ τ ε ∧ B.length ≤ t ε ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
                probTvDist (J.decode L B : Measure X) (p : Measure X) ≤ r + ε}

/-- Counterexample showing why `def_robustcompression` (`Arxiv_version.tex:1902`) must use
`probTvDist (J.decode L B) p ≤ probTvDist p q + ε`: for `g t = t ^ 2`, `Q_g g` satisfies BOTH
the literal `distToClass ... C ≤ 1 + ε` predicate AND the fixed-radius `probTvDist ... p ≤ 1 + ε`
predicate at `r = 1` (with `τ = t = n = 0`), yet `Q_g g` is NOT `3`-robustly learnable
(`max 3 (2 / 1) = 3`), refuting ABHLMP20 Theorem 4.5 (`L1909-1925`) under either literal
definition. -/
theorem literalRobustCompression_breaks_abhlmp :
    let g : ℕ → ℕ := fun t ↦ t ^ 2
    HasRobustCompressionWithLiteralDistToClass (Q_g g) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 1 ∧
      HasRobustCompressionWithFixedRadius (Q_g g) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 1 ∧
      ¬ IsAlphaRobustlyLearnable (Q_g g) (max 3 (2 / 1 : ℝ)) := by
  intro g
  let q₀ : ProbabilityMeasure (ℕ × ℕ) := qDist 0 1 1 le_rfl (by norm_num)
  have hq₀_mem : q₀ ∈ Q_g g := qDist_mem_Q_g (g := g) 0 1 le_rfl (by decide)
  let J : SampleDecoder (ℕ × ℕ) := ⟨fun _ _ ↦ q₀⟩
  have hg_mono : Monotone g := fun _ _ hab ↦ Nat.pow_le_pow_left hab 2
  have hg_super : ∀ c : ℝ, ∃ N : ℕ, ∀ t, N ≤ t → c * (t : ℝ) ≤ (g t : ℝ) := by
    intro c
    refine ⟨Nat.ceil c, fun t ht ↦ ?_⟩
    have hct : c ≤ (t : ℝ) := (Nat.ceil_le).mp ht
    calc c * (t : ℝ) ≤ (t : ℝ) * (t : ℝ) := mul_le_mul_of_nonneg_right hct (Nat.cast_nonneg t)
      _ = (g t : ℝ) := by simp [g]; ring
  refine ⟨⟨zero_le_one, J, fun _ _ p _ ε hε0 _ ↦ ?_⟩,
    ⟨zero_le_one, J, fun _ _ p _ ε hε0 _ ↦ ?_⟩, ?_⟩
  · have huniv : {S : Fin 0 → ℕ × ℕ | ∃ (L : List (ℕ × ℕ)) (B : List Bool),
        L.length ≤ 0 ∧ B.length ≤ 0 ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
          distToClass (J.decode L B) (Q_g g) ≤ 1 + ε} = Set.univ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨[], [], by simp, by simp, by simp, ?_⟩
      change distToClass q₀ (Q_g g) ≤ 1 + ε
      rw [distToClass_eq_zero_of_mem hq₀_mem]
      linarith
    rw [huniv, probReal_univ]
    norm_num
  · have huniv : {S : Fin 0 → ℕ × ℕ | ∃ (L : List (ℕ × ℕ)) (B : List Bool),
        L.length ≤ 0 ∧ B.length ≤ 0 ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
          probTvDist (J.decode L B : Measure (ℕ × ℕ)) (p : Measure (ℕ × ℕ)) ≤ 1 + ε} =
        Set.univ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨[], [], by simp, by simp, by simp, ?_⟩
      change probTvDist (q₀ : Measure (ℕ × ℕ)) (p : Measure (ℕ × ℕ)) ≤ 1 + ε
      linarith [probTvDist_le_one (q₀ : Measure (ℕ × ℕ)) (p : Measure (ℕ × ℕ))]
    rw [huniv, probReal_univ]
    norm_num
  · exact (thm_realizable_not_agnostic hg_mono hg_super).2 (max 3 (2 / 1 : ℝ))

end DefRobustCompressionErratum

/-! ### 7. Size-1 compression sample count (`Arxiv_version.tex:1931`): `10 / g(ε)` -/

section SizeOneCompressionSampleCountErratum

/-- Disproof of the literal `n(ε) = 10 / g(ε)` sample-complexity formula in the size-1 compression
proof (`Arxiv_version.tex:1931`): for `g t = t ^ 2` and `n(ε) = ⌊10 / g(⌊1 / ε⌋₊)⌋₊`, at
`ε = 1 / 5` we have `n(ε) = 0`, so no size-1 decoder can distinguish `qDist 0 1 1` and
`qDist 1 1 1` in `Q_g g` (which lie at total variation distance `1`). -/
theorem literalSizeOneCompression_inv_g_false :
    let g : ℕ → ℕ := fun t ↦ t ^ 2
    ¬ HasRealizableCompressionWith (Q_g g) (fun _ ↦ 1) (fun _ ↦ 0)
        (fun ε ↦ Nat.floor (10 / (g (Nat.floor (1 / ε)) : ℝ))) := by
  intro g hcomp
  rw [hasRealizableCompressionWith_iff] at hcomp
  rcases hcomp with ⟨J, hJ⟩
  let ε : ℝ := 1 / 5
  have hε0 : 0 < ε := by norm_num
  have hε1 : ε < 1 := by norm_num
  have hfloor : Nat.floor (1 / ε) = 5 := by
    rw [show (1 / ε : ℝ) = 5 by norm_num]
    exact Nat.floor_natCast 5
  have hn0 : Nat.floor (10 / (g (Nat.floor (1 / ε)) : ℝ)) = 0 := by
    rw [hfloor, show g 5 = 25 by norm_num]
    exact Nat.floor_eq_zero.mpr (by norm_num)
  let q₀ := qDist 0 1 1 le_rfl (by norm_num)
  let q₁ := qDist 1 1 1 le_rfl (by norm_num)
  have hq₀_mem : q₀ ∈ Q_g g := qDist_mem_Q_g (g := g) 0 1 le_rfl (by decide)
  have hq₁_mem : q₁ ∈ Q_g g := qDist_mem_Q_g (g := g) 1 1 le_rfl (by decide)
  have hcheck : ∀ {q : ProbabilityMeasure (ℕ × ℕ)}, q ∈ Q_g g →
      probTvDist (J.decode [] [] : Measure (ℕ × ℕ)) (q : Measure (ℕ × ℕ)) ≤ ε := by
    intro q hq
    have hq_prob := hJ hq hε0 hε1
    rw [hn0] at hq_prob
    have hne : {S : Fin 0 → ℕ × ℕ | ∃ (L : List (ℕ × ℕ)) (B : List Bool),
        L.length ≤ 1 ∧ B.length ≤ 0 ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
          probTvDist (J.decode L B : Measure (ℕ × ℕ)) (q : Measure (ℕ × ℕ)) ≤ ε}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hq_prob
      linarith
    obtain ⟨S, L, B, _, hB, hx, hdist⟩ := hne
    have hL_nil : L = [] := by
      cases L with
      | nil => rfl
      | cons a _ =>
        obtain ⟨i, _⟩ := hx a (List.mem_cons_self)
        exact Fin.elim0 i
    have hB_nil : B = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hB)
    rwa [hL_nil, hB_nil] at hdist
  have h0 : probTvDist (J.decode [] [] : Measure (ℕ × ℕ)) (q₀ : Measure (ℕ × ℕ)) ≤ ε :=
    hcheck hq₀_mem
  have h1 : probTvDist (J.decode [] [] : Measure (ℕ × ℕ)) (q₁ : Measure (ℕ × ℕ)) ≤ ε :=
    hcheck hq₁_mem
  have hq₀_eq : q₀ = diracNatPair (0, 4) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [show (q₀ : Measure (ℕ × ℕ)) = (qDist 0 1 1 le_rfl (by norm_num) : Measure (ℕ × ℕ)) from rfl,
      toMeasure_qDist, toMeasure_diracNatPair]
    norm_num
  have hq₁_eq : q₁ = diracNatPair (1, 4) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [show (q₁ : Measure (ℕ × ℕ)) = (qDist 1 1 1 le_rfl (by norm_num) : Measure (ℕ × ℕ)) from rfl,
      toMeasure_qDist, toMeasure_diracNatPair]
    norm_num
  have htv : probTvDist (q₀ : Measure (ℕ × ℕ)) (q₁ : Measure (ℕ × ℕ)) = 1 := by
    rw [hq₀_eq, hq₁_eq]
    exact probTvDist_dirac_ne (by decide)
  have htri := probTvDist_triangle (q₀ : Measure (ℕ × ℕ))
    (J.decode [] [] : Measure (ℕ × ℕ)) (q₁ : Measure (ℕ × ℕ))
  rw [probTvDist_comm (q₀ : Measure (ℕ × ℕ)) (J.decode [] [] : Measure (ℕ × ℕ))] at htri
  dsimp only [ε] at h0 h1
  linarith

end SizeOneCompressionSampleCountErratum

end Papers.arxiv_2406_17814

end
