module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Pham, Hoang Ta, Hoa T. Vu,
   "Constructing Decision Trees from Data Streams", arXiv:2403.19867,
   https://arxiv.org/abs/2403.19867. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.MisraGries
public import Papers.arxiv_2403_19867.Concentration
public import Papers.arxiv_2403_19867.Defs
public import Papers.arxiv_2403_19867.MonotoneSearch
public import Papers.arxiv_2403_19867.RegressionAdditive
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Classification Decision-Tree Split Algorithms in Data Streams

This module formalizes the algorithms and theorems of Section 3.1 of
"Constructing Decision Trees from Data Streams" (`arXiv:2403.19867`, `main.tex` lines 195–214,
662–810). The counterexample to Algorithm 4 with `p = C log N / (ε m)` is formalized in
`Papers.arxiv_2403_19867.ClassificationCounterexample`.

- **Theorem `thm:main-classification` (1) — three complete repairs**:
  1. *Repaired 1-pass Algorithm 4* (`classificationAdditiveSampling_highProb`): uniform sampling
     with `p = min 1 (C log N / (ε² m))` (`O(1)` update time, `Õ(1 / ε²)` space/post-processing)
     achieving `L(j) ≤ OPT + ε` with probability at least `1 - 2 / N`.
  2. *Deterministic 1-pass `Õ(1 / ε)`-space dyadic Misra–Gries algorithm* (`dyadicMGClassAlg`,
     `dyadicMGClassAlg_correct`, `dyadicMGClassAlg_spaceLE`): `O(log N)` levels of
     `Cslib.Streaming.misraGries` achieving `L(j) ≤ OPT + ε` deterministically in 1 pass and
     formal `SpaceLE` bit-space `Õ(1 / ε)` (`O(log N)` update time).
  3. *2-pass `Õ(1 / ε)`-space sampling algorithm* (`classificationAdditiveTwoPass_highProb`):
     `O(1)` update time via `buildCandidateSplits` + `classLoss_le_add_of_lt`, achieving
     `L(j) ≤ OPT + ε` with probability at least `1 - 2 / N`.
- **Algorithm 5 & Theorem `thm:main-classification` (2)–(3)** (`main.tex:210–214`, `752–810`):
  `O(log N)`-pass `(1 + ε)`-multiplicative approximation (`classificationMultiplicative_correct`)
  and `O(1 / β)`-pass `Õ(N^β / ε²)`-space batched multiplicative approximation
  (`classificationBatchedMultiplicative_correct`).
-/

public section

namespace Papers.arxiv_2403_19867

open scoped unitInterval
open Finset
open Cslib.Probability.PMF

/-! ### Empirical sampled loss for Algorithm 4 (`main.tex:672–686`) -/

/-- Sampled count of observations with `x_i ≤ j` and label `u : Bool` under sample `ω`. -/
def sampledClassCountLeft {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (u : Bool) (j : ℕ)
    (ω : Fin m → Bool) : ℕ :=
  sampleCount (Finset.univ.filter fun i : Fin m => x i ≤ j ∧ y i = u) ω

/-- Sampled count of observations with `x_i > j` and label `u : Bool` under sample `ω`. -/
def sampledClassCountRight {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (u : Bool) (j : ℕ)
    (ω : Fin m → Bool) : ℕ :=
  sampleCount (Finset.univ.filter fun i : Fin m => j < x i ∧ y i = u) ω

/-- Rescaled empirical classification loss `L̃(j)` computed by Algorithm 4 (`main.tex:680–685`). -/
noncomputable def alg4SampledLoss {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (p : ℝ)
    (ω : Fin m → Bool) (j : ℕ) : ℝ :=
  (min ((sampledClassCountLeft x y false j ω : ℝ) / p)
        ((sampledClassCountLeft x y true j ω : ℝ) / p) +
    min ((sampledClassCountRight x y false j ω : ℝ) / p)
        ((sampledClassCountRight x y true j ω : ℝ) / p)) / (m : ℝ)

/-- Split `j ∈ [1, N]` minimizing `alg4SampledLoss x y p ω`. -/
noncomputable def alg4SelectSplit (N : ℕ) {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (p : ℝ)
    (ω : Fin m → Bool) : ℕ :=
  if hne : (Finset.Icc 1 N).Nonempty then
    Classical.choose (Finset.exists_min_image (Finset.Icc 1 N) (alg4SampledLoss x y p ω) hne)
  else 1

/-- Semantic formula for `sampledClassCountLeft`. -/
theorem sampledClassCountLeft_eq {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (u : Bool) (j : ℕ)
    (ω : Fin m → Bool) :
    sampledClassCountLeft x y u j ω =
      sampleCount (Finset.univ.filter fun i : Fin m => x i ≤ j ∧ y i = u) ω := by rfl

/-- Semantic formula for `sampledClassCountRight`. -/
theorem sampledClassCountRight_eq {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (u : Bool) (j : ℕ)
    (ω : Fin m → Bool) :
    sampledClassCountRight x y u j ω =
      sampleCount (Finset.univ.filter fun i : Fin m => j < x i ∧ y i = u) ω := by rfl

/-- Semantic quotient formula for `alg4SampledLoss`. -/
theorem alg4SampledLoss_eq {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (p : ℝ)
    (ω : Fin m → Bool) (j : ℕ) :
    alg4SampledLoss x y p ω j =
      (min ((sampledClassCountLeft x y false j ω : ℝ) / p)
            ((sampledClassCountLeft x y true j ω : ℝ) / p) +
        min ((sampledClassCountRight x y false j ω : ℝ) / p)
            ((sampledClassCountRight x y true j ω : ℝ) / p)) / (m : ℝ) := by rfl

/-- If `j0 ∈ [1, N]` is the strict unique minimizer of `alg4SampledLoss x y p ω` over `[1, N]`,
then `alg4SelectSplit N x y p ω = j0`. -/
theorem alg4SelectSplit_eq_of_strict_min {N m : ℕ} {x : Fin m → ℕ} {y : Fin m → Bool} {p : ℝ}
    {ω : Fin m → Bool} {j0 : ℕ} (hj1 : 1 ≤ j0) (hjN : j0 ≤ N)
    (hstrict : ∀ j, 1 ≤ j → j ≤ N → j ≠ j0 →
      alg4SampledLoss x y p ω j0 < alg4SampledLoss x y p ω j) :
    alg4SelectSplit N x y p ω = j0 := by
  have hne : (Finset.Icc 1 N).Nonempty := ⟨j0, Finset.mem_Icc.mpr ⟨hj1, hjN⟩⟩
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (Finset.Icc 1 N) (alg4SampledLoss x y p ω) hne)
  have heq : alg4SelectSplit N x y p ω =
      Classical.choose (Finset.exists_min_image (Finset.Icc 1 N)
        (alg4SampledLoss x y p ω) hne) := by
    simp only [alg4SelectSplit, dite_eq_left hne]
  set jOut := alg4SelectSplit N x y p ω
  have hj_bnd := Finset.mem_Icc.mp (heq ▸ hspec.1)
  have hj_le : alg4SampledLoss x y p ω jOut ≤ alg4SampledLoss x y p ω j0 :=
    heq ▸ hspec.2 j0 (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)
  by_contra hjne
  exact not_lt_of_ge hj_le (hstrict jOut hj_bnd.1 hj_bnd.2 hjne)

private theorem abs_min_sub_min_le' (a a' b b' δ : ℝ)
    (ha : |a - a'| ≤ δ) (hb : |b - b'| ≤ δ) :
    |min a b - min a' b'| ≤ δ := by
  rw [abs_le] at ha hb ⊢
  constructor
  · rcases min_cases a b with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; linarith [min_le_left a' b']
    · rw [hmin]; linarith [min_le_right a' b']
  · rcases min_cases a' b' with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; linarith [min_le_left a b]
    · rw [hmin]; linarith [min_le_right a b]

/-! ### Theorem `thm:main-classification` (1), Repair A: 1-pass sampling (`Õ(1/ε²)` space) -/

/-- **Theorem `thm:main-classification` (1), Repair A (1-pass uniform sampling, `O(1)` update,
`Õ(1 / ε²)` space)**: Sampling each observation with probability
`p = min 1 (C log N / (ε² m))` (`C ≥ 408`, `N ≥ 8`, `ε ∈ (0, 1]`) concentrates all `4 * N`
half-line label counts simultaneously within `±(ε / 8) m`, yielding
`classLoss x y (alg4SelectSplit N x y p ω) ≤ classOpt N x y + ε` and
`totalSampled ω ≤ 2 * max (C log N / ε²) (3 log N)` with probability at least `1 - 2 / N`. -/
theorem classificationAdditiveSampling_highProb {N m : ℕ} (hN : 8 ≤ N) (hm : 0 < m)
    (x : Fin m → ℕ) (y : Fin m → Bool) {ε C : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hC : 408 ≤ C)
    (p : I) (hp_eq : (p : ℝ) = min 1 (C * Real.log (N : ℝ) / (ε ^ 2 * (m : ℝ)))) :
    let μ := max (C * Real.log (N : ℝ) / ε ^ 2) (3 * Real.log (N : ℝ))
    1 - 2 / (N : ℝ) ≤
      ((bernoulliSamplePMF m p).toOuterMeasure
        {ω | let jOut := alg4SelectSplit N x y (p : ℝ) ω
             1 ≤ jOut ∧ jOut ≤ N ∧
             classLoss x y jOut ≤ classOpt N x y + ε ∧
             (totalSampled ω : ℝ) ≤ 2 * μ}).toReal := by
  intro μ
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hp0 : 0 < (p : ℝ) := by
    rw [hp_eq]
    exact lt_min zero_lt_one (by positivity)
  have hμ_ge : (p : ℝ) * (m : ℝ) ≤ μ := by
    have h1 : (p : ℝ) ≤ C * Real.log (N : ℝ) / (ε ^ 2 * (m : ℝ)) := by
      rw [hp_eq]; exact min_le_right _ _
    have h2 : (p : ℝ) * (m : ℝ) ≤ C * Real.log (N : ℝ) / ε ^ 2 := by
      refine (mul_le_mul_of_nonneg_right h1 hmR.le).trans_eq ?_
      field_simp
    exact h2.trans (le_max_left _ _)
  have hcnt_prob := sampling_total_count_bound (by omega) p hμ_ge (le_max_right _ _)
  set Egood : Set (Fin m → Bool) :=
    {ω | ∀ j ∈ Finset.Icc 1 N, ∀ u : Bool,
      |(sampledClassCountLeft x y u j ω : ℝ) / (p : ℝ) - (classCountLeft x y u j : ℝ)| ≤
        (ε / 8) * (m : ℝ) ∧
      |(sampledClassCountRight x y u j ω : ℝ) / (p : ℝ) - (classCountRight x y u j : ℝ)| ≤
        (ε / 8) * (m : ℝ)}
  set Eout : Set (Fin m → Bool) :=
    {ω | let jOut := alg4SelectSplit N x y (p : ℝ) ω
         1 ≤ jOut ∧ jOut ≤ N ∧
         classLoss x y jOut ≤ classOpt N x y + ε ∧
         (totalSampled ω : ℝ) ≤ 2 * μ}
  have hsub : Egood ∩ {ω | (totalSampled ω : ℝ) ≤ 2 * μ} ⊆ Eout := by
    intro ω ⟨hg, hc⟩
    have herr : ∀ j ∈ Finset.Icc 1 N,
        |alg4SampledLoss x y (p : ℝ) ω j - classLoss x y j| ≤ ε / 4 := by
      intro j hj
      rw [alg4SampledLoss, classLoss_eq_div, classErrLeft_eq_min, classErrRight_eq_min,
        ← sub_div, abs_div, abs_of_pos hmR, div_le_iff₀ hmR]
      have h1 := abs_min_sub_min_le' _ _ _ _ ((ε / 8) * (m : ℝ))
        (hg j hj false).1 (hg j hj true).1
      have h2 := abs_min_sub_min_le' _ _ _ _ ((ε / 8) * (m : ℝ))
        (hg j hj false).2 (hg j hj true).2
      have htri : |min ((sampledClassCountLeft x y false j ω : ℝ) / (p : ℝ))
              ((sampledClassCountLeft x y true j ω : ℝ) / (p : ℝ)) +
            min ((sampledClassCountRight x y false j ω : ℝ) / (p : ℝ))
              ((sampledClassCountRight x y true j ω : ℝ) / (p : ℝ)) -
            ((min (classCountLeft x y false j) (classCountLeft x y true j) : ℝ) +
              (min (classCountRight x y false j) (classCountRight x y true j) : ℝ))| ≤
          |min ((sampledClassCountLeft x y false j ω : ℝ) / (p : ℝ))
              ((sampledClassCountLeft x y true j ω : ℝ) / (p : ℝ)) -
            (min (classCountLeft x y false j) (classCountLeft x y true j) : ℝ)| +
          |min ((sampledClassCountRight x y false j ω : ℝ) / (p : ℝ))
              ((sampledClassCountRight x y true j ω : ℝ) / (p : ℝ)) -
            (min (classCountRight x y false j) (classCountRight x y true j) : ℝ)| := by
        have hrew : ∀ u1 u2 v1 v2 : ℝ, (u1 + u2) - (v1 + v2) = (u1 - v1) + (u2 - v2) := by
          intros; ring
        rw [hrew]
        exact abs_add_le _ _
      rw [Nat.cast_min, Nat.cast_min]
      linarith
    have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hspec := Classical.choose_spec
      (Finset.exists_min_image (Finset.Icc 1 N) (alg4SampledLoss x y (p : ℝ) ω) hne)
    set jOut := alg4SelectSplit N x y (p : ℝ) ω
    have hjOut_eq : jOut =
        Classical.choose (Finset.exists_min_image (Finset.Icc 1 N)
          (alg4SampledLoss x y (p : ℝ) ω) hne) := by
      simp only [jOut, alg4SelectSplit, dite_eq_left hne]
    have hjOut_mem : jOut ∈ Finset.Icc 1 N := hjOut_eq ▸ hspec.1
    have hjOut_bnd := Finset.mem_Icc.mp hjOut_mem
    obtain ⟨jStar, hj1, hjN, hopt⟩ := exists_classLoss_eq_classOpt (by omega : 0 < N) x y
    have hmin : alg4SampledLoss x y (p : ℝ) ω jOut ≤ alg4SampledLoss x y (p : ℝ) ω jStar :=
      hjOut_eq ▸ hspec.2 jStar (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)
    have he1 := (abs_le.mp (herr jOut hjOut_mem)).1
    have he2 := (abs_le.mp (herr jStar (Finset.mem_Icc.mpr ⟨hj1, hjN⟩))).2
    refine ⟨hjOut_bnd.1, hjOut_bnd.2, ?_, hc⟩
    linarith
  have hgood_bad : ((bernoulliSamplePMF m p).toOuterMeasure Egoodᶜ).toReal ≤ 1 / (N : ℝ) := by
    by_cases hclamp : (1 : ℝ) ≤ C * Real.log (N : ℝ) / (ε ^ 2 * (m : ℝ))
    · have hp1 : (p : ℝ) = 1 := by rw [hp_eq, min_eq_left hclamp]
      have hp_val : p = 1 := Subtype.ext hp1
      have hpmf1 : bernoulliSamplePMF m p = PMF.pure (fun _ => true) :=
        hp_val ▸ bernoulliSamplePMF_one m
      have hall_true : (fun _ : Fin m => true) ∈ Egood := by
        intro j _ u
        have h1 : sampledClassCountLeft x y u j (fun _ => true) = classCountLeft x y u j := by
          rw [sampledClassCountLeft_eq, sampleCount_const_true, classCountLeft_eq_card]
        have h2 : sampledClassCountRight x y u j (fun _ => true) = classCountRight x y u j := by
          rw [sampledClassCountRight_eq, sampleCount_const_true, classCountRight_eq_card]
        rw [h1, h2, hp1, div_one, div_one, sub_self, sub_self, abs_zero]
        exact ⟨by positivity, by positivity⟩
      have h0 : ((bernoulliSamplePMF m p).toOuterMeasure Egoodᶜ).toReal = 0 := by
        have hnot : (fun _ : Fin m => true) ∉ Egoodᶜ := fun h => h hall_true
        rw [hpmf1, PMF.toOuterMeasure_pure_apply, ite_eq_right hnot]
        simp
      rw [h0]
      positivity
    · push Not at hclamp
      have hp_val : (p : ℝ) = C * Real.log (N : ℝ) / (ε ^ 2 * (m : ℝ)) := by
        rw [hp_eq, min_eq_right hclamp.le]
      set Iidx : Finset (ℕ × Bool × Bool) :=
        (Finset.Icc 1 N) ×ˢ ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))
      set Bad : ℕ × Bool × Bool → Set (Fin m → Bool) := fun q =>
        if q.2.2 then
          {ω | (ε / 8) * (m : ℝ) ≤
            |(sampledClassCountLeft x y q.2.1 q.1 ω : ℝ) / (p : ℝ) -
              (classCountLeft x y q.2.1 q.1 : ℝ)|}
        else
          {ω | (ε / 8) * (m : ℝ) ≤
            |(sampledClassCountRight x y q.2.1 q.1 ω : ℝ) / (p : ℝ) -
              (classCountRight x y q.2.1 q.1 : ℝ)|}
      have hbad_sub : Egoodᶜ ⊆ ⋃ q ∈ Iidx, Bad q := by
        intro ω hω
        simp only [Egood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and_or,
          not_le] at hω
        obtain ⟨j, hj, u, hlt | hlt⟩ := hω
        · refine Set.mem_biUnion (x := (j, u, true))
            (Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩) ?_
          simpa [Bad] using hlt.le
        · refine Set.mem_biUnion (x := (j, u, false))
            (Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩) ?_
          simpa [Bad] using hlt.le
      have hterm : ∀ q ∈ Iidx,
          ((bernoulliSamplePMF m p).toOuterMeasure (Bad q)).toReal ≤
            2 / ((N : ℝ) ^ 3) := by
        intro ⟨j, u, isL⟩ _
        have hexp_le : Real.exp (-(ε ^ 2 * (p : ℝ) * (m : ℝ) / 136)) ≤ 1 / ((N : ℝ) ^ 3) := by
          have hexp : ε ^ 2 * (p : ℝ) * (m : ℝ) / 136 = C / 136 * Real.log (N : ℝ) := by
            rw [hp_val]; field_simp
          rw [hexp]
          have hge3 : 3 * Real.log (N : ℝ) ≤ C / 136 * Real.log (N : ℝ) := by nlinarith
          calc Real.exp (-(C / 136 * Real.log (N : ℝ)))
              ≤ Real.exp (-(3 * Real.log (N : ℝ))) := Real.exp_le_exp.mpr (by linarith)
            _ = (Real.exp (Real.log (N : ℝ)) ^ 3)⁻¹ := by
                rw [Real.exp_neg, ← Real.exp_nat_mul, Nat.cast_ofNat]
            _ = 1 / ((N : ℝ) ^ 3) := by
                rw [Real.exp_log (by linarith), one_div]
        have htwo_div : 2 * (1 / ((N : ℝ) ^ 3)) = 2 / ((N : ℝ) ^ 3) := by ring
        cases isL
        · have hch := sampling_additive_chernoff hm
            (Finset.univ.filter fun i : Fin m => j < x i ∧ y i = u) p hp0 hε0 hε1
          have hEq : Bad (j, u, false) =
              {ω | (ε / 8) * (m : ℝ) ≤
                |(sampleCount (Finset.univ.filter fun i : Fin m => j < x i ∧ y i = u) ω : ℝ) /
                    (p : ℝ) -
                  ((Finset.univ.filter fun i : Fin m => j < x i ∧ y i = u).card : ℝ)|} := by
            ext ω; simp [Bad, sampledClassCountRight, classCountRight_eq_card]
          rw [hEq]
          exact hch.trans (by linarith)
        · have hch := sampling_additive_chernoff hm
            (Finset.univ.filter fun i : Fin m => x i ≤ j ∧ y i = u) p hp0 hε0 hε1
          have hEq : Bad (j, u, true) =
              {ω | (ε / 8) * (m : ℝ) ≤
                |(sampleCount (Finset.univ.filter fun i : Fin m => x i ≤ j ∧ y i = u) ω : ℝ) /
                    (p : ℝ) -
                  ((Finset.univ.filter fun i : Fin m => x i ≤ j ∧ y i = u).card : ℝ)|} := by
            ext ω; simp [Bad, sampledClassCountLeft, classCountLeft_eq_card]
          rw [hEq]
          exact hch.trans (by linarith)
      have hcard : (Iidx.card : ℝ) = 4 * (N : ℝ) := by
        simp only [Iidx, Finset.card_product, Nat.card_Icc, Finset.card_univ, Fintype.card_bool,
          Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
        ring
      have h1 := ENNReal.toReal_mono (toOuterMeasure_ne_top (bernoulliSamplePMF m p) _)
        (MeasureTheory.measure_mono (μ := (bernoulliSamplePMF m p).toOuterMeasure) hbad_sub)
      have h2 := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le
        (bernoulliSamplePMF m p) Iidx Bad
      have hsum : ∑ q ∈ Iidx, ((bernoulliSamplePMF m p).toOuterMeasure (Bad q)).toReal ≤
          1 / (N : ℝ) := by
        calc ∑ q ∈ Iidx, ((bernoulliSamplePMF m p).toOuterMeasure (Bad q)).toReal
            ≤ ∑ _q ∈ Iidx, (2 / ((N : ℝ) ^ 3)) := Finset.sum_le_sum hterm
          _ = (Iidx.card : ℝ) * (2 / ((N : ℝ) ^ 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = 8 / ((N : ℝ) ^ 2) := by
              rw [hcard]
              have hN0 : (N : ℝ) ≠ 0 := by linarith
              field_simp; ring
          _ ≤ 1 / (N : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) (by linarith)]
              have hN8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
              nlinarith
      exact (h1.trans h2).trans hsum
  have hbad_sub : Eoutᶜ ⊆ Egoodᶜ ∪ {ω | 2 * μ ≤ (totalSampled ω : ℝ)} := by
    intro ω hω
    by_cases hg : ω ∈ Egood
    · refine Or.inr ?_
      by_contra hlt
      have hc : (totalSampled ω : ℝ) ≤ 2 * μ := le_of_not_ge hlt
      exact hω (hsub ⟨hg, hc⟩)
    · exact Or.inl hg
  have hbad_le : ((bernoulliSamplePMF m p).toOuterMeasure Eoutᶜ).toReal ≤ 2 / (N : ℝ) := by
    have h1 := ENNReal.toReal_mono (toOuterMeasure_ne_top (bernoulliSamplePMF m p) _)
      (MeasureTheory.measure_mono (μ := (bernoulliSamplePMF m p).toOuterMeasure) hbad_sub)
    have h2 := ENNReal.toReal_le_add
      (MeasureTheory.measure_union_le (μ := (bernoulliSamplePMF m p).toOuterMeasure)
        Egoodᶜ {ω | 2 * μ ≤ (totalSampled ω : ℝ)})
      (toOuterMeasure_ne_top (bernoulliSamplePMF m p) _)
      (toOuterMeasure_ne_top (bernoulliSamplePMF m p) _)
    have htwo : 1 / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) := by ring
    linarith
  have hcomp_o := toOuterMeasure_toReal_add_compl (bernoulliSamplePMF m p) Eout
  linarith

/-! ### Theorem `thm:main-classification` (1), Repair B: Deterministic 1-pass dyadic Misra–Gries -/

/-- Canonical dyadic decomposition of `[0, n)` into at most `L` pairwise disjoint dyadic intervals
`(ℓ, q)` representing `{v : ℕ | v / 2 ^ ℓ = q}` with `ℓ < L`. -/
def dyadicIntervals : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | ℓ + 1, n =>
    let rest := (dyadicIntervals ℓ (n / 2)).map fun p => (p.1 + 1, p.2)
    if n % 2 = 1 then (0, n - 1) :: rest else rest

/-- `dyadicIntervals L n` contains at most `L` dyadic intervals. -/
theorem length_dyadicIntervals_le (L n : ℕ) : (dyadicIntervals L n).length ≤ L := by
  induction L generalizing n with
  | zero => simp [dyadicIntervals]
  | succ ℓ ih =>
    unfold dyadicIntervals
    split_ifs
    · simp only [List.length_cons, List.length_map]
      exact Nat.succ_le_succ (ih (n / 2))
    · simp only [List.length_map]
      exact (ih (n / 2)).trans (Nat.le_succ _)

/-- Every interval `(ℓ, q) ∈ dyadicIntervals L n` has level `ℓ < L`. -/
theorem dyadicIntervals_fst_lt {L n ℓ q : ℕ} (h : (ℓ, q) ∈ dyadicIntervals L n) : ℓ < L := by
  induction L generalizing n ℓ q with
  | zero => simp [dyadicIntervals] at h
  | succ L ih =>
    unfold dyadicIntervals at h
    split_ifs at h with hodd
    · rcases List.mem_cons.mp h with hEq | hmem
      · injection hEq with h1 _
        omega
      · obtain ⟨⟨ℓ', q'⟩, hmem', hEq⟩ := List.mem_map.mp hmem
        injection hEq with h1 h2
        have := ih hmem'
        omega
    · obtain ⟨⟨ℓ', q'⟩, hmem', hEq⟩ := List.mem_map.mp h
      injection hEq with h1 h2
      have := ih hmem'
      omega

/-- Exact disjoint-cover property of `dyadicIntervals L n`: for every `n < 2 ^ L` and `v : ℕ`,
`v < n` holds iff `v` belongs to a unique interval `(ℓ, q) ∈ dyadicIntervals L n`
(i.e. `v / 2 ^ ℓ = q`), so summing indicators over `dyadicIntervals L n` equals
`if v < n then 1 else 0`. -/
theorem dyadicIntervals_indicator_sum {L n : ℕ} (hn : n < 2 ^ L) (v : ℕ) :
    ((dyadicIntervals L n).map fun p => if v / 2 ^ p.1 = p.2 then 1 else 0).sum =
      if v < n then 1 else 0 := by
  induction L generalizing n v with
  | zero =>
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    simp [dyadicIntervals]
  | succ L ih =>
    have hn2 : n / 2 < 2 ^ L := by
      have : 2 ^ (L + 1) = 2 ^ L * 2 := pow_succ 2 L
      omega
    have hshift :
        (((dyadicIntervals L (n / 2)).map fun p => (p.1 + 1, p.2)).map
            fun p => if v / 2 ^ p.1 = p.2 then 1 else 0).sum =
          if v / 2 < n / 2 then 1 else 0 := by
      rw [List.map_map]
      have hfn : (fun p : ℕ × ℕ => if v / 2 ^ (p.1 + 1) = p.2 then 1 else 0) =
          (fun p : ℕ × ℕ => if (v / 2) / 2 ^ p.1 = p.2 then 1 else 0) := by
        funext p
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
      simpa [Function.comp_def, hfn] using ih hn2 (v / 2)
    by_cases hodd : n % 2 = 1
    · have hdef : dyadicIntervals (L + 1) n =
          (0, n - 1) :: (dyadicIntervals L (n / 2)).map fun p => (p.1 + 1, p.2) := by
        simp [dyadicIntervals, hodd]
      rw [hdef, List.map_cons, List.sum_cons, pow_zero, Nat.div_one, hshift]
      by_cases hv : v < n
      · by_cases hveq : v = n - 1
        · have hnotlt : ¬(v / 2 < n / 2) := by omega
          rw [ite_eq_left hv, ite_eq_left hveq, ite_eq_right hnotlt]
        · have hlt2 : v / 2 < n / 2 := by omega
          rw [ite_eq_left hv, ite_eq_right hveq, ite_eq_left hlt2]
      · have hne : v ≠ n - 1 := by omega
        have hnotlt : ¬(v / 2 < n / 2) := by omega
        rw [ite_eq_right hv, ite_eq_right hne, ite_eq_right hnotlt]
    · have hdef : dyadicIntervals (L + 1) n =
          (dyadicIntervals L (n / 2)).map fun p => (p.1 + 1, p.2) := by
        simp [dyadicIntervals, hodd]
      rw [hdef, hshift]
      have hiff : v / 2 < n / 2 ↔ v < n := by omega
      simp only [hiff]

/-- State of the 1-pass deterministic dyadic Misra–Gries classification algorithm on domain
`Fin (2 ^ L)`: stores total counts `(totFalse, totTrue)` and `L` parallel Misra–Gries sketches
of capacity `k` over `(Fin (2 ^ L) × Bool)`. -/
structure DyadicMGState (L : ℕ) where
  /-- Exact count of stream items with label `false`. -/
  totFalse : ℕ
  /-- Exact count of stream items with label `true`. -/
  totTrue : ℕ
  /-- Parallel Misra–Gries sketches at each dyadic resolution level `ℓ : Fin L`. -/
  sketches : Fin L → Multiset (Fin (2 ^ L) × Bool)

/-- Estimate of `classCountLeft x y u j` from `DyadicMGState L` by summing the Misra–Gries
estimates over the `≤ L` canonical dyadic intervals covering `[0, j + 1)`. -/
def DyadicMGState.estLeft {L : ℕ} (st : DyadicMGState L) (u : Bool) (j : ℕ) : ℕ :=
  ((dyadicIntervals L (j + 1)).map fun p =>
    if hℓ : p.1 < L then
      if hq : p.2 < 2 ^ L then
        (st.sketches ⟨p.1, hℓ⟩).count (⟨p.2, hq⟩, u)
      else 0
    else 0).sum

/-- Estimated classification loss from `DyadicMGState L` at split `j`. -/
noncomputable def DyadicMGState.estLoss {L : ℕ} (st : DyadicMGState L) (j : ℕ) : ℝ :=
  let m := st.totFalse + st.totTrue
  let lf := st.estLeft false j
  let lt := st.estLeft true j
  let rf := st.totFalse - lf
  let rt := st.totTrue - lt
  ((min lf lt : ℝ) + (min rf rt : ℝ)) / (m : ℝ)

/-- **Deterministic 1-pass `Õ(1 / ε)`-space dyadic Misra–Gries algorithm** for numerical
classification (`thm:main-classification` (1)): maintains `L` parallel
`Cslib.Streaming.misraGries k` sketches (`O(L)` update time per item) and outputs `jOut ∈ [1, N]`
minimizing `st.estLoss j`. -/
noncomputable def dyadicMGClassAlg (N L k : ℕ) :
    Cslib.Streaming.Algorithm (DyadicMGState L) (Fin (2 ^ L) × Bool) ℕ where
  init :=
    { totFalse := 0
      totTrue := 0
      sketches := fun _ => (Cslib.Streaming.misraGries k).init }
  update st item :=
    { totFalse := if item.2 then st.totFalse else st.totFalse + 1
      totTrue := if item.2 then st.totTrue + 1 else st.totTrue
      sketches := fun ℓ =>
        (Cslib.Streaming.misraGries k).update (st.sketches ℓ)
          (⟨item.1.val / 2 ^ ℓ.val,
            Nat.lt_of_le_of_lt (Nat.div_le_self _ _) item.1.isLt⟩, item.2) }
  output st :=
    if hne : (Finset.Icc 1 N).Nonempty then
      Classical.choose (Finset.exists_min_image (Finset.Icc 1 N) st.estLoss hne)
    else 1

private theorem dyadicMGClassAlg_state_spec (N L k : ℕ) (s : List (Fin (2 ^ L) × Bool)) :
    let st := (dyadicMGClassAlg N L k).state s
    st.totFalse = (s.filter fun p => !p.2).length ∧
    st.totTrue = (s.filter fun p => p.2).length ∧
    ∀ ℓ : Fin L,
      st.sketches ℓ =
        (Cslib.Streaming.misraGries k).state
          (s.map fun p => (⟨p.1.val / 2 ^ ℓ.val,
            Nat.lt_of_le_of_lt (Nat.div_le_self _ _) p.1.isLt⟩, p.2)) := by
  induction s using List.reverseRecOn with
  | nil =>
    refine ⟨?_, ?_, fun ℓ => ?_⟩ <;>
      simp [Cslib.Streaming.Algorithm.state, Cslib.Streaming.Algorithm.stateFrom_nil,
        dyadicMGClassAlg]
  | append_singleton s a ih =>
    obtain ⟨hf, ht, hsk⟩ := ih
    rw [Cslib.Streaming.Algorithm.state_append, Cslib.Streaming.Algorithm.stateFrom_cons,
      Cslib.Streaming.Algorithm.stateFrom_nil]
    refine ⟨?_, ?_, fun ℓ => ?_⟩
    · change (if a.2 then ((dyadicMGClassAlg N L k).state s).totFalse
        else ((dyadicMGClassAlg N L k).state s).totFalse + 1) = _
      rw [hf, List.filter_append, List.length_append]
      cases ha : a.2 <;> simp [ha]
    · change (if a.2 then ((dyadicMGClassAlg N L k).state s).totTrue + 1
        else ((dyadicMGClassAlg N L k).state s).totTrue) = _
      rw [ht, List.filter_append, List.length_append]
      cases ha : a.2 <;> simp [ha]
    · change (Cslib.Streaming.misraGries k).update (((dyadicMGClassAlg N L k).state s).sketches ℓ)
        _ = _
      rw [hsk ℓ, List.map_append, List.map_singleton, Cslib.Streaming.Algorithm.state_append,
        Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil]

/-- **Theorem `thm:main-classification` (1), Repair B (deterministic, `Õ(1 / ε)` space)**:
For any `N + 1 < 2 ^ L` (e.g., `L = Nat.log 2 (N + 1) + 1`), `m > 0`, and Misra–Gries capacity `k`
satisfying `4 * L ≤ ε * (k + 1)`, `dyadicMGClassAlg N L k` runs in 1 pass and deterministically
outputs `jOut ∈ [1, N]` satisfying `classLoss x y jOut ≤ classOpt N x y + ε`. -/
theorem dyadicMGClassAlg_correct {N L k m : ℕ} (hN : 0 < N) (hNL : N + 1 < 2 ^ L) (hm : 0 < m)
    {ε : ℝ} (hk : 4 * (L : ℝ) ≤ ε * ((k : ℝ) + 1))
    (x : Fin m → Fin (2 ^ L)) (y : Fin m → Bool) :
    let s : List (Fin (2 ^ L) × Bool) := List.ofFn fun i : Fin m => (x i, y i)
    let jOut := (dyadicMGClassAlg N L k).run s
    1 ≤ jOut ∧ jOut ≤ N ∧
      classLoss (fun i => (x i).val) y jOut ≤ classOpt N (fun i => (x i).val) y + ε := by
  intro s jOut
  have hε : 0 < ε := by
    have hL_pos : 0 < L := by
      by_contra hL0
      have h0 : L = 0 := by omega
      subst h0; simp at hNL
    have h4L : (0 : ℝ) < 4 * (L : ℝ) := by positivity
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    nlinarith
  set xv : Fin m → ℕ := fun i => (x i).val
  have hlen : s.length = m := by simp [s]
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hspec := dyadicMGClassAlg_state_spec N L k s
  set st := (dyadicMGClassAlg N L k).state s
  have htot (u : Bool) : (if u then st.totTrue else st.totFalse) = #{i : Fin m | y i = u} := by
    have hfilt : ∀ (l : List (Fin (2 ^ L) × Bool)),
        (l.filter fun p => p.2 == u).length = #{i : Fin l.length | l[i].2 = u} := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        rw [List.filter_cons]
        simp only [Finset.card_filter, List.length_cons, Fin.sum_univ_succ, beq_iff_eq] at ih ⊢
        by_cases h : hd.2 = u
        · simp [h, ih, add_comm]
        · simp [h, ih]
    have htot_list : (if u then st.totTrue else st.totFalse) =
        #{i : Fin s.length | s[i].2 = u} := by
      rw [← hfilt s]
      cases u
      · simpa [show (fun p : Fin (2 ^ L) × Bool => p.2 == false) = (fun p => !p.2) by
          funext p; cases p.2 <;> rfl] using hspec.1
      · simpa [show (fun p : Fin (2 ^ L) × Bool => p.2 == true) = (fun p => p.2) by
          funext p; cases p.2 <;> rfl] using hspec.2.1
    rw [htot_list]
    refine Finset.card_bij (fun i _ => (⟨i.val, hlen ▸ i.isLt⟩ : Fin m)) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [s] using hi
    · intro i1 _ i2 _ h
      have hval : i1.val = i2.val := congrArg (Fin.val (n := m)) h
      exact Fin.ext hval
    · intro i hi; refine ⟨⟨i.val, hlen.symm ▸ i.isLt⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [s] using hi
  have htot_sum : st.totFalse + st.totTrue = m := by
    have hf : st.totFalse = #{i : Fin m | y i = false} := by simpa using htot false
    have ht : st.totTrue = #{i : Fin m | y i = true} := by simpa using htot true
    rw [hf, ht, ← Finset.card_union_of_disjoint]
    · have hun : (Finset.univ.filter fun i : Fin m => y i = false) ∪
          (Finset.univ.filter fun i : Fin m => y i = true) = Finset.univ := by
        ext i; cases y i <;> simp
      rw [hun, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; cases h2
  -- Key approximation lemma for estLeft: true - (ε/4)*m ≤ estLeft ≤ true
  have hest_bounds : ∀ j ∈ Finset.Icc 1 N, ∀ u : Bool,
      st.estLeft u j ≤ classCountLeft xv y u j ∧
      (classCountLeft xv y u j : ℝ) - (ε / 4) * (m : ℝ) ≤ (st.estLeft u j : ℝ) := by
    intro j hj u
    have hj_lt : j + 1 < 2 ^ L := by
      have := (Finset.mem_Icc.mp hj).2
      omega
    -- Count of a dyadic bucket (ℓ, q) with label u
    have hbucket_count (ℓ : Fin L) (q : Fin (2 ^ L)) :
        (s.map fun p => (⟨p.1.val / 2 ^ ℓ.val,
            Nat.lt_of_le_of_lt (Nat.div_le_self _ _) p.1.isLt⟩, p.2)).count (q, u) =
          #{i : Fin m | xv i / 2 ^ ℓ.val = q.val ∧ y i = u} := by
      have hlist : ∀ (l : List (Fin (2 ^ L) × Bool)),
          (l.map fun p => (⟨p.1.val / 2 ^ ℓ.val,
              Nat.lt_of_le_of_lt (Nat.div_le_self _ _) p.1.isLt⟩, p.2)).count (q, u) =
            #{i : Fin l.length | l[i].1.val / 2 ^ ℓ.val = q.val ∧ l[i].2 = u} := by
        intro l
        induction l with
        | nil => simp
        | cons hd tl ih =>
          rw [List.map_cons, List.count_cons, ih]
          simp only [Finset.card_filter, List.length_cons, Fin.sum_univ_succ, beq_iff_eq,
            Prod.ext_iff, Fin.ext_iff]
          by_cases h : hd.1.val / 2 ^ ℓ.val = q.val ∧ hd.2 = u
          · simp [h, add_comm]
          · simp [h]
      rw [hlist s]
      refine Finset.card_bij (fun i _ => (⟨i.val, hlen ▸ i.isLt⟩ : Fin m)) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [s, xv] using hi
      · intro i1 _ i2 _ h
        have hval : i1.val = i2.val := congrArg (Fin.val (n := m)) h
        exact Fin.ext hval
      · intro i hi; refine ⟨⟨i.val, hlen.symm ▸ i.isLt⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [s, xv] using hi
    -- Exact sum of bucket counts over dyadicIntervals L (j + 1) equals classCountLeft xv y u j
    have hsum_true :
        ((dyadicIntervals L (j + 1)).map fun p =>
          #{i : Fin m | xv i / 2 ^ p.1 = p.2 ∧ y i = u}).sum =
        classCountLeft xv y u j := by
      have h1 : ∀ (l : List (ℕ × ℕ)),
          (l.map fun p => #{i : Fin m | xv i / 2 ^ p.1 = p.2 ∧ y i = u}).sum =
            ∑ i : Fin m, if y i = u then
              (l.map fun p => if xv i / 2 ^ p.1 = p.2 then 1 else 0).sum else 0 := by
        intro l
        induction l with
        | nil => simp
        | cons hd tl ih =>
          rw [List.map_cons, List.sum_cons, ih, Finset.card_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [List.map_cons, List.sum_cons]
          by_cases hy : y i = u <;> by_cases hx : xv i / 2 ^ hd.1 = hd.2 <;> simp [hy, hx]
      rw [h1, classCountLeft_eq_card, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dyadicIntervals_indicator_sum hj_lt (xv i)]
      have hiff : xv i < j + 1 ↔ xv i ≤ j := Nat.lt_succ_iff
      by_cases hy : y i = u <;> simp [hy, hiff]
    -- Every (ℓ, q) in dyadicIntervals L (j + 1) has ℓ < L and q < 2 ^ L
    have hq_lt : ∀ p ∈ dyadicIntervals L (j + 1), p.1 < L ∧ p.2 < 2 ^ L := by
      intro ⟨ℓ, q⟩ hmem
      have hℓ := dyadicIntervals_fst_lt hmem
      refine ⟨hℓ, ?_⟩
      -- Every element of dyadicIntervals L n has q < n < 2^L
      have hq_le : ∀ {L' n' ℓ' q' : ℕ}, (ℓ', q') ∈ dyadicIntervals L' n' → q' < n' := by
        intro L'
        induction L' with
        | zero => intro _ _ _ h; simp [dyadicIntervals] at h
        | succ L' ih' =>
          intro n' ℓ' q' h
          unfold dyadicIntervals at h
          split_ifs at h with hodd
          · rcases List.mem_cons.mp h with hEq | hm'
            · injection hEq with _ hq; omega
            · obtain ⟨⟨a, b⟩, hab, hEq⟩ := List.mem_map.mp hm'
              injection hEq with _ hq
              have := ih' hab
              omega
          · obtain ⟨⟨a, b⟩, hab, hEq⟩ := List.mem_map.mp h
            injection hEq with _ hq
            have := ih' hab
            omega
      exact (hq_le hmem).trans hj_lt
    -- Compare term by term via MisraGries.run_le_count and count_sub_div_le_run
    have hterm_le : ∀ p ∈ dyadicIntervals L (j + 1),
        (if hℓ : p.1 < L then
          if hq : p.2 < 2 ^ L then (st.sketches ⟨p.1, hℓ⟩).count (⟨p.2, hq⟩, u) else 0
        else 0) ≤ #{i : Fin m | xv i / 2 ^ p.1 = p.2 ∧ y i = u} := by
      intro p hp
      obtain ⟨hℓ, hq⟩ := hq_lt p hp
      rw [dite_eq_left hℓ, dite_eq_left hq, hspec.2.2 ⟨p.1, hℓ⟩,
        ← hbucket_count ⟨p.1, hℓ⟩ ⟨p.2, hq⟩]
      exact Cslib.Streaming.MisraGries.run_le_count _ _
    have hterm_ge : ∀ p ∈ dyadicIntervals L (j + 1),
        (#{i : Fin m | xv i / 2 ^ p.1 = p.2 ∧ y i = u} : ℝ) - (m : ℝ) / ((k : ℝ) + 1) ≤
          ((if hℓ : p.1 < L then
            if hq : p.2 < 2 ^ L then (st.sketches ⟨p.1, hℓ⟩).count (⟨p.2, hq⟩, u) else 0
          else 0 : ℕ) : ℝ) := by
      intro p hp
      obtain ⟨hℓ, hq⟩ := hq_lt p hp
      rw [dite_eq_left hℓ, dite_eq_left hq, hspec.2.2 ⟨p.1, hℓ⟩,
        ← hbucket_count ⟨p.1, hℓ⟩ ⟨p.2, hq⟩]
      have hmg := Cslib.Streaming.MisraGries.count_sub_div_le_run (k := k)
        (s.map fun q => ((⟨q.1.val / 2 ^ p.1,
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) q.1.isLt⟩ : Fin (2 ^ L)), q.2))
        ((⟨p.2, hq⟩ : Fin (2 ^ L)), u)
      simpa [Cslib.Streaming.Algorithm.run, Cslib.Streaming.misraGries,
        List.length_map, hlen] using hmg
    -- Sum term-by-term inequalities over dyadicIntervals L (j + 1)
    have hlist_sum_le : ∀ (l : List (ℕ × ℕ)) (f g : ℕ × ℕ → ℕ),
        (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum := by
      intro l f g h
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (h a (List.mem_cons_self ..))
          (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hlist_sum_leR : ∀ (l : List (ℕ × ℕ)) (f g : ℕ × ℕ → ℝ),
        (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum := by
      intro l f g h
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (h a (List.mem_cons_self ..))
          (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hlist_sub_sum : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℝ) (c : ℝ),
        (l.map fun a => f a - c).sum = (l.map f).sum - (l.length : ℝ) * c := by
      intro l f c
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
        ring
    have hcast_sum : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ),
        (((l.map f).sum : ℕ) : ℝ) = (l.map fun a => (f a : ℝ)).sum := by
      intro l f
      induction l with
      | nil => simp
      | cons a tl ih => simp [ih]
    constructor
    · rw [DyadicMGState.estLeft, ← hsum_true]
      exact hlist_sum_le (dyadicIntervals L (j + 1)) _ _ hterm_le
    · have h1 := hlist_sum_leR (dyadicIntervals L (j + 1)) _ _ hterm_ge
      rw [hlist_sub_sum, ← hcast_sum, hsum_true, ← hcast_sum] at h1
      have hlen_le : ((dyadicIntervals L (j + 1)).length : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast length_dyadicIntervals_le L (j + 1)
      have herr_le : (L : ℝ) * ((m : ℝ) / ((k : ℝ) + 1)) ≤ (ε / 4) * (m : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      have herr_le' : ((dyadicIntervals L (j + 1)).length : ℝ) * ((m : ℝ) / ((k : ℝ) + 1)) ≤
          (ε / 4) * (m : ℝ) :=
        (mul_le_mul_of_nonneg_right hlen_le (by positivity)).trans herr_le
      rw [DyadicMGState.estLeft]
      linarith
  -- Bound |st.estLoss j - classLoss xv y j| ≤ ε / 2 for every j ∈ [1, N]
  have hloss_err : ∀ j ∈ Finset.Icc 1 N, |st.estLoss j - classLoss xv y j| ≤ ε / 2 := by
    intro j hj
    have hlf := hest_bounds j hj false
    have hlt := hest_bounds j hj true
    have htotF : st.totFalse = classCountLeft xv y false j + classCountRight xv y false j := by
      rw [classCountLeft_add_right]; simpa using htot false
    have htotT : st.totTrue = classCountLeft xv y true j + classCountRight xv y true j := by
      rw [classCountLeft_add_right]; simpa using htot true
    have hrf_sub : ((st.totFalse - st.estLeft false j : ℕ) : ℝ) =
        (st.totFalse : ℝ) - (st.estLeft false j : ℝ) :=
      Nat.cast_sub (hlf.1.trans (by omega))
    have hrt_sub : ((st.totTrue - st.estLeft true j : ℕ) : ℝ) =
        (st.totTrue : ℝ) - (st.estLeft true j : ℝ) :=
      Nat.cast_sub (hlt.1.trans (by omega))
    have habs_lf : |(st.estLeft false j : ℝ) - (classCountLeft xv y false j : ℝ)| ≤
        (ε / 4) * (m : ℝ) := by
      rw [abs_le]; exact ⟨by linarith [hlf.2], by
        have : (st.estLeft false j : ℝ) ≤ (classCountLeft xv y false j : ℝ) := by
          exact_mod_cast hlf.1
        linarith [show (0 : ℝ) ≤ (ε / 4) * (m : ℝ) by positivity]⟩
    have habs_lt : |(st.estLeft true j : ℝ) - (classCountLeft xv y true j : ℝ)| ≤
        (ε / 4) * (m : ℝ) := by
      rw [abs_le]; exact ⟨by linarith [hlt.2], by
        have : (st.estLeft true j : ℝ) ≤ (classCountLeft xv y true j : ℝ) := by exact_mod_cast hlt.1
        linarith [show (0 : ℝ) ≤ (ε / 4) * (m : ℝ) by positivity]⟩
    have habs_rf : |((st.totFalse - st.estLeft false j : ℕ) : ℝ) -
        (classCountRight xv y false j : ℝ)| ≤ (ε / 4) * (m : ℝ) := by
      rw [hrf_sub, htotF, Nat.cast_add]
      have : (classCountLeft xv y false j : ℝ) + (classCountRight xv y false j : ℝ) -
          (st.estLeft false j : ℝ) - (classCountRight xv y false j : ℝ) =
        -((st.estLeft false j : ℝ) - (classCountLeft xv y false j : ℝ)) := by ring
      rw [this, abs_neg]
      exact habs_lf
    have habs_rt : |((st.totTrue - st.estLeft true j : ℕ) : ℝ) -
        (classCountRight xv y true j : ℝ)| ≤ (ε / 4) * (m : ℝ) := by
      rw [hrt_sub, htotT, Nat.cast_add]
      have : (classCountLeft xv y true j : ℝ) + (classCountRight xv y true j : ℝ) -
          (st.estLeft true j : ℝ) - (classCountRight xv y true j : ℝ) =
        -((st.estLeft true j : ℝ) - (classCountLeft xv y true j : ℝ)) := by ring
      rw [this, abs_neg]
      exact habs_lt
    have hm1 := abs_min_sub_min_le' _ _ _ _ ((ε / 4) * (m : ℝ)) habs_lf habs_lt
    have hm2 := abs_min_sub_min_le' _ _ _ _ ((ε / 4) * (m : ℝ)) habs_rf habs_rt
    rw [DyadicMGState.estLoss, htot_sum, classLoss_eq_div, classErrLeft_eq_min,
      classErrRight_eq_min, ← sub_div, abs_div, abs_of_pos hmR, div_le_iff₀ hmR]
    simp only [Nat.cast_min] at hm1 hm2 ⊢
    have hrew : ∀ u1 u2 v1 v2 : ℝ, (u1 + u2) - (v1 + v2) = (u1 - v1) + (u2 - v2) := by
      intros; ring
    rw [hrew]
    exact (abs_add_le _ _).trans (by linarith)
  -- Minimizing st.estLoss over [1, N] achieves classOpt + ε
  have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  have hspec_min := Classical.choose_spec (Finset.exists_min_image (Finset.Icc 1 N) st.estLoss hne)
  have hjOut_eq : jOut =
      Classical.choose (Finset.exists_min_image (Finset.Icc 1 N) st.estLoss hne) := by
    change (if hne' : (Finset.Icc 1 N).Nonempty then
      Classical.choose (Finset.exists_min_image (Finset.Icc 1 N) st.estLoss hne') else 1) = _
    rw [dite_eq_left hne]
  have hjOut_mem : jOut ∈ Finset.Icc 1 N := hjOut_eq ▸ hspec_min.1
  have hjOut_bnd := Finset.mem_Icc.mp hjOut_mem
  obtain ⟨jStar, hj1, hjN, hopt⟩ := exists_classLoss_eq_classOpt hN xv y
  have hmin : st.estLoss jOut ≤ st.estLoss jStar :=
    hjOut_eq ▸ hspec_min.2 jStar (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)
  have he1 := (abs_le.mp (hloss_err jOut hjOut_mem)).1
  have he2 := (abs_le.mp (hloss_err jStar (Finset.mem_Icc.mpr ⟨hj1, hjN⟩))).2
  refine ⟨hjOut_bnd.1, hjOut_bnd.2, ?_⟩
  linarith

/-- **Theorem `thm:main-classification` (1), Repair B (formal bit-space bound, `Õ(1 / ε)` bits)**:
`dyadicMGClassAlg N L k` uses at most `b` bits of memory on streams of length at most `m`
whenever `(m + 1) ^ 2 * ((2 * 2 ^ L * (m + 1) + 1) ^ k) ^ L ≤ 2 ^ b`. For `L = O(log N)` and
`k = O(log N / ε)`, this gives `b = O(log² N * (log N + log m) / ε) = Õ(1 / ε)` bits. -/
theorem dyadicMGClassAlg_spaceLE {N L k m b : ℕ}
    (hb : (m + 1) ^ 2 * ((2 * 2 ^ L * (m + 1) + 1) ^ k) ^ L ≤ 2 ^ b) :
    (dyadicMGClassAlg N L k).SpaceLE m b := by
  classical
  -- Each Misra–Gries sketch on Fin (2 ^ L) × Bool has a finite reachable set of size
  -- at most (2 * 2^L * (m + 1) + 1)^k (via spaceLE_misraGries)
  set Ksz : ℕ := (Fintype.card (Fin (2 ^ L) × Bool) * (m + 1) + 1) ^ k
  have hKsz_eq : Ksz = (2 * 2 ^ L * (m + 1) + 1) ^ k := by
    simp only [Ksz, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  -- Reachable multisets for a single Misra–Gries sketch of capacity k on length ≤ m
  let encMG : (Fin k → Option (Fin (2 ^ L) × Bool × Fin (m + 1))) →
      Multiset (Fin (2 ^ L) × Bool) := fun f =>
    ∑ i : Fin k, match f i with
      | none => 0
      | some (a, u, c) => Multiset.replicate c.val (a, u)
  set Tmg : Finset (Multiset (Fin (2 ^ L) × Bool)) := Finset.univ.image encMG
  have hTmg_mem : ∀ (l : List (Fin (2 ^ L) × Bool)), l.length ≤ m →
      (Cslib.Streaming.misraGries k).state l ∈ Tmg := by
    intro l hl
    set q := (Cslib.Streaming.misraGries k).state l
    have hcard : q.toFinset.card ≤ k := Cslib.Streaming.MisraGries.card_toFinset_state_le l
    have hle : q ≤ (l : Multiset (Fin (2 ^ L) × Bool)) :=
      Cslib.Streaming.MisraGries.state_le l
    let keys := q.toFinset.toList
    have hkeys_len : keys.length ≤ k := by simpa [keys] using hcard
    have hkeys_nd : keys.Nodup := Finset.nodup_toList q.toFinset
    let f : Fin k → Option (Fin (2 ^ L) × Bool × Fin (m + 1)) := fun i =>
      if hi : i.val < keys.length then
        let p := keys[i.val]
        some (p.1, p.2, ⟨q.count p, Nat.lt_succ_of_le
          ((Multiset.count_le_of_le p hle).trans
            ((Multiset.count_le_card p _).trans (by simpa using hl)))⟩)
      else none
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
    ext x
    have hsum_cnt : (encMG f).count x =
        ∑ i : Fin k, (match f i with
          | none => (0 : Multiset (Fin (2 ^ L) × Bool))
          | some (a, u, c) => Multiset.replicate c.val (a, u)).count x := by
      simp only [encMG, Multiset.count_sum']
    rw [hsum_cnt]
    have hterm : ∀ i : Fin k,
        (match f i with
          | none => (0 : Multiset (Fin (2 ^ L) × Bool))
          | some (a, u, c) => Multiset.replicate c.val (a, u)).count x =
        if hi : i.val < keys.length then
          if keys[i.val] = x then q.count x else 0
        else 0 := by
      intro i
      dsimp only [f]
      split_ifs with hi hEq
      · simp [hEq]
      · dsimp only
        rw [Prod.mk.eta, Multiset.count_eq_zero]
        intro hmem
        exact hEq (Multiset.mem_replicate.mp hmem).2.symm
      · simp
    simp_rw [hterm]
    by_cases hx : x ∈ q.toFinset
    · have hx_list : x ∈ keys := Finset.mem_toList.mpr hx
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hx_list
      let i0 : Fin k := ⟨idx, lt_of_lt_of_le hidx_lt hkeys_len⟩
      rw [Finset.sum_eq_single i0]
      · simp [i0, hidx_lt, hidx_eq]
      · intro i _ hne
        split_ifs with hi hEq
        · exfalso
          have hdup := (List.nodup_iff_injective_getElem.mp hkeys_nd)
            (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨idx, hidx_lt⟩) (by simpa [hidx_eq] using hEq)
          have hval : i.val = idx := congrArg Fin.val hdup
          exact hne (Fin.ext hval)
        · rfl
        · rfl
      · intro hnot; exact (hnot (Finset.mem_univ i0)).elim
    · have hcnt0 : q.count x = 0 := Multiset.count_eq_zero.mpr (by simpa using hx)
      rw [hcnt0]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with hi hEq
      · rfl
      · rfl
      · rfl
  have hTmg_card : Tmg.card ≤ (2 * 2 ^ L * (m + 1) + 1) ^ k := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    have heq : 2 ^ L * (2 * (m + 1)) + 1 = 2 * 2 ^ L * (m + 1) + 1 := by ring
    rw [heq]
  -- Assemble finite superset of reachable DyadicMGState L states
  let encState : Fin (m + 1) × Fin (m + 1) × (Fin L → Tmg) → DyadicMGState L :=
    fun t => { totFalse := t.1.val, totTrue := t.2.1.val, sketches := fun ℓ => (t.2.2 ℓ).val }
  refine Cslib.Streaming.Algorithm.spaceLE_of_subset_finset
    (T := Finset.univ.image encState) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    have hspec := dyadicMGClassAlg_state_spec N L k s
    have hF : ((dyadicMGClassAlg N L k).state s).totFalse ≤ m := by
      rw [hspec.1]; exact (List.length_filter_le _ _).trans hs
    have hT : ((dyadicMGClassAlg N L k).state s).totTrue ≤ m := by
      rw [hspec.2.1]; exact (List.length_filter_le _ _).trans hs
    have hS : ∀ ℓ : Fin L, ((dyadicMGClassAlg N L k).state s).sketches ℓ ∈ Tmg := fun ℓ => by
      rw [hspec.2.2 ℓ]
      exact hTmg_mem _ (by simpa using hs)
    let g : Fin (m + 1) × Fin (m + 1) × (Fin L → Tmg) :=
      (⟨((dyadicMGClassAlg N L k).state s).totFalse, Nat.lt_succ_of_le hF⟩,
       ⟨((dyadicMGClassAlg N L k).state s).totTrue, Nat.lt_succ_of_le hT⟩,
       fun ℓ => ⟨((dyadicMGClassAlg N L k).state s).sketches ℓ, hS ℓ⟩)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩)
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
    have hpow : Tmg.card ^ L ≤ ((2 * 2 ^ L * (m + 1) + 1) ^ k) ^ L :=
      Nat.pow_le_pow_left hTmg_card L
    have hmul : (m + 1) * ((m + 1) * Tmg.card ^ L) ≤
        (m + 1) ^ 2 * ((2 * 2 ^ L * (m + 1) + 1) ^ k) ^ L := by
      rw [sq, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
    exact hmul.trans hb

/-! ### Theorem `thm:main-classification` (1), Repair C: 2-pass `Õ(1/ε)`-space sampling -/

/-- Output split selected in Pass 2 from a list of positive candidate splits `posSplits`
by minimizing exact `classLoss x y j`. -/
noncomputable def selectMinClassSplit {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool)
    (posSplits : List ℕ) : ℕ :=
  if hne : posSplits.toFinset.Nonempty then
    Classical.choose (Finset.exists_min_image posSplits.toFinset (classLoss x y) hne)
  else 1

/-- **Theorem `thm:main-classification` (1), Repair C (2-pass sampling, `O(1)` update,
`Õ(1 / ε)` space)**: Pass 1 uses `p = min 1 (C log N / ((ε / 4) * m))` to build
`O(1 / ε)` candidate splits via `buildCandidateSplitsLoop`; Pass 2 evaluates exact `classLoss`
on the candidate splits. By `classLoss_le_add_of_lt`, this achieves `L(jOut) ≤ OPT + ε`
with probability at least `1 - 2 / N`. -/
theorem classificationAdditiveTwoPass_highProb {N m : ℕ} (hN : 2 ≤ N) (hm : 0 < m)
    (x : Fin m → ℕ) (y : Fin m → Bool) {ε C : ℝ} (hε : 0 < ε) (hC : 400 ≤ C)
    (p : I) (hp_eq : (p : ℝ) = min 1 (C * Real.log (N : ℝ) / ((ε / 4) * (m : ℝ)))) :
    let ε' := ε / 4
    let μ := max (C * Real.log (N : ℝ) / ε') (3 * Real.log (N : ℝ))
    1 - 2 / (N : ℝ) ≤
      ((bernoulliSamplePMF m p).toOuterMeasure
        {ω |
          let est := fun a b => (sampledRangeCount x a b ω : ℝ) / (p : ℝ)
          let posSplits := (buildCandidateSplitsLoop N est (ε' * (m : ℝ)) N 0).1
          let jOut := selectMinClassSplit x y posSplits
          posSplits.length ≤ ⌊16 / ε'⌋₊ + 2 ∧
          1 ≤ jOut ∧ jOut ≤ N ∧
          classLoss x y jOut ≤ classOpt N x y + ε ∧
          (totalSampled ω : ℝ) ≤ 2 * μ}).toReal := by
  intro ε' μ
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hε' : 0 < ε' := by positivity
  have hT : 0 < ε' * (m : ℝ) := mul_pos hε' hmR
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hp0 : 0 < (p : ℝ) := by
    rw [hp_eq]; exact lt_min zero_lt_one (by positivity)
  have hgood_prob :=
    sampling_range_estimation_clamped hN x hT (by linarith : (8 : ℝ) ≤ C) p hp_eq
  have hμ_ge : (p : ℝ) * (m : ℝ) ≤ μ := by
    have h1 : (p : ℝ) ≤ C * Real.log (N : ℝ) / (ε' * (m : ℝ)) := by
      rw [hp_eq]; exact min_le_right _ _
    have h2 : (p : ℝ) * (m : ℝ) ≤ C * Real.log (N : ℝ) / ε' := by
      refine (mul_le_mul_of_nonneg_right h1 hmR.le).trans_eq ?_
      field_simp
    exact h2.trans (le_max_left _ _)
  have hcnt_prob := sampling_total_count_bound (by omega) p hμ_ge (le_max_right _ _)
  set Egood : Set (Fin m → Bool) := {ω | SamplingRangeGood N x (ε' * (m : ℝ)) (p : ℝ) ω}
  set Eout : Set (Fin m → Bool) :=
    {ω |
      let est := fun a b => (sampledRangeCount x a b ω : ℝ) / (p : ℝ)
      let posSplits := (buildCandidateSplitsLoop N est (ε' * (m : ℝ)) N 0).1
      let jOut := selectMinClassSplit x y posSplits
      posSplits.length ≤ ⌊16 / ε'⌋₊ + 2 ∧
      1 ≤ jOut ∧ jOut ≤ N ∧
      classLoss x y jOut ≤ classOpt N x y + ε ∧
      (totalSampled ω : ℝ) ≤ 2 * μ}
  have hsub : Egood ∩ {ω | (totalSampled ω : ℝ) ≤ 2 * μ} ⊆ Eout := by
    intro ω ⟨hg, hc⟩
    obtain ⟨hlen, hbounds, happrox⟩ :=
      buildCandidateSplits_of_good (by omega) hm x hε' hg
    obtain ⟨jStar, hj1, hjN, hopt⟩ := exists_classLoss_eq_classOpt (N := N) (by omega) x y
    obtain ⟨jc, hjc_mem, hle_jc, hgap⟩ := happrox jStar hj1 hjN
    set est := fun a b => (sampledRangeCount x a b ω : ℝ) / (p : ℝ)
    set posSplits := (buildCandidateSplitsLoop N est (ε' * (m : ℝ)) N 0).1
    set jOut := selectMinClassSplit x y posSplits
    have hne : posSplits.toFinset.Nonempty := ⟨jc, List.mem_toFinset.mpr hjc_mem⟩
    have hspec := Classical.choose_spec
      (Finset.exists_min_image posSplits.toFinset (classLoss x y) hne)
    have hjOut_eq : jOut =
        Classical.choose (Finset.exists_min_image posSplits.toFinset (classLoss x y) hne) := by
      simp only [jOut, selectMinClassSplit, dite_eq_left hne]
    have hjOut_bnd := hbounds jOut (List.mem_toFinset.mp (hjOut_eq ▸ hspec.1))
    have hle_c : classLoss x y jOut ≤ classLoss x y jc :=
      hjOut_eq ▸ hspec.2 jc (List.mem_toFinset.mpr hjc_mem)
    have hstab := classLoss_le_add_of_lt x y hle_jc
    have hdiv : (iocCount x jStar jc : ℝ) / (m : ℝ) ≤ ε := by
      rw [div_le_iff₀ hmR]
      have : 4 * ε' = ε := by simp only [ε']; ring
      nlinarith
    refine ⟨hlen, hjOut_bnd.1, hjOut_bnd.2, ?_, hc⟩
    linarith
  have hbad_sub : Eoutᶜ ⊆ Egoodᶜ ∪ {ω | 2 * μ ≤ (totalSampled ω : ℝ)} := by
    intro ω hω
    by_cases hg : ω ∈ Egood
    · refine Or.inr ?_
      by_contra hlt
      have hc : (totalSampled ω : ℝ) ≤ 2 * μ := le_of_not_ge hlt
      exact hω (hsub ⟨hg, hc⟩)
    · exact Or.inl hg
  have hbad_le : ((bernoulliSamplePMF m p).toOuterMeasure Eoutᶜ).toReal ≤ 2 / (N : ℝ) := by
    have h1 := ENNReal.toReal_mono (toOuterMeasure_ne_top (bernoulliSamplePMF m p) _)
      (MeasureTheory.measure_mono (μ := (bernoulliSamplePMF m p).toOuterMeasure) hbad_sub)
    have h2 := ENNReal.toReal_le_add
      (MeasureTheory.measure_union_le (μ := (bernoulliSamplePMF m p).toOuterMeasure)
        Egoodᶜ {ω | 2 * μ ≤ (totalSampled ω : ℝ)})
      (toOuterMeasure_ne_top (bernoulliSamplePMF m p) _)
      (toOuterMeasure_ne_top (bernoulliSamplePMF m p) _)
    have hcomp_g := toOuterMeasure_toReal_add_compl (bernoulliSamplePMF m p) Egood
    have htwo : 1 / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) := by ring
    linarith
  have hcomp_o := toOuterMeasure_toReal_add_compl (bernoulliSamplePMF m p) Eout
  linarith

/-! ### Algorithm 5 & Theorem `thm:main-classification` (2)–(3) (`main.tex:210–214`, `752–810`) -/

/-- **Theorem `thm:main-classification` (2) (`main.tex:210`, `752–799`)**:
Running Algorithm 5 (`monotoneGridOptimize`) over the integer geometric grid `intGeomGrid m ε`
uses `O(log N)` passes and `(⌈log_{1+ε} m⌉₊ + 2)² = Õ(1 / ε²)` parallel guesses, and
deterministically outputs `jOut ∈ [1, N]` satisfying
`classLoss x y jOut ≤ (1 + ε) * classOpt N x y`. -/
theorem classificationMultiplicative_correct {N m : ℕ} (hN : 0 < N)
    (x : Fin m → ℕ) (y : Fin m → Bool) {ε : ℝ} (hε : 0 < ε) :
    let G := intGeomGrid m ε
    let jOut := monotoneGridOptimize N (fun j => (classErrLeft x y j : ℝ))
      (fun j => (classErrRight x y j : ℝ)) G
    1 ≤ jOut ∧ jOut ≤ N ∧ classLoss x y jOut ≤ (1 + ε) * classOpt N x y := by
  intro G jOut
  obtain ⟨jStar, hj1, hjN, hopt⟩ := exists_classLoss_eq_classOpt hN x y
  have hcovL := exists_mem_intGeomGrid_approx hε (classErrLeft_le x y jStar)
  have hcovR := exists_mem_intGeomGrid_approx hε (classErrRight_le x y jStar)
  have hres := monotoneGridOptimize_approx hN
    (errL := fun j => (classErrLeft x y j : ℝ)) (errR := fun j => (classErrRight x y j : ℝ))
    (fun a b _ hab _ => by exact_mod_cast classErrLeft_mono x y hab)
    (fun a b _ hab _ => by exact_mod_cast classErrRight_anti x y hab)
    hj1 hjN hcovL hcovR
  refine ⟨hres.1, hres.2.1, ?_⟩
  rw [← hopt, classLoss_eq_div, classLoss_eq_div, mul_div_assoc']
  exact div_le_div_of_nonneg_right hres.2.2 (Nat.cast_nonneg m)

/-- **Theorem `thm:main-classification` (3) (`main.tex:212`, `800–810`)**:
For any `β ∈ (0, 1)`, running batched Algorithm 5 (`monotoneBatchGridOptimize`) with
`r = batchStepSize N β` and `rounds = batchRoundCount β = ⌊2 / β⌋₊ + 1` uses at most `N ^ β`
queries per guess per round (`Õ(N^β / ε²)` space) in `O(1 / β)` passes, and deterministically
outputs `jOut ∈ [1, N]` satisfying `classLoss x y jOut ≤ (1 + ε) * classOpt N x y`. -/
theorem classificationBatchedMultiplicative_correct {N m : ℕ} (hN : 0 < N)
    (x : Fin m → ℕ) (y : Fin m → Bool) {ε β : ℝ} (hε : 0 < ε) (hβ0 : 0 < β) :
    let G := intGeomGrid m ε
    let jOut := monotoneBatchGridOptimize N (fun j => (classErrLeft x y j : ℝ))
      (fun j => (classErrRight x y j : ℝ)) G (batchStepSize N β) (batchRoundCount β)
    1 ≤ jOut ∧ jOut ≤ N ∧ classLoss x y jOut ≤ (1 + ε) * classOpt N x y := by
  intro G jOut
  obtain ⟨jStar, hj1, hjN, hopt⟩ := exists_classLoss_eq_classOpt hN x y
  have hcovL := exists_mem_intGeomGrid_approx hε (classErrLeft_le x y jStar)
  have hcovR := exists_mem_intGeomGrid_approx hε (classErrRight_le x y jStar)
  have hres := monotoneBatchGridOptimize_approx hN
    (errL := fun j => (classErrLeft x y j : ℝ)) (errR := fun j => (classErrRight x y j : ℝ))
    (fun a b _ hab _ => by exact_mod_cast classErrLeft_mono x y hab)
    (fun a b _ hab _ => by exact_mod_cast classErrRight_anti x y hab)
    (lt_two_pow_batchRoundCount_mul hN hβ0) hj1 hjN hcovL hcovR
  refine ⟨hres.1, hres.2.1, ?_⟩
  rw [← hopt, classLoss_eq_div, classLoss_eq_div, mul_div_assoc']
  exact div_le_div_of_nonneg_right hres.2.2 (Nat.cast_nonneg m)

end Papers.arxiv_2403_19867
