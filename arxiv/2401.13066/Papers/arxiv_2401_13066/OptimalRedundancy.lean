module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenhart K. Schubert, "Predictability and
   Randomness", arXiv:2401.13066 (v1), https://arxiv.org/abs/2401.13066v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import Papers.arxiv_2401_13066.MartinLofRandomness
public import Papers.arxiv_2401_13066.UniversalPredictor

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic
import Papers.arxiv_2401_13066.Predictors
import Papers.arxiv_2401_13066.WeightedTestPredictors

/-!
# Section 3 (Part III): Redundancy Characterization and Canonical Randomness Equivalence

Formalizes the Corollary of Theorem 8 (Levin) and the alternate redundancy form of Theorem 9 of
Lenhart K. Schubert, *Predictability and Randomness* (`arXiv:2401.13066v1`), Section 3
(`main.tex:1129-1142`, `main.tex:1185-1186`), together with the canonical Cantor-space
characterization of Martin-Löf randomness:

- `IsOptimalUniversalPredictor.pos`: every optimal universal predictor is strictly positive on
  every finite binary word.
- `isMLRandomRel_iff_abs_redundancy_sub_bounded` and
  `isMLRandomRel_iff_real_abs_redundancy_sub_bounded`: for any optimal universal predictor `p` and
  recursive sequential distribution `p'`, an infinite binary sequence `z` is Martin-Löf random
  relative to `p'` iff `|rp(z(n)) - rp'(z(n))|` is bounded in `n`.
- `isMLRandom_iff_abs_redundancy_bounded` and `isMLRandom_iff_real_abs_redundancy_bounded`: in
  particular, `z` is Martin-Löf random iff `|rp(z(n))|` is bounded in `n`.
- `computable_iff_exists_redundancy_ge_sub_of_optimalUniversalPredictor`: alternate form of
  Theorem 9 characterizing computable sequences via `n - c ≤ rp(z(n))`.
- `isMLRandom_iff_computability_isMartinLofRandom`: equivalence between sequential-test
  Martin-Löf randomness (`IsMLRandom z`) and Cantor-space Martin-Löf randomness
  (`Computability.IsMartinLofRandom z`).

## Source correspondence

- `main.tex`:
  - Corollary of Theorem 8 (`main.tex:1129-1142`)
  - Alternate phrasing of Theorem 9 (`main.tex:1185-1186`)
- Canonical algorithmic-randomness carrier equivalence (`Computability.IsMartinLofRandom`)
-/

public section

namespace Papers.arxiv_2401_13066

/-- Every optimal universal predictor `p` is strictly positive on all finite binary words
(`0 < p x` for all `x : List Bool`). -/
theorem IsOptimalUniversalPredictor.pos {p : List Bool → ℝ}
    (hp : IsOptimalUniversalPredictor p) (x : List Bool) : 0 < p x := by
  obtain ⟨_, hp_opt⟩ := isOptimalUniversalPredictor_iff.mp hp
  obtain ⟨_, hc⟩ := hp_opt uniformDistribution incPred_uniform
  by_contra hle
  have hle' : p x ≤ 0 := not_lt.mp hle
  have hx := hc x
  rw [wordRedundancyEReal_uniform, wordRedundancyEReal_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hle' h, EReal.bot_add] at hx
  exact absurd hx (by simp)

/-- **Corollary of Theorem 8** (Levin, `EReal` form; `main.tex:1129-1142`): For any optimal
universal predictor `p` and recursive sequential distribution `p'`, an infinite binary sequence `z`
is Martin-Löf random relative to `p'` iff `rp(z(n)) - rp'(z(n))` is absolutely bounded in `n`. -/
theorem isMLRandomRel_iff_abs_redundancy_sub_bounded
    {p p' : List Bool → ℝ} (hp : IsOptimalUniversalPredictor p)
    (hp' : IsRecursiveSeqDist p') (z : ℕ → Bool) :
    IsMLRandomRel p' z ↔
      ∃ C : ℝ, ∀ n : ℕ,
        wordRedundancyEReal p' (Computability.prefixWord z n) - (C : EReal) ≤
          wordRedundancyEReal p (Computability.prefixWord z n) ∧
        wordRedundancyEReal p (Computability.prefixWord z n) ≤
          wordRedundancyEReal p' (Computability.prefixWord z n) + (C : EReal) := by
  obtain ⟨_, hp_opt⟩ := isOptimalUniversalPredictor_iff.mp hp
  obtain ⟨hp'_dist, hp'_rec⟩ := isRecursiveSeqDist_iff.mp hp'
  have hp'_inc : IsIncrementablePredictor p' :=
    isIncrementablePredictor_iff.mpr
      ⟨hp'_dist.isPredictor, isIncrementable_of_isRecursiveRealFn hp'_dist.isPredictor hp'_rec⟩
  rw [isMLRandomRel_iff_isOptimalFor hp' z]
  constructor
  · intro hopt
    obtain ⟨c₁, hc₁⟩ := hp_opt p' hp'_inc
    obtain ⟨c₂, hc₂⟩ := (isOptimalFor_iff.mp hopt).2 p (isOptimalUniversalPredictor_iff.mp hp).1
    refine ⟨max c₁ c₂, fun n ↦ ?_⟩
    have hpos : 0 < p (Computability.prefixWord z n) := hp.pos _
    have hpos' : 0 < p' (Computability.prefixWord z n) := by
      by_contra hle
      have hle' : p' (Computability.prefixWord z n) ≤ 0 := not_lt.mp hle
      have h2 := hc₂ n
      rw [wordRedundancyEReal_eq_coe_of_pos hpos, wordRedundancyEReal_def (p := p'),
        ite_eq_left_iff.mpr fun h ↦ absurd hle' h, EReal.bot_add] at h2
      exact absurd h2 (by simp)
    have h1 := hc₁ (Computability.prefixWord z n)
    have h2 := hc₂ n
    rw [wordRedundancyEReal_eq_coe_of_pos hpos, wordRedundancyEReal_eq_coe_of_pos hpos'] at h1 h2 ⊢
    simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1 h2 ⊢
    exact ⟨by linarith [le_max_left c₁ c₂], by linarith [le_max_right c₁ c₂]⟩
  · rintro ⟨C, hC⟩
    refine isOptimalFor_iff.mpr ⟨hp'_inc, fun q hq ↦ ?_⟩
    obtain ⟨c, hc⟩ := hp_opt q hq
    refine ⟨C + c, fun n ↦ ?_⟩
    have hpos : 0 < p (Computability.prefixWord z n) := hp.pos _
    have hpos' : 0 < p' (Computability.prefixWord z n) := by
      by_contra hle
      have hle' : p' (Computability.prefixWord z n) ≤ 0 := not_lt.mp hle
      have hn := (hC n).2
      rw [wordRedundancyEReal_eq_coe_of_pos hpos, wordRedundancyEReal_def (p := p'),
        ite_eq_left_iff.mpr fun h ↦ absurd hle' h, EReal.bot_add] at hn
      exact absurd hn (by simp)
    have h1 := hc (Computability.prefixWord z n)
    have h2 := (hC n).2
    by_cases hq0 : q (Computability.prefixWord z n) ≤ 0
    · rw [wordRedundancyEReal_def (p := q), ite_eq_left_iff.mpr fun h ↦ absurd hq0 h]
      exact bot_le
    · push Not at hq0
      rw [wordRedundancyEReal_eq_coe_of_pos hq0, wordRedundancyEReal_eq_coe_of_pos hpos] at h1
      rw [wordRedundancyEReal_eq_coe_of_pos hpos, wordRedundancyEReal_eq_coe_of_pos hpos'] at h2
      rw [wordRedundancyEReal_eq_coe_of_pos hq0, wordRedundancyEReal_eq_coe_of_pos hpos']
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2 ⊢
      linarith

/-- **Corollary of Theorem 8** (Levin, real `|·|` form; `main.tex:1129-1142`): For any optimal
universal predictor `p` and recursive sequential distribution `p'`, `z` is Martin-Löf random
relative to `p'` iff `p` and `p'` are strictly positive along `z` and
`|(n + log₂ p(z(n))) - (n + log₂ p'(z(n)))|` is bounded in `n`. -/
theorem isMLRandomRel_iff_real_abs_redundancy_sub_bounded
    {p p' : List Bool → ℝ} (hp : IsOptimalUniversalPredictor p)
    (hp' : IsRecursiveSeqDist p') (z : ℕ → Bool) :
    IsMLRandomRel p' z ↔
      ∃ C : ℝ, ∀ n : ℕ,
        0 < p (Computability.prefixWord z n) ∧
        0 < p' (Computability.prefixWord z n) ∧
        |((n : ℝ) + Real.logb 2 (p (Computability.prefixWord z n))) -
          ((n : ℝ) + Real.logb 2 (p' (Computability.prefixWord z n)))| ≤ C := by
  rw [isMLRandomRel_iff_abs_redundancy_sub_bounded hp hp' z]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n ↦ ?_⟩
    have hpos : 0 < p (Computability.prefixWord z n) := hp.pos _
    have hpos' : 0 < p' (Computability.prefixWord z n) := by
      by_contra hle
      have hle' : p' (Computability.prefixWord z n) ≤ 0 := not_lt.mp hle
      have hn := (hC n).2
      rw [wordRedundancyEReal_eq_coe_of_pos hpos, wordRedundancyEReal_def (p := p'),
        ite_eq_left_iff.mpr fun h ↦ absurd hle' h, EReal.bot_add] at hn
      exact absurd hn (by simp)
    obtain ⟨h1, h2⟩ := hC n
    rw [wordRedundancyEReal_eq_coe_of_pos hpos, wordRedundancyEReal_eq_coe_of_pos hpos',
      Computability.length_prefixWord] at h1 h2
    simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
    exact ⟨hpos, hpos', abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n ↦ ?_⟩
    obtain ⟨hpos, hpos', habs⟩ := hC n
    obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp habs
    rw [wordRedundancyEReal_eq_coe_of_pos hpos, wordRedundancyEReal_eq_coe_of_pos hpos',
      Computability.length_prefixWord]
    simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact ⟨by linarith, by linarith⟩

/-- **Corollary of Theorem 8** (absolute redundancy characterization of Martin-Löf randomness,
`EReal` form; `main.tex:1132-1134`): For any optimal universal predictor `p`, an infinite binary
sequence `z` is Martin-Löf random iff its redundancy `rp(z(n))` relative to `p` is absolutely
bounded in `n`. -/
theorem isMLRandom_iff_abs_redundancy_bounded
    {p : List Bool → ℝ} (hp : IsOptimalUniversalPredictor p) (z : ℕ → Bool) :
    IsMLRandom z ↔
      ∃ C : ℝ, ∀ n : ℕ,
        -(C : EReal) ≤ wordRedundancyEReal p (Computability.prefixWord z n) ∧
          wordRedundancyEReal p (Computability.prefixWord z n) ≤ (C : EReal) := by
  rw [isMLRandom_iff, isMLRandomRel_iff_abs_redundancy_sub_bounded hp recSeqDist_uniform z]
  simp [wordRedundancyEReal_uniform]

/-- **Corollary of Theorem 8** (absolute redundancy characterization of Martin-Löf randomness,
real `|·|` form; `main.tex:1132-1134`): For any optimal universal predictor `p`, an infinite binary
sequence `z` is Martin-Löf random iff `0 < p(z(n))` and `|n + log₂ p(z(n))|` is bounded in `n`.
-/
theorem isMLRandom_iff_real_abs_redundancy_bounded
    {p : List Bool → ℝ} (hp : IsOptimalUniversalPredictor p) (z : ℕ → Bool) :
    IsMLRandom z ↔
      ∃ C : ℝ, ∀ n : ℕ,
        0 < p (Computability.prefixWord z n) ∧
          |(n : ℝ) + Real.logb 2 (p (Computability.prefixWord z n))| ≤ C := by
  rw [isMLRandom_iff, isMLRandomRel_iff_real_abs_redundancy_sub_bounded hp recSeqDist_uniform z]
  have hunif : ∀ n : ℕ, 0 < uniformDistribution (Computability.prefixWord z n) ∧
      (n : ℝ) + Real.logb 2 (uniformDistribution (Computability.prefixWord z n)) = 0 := by
    intro n
    have hpos : 0 < uniformDistribution (Computability.prefixWord z n) := by simp
    have heq := wordRedundancyEReal_uniform (Computability.prefixWord z n)
    rw [wordRedundancyEReal_eq_coe_of_pos hpos, Computability.length_prefixWord] at heq
    exact ⟨hpos, EReal.coe_eq_zero.mp heq⟩
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n ↦ ?_⟩
    obtain ⟨hpos, _, habs⟩ := hC n
    rw [(hunif n).2, sub_zero] at habs
    exact ⟨hpos, habs⟩
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n ↦ ?_⟩
    obtain ⟨hpos, habs⟩ := hC n
    refine ⟨hpos, (hunif n).1, ?_⟩
    rwa [(hunif n).2, sub_zero]

/-- **Theorem 9** (alternate redundancy phrasing; `main.tex:1185-1186`): If `p` is an optimal
universal predictor, then `z : ℕ → Bool` is computable iff there exists `c : ℕ` such that
`n - c ≤ rp(z(n))` for all `n : ℕ`. -/
theorem computable_iff_exists_redundancy_ge_sub_of_optimalUniversalPredictor
    {p : List Bool → ℝ} (hp : IsOptimalUniversalPredictor p) (z : ℕ → Bool) :
    Computable z ↔
      ∃ c : ℕ, ∀ n : ℕ,
        ((n : ℝ) - (c : ℝ) : EReal) ≤ wordRedundancyEReal p (Computability.prefixWord z n) := by
  rw [computable_iff_exists_two_inv_pow_le_of_optimalUniversalPredictor hp z]
  refine exists_congr fun c ↦ forall_congr' fun n ↦ ?_
  have hpos : 0 < p (Computability.prefixWord z n) := hp.pos _
  rw [wordRedundancyEReal_eq_coe_of_pos hpos, Computability.length_prefixWord, ← EReal.coe_sub,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hlog : -(c : ℝ) ≤ Real.logb 2 (p (Computability.prefixWord z n)) ↔
      (2 : ℝ)⁻¹ ^ c ≤ p (Computability.prefixWord z n) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hpos, Real.rpow_neg zero_le_two,
      Real.rpow_natCast, inv_pow]
  rw [sub_eq_add_neg, add_le_add_iff_left]
  exact hlog.symm

/-! ### Canonical Algorithmic-Randomness Equivalences -/

open Filter Topology
open scoped ENNReal

private lemma rePred_exists_pair {α β : Type*} [Primcodable α] [Primcodable β] {R : α × β → Prop}
    (hR : ComputablePred R) : REPred (fun a : α ↦ ∃ b : β, R (a, b)) := by
  classical
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp hR
  let g : α × ℕ → Bool := fun an ↦
    Option.casesOn (Encodable.decode (α := β) an.2) false (fun b ↦ f (an.1, b))
  have hg : Computable g := Computable.option_casesOn (Computable.decode.comp Computable.snd)
    (Computable.const false)
    (hf.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  refine (Partrec.rfind hg.partrec.to₂).dom_re.of_eq fun a ↦ ?_
  let p : ℕ →. Bool := fun n ↦ pure (g (a, n))
  change (Nat.rfind p).Dom ↔ _
  rw [Nat.rfind_dom]
  refine ⟨fun ⟨n, hn, _⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · dsimp [p, g] at hn
    cases hdec : Encodable.decode (α := β) n with
    | none => simp only [hdec, Part.mem_some_iff] at hn; cases hn
    | some b =>
      simp only [hdec, Part.mem_some_iff] at hn
      exact ⟨b, (congr_fun hfeq (a, b)).mpr hn.symm⟩
  · have hex : ∃ n, true ∈ p n :=
      ⟨Encodable.encode b, by simp [p, g, Encodable.encodek, (congr_fun hfeq (a, b)).mp hb]⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun {m} _ ↦ by simp [p]⟩

private lemma tsum_two_inv_pow_add_one (m : ℕ) :
    (∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + 1 + j)) = (2 : ℝ≥0∞)⁻¹ ^ m := by
  have h1 : (fun j : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (m + 1 + j)) =
      fun j : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ m * (2 : ℝ≥0∞)⁻¹ ^ (j + 1) := by
    ext j; rw [show m + 1 + j = m + (j + 1) by omega, pow_add]
  have hgeo : (2 : ℝ≥0∞)⁻¹ * (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = 1 := by
    rw [show (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ by
      rw [← ENNReal.add_halves 1]; simp]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, hgeo, mul_one]

/-- Equivalence between sequential-test Martin-Löf randomness (`IsMLRandom z`) and Cantor-space
Martin-Löf randomness (`Computability.IsMartinLofRandom z`). -/
theorem isMLRandom_iff_computability_isMartinLofRandom (z : ℕ → Bool) :
    IsMLRandom z ↔ Computability.IsMartinLofRandom z := by
  classical
  rw [← Decidable.not_iff_not, Computability.not_isMartinLofRandom_iff, isMLRandom_iff,
    isMLRandomRel_iff]
  push Not
  constructor
  · rintro ⟨V, hV, htend⟩
    obtain ⟨hV_re, _, hV_meas, hV_up⟩ := isMLSeqTestFor_iff.mp hV
    let U : ℕ → Set (ℕ → Bool) := fun m ↦ ⋃ (x : List Bool) (_ : (x, m) ∈ V), PiNat.wordCylinder x
    refine ⟨U, Computability.isMartinLofTest_iff.mpr
      ⟨Computability.isUniformCEOpenSeq_iff.mpr ⟨fun mx : ℕ × List Bool ↦ (mx.2, mx.1) ∈ V,
        hV_re.comp (Primrec.snd.pair Primrec.fst).to_comp, fun _ ↦ rfl⟩, fun m ↦ ?_⟩,
      Set.mem_iInter.mpr fun m ↦ ?_⟩
    · let S : ℕ → Set (ℕ → Bool) := fun n ↦
        ⋃ x ∈ (Computability.stringsOfLength n).filter (fun x ↦ (x, m) ∈ V), PiNat.wordCylinder x
      have hU_eq : U m = ⋃ n : ℕ, S n := by
        ext X
        simp only [U, S, Set.mem_iUnion, exists_prop, Finset.mem_filter,
          Computability.mem_stringsOfLength]
        refine ⟨fun ⟨x, hxm, hXx⟩ ↦ ⟨x.length, x, ⟨rfl, hxm⟩, hXx⟩,
          fun ⟨_, x, ⟨_, hxm⟩, hXx⟩ ↦ ⟨x, hxm, hXx⟩⟩
      have hS_mono : Monotone S := by
        intro n₁ n₂ hn X hX
        simp only [S, Set.mem_iUnion, exists_prop, Finset.mem_filter,
          Computability.mem_stringsOfLength] at hX ⊢
        obtain ⟨x, ⟨rfl, hxm⟩, hXx⟩ := hX
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        refine ⟨Computability.prefixWord X (x.length + d),
          ⟨Computability.length_prefixWord X _, ?_⟩,
          Computability.prefixWord_self_mem_wordCylinder X _⟩
        obtain ⟨t, ht⟩ := (Computability.mem_wordCylinder_iff_isPrefix
          (Nat.le_add_right x.length d)).mp hXx
        exact ht ▸ hV_up x t m hxm
      have hS_meas : ∀ n : ℕ, Computability.fairCoinMeasure (S n) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
        intro n
        let F := (Computability.stringsOfLength n).filter (fun x ↦ (x, m) ∈ V)
        have hdisj : (F : Set (List Bool)).PairwiseDisjoint PiNat.wordCylinder := by
          intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_filter, Computability.mem_stringsOfLength] at hx hy
          exact PiNat.disjoint_wordCylinder_iff.mpr fun h ↦ h.elim
            (fun h1 ↦ hxy (h1.eq_of_length (hx.1.trans hy.1.symm)))
            (fun h2 ↦ hxy.symm (h2.eq_of_length (hy.1.trans hx.1.symm)))
        rw [MeasureTheory.measure_biUnion_finset hdisj fun x _ ↦ PiNat.measurableSet_wordCylinder x]
        have hsum_eq : (∑ x ∈ F, Computability.fairCoinMeasure (PiNat.wordCylinder x)) =
            ENNReal.ofReal (∑' y : {x : List Bool // x.length = n ∧ (x, m) ∈ V},
              uniformDistribution y.1) := by
          have hfin : Fintype {x : List Bool // x.length = n ∧ (x, m) ∈ V} :=
            Fintype.subtype F (by simp [F, Computability.mem_stringsOfLength])
          rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by simp)]
          refine Finset.sum_bij (fun x hx ↦ ⟨x, by
              simpa [F, Computability.mem_stringsOfLength] using hx⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
            (fun y _ ↦ ⟨y.1, by simp [F, Computability.mem_stringsOfLength, y.2.1, y.2.2],
              Subtype.ext rfl⟩)
            fun x _ ↦ by
              rw [Computability.fairCoinMeasure_wordCylinder, uniformDistribution_apply,
                ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
              norm_num
        rw [hsum_eq]
        exact (ENNReal.ofReal_le_ofReal (hV_meas m n)).trans_eq (by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
          norm_num)
      rw [hU_eq]
      exact le_of_tendsto (MeasureTheory.tendsto_measure_iUnion_atTop hS_mono)
        (eventually_atTop.mpr ⟨0, fun n _ ↦ hS_meas n⟩)
    · obtain ⟨n, hn⟩ := tendsto_atTop_atTop.mp htend (max m 1)
      have hpos : 0 < uniformDistribution (Computability.prefixWord z n) := by simp
      have hmem1 := mem_of_le_criticalLevel isSeqDistribution_uniformDistribution.isPredictor
        hV hpos (le_max_right m 1) (hn n le_rfl)
      have hmem : (Computability.prefixWord z n, m) ∈ V := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left m 1)
        rw [hd] at hmem1
        clear hn hd
        induction d with
        | zero => simpa using hmem1
        | succ d ih =>
          rw [← Nat.add_assoc] at hmem1
          exact ih ((isMLSeqTestFor_iff.mp hV).2.1 _ _ hmem1)
      exact Set.mem_iUnion₂.mpr
        ⟨Computability.prefixWord z n, hmem, Computability.prefixWord_self_mem_wordCylinder z n⟩
  · rintro ⟨U, hU, hz⟩
    obtain ⟨R, hR, hUEq⟩ := Computability.isUniformCEOpenSeq_iff.mp hU.isUniformCEOpenSeq
    let V : Set (List Bool × ℕ) := {xm | ∃ k ≥ xm.2 + 1, ∃ y, y <+: xm.1 ∧ R (k, y)}
    refine ⟨V, isMLSeqTestFor_iff.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hR
      have hdom : ∀ k y, R (k, y) ↔ (c.eval (Encodable.encode (k, y))).Dom := by
        intro k y
        have ha := congr_fun hc (Encodable.encode (k, y))
        simp only [Encodable.encodek] at ha
        rw [ha, Part.dom_iff_mem]
        simp
      let P : (List Bool × ℕ) × (ℕ × ℕ × ℕ) → Prop := fun p ↦
        (c.evaln p.2.1 (Encodable.encode
          (p.1.2 + 1 + p.2.2.1, p.1.1.take p.2.2.2))).isSome = true
      have hP : ComputablePred P := by
        have hp1 : Computable fun p : (List Bool × ℕ) × (ℕ × ℕ × ℕ) ↦ p.2.1 :=
          Computable.fst.comp Computable.snd
        have hp2 : Computable fun p : (List Bool × ℕ) × (ℕ × ℕ × ℕ) ↦
            Encodable.encode (p.1.2 + 1 + p.2.2.1, p.1.1.take p.2.2.2) :=
          Primrec.encode.to_comp.comp <|
            (Primrec.nat_add.to_comp.comp
              (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst)
                (Computable.const 1))
              (Computable.fst.comp (Computable.snd.comp Computable.snd))).pair
            (Primrec.list_take.to_comp.comp
              (Computable.snd.comp (Computable.snd.comp Computable.snd))
              (Computable.fst.comp Computable.fst))
        have heval : Computable fun p : (List Bool × ℕ) × (ℕ × ℕ × ℕ) ↦
            (c.evaln p.2.1 (Encodable.encode
              (p.1.2 + 1 + p.2.2.1, p.1.1.take p.2.2.2))).isSome :=
          Primrec.option_isSome.to_comp.comp <|
            Nat.Partrec.Code.primrec_evaln.to_comp.comp ((hp1.pair (Computable.const c)).pair hp2)
        exact Computable.computablePred <|
          (Primrec.eq.decide.to_comp.comp heval (Computable.const true)).of_eq fun p ↦ by
            simp [P]
      refine (rePred_exists_pair hP).of_eq fun xm ↦ ?_
      simp only [V, P]
      constructor
      · rintro ⟨⟨s, d, j⟩, hs⟩
        rw [Option.isSome_iff_exists] at hs
        obtain ⟨v, hv⟩ := hs
        exact ⟨xm.2 + 1 + d, Nat.le_add_right _ _, xm.1.take j, List.take_prefix j xm.1,
          (hdom _ _).mpr (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩)⟩
      · rintro ⟨k, hk, y, hyx, hRky⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        have hdom' := (hdom (xm.2 + 1 + d) y).mp hRky
        obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.get_mem hdom')
        refine ⟨(s, d, y.length), ?_⟩
        rw [← List.prefix_iff_eq_take.mp hyx]
        exact Option.isSome_iff_exists.mpr ⟨_, hs⟩
    · rintro x m ⟨k, hk, y, hyx, hRky⟩
      exact ⟨k, by omega, y, hyx, hRky⟩
    · intro m n
      let F := (Computability.stringsOfLength n).filter (fun x ↦ (x, m) ∈ V)
      have hdisj : (F : Set (List Bool)).PairwiseDisjoint PiNat.wordCylinder := by
        intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_filter, Computability.mem_stringsOfLength] at hx hy
        exact PiNat.disjoint_wordCylinder_iff.mpr fun h ↦ h.elim
          (fun h1 ↦ hxy (h1.eq_of_length (hx.1.trans hy.1.symm)))
          (fun h2 ↦ hxy.symm (h2.eq_of_length (hy.1.trans hx.1.symm)))
      have hfin : Fintype {x : List Bool // x.length = n ∧ (x, m) ∈ V} :=
        Fintype.subtype F (by simp [F, Computability.mem_stringsOfLength])
      have hsum_eq : ENNReal.ofReal (∑' y : {x : List Bool // x.length = n ∧ (x, m) ∈ V},
          uniformDistribution y.1) =
          Computability.fairCoinMeasure (⋃ x ∈ F, PiNat.wordCylinder x) := by
        rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by simp),
          MeasureTheory.measure_biUnion_finset hdisj fun x _ ↦ PiNat.measurableSet_wordCylinder x]
        refine Finset.sum_bij (fun y _ ↦ y.1)
          (fun y _ ↦ by simp [F, Computability.mem_stringsOfLength, y.2.1, y.2.2])
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ⟨⟨x, by simpa [F, Computability.mem_stringsOfLength] using hx⟩,
            Finset.mem_univ _, rfl⟩)
          fun y _ ↦ by
            rw [Computability.fairCoinMeasure_wordCylinder, uniformDistribution_apply,
              ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
            norm_num
      have hsub : (⋃ x ∈ F, PiNat.wordCylinder x) ⊆ ⋃ j : ℕ, U (m + 1 + j) := by
        intro X hX
        simp only [F, Finset.mem_filter, Computability.mem_stringsOfLength, Set.mem_iUnion,
          exists_prop] at hX ⊢
        obtain ⟨x, ⟨_, k, hk, y, hyx, hRky⟩, hXx⟩ := hX
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
        refine ⟨j, ?_⟩
        rw [hUEq (m + 1 + j)]
        exact Set.mem_iUnion₂.mpr ⟨y, hRky, hyx.wordCylinder_subset hXx⟩
      have hmeas_le : Computability.fairCoinMeasure (⋃ x ∈ F, PiNat.wordCylinder x) ≤
          (2 : ℝ≥0∞)⁻¹ ^ m := by
        calc Computability.fairCoinMeasure (⋃ x ∈ F, PiNat.wordCylinder x)
            ≤ Computability.fairCoinMeasure (⋃ j : ℕ, U (m + 1 + j)) :=
              MeasureTheory.measure_mono hsub
          _ ≤ ∑' j : ℕ, Computability.fairCoinMeasure (U (m + 1 + j)) :=
              MeasureTheory.measure_iUnion_le _
          _ ≤ ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + 1 + j) :=
              tsum_le_tsum fun j ↦ hU.measure_le (m + 1 + j)
          _ = (2 : ℝ≥0∞)⁻¹ ^ m := tsum_two_inv_pow_add_one m
      have hreal_eq : (∑' y : {x : List Bool // x.length = n ∧ (x, m) ∈ V},
          uniformDistribution y.1) =
          (Computability.fairCoinMeasure (⋃ x ∈ F, PiNat.wordCylinder x)).toReal := by
        rw [← hsum_eq, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by simp)]
      rw [hreal_eq]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      refine hmeas_le.trans_eq ?_
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
      norm_num
    · rintro x w m ⟨k, hk, y, hyx, hRky⟩
      exact ⟨k, hk, y, hyx.trans (List.prefix_append x w), hRky⟩
    · refine tendsto_atTop_atTop.mpr fun B ↦ ?_
      have hzB := Set.mem_iInter.mp hz (B + 1)
      rw [hUEq (B + 1)] at hzB
      obtain ⟨y, hRy, hzy⟩ := Set.mem_iUnion₂.mp hzB
      refine ⟨y.length, fun n hn ↦ ?_⟩
      have hmemV : (Computability.prefixWord z n, B) ∈ V :=
        ⟨B + 1, le_rfl, y, (Computability.mem_wordCylinder_iff_isPrefix hn).mp hzy, hRy⟩
      have hbdd : BddAbove {m : ℕ | (Computability.prefixWord z n, m) ∈ V} := by
        refine ⟨n, fun m hm ↦ ?_⟩
        by_contra hlt
        push Not at hlt
        obtain ⟨k, hk, y', hy'x, hRky'⟩ := hm
        have hsub : PiNat.wordCylinder (Computability.prefixWord z n) ⊆ U k := by
          rw [hUEq k]
          exact fun _ hX ↦ Set.mem_iUnion₂.mpr ⟨y', hRky', hy'x.wordCylinder_subset hX⟩
        have h1 : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ k := by
          have h1' : (2 : ℝ≥0∞)⁻¹ ^ n ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
            calc (2 : ℝ≥0∞)⁻¹ ^ n
                = Computability.fairCoinMeasure
                    (PiNat.wordCylinder (Computability.prefixWord z n)) := by
                  rw [Computability.fairCoinMeasure_wordCylinder, Computability.length_prefixWord]
              _ ≤ Computability.fairCoinMeasure (U k) := MeasureTheory.measure_mono hsub
              _ ≤ (2 : ℝ≥0∞)⁻¹ ^ k := hU.measure_le k
          have h1'' := ENNReal.toReal_mono (ENNReal.pow_ne_top (by norm_num)) h1'
          simpa [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] using h1''
        have h2 : (2 : ℝ)⁻¹ ^ k < (2 : ℝ)⁻¹ ^ n :=
          pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)
        exact absurd h1 (not_le.mpr h2)
      rw [criticalLevel_def]
      exact le_csSup hbdd hmemV

end Papers.arxiv_2401_13066
