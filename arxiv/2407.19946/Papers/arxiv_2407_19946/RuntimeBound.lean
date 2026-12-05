module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mate Soos, Uddalok Sarkar, Divesh Aggarwal,
   Sourav Chakraborty, Kuldeep S. Meel, Maciej Obremski, "Engineering an Efficient Approximate
   DNF-Counter", arXiv:2407.19946, https://arxiv.org/abs/2407.19946. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19946.PepinAlgorithm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Expected Runtime Analysis of `pepin`

Rigorous expectation bounds for Algorithm 5 (`pepin`, `main.tex:476-480, 528-533`) from
`arXiv:2407.19946` ("Engineering an Efficient Approximate DNF-Counter").

For each cube `i < m` and Loop 2 halving step `k : ℕ`, we prove the geometric thinning inequality
`∫⁻ |X_{j₁ + k}^{(i + 1)}| ≤ 2 * (1 / 2) ^ k * T` by combining:
1. Exact Poisson conditional-thinning identity on the surviving multiset `X_{J_i}^{(i)}`
   (`∫⁻ |X_{J_i + k}^{(i)}| = (1 / 2) ^ k * ∫⁻ |X_{J_i}^{(i)}| ≤ (1 / 2) ^ k * T`);
2. Independence of the fresh cube-`i` Poisson draws from the pre-cube-`i` level `j₁`, yielding
   `∫⁻ |U_{j₁ + k}^{(i)}| ≤ (1 / 2) ^ k * T`.

Summing over `k : ℕ` yields integrability and concrete expectation bounds on Loop 2 iterations
(`≤ 3 * m`) and total elementary operation work (`pepinWork`).

## Main definitions

* `Papers.arxiv_2407_19946.pepinLoop1Iters`, `Papers.arxiv_2407_19946.pepinLoop2Iters`:
  total Loop 1 and Loop 2 halving counts across all cubes (`main.tex:355-365`).
* `Papers.arxiv_2407_19946.pepinWork`: concrete operation count of Algorithm 5
  (`main.tex:528-533`).

## Main results

* `Papers.arxiv_2407_19946.pepinLoop1Iters_le`: deterministic bound `≤ n + k₀` on Loop 1
  iterations (`main.tex:528`).
* `Papers.arxiv_2407_19946.integrable_pepinLoop2Iters`,
  `Papers.arxiv_2407_19946.pepin_expected_loop2Iters_le`: expected total Loop 2 iterations
  bounded by `3 * m`.
* `Papers.arxiv_2407_19946.integrable_pepinWork`,
  `Papers.arxiv_2407_19946.pepin_expected_work_le`: integrability and concrete expected
  operation-count bound `≤ (2 * m * n + (n + k₀) + 4 * m) * T`.
-/

public section

namespace Papers.arxiv_2407_19946

open Cslib.Logic.PL MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal Nat

/-! ### Iteration counts and operation-cost model (`main.tex:528-533`) -/

/-- Number of Loop 1 halving steps executed at cube `i` (`i < F.length`). -/
noncomputable def pepinLoop1ItersAt {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ : ℕ) (i : Fin F.length)
    (ω : PepinSpace n F.length) : ℕ :=
  pepinAfterLoop1 F T k₀ i.1 i.2 ω - pepinLevel F T k₀ i.1 ω

/-- Number of Loop 2 halving steps executed at cube `i` (`i < F.length`). -/
noncomputable def pepinLoop2ItersAt {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ : ℕ) (i : Fin F.length)
    (ω : PepinSpace n F.length) : ℕ :=
  pepinLevel F T k₀ (i.1 + 1) ω - pepinAfterLoop1 F T k₀ i.1 i.2 ω

/-- Total Loop 1 halving iterations across all `m` cubes (`main.tex:355-358`). -/
noncomputable def pepinLoop1Iters {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ : ℕ)
    (ω : PepinSpace n F.length) : ℕ :=
  ∑ i : Fin F.length, pepinLoop1ItersAt F T k₀ i ω

/-- Total Loop 2 halving iterations across all `m` cubes (`main.tex:362-365`). -/
noncomputable def pepinLoop2Iters {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ : ℕ)
    (ω : PepinSpace n F.length) : ℕ :=
  ∑ i : Fin F.length, pepinLoop2ItersAt F T k₀ i ω

/-- Deterministic upper bound on total Loop 1 iterations (`main.tex:528`): at most `n + k₀` across
the entire run whenever `1 < T`. -/
theorem pepinLoop1Iters_le {n : ℕ} (F : DNF (Fin n)) {T : ℝ} (hT1 : 1 < T) (k₀ : ℕ)
    (ω : PepinSpace n F.length) :
    pepinLoop1Iters F T k₀ ω ≤ n + k₀ := by
  have hstep : ∀ i : Fin F.length,
      pepinLoop1ItersAt F T k₀ i ω ≤
        min (pepinLevel F T k₀ (i.1 + 1) ω) (n + k₀) - min (pepinLevel F T k₀ i.1 ω) (n + k₀) := by
    intro i
    unfold pepinLoop1ItersAt
    rw [pepinAfterLoop1_eq_loop1Level]
    have hpow : 2 ^ (n - F[i.1].width) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have hle1 : loop1Level T k₀ (2 ^ (n - F[i.1].width)) (pepinLevel F T k₀ i.1 ω) ≤
        max (pepinLevel F T k₀ i.1 ω) (n + k₀) :=
      loop1Level_le_max_add hT1 hpow
    have hle2 : loop1Level T k₀ (2 ^ (n - F[i.1].width)) (pepinLevel F T k₀ i.1 ω) ≤
        pepinLevel F T k₀ (i.1 + 1) ω := by
      rw [pepinLevel_succ_of_lt F T k₀ i.2, pepinAfterLoop1_eq_loop1Level]
      exact le_loop2Level _ _ _ _ _
    have hge := le_loop1Level T k₀ (2 ^ (n - F[i.1].width)) (pepinLevel F T k₀ i.1 ω)
    omega
  let g : ℕ → ℕ := fun i ↦ min (pepinLevel F T k₀ i ω) (n + k₀)
  calc pepinLoop1Iters F T k₀ ω
      ≤ ∑ i : Fin F.length, (g (i.1 + 1) - g i.1) := Finset.sum_le_sum fun i _ ↦ hstep i
    _ = ∑ i ∈ Finset.range F.length, (g (i + 1) - g i) :=
        Fin.sum_univ_eq_sum_range (fun i ↦ g (i + 1) - g i) F.length
    _ = g F.length - g 0 := by
        have hmono : ∀ a b, a ≤ b → g a ≤ g b := by
          intro a b hab
          have hlev : pepinLevel F T k₀ a ω ≤ pepinLevel F T k₀ b ω := by
            induction hab with
            | refl => exact le_rfl
            | step _ ih => exact le_trans ih (pepinLevel_step_le F T k₀ _ ω)
          exact min_le_min_right _ hlev
        clear hstep
        induction F.length with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have h0 : g 0 ≤ g m := hmono 0 m (Nat.zero_le m)
          have hm : g m ≤ g (m + 1) := hmono m (m + 1) (Nat.le_succ m)
          omega
    _ ≤ n + k₀ := by
        dsimp only [g]
        rw [pepinLevel_zero]
        exact Nat.le_trans (Nat.sub_le _ _) (min_le_right _ _)

/-- Concrete operation cost of Algorithm 5 (`main.tex:528-533`) summing:
1. Membership checks across all cubes (`|X_{J_i}| * n`);
2. Loop 1 thinning work (`pepinLoop1Iters * T`);
3. Loop 2 element-thinning work across iterations (`∑ k < loop2Iters_i, |X_{j₁ + k}^{(i+1)}|`);
4. Sample-generation work (`|X_{J_{i+1}}| * n`, bounded by `T * n` per cube). -/
noncomputable def pepinWork {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ : ℕ)
    (ω : PepinSpace n F.length) : ℝ :=
  (∑ i : Fin F.length, (gridCard F i.1 (pepinLevel F T k₀ i.1 ω) ω : ℝ) * n) +
    (pepinLoop1Iters F T k₀ ω : ℝ) * T +
    (∑ i : Fin F.length,
      ∑ k ∈ Finset.range (pepinLoop2ItersAt F T k₀ i ω),
        (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ)) +
    (∑ i : Fin F.length, (gridCard F (i.1 + 1) (pepinLevel F T k₀ (i.1 + 1) ω) ω : ℝ) * n)

/-- Nonnegativity of `pepinWork` when `0 ≤ T`. -/
theorem pepinWork_nonneg {n : ℕ} (F : DNF (Fin n)) {T : ℝ} (hT : 0 ≤ T) (k₀ : ℕ)
    (ω : PepinSpace n F.length) : 0 ≤ pepinWork F T k₀ ω := by
  unfold pepinWork
  have h1 : 0 ≤ ∑ i : Fin F.length, (gridCard F i.1 (pepinLevel F T k₀ i.1 ω) ω : ℝ) * n :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have h2 : 0 ≤ (pepinLoop1Iters F T k₀ ω : ℝ) * T := by positivity
  have h3 : 0 ≤ ∑ i : Fin F.length,
      ∑ k ∈ Finset.range (pepinLoop2ItersAt F T k₀ i ω),
        (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have h4 : 0 ≤ ∑ i : Fin F.length,
      (gridCard F (i.1 + 1) (pepinLevel F T k₀ (i.1 + 1) ω) ω : ℝ) * n :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

private lemma measurable_pepinLoop2ItersAt {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ : ℕ)
    (i : Fin F.length) : Measurable (pepinLoop2ItersAt F T k₀ i) :=
  (measurable_pepinLevel F T k₀ (i.1 + 1)).sub (measurable_pepinAfterLoop1 F T k₀ i.1 i.2)

private lemma measurable_pepinLoop1Iters {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ : ℕ) :
    Measurable (pepinLoop1Iters F T k₀) := by
  unfold pepinLoop1Iters pepinLoop1ItersAt
  exact Finset.measurable_sum _ fun i _ ↦
    (measurable_pepinAfterLoop1 F T k₀ i.1 i.2).sub (measurable_pepinLevel F T k₀ i.1)

private lemma measurable_pepinLoop2Iters {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ : ℕ) :
    Measurable (pepinLoop2Iters F T k₀) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_pepinLoop2ItersAt F T k₀ i

private lemma measurable_loop2SumAt {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ : ℕ)
    (i : Fin F.length) :
    Measurable (fun ω ↦
      ∑ k ∈ Finset.range (pepinLoop2ItersAt F T k₀ i ω),
        (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ)) := by
  intro s hs
  have hpre : (fun ω ↦ ∑ k ∈ Finset.range (pepinLoop2ItersAt F T k₀ i ω),
        (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ)) ⁻¹' s =
      ⋃ L : ℕ, (pepinLoop2ItersAt F T k₀ i ⁻¹' {L}) ∩
        ((fun ω ↦ ∑ k ∈ Finset.range L,
          (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ)) ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨pepinLoop2ItersAt F T k₀ i ω, rfl, h⟩, fun ⟨L, hL, hm⟩ ↦ hL ▸ hm⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun L ↦
    ((measurable_pepinLoop2ItersAt F T k₀ i) (MeasurableSet.singleton L)).inter ?_
  exact (Finset.measurable_sum _ fun k _ ↦
    measurable_from_top.comp (measurable_gridCard_afterLoop1_add F T k₀ i k)) hs

private lemma measurable_pepinWork {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ : ℕ) :
    Measurable (pepinWork F T k₀) := by
  have hgc_lev : ∀ i : ℕ,
      Measurable (fun ω ↦ (gridCard F i (pepinLevel F T k₀ i ω) ω : ℝ)) := by
    intro i
    refine measurable_from_top.comp (measurable_to_countable' fun m ↦ ?_)
    have hpre : (fun ω ↦ gridCard F i (pepinLevel F T k₀ i ω) ω) ⁻¹' {m} =
        ⋃ j₀ : ℕ, (pepinLevel F T k₀ i ⁻¹' {j₀}) ∩ (gridCard F i j₀ ⁻¹' {m}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨pepinLevel F T k₀ i ω, rfl, h⟩, fun ⟨j₀, hj₀, hm⟩ ↦ hj₀ ▸ hm⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun j₀ ↦
      ((measurable_pepinLevel F T k₀ i) (MeasurableSet.singleton j₀)).inter
        ((measurable_gridCard F i j₀) (MeasurableSet.singleton m))
  unfold pepinWork
  exact (((Finset.measurable_sum _ fun i _ ↦ (hgc_lev i.1).mul_const _).add
    ((measurable_from_top.comp (measurable_pepinLoop1Iters F T k₀)).mul_const _)).add
    (Finset.measurable_sum _ fun i _ ↦ measurable_loop2SumAt F T k₀ i)).add
    (Finset.measurable_sum _ fun i _ ↦ (hgc_lev (i.1 + 1)).mul_const _)

/-! ### Elementary Poisson `lintegral` and splitting-expectation identities -/

private lemma lintegral_natCast_poissonMeasure (r : ℝ≥0) :
    ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂poissonMeasure r = (r : ℝ≥0∞) := by
  have hsum : HasSum (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ) * (k : ℝ))
      (r : ℝ) := by
    simpa only [Nat.descFactorial_one, pow_one] using
      TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 1
  have h := TauCeti.Probability.lintegral_ofReal_poissonMeasure
    (f := fun k : ℕ ↦ (k : ℝ)) (fun k ↦ Nat.cast_nonneg k) r hsum
  simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal] using h

private lemma natCast_succ_mul_poissonMeasure_succ (r : ℝ≥0) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ≥0∞) * poissonMeasure r {j + 1} =
      (r : ℝ≥0∞) * poissonMeasure r {j} := by
  rw [poissonMeasure_singleton, poissonMeasure_singleton,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (NNReal.coe_nonneg r)]
  congr 1
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  have hne1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hne2 : (j ! : ℝ) ≠ 0 := by positivity
  field_simp

private lemma measure_add_eq_sum_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℕ} {r₁ r₂ : ℝ≥0}
    (hA_m : Measurable A) (hB_m : Measurable B)
    (hAB : IndepFun A B P)
    (hA : HasLaw A (poissonMeasure r₁) P) (hB : HasLaw B (poissonMeasure r₂) P) (m : ℕ) :
    P {ω | A ω + B ω = m} =
      ∑ b ∈ Finset.range (m + 1), poissonMeasure r₁ {m - b} * poissonMeasure r₂ {b} := by
  have hunion : {ω | A ω + B ω = m} =
      ⋃ b ∈ Finset.range (m + 1), (A ⁻¹' {m - b}) ∩ (B ⁻¹' {b}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨B ω, by omega, by omega, rfl⟩
    · rintro ⟨b, hb, h1, h2⟩; omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (m + 1)) : Set ℕ)
      (fun b ↦ (A ⁻¹' {m - b}) ∩ (B ⁻¹' {b})) := by
    intro b₁ _ b₂ _ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
    exact (show B ω = b₁ from h1.2).symm.trans h2.2
  rw [hunion, measure_biUnion_finset hdisj
    (fun b _ ↦ (hA_m (MeasurableSet.singleton _)).inter (hB_m (MeasurableSet.singleton _)))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hAB.measure_inter_preimage_eq_mul _ _ (MeasurableSet.singleton _) (MeasurableSet.singleton _),
    ← Measure.map_apply hA_m (MeasurableSet.singleton _), hA.map_eq,
    ← Measure.map_apply hB_m (MeasurableSet.singleton _), hB.map_eq]

private lemma poisson_split_setLIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℕ} {r₁ r₂ : ℝ≥0}
    (hA_m : Measurable A) (hB_m : Measurable B)
    (hAB : IndepFun A B P)
    (hA : HasLaw A (poissonMeasure r₁) P) (hB : HasLaw B (poissonMeasure r₂) P)
    (hr : r₁ + r₂ ≠ 0) (m : ℕ) :
    ∫⁻ ω in {ω | A ω + B ω = m}, (B ω : ℝ≥0∞) ∂P =
      ((r₂ : ℝ≥0∞) / ((r₁ + r₂ : ℝ≥0) : ℝ≥0∞)) *
        ((m : ℝ≥0∞) * P {ω | A ω + B ω = m}) := by
  have hsumLaw : HasLaw (fun ω ↦ A ω + B ω) (poissonMeasure (r₁ + r₂)) P :=
    hAB.hasLaw_add_poissonMeasure hA hB
  have hAB_m : Measurable (fun ω ↦ A ω + B ω) := hA_m.add hB_m
  have hPsum : ∀ k : ℕ, P {ω | A ω + B ω = k} = poissonMeasure (r₁ + r₂) {k} := fun k ↦ by
    have hpre : {ω | A ω + B ω = k} = (fun ω ↦ A ω + B ω) ⁻¹' {k} := rfl
    rw [hpre, ← Measure.map_apply hAB_m (MeasurableSet.singleton k)]
    exact congrArg (fun μ ↦ μ {k}) hsumLaw.map_eq
  have hunion : {ω | A ω + B ω = m} =
      ⋃ b ∈ Finset.range (m + 1), (A ⁻¹' {m - b}) ∩ (B ⁻¹' {b}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨B ω, by omega, by omega, rfl⟩
    · rintro ⟨b, hb, h1, h2⟩; omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (m + 1)) : Set ℕ)
      (fun b ↦ (A ⁻¹' {m - b}) ∩ (B ⁻¹' {b})) := by
    intro b₁ _ b₂ _ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
    exact (show B ω = b₁ from h1.2).symm.trans h2.2
  rw [hunion, lintegral_biUnion_finset hdisj
    (fun b _ ↦ (hA_m (MeasurableSet.singleton _)).inter (hB_m (MeasurableSet.singleton _)))]
  have hterm : ∀ b ∈ Finset.range (m + 1),
      ∫⁻ ω in (A ⁻¹' {m - b}) ∩ (B ⁻¹' {b}), (B ω : ℝ≥0∞) ∂P =
        (b : ℝ≥0∞) * (poissonMeasure r₁ {m - b} * poissonMeasure r₂ {b}) := by
    intro b _
    have hcongr : Set.EqOn (fun ω ↦ (B ω : ℝ≥0∞)) (fun _ ↦ (b : ℝ≥0∞))
        ((A ⁻¹' {m - b}) ∩ (B ⁻¹' {b})) := fun ω hω ↦ by
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hω
      dsimp only
      rw [hω.2]
    rw [setLIntegral_congr_fun
      ((hA_m (MeasurableSet.singleton _)).inter (hB_m (MeasurableSet.singleton _))) hcongr,
      setLIntegral_const,
      hAB.measure_inter_preimage_eq_mul _ _ (MeasurableSet.singleton _) (MeasurableSet.singleton _),
      ← Measure.map_apply hA_m (MeasurableSet.singleton _), hA.map_eq,
      ← Measure.map_apply hB_m (MeasurableSet.singleton _), hB.map_eq]
  rw [Finset.sum_congr rfl hterm]
  cases m with
  | zero => simp
  | succ m' =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hshift : ∑ j ∈ Finset.range (m' + 1),
        ((j + 1 : ℕ) : ℝ≥0∞) *
          (poissonMeasure r₁ {m' + 1 - (j + 1)} * poissonMeasure r₂ {j + 1}) =
        (r₂ : ℝ≥0∞) * ∑ j ∈ Finset.range (m' + 1),
          poissonMeasure r₁ {m' - j} * poissonMeasure r₂ {j} := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub]
      calc ((j + 1 : ℕ) : ℝ≥0∞) * (poissonMeasure r₁ {m' - j} * poissonMeasure r₂ {j + 1})
          = poissonMeasure r₁ {m' - j} * (((j + 1 : ℕ) : ℝ≥0∞) * poissonMeasure r₂ {j + 1}) := by
            ring
        _ = poissonMeasure r₁ {m' - j} * ((r₂ : ℝ≥0∞) * poissonMeasure r₂ {j}) := by
            rw [natCast_succ_mul_poissonMeasure_succ]
        _ = (r₂ : ℝ≥0∞) * (poissonMeasure r₁ {m' - j} * poissonMeasure r₂ {j}) := by ring
    rw [hshift, ← measure_add_eq_sum_indep hA_m hB_m hAB hA hB m', ← hunion, hPsum m',
      hPsum (m' + 1), natCast_succ_mul_poissonMeasure_succ (r₁ + r₂) m', ← mul_assoc,
      ENNReal.div_mul_cancel (by exact_mod_cast hr) ENNReal.coe_ne_top]

/-! ### Independence helpers -/

private lemma indepFun_prod_left_of_indepFun_prod_right {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α} {X₂ : Ω → β} {Y : Ω → γ}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hY : Measurable Y)
    (h1 : IndepFun X₁ (fun ω ↦ (X₂ ω, Y ω)) P) (h2 : IndepFun X₂ Y P) :
    IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) Y P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX₁.prodMk hX₂).aemeasurable hY.aemeasurable]
  have h12 : IndepFun X₁ X₂ P := h1.comp measurable_id measurable_fst
  have hm12 : P.map (fun ω ↦ (X₁ ω, X₂ ω)) = (P.map X₁).prod (P.map X₂) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable).mp h12
  have hm23 : P.map (fun ω ↦ (X₂ ω, Y ω)) = (P.map X₂).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX₂.aemeasurable hY.aemeasurable).mp h2
  have hm123 : P.map (fun ω ↦ (X₁ ω, (X₂ ω, Y ω))) =
      (P.map X₁).prod ((P.map X₂).prod (P.map Y)) := by
    rw [← hm23]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX₁.aemeasurable
      (hX₂.prodMk hY).aemeasurable).mp h1
  have hassoc :
      ((P.map X₁).prod ((P.map X₂).prod (P.map Y))).map MeasurableEquiv.prodAssoc.symm =
        ((P.map X₁).prod (P.map X₂)).prod (P.map Y) := by
    have : IsProbabilityMeasure (P.map X₁) :=
      (Measure.isProbabilityMeasure_map_iff hX₁.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (P.map X₂) :=
      (Measure.isProbabilityMeasure_map_iff hX₂.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (P.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
    rw [← Measure.prodAssoc_prod (μ := P.map X₁) (ν := P.map X₂) (τ := P.map Y),
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable]
    simp
  rw [hm12, ← hassoc, ← hm123,
    Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (hX₁.prodMk (hX₂.prodMk hY))]
  rfl

private lemma setLIntegral_eq_mul_of_indepFun {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω}
    {X : Ω → α} {Y : Ω → ℝ≥0∞} {s : Set α} (hs : MeasurableSet s)
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P) :
    ∫⁻ ω in X ⁻¹' s, Y ω ∂P = P (X ⁻¹' s) * ∫⁻ ω, Y ω ∂P := by
  have hind_m : Measurable (s.indicator (1 : α → ℝ≥0∞)) := measurable_const.indicator hs
  have hind' : IndepFun (s.indicator (1 : α → ℝ≥0∞) ∘ X) Y P :=
    hind.comp hind_m measurable_id
  have hmul := ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (hind_m.comp hX) hY hind'
  have hlhs : ∫⁻ ω in X ⁻¹' s, Y ω ∂P =
      ∫⁻ ω, ((s.indicator (1 : α → ℝ≥0∞) ∘ X) * Y) ω ∂P := by
    rw [← lintegral_indicator (hX hs)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : X ω ∈ s <;> simp [Set.indicator, hω]
  have h1 : ∫⁻ ω, (s.indicator (1 : α → ℝ≥0∞) ∘ X) ω ∂P = P (X ⁻¹' s) := by
    have heq : (s.indicator (1 : α → ℝ≥0∞) ∘ X) = (X ⁻¹' s).indicator (1 : Ω → ℝ≥0∞) := by
      funext ω
      by_cases hω : X ω ∈ s <;> simp [Set.indicator, hω]
    rw [heq, lintegral_indicator_one (hX hs)]
  rw [hlhs, hmul, h1]

/-! ### Term 2: Fresh cube-`i` Poisson draw bound -/

private lemma lintegral_cubeCard {n : ℕ} (F : DNF (Fin n)) (r : Fin F.length) (j k₀ : ℕ) :
    ∫⁻ ω, (cubeCard F r j ω : ℝ≥0∞) ∂(pepinMeasure n F.length k₀) =
      ((solCube n F[r]).card : ℝ≥0∞) * (((2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ j : ℝ≥0) : ℝ≥0∞) := by
  have hsum : (fun ω ↦ (cubeCard F r j ω : ℝ≥0∞)) =
      fun ω ↦ ∑ s ∈ solCube n F[r], (tailSum j (ω (r, s)) : ℝ≥0∞) := by
    funext ω; rw [cubeCard_eq_sum]; push_cast; rfl
  rw [hsum, lintegral_finsetSum (solCube n F[r])
    (f := fun s (ω : PepinSpace n F.length) ↦ (tailSum j (ω (r, s)) : ℝ≥0∞))
    (fun s _ ↦ measurable_from_top.comp ((measurable_tailSum j).comp (measurable_pi_apply (r, s))))]
  have hterm : ∀ s ∈ solCube n F[r],
      ∫⁻ ω, (tailSum j (ω (r, s)) : ℝ≥0∞) ∂(pepinMeasure n F.length k₀) =
        (((2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ j : ℝ≥0) : ℝ≥0∞) := by
    intro s _
    have hmp := measurePreserving_eval_pepinMeasure n F.length k₀ (r, s)
    have hcomp : ∫⁻ ω, (tailSum j (ω (r, s)) : ℝ≥0∞) ∂(pepinMeasure n F.length k₀) =
        ∫⁻ f, (tailSum j f : ℝ≥0∞) ∂(levelSeqMeasure k₀) := by
      rw [← hmp.map_eq, lintegral_map (f := fun f : ℕ → ℕ ↦ (tailSum j f : ℝ≥0∞))
        (measurable_from_top.comp (measurable_tailSum j)) (measurable_pi_apply (r, s))]
    rw [hcomp, ← lintegral_map (f := fun k : ℕ ↦ (k : ℝ≥0∞)) measurable_from_top
      (measurable_tailSum j), (hasLaw_tailSum k₀ j).map_eq, lintegral_natCast_poissonMeasure]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

private lemma lintegral_cubeCard_afterLoop1_le {n : ℕ} (F : DNF (Fin n))
    (hcons : ∀ c ∈ F, c.consistent = true) {T : ℝ} (hT : 0 < T) (k₀ : ℕ)
    (i : Fin F.length) (k : ℕ) :
    ∫⁻ ω, (cubeCard F i (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ≥0∞)
        ∂(pepinMeasure n F.length k₀) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ k * T) := by
  let P := pepinMeasure n F.length k₀
  let j₁ := pepinAfterLoop1 F T k₀ i.1 i.2
  have hj₁_m : Measurable j₁ := measurable_pepinAfterLoop1 F T k₀ i.1 i.2
  have huniv : (Set.univ : Set (PepinSpace n F.length)) = ⋃ j₀ : ℕ, j₁ ⁻¹' {j₀} := by
    ext ω; simp
  have hdisj_j : Pairwise (Function.onFun Disjoint fun j₀ : ℕ ↦ j₁ ⁻¹' {j₀}) := fun a b hab ↦
    Set.disjoint_left.mpr fun ω ha hb ↦ hab ((show j₁ ω = a from ha).symm.trans hb)
  rw [← setLIntegral_univ, huniv,
    lintegral_iUnion (fun j₀ ↦ hj₁_m (MeasurableSet.singleton j₀)) hdisj_j]
  have hpiece : ∀ j₀ : ℕ,
      ∫⁻ ω in j₁ ⁻¹' {j₀}, (cubeCard F i (j₁ ω + k) ω : ℝ≥0∞) ∂P ≤
        P (j₁ ⁻¹' {j₀}) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k * T) := by
    intro j₀
    have hcongr : Set.EqOn (fun ω ↦ (cubeCard F i (j₁ ω + k) ω : ℝ≥0∞))
        (fun ω ↦ (cubeCard F i (j₀ + k) ω : ℝ≥0∞)) (j₁ ⁻¹' {j₀}) := by
      intro ω hω
      dsimp only
      rw [show j₁ ω = j₀ from hω]
    rw [setLIntegral_congr_fun (hj₁_m (MeasurableSet.singleton j₀)) hcongr]
    let S₁ : Set (PepinCoord n F.length) := {c | (c.1 : ℕ) < i.1}
    let S₂ : Set (PepinCoord n F.length) := {c | c.1 = i}
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun c h1 h2 ↦ by
      have : (c.1 : ℕ) = i.1 := congrArg Fin.val h2
      have : (c.1 : ℕ) < i.1 := h1
      omega
    have hind_rest := indepFun_domRestrict_pepinMeasure n F.length k₀ hdisj
    let extS₁ : (S₁ → ℕ → ℕ) → PepinSpace n F.length := fun x c ↦
      if hc : c ∈ S₁ then x ⟨c, hc⟩ else fun _ ↦ 0
    let extS₂ : (S₂ → ℕ → ℕ) → PepinSpace n F.length := fun x c ↦
      if hc : c ∈ S₂ then x ⟨c, hc⟩ else fun _ ↦ 0
    have hext₁_m : Measurable extS₁ := Measurable.of_eval fun c ↦ by
      by_cases hc : c ∈ S₁
      · simp only [extS₁, hc, ↓reduceDIte]; exact measurable_pi_apply (⟨c, hc⟩ : S₁)
      · simp only [extS₁, hc, ↓reduceDIte]; exact measurable_const
    have hext₂_m : Measurable extS₂ := Measurable.of_eval fun c ↦ by
      by_cases hc : c ∈ S₂
      · simp only [extS₂, hc, ↓reduceDIte]; exact measurable_pi_apply (⟨c, hc⟩ : S₂)
      · simp only [extS₂, hc, ↓reduceDIte]; exact measurable_const
    have hj₁_fac : j₁ = (j₁ ∘ extS₁) ∘ S₁.domRestrict := by
      funext ω
      dsimp only [Function.comp_def, j₁]
      refine pepinAfterLoop1_eq_of_eq_on_lt F T k₀ i.1 i.2 fun c hc ↦ ?_
      have hc' : c ∈ S₁ := hc
      simp only [extS₁, hc', ↓reduceDIte, Set.domRestrict_apply]
    have hcube_fac : (fun ω ↦ (cubeCard F i (j₀ + k) ω : ℝ≥0∞)) =
        ((fun ω ↦ (cubeCard F i (j₀ + k) ω : ℝ≥0∞)) ∘ extS₂) ∘ S₂.domRestrict := by
      funext ω
      dsimp only [Function.comp_def]
      congr 1
      rw [cubeCard_eq_sum, cubeCard_eq_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hmem : (i, s) ∈ S₂ := rfl
      simp only [extS₂, hmem, ↓reduceDIte, Set.domRestrict_apply]
    have hcube_m : Measurable (fun ω ↦ (cubeCard F i (j₀ + k) ω : ℝ≥0∞)) :=
      measurable_from_top.comp (measurable_cubeCard F i (j₀ + k))
    have hind : IndepFun j₁ (fun ω ↦ (cubeCard F i (j₀ + k) ω : ℝ≥0∞)) P := by
      rw [hj₁_fac, hcube_fac]
      exact hind_rest.comp (hj₁_m.comp hext₁_m) (hcube_m.comp hext₂_m)
    rw [setLIntegral_eq_mul_of_indepFun (MeasurableSet.singleton j₀) hj₁_m hcube_m hind,
      lintegral_cubeCard]
    by_cases hne : (j₁ ⁻¹' {j₀}).Nonempty
    · obtain ⟨ω₀, hω₀⟩ := hne
      have hj₀_eq : j₀ = j₁ ω₀ := hω₀.symm
      have hcard_cube : (solCube n F[i]).card = 2 ^ (n - F[i.1].width) :=
        card_solCube_of_consistent (hcons F[i] (List.getElem_mem i.2))
      have hlt : ((solCube n F[i]).card : ℝ) * (2 : ℝ) ^ k₀ / (2 : ℝ) ^ j₀ < T := by
        rw [hcard_cube, hj₀_eq]
        exact pepinAfterLoop1_rate_lt F hT k₀ i.1 i.2 ω₀
      have hrate_le :
          ((solCube n F[i]).card : ℝ≥0∞) * (((2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ (j₀ + k) : ℝ≥0) : ℝ≥0∞)
            ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k * T) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        push_cast
        have heq : ((solCube n F[i]).card : ℝ) * ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ (j₀ + k)) =
            (1 / 2 : ℝ) ^ k * (((solCube n F[i]).card : ℝ) * (2 : ℝ) ^ k₀ / (2 : ℝ) ^ j₀) := by
          rw [pow_add, one_div, inv_pow]
          ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
      gcongr
    · have hemp : j₁ ⁻¹' {j₀} = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      simp [hemp]
  calc ∑' j₀ : ℕ, ∫⁻ ω in j₁ ⁻¹' {j₀}, (cubeCard F i (j₁ ω + k) ω : ℝ≥0∞) ∂P
      ≤ ∑' j₀ : ℕ, P (j₁ ⁻¹' {j₀}) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k * T) :=
        tsum_le_tsum hpiece
    _ = (∑' j₀ : ℕ, P (j₁ ⁻¹' {j₀})) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k * T) := by
        rw [ENNReal.tsum_mul_right]
    _ = P (⋃ j₀ : ℕ, j₁ ⁻¹' {j₀}) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k * T) := by
        rw [measure_iUnion hdisj_j (fun j₀ ↦ hj₁_m (MeasurableSet.singleton j₀))]
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ k * T) := by
        rw [← huniv, measure_univ, one_mul]

/-! ### Term 1: Conditional thinning of the surviving multiset `X_{J_i}^{(i)}` -/

private def reconstruct {n m : ℕ} (c : PepinCoord n m) (j₀ : ℕ)
    (ω : PepinSpace n m) (val : ℕ) : PepinSpace n m :=
  fun c' l ↦ if c' = c then if l < j₀ then ω c l else if l = j₀ then val else 0 else ω c' l

private lemma reconstruct_mem_goodEvent {n m : ℕ} (c : PepinCoord n m) (j₀ : ℕ)
    {ω : PepinSpace n m} (hω : ω ∈ goodEvent n m) (val : ℕ) :
    reconstruct c j₀ ω val ∈ goodEvent n m := by
  rw [mem_goodEvent]
  intro c'
  by_cases hc : c' = c
  · subst hc
    rw [mem_finiteSupportEvent]
    refine ⟨j₀ + 1, fun l hl ↦ ?_⟩
    simp only [reconstruct, ↓reduceIte]
    have h1 : ¬(l < j₀) := by omega
    have h2 : ¬(l = j₀) := by omega
    simp [h1, h2]
  · have heq : reconstruct c j₀ ω val c' = ω c' := by
      funext l; simp [reconstruct, hc]
    rw [heq]
    exact mem_goodEvent.mp hω c'

private lemma tailSum_reconstruct {n m : ℕ} (c : PepinCoord n m) (j₀ : ℕ)
    (ω : PepinSpace n m) (val : ℕ) :
    tailSum j₀ (reconstruct c j₀ ω val c) = val := by
  rw [tailSum_eq_single_zero]
  · simp [reconstruct]
  · intro l hl
    have h1 : ¬(j₀ + l < j₀) := by omega
    simp [reconstruct, h1, hl]

private lemma lintegral_gridMult_shift {n : ℕ} (F : DNF (Fin n)) {T : ℝ} (hT : 0 ≤ T)
    (k₀ i j₀ k : ℕ) {s : Fin n → Bool} (hs : s ∈ solDNF n (F.take i)) :
    ∫⁻ ω in (pepinLevel F T k₀ i) ⁻¹' {j₀}, (gridMult F i (j₀ + k) s ω : ℝ≥0∞)
        ∂(pepinMeasure n F.length k₀) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ k) *
        ∫⁻ ω in (pepinLevel F T k₀ i) ⁻¹' {j₀}, (gridMult F i j₀ s ω : ℝ≥0∞)
          ∂(pepinMeasure n F.length k₀) := by
  let P := pepinMeasure n F.length k₀
  let J := pepinLevel F T k₀ i
  have hJ_m : Measurable J := measurable_pepinLevel F T k₀ i
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ((lastCubeIdx_isSome_iff F i s).mpr hs)
  let c : PepinCoord n F.length := (r, s)
  have hgm : ∀ j ω, gridMult F i j s ω = tailSum j (ω c) := fun j ω ↦
    gridMult_eq_tailSum F i j hr ω
  let A : PepinSpace n F.length → ℕ := fun ω ↦ partialTailSum j₀ k (ω c)
  let B : PepinSpace n F.length → ℕ := fun ω ↦ tailSum (j₀ + k) (ω c)
  have hA_m : Measurable A := (measurable_partialTailSum j₀ k).comp (measurable_pi_apply c)
  have hB_m : Measurable B := (measurable_tailSum (j₀ + k)).comp (measurable_pi_apply c)
  -- Coordinate independence between `(ω_{≠ c}, ω_c|_{< j₀})` and `ω_c|_{≥ j₀}`.
  let Sc_other : Set (PepinCoord n F.length) := {c' | c' ≠ c}
  let Sl_pref : Set ℕ := {l | l < j₀}
  let Sl_tail : Set ℕ := {l | j₀ ≤ l}
  let X₁ : PepinSpace n F.length → (Sc_other → ℕ → ℕ) := Sc_other.domRestrict
  let X₂ : PepinSpace n F.length → (Sl_pref → ℕ) := fun ω ↦ Sl_pref.domRestrict (ω c)
  let Y : PepinSpace n F.length → (Sl_tail → ℕ) := fun ω ↦ Sl_tail.domRestrict (ω c)
  have hX₁_m : Measurable X₁ := Set.measurable_restrict Sc_other
  have hX₂_m : Measurable X₂ := (Set.measurable_restrict Sl_pref).comp (measurable_pi_apply c)
  have hY_m : Measurable Y := (Set.measurable_restrict Sl_tail).comp (measurable_pi_apply c)
  have hmp_c := measurePreserving_eval_pepinMeasure n F.length k₀ c
  have h1 : IndepFun X₁ (fun ω ↦ (X₂ ω, Y ω)) P := by
    have hdisj_c : Disjoint Sc_other ({c} : Set (PepinCoord n F.length)) :=
      Set.disjoint_singleton_right.mpr (fun h ↦ h rfl)
    have hr1 := indepFun_domRestrict_pepinMeasure n F.length k₀ hdisj_c
    let proj : (({c} : Set (PepinCoord n F.length)) → ℕ → ℕ) → (Sl_pref → ℕ) × (Sl_tail → ℕ) :=
      fun x ↦ (Sl_pref.domRestrict (x ⟨c, rfl⟩), Sl_tail.domRestrict (x ⟨c, rfl⟩))
    have hproj_m : Measurable proj :=
      ((Set.measurable_restrict Sl_pref).comp (measurable_pi_apply _)).prodMk
        ((Set.measurable_restrict Sl_tail).comp (measurable_pi_apply _))
    exact hr1.comp measurable_id hproj_m
  have h2 : IndepFun X₂ Y P := by
    have hdisj_l : Disjoint Sl_pref Sl_tail := Set.disjoint_left.mpr fun l h1 h2 ↦ by
      have : l < j₀ := h1
      have : j₀ ≤ l := h2
      omega
    have hr2 := indepFun_domRestrict_levelSeqMeasure k₀ hdisj_l
    rw [indepFun_iff_map_prod_eq_prod_map_map hX₂_m.aemeasurable hY_m.aemeasurable]
    have hmap2 := (indepFun_iff_map_prod_eq_prod_map_map
      (Set.measurable_restrict Sl_pref).aemeasurable
      (Set.measurable_restrict Sl_tail).aemeasurable).mp hr2
    have hcomp_prod : P.map (fun ω ↦ (X₂ ω, Y ω)) =
        (levelSeqMeasure k₀).map (fun f ↦ (Sl_pref.domRestrict f, Sl_tail.domRestrict f)) := by
      rw [← hmp_c.map_eq, Measure.map_map
        ((Set.measurable_restrict Sl_pref).prodMk (Set.measurable_restrict Sl_tail))
        (measurable_pi_apply c)]
      rfl
    have hcomp_X₂ : P.map X₂ = (levelSeqMeasure k₀).map Sl_pref.domRestrict := by
      rw [← hmp_c.map_eq, Measure.map_map (Set.measurable_restrict Sl_pref) (measurable_pi_apply c)]
      rfl
    have hcomp_Y : P.map Y = (levelSeqMeasure k₀).map Sl_tail.domRestrict := by
      rw [← hmp_c.map_eq, Measure.map_map (Set.measurable_restrict Sl_tail) (measurable_pi_apply c)]
      rfl
    rw [hcomp_prod, hcomp_X₂, hcomp_Y]
    exact hmap2
  have hind_XY : IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) Y P :=
    indepFun_prod_left_of_indepFun_prod_right hX₁_m hX₂_m hY_m h1 h2
  -- Laws and independence of `A` and `B`.
  let r₁ : ℝ≥0 := ∑ l ∈ Finset.range k, pepinAtomRate k₀ (j₀ + l)
  let r₂ : ℝ≥0 := (2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ (j₀ + k)
  have hr_sum : r₁ + r₂ = (2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ j₀ := sum_pepinAtomRate_add k₀ j₀ k
  have hr_ne : r₁ + r₂ ≠ 0 := by rw [hr_sum]; positivity
  have hA_law : HasLaw A (poissonMeasure r₁) P := by
    refine ⟨hA_m.aemeasurable, ?_⟩
    change (P.map ((partialTailSum j₀ k) ∘ Function.eval c)) = poissonMeasure r₁
    rw [← Measure.map_map (measurable_partialTailSum j₀ k) (measurable_pi_apply c),
      hmp_c.map_eq, (hasLaw_partialTailSum k₀ j₀ k).map_eq]
  have hB_law : HasLaw B (poissonMeasure r₂) P := by
    refine ⟨hB_m.aemeasurable, ?_⟩
    change (P.map ((tailSum (j₀ + k)) ∘ Function.eval c)) = poissonMeasure r₂
    rw [← Measure.map_map (measurable_tailSum (j₀ + k)) (measurable_pi_apply c),
      hmp_c.map_eq, (hasLaw_tailSum k₀ (j₀ + k)).map_eq]
  have hAB_ind : IndepFun A B P := by
    let Sl_mid : Set ℕ := {l | j₀ ≤ l ∧ l < j₀ + k}
    let Sl_hi : Set ℕ := {l | j₀ + k ≤ l}
    have hdisj_mh : Disjoint Sl_mid Sl_hi := Set.disjoint_left.mpr fun l h1 h2 ↦ by
      have : l < j₀ + k := h1.2
      have : j₀ + k ≤ l := h2
      omega
    have hind_mh := indepFun_domRestrict_levelSeqMeasure k₀ hdisj_mh
    let extMid : (Sl_mid → ℕ) → ℕ → ℕ := fun x l ↦ if hl : l ∈ Sl_mid then x ⟨l, hl⟩ else 0
    let extHi : (Sl_hi → ℕ) → ℕ → ℕ := fun x l ↦ if hl : l ∈ Sl_hi then x ⟨l, hl⟩ else 0
    have hextMid_m : Measurable extMid := Measurable.of_eval fun l ↦ by
      by_cases hl : l ∈ Sl_mid
      · simp only [extMid, hl, ↓reduceDIte]; exact measurable_pi_apply (⟨l, hl⟩ : Sl_mid)
      · simp only [extMid, hl, ↓reduceDIte]; exact measurable_const
    have hextHi_m : Measurable extHi := Measurable.of_eval fun l ↦ by
      by_cases hl : l ∈ Sl_hi
      · simp only [extHi, hl, ↓reduceDIte]; exact measurable_pi_apply (⟨l, hl⟩ : Sl_hi)
      · simp only [extHi, hl, ↓reduceDIte]; exact measurable_const
    have hind_seq : IndepFun (partialTailSum j₀ k) (tailSum (j₀ + k)) (levelSeqMeasure k₀) := by
      have hfA : partialTailSum j₀ k = (partialTailSum j₀ k ∘ extMid) ∘ Sl_mid.domRestrict := by
        funext f
        dsimp only [Function.comp_def]
        refine partialTailSum_congr fun l hl ↦ ?_
        have hmem : j₀ + l ∈ Sl_mid := ⟨Nat.le_add_right _ _, by omega⟩
        simp only [extMid, hmem, ↓reduceDIte, Set.domRestrict_apply]
      have hfB : tailSum (j₀ + k) = (tailSum (j₀ + k) ∘ extHi) ∘ Sl_hi.domRestrict := by
        funext f
        dsimp only [Function.comp_def]
        refine tailSum_congr fun l ↦ ?_
        have hmem : j₀ + k + l ∈ Sl_hi := Nat.le_add_right _ _
        simp only [extHi, hmem, ↓reduceDIte, Set.domRestrict_apply]
      rw [hfA, hfB]
      exact hind_mh.comp ((measurable_partialTailSum j₀ k).comp hextMid_m)
        ((measurable_tailSum (j₀ + k)).comp hextHi_m)
    rw [indepFun_iff_map_prod_eq_prod_map_map hA_m.aemeasurable hB_m.aemeasurable]
    have hmapAB := (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_partialTailSum j₀ k).aemeasurable
      (measurable_tailSum (j₀ + k)).aemeasurable).mp hind_seq
    have hp : P.map (fun ω ↦ (A ω, B ω)) =
        (levelSeqMeasure k₀).map (fun f ↦ (partialTailSum j₀ k f, tailSum (j₀ + k) f)) := by
      rw [← hmp_c.map_eq, Measure.map_map
        ((measurable_partialTailSum j₀ k).prodMk (measurable_tailSum (j₀ + k)))
        (measurable_pi_apply c)]
      rfl
    have hpA : P.map A = (levelSeqMeasure k₀).map (partialTailSum j₀ k) := by
      rw [← hmp_c.map_eq, Measure.map_map (measurable_partialTailSum j₀ k) (measurable_pi_apply c)]
      rfl
    have hpB : P.map B = (levelSeqMeasure k₀).map (tailSum (j₀ + k)) := by
      rw [← hmp_c.map_eq, Measure.map_map (measurable_tailSum (j₀ + k)) (measurable_pi_apply c)]
      rfl
    rw [hp, hpA, hpB]
    exact hmapAB
  -- Factor `reconstruct` through `(X₁, X₂)` and `(A, B)` through `Y`.
  let reconPair : ℕ → (Sc_other → ℕ → ℕ) × (Sl_pref → ℕ) → PepinSpace n F.length :=
    fun val p c' l ↦
      if hc : c' = c then
        if hl : l < j₀ then p.2 ⟨l, hl⟩ else if l = j₀ then val else 0
      else p.1 ⟨c', hc⟩ l
  have hrecon_m : ∀ val : ℕ, Measurable (reconPair val) := fun val ↦
    Measurable.of_eval fun c' ↦ Measurable.of_eval fun l ↦ by
      by_cases hc : c' = c
      · simp only [reconPair, hc, ↓reduceDIte]
        by_cases hl : l < j₀
        · simp only [hl, ↓reduceDIte]
          exact (measurable_pi_apply (⟨l, hl⟩ : Sl_pref)).comp measurable_snd
        · simp only [hl, ↓reduceDIte]
          exact measurable_const
      · simp only [reconPair, hc, ↓reduceDIte]
        exact (measurable_pi_apply l).comp
          ((measurable_pi_apply (⟨c', hc⟩ : Sc_other)).comp measurable_fst)
  have hrecon_eq : ∀ val ω, reconPair val (X₁ ω, X₂ ω) = reconstruct c j₀ ω val := by
    intro val ω
    funext c' l
    by_cases hc : c' = c
    · subst hc
      simp only [reconPair, reconstruct, ↓reduceDIte, ↓reduceIte]
      by_cases hl : l < j₀
      · simp only [hl, ↓reduceDIte, ↓reduceIte, X₂, Set.domRestrict_apply]
      · simp only [hl, ↓reduceDIte, ↓reduceIte]
    · simp only [reconPair, reconstruct, hc, ↓reduceDIte, ↓reduceIte, X₁, Set.domRestrict_apply]
  let extTail : (Sl_tail → ℕ) → ℕ → ℕ := fun y l ↦ if hl : j₀ ≤ l then y ⟨l, hl⟩ else 0
  have hextTail_m : Measurable extTail := Measurable.of_eval fun l ↦ by
    by_cases hl : j₀ ≤ l
    · simp only [extTail, hl, ↓reduceDIte]; exact measurable_pi_apply (⟨l, hl⟩ : Sl_tail)
    · simp only [extTail, hl, ↓reduceDIte]; exact measurable_const
  let gB : ℕ → (Sl_tail → ℕ) → ℝ≥0∞ := fun m y ↦
    if partialTailSum j₀ k (extTail y) + tailSum (j₀ + k) (extTail y) = m then
      (tailSum (j₀ + k) (extTail y) : ℝ≥0∞)
    else 0
  let gSum : ℕ → (Sl_tail → ℕ) → ℝ≥0∞ := fun m y ↦
    if partialTailSum j₀ k (extTail y) + tailSum (j₀ + k) (extTail y) = m then
      (m : ℝ≥0∞)
    else 0
  have hgB_m : ∀ m, Measurable (gB m) := fun m ↦ by
    refine Measurable.ite ?_
      (measurable_from_top.comp ((measurable_tailSum (j₀ + k)).comp hextTail_m)) measurable_const
    exact (((measurable_partialTailSum j₀ k).comp hextTail_m).add
      ((measurable_tailSum (j₀ + k)).comp hextTail_m)) (MeasurableSet.singleton m)
  have hgSum_m : ∀ m, Measurable (gSum m) := fun m ↦ by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (((measurable_partialTailSum j₀ k).comp hextTail_m).add
      ((measurable_tailSum (j₀ + k)).comp hextTail_m)) (MeasurableSet.singleton m)
  have hgB_eval : ∀ m ω, gB m (Y ω) =
      ({ω | A ω + B ω = m}).indicator (fun ω ↦ (B ω : ℝ≥0∞)) ω := by
    intro m ω
    have hA_eq : partialTailSum j₀ k (extTail (Y ω)) = A ω :=
      partialTailSum_congr fun l _ ↦ by
        have hge : j₀ ≤ j₀ + l := Nat.le_add_right _ _
        simp only [extTail, hge, ↓reduceDIte, Y, Set.domRestrict_apply]
    have hB_eq : tailSum (j₀ + k) (extTail (Y ω)) = B ω :=
      tailSum_congr fun l ↦ by
        have hge : j₀ ≤ j₀ + k + l := by omega
        simp only [extTail, hge, ↓reduceDIte, Y, Set.domRestrict_apply]
    simp only [gB, hA_eq, hB_eq, Set.indicator, Set.mem_ofPred_eq]
  have hgSum_eval : ∀ m ω, gSum m (Y ω) =
      ({ω | A ω + B ω = m}).indicator (fun _ ↦ (m : ℝ≥0∞)) ω := by
    intro m ω
    have hA_eq : partialTailSum j₀ k (extTail (Y ω)) = A ω :=
      partialTailSum_congr fun l _ ↦ by
        have hge : j₀ ≤ j₀ + l := Nat.le_add_right _ _
        simp only [extTail, hge, ↓reduceDIte, Y, Set.domRestrict_apply]
    have hB_eq : tailSum (j₀ + k) (extTail (Y ω)) = B ω :=
      tailSum_congr fun l ↦ by
        have hge : j₀ ≤ j₀ + k + l := by omega
        simp only [extTail, hge, ↓reduceDIte, Y, Set.domRestrict_apply]
    simp only [gSum, hA_eq, hB_eq, Set.indicator, Set.mem_ofPred_eq]
  -- Event equivalence on `goodEvent` and decomposition over `m = A ω + B ω`.
  let E : ℕ → Set (PepinSpace n F.length) := fun m ↦ (fun ω ↦ J (reconstruct c j₀ ω m)) ⁻¹' {j₀}
  have hE_m : ∀ m, MeasurableSet (E m) := fun m ↦ by
    have heq : (fun ω ↦ J (reconstruct c j₀ ω m)) =
        (J ∘ reconPair m) ∘ (fun ω ↦ (X₁ ω, X₂ ω)) := by
      funext ω; simp [hrecon_eq]
    change MeasurableSet ((fun ω ↦ J (reconstruct c j₀ ω m)) ⁻¹' {j₀})
    rw [heq]
    exact ((hJ_m.comp (hrecon_m m)).comp (hX₁_m.prodMk hX₂_m)) (MeasurableSet.singleton j₀)
  have h_ae_iff : ∀ᵐ ω ∂P,
      (J ω = j₀ ↔ ∃ m : ℕ, ω ∈ E m ∧ A ω + B ω = m) ∧
      tailSum j₀ (ω c) = A ω + B ω := by
    filter_upwards [ae_goodEvent n F.length k₀] with ω hω
    have hsum_eq : tailSum j₀ (ω c) = A ω + B ω :=
      tailSum_eq_partialTailSum_add (mem_goodEvent.mp hω c) j₀ k
    refine ⟨?_, hsum_eq⟩
    have hrec_good : reconstruct c j₀ ω (A ω + B ω) ∈ goodEvent n F.length :=
      reconstruct_mem_goodEvent c j₀ hω (A ω + B ω)
    have hother1 : ∀ c' ≠ c, ω c' = reconstruct c j₀ ω (A ω + B ω) c' := fun c' hc' ↦ by
      funext l; simp [reconstruct, hc']
    have hpref1 : ∀ l < j₀, ω c l = reconstruct c j₀ ω (A ω + B ω) c l := fun l hl ↦ by
      simp [reconstruct, hl]
    have htail1 : tailSum j₀ (ω c) = tailSum j₀ (reconstruct c j₀ ω (A ω + B ω) c) := by
      rw [tailSum_reconstruct, hsum_eq]
    constructor
    · intro hJeq
      refine ⟨A ω + B ω, ?_, rfl⟩
      change pepinLevel F T k₀ i (reconstruct c j₀ ω (A ω + B ω)) = j₀
      rw [pepinLevel_eq_of_prefix_and_tailSum F hT k₀ c j₀ hω hrec_good hother1 hpref1 htail1
        i (le_of_eq hJeq)]
      exact hJeq
    · rintro ⟨m, hm, rfl⟩
      have hJm : pepinLevel F T k₀ i (reconstruct c j₀ ω (A ω + B ω)) = j₀ := hm
      dsimp only [J]
      rw [pepinLevel_eq_of_prefix_and_tailSum F hT k₀ c j₀ hrec_good hω
        (fun c' hc' ↦ (hother1 c' hc').symm) (fun l hl ↦ (hpref1 l hl).symm) htail1.symm
        i (le_of_eq hJm)]
      exact hJm
  have hRatio : ((r₂ : ℝ≥0∞) / ((r₁ + r₂ : ℝ≥0) : ℝ≥0∞)) = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    rw [hr_sum, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    simp only [r₂, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [pow_add, one_div, inv_pow]
    have hne1 : (2 : ℝ) ^ k₀ ≠ 0 := by positivity
    have hne2 : (2 : ℝ) ^ j₀ ≠ 0 := by positivity
    have hne3 : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  -- Compute LHS via `tsum` over `m`.
  have hLHS : ∫⁻ ω in J ⁻¹' {j₀}, (gridMult F i (j₀ + k) s ω : ℝ≥0∞) ∂P =
      ∑' m : ℕ, P (E m) * ∫⁻ ω in {ω | A ω + B ω = m}, (B ω : ℝ≥0∞) ∂P := by
    have hae : (J ⁻¹' {j₀}).indicator (fun ω ↦ (gridMult F i (j₀ + k) s ω : ℝ≥0∞)) =ᵐ[P]
        fun ω ↦ ∑' m : ℕ, (E m).indicator (1 : PepinSpace n F.length → ℝ≥0∞) ω * gB m (Y ω) := by
      filter_upwards [h_ae_iff] with ω ⟨hiff, _⟩
      rw [tsum_eq_single (A ω + B ω)]
      · rw [hgB_eval]
        by_cases hJeq : J ω = j₀
        · have hEm : ω ∈ E (A ω + B ω) := by
            obtain ⟨m, hm, heq⟩ := hiff.mp hJeq
            rwa [heq]
          simp [Set.indicator, hJeq, hEm, hgm, B]
        · have hnotEm : ω ∉ E (A ω + B ω) := fun h ↦ hJeq (hiff.mpr ⟨_, h, rfl⟩)
          simp [Set.indicator, hJeq, hnotEm]
      · intro m hm
        rw [hgB_eval]
        simp [Set.indicator, hm.symm]
    rw [← lintegral_indicator (hJ_m (MeasurableSet.singleton j₀)), lintegral_congr_ae hae,
      lintegral_tsum (f := fun m ω ↦ (E m).indicator (1 : PepinSpace n F.length → ℝ≥0∞) ω *
        gB m (Y ω)) (fun m ↦
        ((measurable_const.indicator (hE_m m)).mul ((hgB_m m).comp hY_m)).aemeasurable)]
    refine tsum_congr fun m ↦ ?_
    have hind_m : IndepFun ((E m).indicator (1 : PepinSpace n F.length → ℝ≥0∞)) (gB m ∘ Y) P := by
      have hEm_eq : (E m).indicator (1 : PepinSpace n F.length → ℝ≥0∞) =
          (((J ∘ reconPair m) ⁻¹' {j₀}).indicator 1) ∘ (fun ω ↦ (X₁ ω, X₂ ω)) := by
        funext ω
        simp only [Function.comp_def, E, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff,
          Pi.one_apply, hrecon_eq]
      rw [hEm_eq]
      exact hind_XY.comp
        (measurable_const.indicator ((hJ_m.comp (hrecon_m m)) (MeasurableSet.singleton j₀)))
        (hgB_m m)
    have hEm_ind_m : Measurable ((E m).indicator (1 : PepinSpace n F.length → ℝ≥0∞)) :=
      measurable_const.indicator (hE_m m)
    have hAB_m : Measurable (fun ω ↦ A ω + B ω) := hA_m.add hB_m
    have hmul := ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      hEm_ind_m ((hgB_m m).comp hY_m) hind_m
    have h1 : ∫⁻ ω, (E m).indicator (1 : PepinSpace n F.length → ℝ≥0∞) ω ∂P = P (E m) :=
      lintegral_indicator_one (hE_m m)
    have hAB_set : MeasurableSet {ω | A ω + B ω = m} := hAB_m (MeasurableSet.singleton m)
    have h2 : ∫⁻ ω, gB m (Y ω) ∂P = ∫⁻ ω in {ω | A ω + B ω = m}, (B ω : ℝ≥0∞) ∂P := by
      rw [← lintegral_indicator hAB_set]
      exact lintegral_congr (hgB_eval m)
    simpa only [Function.comp_def, Pi.mul_apply, h1, h2] using hmul
  -- Compute RHS via `tsum` over `m`.
  have hRHS : ∫⁻ ω in J ⁻¹' {j₀}, (gridMult F i j₀ s ω : ℝ≥0∞) ∂P =
      ∑' m : ℕ, P (E m) * ((m : ℝ≥0∞) * P {ω | A ω + B ω = m}) := by
    have hae : (J ⁻¹' {j₀}).indicator (fun ω ↦ (gridMult F i j₀ s ω : ℝ≥0∞)) =ᵐ[P]
        fun ω ↦ ∑' m : ℕ,
          (E m).indicator (1 : PepinSpace n F.length → ℝ≥0∞) ω * gSum m (Y ω) := by
      filter_upwards [h_ae_iff] with ω ⟨hiff, hsum_eq⟩
      rw [tsum_eq_single (A ω + B ω)]
      · rw [hgSum_eval]
        by_cases hJeq : J ω = j₀
        · have hEm : ω ∈ E (A ω + B ω) := by
            obtain ⟨m, hm, heq⟩ := hiff.mp hJeq
            rwa [heq]
          simp [Set.indicator, hJeq, hEm, hgm, hsum_eq]
        · have hnotEm : ω ∉ E (A ω + B ω) := fun h ↦ hJeq (hiff.mpr ⟨_, h, rfl⟩)
          simp [Set.indicator, hJeq, hnotEm]
      · intro m hm
        rw [hgSum_eval]
        simp [Set.indicator, hm.symm]
    rw [← lintegral_indicator (hJ_m (MeasurableSet.singleton j₀)), lintegral_congr_ae hae,
      lintegral_tsum (f := fun m ω ↦ (E m).indicator (1 : PepinSpace n F.length → ℝ≥0∞) ω *
        gSum m (Y ω)) (fun m ↦
        ((measurable_const.indicator (hE_m m)).mul ((hgSum_m m).comp hY_m)).aemeasurable)]
    refine tsum_congr fun m ↦ ?_
    have hind_m :
        IndepFun ((E m).indicator (1 : PepinSpace n F.length → ℝ≥0∞)) (gSum m ∘ Y) P := by
      have hEm_eq : (E m).indicator (1 : PepinSpace n F.length → ℝ≥0∞) =
          (((J ∘ reconPair m) ⁻¹' {j₀}).indicator 1) ∘ (fun ω ↦ (X₁ ω, X₂ ω)) := by
        funext ω
        simp only [Function.comp_def, E, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff,
          Pi.one_apply, hrecon_eq]
      rw [hEm_eq]
      exact hind_XY.comp
        (measurable_const.indicator ((hJ_m.comp (hrecon_m m)) (MeasurableSet.singleton j₀)))
        (hgSum_m m)
    have hEm_ind_m : Measurable ((E m).indicator (1 : PepinSpace n F.length → ℝ≥0∞)) :=
      measurable_const.indicator (hE_m m)
    have hAB_m : Measurable (fun ω ↦ A ω + B ω) := hA_m.add hB_m
    have hmul := ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      hEm_ind_m ((hgSum_m m).comp hY_m) hind_m
    have h1 : ∫⁻ ω, (E m).indicator (1 : PepinSpace n F.length → ℝ≥0∞) ω ∂P = P (E m) :=
      lintegral_indicator_one (hE_m m)
    have hAB_set : MeasurableSet {ω | A ω + B ω = m} := hAB_m (MeasurableSet.singleton m)
    have h2 : ∫⁻ ω, gSum m (Y ω) ∂P = (m : ℝ≥0∞) * P {ω | A ω + B ω = m} := by
      rw [lintegral_congr (hgSum_eval m), lintegral_indicator hAB_set, setLIntegral_const]
    simpa only [Function.comp_def, Pi.mul_apply, h1, h2] using hmul
  rw [hLHS, hRHS, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [poisson_split_setLIntegral hA_m hB_m hAB_ind hA_law hB_law hr_ne m, hRatio]
  ring

private lemma lintegral_gridCard_pepinLevel_add_le {n : ℕ} (F : DNF (Fin n)) {T : ℝ}
    (hT : 0 ≤ T) (k₀ i : ℕ) (hi : i ≤ F.length) (k : ℕ) :
    ∫⁻ ω, (gridCard F i (pepinLevel F T k₀ i ω + k) ω : ℝ≥0∞)
        ∂(pepinMeasure n F.length k₀) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ k * T) := by
  let P := pepinMeasure n F.length k₀
  let J := pepinLevel F T k₀ i
  have hJ_m : Measurable J := measurable_pepinLevel F T k₀ i
  have huniv : (Set.univ : Set (PepinSpace n F.length)) = ⋃ j₀ : ℕ, J ⁻¹' {j₀} := by
    ext ω; simp
  have hdisj_j : Pairwise (Function.onFun Disjoint fun j₀ : ℕ ↦ J ⁻¹' {j₀}) := fun a b hab ↦
    Set.disjoint_left.mpr fun ω ha hb ↦ hab ((show J ω = a from ha).symm.trans hb)
  have hshift :
      ∫⁻ ω, (gridCard F i (J ω + k) ω : ℝ≥0∞) ∂P =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * ∫⁻ ω, (gridCard F i (J ω) ω : ℝ≥0∞) ∂P := by
    rw [← setLIntegral_univ, ← setLIntegral_univ (f := fun ω ↦ (gridCard F i (J ω) ω : ℝ≥0∞)),
      huniv,
      lintegral_iUnion (fun j₀ ↦ hJ_m (MeasurableSet.singleton j₀)) hdisj_j,
      lintegral_iUnion (fun j₀ ↦ hJ_m (MeasurableSet.singleton j₀)) hdisj_j,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j₀ ↦ ?_
    have hc1 : Set.EqOn (fun ω ↦ (gridCard F i (J ω + k) ω : ℝ≥0∞))
        (fun ω ↦ ∑ s ∈ solDNF n (F.take i), (gridMult F i (j₀ + k) s ω : ℝ≥0∞)) (J ⁻¹' {j₀}) := by
      intro ω hω
      dsimp only
      rw [show J ω = j₀ from hω, gridCard_eq_sum]
      push_cast; rfl
    have hc2 : Set.EqOn (fun ω ↦ (gridCard F i (J ω) ω : ℝ≥0∞))
        (fun ω ↦ ∑ s ∈ solDNF n (F.take i), (gridMult F i j₀ s ω : ℝ≥0∞)) (J ⁻¹' {j₀}) := by
      intro ω hω
      dsimp only
      rw [show J ω = j₀ from hω, gridCard_eq_sum]
      push_cast; rfl
    rw [setLIntegral_congr_fun (hJ_m (MeasurableSet.singleton j₀)) hc1,
      setLIntegral_congr_fun (hJ_m (MeasurableSet.singleton j₀)) hc2,
      lintegral_finsetSum (solDNF n (F.take i))
        (f := fun s (ω : PepinSpace n F.length) ↦ (gridMult F i (j₀ + k) s ω : ℝ≥0∞))
        (fun s _ ↦ measurable_from_top.comp (measurable_gridMult F i (j₀ + k) s)),
      lintegral_finsetSum (solDNF n (F.take i))
        (f := fun s (ω : PepinSpace n F.length) ↦ (gridMult F i j₀ s ω : ℝ≥0∞))
        (fun s _ ↦ measurable_from_top.comp (measurable_gridMult F i j₀ s)),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs ↦ lintegral_gridMult_shift F hT k₀ i j₀ k hs
  rw [hshift, ENNReal.ofReal_mul (by positivity)]
  gcongr
  have hae : ∀ᵐ ω ∂P, (gridCard F i (J ω) ω : ℝ≥0∞) ≤ ENNReal.ofReal T := by
    filter_upwards [ae_goodEvent n F.length k₀] with ω hω
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (gridCard_pepinLevel_le F hT k₀ i hi hω)
  calc ∫⁻ ω, (gridCard F i (J ω) ω : ℝ≥0∞) ∂P
      ≤ ∫⁻ _ω, ENNReal.ofReal T ∂P := lintegral_mono_ae hae
    _ = ENNReal.ofReal T := by simp

/-! ### Combined geometric thinning bound, Loop 2 iterations, and total expected work -/

/-- Geometric decay of the expected multiset size after `k` halvings inside Loop 2 of cube `i`:
`∫⁻ |X_{j₁ + k}^{(i + 1)}| ≤ 2 * (1 / 2) ^ k * T`. -/
theorem lintegral_gridCard_afterLoop1_add_le {n : ℕ} (F : DNF (Fin n))
    (hcons : ∀ c ∈ F, c.consistent = true) {T : ℝ} (hT : 0 < T) (k₀ : ℕ)
    (i : Fin F.length) (k : ℕ) :
    ∫⁻ ω, (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ≥0∞)
        ∂(pepinMeasure n F.length k₀) ≤
      ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k * T) := by
  let P := pepinMeasure n F.length k₀
  have hae : ∀ᵐ ω ∂P,
      (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ≥0∞) ≤
        (gridCard F i.1 (pepinLevel F T k₀ i.1 ω + k) ω : ℝ≥0∞) +
          (cubeCard F i (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ≥0∞) := by
    filter_upwards [ae_goodEvent n F.length k₀] with ω hω
    have h1 := gridCard_succ_le F i (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω
    have hle_lev : pepinLevel F T k₀ i.1 ω + k ≤ pepinAfterLoop1 F T k₀ i.1 i.2 ω + k :=
      Nat.add_le_add_right (le_pepinAfterLoop1 F T k₀ i.1 i.2 ω) k
    have h2 := gridCard_anti F i.1 hω hle_lev
    exact_mod_cast le_trans h1 (Nat.add_le_add_right h2 _)
  have hm1 : Measurable (fun ω ↦ (gridCard F i.1 (pepinLevel F T k₀ i.1 ω + k) ω : ℝ≥0∞)) := by
    refine measurable_from_top.comp (measurable_to_countable' fun m ↦ ?_)
    have hpre : (fun ω ↦ gridCard F i.1 (pepinLevel F T k₀ i.1 ω + k) ω) ⁻¹' {m} =
        ⋃ j₀ : ℕ, (pepinLevel F T k₀ i.1 ⁻¹' {j₀}) ∩ (gridCard F i.1 (j₀ + k) ⁻¹' {m}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨pepinLevel F T k₀ i.1 ω, rfl, h⟩, fun ⟨j₀, hj₀, hm⟩ ↦ hj₀ ▸ hm⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun j₀ ↦
      ((measurable_pepinLevel F T k₀ i.1) (MeasurableSet.singleton j₀)).inter
        ((measurable_gridCard F i.1 (j₀ + k)) (MeasurableSet.singleton m))
  calc ∫⁻ ω, (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ≥0∞) ∂P
      ≤ ∫⁻ ω, ((gridCard F i.1 (pepinLevel F T k₀ i.1 ω + k) ω : ℝ≥0∞) +
          (cubeCard F i (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ≥0∞)) ∂P :=
        lintegral_mono_ae hae
    _ = (∫⁻ ω, (gridCard F i.1 (pepinLevel F T k₀ i.1 ω + k) ω : ℝ≥0∞) ∂P) +
          (∫⁻ ω, (cubeCard F i (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ≥0∞) ∂P) :=
        lintegral_add_left hm1 _
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k * T) + ENNReal.ofReal ((1 / 2 : ℝ) ^ k * T) :=
        add_le_add (lintegral_gridCard_pepinLevel_add_le F hT.le k₀ i.1 (le_of_lt i.2) k)
          (lintegral_cubeCard_afterLoop1_le F hcons hT k₀ i k)
    _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k * T) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

private lemma tsum_ofReal_half_pow :
    ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) = 2 := by
  have hsum : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2 := by
    have h := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)
    norm_num at h
    exact h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum.summable, hsum.tsum_eq]
  norm_num

private lemma lintegral_pepinLoop2ItersAt_le {n : ℕ} (F : DNF (Fin n))
    (hcons : ∀ c ∈ F, c.consistent = true) {T : ℝ} (hT : 0 < T) (k₀ : ℕ)
    (i : Fin F.length) :
    ∫⁻ ω, (pepinLoop2ItersAt F T k₀ i ω : ℝ≥0∞) ∂(pepinMeasure n F.length k₀) ≤ 3 := by
  let P := pepinMeasure n F.length k₀
  let N := pepinLoop2ItersAt F T k₀ i
  have hN_m : Measurable N := measurable_pepinLoop2ItersAt F T k₀ i
  have htail : ∀ k : ℕ, P {ω | k < N ω} ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := by
    intro k
    have hsub : {ω | k < N ω} ⊆
        {ω | ENNReal.ofReal T ≤
          (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ≥0∞)} := by
      intro ω hω
      have hlt_lev : pepinAfterLoop1 F T k₀ i.1 i.2 ω + k <
          pepinLevel F T k₀ (i.1 + 1) ω := by
        have h1 : k < pepinLevel F T k₀ (i.1 + 1) ω - pepinAfterLoop1 F T k₀ i.1 i.2 ω := hω
        omega
      rw [pepinLevel_succ_of_lt F T k₀ i.2] at hlt_lev
      have hgt := lt_gridCard_of_lt_loop2Level F T i.1 (pepinAfterLoop1 F T k₀ i.1 i.2 ω)
        (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω (Nat.le_add_right _ _) hlt_lev
      change ENNReal.ofReal T ≤
        (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ≥0∞)
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hgt.le
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P)
      (f := fun ω ↦ (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ≥0∞))
      (measurable_from_top.comp (measurable_gridCard_afterLoop1_add F T k₀ i k)).aemeasurable
      (ENNReal.ofReal T)
    have hbound : ENNReal.ofReal T * P {ω | k < N ω} ≤
        ENNReal.ofReal T * ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := by
      calc ENNReal.ofReal T * P {ω | k < N ω}
          ≤ ENNReal.ofReal T *
              P {ω | ENNReal.ofReal T ≤
                (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ≥0∞)} :=
            mul_le_mul_right (measure_mono hsub) _
        _ ≤ ∫⁻ ω, (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ≥0∞) ∂P :=
            hmarkov
        _ ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k * T) :=
            lintegral_gridCard_afterLoop1_add_le F hcons hT k₀ i k
        _ = ENNReal.ofReal T * ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := by
            rw [← ENNReal.ofReal_mul hT.le]; congr 1; ring
    have hTne0 : ENNReal.ofReal T ≠ 0 := by simp [hT]
    calc P {ω | k < N ω}
        = (ENNReal.ofReal T)⁻¹ * (ENNReal.ofReal T * P {ω | k < N ω}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hTne0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal T)⁻¹ * (ENNReal.ofReal T * ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k)) :=
          mul_le_mul_right hbound _
      _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hTne0 ENNReal.ofReal_ne_top, one_mul]
  have hrep : (fun ω ↦ (N ω : ℝ≥0∞)) =
      fun ω ↦ ∑' k : ℕ, ({ω | k < N ω}).indicator (1 : PepinSpace n F.length → ℝ≥0∞) ω := by
    funext ω
    rw [tsum_eq_sum (s := Finset.range (N ω))]
    · calc (N ω : ℝ≥0∞) = ∑ _k ∈ Finset.range (N ω), (1 : ℝ≥0∞) := by simp
        _ = ∑ k ∈ Finset.range (N ω),
              ({ω | k < N ω}).indicator (1 : PepinSpace n F.length → ℝ≥0∞) ω := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            simp [Set.indicator, Finset.mem_range.mp hk]
    · intro k hk
      have hge : ¬(k < N ω) := fun hlt ↦ hk (Finset.mem_range.mpr hlt)
      simp [Set.indicator, hge]
  have hmeas_lt : ∀ k : ℕ, MeasurableSet {ω | k < N ω} := fun k ↦
    hN_m (measurableSet_Ioi (a := k))
  rw [hrep,
    lintegral_tsum
      (f := fun k ω ↦ ({ω | k < N ω}).indicator (1 : PepinSpace n F.length → ℝ≥0∞) ω)
      (fun k ↦ (measurable_const.indicator (hmeas_lt k)).aemeasurable)]
  have hsimp :
      (∑' k : ℕ, ∫⁻ ω, ({ω | k < N ω}).indicator (1 : PepinSpace n F.length → ℝ≥0∞) ω ∂P) =
        ∑' k : ℕ, P {ω | k < N ω} :=
    tsum_congr fun k ↦ lintegral_indicator_one (hmeas_lt k)
  rw [hsimp, tsum_eq_add_tsum_ite (f := fun k : ℕ ↦ P {ω | k < N ω}) 0]
  have h0 : P {ω | 0 < N ω} ≤ 1 := prob_le_one
  refine le_trans (add_le_add h0 ?_) (by norm_num : (1 : ℝ≥0∞) + 2 ≤ 3)
  calc _ = ∑' k : ℕ, P {ω | k + 1 < N ω} := by
        refine tsum_eq_tsum_of_ne_zero_bij (fun ⟨k, _⟩ ↦ k + 1) ?_ ?_ ?_
        · rintro ⟨a, _⟩ ⟨b, _⟩ hab; exact Subtype.ext (Nat.succ.inj hab)
        · intro k hk
          cases k with
          | zero => simp at hk
          | succ k' => exact ⟨⟨k', by simpa using hk⟩, rfl⟩
        · rintro ⟨k, _⟩; simp
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (k + 1)) :=
        tsum_le_tsum fun k ↦ htail (k + 1)
    _ = ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
        refine tsum_congr fun k ↦ ?_
        congr 1; rw [pow_succ]; ring
    _ = 2 := tsum_ofReal_half_pow

/-- Total Loop 2 iteration count is integrable under `pepinMeasure`. -/
theorem integrable_pepinLoop2Iters {n : ℕ} (F : DNF (Fin n))
    (hcons : ∀ c ∈ F, c.consistent = true) {T : ℝ} (hT : 0 < T) (k₀ : ℕ) :
    Integrable (fun ω ↦ (pepinLoop2Iters F T k₀ ω : ℝ)) (pepinMeasure n F.length k₀) := by
  let P := pepinMeasure n F.length k₀
  refine ⟨(measurable_from_top.comp (measurable_pepinLoop2Iters F T k₀)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)]
  have hsum : ∫⁻ ω, ENNReal.ofReal (pepinLoop2Iters F T k₀ ω : ℝ) ∂P ≤
      (3 : ℝ≥0∞) * (F.length : ℝ≥0∞) := by
    have heq : (fun ω ↦ ENNReal.ofReal (pepinLoop2Iters F T k₀ ω : ℝ)) =
        fun ω ↦ ∑ i : Fin F.length, (pepinLoop2ItersAt F T k₀ i ω : ℝ≥0∞) := by
      funext ω
      rw [ENNReal.ofReal_natCast, pepinLoop2Iters]
      push_cast; rfl
    rw [heq, lintegral_finsetSum (f := fun i ω ↦ (pepinLoop2ItersAt F T k₀ i ω : ℝ≥0∞)) _
      (fun i _ ↦ measurable_from_top.comp (measurable_pepinLoop2ItersAt F T k₀ i))]
    calc ∑ i : Fin F.length, ∫⁻ ω, (pepinLoop2ItersAt F T k₀ i ω : ℝ≥0∞) ∂P
        ≤ ∑ _i : Fin F.length, (3 : ℝ≥0∞) :=
          Finset.sum_le_sum fun i _ ↦ lintegral_pepinLoop2ItersAt_le F hcons hT k₀ i
      _ = (3 : ℝ≥0∞) * (F.length : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  exact lt_of_le_of_lt hsum (ENNReal.mul_lt_top (by norm_num) (ENNReal.natCast_lt_top _))

/-- Expected total Loop 2 halving iterations across all `m` cubes is at most `3 * m`
(`main.tex:529-532`). -/
theorem pepin_expected_loop2Iters_le {n : ℕ} (F : DNF (Fin n))
    (hcons : ∀ c ∈ F, c.consistent = true) {T : ℝ} (hT : 0 < T) (k₀ : ℕ) :
    ∫ ω, (pepinLoop2Iters F T k₀ ω : ℝ) ∂(pepinMeasure n F.length k₀) ≤ 3 * (F.length : ℝ) := by
  let P := pepinMeasure n F.length k₀
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)
    (measurable_from_top.comp (measurable_pepinLoop2Iters F T k₀)).aestronglyMeasurable]
  have hle : ∫⁻ ω, ENNReal.ofReal (pepinLoop2Iters F T k₀ ω : ℝ) ∂P ≤
      ENNReal.ofReal (3 * (F.length : ℝ)) := by
    have heq : (fun ω ↦ ENNReal.ofReal (pepinLoop2Iters F T k₀ ω : ℝ)) =
        fun ω ↦ ∑ i : Fin F.length, (pepinLoop2ItersAt F T k₀ i ω : ℝ≥0∞) := by
      funext ω; rw [ENNReal.ofReal_natCast, pepinLoop2Iters]; push_cast; rfl
    rw [heq, lintegral_finsetSum (f := fun i ω ↦ (pepinLoop2ItersAt F T k₀ i ω : ℝ≥0∞)) _
      (fun i _ ↦ measurable_from_top.comp (measurable_pepinLoop2ItersAt F T k₀ i))]
    calc ∑ i : Fin F.length, ∫⁻ ω, (pepinLoop2ItersAt F T k₀ i ω : ℝ≥0∞) ∂P
        ≤ ∑ _i : Fin F.length, (3 : ℝ≥0∞) :=
          Finset.sum_le_sum fun i _ ↦ lintegral_pepinLoop2ItersAt_le F hcons hT k₀ i
      _ = ENNReal.ofReal (3 * (F.length : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
          norm_num
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

private lemma lintegral_pepinWork_le {n : ℕ} (F : DNF (Fin n))
    (hcons : ∀ c ∈ F, c.consistent = true) {T : ℝ} (hT1 : 1 < T) (k₀ : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (pepinWork F T k₀ ω) ∂(pepinMeasure n F.length k₀) ≤
      ENNReal.ofReal
        ((2 * (F.length : ℝ) * (n : ℝ) + ((n : ℝ) + (k₀ : ℝ)) + 4 * (F.length : ℝ)) * T) := by
  let P := pepinMeasure n F.length k₀
  have hT : 0 < T := by linarith
  have hterm3 : ∀ i : Fin F.length,
      ∫⁻ ω, ENNReal.ofReal
          (∑ k ∈ Finset.range (pepinLoop2ItersAt F T k₀ i ω),
            (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ)) ∂P ≤
        ENNReal.ofReal (4 * T) := by
    intro i
    have hle_tsum : ∀ ω,
        ENNReal.ofReal
          (∑ k ∈ Finset.range (pepinLoop2ItersAt F T k₀ i ω),
            (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ)) ≤
          ∑' k : ℕ, (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ≥0∞) := by
      intro ω
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ Nat.cast_nonneg _)]
      simp only [ENNReal.ofReal_natCast]
      exact sum_le_tsum (Finset.range (pepinLoop2ItersAt F T k₀ i ω))
    calc ∫⁻ ω, ENNReal.ofReal
            (∑ k ∈ Finset.range (pepinLoop2ItersAt F T k₀ i ω),
              (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ)) ∂P
        ≤ ∫⁻ ω, ∑' k : ℕ,
            (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ≥0∞) ∂P :=
          lintegral_mono hle_tsum
      _ = ∑' k : ℕ, ∫⁻ ω,
            (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ≥0∞) ∂P :=
          lintegral_tsum fun k ↦
            (measurable_from_top.comp (measurable_gridCard_afterLoop1_add F T k₀ i k)).aemeasurable
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k * T) :=
          tsum_le_tsum fun k ↦ lintegral_gridCard_afterLoop1_add_le F hcons hT k₀ i k
      _ = ENNReal.ofReal (2 * T) * ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ = ENNReal.ofReal (4 * T) := by
          rw [tsum_ofReal_half_pow, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hae : ∀ᵐ ω ∂P,
      ENNReal.ofReal (pepinWork F T k₀ ω) ≤
        ENNReal.ofReal ((2 * (F.length : ℝ) * (n : ℝ) + ((n : ℝ) + (k₀ : ℝ))) * T) +
          ∑ i : Fin F.length, ENNReal.ofReal
            (∑ k ∈ Finset.range (pepinLoop2ItersAt F T k₀ i ω),
              (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ)) := by
    filter_upwards [ae_goodEvent n F.length k₀] with ω hω
    have h1 : (∑ i : Fin F.length, (gridCard F i.1 (pepinLevel F T k₀ i.1 ω) ω : ℝ) * n) ≤
        (F.length : ℝ) * (n : ℝ) * T := by
      calc ∑ i : Fin F.length, (gridCard F i.1 (pepinLevel F T k₀ i.1 ω) ω : ℝ) * n
          ≤ ∑ _i : Fin F.length, T * (n : ℝ) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right
              (gridCard_pepinLevel_le F hT.le k₀ i.1 (le_of_lt i.2) hω) (Nat.cast_nonneg _)
        _ = (F.length : ℝ) * (n : ℝ) * T := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h2 : (pepinLoop1Iters F T k₀ ω : ℝ) * T ≤ ((n : ℝ) + (k₀ : ℝ)) * T := by
      gcongr
      exact_mod_cast pepinLoop1Iters_le F hT1 k₀ ω
    have h4 : (∑ i : Fin F.length,
          (gridCard F (i.1 + 1) (pepinLevel F T k₀ (i.1 + 1) ω) ω : ℝ) * n) ≤
        (F.length : ℝ) * (n : ℝ) * T := by
      calc ∑ i : Fin F.length,
            (gridCard F (i.1 + 1) (pepinLevel F T k₀ (i.1 + 1) ω) ω : ℝ) * n
          ≤ ∑ _i : Fin F.length, T * (n : ℝ) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right
              (gridCard_pepinLevel_le F hT.le k₀ (i.1 + 1) i.2 hω) (Nat.cast_nonneg _)
        _ = (F.length : ℝ) * (n : ℝ) * T := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
      Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (by positivity)
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold pepinWork
    linarith
  calc ∫⁻ ω, ENNReal.ofReal (pepinWork F T k₀ ω) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal ((2 * (F.length : ℝ) * (n : ℝ) + ((n : ℝ) + (k₀ : ℝ))) * T) +
          ∑ i : Fin F.length, ENNReal.ofReal
            (∑ k ∈ Finset.range (pepinLoop2ItersAt F T k₀ i ω),
              (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ))) ∂P :=
        lintegral_mono_ae hae
    _ = ENNReal.ofReal ((2 * (F.length : ℝ) * (n : ℝ) + ((n : ℝ) + (k₀ : ℝ))) * T) +
          ∑ i : Fin F.length, ∫⁻ ω, ENNReal.ofReal
            (∑ k ∈ Finset.range (pepinLoop2ItersAt F T k₀ i ω),
              (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ)) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum
            (f := fun (i : Fin F.length) ω ↦ ENNReal.ofReal
              (∑ k ∈ Finset.range (pepinLoop2ItersAt F T k₀ i ω),
                (gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω : ℝ))) _
            (fun i _ ↦ ENNReal.measurable_ofReal.comp (measurable_loop2SumAt F T k₀ i))]
    _ ≤ ENNReal.ofReal ((2 * (F.length : ℝ) * (n : ℝ) + ((n : ℝ) + (k₀ : ℝ))) * T) +
          ∑ _i : Fin F.length, ENNReal.ofReal (4 * T) := by
        gcongr with i _
        exact hterm3 i
    _ = ENNReal.ofReal
          ((2 * (F.length : ℝ) * (n : ℝ) + ((n : ℝ) + (k₀ : ℝ)) + 4 * (F.length : ℝ)) * T) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Total operation cost `pepinWork` is integrable under `pepinMeasure` whenever `1 < T` and all
cubes of `F` are consistent. -/
theorem integrable_pepinWork {n : ℕ} (F : DNF (Fin n))
    (hcons : ∀ c ∈ F, c.consistent = true) {T : ℝ} (hT1 : 1 < T) (k₀ : ℕ) :
    Integrable (pepinWork F T k₀) (pepinMeasure n F.length k₀) := by
  refine ⟨(measurable_pepinWork F T k₀).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun ω ↦ pepinWork_nonneg F (by linarith) k₀ ω)]
  exact lt_of_le_of_lt (lintegral_pepinWork_le F hcons hT1 k₀) ENNReal.ofReal_lt_top

/-- Concrete expected operation-count bound for Algorithm 5 (`main.tex:476-480, 528-533`):
`𝔼[pepinWork] ≤ (2 * m * n + (n + k₀) + 4 * m) * T`. -/
theorem pepin_expected_work_le {n : ℕ} (F : DNF (Fin n))
    (hcons : ∀ c ∈ F, c.consistent = true) {T : ℝ} (hT1 : 1 < T) (k₀ : ℕ) :
    ∫ ω, pepinWork F T k₀ ω ∂(pepinMeasure n F.length k₀) ≤
      (2 * (F.length : ℝ) * (n : ℝ) + ((n : ℝ) + (k₀ : ℝ)) + 4 * (F.length : ℝ)) * T := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω ↦ pepinWork_nonneg F (by linarith) k₀ ω)
    (measurable_pepinWork F T k₀).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_pepinWork_le F hcons hT1 k₀)

end Papers.arxiv_2407_19946
