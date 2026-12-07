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

public import Papers.arxiv_2407_19946.RuntimeBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.arxiv_2407_19946.PoissonProcesses
import Papers.arxiv_2407_19946.PoissonTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Main Theorem (`pepin`) and Formalization Counterexamples

Formalization of Theorem 1 (`thm:main`, `main.tex:474-534`) from `arXiv:2407.19946`
("Engineering an Efficient Approximate DNF-Counter"), together with compiling counterexamples
documenting two repairable mathematical discrepancies in the source preprint:

1. **Small-solution-count accuracy boundary (`main.tex:341, 474-480, 500, 511`)**: with literal
   initialization `p₀ = 1` (`k₀ = 0`), Theorem 1 fails whenever `|Sol(F)| = 1` and
   `δ < exp (-1)` (`pepin_literal_accuracy_counterexample`). We prove both sharp repairs:
   - `pepin_accuracy_of_large_sol`: literal `k₀ = 0` under the exact condition
     `pepinThresh ε δ F.length / 4 ≤ |Sol(F)|`;
   - `pepin_accuracy_adaptive_init`: adaptive initial rate `p₀ = 2 ^ pepinInitExp ε δ F.length`,
     holding for every nonempty consistent DNF without any lower bound on `|Sol(F)|`.
2. **Line 364 fresh-Poisson resampling vs. coupled thinning (`main.tex:364, 483-505`)**:
   Algorithm 5 Line 364 draws a fresh `N_i ~ Poisson(t * p / 2)` inside the threshold loop,
   whereas the proof of Theorem 1 couples `X_{j+1}^{(i)}` to `X_j^{(i)}` by binomial thinning.
   We prove `pepin_fresh_coupling_counterexample` and `no_single_grid_coupling_for_fresh_line364`,
   ruling out any single-grid coupling with `|X_1^{(2)}| ~ Poisson(|S₂| / 2)` for literal fresh
   resampling.

## Main definitions

* `Papers.arxiv_2407_19946.pepinInitExp`: adaptive initial exponent `⌈log₂ ⌈Thresh / 4⌉⌉`
  eliminating the small-`|Sol(F)|` boundary failure.
* `Papers.arxiv_2407_19946.singleVarDNF`: single-variable witness `x₀` refuting literal
  Theorem 1 at `k₀ = 0`.
* `Papers.arxiv_2407_19946.freshTwoCubeExecPMF`: exact `(finalLevel, finalCard)` law (with
  levels `≥ 2` collapsed to `2`) for literal fresh-Line-364 execution on two disjoint cubes.

## Main results

* `Papers.arxiv_2407_19946.pepin_accuracy_general`: general `(ε, δ)`-accuracy theorem under
  `Thresh / 4 ≤ 2 ^ k₀ * |Sol(F)|` (giving failure probability `≤ δ / 3 ≤ δ`).
* `Papers.arxiv_2407_19946.pepin_accuracy_of_large_sol`,
  `Papers.arxiv_2407_19946.pepin_accuracy_adaptive_init`: Repair A (`k₀ = 0`) and Repair B
  (adaptive `p₀ = 2 ^ pepinInitExp`) of Theorem 1's accuracy guarantee.
* `Papers.arxiv_2407_19946.pepin_expected_work_asymptotic`,
  `Papers.arxiv_2407_19946.pepin_expected_work_asymptotic_adaptive`: explicit-constant
  `O((1 / ε ^ 2) * m * n * log(1 / δ) * (log(1 / ε) + log(1 / δ) + log m))` expected runtime
  bounds matching Theorem 1 (`main.tex:478`).
* `Papers.arxiv_2407_19946.pepin_literal_accuracy_counterexample`,
  `Papers.arxiv_2407_19946.pepin_fresh_coupling_counterexample`,
  `Papers.arxiv_2407_19946.no_single_grid_coupling_for_fresh_line364`: compiling counterexamples
  under standard Lean axioms.
* `Papers.arxiv_2407_19946.pepin_main_nonvacuity`: joint non-vacuity witness on a non-trivial
  overlapping 2-cube DNF on 10 variables (`|Sol(F)| = 768`).
-/

public section

namespace Papers.arxiv_2407_19946

open Cslib.Logic.PL MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal Nat Topology

/-! ### Accuracy Guarantee of Theorem 1 (`thm:main`, `main.tex:474-527`) -/

private lemma exists_jStar {T S : ℝ} (hT : 0 < T) (hS : 0 < S) (k₀ : ℕ) :
    ∃ j : ℕ, (2 : ℝ) ^ k₀ / (2 : ℝ) ^ j < T / (4 * S) := by
  have hlim : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ k₀ * (1 / 2 : ℝ) ^ j)
      atTop (𝓝 ((2 : ℝ) ^ k₀ * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul _
  rw [mul_zero] at hlim
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds (show 0 < T / (4 * S) by positivity))).exists
  refine ⟨j, ?_⟩
  convert hj using 1
  rw [one_div, inv_pow]
  ring

private lemma succ_le_two_pow (k : ℕ) : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
  have hnat : k + 1 ≤ 2 ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      omega
  exact_mod_cast hnat

private lemma card_solDNF_take_le {n : ℕ} (F : DNF (Fin n)) (i : ℕ) :
    (solDNF n (F.take i)).card ≤ (solDNF n F).card := by
  refine Finset.card_le_card fun s hs ↦ ?_
  rw [mem_solDNF, DNF.eval_eq_true_iff] at hs ⊢
  obtain ⟨c, hc, hev⟩ := hs
  exact ⟨c, List.mem_of_mem_take hc, hev⟩

/-- General accuracy bound of Theorem 1 (`thm:main`, `main.tex:474-527`): under initial rate
`2 ^ k₀` satisfying `Thresh / 4 ≤ 2 ^ k₀ * |Sol(F)|`, Algorithm 5 outputs a value in
`((1 - ε) |Sol(F)|, (1 + ε) |Sol(F)|)` with probability at least `1 - δ / 3` (hence `≥ 1 - δ`). -/
theorem pepin_accuracy_general_third {n : ℕ} (F : DNF (Fin n))
    (hcons : ∀ c ∈ F, c.consistent = true)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {k₀ : ℕ} (hinit : pepinThresh ε δ F.length / 4 ≤ (2 : ℝ) ^ k₀ * ((solDNF n F).card : ℝ)) :
    1 - δ / 3 ≤ (pepinMeasure n F.length k₀).real
      {ω | (1 - ε) * ((solDNF n F).card : ℝ) < pepinOutput F ε δ k₀ ω ∧
           pepinOutput F ε δ k₀ ω < (1 + ε) * ((solDNF n F).card : ℝ)} := by
  classical
  let T := pepinThresh ε δ F.length
  let S := (solDNF n F).card
  let P := pepinMeasure n F.length k₀
  have hT : 0 < T := pepinThresh_pos hε0 hε1 hδ0 hδ1
  have hS_pos : (0 : ℝ) < (S : ℝ) := by
    by_contra hle
    have hS0 : (S : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    have hmul0 : (2 : ℝ) ^ k₀ * (S : ℝ) = 0 := by rw [hS0, mul_zero]
    linarith [hinit]
  have hm_pos : 0 < F.length := by
    by_contra hm0
    have hnil : F = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hemp : solDNF n F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦ by
      rw [hnil, mem_solDNF, DNF.eval_eq_true_iff] at hs
      obtain ⟨c, hc, _⟩ := hs
      exact List.not_mem_nil hc
    have hS0 : S = 0 := by simp [S, hemp]
    rw [hS0, Nat.cast_zero] at hS_pos
    exact lt_irrefl 0 hS_pos
  have hex := exists_jStar hT hS_pos k₀
  let jStar := Nat.find hex
  have hjStar_spec : (2 : ℝ) ^ k₀ / (2 : ℝ) ^ jStar < T / (4 * (S : ℝ)) := Nat.find_spec hex
  have hjStar_pos : 1 ≤ jStar := by
    by_contra h0
    have heq : jStar = 0 := by omega
    rw [heq, pow_zero, div_one] at hjStar_spec
    have hmul : (2 : ℝ) ^ k₀ * (4 * (S : ℝ)) < T := (lt_div_iff₀ (by positivity)).mp hjStar_spec
    linarith [hinit]
  have hStar_lower : T / (4 * (S : ℝ)) ≤ (2 : ℝ) ^ k₀ / (2 : ℝ) ^ (jStar - 1) := by
    have hnot := Nat.find_min hex (show jStar - 1 < jStar by omega)
    exact not_lt.mp hnot
  have hStar_upper : (2 : ℝ) ^ k₀ / (2 : ℝ) ^ (jStar - 1) < T / (2 * (S : ℝ)) := by
    have hpow : (2 : ℝ) ^ jStar = (2 : ℝ) ^ (jStar - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hjStar_pos]
    rw [hpow] at hjStar_spec
    have h2 : (2 : ℝ) ^ k₀ / (2 : ℝ) ^ (jStar - 1) =
        2 * ((2 : ℝ) ^ k₀ / ((2 : ℝ) ^ (jStar - 1) * 2)) := by
      have hne : (2 : ℝ) ^ (jStar - 1) ≠ 0 := by positivity
      field_simp
    rw [h2]
    have h2' : 2 * (T / (4 * (S : ℝ))) = T / (2 * (S : ℝ)) := by ring
    linarith
  let goodSet : Set (PepinSpace n F.length) :=
    {ω | (1 - ε) * (S : ℝ) < pepinOutput F ε δ k₀ ω ∧
         pepinOutput F ε δ k₀ ω < (1 + ε) * (S : ℝ)}
  have hgood_m : MeasurableSet goodSet := by
    have heq : goodSet =
        pepinOutput F ε δ k₀ ⁻¹' Set.Ioo ((1 - ε) * (S : ℝ)) ((1 + ε) * (S : ℝ)) := rfl
    rw [heq]
    exact (measurable_pepinOutput F ε δ k₀) measurableSet_Ioo
  let A : ℕ → Set (PepinSpace n F.length) := fun j ↦
    {ω | ε * ((S : ℝ) * ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ j)) ≤
      |(gridCard F F.length j ω : ℝ) - (S : ℝ) * ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ j)|}
  let B : Set (PepinSpace n F.length) := {ω | jStar ≤ pepinLevel F T k₀ F.length ω}
  have hsub : goodSetᶜ ⊆ (⋃ j ∈ Finset.range jStar, A j) ∪ B := by
    intro ω hω
    by_cases hB : jStar ≤ pepinLevel F T k₀ F.length ω
    · exact Or.inr hB
    · left
      have hj_lt : pepinLevel F T k₀ F.length ω < jStar := not_le.mp hB
      refine Set.mem_iUnion₂.mpr ⟨pepinLevel F T k₀ F.length ω, Finset.mem_range.mpr hj_lt, ?_⟩
      by_contra hnotA
      have hlt : |(gridCard F F.length (pepinLevel F T k₀ F.length ω) ω : ℝ) -
          (S : ℝ) * ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ (pepinLevel F T k₀ F.length ω))| <
          ε * ((S : ℝ) * ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ (pepinLevel F T k₀ F.length ω))) :=
        not_le.mp hnotA
      rw [abs_lt] at hlt
      set p := (2 : ℝ) ^ k₀ / (2 : ℝ) ^ (pepinLevel F T k₀ F.length ω)
      have hp : 0 < p := by positivity
      have hout : pepinOutput F ε δ k₀ ω =
          (gridCard F F.length (pepinLevel F T k₀ F.length ω) ω : ℝ) / p :=
        pepinOutput_eq F ε δ k₀ ω
      have hmem : ω ∈ goodSet := by
        refine ⟨?_, ?_⟩
        · rw [hout, lt_div_iff₀ hp]
          linarith [hlt.1]
        · rw [hout, div_lt_iff₀ hp]
          linarith [hlt.2]
      exact hω hmem
  -- Bound part 1: `∑ j < jStar, P.real (A j) ≤ δ / 6` (`main.tex:511-517`).
  let r : ℝ := Real.exp (-(ε ^ 2 * T / 12))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ δ / 24 := by
    have hlog : Real.log (24 / δ) ≤ ε ^ 2 * T / 12 := by
      have hL := pepinThresh_ge_left ε δ F.length
      have hε2 : 0 < ε ^ 2 := by positivity
      have h1 := (div_le_iff₀ hε2).mp hL
      linarith
    calc r = Real.exp (-(ε ^ 2 * T / 12)) := rfl
      _ ≤ Real.exp (-Real.log (24 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log (δ / 24)) := by
          congr 1
          rw [Real.log_div (by norm_num) hδ0.ne', Real.log_div hδ0.ne' (by norm_num)]
          ring
      _ = δ / 24 := Real.exp_log (by positivity)
  have hr_half : r < 1 / 2 := by linarith
  have hA_bound : ∀ j ∈ Finset.range jStar, P.real (A j) ≤ 2 * r ^ (jStar - 1 - j + 1) := by
    intro j hj
    have hj_lt : j < jStar := Finset.mem_range.mp hj
    let k := jStar - 1 - j
    let lam : ℝ≥0 := (S : ℝ≥0) * ((2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ j)
    have hlaw : HasLaw (gridCard F F.length j) (poissonMeasure lam) P := by
      have h := gridCard_hasLaw F F.length j k₀
      simpa only [List.take_length] using h
    have hlam_coe : (lam : ℝ) = (S : ℝ) * ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ j) := by
      simp [lam]
    have hlam_pos : 0 < (lam : ℝ) := by rw [hlam_coe]; positivity
    have hch := poisson_chernoff_abs hlaw hlam_pos (x := ε * (lam : ℝ)) (by positivity)
    have hA_eq : A j = {ω | ε * (lam : ℝ) ≤ |(gridCard F F.length j ω : ℝ) - (lam : ℝ)|} := by
      simp only [A, hlam_coe]
    rw [hA_eq]
    have hlam_ge : (k + 1 : ℝ) * (T / 4) ≤ (lam : ℝ) := by
      have hpow_eq : (2 : ℝ) ^ (jStar - 1) = (2 : ℝ) ^ j * (2 : ℝ) ^ k := by
        rw [← pow_add, show j + k = jStar - 1 by omega]
      have hrel : (lam : ℝ) = (2 : ℝ) ^ k * ((S : ℝ) * ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ (jStar - 1))) := by
        rw [hlam_coe, hpow_eq]
        have hne1 : (2 : ℝ) ^ j ≠ 0 := by positivity
        have hne2 : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp
      have hbase : T / 4 ≤ (S : ℝ) * ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ (jStar - 1)) := by
        have h1 := (div_le_iff₀ (show 0 < 4 * (S : ℝ) by positivity)).mp hStar_lower
        linarith [show (2 : ℝ) ^ k₀ / (2 : ℝ) ^ (jStar - 1) * (4 * (S : ℝ)) =
          4 * ((S : ℝ) * ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ (jStar - 1))) by ring]
      calc (k + 1 : ℝ) * (T / 4)
          ≤ (2 : ℝ) ^ k * (T / 4) := mul_le_mul_of_nonneg_right (succ_le_two_pow k) (by positivity)
        _ ≤ (2 : ℝ) ^ k * ((S : ℝ) * ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ (jStar - 1))) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = (lam : ℝ) := hrel.symm
    have hexp_le :
        Real.exp (-((ε * (lam : ℝ)) ^ 2 / (2 * (lam : ℝ) + ε * (lam : ℝ)))) ≤ r ^ (k + 1) := by
      have hpow_r : r ^ (k + 1) = Real.exp (-(((k + 1 : ℕ) : ℝ) * (ε ^ 2 * T / 12))) := by
        dsimp only [r]
        rw [← Real.exp_nat_mul]
        congr 1; ring
      rw [hpow_r, Real.exp_le_exp]
      have hdenom : 2 * (lam : ℝ) + ε * (lam : ℝ) ≤ 3 * (lam : ℝ) := by nlinarith
      have hfrac1 : ε ^ 2 * (lam : ℝ) / 3 ≤
          (ε * (lam : ℝ)) ^ 2 / (2 * (lam : ℝ) + ε * (lam : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [sq_nonneg ε, hlam_pos]
      have hfrac2 : ((k + 1 : ℕ) : ℝ) * (ε ^ 2 * T / 12) ≤ ε ^ 2 * (lam : ℝ) / 3 := by
        push_cast
        have h1 : (k + 1 : ℝ) * (ε ^ 2 * T / 12) = ε ^ 2 * ((k + 1 : ℝ) * (T / 4)) / 3 := by ring
        rw [h1]
        gcongr
      linarith
    exact le_trans hch (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
  have hsumA_le : ∑ j ∈ Finset.range jStar, P.real (A j) ≤ δ / 6 := by
    have hreindex : ∑ j ∈ Finset.range jStar, (2 * r ^ (jStar - 1 - j + 1)) =
        2 * r * ∑ k ∈ Finset.range jStar, r ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ jStar - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        have := Finset.mem_range.mp hj₁
        have := Finset.mem_range.mp hj₂
        omega
      · intro k hk
        refine ⟨jStar - 1 - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), ?_⟩
        have := Finset.mem_range.mp hk
        omega
      · intro j _
        rw [pow_succ']
        ring
    have hgeom : ∑ k ∈ Finset.range jStar, r ^ k ≤ 2 := by
      rw [geom_sum_eq (ne_of_lt (by linarith : r < 1))]
      have hnum : 1 - r ^ jStar ≤ 1 := by linarith [pow_nonneg hr_pos.le jStar]
      have hden : 1 / 2 < 1 - r := by linarith
      rw [show (r ^ jStar - 1) / (r - 1) = (1 - r ^ jStar) / (1 - r) by
        have hne : r - 1 ≠ 0 := by linarith
        have hne' : 1 - r ≠ 0 := by linarith
        field_simp; ring]
      rw [div_le_iff₀ (by linarith)]
      linarith
    calc ∑ j ∈ Finset.range jStar, P.real (A j)
        ≤ ∑ j ∈ Finset.range jStar, (2 * r ^ (jStar - 1 - j + 1)) := Finset.sum_le_sum hA_bound
      _ = 2 * r * ∑ k ∈ Finset.range jStar, r ^ k := hreindex
      _ ≤ 2 * r * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 4 * r := by ring
      _ ≤ 4 * (δ / 24) := by linarith
      _ = δ / 6 := by ring
  -- Bound part 2: `P.real B ≤ δ / 6` (`main.tex:519-526`).
  have hB_le : P.real B ≤ δ / 6 := by
    have hB_sub : B ⊆ ⋃ i : Fin F.length,
        {ω | T ≤ (gridCard F (i.1 + 1) (jStar - 1) ω : ℝ)} := by
      intro ω hω
      obtain ⟨i, hi⟩ := pepinLevel_ge_subset_iUnion F hcons hT k₀ jStar hjStar_pos hStar_upper hω
      exact Set.mem_iUnion.mpr ⟨i, hi.le⟩
    have htermB : ∀ i : Fin F.length,
        P.real {ω | T ≤ (gridCard F (i.1 + 1) (jStar - 1) ω : ℝ)} ≤ δ / (6 * (F.length : ℝ)) := by
      intro i
      let lam_i : ℝ≥0 :=
        ((solDNF n (F.take (i.1 + 1))).card : ℝ≥0) * ((2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ (jStar - 1))
      have hlaw_i : HasLaw (gridCard F (i.1 + 1) (jStar - 1)) (poissonMeasure lam_i) P :=
        gridCard_hasLaw F (i.1 + 1) (jStar - 1) k₀
      have hlam_lt : (lam_i : ℝ) < T / 2 := by
        have hcard_le : ((solDNF n (F.take (i.1 + 1))).card : ℝ) ≤ (S : ℝ) :=
          Nat.cast_le.mpr (card_solDNF_take_le F (i.1 + 1))
        have h1 : (lam_i : ℝ) ≤ (S : ℝ) * ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ (jStar - 1)) := by
          simp only [lam_i, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_pow,
            NNReal.coe_ofNat]
          gcongr
        have h2 : (S : ℝ) * ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ (jStar - 1)) < T / 2 := by
          have := mul_lt_mul_of_pos_left hStar_upper hS_pos
          have heq : (S : ℝ) * (T / (2 * (S : ℝ))) = T / 2 := by
            have hne : (S : ℝ) ≠ 0 := hS_pos.ne'
            field_simp
          linarith
        linarith
      let x_i : ℝ := T - (lam_i : ℝ)
      have hx_gt : T / 2 < x_i := by dsimp only [x_i]; linarith
      have hx_pos : 0 < x_i := by linarith
      have hset_eq : {ω | T ≤ (gridCard F (i.1 + 1) (jStar - 1) ω : ℝ)} =
          {ω | (lam_i : ℝ) + x_i ≤ (gridCard F (i.1 + 1) (jStar - 1) ω : ℝ)} := by
        ext ω; simp only [Set.mem_ofPred_eq, x_i, add_sub_cancel]
      rw [hset_eq]
      have hu := poisson_upper_tail_le_nonneg hlaw_i hx_pos
      have hexp1 : Real.exp (-(x_i ^ 2 / (2 * (lam_i : ℝ) + x_i))) ≤ Real.exp (-(T / 6)) := by
        rw [Real.exp_le_exp]
        have hden_pos : 0 < 2 * (lam_i : ℝ) + x_i := by positivity
        have hden_lt : 2 * (lam_i : ℝ) + x_i < 3 * T / 2 := by
          have : 2 * (lam_i : ℝ) + x_i = T + (lam_i : ℝ) := by dsimp only [x_i]; ring
          linarith
        have hfrac : T / 6 ≤ x_i ^ 2 / (2 * (lam_i : ℝ) + x_i) := by
          rw [div_le_div_iff₀ (by norm_num) hden_pos]
          nlinarith
        linarith
      have hexp2 : Real.exp (-(T / 6)) ≤ δ / (6 * (F.length : ℝ)) := by
        have hR := pepinThresh_ge_right ε δ F.length
        have hlog : Real.log (6 * (F.length : ℝ) / δ) ≤ T / 6 := by
          have hm_r : (0 : ℝ) < (F.length : ℝ) := Nat.cast_pos.mpr hm_pos
          have heq : Real.log (6 * (F.length : ℝ) / δ) =
              Real.log (6 / δ) + Real.log (F.length : ℝ) := by
            rw [show 6 * (F.length : ℝ) / δ = (6 / δ) * (F.length : ℝ) by ring,
              Real.log_mul (by positivity) hm_r.ne']
          linarith
        calc Real.exp (-(T / 6))
            ≤ Real.exp (-Real.log (6 * (F.length : ℝ) / δ)) := Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (Real.log (δ / (6 * (F.length : ℝ)))) := by
              congr 1
              have hm_r : (0 : ℝ) < (F.length : ℝ) := Nat.cast_pos.mpr hm_pos
              rw [Real.log_div (by positivity) hδ0.ne', Real.log_div hδ0.ne' (by positivity)]
              ring
          _ = δ / (6 * (F.length : ℝ)) := Real.exp_log (by positivity)
      exact le_trans hu (le_trans hexp1 hexp2)
    calc P.real B
        ≤ P.real (⋃ i : Fin F.length, {ω | T ≤ (gridCard F (i.1 + 1) (jStar - 1) ω : ℝ)}) :=
          measureReal_mono hB_sub
      _ ≤ ∑ i : Fin F.length, P.real {ω | T ≤ (gridCard F (i.1 + 1) (jStar - 1) ω : ℝ)} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin F.length, (δ / (6 * (F.length : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ htermB i
      _ = δ / 6 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hm_ne : (F.length : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
          field_simp
  -- Combine union bounds for `goodSetᶜ`.
  have hcompl_le : P.real goodSetᶜ ≤ δ / 3 := by
    calc P.real goodSetᶜ
        ≤ P.real ((⋃ j ∈ Finset.range jStar, A j) ∪ B) := measureReal_mono hsub
      _ ≤ P.real (⋃ j ∈ Finset.range jStar, A j) + P.real B := measureReal_union_le _ _
      _ ≤ (∑ j ∈ Finset.range jStar, P.real (A j)) + P.real B := by
          gcongr
          exact measureReal_biUnion_finset_le _ _
      _ ≤ δ / 6 + δ / 6 := add_le_add hsumA_le hB_le
      _ = δ / 3 := by ring
  have hprob_compl : P.real goodSetᶜ = 1 - P.real goodSet := by
    rw [probReal_compl_eq_one_sub hgood_m]
  linarith

/-- General accuracy bound of Theorem 1 (`thm:main`, `main.tex:474-527`) with probability at least
`1 - δ`. -/
theorem pepin_accuracy_general {n : ℕ} (F : DNF (Fin n))
    (hcons : ∀ c ∈ F, c.consistent = true)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {k₀ : ℕ} (hinit : pepinThresh ε δ F.length / 4 ≤ (2 : ℝ) ^ k₀ * ((solDNF n F).card : ℝ)) :
    1 - δ ≤ (pepinMeasure n F.length k₀).real
      {ω | (1 - ε) * ((solDNF n F).card : ℝ) < pepinOutput F ε δ k₀ ω ∧
           pepinOutput F ε δ k₀ ω < (1 + ε) * ((solDNF n F).card : ℝ)} := by
  linarith [pepin_accuracy_general_third F hcons hε0 hε1 hδ0 hδ1 hinit]

/-- Theorem 1 Accuracy — Repair A (literal initial probability `p₀ = 1`, i.e. `k₀ = 0`, under the
exact missing hypothesis `Thresh / 4 ≤ |Sol(F)|`). -/
theorem pepin_accuracy_of_large_sol {n : ℕ} (F : DNF (Fin n))
    (hcons : ∀ c ∈ F, c.consistent = true)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsol : pepinThresh ε δ F.length / 4 ≤ ((solDNF n F).card : ℝ)) :
    1 - δ ≤ (pepinMeasure n F.length 0).real
      {ω | (1 - ε) * ((solDNF n F).card : ℝ) < pepinOutput F ε δ 0 ω ∧
           pepinOutput F ε δ 0 ω < (1 + ε) * ((solDNF n F).card : ℝ)} :=
  pepin_accuracy_general F hcons hε0 hε1 hδ0 hδ1 (by simpa using hsol)

/-- Adaptive initial exponent `k₀ = ⌈log₂ ⌈Thresh / 4⌉⌉` ensuring `Thresh / 4 ≤ 2 ^ k₀` so that
Theorem 1 holds for every satisfiable consistent DNF without a lower bound on `|Sol(F)|`. -/
noncomputable def pepinInitExp (ε δ : ℝ) (m : ℕ) : ℕ :=
  Nat.clog 2 ⌈pepinThresh ε δ m / 4⌉₊

/-- Theorem 1 Accuracy — Repair B (adaptive initial rate `p₀ = 2 ^ pepinInitExp ε δ F.length`):
holds for EVERY nonempty consistent DNF `F` with zero lower bound on `|Sol(F)|`. -/
theorem pepin_accuracy_adaptive_init {n : ℕ} (F : DNF (Fin n))
    (hF : F ≠ []) (hcons : ∀ c ∈ F, c.consistent = true)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (pepinMeasure n F.length (pepinInitExp ε δ F.length)).real
      {ω | (1 - ε) * ((solDNF n F).card : ℝ) <
             pepinOutput F ε δ (pepinInitExp ε δ F.length) ω ∧
           pepinOutput F ε δ (pepinInitExp ε δ F.length) ω <
             (1 + ε) * ((solDNF n F).card : ℝ)} := by
  have hS_ge1 : (1 : ℝ) ≤ ((solDNF n F).card : ℝ) := by
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hF
    have hne := solCube_nonempty_of_consistent (hcons c (List.mem_cons_self ..))
    have hsub := solCube_subset_solDNF (n := n) (List.mem_cons_self (a := c) (l := cs))
    have hpos : 0 < (solDNF n (c :: cs)).card := Finset.card_pos.mpr (hne.mono hsub)
    exact_mod_cast hpos
  have hpow : pepinThresh ε δ F.length / 4 ≤ (2 : ℝ) ^ (pepinInitExp ε δ F.length) := by
    have h1 : pepinThresh ε δ F.length / 4 ≤ (⌈pepinThresh ε δ F.length / 4⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈pepinThresh ε δ F.length / 4⌉₊ : ℝ) ≤
        (2 : ℝ) ^ (Nat.clog 2 ⌈pepinThresh ε δ F.length / 4⌉₊) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _
    exact le_trans h1 h2
  refine pepin_accuracy_general F hcons hε0 hε1 hδ0 hδ1 ?_
  calc pepinThresh ε δ F.length / 4
      ≤ (2 : ℝ) ^ (pepinInitExp ε δ F.length) := hpow
    _ = (2 : ℝ) ^ (pepinInitExp ε δ F.length) * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ) ^ (pepinInitExp ε δ F.length) * ((solDNF n F).card : ℝ) :=
        mul_le_mul_of_nonneg_left hS_ge1 (by positivity)

/-! ### Asymptotic Expected Runtime Bound (`main.tex:476-480, 528-533`) -/

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.exp_one_gt_d9]

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog : 1 < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact he
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

private lemma log_le_logb_two {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ Real.logb 2 x := by
  rw [Real.logb]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [le_div_iff₀ hlog2_pos]
  nlinarith [log_two_lt_one]

private lemma logb_two_le_two_mul {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ 2 * x := by
  rw [Real.logb]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2_pos]
  have hle : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
  nlinarith [half_lt_log_two]

private lemma pepinThresh_le_asymptotic {ε δ : ℝ} {m : ℕ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hm : 1 ≤ m) :
    pepinThresh ε δ m ≤
      72 * (1 / ε ^ 2) * (Real.logb 2 (1 / δ) + Real.logb 2 (m : ℝ)) := by
  have hLδ_ge1 : 1 ≤ Real.logb 2 (1 / δ) := by
    have h2le : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (1 / δ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2le
  have hLm_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
  have hεinv_ge1 : 1 ≤ 1 / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hlog24 : Real.logb 2 24 ≤ 5 := by
    calc Real.logb 2 24 ≤ Real.logb 2 (2 ^ (5 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = 5 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have hlog6 : Real.logb 2 6 ≤ 3 := by
    calc Real.logb 2 6 ≤ Real.logb 2 (2 ^ (3 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = 3 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have hleft : 12 * Real.log (24 / δ) / ε ^ 2 ≤
      72 * (1 / ε ^ 2) * (Real.logb 2 (1 / δ) + Real.logb 2 (m : ℝ)) := by
    have h24ge1 : 1 ≤ 24 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have h1 : Real.log (24 / δ) ≤ 6 * Real.logb 2 (1 / δ) := by
      calc Real.log (24 / δ) ≤ Real.logb 2 (24 / δ) := log_le_logb_two h24ge1
        _ = Real.logb 2 24 + Real.logb 2 (1 / δ) := by
            rw [show 24 / δ = 24 * (1 / δ) by ring, Real.logb_mul (by norm_num) (by positivity)]
        _ ≤ 5 + Real.logb 2 (1 / δ) := by linarith
        _ ≤ 6 * Real.logb 2 (1 / δ) := by linarith
    have h2 : 12 * Real.log (24 / δ) / ε ^ 2 = 12 * (1 / ε ^ 2) * Real.log (24 / δ) := by ring
    rw [h2]
    have h3 : 12 * (1 / ε ^ 2) * Real.log (24 / δ) ≤ 12 * (1 / ε ^ 2) * (6 * Real.logb 2 (1 / δ)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith [show (0 : ℝ) ≤ 1 / ε ^ 2 by positivity]
  have hright : 6 * (Real.log (6 / δ) + Real.log (m : ℝ)) ≤
      72 * (1 / ε ^ 2) * (Real.logb 2 (1 / δ) + Real.logb 2 (m : ℝ)) := by
    have h6ge1 : 1 ≤ 6 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have h1 : Real.log (6 / δ) ≤ 4 * Real.logb 2 (1 / δ) := by
      calc Real.log (6 / δ) ≤ Real.logb 2 (6 / δ) := log_le_logb_two h6ge1
        _ = Real.logb 2 6 + Real.logb 2 (1 / δ) := by
            rw [show 6 / δ = 6 * (1 / δ) by ring, Real.logb_mul (by norm_num) (by positivity)]
        _ ≤ 3 + Real.logb 2 (1 / δ) := by linarith
        _ ≤ 4 * Real.logb 2 (1 / δ) := by linarith
    have h2 : Real.log (m : ℝ) ≤ Real.logb 2 (m : ℝ) := log_le_logb_two (by exact_mod_cast hm)
    have h3 : 6 * (Real.log (6 / δ) + Real.log (m : ℝ)) ≤
        24 * (Real.logb 2 (1 / δ) + Real.logb 2 (m : ℝ)) := by linarith
    nlinarith [show (0 : ℝ) ≤ Real.logb 2 (1 / δ) + Real.logb 2 (m : ℝ) by linarith]
  exact pepinThresh_le hleft hright

/-- Theorem 1 Expected Time (`thm:main`, `main.tex:476-480, 528-533`) for `k₀ = 0`:
explicit-constant `O((1/ε²) m n log(1/δ) (log(1/ε) + log(1/δ) + log m))` bound. -/
theorem pepin_expected_work_asymptotic {n : ℕ} (F : DNF (Fin n))
    (hF : F ≠ []) (hn : 1 ≤ n) (hcons : ∀ c ∈ F, c.consistent = true)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∫ ω, pepinWork F (pepinThresh ε δ F.length) 0 ω ∂(pepinMeasure n F.length 0) ≤
      504 * ((1 / ε ^ 2) * (F.length : ℝ) * (n : ℝ) * Real.logb 2 (1 / δ) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ))) := by
  have hδ1 : δ < 1 := by linarith
  have hT1 : 1 < pepinThresh ε δ F.length := by
    linarith [pepinThresh_gt_36 (m := F.length) hε0 hε1 hδ0 hδ1]
  have hm : 1 ≤ F.length := List.length_pos_iff.mpr hF
  have hm_r : (1 : ℝ) ≤ (F.length : ℝ) := by exact_mod_cast hm
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLδ_ge1 : 1 ≤ Real.logb 2 (1 / δ) := by
    have h2le : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (1 / δ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2le
  have hLε_nn : 0 ≤ Real.logb 2 (1 / ε) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
  have hLm_nn : 0 ≤ Real.logb 2 (F.length : ℝ) := Real.logb_nonneg (by norm_num) hm_r
  have hbase := pepin_expected_work_le F hcons hT1 0
  have hT_le := pepinThresh_le_asymptotic hε0 hε1 hδ0 hδhalf hm
  have hpref : 2 * (F.length : ℝ) * (n : ℝ) + ((n : ℝ) + (0 : ℕ)) + 4 * (F.length : ℝ) ≤
      7 * (F.length : ℝ) * (n : ℝ) := by
    rw [Nat.cast_zero, add_zero]
    nlinarith
  have hlog_prod : Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ) ≤
      Real.logb 2 (1 / δ) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ)) := by
    nlinarith
  calc ∫ ω, pepinWork F (pepinThresh ε δ F.length) 0 ω ∂(pepinMeasure n F.length 0)
      ≤ (2 * (F.length : ℝ) * (n : ℝ) + ((n : ℝ) + (0 : ℕ)) + 4 * (F.length : ℝ)) *
          pepinThresh ε δ F.length := hbase
    _ ≤ (7 * (F.length : ℝ) * (n : ℝ)) *
          (72 * (1 / ε ^ 2) * (Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ))) :=
        mul_le_mul hpref hT_le (by linarith) (by positivity)
    _ ≤ (7 * (F.length : ℝ) * (n : ℝ)) *
          (72 * (1 / ε ^ 2) * (Real.logb 2 (1 / δ) *
            (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ)))) := by
        gcongr
    _ = 504 * ((1 / ε ^ 2) * (F.length : ℝ) * (n : ℝ) * Real.logb 2 (1 / δ) *
          (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ))) := by ring

/-- Theorem 1 Expected Time (`thm:main`, `main.tex:476-480, 528-533`) with adaptive initialization
`k₀ = pepinInitExp ε δ F.length`: preserves the exact asymptotic expected runtime bound while
removing the small-`|Sol(F)|` accuracy restriction. -/
theorem pepin_expected_work_asymptotic_adaptive {n : ℕ} (F : DNF (Fin n))
    (hF : F ≠ []) (hn : 1 ≤ n) (hcons : ∀ c ∈ F, c.consistent = true)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∫ ω, pepinWork F (pepinThresh ε δ F.length) (pepinInitExp ε δ F.length) ω
        ∂(pepinMeasure n F.length (pepinInitExp ε δ F.length)) ≤
      2600 * ((1 / ε ^ 2) * (F.length : ℝ) * (n : ℝ) * Real.logb 2 (1 / δ) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ))) := by
  have hδ1 : δ < 1 := by linarith
  have hT36 : 36 < pepinThresh ε δ F.length := pepinThresh_gt_36 hε0 hε1 hδ0 hδ1
  have hT1 : 1 < pepinThresh ε δ F.length := by linarith
  have hm : 1 ≤ F.length := List.length_pos_iff.mpr hF
  have hm_r : (1 : ℝ) ≤ (F.length : ℝ) := by exact_mod_cast hm
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLδ_ge1 : 1 ≤ Real.logb 2 (1 / δ) := by
    have h2le : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (1 / δ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2le
  have hLε_nn : 0 ≤ Real.logb 2 (1 / ε) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
  have hLm_nn : 0 ≤ Real.logb 2 (F.length : ℝ) := Real.logb_nonneg (by norm_num) hm_r
  have hT_le := pepinThresh_le_asymptotic hε0 hε1 hδ0 hδhalf hm
  -- Bound `k₀ = pepinInitExp ε δ F.length ≤ 9 * (L_ε + L_δ + L_m)`.
  have hk₀_le : (pepinInitExp ε δ F.length : ℝ) ≤
      9 * (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ)) := by
    set c := ⌈pepinThresh ε δ F.length / 4⌉₊
    have hc_ge1 : 1 ≤ c := by
      have : (0 : ℝ) < pepinThresh ε δ F.length / 4 := by linarith
      exact Nat.ceil_pos.mpr this
    have hk_le_log : (pepinInitExp ε δ F.length : ℝ) ≤ Real.logb 2 (c : ℝ) + 1 := by
      have hclog : pepinInitExp ε δ F.length = Nat.clog 2 c := rfl
      rw [hclog]
      by_cases hc1 : c = 1
      · simp [hc1]
      · have hpos_clog : 1 ≤ Nat.clog 2 c := by
          by_contra h0
          have heq : Nat.clog 2 c = 0 := by omega
          have hle1 : c ≤ 2 ^ 0 := heq ▸ Nat.le_pow_clog (by norm_num : 1 < 2) c
          omega
        have hlt : 2 ^ (Nat.clog 2 c - 1) < c :=
          Nat.pow_pred_clog_lt_self (b := 2) (by omega)
        have hpow_le : (2 : ℝ) ^ (Nat.clog 2 c - 1) ≤ (c : ℝ) := by exact_mod_cast hlt.le
        have hlog_le : ((Nat.clog 2 c - 1 : ℕ) : ℝ) ≤ Real.logb 2 (c : ℝ) := by
          calc ((Nat.clog 2 c - 1 : ℕ) : ℝ)
              = Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 c - 1)) := by
                rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
            _ ≤ Real.logb 2 (c : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_le
        have hcast : ((Nat.clog 2 c : ℕ) : ℝ) = ((Nat.clog 2 c - 1 : ℕ) : ℝ) + 1 := by
          have : Nat.clog 2 c = (Nat.clog 2 c - 1) + 1 := (Nat.sub_add_cancel hpos_clog).symm
          conv_lhs => rw [this]
          push_cast; rfl
        linarith
    have hc_le : (c : ℝ) ≤ 128 * (1 / ε ^ 2) * (1 / δ) * (F.length : ℝ) := by
      have hceil_lt : (c : ℝ) < pepinThresh ε δ F.length / 4 + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      have hLδ_le : Real.logb 2 (1 / δ) ≤ 2 * (1 / δ) := logb_two_le_two_mul (by positivity)
      have hLm_le : Real.logb 2 (F.length : ℝ) ≤ 2 * (F.length : ℝ) :=
        logb_two_le_two_mul (by linarith)
      have hsum_le : Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ) ≤
          4 * ((1 / δ) * (F.length : ℝ)) := by
        have h1δ : 2 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
        nlinarith
      have hε2_ge1 : 1 ≤ 1 / ε ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      have h1δ : 2 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
      calc (c : ℝ) ≤ pepinThresh ε δ F.length / 4 + 1 := hceil_lt.le
        _ ≤ 18 * (1 / ε ^ 2) * (Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ)) + 1 := by
            linarith
        _ ≤ 18 * (1 / ε ^ 2) * (4 * ((1 / δ) * (F.length : ℝ))) + 1 := by
            gcongr
        _ ≤ 128 * (1 / ε ^ 2) * (1 / δ) * (F.length : ℝ) := by nlinarith
    have hlogc : Real.logb 2 (c : ℝ) ≤
        7 + 2 * Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ) := by
      have hlog128 : Real.logb 2 128 = 7 := by
        rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        norm_num
      have hlog_eps : Real.logb 2 (1 / ε ^ 2) = 2 * Real.logb 2 (1 / ε) := by
        rw [show 1 / ε ^ 2 = (1 / ε) ^ (2 : ℕ) by ring, Real.logb_pow]
        norm_num
      calc Real.logb 2 (c : ℝ)
          ≤ Real.logb 2 (128 * (1 / ε ^ 2) * (1 / δ) * (F.length : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hc_ge1) hc_le
        _ = Real.logb 2 128 + Real.logb 2 (1 / ε ^ 2) + Real.logb 2 (1 / δ) +
              Real.logb 2 (F.length : ℝ) := by
            rw [Real.logb_mul (by positivity) (by positivity),
              Real.logb_mul (by positivity) (by positivity),
              Real.logb_mul (by positivity) (by positivity)]
        _ = 7 + 2 * Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ) := by
            rw [hlog128, hlog_eps]
    linarith
  -- Combine `(2 m n + n + 4 m) * T` and `k₀ * T`.
  have hbase := pepin_expected_work_le F hcons hT1 (pepinInitExp ε δ F.length)
  have h1 : (2 * (F.length : ℝ) * (n : ℝ) + (n : ℝ) + 4 * (F.length : ℝ)) *
      pepinThresh ε δ F.length ≤
      504 * ((1 / ε ^ 2) * (F.length : ℝ) * (n : ℝ) * Real.logb 2 (1 / δ) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ))) := by
    have hpref : 2 * (F.length : ℝ) * (n : ℝ) + (n : ℝ) + 4 * (F.length : ℝ) ≤
        7 * (F.length : ℝ) * (n : ℝ) := by nlinarith
    have hlog_prod : Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ) ≤
        Real.logb 2 (1 / δ) *
          (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ)) := by nlinarith
    calc (2 * (F.length : ℝ) * (n : ℝ) + (n : ℝ) + 4 * (F.length : ℝ)) *
            pepinThresh ε δ F.length
        ≤ (7 * (F.length : ℝ) * (n : ℝ)) *
            (72 * (1 / ε ^ 2) * (Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ))) :=
          mul_le_mul hpref hT_le (by linarith) (by positivity)
      _ ≤ (7 * (F.length : ℝ) * (n : ℝ)) *
            (72 * (1 / ε ^ 2) * (Real.logb 2 (1 / δ) *
              (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ)))) := by
          gcongr
      _ = 504 * ((1 / ε ^ 2) * (F.length : ℝ) * (n : ℝ) * Real.logb 2 (1 / δ) *
            (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ))) := by ring
  have h2 : (pepinInitExp ε δ F.length : ℝ) * pepinThresh ε δ F.length ≤
      1944 * ((1 / ε ^ 2) * (F.length : ℝ) * (n : ℝ) * Real.logb 2 (1 / δ) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ))) := by
    have hLm_le : Real.logb 2 (F.length : ℝ) ≤ 2 * (F.length : ℝ) :=
      logb_two_le_two_mul (by linarith)
    have hsum_le : Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ) ≤
        3 * (F.length : ℝ) * (n : ℝ) * Real.logb 2 (1 / δ) := by
      have hmn : (F.length : ℝ) ≤ (F.length : ℝ) * (n : ℝ) := by nlinarith
      nlinarith
    calc (pepinInitExp ε δ F.length : ℝ) * pepinThresh ε δ F.length
        ≤ (9 * (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ))) *
            (72 * (1 / ε ^ 2) * (Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ))) :=
          mul_le_mul hk₀_le hT_le (by linarith) (by positivity)
      _ ≤ (9 * (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ))) *
            (72 * (1 / ε ^ 2) * (3 * (F.length : ℝ) * (n : ℝ) * Real.logb 2 (1 / δ))) := by
          gcongr
      _ = 1944 * ((1 / ε ^ 2) * (F.length : ℝ) * (n : ℝ) * Real.logb 2 (1 / δ) *
            (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ))) := by ring
  have hpos_rhs : 0 ≤ (1 / ε ^ 2) * (F.length : ℝ) * (n : ℝ) * Real.logb 2 (1 / δ) *
      (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ)) := by
    have : 0 ≤ Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (F.length : ℝ) := by
      linarith
    positivity
  linarith

/-! ### Formalization Note 1: Counterexample to literal Theorem 1 (`k₀ = 0`, small `|Sol(F)|`) -/

/-- Single-variable, single-cube DNF `x₀` on `n = 1` variable (`|Sol(F)| = 1`). -/
def singleVarDNF : DNF (Fin 1) := [[(0, true)]]

/-- Every cube of `singleVarDNF` is consistent. -/
theorem singleVarDNF_consistent : ∀ c ∈ singleVarDNF, c.consistent = true := by
  intro c hc
  simp only [singleVarDNF, List.mem_singleton] at hc
  subst hc
  decide

/-- `singleVarDNF` has exactly one satisfying assignment. -/
theorem card_solDNF_singleVarDNF : (solDNF 1 singleVarDNF).card = 1 := by
  have heq : solDNF 1 singleVarDNF = {fun _ : Fin 1 ↦ true} := by
    ext s
    simp only [mem_solDNF, singleVarDNF, DNF.eval_eq_true_iff, List.mem_singleton,
      exists_eq_left, Term.eval, List.all_cons, List.all_nil, Bool.and_true,
      Finset.mem_singleton]
    constructor
    · intro h; funext i; fin_cases i; exact h
    · intro h; subst h; rfl
  rw [heq, Finset.card_singleton]

/-- Counterexample to literal Theorem 1 (`main.tex:341, 474-480`): with literal initialization
`p₀ = 1` (`k₀ = 0`) on `singleVarDNF` (`|Sol(F)| = 1`), for EVERY `ε ∈ (0, 1]` and EVERY
`δ ∈ (0, exp (-1))` (including the benchmark value `δ = 0.36 < 0.3679`), the event
`N₁ = 0` occurs with probability `exp (-1) > δ` and causes Algorithm 5 to output `0`, so the
success probability is strictly less than `1 - δ`. -/
theorem pepin_literal_accuracy_counterexample {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδlt : δ < Real.exp (-1)) :
    (pepinMeasure 1 singleVarDNF.length 0).real
      {ω | (1 - ε) * ((solDNF 1 singleVarDNF).card : ℝ) < pepinOutput singleVarDNF ε δ 0 ω ∧
           pepinOutput singleVarDNF ε δ 0 ω <
             (1 + ε) * ((solDNF 1 singleVarDNF).card : ℝ)} < 1 - δ := by
  have hδ1 : δ < 1 := lt_trans hδlt (by rw [Real.exp_lt_one_iff]; norm_num)
  let T := pepinThresh ε δ singleVarDNF.length
  let P := pepinMeasure 1 singleVarDNF.length 0
  have hT36 : 36 < T := pepinThresh_gt_36 hε0 hε1 hδ0 hδ1
  have hT0 : 0 ≤ T := by linarith
  let E0 : Set (PepinSpace 1 singleVarDNF.length) := {ω | gridCard singleVarDNF 1 0 ω = 0}
  have hE0_m : MeasurableSet E0 :=
    (measurable_gridCard singleVarDNF 1 0) (MeasurableSet.singleton 0)
  have hsub :
      {ω | (1 - ε) * ((solDNF 1 singleVarDNF).card : ℝ) < pepinOutput singleVarDNF ε δ 0 ω ∧
           pepinOutput singleVarDNF ε δ 0 ω <
             (1 + ε) * ((solDNF 1 singleVarDNF).card : ℝ)} ⊆ E0ᶜ := by
    intro ω hω h0
    have hcard0 : gridCard singleVarDNF 1 0 ω = 0 := h0
    have hw : (singleVarDNF[0]'(by simp [singleVarDNF])).width = 1 := by decide
    have hloop1 : pepinAfterLoop1 singleVarDNF T 0 0 (by simp [singleVarDNF]) ω = 0 := by
      rw [pepinAfterLoop1_eq_loop1Level, pepinLevel_zero, hw]
      refine loop1Level_eq_self ?_
      norm_num
      linarith
    have hlev : pepinLevel singleVarDNF T 0 1 ω = 0 := by
      rw [pepinLevel_succ_of_lt singleVarDNF T 0 (by simp [singleVarDNF]), hloop1]
      have hle_lev := le_loop2Level singleVarDNF T 0 0 ω
      have hnot_lt : ¬(0 < loop2Level singleVarDNF T 0 0 ω) := by
        intro hpos
        have hgt := lt_gridCard_of_lt_loop2Level singleVarDNF T 0 0 0 ω le_rfl hpos
        rw [hcard0, Nat.cast_zero] at hgt
        linarith
      omega
    have hout : pepinOutput singleVarDNF ε δ 0 ω = 0 := by
      rw [pepinOutput_eq]
      have hlen : singleVarDNF.length = 1 := rfl
      simp only [hlen]
      rw [show pepinLevel singleVarDNF (pepinThresh ε δ 1) 0 1 ω = 0 from hlev, hcard0]
      simp
    have hlow := hω.1
    rw [hout, card_solDNF_singleVarDNF, Nat.cast_one, mul_one] at hlow
    linarith
  have hE0_prob : P.real E0 = Real.exp (-1) := by
    have hlaw : HasLaw (gridCard singleVarDNF 1 0) (poissonMeasure 1) P := by
      have h := gridCard_hasLaw singleVarDNF 1 0 0
      have htake : singleVarDNF.take 1 = singleVarDNF := rfl
      rw [htake, card_solDNF_singleVarDNF] at h
      simpa using h
    have hpre : E0 = gridCard singleVarDNF 1 0 ⁻¹' {0} := rfl
    rw [hpre, Measure.real_def,
      ← Measure.map_apply (measurable_gridCard singleVarDNF 1 0) (MeasurableSet.singleton 0),
      hlaw.map_eq, ← Measure.real_def, TauCeti.Probability.poissonMeasure_real_singleton_zero]
    simp
  have hle : P.real
      {ω | (1 - ε) * ((solDNF 1 singleVarDNF).card : ℝ) < pepinOutput singleVarDNF ε δ 0 ω ∧
           pepinOutput singleVarDNF ε δ 0 ω <
             (1 + ε) * ((solDNF 1 singleVarDNF).card : ℝ)} ≤ 1 - Real.exp (-1) := by
    calc P.real _ ≤ P.real E0ᶜ := measureReal_mono hsub
      _ = 1 - P.real E0 := probReal_compl_eq_one_sub hE0_m
      _ = 1 - Real.exp (-1) := by rw [hE0_prob]
  linarith

/-- Concrete numeric instantiation of `pepin_literal_accuracy_counterexample` at `ε = 1/2`,
`δ = 1/3` (witnessing non-vacuity of the counterexample hypotheses). -/
theorem pepin_literal_accuracy_counterexample_concrete :
    (pepinMeasure 1 singleVarDNF.length 0).real
      {ω | (1 - (1 / 2 : ℝ)) * ((solDNF 1 singleVarDNF).card : ℝ) <
             pepinOutput singleVarDNF (1 / 2) (1 / 3) 0 ω ∧
           pepinOutput singleVarDNF (1 / 2) (1 / 3) 0 ω <
             (1 + (1 / 2 : ℝ)) * ((solDNF 1 singleVarDNF).card : ℝ)} < 1 - (1 / 3 : ℝ) := by
  refine pepin_literal_accuracy_counterexample (by norm_num) (by norm_num) (by norm_num) ?_
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
  linarith [Real.exp_one_lt_d9]

/-! ### Formalization Note 2: Fresh-Poisson Line 364 breaks the single-grid coupling -/

/-- Two disjoint cubes of size `4` on `n = 3` variables (`|Sol(F)| = 8`). -/
def twoDisjointCubesDNF : DNF (Fin 3) := [[(0, false)], [(0, true)]]

/-- Every cube of `twoDisjointCubesDNF` is consistent. -/
theorem twoDisjointCubesDNF_consistent : ∀ c ∈ twoDisjointCubesDNF, c.consistent = true := by
  intro c hc
  simp only [twoDisjointCubesDNF, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> decide

/-- `twoDisjointCubesDNF` is a tautology on `Fin 3`, with `|Sol(F)| = 8`. -/
theorem card_solDNF_twoDisjointCubesDNF : (solDNF 3 twoDisjointCubesDNF).card = 8 := by
  have heq : solDNF 3 twoDisjointCubesDNF = Finset.univ := by
    ext s
    simp only [mem_solDNF, twoDisjointCubesDNF, DNF.eval_eq_true_iff, List.mem_cons,
      List.not_mem_nil, or_false, Finset.mem_univ, iff_true]
    cases hs : s 0 with
    | false => exact ⟨[(0, false)], Or.inl rfl, by simp [Term.eval, hs]⟩
    | true => exact ⟨[(0, true)], Or.inr rfl, by simp [Term.eval, hs]⟩
  rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- Exact `(min finalLevel 2, finalCard)` distribution of literal Algorithm 5 (`main.tex:359-365`,
with fresh `N_i ~ Poisson(t * p / 2)` on Line 364) executed on two disjoint cubes of size `t`
with threshold `T > t` (so Loop 1 is skipped at `p = 1`). All runs exiting at level `j ≥ 2` are
mapped to `(2, 0)`, leaving the exact distribution on levels `{0, 1}` unchanged. -/
noncomputable def freshTwoCubeExecPMF (t : ℕ) (T : ℝ) : PMF (ℕ × ℕ) := by
  classical
  exact (poissonPMF (t : ℝ≥0)).bind fun n₁ ↦
    if (n₁ : ℝ) ≤ T then
      -- Cube 1 exited at level `j = 0` with `|X| = n₁`; Cube 2 starts at `j = 0`.
      (poissonPMF (t : ℝ≥0)).bind fun n₂ ↦
        if ((n₁ + n₂ : ℕ) : ℝ) ≤ T then
          PMF.pure (0, n₁ + n₂)
        else
          -- Line 363-364: halve `p` to `1/2`, thin `X`, draw FRESH `N₂' ~ Poisson(t / 2)`.
          (binomialNatPMF halfUnit n₁).bind fun x₁ ↦
            (poissonPMF ((t : ℝ≥0) / 2)).bind fun n₂' ↦
              if ((x₁ + n₂' : ℕ) : ℝ) ≤ T then PMF.pure (1, x₁ + n₂') else PMF.pure (2, 0)
    else
      -- Cube 1 triggered Loop 2 (`j → 1`) with FRESH `N₁' ~ Poisson(t / 2)`.
      (poissonPMF ((t : ℝ≥0) / 2)).bind fun n₁' ↦
        if (n₁' : ℝ) ≤ T then
          -- Cube 1 exited at `j = 1` with `|X| = n₁'`; Cube 2 starts at `j = 1`.
          (poissonPMF ((t : ℝ≥0) / 2)).bind fun n₂ ↦
            if ((n₁' + n₂ : ℕ) : ℝ) ≤ T then PMF.pure (1, n₁' + n₂) else PMF.pure (2, 0)
        else
          PMF.pure (2, 0)

private lemma poissonPMF_apply_eq_ofReal (r : ℝ≥0) (k : ℕ) :
    poissonPMF r k = ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ)) :=
  poissonPMF_apply r k

private lemma binomialNatPMF_zero_half (n : ℕ) :
    binomialNatPMF halfUnit n 0 = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  rw [binomialNatPMF_apply]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, coe_halfUnit]
  congr 1
  norm_num

private lemma tsum_poissonPMF_gt (r : ℝ≥0) (N : ℕ) :
    (∑' k : ℕ, if (k : ℝ) ≤ (N : ℝ) + 1 / 2 then (0 : ℝ≥0∞) else poissonPMF r k) =
      ENNReal.ofReal (1 - ∑ k ∈ Finset.range (N + 1),
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ)) := by
  have hle_iff : ∀ k : ℕ, (k : ℝ) ≤ (N : ℝ) + 1 / 2 ↔ k ∈ Finset.range (N + 1) := by
    intro k
    rw [Finset.mem_range]
    constructor
    · intro h
      have : (k : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · intro h
      have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp h
      linarith
  have hsplit : (∑ k ∈ Finset.range (N + 1), poissonPMF r k) +
      (∑' k : ℕ, if (k : ℝ) ≤ (N : ℝ) + 1 / 2 then (0 : ℝ≥0∞) else poissonPMF r k) = 1 := by
    have hsum1 : ∑' k : ℕ, poissonPMF r k = 1 := (poissonPMF r).tsum_coe
    rw [← sum_add_tsum_compl (Finset.range (N + 1)) (fun k ↦ poissonPMF r k)] at hsum1
    rw [← hsum1]
    congr 1
    rw [← sum_add_tsum_compl (Finset.range (N + 1))
      (fun k ↦ if (k : ℝ) ≤ (N : ℝ) + 1 / 2 then (0 : ℝ≥0∞) else poissonPMF r k)]
    have hzero : ∑ k ∈ Finset.range (N + 1),
        (if (k : ℝ) ≤ (N : ℝ) + 1 / 2 then (0 : ℝ≥0∞) else poissonPMF r k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [(hle_iff k).mpr hk, ↓reduceIte]
    rw [hzero, zero_add]
    refine tsum_congr fun k ↦ ?_
    have hnot : ¬((k.1 : ℝ) ≤ (N : ℝ) + 1 / 2) := fun h ↦ k.2 ((hle_iff k.1).mp h)
    simp only [hnot, ↓reduceIte]
  have hfin : ∑ k ∈ Finset.range (N + 1), poissonPMF r k =
      ENNReal.ofReal (∑ k ∈ Finset.range (N + 1),
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
    exact Finset.sum_congr rfl fun k _ ↦ poissonPMF_apply_eq_ofReal r k
  have hfin_le1 : ∑ k ∈ Finset.range (N + 1),
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ) ≤ 1 := by
    have hle : ENNReal.ofReal (∑ k ∈ Finset.range (N + 1),
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ)) ≤ ENNReal.ofReal 1 := by
      rw [← hfin, ENNReal.ofReal_one, ← hsplit]
      exact le_self_add
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle
  have htail_ne : (∑' k : ℕ, if (k : ℝ) ≤ (N : ℝ) + 1 / 2 then (0 : ℝ≥0∞) else poissonPMF r k) =
      1 - ∑ k ∈ Finset.range (N + 1), poissonPMF r k := by
    rw [← hsplit, ENNReal.add_sub_cancel_left]
    rw [hfin]
    exact ENNReal.ofReal_ne_top
  rw [htail_ne, hfin, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (Finset.sum_nonneg fun k _ ↦ by positivity)]

/-- Quantitative counterexample to the single-grid coupling under literal Line 364
(`main.tex:364, 483-505`): on two disjoint cubes of size `t = 4` (`twoDisjointCubesDNF`,
`|Sol(F)| = 8`) with threshold `T = 9 / 2`, the literal fresh-resampling execution exits cube 2 at
level `j = 1` with empty sample `X = ∅` with probability strictly exceeding
`(poissonMeasure 4).real {0} = exp (-4)`. -/
theorem pepin_fresh_coupling_counterexample :
    (poissonMeasure 4).real {0} <
      (freshTwoCubeExecPMF 4 (9 / 2)).toMeasure.real {(1, 0)} := by
  have hmeas_eq : (freshTwoCubeExecPMF 4 (9 / 2)).toMeasure.real {(1, 0)} =
      ((freshTwoCubeExecPMF 4 (9 / 2)) (1, 0)).toReal := by
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  rw [hmeas_eq, TauCeti.Probability.poissonMeasure_real_singleton_zero]
  -- Lower bound `(freshTwoCubeExecPMF 4 (9 / 2)) (1, 0)` by the exact `Path A + Path B` sum.
  have hhalf_eq : ((4 : ℝ≥0) / 2 : ℝ≥0) = 2 := by norm_num
  have hval : (freshTwoCubeExecPMF 4 (9 / 2)) (1, 0) ≥
      (∑ n₁ ∈ Finset.range 5,
        poissonPMF 4 n₁ *
          (∑' n₂ : ℕ, if ((n₁ + n₂ : ℕ) : ℝ) ≤ (9 / 2 : ℝ) then (0 : ℝ≥0∞) else poissonPMF 4 n₂) *
          (binomialNatPMF halfUnit n₁ 0 * poissonPMF 2 0)) +
      (∑' n₁ : ℕ, if (n₁ : ℝ) ≤ (9 / 2 : ℝ) then (0 : ℝ≥0∞) else poissonPMF 4 n₁) *
        (poissonPMF 2 0 * poissonPMF 2 0) := by
    unfold freshTwoCubeExecPMF
    rw [PMF.bind_apply]
    simp only [Nat.cast_ofNat, hhalf_eq]
    have hsplit : ∑' n₁ : ℕ, poissonPMF 4 n₁ *
        (if (n₁ : ℝ) ≤ (9 / 2 : ℝ) then
          (poissonPMF 4).bind fun n₂ ↦
            if ((n₁ + n₂ : ℕ) : ℝ) ≤ (9 / 2 : ℝ) then PMF.pure (0, n₁ + n₂)
            else (binomialNatPMF halfUnit n₁).bind fun x₁ ↦
              (poissonPMF 2).bind fun n₂' ↦
                if ((x₁ + n₂' : ℕ) : ℝ) ≤ (9 / 2 : ℝ) then PMF.pure (1, x₁ + n₂')
                else PMF.pure (2, 0)
        else
          (poissonPMF 2).bind fun n₁' ↦
            if (n₁' : ℝ) ≤ (9 / 2 : ℝ) then
              (poissonPMF 2).bind fun n₂ ↦
                if ((n₁' + n₂ : ℕ) : ℝ) ≤ (9 / 2 : ℝ) then PMF.pure (1, n₁' + n₂)
                else PMF.pure (2, 0)
            else PMF.pure (2, 0)) (1, 0) =
      (∑ n₁ ∈ Finset.range 5, poissonPMF 4 n₁ *
        ((poissonPMF 4).bind fun n₂ ↦
          if ((n₁ + n₂ : ℕ) : ℝ) ≤ (9 / 2 : ℝ) then PMF.pure (0, n₁ + n₂)
          else (binomialNatPMF halfUnit n₁).bind fun x₁ ↦
            (poissonPMF 2).bind fun n₂' ↦
              if ((x₁ + n₂' : ℕ) : ℝ) ≤ (9 / 2 : ℝ) then PMF.pure (1, x₁ + n₂')
              else PMF.pure (2, 0)) (1, 0)) +
      (∑' n₁ : ℕ, if (n₁ : ℝ) ≤ (9 / 2 : ℝ) then (0 : ℝ≥0∞)
        else poissonPMF 4 n₁ *
          ((poissonPMF 2).bind fun n₁' ↦
            if (n₁' : ℝ) ≤ (9 / 2 : ℝ) then
              (poissonPMF 2).bind fun n₂ ↦
                if ((n₁' + n₂ : ℕ) : ℝ) ≤ (9 / 2 : ℝ) then PMF.pure (1, n₁' + n₂)
                else PMF.pure (2, 0)
            else PMF.pure (2, 0)) (1, 0)) := by
      rw [← sum_add_tsum_compl (Finset.range 5)]
      congr 1
      · refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
        have hle : (n₁ : ℝ) ≤ (9 / 2 : ℝ) := by
          have : n₁ ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁)
          have : (n₁ : ℝ) ≤ 4 := by exact_mod_cast this
          linarith
        simp only [hle, ↓reduceIte]
      · symm
        rw [← sum_add_tsum_compl (Finset.range 5)]
        have hzero : ∑ n₁ ∈ Finset.range 5,
            (if (n₁ : ℝ) ≤ (9 / 2 : ℝ) then (0 : ℝ≥0∞)
              else poissonPMF 4 n₁ *
                ((poissonPMF 2).bind fun n₁' ↦
                  if (n₁' : ℝ) ≤ (9 / 2 : ℝ) then
                    (poissonPMF 2).bind fun n₂ ↦
                      if ((n₁' + n₂ : ℕ) : ℝ) ≤ (9 / 2 : ℝ) then PMF.pure (1, n₁' + n₂)
                      else PMF.pure (2, 0)
                  else PMF.pure (2, 0)) (1, 0)) = 0 := by
          refine Finset.sum_eq_zero fun n₁ hn₁ ↦ ?_
          have hle : (n₁ : ℝ) ≤ (9 / 2 : ℝ) := by
            have : n₁ ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁)
            have : (n₁ : ℝ) ≤ 4 := by exact_mod_cast this
            linarith
          simp [hle]
        rw [hzero, zero_add]
        refine tsum_congr fun n₁ ↦ ?_
        have hgt : ¬((n₁.1 : ℝ) ≤ (9 / 2 : ℝ)) := by
          have : 5 ≤ n₁.1 := Nat.le_of_not_lt (Finset.mem_range.not.mp n₁.2)
          have : (5 : ℝ) ≤ (n₁.1 : ℝ) := by exact_mod_cast this
          linarith
        simp only [hgt, ↓reduceIte]
    rw [hsplit]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun n₁ _ ↦ ?_
      rw [PMF.bind_apply, mul_assoc]
      refine mul_le_mul_right ?_ _
      rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum (α := ℝ≥0∞) fun n₂ ↦ ?_
      by_cases hsum : ((n₁ + n₂ : ℕ) : ℝ) ≤ (9 / 2 : ℝ)
      · simp only [hsum, ↓reduceIte, zero_mul, zero_le]
      · simp only [hsum, ↓reduceIte]
        rw [PMF.bind_apply]
        have hterm0 : binomialNatPMF halfUnit n₁ 0 * poissonPMF 2 0 ≤
            ∑' x₁ : ℕ, binomialNatPMF halfUnit n₁ x₁ *
              ((poissonPMF 2).bind fun n₂' ↦
                if ((x₁ + n₂' : ℕ) : ℝ) ≤ (9 / 2 : ℝ) then PMF.pure (1, x₁ + n₂')
                else PMF.pure (2, 0)) (1, 0) := by
          refine le_trans ?_ (le_tsum (f := fun x₁ : ℕ ↦ binomialNatPMF halfUnit n₁ x₁ *
              ((poissonPMF 2).bind fun n₂' ↦
                if ((x₁ + n₂' : ℕ) : ℝ) ≤ (9 / 2 : ℝ) then PMF.pure (1, x₁ + n₂')
                else PMF.pure (2, 0)) (1, 0)) 0)
          rw [PMF.bind_apply]
          refine mul_le_mul_right ?_ _
          refine le_trans ?_ (le_tsum (f := fun n₂' : ℕ ↦ poissonPMF 2 n₂' *
              (if ((0 + n₂' : ℕ) : ℝ) ≤ (9 / 2 : ℝ) then PMF.pure (1, 0 + n₂')
                else PMF.pure (2, 0)) (1, 0)) 0)
          have h0 : ((0 + 0 : ℕ) : ℝ) ≤ (9 / 2 : ℝ) := by norm_num
          simp only [h0, ↓reduceIte, PMF.pure_apply, add_zero, mul_one, le_rfl]
        exact mul_le_mul_right hterm0 _
    · rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun n₁ ↦ ?_
      by_cases hle : (n₁ : ℝ) ≤ (9 / 2 : ℝ)
      · simp [hle]
      · simp only [hle, ↓reduceIte]
        rw [PMF.bind_apply]
        refine mul_le_mul_right ?_ _
        refine le_trans ?_ (le_tsum (f := fun n₁' : ℕ ↦ poissonPMF 2 n₁' *
            (if (n₁' : ℝ) ≤ (9 / 2 : ℝ) then
              (poissonPMF 2).bind fun n₂ ↦
                if ((n₁' + n₂ : ℕ) : ℝ) ≤ (9 / 2 : ℝ) then PMF.pure (1, n₁' + n₂)
                else PMF.pure (2, 0)
            else PMF.pure (2, 0)) (1, 0)) 0)
        have h0 : ((0 : ℕ) : ℝ) ≤ (9 / 2 : ℝ) := by norm_num
        simp only [h0, ↓reduceIte]
        rw [PMF.bind_apply]
        refine mul_le_mul_right ?_ _
        refine le_trans ?_ (le_tsum (f := fun n₂ : ℕ ↦ poissonPMF 2 n₂ *
            (if ((0 + n₂ : ℕ) : ℝ) ≤ (9 / 2 : ℝ) then PMF.pure (1, 0 + n₂)
              else PMF.pure (2, 0)) (1, 0)) 0)
        have h00 : ((0 + 0 : ℕ) : ℝ) ≤ (9 / 2 : ℝ) := by norm_num
        simp only [h00, ↓reduceIte, PMF.pure_apply, add_zero, mul_one, le_rfl]
  -- Evaluate the lower bound in `ℝ` and prove it exceeds `exp (-4)`.
  let S : ℕ → ℝ := fun K ↦ ∑ j ∈ Finset.range (K + 1), (4 : ℝ) ^ j / (j ! : ℝ)
  let A0 : ℝ := ∑ k ∈ Finset.range 5, (2 : ℝ) ^ k / (k ! : ℝ)
  let A1 : ℝ := ∑ k ∈ Finset.range 5, ((2 : ℝ) ^ k / (k ! : ℝ)) * S (4 - k)
  let z : ℝ := Real.exp (-2)
  have hz_pos : 0 < z := Real.exp_pos _
  have hz_sq : z ^ 2 = Real.exp (-4) := by
    dsimp only [z]; rw [← Real.exp_nat_mul]; norm_num
  have hPathA : ∀ n₁ ∈ Finset.range 5,
      poissonPMF 4 n₁ *
        (∑' n₂ : ℕ, if ((n₁ + n₂ : ℕ) : ℝ) ≤ (9 / 2 : ℝ) then (0 : ℝ≥0∞) else poissonPMF 4 n₂) *
        (binomialNatPMF halfUnit n₁ 0 * poissonPMF 2 0) =
      ENNReal.ofReal
        (z ^ 2 * (z * ((2 : ℝ) ^ n₁ / (n₁ ! : ℝ)) -
          z ^ 3 * (((2 : ℝ) ^ n₁ / (n₁ ! : ℝ)) * S (4 - n₁)))) := by
    intro n₁ hn₁
    have hn₁_le : n₁ ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁)
    have hshift :
        (∑' n₂ : ℕ, if ((n₁ + n₂ : ℕ) : ℝ) ≤ (9 / 2 : ℝ) then (0 : ℝ≥0∞) else poissonPMF 4 n₂) =
        ∑' n₂ : ℕ, if (n₂ : ℝ) ≤ ((4 - n₁ : ℕ) : ℝ) + 1 / 2 then (0 : ℝ≥0∞)
          else poissonPMF 4 n₂ := by
      refine tsum_congr fun n₂ ↦ ?_
      have hiff : ((n₁ + n₂ : ℕ) : ℝ) ≤ (9 / 2 : ℝ) ↔
          (n₂ : ℝ) ≤ ((4 - n₁ : ℕ) : ℝ) + 1 / 2 := by
        have hcast : ((4 - n₁ : ℕ) : ℝ) = 4 - (n₁ : ℝ) := by
          rw [Nat.cast_sub hn₁_le]; norm_num
        rw [hcast, Nat.cast_add]; constructor <;> intro h <;> linarith
      simp only [hiff]
    rw [hshift, tsum_poissonPMF_gt 4 (4 - n₁), poissonPMF_apply_eq_ofReal,
      binomialNatPMF_zero_half, poissonPMF_apply_eq_ofReal]
    have hsum_nonneg : 0 ≤ 1 - ∑ k ∈ Finset.range (4 - n₁ + 1),
        Real.exp (-((4 : ℝ≥0) : ℝ)) * ((4 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) := by
      have htsum := (TauCeti.Probability.hasSum_pow_poissonMeasure 4 1).tsum_eq
      have hsum_one : HasSum (fun k : ℕ ↦ Real.exp (-(4 : ℝ)) * (4 : ℝ) ^ k / (k ! : ℝ)) 1 := by
        simpa using TauCeti.Probability.hasSum_pow_poissonMeasure 4 1
      have hle := hsum_one.summable.sum_le_tsum (Finset.range (4 - n₁ + 1))
        (fun k _ ↦ by positivity)
      rw [hsum_one.tsum_eq] at hle
      simpa using sub_nonneg.mpr hle
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hfactor : ∑ k ∈ Finset.range (4 - n₁ + 1),
        Real.exp (-((4 : ℝ≥0) : ℝ)) * ((4 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) = z ^ 2 * S (4 - n₁) := by
      rw [hz_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [NNReal.coe_ofNat]; ring
    rw [hfactor]
    simp only [NNReal.coe_ofNat, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    have h42 : (4 : ℝ) ^ n₁ * (1 / 2 : ℝ) ^ n₁ = (2 : ℝ) ^ n₁ := by
      rw [← mul_pow]; norm_num
    rw [show Real.exp (-4) = z ^ 2 from hz_sq.symm, show Real.exp (-2) = z from rfl]
    calc z ^ 2 * (4 : ℝ) ^ n₁ / (n₁ ! : ℝ) * (1 - z ^ 2 * S (4 - n₁)) * ((1 / 2 : ℝ) ^ n₁ * z)
        = z ^ 2 * (z * (((4 : ℝ) ^ n₁ * (1 / 2 : ℝ) ^ n₁) / (n₁ ! : ℝ)) -
            z ^ 3 * ((((4 : ℝ) ^ n₁ * (1 / 2 : ℝ) ^ n₁) / (n₁ ! : ℝ)) * S (4 - n₁))) := by ring
      _ = z ^ 2 * (z * ((2 : ℝ) ^ n₁ / (n₁ ! : ℝ)) -
            z ^ 3 * (((2 : ℝ) ^ n₁ / (n₁ ! : ℝ)) * S (4 - n₁))) := by rw [h42]
  have hPathB :
      (∑' n₁ : ℕ, if (n₁ : ℝ) ≤ (9 / 2 : ℝ) then (0 : ℝ≥0∞) else poissonPMF 4 n₁) *
        (poissonPMF 2 0 * poissonPMF 2 0) =
      ENNReal.ofReal (z ^ 2 * (1 - z ^ 2 * S 4)) := by
    have h45 : (9 / 2 : ℝ) = (4 : ℕ) + 1 / 2 := by norm_num
    rw [h45, tsum_poissonPMF_gt 4 4, poissonPMF_apply_eq_ofReal]
    have hsum_nonneg : 0 ≤ 1 - ∑ k ∈ Finset.range 5,
        Real.exp (-((4 : ℝ≥0) : ℝ)) * ((4 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) := by
      have hsum_one : HasSum (fun k : ℕ ↦ Real.exp (-(4 : ℝ)) * (4 : ℝ) ^ k / (k ! : ℝ)) 1 := by
        simpa using TauCeti.Probability.hasSum_pow_poissonMeasure 4 1
      have hle := hsum_one.summable.sum_le_tsum (Finset.range 5) (fun k _ ↦ by positivity)
      rw [hsum_one.tsum_eq] at hle
      simpa using sub_nonneg.mpr hle
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hsum_nonneg]
    congr 1
    have hfactor : ∑ k ∈ Finset.range 5,
        Real.exp (-((4 : ℝ≥0) : ℝ)) * ((4 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) = z ^ 2 * S 4 := by
      rw [hz_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [NNReal.coe_ofNat]; ring
    rw [hfactor]
    simp only [NNReal.coe_ofNat, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    rw [show Real.exp (-2) = z from rfl]
    ring
  have hlb_eq :
      (∑ n₁ ∈ Finset.range 5,
        poissonPMF 4 n₁ *
          (∑' n₂ : ℕ, if ((n₁ + n₂ : ℕ) : ℝ) ≤ (9 / 2 : ℝ) then (0 : ℝ≥0∞) else poissonPMF 4 n₂) *
          (binomialNatPMF halfUnit n₁ 0 * poissonPMF 2 0)) +
      (∑' n₁ : ℕ, if (n₁ : ℝ) ≤ (9 / 2 : ℝ) then (0 : ℝ≥0∞) else poissonPMF 4 n₁) *
        (poissonPMF 2 0 * poissonPMF 2 0) =
      ENNReal.ofReal (z ^ 2 * (1 + z * A0 - z ^ 2 * S 4 - z ^ 3 * A1)) := by
    rw [Finset.sum_congr rfl hPathA, hPathB]
    have hnnA : ∀ n₁ ∈ Finset.range 5,
        0 ≤ z ^ 2 * (z * ((2 : ℝ) ^ n₁ / (n₁ ! : ℝ)) -
          z ^ 3 * (((2 : ℝ) ^ n₁ / (n₁ ! : ℝ)) * S (4 - n₁))) := by
      intro n₁ _
      have hsum_one : HasSum (fun k : ℕ ↦ Real.exp (-(4 : ℝ)) * (4 : ℝ) ^ k / (k ! : ℝ)) 1 := by
        simpa using TauCeti.Probability.hasSum_pow_poissonMeasure 4 1
      have hle := hsum_one.summable.sum_le_tsum (Finset.range (4 - n₁ + 1))
        (fun k _ ↦ by positivity)
      rw [hsum_one.tsum_eq] at hle
      have hS_le : z ^ 2 * S (4 - n₁) ≤ 1 := by
        have hf : z ^ 2 * S (4 - n₁) = ∑ k ∈ Finset.range (4 - n₁ + 1),
            Real.exp (-(4 : ℝ)) * (4 : ℝ) ^ k / (k ! : ℝ) := by
          rw [hz_sq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        linarith
      have hfac : z ^ 2 * (z * ((2 : ℝ) ^ n₁ / (n₁ ! : ℝ)) -
          z ^ 3 * (((2 : ℝ) ^ n₁ / (n₁ ! : ℝ)) * S (4 - n₁))) =
          z ^ 3 * ((2 : ℝ) ^ n₁ / (n₁ ! : ℝ)) * (1 - z ^ 2 * S (4 - n₁)) := by ring
      rw [hfac]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hS_le)
    have hnnB : 0 ≤ z ^ 2 * (1 - z ^ 2 * S 4) := by
      have hsum_one : HasSum (fun k : ℕ ↦ Real.exp (-(4 : ℝ)) * (4 : ℝ) ^ k / (k ! : ℝ)) 1 := by
        simpa using TauCeti.Probability.hasSum_pow_poissonMeasure 4 1
      have hle := hsum_one.summable.sum_le_tsum (Finset.range 5) (fun k _ ↦ by positivity)
      rw [hsum_one.tsum_eq] at hle
      have hS4_le : z ^ 2 * S 4 ≤ 1 := by
        have hf : z ^ 2 * S 4 = ∑ k ∈ Finset.range 5,
            Real.exp (-(4 : ℝ)) * (4 : ℝ) ^ k / (k ! : ℝ) := by
          rw [hz_sq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hf]
        exact hle
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hS4_le)
    rw [← ENNReal.ofReal_sum_of_nonneg hnnA, ← ENNReal.ofReal_add (Finset.sum_nonneg hnnA) hnnB]
    congr 1
    have hsum_eq : ∑ n₁ ∈ Finset.range 5,
        z ^ 2 * (z * ((2 : ℝ) ^ n₁ / (n₁ ! : ℝ)) -
          z ^ 3 * (((2 : ℝ) ^ n₁ / (n₁ ! : ℝ)) * S (4 - n₁))) =
        z ^ 2 * (z * A0 - z ^ 3 * A1) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum_eq]
    ring
  -- Show `z ^ 2 < z ^ 2 * (1 + z * A0 - z ^ 2 * S 4 - z ^ 3 * A1)`.
  have hA0_eq : A0 = 7 := by
    simp only [A0, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  have hS4_eq : S 4 = 103 / 3 := by
    simp only [S, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  have hA1_eq : A1 = 115 := by
    simp only [A1, S, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  have hz_lt : z < (100 / 271 : ℝ) ^ 2 := by
    have he : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : (271 / 100 : ℝ) ^ 2 < Real.exp 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have hinv : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    rw [show z = Real.exp (-2) from rfl, hinv, show ((100 / 271 : ℝ) ^ 2) = ((271 / 100 : ℝ) ^ 2)⁻¹
      by norm_num]
    exact inv_strictAnti₀ (by positivity) he2
  have hstrict : Real.exp (-((4 : ℝ≥0) : ℝ)) <
      z ^ 2 * (1 + z * A0 - z ^ 2 * S 4 - z ^ 3 * A1) := by
    rw [NNReal.coe_ofNat, ← hz_sq, hA0_eq, hS4_eq, hA1_eq]
    have hinner : z * (103 / 3 : ℝ) + z ^ 2 * 115 < 7 := by
      have hz2 : z ^ 2 < ((100 / 271 : ℝ) ^ 2) ^ 2 :=
        pow_lt_pow_left₀ hz_lt hz_pos.le (by norm_num)
      nlinarith
    have hgt1 : 1 < 1 + z * 7 - z ^ 2 * (103 / 3 : ℝ) - z ^ 3 * 115 := by
      have hpos : 0 < z * (7 - z * (103 / 3 : ℝ) - z ^ 2 * 115) := mul_pos hz_pos (by linarith)
      linarith
    have hz2_pos : 0 < z ^ 2 := sq_pos_of_pos hz_pos
    nlinarith
  have hfin_pmf : (freshTwoCubeExecPMF 4 (9 / 2)) (1, 0) ≠ ⊤ :=
    PMF.apply_ne_top _ _
  have hge_toReal :
      z ^ 2 * (1 + z * A0 - z ^ 2 * S 4 - z ^ 3 * A1) ≤
        ((freshTwoCubeExecPMF 4 (9 / 2)) (1, 0)).toReal := by
    rw [hlb_eq] at hval
    have hnn : 0 ≤ z ^ 2 * (1 + z * A0 - z ^ 2 * S 4 - z ^ 3 * A1) := by
      linarith [Real.exp_pos (-((4 : ℝ≥0) : ℝ))]
    rw [← ENNReal.toReal_ofReal hnn]
    exact ENNReal.toReal_mono hfin_pmf hval
  exact lt_of_lt_of_le hstrict hge_toReal

/-- Impossibility of any single-grid coupling (`main.tex:483-505`) realizing literal Line 364
fresh Poisson resampling: no probability space can carry both `|X_1^{(2)}| ~ Poisson(4)` and a
coupled `(finalLevel, finalCard)` with the literal fresh-Line-364 law on `twoDisjointCubesDNF`
(`t = 4`, `T = 9 / 2`). -/
theorem no_single_grid_coupling_for_fresh_line364
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {finalLevel finalCard gridCard1 : Ω → ℕ}
    (hL_m : Measurable finalLevel) (hC_m : Measurable finalCard)
    (hgrid : HasLaw gridCard1 (poissonMeasure 4) P)
    (hcouple : ∀ ω, finalLevel ω = 1 → finalCard ω = gridCard1 ω)
    (hdist : P.map (fun ω ↦ (finalLevel ω, finalCard ω)) =
      (freshTwoCubeExecPMF 4 (9 / 2)).toMeasure) :
    False := by
  have hsub : (fun ω ↦ (finalLevel ω, finalCard ω)) ⁻¹' {(1, 0)} ⊆ gridCard1 ⁻¹' {0} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hω ⊢
    rw [← hcouple ω hω.1, hω.2]
  have hle : (freshTwoCubeExecPMF 4 (9 / 2)).toMeasure.real {(1, 0)} ≤
      (poissonMeasure 4).real {0} := by
    rw [← hdist, Measure.real_def, Measure.real_def,
      Measure.map_apply (hL_m.prodMk hC_m) (MeasurableSet.singleton (1, 0)),
      ← hgrid.map_eq,
      Measure.map_apply_of_aemeasurable hgrid.aemeasurable (MeasurableSet.singleton 0)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  exact not_lt.mpr hle pepin_fresh_coupling_counterexample

/-! ### Joint Non-Vacuity Witness for Theorem 1 -/

/-- Non-trivial overlapping 2-cube DNF `x₀ ∨ x₁` on `n = 10` variables (`|Sol(F)| = 768`). -/
def overlappingTenVarDNF : DNF (Fin 10) := [[(0, true)], [(1, true)]]

/-- Every cube of `overlappingTenVarDNF` is consistent. -/
theorem overlappingTenVarDNF_consistent :
    ∀ c ∈ overlappingTenVarDNF, c.consistent = true := by
  intro c hc
  simp only [overlappingTenVarDNF, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> decide

/-- `overlappingTenVarDNF` has `|Sol(F)| = 768` (`512 + 512 - 256` from two overlapping cubes). -/
theorem card_solDNF_overlappingTenVarDNF : (solDNF 10 overlappingTenVarDNF).card = 768 := by
  have hunion : solDNF 10 overlappingTenVarDNF =
      solCube 10 [(0, true)] ∪ solCube 10 [(1, true)] := by
    ext s
    simp only [mem_solDNF, overlappingTenVarDNF, DNF.eval_eq_true_iff, List.mem_cons,
      List.not_mem_nil, or_false, Finset.mem_union, mem_solCube, exists_eq_or_imp, exists_eq_left]
  have hinter : solCube 10 [(0, true)] ∩ solCube 10 [(1, true)] =
      solCube 10 [(0, true), (1, true)] := by
    ext s
    simp [mem_solCube, Term.eval]
  have h1 : (solCube 10 [(0, true)]).card = 512 := by
    rw [card_solCube_of_consistent (by decide),
      show Term.width ([(0, true)] : Term (Fin 10)) = 1 by decide]
    norm_num
  have h2 : (solCube 10 [(1, true)]).card = 512 := by
    rw [card_solCube_of_consistent (by decide),
      show Term.width ([(1, true)] : Term (Fin 10)) = 1 by decide]
    norm_num
  have h12 : (solCube 10 [(0, true), (1, true)]).card = 256 := by
    rw [card_solCube_of_consistent (by decide),
      show Term.width ([(0, true), (1, true)] : Term (Fin 10)) = 2 by decide]
    norm_num
  have hcard := Finset.card_union_add_card_inter (solCube 10 [(0, true)]) (solCube 10 [(1, true)])
  rw [← hunion, hinter, h1, h2, h12] at hcard
  exact Nat.add_right_cancel (hcard.trans (by norm_num : 512 + 512 = 768 + 256))

/-- Joint non-vacuity witness for Theorem 1: on the overlapping 2-cube DNF `overlappingTenVarDNF`
(`n = 10`, `|Sol(F)| = 768`) with `ε = 1/2`, `δ = 1/2`, all hypotheses of both
`pepin_accuracy_of_large_sol` and `pepin_expected_work_asymptotic` hold simultaneously. -/
theorem pepin_main_nonvacuity :
    1 - (1 / 2 : ℝ) ≤ (pepinMeasure 10 overlappingTenVarDNF.length 0).real
      {ω | (1 - (1 / 2 : ℝ)) * ((solDNF 10 overlappingTenVarDNF).card : ℝ) <
             pepinOutput overlappingTenVarDNF (1 / 2) (1 / 2) 0 ω ∧
           pepinOutput overlappingTenVarDNF (1 / 2) (1 / 2) 0 ω <
             (1 + (1 / 2 : ℝ)) * ((solDNF 10 overlappingTenVarDNF).card : ℝ)} ∧
    ∫ ω,
        pepinWork overlappingTenVarDNF
          (pepinThresh (1 / 2) (1 / 2) overlappingTenVarDNF.length) 0 ω
        ∂(pepinMeasure 10 overlappingTenVarDNF.length 0) ≤
      504 * ((1 / (1 / 2 : ℝ) ^ 2) * (overlappingTenVarDNF.length : ℝ) * (10 : ℝ) *
        Real.logb 2 (1 / (1 / 2 : ℝ)) *
        (Real.logb 2 (1 / (1 / 2 : ℝ)) + Real.logb 2 (1 / (1 / 2 : ℝ)) +
          Real.logb 2 (overlappingTenVarDNF.length : ℝ))) := by
  have hT_le : pepinThresh (1 / 2) (1 / 2) overlappingTenVarDNF.length / 4 ≤
      ((solDNF 10 overlappingTenVarDNF).card : ℝ) := by
    rw [card_solDNF_overlappingTenVarDNF]
    have he4 : (48 : ℝ) < Real.exp 4 := by
      have he : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h4 : (271 / 100 : ℝ) ^ 4 < Real.exp 4 := by
        rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      linarith [show (48 : ℝ) < (271 / 100 : ℝ) ^ 4 by norm_num]
    have hlog48 : Real.log 48 < 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact he4
    have hlog24 : Real.log 24 < 4 :=
      lt_trans (Real.log_lt_log (by norm_num) (by norm_num)) hlog48
    have hT_lt : pepinThresh (1 / 2) (1 / 2) 2 < 192 := by
      have hL : 12 * Real.log (24 / (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2 < 192 := by
        have heq : 12 * Real.log (24 / (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2 = 48 * Real.log 48 := by
          rw [show (24 / (1 / 2 : ℝ)) = 48 by norm_num]
          ring
        linarith
      have hR : 6 * (Real.log (6 / (1 / 2 : ℝ)) + Real.log (2 : ℝ)) < 192 := by
        have hsum : Real.log (6 / (1 / 2 : ℝ)) + Real.log (2 : ℝ) = Real.log 24 := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        linarith
      exact pepinThresh_lt hL hR
    have hlen : overlappingTenVarDNF.length = 2 := rfl
    rw [hlen]
    norm_num
    linarith
  exact ⟨pepin_accuracy_of_large_sol overlappingTenVarDNF overlappingTenVarDNF_consistent
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT_le,
    pepin_expected_work_asymptotic overlappingTenVarDNF (by simp [overlappingTenVarDNF])
      (by norm_num) overlappingTenVarDNF_consistent
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2407_19946
