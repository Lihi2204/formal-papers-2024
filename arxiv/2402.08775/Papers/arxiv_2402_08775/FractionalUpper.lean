module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thorben Tröbst, Rajan Udwani, "Almost Tight
   Bounds for Online Hypergraph Matching", arXiv:2402.08775, https://arxiv.org/abs/2402.08775.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08775.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2402_08775.FractionalUpperAdv
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Fractional Online Hypergraph Matching: Upper Bound

This module formalizes Theorem `thm:frac_ub` (`main.tex:441-446`, Informal Theorem 2 upper bound
`main.tex:115-117`) of Thorben Tröbst and Rajan Udwani, *Almost Tight Bounds for Online Hypergraph
Matching* (`arXiv:2402.08775`), under standard Lean axioms, building on the repaired adaptive
adversary in `Papers.arxiv_2402_08775.FractionalUpperAdv`.

## Main definitions

* `Papers.arxiv_2402_08775.ubParamD`, `Papers.arxiv_2402_08775.ubError`: explicit parameter
  schedule `d(k) = ⌊√(ln k)⌋` and non-negative `o(1)` error term for `thm_frac_ub`.

## Main results

* `Papers.arxiv_2402_08775.thm_frac_ub` (`thm:frac_ub`, `main.tex:441-446`): there exists a
  non-negative `f(k) → 0` such that for every `k ≥ 2` and infinite vertex type `V`, no randomized
  fractional online algorithm is `(1 + f(k)) / ln(k)`-competitive on `k`-uniform hypergraphs.
* `Papers.arxiv_2402_08775.sketch_min_ratio_counterexample` and
  `Papers.arxiv_2402_08775.sketch_y_Estar_bound_counterexample`: compiling witnesses for the two
  intermediate proof-sketch inequalities in `main.tex:622-628`.
-/

public section

namespace Papers.arxiv_2402_08775

/-! ### Parameter schedule, asymptotic error, and Theorem `thm:frac_ub` -/

section MainTheorem

/-- Parameter schedule `d(k) = ⌊√(ln k)⌋` used in the repaired adversary for Theorem
`thm:frac_ub`. -/
noncomputable def ubParamD (k : ℕ) : ℕ :=
  Nat.floor (Real.sqrt (Real.log (k : ℝ)))

/-- Explicit non-negative `o(1)` error function for Theorem `thm:frac_ub` (`main.tex:441-446`):
for `ln k ≥ 16` (`d = ubParamD k ≥ 4`),
`ubError k = (1 + 1 / d) / ((1 - 2 / d)^2 * (1 - ln(d^2) / ln k)) - 1`;
for smaller `k`, `ubError k = ln k` (giving ratio `> 1`, unattainable even on a single edge). -/
noncomputable def ubError (k : ℕ) : ℝ :=
  if 16 ≤ Real.log (k : ℝ) then
    let d := ubParamD k
    (1 + 1 / (d : ℝ)) /
      ((1 - 2 / (d : ℝ)) ^ 2 * (1 - Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ))) - 1
  else Real.log (k : ℝ)

/-- Equation lemma for `ubParamD`. -/
theorem ubParamD_eq (k : ℕ) :
    ubParamD k = Nat.floor (Real.sqrt (Real.log (k : ℝ))) := by rfl

/-- Equation lemma for `ubError`. -/
theorem ubError_eq (k : ℕ) :
    ubError k =
      if 16 ≤ Real.log (k : ℝ) then
        let d := ubParamD k
        (1 + 1 / (d : ℝ)) /
          ((1 - 2 / (d : ℝ)) ^ 2 * (1 - Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ))) - 1
      else Real.log (k : ℝ) := by rfl

private theorem ubParamD_ge_four {k : ℕ} (h16 : 16 ≤ Real.log (k : ℝ)) : 4 ≤ ubParamD k := by
  unfold ubParamD
  rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
  have h : Real.sqrt 16 ≤ Real.sqrt (Real.log (k : ℝ)) := Real.sqrt_le_sqrt h16
  have h16_eq : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  push_cast
  linarith

private theorem ubParamD_sq_le_log {k : ℕ} (h16 : 16 ≤ Real.log (k : ℝ)) :
    ((ubParamD k ^ 2 : ℕ) : ℝ) ≤ Real.log (k : ℝ) := by
  have hfl : (ubParamD k : ℝ) ≤ Real.sqrt (Real.log (k : ℝ)) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hsq : (ubParamD k : ℝ) ^ 2 ≤ (Real.sqrt (Real.log (k : ℝ))) ^ 2 :=
    sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (ubParamD k)]) hfl
  rw [Real.sq_sqrt (by linarith)] at hsq
  exact_mod_cast hsq

private theorem log_ubParamD_sq_le_half {k : ℕ} (h16 : 16 ≤ Real.log (k : ℝ)) :
    Real.log ((ubParamD k ^ 2 : ℕ) : ℝ) ≤ Real.log (k : ℝ) / 2 := by
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hsqrt_ge4 : 4 ≤ Real.sqrt (Real.log (k : ℝ)) := by
    have h : Real.sqrt 16 ≤ Real.sqrt (Real.log (k : ℝ)) := Real.sqrt_le_sqrt h16
    have h16_eq : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.log (k : ℝ)) := by linarith
  have hdsq_pos : (0 : ℝ) < ((ubParamD k ^ 2 : ℕ) : ℝ) := by
    have hd4 := ubParamD_ge_four h16
    exact_mod_cast (show 0 < ubParamD k ^ 2 by positivity)
  have h1 : Real.log ((ubParamD k ^ 2 : ℕ) : ℝ) ≤ Real.log (Real.log (k : ℝ)) :=
    Real.log_le_log hdsq_pos (ubParamD_sq_le_log h16)
  have h2 : Real.log (Real.log (k : ℝ)) ≤ 2 * Real.sqrt (Real.log (k : ℝ)) := by
    have hsq : Real.log (k : ℝ) = Real.sqrt (Real.log (k : ℝ)) ^ 2 :=
      (Real.sq_sqrt hlog_pos.le).symm
    have hpow : Real.log (Real.log (k : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (k : ℝ))) := by
      conv_lhs => rw [hsq]
      rw [Real.log_pow]
      norm_num
    have hle := Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have h3 : 2 * Real.sqrt (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) / 2 := by
    have hmul : 4 * Real.sqrt (Real.log (k : ℝ)) ≤ Real.sqrt (Real.log (k : ℝ)) ^ 2 := by
      nlinarith
    rw [Real.sq_sqrt hlog_pos.le] at hmul
    linarith
  linarith

/-- `ubError` is a non-negative `o(1)` error function (`AsymptoticError ubError`). -/
theorem asymptoticError_ubError : AsymptoticError ubError := by
  rw [asymptoticError_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · unfold ubError
    split_ifs with h16
    · set d := ubParamD k
      have hd4 : 4 ≤ d := ubParamD_ge_four h16
      have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
      have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
      have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
      have hhalf : Real.log ((d ^ 2 : ℕ) : ℝ) ≤ Real.log (k : ℝ) / 2 :=
        log_ubParamD_sq_le_half h16
      have hlogd_pos : 0 < Real.log ((d ^ 2 : ℕ) : ℝ) := by
        refine Real.log_pos ?_
        have : 1 < d ^ 2 := by nlinarith
        exact_mod_cast this
      have hden1_pos : 0 < 1 - 2 / (d : ℝ) := by
        have : 2 / (d : ℝ) ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hdR
        linarith
      have hden1_le : 1 - 2 / (d : ℝ) ≤ 1 := by
        have : 0 ≤ 2 / (d : ℝ) := by positivity
        linarith
      have hden2_pos : 0 < 1 - Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ) := by
        have : Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hlog_pos]; linarith
        linarith
      have hden2_le : 1 - Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ) ≤ 1 := by
        have : 0 ≤ Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ) := by positivity
        linarith
      have hden_pos : 0 < (1 - 2 / (d : ℝ)) ^ 2 *
          (1 - Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ)) := by positivity
      have hden_le : (1 - 2 / (d : ℝ)) ^ 2 *
          (1 - Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ)) ≤ 1 := by
        have hsq_le : (1 - 2 / (d : ℝ)) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hnum_ge : 1 ≤ 1 + 1 / (d : ℝ) := by
        have : 0 ≤ 1 / (d : ℝ) := by positivity
        linarith
      rw [sub_nonneg, one_le_div hden_pos]
      linarith
    · exact Real.log_natCast_nonneg k
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let B : ℝ := max 16 (32 / ε)
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (B ^ 2))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlog_gt : B ^ 2 < Real.log (k : ℝ) := by
      have hexp : Real.exp (B ^ 2) < (k : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hk)
      have h := Real.log_lt_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at h
    have hB16 : 16 ≤ B := le_max_left _ _
    have hBeps : 32 / ε ≤ B := le_max_right _ _
    have hBpos : 0 < B := by linarith
    have h16 : 16 ≤ Real.log (k : ℝ) := by nlinarith
    have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
    have hsqrt_gt : B < Real.sqrt (Real.log (k : ℝ)) := by
      have h := Real.sqrt_lt_sqrt (sq_nonneg B) hlog_gt
      rwa [Real.sqrt_sq hBpos.le] at h
    set d := ubParamD k
    have hd_gt : B - 1 < (d : ℝ) := by
      have hlt := Nat.lt_floor_add_one (Real.sqrt (Real.log (k : ℝ)))
      dsimp [d, ubParamD]
      linarith
    have hd_ge15 : (15 : ℝ) ≤ (d : ℝ) := by linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hsqrt_pos : 0 < Real.sqrt (Real.log (k : ℝ)) := by linarith
    have hlogd_le :
        Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ) ≤ 2 / Real.sqrt (Real.log (k : ℝ)) := by
      have hdsq_pos : (0 : ℝ) < ((d ^ 2 : ℕ) : ℝ) := by
        have := ubParamD_ge_four h16
        exact_mod_cast (show 0 < d ^ 2 by positivity)
      have h1 : Real.log ((d ^ 2 : ℕ) : ℝ) ≤ Real.log (Real.log (k : ℝ)) :=
        Real.log_le_log hdsq_pos (ubParamD_sq_le_log h16)
      have h2 : Real.log (Real.log (k : ℝ)) ≤ 2 * Real.sqrt (Real.log (k : ℝ)) := by
        have hsq : Real.log (k : ℝ) = Real.sqrt (Real.log (k : ℝ)) ^ 2 :=
          (Real.sq_sqrt hlog_pos.le).symm
        have hpow : Real.log (Real.log (k : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (k : ℝ))) := by
          conv_lhs => rw [hsq]
          rw [Real.log_pow]
          norm_num
        have hle := Real.log_le_sub_one_of_pos hsqrt_pos
        linarith
      have hdiv : (2 * Real.sqrt (Real.log (k : ℝ))) / Real.log (k : ℝ) =
          2 / Real.sqrt (Real.log (k : ℝ)) := by
        have hsq : Real.sqrt (Real.log (k : ℝ)) * Real.sqrt (Real.log (k : ℝ)) = Real.log (k : ℝ) :=
          Real.mul_self_sqrt hlog_pos.le
        field_simp [hsqrt_pos.ne', hlog_pos.ne']
        linarith
      calc Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ)
          ≤ (2 * Real.sqrt (Real.log (k : ℝ))) / Real.log (k : ℝ) :=
            div_le_div_of_nonneg_right (le_trans h1 h2) hlog_pos.le
        _ = 2 / Real.sqrt (Real.log (k : ℝ)) := hdiv
    have hlogd_le_d : Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ) ≤ 2 / (d : ℝ) := by
      have hd_le_sqrt : (d : ℝ) ≤ Real.sqrt (Real.log (k : ℝ)) :=
        Nat.floor_le (Real.sqrt_nonneg _)
      exact le_trans hlogd_le (div_le_div_of_nonneg_left (by norm_num) hd_pos hd_le_sqrt)
    have hden_ge : 1 - 6 / (d : ℝ) ≤
        (1 - 2 / (d : ℝ)) ^ 2 * (1 - Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ)) := by
      have hsq_ge : 1 - 4 / (d : ℝ) ≤ (1 - 2 / (d : ℝ)) ^ 2 := by
        have hring : (1 - 2 / (d : ℝ)) ^ 2 = 1 - 4 / (d : ℝ) + (2 / (d : ℝ)) ^ 2 := by ring
        have hnn : (0 : ℝ) ≤ (2 / (d : ℝ)) ^ 2 := sq_nonneg _
        linarith
      have hfac2 : 1 - 2 / (d : ℝ) ≤ 1 - Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ) := by
        linarith
      have h14_nn : 0 ≤ 1 - 4 / (d : ℝ) := by
        have : 4 / (d : ℝ) ≤ 4 / 15 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd_ge15
        linarith
      have h12_nn : 0 ≤ 1 - 2 / (d : ℝ) := by
        have : 2 / (d : ℝ) ≤ 2 / 15 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd_ge15
        linarith
      have hmul : (1 - 4 / (d : ℝ)) * (1 - 2 / (d : ℝ)) ≤
          (1 - 2 / (d : ℝ)) ^ 2 * (1 - Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ)) :=
        mul_le_mul hsq_ge hfac2 h12_nn (sq_nonneg _)
      have hexp : 1 - 6 / (d : ℝ) ≤ (1 - 4 / (d : ℝ)) * (1 - 2 / (d : ℝ)) := by
        have hring : (1 - 4 / (d : ℝ)) * (1 - 2 / (d : ℝ)) =
            1 - 6 / (d : ℝ) + (4 / (d : ℝ)) * (2 / (d : ℝ)) := by ring
        have hnn : 0 ≤ (4 / (d : ℝ)) * (2 / (d : ℝ)) := by positivity
        linarith
      linarith
    have hden_ge_half : (1 / 2 : ℝ) ≤ 1 - 6 / (d : ℝ) := by
      have : 6 / (d : ℝ) ≤ 6 / 15 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd_ge15
      linarith
    have hden_pos :
        0 < (1 - 2 / (d : ℝ)) ^ 2 * (1 - Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ)) := by
      linarith
    have hub_nn : 0 ≤ ubError k := by
      simp only [ubError, h16, ↓reduceIte]
      have hden_le1 :
          (1 - 2 / (d : ℝ)) ^ 2 * (1 - Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ)) ≤ 1 := by
        have h1 : (1 - 2 / (d : ℝ)) ^ 2 ≤ 1 := by
          have : 0 ≤ 2 / (d : ℝ) := by positivity
          have : 2 / (d : ℝ) ≤ 1 := by
            have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hd_ge15
            linarith
          nlinarith
        have h2 : 1 - Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ) ≤ 1 := by
          have hlogd_nn : 0 ≤ Real.log ((d ^ 2 : ℕ) : ℝ) := Real.log_natCast_nonneg (d ^ 2)
          have : 0 ≤ Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ) := by positivity
          linarith
        nlinarith
      rw [sub_nonneg, one_le_div hden_pos]
      have : 0 ≤ 1 / (d : ℝ) := by positivity
      linarith
    have hub_lt : ubError k < ε := by
      simp only [ubError, h16, ↓reduceIte]
      have h1 :
          (1 + 1 / (d : ℝ)) /
              ((1 - 2 / (d : ℝ)) ^ 2 * (1 - Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ))) - 1 ≤
            (1 + 1 / (d : ℝ)) / (1 - 6 / (d : ℝ)) - 1 := by
        have := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 1 + 1 / (d : ℝ))
          (by linarith) hden_ge
        linarith
      have h2 : (1 + 1 / (d : ℝ)) / (1 - 6 / (d : ℝ)) - 1 = (7 / (d : ℝ)) / (1 - 6 / (d : ℝ)) := by
        have hne : 1 - 6 / (d : ℝ) ≠ 0 := by linarith
        have hne6 : (d : ℝ) - 6 ≠ 0 := by linarith
        field_simp [hne, hne6, hd_pos.ne']
        ring
      have h3 : (7 / (d : ℝ)) / (1 - 6 / (d : ℝ)) ≤ 14 / (d : ℝ) := by
        calc (7 / (d : ℝ)) / (1 - 6 / (d : ℝ))
            ≤ (7 / (d : ℝ)) / (1 / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge_half
          _ = 14 / (d : ℝ) := by ring
      have h4 : 14 / (d : ℝ) < ε := by
        rw [div_lt_iff₀ hd_pos]
        have hhalfB : B / 2 < (d : ℝ) := by linarith
        have h16eps : 16 / ε ≤ B / 2 := by
          have : 16 / ε = (32 / ε) / 2 := by ring
          linarith
        have h16d : 16 < ε * (d : ℝ) := by
          have := (div_lt_iff₀ hε).mp (lt_of_le_of_lt h16eps hhalfB)
          linarith
        linarith
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hub_nn]
    exact hub_lt

private theorem not_detFracCompetitive_of_one_lt {k : ℕ} (A : DetFracAlg ℕ)
    {c : ℝ} (hc : 1 < c) : ¬ IsDetFracCompetitive k A c := by
  intro hcomp
  rw [isDetFracCompetitive_iff] at hcomp
  let arrivals : List (Finset ℕ) := [Finset.range k]
  have hu : IsKUniform k arrivals := by
    rw [isKUniform_iff]
    intro e he
    simp only [arrivals, List.mem_singleton] at he
    subst he
    exact Finset.card_range k
  let x : Fin arrivals.length → ℝ := fun _ ↦ 1
  have hx : IsFractionalMatching arrivals x := by
    rw [isFractionalMatching_iff]
    refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun v ↦ ?_⟩
    simp only [arrivals, List.length_singleton, Fin.sum_univ_one, Fin.val_zero,
      List.getElem_cons_zero, x]
    split_ifs <;> norm_num
  have hval : fracMatchingVal x = 1 := by
    rw [fracMatchingVal_eq_sum]
    simp [arrivals, x]
  have halg : A.totalWeight arrivals ≤ 1 := by
    simpa [arrivals] using A.totalWeight_le_length arrivals
  have hbound := hcomp arrivals hu x hx
  rw [hval, mul_one] at hbound
  linarith

/-- **Theorem (`thm:frac_ub`, `main.tex:441-446`, Informal Theorem 2 upper bound
`main.tex:115-117`)**: there exists a non-negative function `f(k)` with `lim_{k → ∞} f(k) = 0` such
that for every `k ≥ 2` and every infinite vertex universe `V`, no randomized fractional online
algorithm is `(1 + f(k)) / ln(k)`-competitive for `k`-uniform online hypergraph matching. -/
theorem thm_frac_ub :
    ∃ f : ℕ → ℝ, AsymptoticError f ∧
      ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type*) [DecidableEq V] [Infinite V] (μ : RandFracAlg V),
        ¬ IsRandFracCompetitive k μ ((1 + f k) / Real.log (k : ℝ)) := by
  refine ⟨ubError, asymptoticError_ubError, fun k hk V _ _ μ hcomp ↦ ?_⟩
  have hdetV := hcomp.derandomize
  have hdetN := isDetFracCompetitive_pullback (Infinite.natEmbedding V) hdetV
  by_cases h16 : 16 ≤ Real.log (k : ℝ)
  · have hd4 : 4 ≤ ubParamD k := ubParamD_ge_four h16
    have hlog_gt : Real.log ((ubParamD k ^ 2 : ℕ) : ℝ) < Real.log (k : ℝ) := by
      have hhalf := log_ubParamD_sq_le_half h16
      linarith
    have heq : (1 + ubError k) / Real.log (k : ℝ) =
        ((1 + 1 / (ubParamD k : ℝ)) /
          ((1 - 2 / (ubParamD k : ℝ)) ^ 2 *
            (1 - Real.log ((ubParamD k ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ)))) /
          Real.log (k : ℝ) := by
      simp only [ubError, h16, ↓reduceIte]
      ring
    rw [heq] at hdetN
    exact advRun_ratio_bound (pullbackFracAlg (Infinite.natEmbedding V) μ.derandomizeFracAlg)
      hk hd4 hlog_gt hdetN
  · have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hc_gt1 : 1 < (1 + ubError k) / Real.log (k : ℝ) := by
      simp only [ubError, h16, ↓reduceIte]
      rw [one_lt_div hlog_pos]
      linarith
    exact not_detFracCompetitive_of_one_lt _ hc_gt1 hdetN

end MainTheorem

/-! ### Counterexamples to intermediate proof-sketch inequalities (`main.tex:622-628`) -/

section SketchCounterexamples

/-- Counterexample to the intermediate minimum-ratio inequality in the proof sketch of
Theorem `thm:frac_ub` (`main.tex:622-623`): for `l = 3`, `δ = 1 / 2`, and `m = 2`,
`l / ⌊l * m / ⌊m / (1 + δ)⌋⌋ = 3 / 6 = 1 / 2 < 6 / 7 = 1 / (1 + δ - 1 / l)`. -/
theorem sketch_min_ratio_counterexample :
    let l : ℕ := 3
    let m : ℕ := 2
    let δ : ℝ := 1 / 2
    let m' : ℕ := Nat.floor ((m : ℝ) / (1 + δ))
    let q : ℕ := Nat.floor (((l * m : ℕ) : ℝ) / (m' : ℝ))
    0 < m' ∧ 0 < q ∧
      (l : ℝ) / (q : ℝ) < 1 / (1 + δ - 1 / (l : ℝ)) := by
  intro l m δ m' q
  have hm' : m' = 1 := by
    dsimp [m', m, δ]
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hq : q = 6 := by
    dsimp [q, l, m]
    rw [hm']
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [hm', hq]
  norm_num [l, δ]

/-- Concrete 7-edge arrival sequence witnessing the failure of `y(E^\star) ≤ l` (`main.tex:626-628`)
under single-step weight selection in Step 4 (`l = 3`, `m₁ = 6`, `m₂ = 4`). -/
def sketchCounterexampleArrivals : List (Finset ℕ) :=
  [Finset.Ico 0 6, Finset.Ico 6 12, Finset.Ico 12 18,
   Finset.Ico 0 4, Finset.Ico 6 10, Finset.Ico 10 14, Finset.Ico 14 18]

/-- Equation lemma for `sketchCounterexampleArrivals`. -/
theorem sketchCounterexampleArrivals_eq :
    sketchCounterexampleArrivals =
      [Finset.Ico 0 6, Finset.Ico 6 12, Finset.Ico 12 18,
       Finset.Ico 0 4, Finset.Ico 6 10, Finset.Ico 10 14, Finset.Ico 14 18] := by rfl

/-- Counterexample to the intermediate bound `y(E^\star) ≤ l` in the proof sketch of Theorem
`thm:frac_ub` (`main.tex:626-628`) when Step 4 selects the `l` edges maximizing single-step weight
`y(e)` alone: with `l = 3`, `m₁ = 6`, `m₂ = 4` on `{0, ..., 17}`, there exists a valid fractional
matching `y` on the 3 initial edges `B₁` and 4 round-2 edges `R₂` such that the 3 highest-weight
edges of `R₂` together with `B₁` satisfy `y(E^\star) = 399 / 100 > 3 = l`. -/
theorem sketch_y_Estar_bound_counterexample :
    ∃ y : Fin sketchCounterexampleArrivals.length → ℝ,
      IsFractionalMatching sketchCounterexampleArrivals y ∧
      (∀ j ∈ ({4, 5, 6} : Finset ℕ), ∀ (hj : j < sketchCounterexampleArrivals.length),
        y ⟨3, by decide⟩ ≤ y ⟨j, hj⟩) ∧
      (3 : ℝ) <
        y ⟨0, by decide⟩ + y ⟨1, by decide⟩ + y ⟨2, by decide⟩ +
        y ⟨4, by decide⟩ + y ⟨5, by decide⟩ + y ⟨6, by decide⟩ := by
  let y : Fin sketchCounterexampleArrivals.length → ℝ :=
    fun j ↦ match j.1 with
      | 0 => 1
      | 1 => 1 / 100
      | 2 => 1 / 100
      | 3 => 0
      | 4 => 99 / 100
      | 5 => 99 / 100
      | _ => 99 / 100
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [isFractionalMatching_iff]
    refine ⟨fun j ↦ ?_, fun v ↦ ?_⟩
    · fin_cases j <;> norm_num [y]
    · change (∑ j : Fin 7,
          if v ∈ sketchCounterexampleArrivals[j.1] then y j else 0) ≤ 1
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
        sketchCounterexampleArrivals, List.getElem_cons_zero, List.getElem_cons_succ,
        y, Finset.mem_Ico]
      split_ifs <;> first | omega | norm_num
  · intro j hj _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> norm_num [y]
  · norm_num [y]

end SketchCounterexamples

end Papers.arxiv_2402_08775
