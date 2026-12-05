module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Bian, Jeroen S. W. Lamb, Tiago
   Pereira, "Mean-field and Fluctuations for Hub Dynamics in Heterogeneous Random Networks",
   arXiv:2408.11178, https://arxiv.org/abs/2408.11178, DOI:
   https://doi.org/10.1007/s00220-025-05335-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.ChungLu
public import Papers.arxiv_2408_11178.NetworkDynamics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Locally Star-Like Chung--Lu Power-Law Random Graphs

Formalizes the Chung--Lu power-law expected degree sequence on `Fin n`, simultaneous degree
concentration, Riemann-sum / antiderivative comparison bounds for negative fractional powers, the
asymptotic total expected weight equivalence $\sum_i w_i \sim n w$, and the high-probability locally
star-like structure of Chung--Lu power-law random graphs under standard Lean axioms.

## Main declarations

* **Power-law expected degree sequence**: `powerLawShift`, `powerLawWeight`, `powerLawShift_pos`,
  `powerLawWeight_pos`, `powerLawWeight_eq_mul_one_add_div_rpow`, `powerLawWeight_zero`,
  `powerLawWeight_antitone`, `powerLawWeight_le_max`, `mul_le_powerLawWeight_iff`,
  `powerLawWeight_le_mul_iff`, `isChungLuAdmissible_powerLawWeight_of_sq_le_sum`,
  `powerLaw_degree_concentration`.
* **Antiderivative comparison & total weight asymptotics**: `div_sub_rpow_le_rpow_neg`,
  `rpow_neg_add_one_le_div_sub_rpow`, `div_sub_rpow_le_sum_Ico_rpow_neg`,
  `sum_Ico_rpow_neg_le_add_div_sub_rpow`, `le_sum_powerLawWeight_div`, `sum_powerLawWeight_div_le`,
  `tendsto_sum_powerLawWeight_div`, `tendsto_div_mul_zero_of_cHub`,
  `eventually_isChungLuAdmissible_powerLawWeight`,
  `eventually_isChungLuAdmissible_powerLawWeight_of_three_le`.
* **Locally star-like power-law graph theorems & witness**: `powerLaw_locallyStarLike_theorem`,
  `powerLaw_locallyStarLike_of_mul_lt_one`, `exists_powerLaw_locallyStarLike_witness`.

## Source correspondence

Formalizes Section 1.3 (`eq:ChungLu_PL_w_sequence`, `sec:intro_informa_PL`) and Section 3.2
(`thm:CLlemma5.7`, `thm:loc_starlike_PL`, `lemma:nw`) of
`reduction_CMP_f2.tex` (`arXiv:2408.11178v2`).

## Formalization Notes

In `thm:loc_starlike_PL` and `sec:intro_informa_PL` (`arXiv:2408.11178v2`), the star-like index
bound is written as $1 - \nu = O(n^{-\lambda_{\mathrm{ldn}}(\beta - 2)/(\beta - 1)} w^{\beta - 2})$
for all $\beta > 2$. Discrete neighbor counts and simultaneous hub concentration contribute an
additional $O(n^{-1/(\beta - 1)} \log n)$ term (`powerLaw_locallyStarLike_theorem`), which is
asymptotically absorbed whenever $\lambda_{\mathrm{ldn}}(\beta - 2) < 1$, including all
$2 < \beta \le 3$ (`powerLaw_locallyStarLike_of_mul_lt_one`).
-/

public section

open scoped Real NNReal Topology

namespace Papers.arxiv_2408_11178

open MeasureTheory Filter ProbabilityTheory SimpleGraph

/-! ## Section 1: Power-Law Expected Degree Sequence and Degree Concentration -/

section PowerLawSequence

/-- Index shift `i₀ = n * (w * (β - 2) / (m * (β - 1))) ^ (β - 1)` in the Chung--Lu power-law
expected degree sequence (`eq:ChungLu_PL_w_sequence`). -/
noncomputable def powerLawShift (n : ℕ) (β w m : ℝ) : ℝ :=
  (n : ℝ) * (w * (β - 2) / (m * (β - 1))) ^ (β - 1)

theorem powerLawShift_def (n : ℕ) (β w m : ℝ) :
    powerLawShift n β w m = (n : ℝ) * (w * (β - 2) / (m * (β - 1))) ^ (β - 1) := by rfl

/-- Power-law expected degree sequence on `Fin n` (`eq:ChungLu_PL_w_sequence`), indexed on `0`-based
vertices `i : Fin n` corresponding to `1`-based indices `i.1 + 1`. -/
noncomputable def powerLawWeight (n : ℕ) (β w m : ℝ) (i : Fin n) : ℝ :=
  ((β - 2) / (β - 1)) * w * (n : ℝ) ^ (1 / (β - 1)) *
    (powerLawShift n β w m + (i.1 : ℝ)) ^ (-(1 / (β - 1)))

theorem powerLawWeight_def (n : ℕ) (β w m : ℝ) :
    powerLawWeight n β w m = fun i : Fin n ↦
      ((β - 2) / (β - 1)) * w * (n : ℝ) ^ (1 / (β - 1)) *
        (powerLawShift n β w m + (i.1 : ℝ)) ^ (-(1 / (β - 1))) := by rfl

@[simp, grind =]
theorem powerLawWeight_apply (n : ℕ) (β w m : ℝ) (i : Fin n) :
    powerLawWeight n β w m i =
      ((β - 2) / (β - 1)) * w * (n : ℝ) ^ (1 / (β - 1)) *
        (powerLawShift n β w m + (i.1 : ℝ)) ^ (-(1 / (β - 1))) := by rfl

/-- Positivity of `powerLawShift n β w m` for `1 ≤ n`, `2 < β`, `0 < w`, and `0 < m`. -/
theorem powerLawShift_pos {n : ℕ} {β w m : ℝ} (hn : 1 ≤ n) (hβ : 2 < β) (hw : 0 < w)
    (hm : 0 < m) : 0 < powerLawShift n β w m := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hβ2 : 0 < β - 2 := by linarith
  have hβ1 : 0 < β - 1 := by linarith
  rw [powerLawShift_def]; positivity

/-- Positivity of every expected degree `powerLawWeight n β w m i` for `2 < β`, `0 < w`, `0 < m`. -/
theorem powerLawWeight_pos {n : ℕ} {β w m : ℝ} (hβ : 2 < β) (hw : 0 < w) (hm : 0 < m)
    (i : Fin n) : 0 < powerLawWeight n β w m i := by
  have hn : 1 ≤ n := i.pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have hβ2 : 0 < β - 2 := by linarith
  have hβ1 : 0 < β - 1 := by linarith
  have hshift : 0 < powerLawShift n β w m := powerLawShift_pos hn hβ hw hm
  rw [powerLawWeight_apply]; positivity

private lemma mul_powerLawShift_rpow {n : ℕ} {β w m : ℝ} (hn : 1 ≤ n) (hβ : 2 < β) (hw : 0 < w)
    (hm : 0 < m) :
    m * (powerLawShift n β w m) ^ (1 / (β - 1)) =
      ((β - 2) / (β - 1)) * w * (n : ℝ) ^ (1 / (β - 1)) := by
  have hβ2 : 0 < β - 2 := by linarith
  have hβ1 : 0 < β - 1 := by linarith
  have hq : 0 < w * (β - 2) / (m * (β - 1)) := by positivity
  rw [powerLawShift_def, Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hq.le _),
    ← Real.rpow_mul hq.le, mul_one_div_cancel hβ1.ne', Real.rpow_one]
  field_simp

/-- Normalized representation `w_i = m * (1 + i / i₀) ^ (-1 / (β - 1))` of `powerLawWeight`. -/
theorem powerLawWeight_eq_mul_one_add_div_rpow {n : ℕ} {β w m : ℝ} (hβ : 2 < β) (hw : 0 < w)
    (hm : 0 < m) (i : Fin n) :
    powerLawWeight n β w m i =
      m * (1 + (i.1 : ℝ) / powerLawShift n β w m) ^ (-(1 / (β - 1))) := by
  have hi₀ : 0 < powerLawShift n β w m := powerLawShift_pos i.pos hβ hw hm
  have hu : 0 < 1 + (i.1 : ℝ) / powerLawShift n β w m := by positivity
  have hsum : powerLawShift n β w m + (i.1 : ℝ) =
      powerLawShift n β w m * (1 + (i.1 : ℝ) / powerLawShift n β w m) := by field_simp
  rw [powerLawWeight_apply, ← mul_powerLawShift_rpow i.pos hβ hw hm, hsum,
    Real.mul_rpow hi₀.le hu.le, mul_assoc, ← mul_assoc (powerLawShift n β w m ^ _),
    ← Real.rpow_add hi₀, add_neg_cancel, Real.rpow_zero, one_mul]

/-- The first vertex `⟨0, hn⟩` in `Fin n` has exact expected degree `m`. -/
theorem powerLawWeight_zero {n : ℕ} (hn : 1 ≤ n) {β w m : ℝ} (hβ : 2 < β) (hw : 0 < w)
    (hm : 0 < m) : powerLawWeight n β w m ⟨0, hn⟩ = m := by
  rw [powerLawWeight_eq_mul_one_add_div_rpow hβ hw hm ⟨0, hn⟩]; simp

/-- `powerLawWeight n β w m` is antitone on `Fin n` for `2 < β`, `0 < w`, and `0 < m`. -/
theorem powerLawWeight_antitone {n : ℕ} {β w m : ℝ} (hβ : 2 < β) (hw : 0 < w) (hm : 0 < m) :
    Antitone (powerLawWeight n β w m) := by
  intro i j hij
  have hi₀ : 0 < powerLawShift n β w m := powerLawShift_pos i.pos hβ hw hm
  have hβ1 : 0 < β - 1 := by linarith
  have hle : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr hij
  rw [powerLawWeight_eq_mul_one_add_div_rpow hβ hw hm i,
    powerLawWeight_eq_mul_one_add_div_rpow hβ hw hm j]
  refine mul_le_mul_of_nonneg_left ?_ hm.le
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.mpr (by positivity))
  gcongr

/-- Every vertex expected degree in `powerLawWeight n β w m` is bounded above by `m`. -/
theorem powerLawWeight_le_max {n : ℕ} {β w m : ℝ} (hβ : 2 < β) (hw : 0 < w) (hm : 0 < m)
    (i : Fin n) : powerLawWeight n β w m i ≤ m :=
  (powerLawWeight_antitone hβ hw hm (Nat.zero_le i.1 : (⟨0, i.pos⟩ : Fin n) ≤ i)).trans_eq
    (powerLawWeight_zero i.pos hβ hw hm)

/-- Exact index threshold equivalence for `μ * m ≤ powerLawWeight n β w m i` (`0 < μ`). -/
theorem mul_le_powerLawWeight_iff {n : ℕ} {β w m μ : ℝ} (hβ : 2 < β) (hw : 0 < w) (hm : 0 < m)
    (hμ : 0 < μ) (i : Fin n) :
    μ * m ≤ powerLawWeight n β w m i ↔
      (i.1 : ℝ) ≤ powerLawShift n β w m * (μ ^ (-(β - 1)) - 1) := by
  have hi₀ : 0 < powerLawShift n β w m := powerLawShift_pos i.pos hβ hw hm
  have hβ1 : 0 < β - 1 := by linarith
  set u : ℝ := 1 + (i.1 : ℝ) / powerLawShift n β w m
  have hu : 0 < u := by positivity
  rw [powerLawWeight_eq_mul_one_add_div_rpow hβ hw hm i, mul_comm μ m, mul_le_mul_iff_right₀ hm,
    ← Real.rpow_le_rpow_iff hμ.le (Real.rpow_nonneg hu.le _) hβ1, ← Real.rpow_mul hu.le,
    neg_mul, one_div_mul_cancel hβ1.ne', Real.rpow_neg_one,
    le_inv_comm₀ (Real.rpow_pos_of_pos hμ _) hu, ← Real.rpow_neg hμ.le]
  dsimp only [u]
  rw [← le_sub_iff_add_le', div_le_iff₀ hi₀, mul_comm]

/-- Exact index threshold equivalence for `powerLawWeight n β w m i ≤ μ * m` (`0 < μ`). -/
theorem powerLawWeight_le_mul_iff {n : ℕ} {β w m μ : ℝ} (hβ : 2 < β) (hw : 0 < w) (hm : 0 < m)
    (hμ : 0 < μ) (i : Fin n) :
    powerLawWeight n β w m i ≤ μ * m ↔
      powerLawShift n β w m * (μ ^ (-(β - 1)) - 1) ≤ (i.1 : ℝ) := by
  have hi₀ : 0 < powerLawShift n β w m := powerLawShift_pos i.pos hβ hw hm
  have hβ1 : 0 < β - 1 := by linarith
  set u : ℝ := 1 + (i.1 : ℝ) / powerLawShift n β w m
  have hu : 0 < u := by positivity
  rw [powerLawWeight_eq_mul_one_add_div_rpow hβ hw hm i, mul_comm μ m, mul_le_mul_iff_right₀ hm,
    ← Real.rpow_le_rpow_iff (Real.rpow_nonneg hu.le _) hμ.le hβ1, ← Real.rpow_mul hu.le,
    neg_mul, one_div_mul_cancel hβ1.ne', Real.rpow_neg_one,
    inv_le_comm₀ hu (Real.rpow_pos_of_pos hμ _), ← Real.rpow_neg hμ.le]
  dsimp only [u]
  rw [← sub_le_iff_le_add', le_div_iff₀ hi₀, mul_comm]

/-- If `m ^ 2 ≤ ∑ k, powerLawWeight n β w m k`, then `powerLawWeight n β w m` is Chung--Lu
admissible. -/
theorem isChungLuAdmissible_powerLawWeight_of_sq_le_sum {n : ℕ} {β w m : ℝ} (hβ : 2 < β)
    (hw : 0 < w) (hm : 0 < m) (hsum : m ^ 2 ≤ ∑ k : Fin n, powerLawWeight n β w m k) :
    IsChungLuAdmissible (powerLawWeight n β w m) :=
  ⟨fun i ↦ (powerLawWeight_pos hβ hw hm i).le, fun i j ↦
    (mul_le_mul (powerLawWeight_le_max hβ hw hm i) (powerLawWeight_le_max hβ hw hm j)
      (powerLawWeight_pos hβ hw hm j).le hm.le).trans ((sq m).symm ▸ hsum)⟩

/-- Simultaneous degree concentration for the Chung--Lu power-law random graph model
(`thm:CLlemma5.7`). -/
theorem powerLaw_degree_concentration {n : ℕ} {β w m : ℝ}
    (hadm : IsChungLuAdmissible (powerLawWeight n β w m)) (hn : 1 ≤ n) :
    1 - (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
      (chungLuMeasure (powerLawWeight n β w m)).real
        {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj], ∀ i : Fin n,
          |(G.degree i : ℝ) - powerLawWeight n β w m i| ≤
            2 * (√(powerLawWeight n β w m i * Real.log n) + Real.log n)} :=
  chungLu_degree_concentration_lemma57 hadm hn

end PowerLawSequence

/-! ## Section 2: Antiderivative Comparison Bounds and Total Weight Asymptotics (`lemma:nw`) -/

section IntegralComparison

private lemma exists_c_rpow_neg_eq_div_sub {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx : 0 < x) :
    ∃ c ∈ Set.Ioo x (x + 1), c ^ (-p) = ((x + 1) ^ (1 - p) - x ^ (1 - p)) / (1 - p) := by
  have hp1' : 1 - p ≠ 0 := by linarith
  let f : ℝ → ℝ := fun t ↦ t ^ (1 - p) / (1 - p)
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt f (t ^ (-p)) t := fun t ht ↦ by
    have hd := (Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl ht.ne')).div_const (1 - p)
    convert hd using 1
    rw [show 1 - p - 1 = -p by ring, mul_div_cancel_left₀ _ hp1']
  have hcont : ContinuousOn f (Set.Icc x (x + 1)) := fun t ht ↦
    (hderiv t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ t ^ (-p)) (by linarith) hcont
    (fun t ht ↦ hderiv t (hx.trans ht.1))
  exact ⟨c, hc, hslope.trans (by dsimp only [f]; ring)⟩

/-- Antiderivative lower comparison `((x + 1) ^ (1 - p) - x ^ (1 - p)) / (1 - p) ≤ x ^ (-p)` for
`0 < p < 1` and `0 < x`. -/
theorem div_sub_rpow_le_rpow_neg {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx : 0 < x) :
    ((x + 1) ^ (1 - p) - x ^ (1 - p)) / (1 - p) ≤ x ^ (-p) := by
  obtain ⟨c, hc, hceq⟩ := exists_c_rpow_neg_eq_div_sub hp0 hp1 hx
  exact hceq ▸ Real.rpow_le_rpow_of_nonpos hx hc.1.le (by linarith)

/-- Antiderivative upper comparison `(x + 1) ^ (-p) ≤ ((x + 1) ^ (1 - p) - x ^ (1 - p)) / (1 - p)`
for `0 < p < 1` and `0 < x`. -/
theorem rpow_neg_add_one_le_div_sub_rpow {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx : 0 < x) :
    (x + 1) ^ (-p) ≤ ((x + 1) ^ (1 - p) - x ^ (1 - p)) / (1 - p) := by
  obtain ⟨c, hc, hceq⟩ := exists_c_rpow_neg_eq_div_sub hp0 hp1 hx
  exact hceq ▸ Real.rpow_le_rpow_of_nonpos (hx.trans hc.1) hc.2.le (by linarith)

private lemma sum_Ico_sub_telescope (g : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ k ∈ Finset.Ico A B, (g (k + 1) - g k) = g B - g A := by
  induction B with
  | zero => rw [Nat.eq_zero_of_le_zero hAB]; simp
  | succ B ih =>
    rcases eq_or_lt_of_le hAB with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.le_of_lt_succ hlt), ih (Nat.le_of_lt_succ hlt)]; ring

/-- Telescoping lower bound on `∑ k ∈ Finset.Ico A B, (a + k) ^ (-p)` for `0 < p < 1`, `0 < a`,
and `A ≤ B`. -/
theorem div_sub_rpow_le_sum_Ico_rpow_neg {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a)
    {A B : ℕ} (hAB : A ≤ B) :
    ((a + (B : ℝ)) ^ (1 - p) - (a + (A : ℝ)) ^ (1 - p)) / (1 - p) ≤
      ∑ k ∈ Finset.Ico A B, (a + (k : ℝ)) ^ (-p) := by
  let g : ℕ → ℝ := fun k ↦ (a + (k : ℝ)) ^ (1 - p) / (1 - p)
  have htel : ((a + (B : ℝ)) ^ (1 - p) - (a + (A : ℝ)) ^ (1 - p)) / (1 - p) =
      ∑ k ∈ Finset.Ico A B, (g (k + 1) - g k) := by
    rw [sum_Ico_sub_telescope g hAB]; dsimp only [g]; ring
  rw [htel]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hstep := div_sub_rpow_le_rpow_neg hp0 hp1 (by positivity : 0 < a + (k : ℝ))
  dsimp only [g]
  rw [Nat.cast_succ, ← add_assoc, ← sub_div]
  exact hstep

private lemma sum_Ico_rpow_neg_le_pred {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a)
    {A B : ℕ} (hAB : A < B) :
    ∑ k ∈ Finset.Ico A B, (a + (k : ℝ)) ^ (-p) ≤
      (a + (A : ℝ)) ^ (-p) +
        ((a + ((B - 1 : ℕ) : ℝ)) ^ (1 - p) - (a + (A : ℝ)) ^ (1 - p)) / (1 - p) := by
  induction B with
  | zero => omega
  | succ B ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hAB) with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top hlt.le, Nat.add_sub_cancel]
      have hB1 : (B : ℝ) = ((B - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ B)).symm
      have hstep :=
        rpow_neg_add_one_le_div_sub_rpow hp0 hp1 (by positivity : 0 < a + ((B - 1 : ℕ) : ℝ))
      have hprev := ih hlt
      have htel : ((a + ((B - 1 : ℕ) : ℝ)) ^ (1 - p) - (a + (A : ℝ)) ^ (1 - p)) / (1 - p) +
          ((a + ((B - 1 : ℕ) : ℝ) + 1) ^ (1 - p) - (a + ((B - 1 : ℕ) : ℝ)) ^ (1 - p)) / (1 - p) =
          ((a + (B : ℝ)) ^ (1 - p) - (a + (A : ℝ)) ^ (1 - p)) / (1 - p) := by
        rw [hB1, add_assoc]; ring
      have hterm : (a + (B : ℝ)) ^ (-p) = (a + ((B - 1 : ℕ) : ℝ) + 1) ^ (-p) := by
        rw [hB1, add_assoc]
      linarith

/-- Telescoping upper bound on `∑ k ∈ Finset.Ico A B, (a + k) ^ (-p)` for `0 < p < 1`, `0 < a`,
and `A ≤ B`, isolating the `k = A` term so small shifts `0 < a < 1` are handled uniformly. -/
theorem sum_Ico_rpow_neg_le_add_div_sub_rpow {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a)
    {A B : ℕ} (hAB : A ≤ B) :
    ∑ k ∈ Finset.Ico A B, (a + (k : ℝ)) ^ (-p) ≤
      (a + (A : ℝ)) ^ (-p) + ((a + (B : ℝ)) ^ (1 - p) - (a + (A : ℝ)) ^ (1 - p)) / (1 - p) := by
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · simp only [Finset.Ico_self, Finset.sum_empty, sub_self, zero_div, add_zero]; positivity
  · refine (sum_Ico_rpow_neg_le_pred hp0 hp1 ha hlt).trans ?_
    have hle : ((B - 1 : ℕ) : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr (Nat.sub_le B 1)
    have hrpow : (a + ((B - 1 : ℕ) : ℝ)) ^ (1 - p) ≤ (a + (B : ℝ)) ^ (1 - p) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    gcongr

private lemma inv_sub_one_bounds {β : ℝ} (hβ : 2 < β) :
    0 < 1 / (β - 1) ∧ 1 / (β - 1) < 1 ∧ 1 - 1 / (β - 1) = (β - 2) / (β - 1) ∧
      0 < (β - 2) / (β - 1) := by
  have h1 : 1 < β - 1 := by linarith
  have h2 : 0 < β - 2 := by linarith
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr h1, ?_, by positivity⟩
  field_simp; ring

private lemma sum_univ_powerLawWeight_eq {n : ℕ} (β w m : ℝ) :
    ∑ i : Fin n, powerLawWeight n β w m i =
      ((β - 2) / (β - 1)) * w * (n : ℝ) ^ (1 / (β - 1)) *
        ∑ k ∈ Finset.Ico 0 n, (powerLawShift n β w m + (k : ℝ)) ^ (-(1 / (β - 1))) := by
  simp only [powerLawWeight_apply]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ (powerLawShift n β w m + (k : ℝ)) ^ (-(1 / (β - 1)))) n, ← Nat.Ico_zero_eq_range]

private lemma powerLaw_integral_main_term {n : ℕ} (hn : 1 ≤ n) {β w m : ℝ} (hβ : 2 < β)
    (hw : 0 < w) (hm : 0 < m) :
    let ε := (w * (β - 2) / (m * (β - 1))) ^ (β - 1)
    ((β - 2) / (β - 1)) * w * (n : ℝ) ^ (1 / (β - 1)) *
        (((powerLawShift n β w m + (n : ℝ)) ^ (1 - 1 / (β - 1)) -
          (powerLawShift n β w m + ((0 : ℕ) : ℝ)) ^ (1 - 1 / (β - 1))) / (1 - 1 / (β - 1))) =
      ((n : ℝ) * w) * ((ε + 1) ^ ((β - 2) / (β - 1)) - ε ^ ((β - 2) / (β - 1))) := by
  intro ε
  obtain ⟨hp0, _, h1p, hq⟩ := inv_sub_one_bounds hβ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hβ2 : 0 < β - 2 := by linarith
  have hβ1 : 0 < β - 1 := by linarith
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hshift1 : powerLawShift n β w m + (n : ℝ) = (n : ℝ) * (ε + 1) := by
    rw [powerLawShift_def]; dsimp only [ε]; ring
  have hshift0 : powerLawShift n β w m + ((0 : ℕ) : ℝ) = (n : ℝ) * ε := by
    rw [powerLawShift_def, Nat.cast_zero, add_zero]
  rw [hshift1, hshift0, h1p, Real.mul_rpow hn_pos.le (by positivity),
    Real.mul_rpow hn_pos.le hε.le, ← mul_sub, mul_div_assoc]
  calc ((β - 2) / (β - 1)) * w * (n : ℝ) ^ (1 / (β - 1)) *
          ((n : ℝ) ^ ((β - 2) / (β - 1)) *
            (((ε + 1) ^ ((β - 2) / (β - 1)) - ε ^ ((β - 2) / (β - 1))) /
              ((β - 2) / (β - 1))))
      = w * ((n : ℝ) ^ (1 / (β - 1)) * (n : ℝ) ^ ((β - 2) / (β - 1))) *
          (((β - 2) / (β - 1)) *
            (((ε + 1) ^ ((β - 2) / (β - 1)) - ε ^ ((β - 2) / (β - 1))) /
              ((β - 2) / (β - 1)))) := by ring
    _ = ((n : ℝ) * w) * ((ε + 1) ^ ((β - 2) / (β - 1)) - ε ^ ((β - 2) / (β - 1))) := by
        rw [← Real.rpow_add hn_pos, mul_div_cancel₀ _ hq.ne', ← h1p, add_sub_cancel,
          Real.rpow_one, mul_comm w (n : ℝ)]

/-- Finite-`n` lower bound on `(∑ i, powerLawWeight n β w m i) / (n * w)`. -/
theorem le_sum_powerLawWeight_div {n : ℕ} (hn : 1 ≤ n) {β w m : ℝ} (hβ : 2 < β) (hw : 0 < w)
    (hm : 0 < m) :
    let ε := (w * (β - 2) / (m * (β - 1))) ^ (β - 1)
    (ε + 1) ^ ((β - 2) / (β - 1)) - ε ^ ((β - 2) / (β - 1)) ≤
      (∑ i : Fin n, powerLawWeight n β w m i) / ((n : ℝ) * w) := by
  intro ε
  obtain ⟨hp0, hp1, -, hq⟩ := inv_sub_one_bounds hβ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlow := div_sub_rpow_le_sum_Ico_rpow_neg hp0 hp1 (powerLawShift_pos hn hβ hw hm)
    (Nat.zero_le n)
  have hmul := mul_le_mul_of_nonneg_left hlow
    (by positivity : 0 ≤ ((β - 2) / (β - 1)) * w * (n : ℝ) ^ (1 / (β - 1)))
  rw [← sum_univ_powerLawWeight_eq, powerLaw_integral_main_term hn hβ hw hm] at hmul
  exact (le_div_iff₀' (by positivity)).mpr hmul

/-- Finite-`n` upper bound on `(∑ i, powerLawWeight n β w m i) / (n * w)`. -/
theorem sum_powerLawWeight_div_le {n : ℕ} (hn : 1 ≤ n) {β w m : ℝ} (hβ : 2 < β) (hw : 0 < w)
    (hm : 0 < m) :
    let ε := (w * (β - 2) / (m * (β - 1))) ^ (β - 1)
    (∑ i : Fin n, powerLawWeight n β w m i) / ((n : ℝ) * w) ≤
      m / ((n : ℝ) * w) + ((ε + 1) ^ ((β - 2) / (β - 1)) - ε ^ ((β - 2) / (β - 1))) := by
  intro ε
  obtain ⟨hp0, hp1, -, hq⟩ := inv_sub_one_bounds hβ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hup := sum_Ico_rpow_neg_le_add_div_sub_rpow hp0 hp1 (powerLawShift_pos hn hβ hw hm)
    (Nat.zero_le n)
  have hmul := mul_le_mul_of_nonneg_left hup
    (by positivity : 0 ≤ ((β - 2) / (β - 1)) * w * (n : ℝ) ^ (1 / (β - 1)))
  rw [← sum_univ_powerLawWeight_eq, mul_add, powerLaw_integral_main_term hn hβ hw hm] at hmul
  have h0 : ((β - 2) / (β - 1)) * w * (n : ℝ) ^ (1 / (β - 1)) *
      (powerLawShift n β w m + ((0 : ℕ) : ℝ)) ^ (-(1 / (β - 1))) = m := by
    simpa [powerLawWeight_apply] using powerLawWeight_zero hn hβ hw hm
  rw [h0] at hmul
  rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity),
    mul_comm ((ε + 1) ^ _ - _) ((n : ℝ) * w)]
  exact hmul

/-- Asymptotic equivalence `(∑ i, powerLawWeight n β (w n) (m n) i) / (n * w n) → 1` (`lemma:nw`)
under `w n / m n → 0` and `m n / (n * w n) → 0`. -/
theorem tendsto_sum_powerLawWeight_div {β : ℝ} (hβ : 2 < β) {w m : ℕ → ℝ}
    (hw : ∀ᶠ n in atTop, 0 < w n) (hm : ∀ᶠ n in atTop, 0 < m n)
    (hwm : Tendsto (fun n : ℕ ↦ w n / m n) atTop (𝓝 0))
    (hmnw : Tendsto (fun n : ℕ ↦ m n / ((n : ℝ) * w n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ i : Fin n, powerLawWeight n β (w n) (m n) i) / ((n : ℝ) * w n))
      atTop (𝓝 1) := by
  obtain ⟨_, _, -, hq⟩ := inv_sub_one_bounds hβ
  have hβ1 : 0 < β - 1 := by linarith
  let ε : ℕ → ℝ := fun n ↦ (w n * (β - 2) / (m n * (β - 1))) ^ (β - 1)
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ ((β - 2) / (β - 1)) * (w n / m n)) atTop (𝓝 0) := by
      simpa using hwm.const_mul ((β - 2) / (β - 1))
    refine (hlin.rpow_const_nhds_zero hβ1).congr fun n ↦ ?_
    dsimp only [ε]
    rw [div_mul_div_comm, mul_comm (β - 2) (w n), mul_comm (β - 1) (m n)]
  have hmain : Tendsto (fun n : ℕ ↦
      (ε n + 1) ^ ((β - 2) / (β - 1)) - (ε n) ^ ((β - 2) / (β - 1))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (ε n + 1) ^ ((β - 2) / (β - 1))) atTop (𝓝 1) := by
      have hε1 : Tendsto (fun n ↦ ε n + 1) atTop (𝓝 1) := by simpa using hε.add_const 1
      simpa using hε1.rpow_const (Or.inr hq.le)
    simpa using h1.sub (hε.rpow_const_nhds_zero hq)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain (by simpa using hmnw.add hmain) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hw, hm] with n hn hwn hmn
    exact le_sum_powerLawWeight_div hn hβ hwn hmn
  · filter_upwards [eventually_ge_atTop 1, hw, hm] with n hn hwn hmn
    exact sum_powerLawWeight_div_le hn hβ hwn hmn

/-- In the power-law regime `m n = cHub * n ^ (1 / (β - 1))` with `w₀ ≤ w n` and
`w n / n ^ (lamLdn / (β - 1)) → 0` (`lamLdn ≤ 1`), both `w n / m n → 0` and
`m n / (n * w n) → 0` hold automatically. -/
theorem tendsto_div_mul_zero_of_cHub {β cHub lamLdn w₀ : ℝ} (hβ : 2 < β) (hcHub : 0 < cHub)
    (hlamLdn1 : lamLdn ≤ 1) (hw₀ : 0 < w₀) {w m : ℕ → ℝ} (hw_ge : ∀ᶠ n in atTop, w₀ ≤ w n)
    (hm_eq : ∀ᶠ n in atTop, m n = cHub * (n : ℝ) ^ (1 / (β - 1)))
    (hw_o : Tendsto (fun n : ℕ ↦ w n / (n : ℝ) ^ (lamLdn / (β - 1))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ w n / m n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ m n / ((n : ℝ) * w n)) atTop (𝓝 0) := by
  obtain ⟨_, _, -, hq⟩ := inv_sub_one_bounds hβ
  have hβ1 : 0 < β - 1 := by linarith
  refine ⟨squeeze_zero' ?_ ?_ (by simpa using hw_o.const_mul cHub⁻¹),
    squeeze_zero' ?_ ?_ (by simpa using
      ((tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop).const_mul (cHub / w₀))⟩
  · filter_upwards [eventually_ge_atTop 1, hw_ge, hm_eq] with n _ hwn hmn
    have : 0 < w n := lt_of_lt_of_le hw₀ hwn
    rw [hmn]; positivity
  · filter_upwards [eventually_ge_atTop 1, hw_ge, hm_eq] with n hn hwn hmn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hwn0 : 0 ≤ w n := (lt_of_lt_of_le hw₀ hwn).le
    have hrpow : (n : ℝ) ^ (lamLdn / (β - 1)) ≤ (n : ℝ) ^ (1 / (β - 1)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by gcongr)
    calc w n / m n
        = w n / (cHub * (n : ℝ) ^ (1 / (β - 1))) := by rw [hmn]
      _ ≤ w n / (cHub * (n : ℝ) ^ (lamLdn / (β - 1))) := by gcongr
      _ = cHub⁻¹ * (w n / (n : ℝ) ^ (lamLdn / (β - 1))) := by ring
  · filter_upwards [eventually_ge_atTop 1, hw_ge, hm_eq] with n _ hwn hmn
    have : 0 < w n := lt_of_lt_of_le hw₀ hwn
    rw [hmn]; positivity
  · filter_upwards [eventually_ge_atTop 1, hw_ge, hm_eq] with n hn hwn hmn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hwn_pos : 0 < w n := lt_of_lt_of_le hw₀ hwn
    calc m n / ((n : ℝ) * w n)
        = cHub * (n : ℝ) ^ (1 / (β - 1)) / ((n : ℝ) * w n) := by rw [hmn]
      _ ≤ cHub * (n : ℝ) ^ (1 / (β - 1)) / ((n : ℝ) * w₀) := by gcongr
      _ = (cHub / w₀) * ((n : ℝ) ^ (1 / (β - 1)) * (n : ℝ) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
      _ = (cHub / w₀) * (n : ℝ) ^ (-((β - 2) / (β - 1))) := by
          rw [← Real.rpow_add hn_pos]; congr 2; field_simp; ring

/-- Eventual Chung--Lu admissibility of `powerLawWeight n β (w n) (m n)` whenever `m n ^ 2` is
eventually bounded by `θ * (n * w n)` for some `θ < 1`. -/
theorem eventually_isChungLuAdmissible_powerLawWeight {β : ℝ} (hβ : 2 < β) {w m : ℕ → ℝ}
    (hw : ∀ᶠ n in atTop, 0 < w n) (hm : ∀ᶠ n in atTop, 0 < m n)
    (hwm : Tendsto (fun n : ℕ ↦ w n / m n) atTop (𝓝 0))
    (hmnw : Tendsto (fun n : ℕ ↦ m n / ((n : ℝ) * w n)) atTop (𝓝 0))
    (hsq : ∃ θ < 1, ∀ᶠ n : ℕ in atTop, m n ^ 2 ≤ θ * ((n : ℝ) * w n)) :
    ∀ᶠ n : ℕ in atTop, IsChungLuAdmissible (powerLawWeight n β (w n) (m n)) := by
  obtain ⟨θ, hθ1, hθ_ev⟩ := hsq
  have hgt := (tendsto_sum_powerLawWeight_div hβ hw hm hwm hmnw).eventually (lt_mem_nhds hθ1)
  filter_upwards [eventually_ge_atTop 1, hw, hm, hθ_ev, hgt] with n hn hwn hmn hsq_n hgt_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact isChungLuAdmissible_powerLawWeight_of_sq_le_sum hβ hwn hmn
    (hsq_n.trans ((lt_div_iff₀ (by positivity)).mp hgt_n).le)

/-- For `3 ≤ β` with `cHub ^ 2 < w₀`, `powerLawWeight n β (w n) (m n)` is automatically Chung--Lu
admissible for all sufficiently large `n`. -/
theorem eventually_isChungLuAdmissible_powerLawWeight_of_three_le {β cHub lamLdn w₀ : ℝ}
    (hβ3 : 3 ≤ β) (hcHub : 0 < cHub) (hlamLdn1 : lamLdn ≤ 1) (hw₀ : 0 < w₀)
    (hcw : cHub ^ 2 < w₀) {w m : ℕ → ℝ} (hw_ge : ∀ᶠ n in atTop, w₀ ≤ w n)
    (hm_eq : ∀ᶠ n in atTop, m n = cHub * (n : ℝ) ^ (1 / (β - 1)))
    (hw_o : Tendsto (fun n : ℕ ↦ w n / (n : ℝ) ^ (lamLdn / (β - 1))) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, IsChungLuAdmissible (powerLawWeight n β (w n) (m n)) := by
  have hβ : 2 < β := by linarith
  have hβ1 : 0 < β - 1 := by linarith
  obtain ⟨hwm, hmnw⟩ := tendsto_div_mul_zero_of_cHub hβ hcHub hlamLdn1 hw₀ hw_ge hm_eq hw_o
  have hw_pos : ∀ᶠ n in atTop, 0 < w n := hw_ge.mono fun _ h ↦ lt_of_lt_of_le hw₀ h
  have hm_pos : ∀ᶠ n in atTop, 0 < m n := by
    filter_upwards [eventually_ge_atTop 1, hm_eq] with n hn hmn
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [hmn]; positivity
  refine eventually_isChungLuAdmissible_powerLawWeight hβ hw_pos hm_pos hwm hmnw
    ⟨cHub ^ 2 / w₀, (div_lt_one hw₀).mpr hcw, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hw_ge, hm_eq] with n hn hwn hmn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hrpow : (n : ℝ) ^ (2 / (β - 1)) ≤ (n : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 ((div_le_one hβ1).mpr (by linarith))
  have hnsq : ((n : ℝ) ^ (1 / (β - 1))) ^ 2 = (n : ℝ) ^ (2 / (β - 1)) := by
    rw [sq, ← Real.rpow_add (Nat.cast_pos.mpr hn)]; congr 1; ring
  calc m n ^ 2
      = cHub ^ 2 * ((n : ℝ) ^ (1 / (β - 1))) ^ 2 := by rw [hmn]; ring
    _ = cHub ^ 2 * (n : ℝ) ^ (2 / (β - 1)) := by rw [hnsq]
    _ ≤ cHub ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = (cHub ^ 2 / w₀) * ((n : ℝ) * w₀) := by field_simp
    _ ≤ (cHub ^ 2 / w₀) * ((n : ℝ) * w n) := by gcongr

end IntegralComparison

/-! ## Section 3: Locally Star-Like Structure of Power-Law Random Graphs -/

section LocallyStarLikePowerLaw

private lemma sub_rpow_le_rpow {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq0 : 0 < q)
    (hq1 : q ≤ 1) : (u + v) ^ q - u ^ q ≤ v ^ q := by
  rcases (add_nonneg hu hv).eq_or_lt with huv0 | huv_pos
  · simp [show u = 0 by linarith, show v = 0 by linarith, Real.zero_rpow hq0.ne']
  · have hs : u / (u + v) ≤ (u / (u + v)) ^ q := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hu huv_pos.le)
        ((div_le_one huv_pos).mpr (by linarith)) hq0.le hq1
    have ht : v / (u + v) ≤ (v / (u + v)) ^ q := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hv huv_pos.le)
        ((div_le_one huv_pos).mpr (by linarith)) hq0.le hq1
    have hsum : 1 ≤ (u ^ q + v ^ q) / (u + v) ^ q := by
      calc (1 : ℝ) = u / (u + v) + v / (u + v) := by field_simp
        _ ≤ (u / (u + v)) ^ q + (v / (u + v)) ^ q := add_le_add hs ht
        _ = (u ^ q + v ^ q) / (u + v) ^ q := by
            rw [Real.div_rpow hu huv_pos.le, Real.div_rpow hv huv_pos.le, add_div]
    linarith [(le_div_iff₀ (Real.rpow_pos_of_pos huv_pos q)).mp hsum]

private lemma card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  refine (Finset.card_bij (fun i _ ↦ i.1)
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun j hj ↦ ?_).trans (Finset.card_range k)
  exact ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩

private lemma card_filter_ge_sub {n L : ℕ} (hL : L ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ n - L ≤ j.1).card = L := by
  refine (Finset.card_bij (fun j _ ↦ j.1 - (n - L))
    (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
    (fun j₁ hj₁ j₂ hj₂ h ↦ Fin.ext (by
      have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; omega))
    fun t ht ↦ ?_).trans (Finset.card_range L)
  have htL : t < L := Finset.mem_range.mp ht
  exact ⟨⟨n - L + t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩,
    Nat.add_sub_cancel_left _ _⟩

private lemma one_sub_starLikeIndexAt_le_subsetDegree_div {n δ K : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {i : Fin n} (hdeg : 0 < G.degree i)
    (hlow : ∀ j : Fin n, K ≤ j.1 → j ∈ lowDegSet G δ) :
    1 - starLikeIndexAt G δ i ≤
      (subsetDegree G i (Finset.univ.filter fun j : Fin n ↦ j.1 < K) : ℝ) / (G.degree i : ℝ) := by
  let S_bad : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < K
  have hpart : ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) +
      ((G.neighborFinset i \ lowDegSet G δ).card : ℝ) = (G.degree i : ℝ) := by
    exact_mod_cast (Finset.card_inter_add_card_sdiff _ _).trans (G.card_neighborFinset_eq_degree i)
  have hsdiff_le : ((G.neighborFinset i \ lowDegSet G δ).card : ℝ) ≤
      (subsetDegree G i S_bad : ℝ) := by
    rw [subsetDegree_def]
    refine Nat.cast_le.mpr (Finset.card_le_card fun j hj ↦ ?_)
    rw [Finset.mem_sdiff, mem_neighborFinset] at hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj.1⟩
    by_contra hnot; exact hj.2 (hlow j (Nat.le_of_not_lt hnot))
  have hdeg_pos : (0 : ℝ) < G.degree i := Nat.cast_pos.mpr hdeg
  rw [starLikeIndexAt_def, one_sub_div hdeg_pos.ne']
  gcongr; linarith

private lemma sum_bad_powerLawWeight_le {n K : ℕ} (hn : 1 ≤ n) (hKn : K ≤ n) {β w m : ℝ}
    (hβ : 2 < β) (hw : 0 < w) (hm : 0 < m) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < K), powerLawWeight n β w m j ≤
      m + w * (n : ℝ) ^ (1 / (β - 1)) * (K : ℝ) ^ ((β - 2) / (β - 1)) := by
  obtain ⟨hp0, hp1, h1p, hq⟩ := inv_sub_one_bounds hβ
  have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < K), powerLawWeight n β w m j =
      ((β - 2) / (β - 1)) * w * (n : ℝ) ^ (1 / (β - 1)) *
        ∑ k ∈ Finset.Ico 0 K, (powerLawShift n β w m + (k : ℝ)) ^ (-(1 / (β - 1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hKn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).2⟩, rfl⟩)
      fun _ _ ↦ by simp only [powerLawWeight_apply]
  have hi₀ : 0 < powerLawShift n β w m := powerLawShift_pos hn hβ hw hm
  have hup := sum_Ico_rpow_neg_le_add_div_sub_rpow hp0 hp1 hi₀ (Nat.zero_le K)
  have hsub : (powerLawShift n β w m + (K : ℝ)) ^ (1 - 1 / (β - 1)) -
      (powerLawShift n β w m + ((0 : ℕ) : ℝ)) ^ (1 - 1 / (β - 1)) ≤
      (K : ℝ) ^ (1 - 1 / (β - 1)) := by
    rw [Nat.cast_zero, add_zero]
    exact sub_rpow_le_rpow hi₀.le (Nat.cast_nonneg K) (by linarith) (by linarith)
  have h0 : ((β - 2) / (β - 1)) * w * (n : ℝ) ^ (1 / (β - 1)) *
      (powerLawShift n β w m + ((0 : ℕ) : ℝ)) ^ (-(1 / (β - 1))) = m := by
    simpa [powerLawWeight_apply] using powerLawWeight_zero hn hβ hw hm
  rw [hbij]
  calc ((β - 2) / (β - 1)) * w * (n : ℝ) ^ (1 / (β - 1)) *
          ∑ k ∈ Finset.Ico 0 K, (powerLawShift n β w m + (k : ℝ)) ^ (-(1 / (β - 1)))
      ≤ ((β - 2) / (β - 1)) * w * (n : ℝ) ^ (1 / (β - 1)) *
          ((powerLawShift n β w m + ((0 : ℕ) : ℝ)) ^ (-(1 / (β - 1))) +
            (K : ℝ) ^ (1 - 1 / (β - 1)) / (1 - 1 / (β - 1))) :=
        mul_le_mul_of_nonneg_left (hup.trans (by gcongr)) (by positivity)
    _ = m + w * (n : ℝ) ^ (1 / (β - 1)) * (K : ℝ) ^ ((β - 2) / (β - 1)) := by
        rw [mul_add, h0, h1p]
        have hβ1_ne : β - 1 ≠ 0 := by linarith
        have hβ2_ne : β - 2 ≠ 0 := by linarith
        field_simp

private lemma chungLu_badSubset_union_bound {n : ℕ} (hn : 3 ≤ n) {w_seq : Fin n → ℝ}
    (hadm : IsChungLuAdmissible w_seq) (S : Finset (Fin n)) :
    (chungLuMeasure w_seq).real
        (⋃ i ∈ (Finset.univ : Finset (Fin n)),
          {G : SimpleGraph (Fin n) |
            2 * (∑ j ∈ S.erase i, chungLuEdgeProb w_seq i j) + 6 * Real.log n <
              (subsetDegree G i S : ℝ)}) ≤
      (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpt : ∀ i : Fin n,
      (chungLuMeasure w_seq).real
        {G : SimpleGraph (Fin n) |
          2 * (∑ j ∈ S.erase i, chungLuEdgeProb w_seq i j) + 6 * Real.log n <
            (subsetDegree G i S : ℝ)} ≤ (n : ℝ) ^ (-2 : ℝ) := fun i ↦ by
    set μ : ℝ := ∑ j ∈ S.erase i, chungLuEdgeProb w_seq i j
    have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun j _ ↦ chungLuEdgeProb_nonneg hadm.1 i j
    set t : ℝ := μ + 6 * Real.log n
    have ht_pos : 0 < t := by positivity
    have hsub : {G : SimpleGraph (Fin n) | 2 * μ + 6 * Real.log n < (subsetDegree G i S : ℝ)} ⊆
        {G : SimpleGraph (Fin n) | μ + t ≤ (subsetDegree G i S : ℝ)} :=
      fun _ hG ↦ by simp only [Set.mem_ofPred_eq] at hG ⊢; dsimp only [t]; linarith
    refine (measureReal_mono hsub).trans ((chungLuMeasure_real_subsetDegree_ge_le_exp hadm i S
      ht_pos.le (by positivity)).trans ?_)
    rw [Real.rpow_def_of_pos hn_pos, show Real.log n * (-2) = -(2 * Real.log n) by ring]
    refine Real.exp_le_exp.mpr ((div_le_iff₀ (by positivity)).mpr ?_)
    dsimp only [t]; nlinarith
  have hmul : (n : ℝ) * (n : ℝ) ^ (-2 : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by
    calc (n : ℝ) * (n : ℝ) ^ (-2 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-2 : ℝ) := by
          rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + (-2 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (-1 : ℝ) := by norm_num
  calc (chungLuMeasure w_seq).real
          (⋃ i ∈ (Finset.univ : Finset (Fin n)),
            {G : SimpleGraph (Fin n) |
              2 * (∑ j ∈ S.erase i, chungLuEdgeProb w_seq i j) + 6 * Real.log n <
                (subsetDegree G i S : ℝ)})
      ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ) ^ (-2 : ℝ) :=
        (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hpt i)
    _ = (n : ℝ) ^ (-1 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hmul]
    _ ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

private lemma tendsto_log_div_natCast_rpow {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ r) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

private lemma tendsto_concErr_div {a : ℕ → ℝ} (ha_pos : ∀ᶠ n in atTop, 0 < a n)
    (hlog : Tendsto (fun n : ℕ ↦ Real.log n / a n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ 2 * (√(a n * Real.log n) + Real.log n) / a n) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ √(Real.log n / a n)) atTop (𝓝 0) := by
    have h0 := Real.continuous_sqrt.continuousAt.tendsto.comp hlog
    rwa [Real.sqrt_zero, Function.comp_def] at h0
  refine (show Tendsto (fun n : ℕ ↦ 2 * (√(Real.log n / a n) + Real.log n / a n)) atTop (𝓝 0) by
    simpa using (hsqrt.add hlog).const_mul 2).congr' ?_
  filter_upwards [eventually_ge_atTop 1, ha_pos] with n hn han
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hsq : √(a n * Real.log n) / a n = √(Real.log n / a n) := by
    have hsa : 0 < √(a n) := Real.sqrt_pos.mpr han
    rw [Real.sqrt_div hlog_nn, Real.sqrt_mul han.le, div_eq_div_iff han.ne' hsa.ne',
      mul_assoc, mul_comm √(Real.log n) √(a n), ← mul_assoc, Real.mul_self_sqrt han.le, mul_comm]
  rw [mul_div_assoc, add_div, hsq]

private lemma tendsto_natFloor_div {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n : ℕ ↦ ((⌊f n⌋₊ : ℕ) : ℝ) / f n) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hf.inv_tendsto_atTop) tendsto_const_nhds ?_ ?_
  · filter_upwards [hf.eventually_gt_atTop 0] with n hfn
    rw [show 1 - (f n)⁻¹ = (f n - 1) / f n by field_simp]
    exact (div_le_div_iff_of_pos_right hfn).mpr (Nat.sub_one_lt_floor (f n)).le
  · filter_upwards [hf.eventually_gt_atTop 0] with n hfn
    exact (div_le_one hfn).mpr (Nat.floor_le hfn.le)

private lemma powerLawShift_eq_of_cHub {n : ℕ} (hn : 1 ≤ n) {β cHub w : ℝ} (hβ : 2 < β)
    (hcHub : 0 < cHub) (hw : 0 < w) :
    powerLawShift n β w (cHub * (n : ℝ) ^ (1 / (β - 1))) =
      ((β - 2) / (cHub * (β - 1))) ^ (β - 1) * w ^ (β - 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hβ1 : 0 < β - 1 := by linarith
  have hβ2 : 0 < β - 2 := by linarith
  have hbase : w * (β - 2) / (cHub * (n : ℝ) ^ (1 / (β - 1)) * (β - 1)) =
      (((β - 2) / (cHub * (β - 1))) * w) / (n : ℝ) ^ (1 / (β - 1)) := by field_simp
  rw [powerLawShift_def, hbase, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) hw.le, ← Real.rpow_mul hn_pos.le,
    one_div_mul_cancel hβ1.ne', Real.rpow_one, mul_div_cancel₀ _ hn_pos.ne']

private lemma powerLaw_badSubset_expected_le {n K : ℕ} (hn1 : 1 ≤ n) (hKn_le_n : K ≤ n)
    {β cHub lamLdn w₀ w m C_L : ℝ} (hβ : 2 < β) (hcHub : 0 < cHub) (hlamLdn1 : lamLdn ≤ 1)
    (hw₀ : 0 < w₀) (hC_L_pos : 0 < C_L) (hwn_ge : w₀ ≤ w)
    (hmn_eq : m = cHub * (n : ℝ) ^ (1 / (β - 1)))
    (hadm_n : IsChungLuAdmissible (powerLawWeight n β w m))
    (hsum_n : (1 / 2 : ℝ) * ((n : ℝ) * w) ≤ ∑ k : Fin n, powerLawWeight n β w m k)
    (hKn_le : (K : ℝ) ≤ C_L * (n : ℝ) ^ (1 - lamLdn) * w ^ (β - 1)) (i : Fin n) :
    ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ j.1 < K).erase i,
        chungLuEdgeProb (powerLawWeight n β w m) i j ≤
      (2 * (cHub * w₀ ^ (-(β - 1)) + C_L ^ ((β - 2) / (β - 1)))) *
        powerLawWeight n β w m i * (n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * w ^ (β - 2) := by
  obtain ⟨_, _, -, hq0⟩ := inv_sub_one_bounds hβ
  have hβ1 : 0 < β - 1 := by linarith
  have hβ2 : 0 < β - 2 := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hwn_pos : 0 < w := lt_of_lt_of_le hw₀ hwn_ge
  have hmn_pos : 0 < m := by rw [hmn_eq]; positivity
  let p : ℝ := 1 / (β - 1)
  let q : ℝ := (β - 2) / (β - 1)
  let C_μ : ℝ := 2 * (cHub * w₀ ^ (-(β - 1)) + C_L ^ q)
  let w_seq : Fin n → ℝ := powerLawWeight n β w m
  let S_bad : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < K
  have htot_pos : 0 < ∑ k : Fin n, w_seq k := lt_of_lt_of_le (by positivity) hsum_n
  have herase : ∑ j ∈ S_bad.erase i, chungLuEdgeProb w_seq i j ≤
      w_seq i * ((∑ j ∈ S_bad, w_seq j) / (∑ k : Fin n, w_seq k)) := by
    calc ∑ j ∈ S_bad.erase i, chungLuEdgeProb w_seq i j
        ≤ ∑ j ∈ S_bad, chungLuEdgeProb w_seq i j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i S_bad)
            fun j _ _ ↦ chungLuEdgeProb_nonneg hadm_n.1 i j
      _ = ∑ j ∈ S_bad, w_seq i * w_seq j / ∑ k : Fin n, w_seq k :=
          Finset.sum_congr rfl fun j _ ↦ chungLuEdgeProb_eq_div_of_sum_ne_zero htot_pos.ne' i j
      _ = w_seq i * ((∑ j ∈ S_bad, w_seq j) / ∑ k : Fin n, w_seq k) := by
          rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  have hK_q : (K : ℝ) ^ q ≤ C_L ^ q * (n : ℝ) ^ ((1 - lamLdn) * q) * w ^ (β - 2) := by
    calc (K : ℝ) ^ q ≤ (C_L * (n : ℝ) ^ (1 - lamLdn) * w ^ (β - 1)) ^ q :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hKn_le hq0.le
      _ = C_L ^ q * (n : ℝ) ^ ((1 - lamLdn) * q) * w ^ (β - 2) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hC_L_pos.le (by positivity), ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_mul hwn_pos.le, show (β - 1) * q = β - 2 by dsimp only [q]; field_simp]
  have hterm2 : w * (n : ℝ) ^ p * (K : ℝ) ^ q ≤ C_L ^ q * ((n : ℝ) * w) *
      ((n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * w ^ (β - 2)) := by
    calc w * (n : ℝ) ^ p * (K : ℝ) ^ q
        ≤ w * (n : ℝ) ^ p * (C_L ^ q * (n : ℝ) ^ ((1 - lamLdn) * q) * w ^ (β - 2)) :=
          mul_le_mul_of_nonneg_left hK_q (by positivity)
      _ = C_L ^ q * ((n : ℝ) ^ p * (n : ℝ) ^ ((1 - lamLdn) * q)) * w * w ^ (β - 2) := by ring
      _ = C_L ^ q * ((n : ℝ) * w) *
            ((n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * w ^ (β - 2)) := by
          rw [← Real.rpow_add hn_pos,
            show p + (1 - lamLdn) * q = 1 + (-lamLdn * (β - 2) / (β - 1)) by
              dsimp only [p, q]; field_simp; ring,
            Real.rpow_add hn_pos, Real.rpow_one]
          ring
  have hterm1 : m ≤ cHub * w₀ ^ (-(β - 1)) * ((n : ℝ) * w) *
      ((n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * w ^ (β - 2)) := by
    have hn_exp : (n : ℝ) ^ (-q) ≤ (n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) := by
      refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) ?_
      have h1 : lamLdn * (β - 2) ≤ β - 2 := mul_le_of_le_one_left hβ2.le hlamLdn1
      have h2 : lamLdn * (β - 2) / (β - 1) ≤ q := by dsimp only [q]; gcongr
      rw [neg_mul, neg_div]
      linarith
    have hw_exp : 1 ≤ w₀ ^ (-(β - 1)) * w * w ^ (β - 2) := by
      have hmw : w * w ^ (β - 2) = w ^ (β - 1) := by
        calc w * w ^ (β - 2) = w ^ (1 : ℝ) * w ^ (β - 2) := by rw [Real.rpow_one]
          _ = w ^ (1 + (β - 2)) := (Real.rpow_add hwn_pos _ _).symm
          _ = w ^ (β - 1) := by congr 1; ring
      rw [mul_assoc, hmw, Real.rpow_neg hw₀.le]
      exact (one_le_inv_mul₀ (Real.rpow_pos_of_pos hw₀ _)).mpr
        (Real.rpow_le_rpow hw₀.le hwn_ge hβ1.le)
    have hn_split : (n : ℝ) ^ (1 / (β - 1)) = (n : ℝ) * (n : ℝ) ^ (-q) := by
      calc (n : ℝ) ^ (1 / (β - 1))
          = (n : ℝ) ^ (1 + -q) := by congr 1; dsimp only [q]; field_simp; ring
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-q) := Real.rpow_add hn_pos 1 (-q)
        _ = (n : ℝ) * (n : ℝ) ^ (-q) := by rw [Real.rpow_one]
    calc m = cHub * ((n : ℝ) * (n : ℝ) ^ (-q)) * 1 := by rw [hmn_eq, hn_split, mul_one]
      _ ≤ cHub * ((n : ℝ) * (n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1))) *
            (w₀ ^ (-(β - 1)) * w * w ^ (β - 2)) := by gcongr
      _ = cHub * w₀ ^ (-(β - 1)) * ((n : ℝ) * w) *
            ((n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * w ^ (β - 2)) := by ring
  have hnum := (sum_bad_powerLawWeight_le hn1 hKn_le_n hβ hwn_pos hmn_pos).trans
    (add_le_add hterm1 hterm2)
  have hdiv : (∑ j ∈ S_bad, w_seq j) / (∑ k : Fin n, w_seq k) ≤
      C_μ * ((n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * w ^ (β - 2)) := by
    calc (∑ j ∈ S_bad, w_seq j) / (∑ k : Fin n, w_seq k)
        ≤ (∑ j ∈ S_bad, w_seq j) / ((1 / 2 : ℝ) * ((n : ℝ) * w)) :=
          div_le_div_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ hadm_n.1 j)
            (by positivity) hsum_n
      _ ≤ (cHub * w₀ ^ (-(β - 1)) * ((n : ℝ) * w) *
              ((n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * w ^ (β - 2)) +
            C_L ^ q * ((n : ℝ) * w) *
              ((n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * w ^ (β - 2))) /
            ((1 / 2 : ℝ) * ((n : ℝ) * w)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = C_μ * ((n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * w ^ (β - 2)) := by
          dsimp only [C_μ]; field_simp
  exact herase.trans ((mul_le_mul_of_nonneg_left hdiv (hadm_n.1 i)).trans_eq (by ring))

private lemma powerLaw_locallyStarLike_on_good {n Δ δ : ℕ} (hn3 : 3 ≤ n)
    {β cHub lamHub cLdn lamLdn w m C_μ : ℝ} (hβ : 2 < β) (hcHub : 0 < cHub)
    (hlamHub0 : 0 < lamHub) (hlamHub1 : lamHub < 1) (hcLdn : 0 < cLdn)
    (hwn_pos : 0 < w) (hmn_eq : m = cHub * (n : ℝ) ^ (1 / (β - 1))) (hC_μ_nn : 0 ≤ C_μ)
    (herr_m_lt : 2 * (√(m * Real.log n) + Real.log n) / m < min ((1 - lamHub) / 4) (lamHub / 4))
    (herr_ldn_lt :
      2 * (√(((cLdn / 2) * m ^ lamLdn) * Real.log n) + Real.log n) / ((cLdn / 2) * m ^ lamLdn) <
        1 / 2)
    (hΔ_lt : (Δ : ℝ) / (lamHub * m) < 1 + (1 - lamHub) / (4 * lamHub))
    (hΔ_gt : 3 / 4 < (Δ : ℝ) / (lamHub * m))
    (hδ_gt : 3 / 4 < (δ : ℝ) / (cLdn * m ^ lamLdn))
    {M₂ : ℕ} (hM₂_le_n : M₂ ≤ n)
    (hM₂_eq : M₂ = ⌊((β - 2) / (cHub * (β - 1))) ^ (β - 1) *
      ((lamHub / 2) ^ (-(β - 1)) - 1) * w ^ (β - 1)⌋₊ + 1)
    {K : ℕ} (hKn_le_n : K ≤ n)
    (hK_eq : K = ⌊(2 * (β - 2) / (cLdn * cHub ^ lamLdn * (β - 1)) *
      (n : ℝ) ^ ((1 - lamLdn) * (1 / (β - 1))) * w) ^ (β - 1)⌋₊ + 1)
    (hμ_bad_le : ∀ i : Fin n,
      ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ j.1 < K).erase i,
          chungLuEdgeProb (powerLawWeight n β w m) i j ≤
        C_μ * powerLawWeight n β w m i * (n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * w ^ (β - 2))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG_good : ∀ i : Fin n, |(G.degree i : ℝ) - powerLawWeight n β w m i| ≤
      2 * (√(powerLawWeight n β w m i * Real.log n) + Real.log n))
    (hG_bad : ∀ i : Fin n,
      (subsetDegree G i (Finset.univ.filter fun j : Fin n ↦ j.1 < K) : ℝ) ≤
        2 * (∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ j.1 < K).erase i,
          chungLuEdgeProb (powerLawWeight n β w m) i j) + 6 * Real.log n) :
    let A_hub := ((β - 2) / (cHub * (β - 1))) ^ (β - 1)
    let M₁ := ⌊A_hub * (((1 + lamHub) / 2) ^ (-(β - 1)) - 1) * w ^ (β - 1)⌋₊ + 1
    let L := n - K
    let C_ν := max (4 * C_μ) (12 / (lamHub * cHub))
    let ν := 1 - C_ν * ((n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * w ^ (β - 2) +
      (n : ℝ) ^ (-(1 / (β - 1))) * Real.log n)
    (∀ i : Fin n, i.1 < M₁ → i ∈ hubSet G Δ) ∧
    (∀ i : Fin n, i ∈ hubSet G Δ → i.1 < M₂) ∧
    (M₁ : ℝ) ≤ ((hubSet G Δ).card : ℝ) ∧
    ((hubSet G Δ).card : ℝ) ≤ (M₂ : ℝ) ∧
    (∀ j : Fin n, n - L ≤ j.1 → j ∈ lowDegSet G δ) ∧
    (L : ℝ) ≤ ((lowDegSet G δ).card : ℝ) ∧
    IsLocallyStarLike G Δ δ ν := by
  intro A_hub M₁ L C_ν ν
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hβ1 : 0 < β - 1 := by linarith
  have hβ2 : 0 < β - 2 := by linarith
  have hmn_pos : 0 < m := by rw [hmn_eq]; positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let p : ℝ := 1 / (β - 1)
  let μ_hi : ℝ := (1 + lamHub) / 2
  let μ_lo : ℝ := lamHub / 2
  have hμ_hi_pos : 0 < μ_hi := by dsimp only [μ_hi]; positivity
  have hμ_lo_pos : 0 < μ_lo := by dsimp only [μ_lo]; positivity
  have hshift_eq : powerLawShift n β w m = A_hub * w ^ (β - 1) := by
    rw [hmn_eq]; exact powerLawShift_eq_of_cHub hn1 hβ hcHub hwn_pos
  have hM₁_le_M₂ : M₁ ≤ M₂ := by
    rw [hM₂_eq]
    refine Nat.add_le_add_right (Nat.floor_mono (mul_le_mul_of_nonneg_right ?_ (by positivity))) 1
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hrp := Real.rpow_le_rpow_of_nonpos hμ_lo_pos
      (show μ_lo ≤ μ_hi by dsimp only [μ_lo, μ_hi]; linarith) (by linarith : -(β - 1) ≤ 0)
    linarith
  let w_seq : Fin n → ℝ := powerLawWeight n β w m
  let S_bad : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < K
  let err_m := 2 * (√(m * Real.log n) + Real.log n)
  have herr_i : ∀ i : Fin n, |(G.degree i : ℝ) - w_seq i| ≤ err_m := fun i ↦
    (hG_good i).trans (by
      dsimp only [err_m]
      have hw_le := powerLawWeight_le_max hβ hwn_pos hmn_pos i
      gcongr)
  have herr_m_le1 : err_m ≤ ((1 - lamHub) / 4) * m :=
    ((div_lt_iff₀ hmn_pos).mp (herr_m_lt.trans_le (min_le_left _ _))).le
  have herr_m_le2 : err_m ≤ (lamHub / 4) * m :=
    ((div_lt_iff₀ hmn_pos).mp (herr_m_lt.trans_le (min_le_right _ _))).le
  have hΔ_upper : (Δ : ℝ) ≤ (lamHub + (1 - lamHub) / 4) * m := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < lamHub * m)).mp hΔ_lt
    linarith [show (1 + (1 - lamHub) / (4 * lamHub)) * (lamHub * m) =
      (lamHub + (1 - lamHub) / 4) * m by field_simp]
  have hΔ_lower : (3 / 4 : ℝ) * (lamHub * m) ≤ (Δ : ℝ) :=
    ((lt_div_iff₀ (by positivity)).mp hΔ_gt).le
  have hhub_in : ∀ i : Fin n, i.1 < M₁ → i ∈ hubSet G Δ := fun i hi ↦ by
    have hμ_ge1 : 1 ≤ μ_hi ^ (-(β - 1)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hμ_hi_pos
        (by dsimp only [μ_hi]; linarith) (by linarith : -(β - 1) ≤ 0)
    have hfl_nn : 0 ≤ A_hub * (μ_hi ^ (-(β - 1)) - 1) * w ^ (β - 1) :=
      mul_nonneg (mul_nonneg (by dsimp only [A_hub]; positivity) (by linarith)) (by positivity)
    have hi_le : (i.1 : ℝ) ≤ powerLawShift n β w m * (μ_hi ^ (-(β - 1)) - 1) := by
      rw [hshift_eq, mul_right_comm]
      exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hi)).trans (Nat.floor_le hfl_nn)
    have hwi_ge := (mul_le_powerLawWeight_iff hβ hwn_pos hmn_pos hμ_hi_pos i).mpr hi_le
    have hdeg_ge : (Δ : ℝ) ≤ (G.degree i : ℝ) := by
      dsimp only [μ_hi] at hwi_ge
      linarith [(abs_le.mp (herr_i i)).1]
    exact mem_hubSet.mpr (by exact_mod_cast hdeg_ge)
  have hhub_out : ∀ i : Fin n, i ∈ hubSet G Δ → i.1 < M₂ := fun i hi ↦ by
    have hdeg_ge : (Δ : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast mem_hubSet.mp hi
    have hwi_ge : μ_lo * m ≤ w_seq i := by
      dsimp only [μ_lo]; linarith [(abs_le.mp (herr_i i)).2]
    have hi_le := (mul_le_powerLawWeight_iff hβ hwn_pos hmn_pos hμ_lo_pos i).mp hwi_ge
    rw [hshift_eq, mul_right_comm] at hi_le
    have hi_lt : (i.1 : ℝ) < (M₂ : ℝ) := by
      rw [hM₂_eq]; push_cast; exact hi_le.trans_lt (Nat.lt_floor_add_one _)
    exact_mod_cast hi_lt
  have hM₁_card : (M₁ : ℝ) ≤ ((hubSet G Δ).card : ℝ) := by
    rw [← card_filter_val_lt (hM₁_le_M₂.trans hM₂_le_n)]
    exact_mod_cast Finset.card_le_card fun i hi ↦ hhub_in i (Finset.mem_filter.mp hi).2
  have hM₂_card : ((hubSet G Δ).card : ℝ) ≤ (M₂ : ℝ) := by
    rw [← card_filter_val_lt hM₂_le_n]
    exact_mod_cast Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhub_out i hi⟩
  let b_ldn : ℝ := 2 * (β - 2) / (cLdn * cHub ^ lamLdn * (β - 1))
  let B_ldn : ℝ := b_ldn * (n : ℝ) ^ ((1 - lamLdn) * p) * w
  have hlow_in : ∀ j : Fin n, K ≤ j.1 → j ∈ lowDegSet G δ := fun j hj ↦ by
    have hB_pos : 0 < B_ldn := by dsimp only [B_ldn, b_ldn]; positivity
    have hj_gt : B_ldn ^ (β - 1) ≤ powerLawShift n β w m + (j.1 : ℝ) := by
      have hfl : B_ldn ^ (β - 1) < (K : ℝ) := by
        rw [hK_eq]; push_cast; exact Nat.lt_floor_add_one _
      have hjc : (K : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr hj
      linarith [powerLawShift_pos hn1 hβ hwn_pos hmn_pos]
    have hwj_le : w_seq j ≤ (cLdn / 2) * m ^ lamLdn := by
      have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hj_gt
        (show -p ≤ 0 from neg_nonpos.mpr (by dsimp only [p]; positivity))
      have hBp : (B_ldn ^ (β - 1)) ^ (-p) = B_ldn⁻¹ := by
        dsimp only [p]
        rw [← Real.rpow_mul hB_pos.le, mul_neg, mul_one_div_cancel hβ1.ne', Real.rpow_neg_one]
      have hm_ldn : m ^ lamLdn = cHub ^ lamLdn * (n : ℝ) ^ (lamLdn * p) := by
        rw [hmn_eq, Real.mul_rpow hcHub.le (by positivity), ← Real.rpow_mul hn_pos.le,
          mul_comm (1 / (β - 1)) lamLdn]
      calc w_seq j ≤ ((β - 2) / (β - 1)) * w * (n : ℝ) ^ p * B_ldn⁻¹ :=
            hBp ▸ mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ = (cLdn / 2) * cHub ^ lamLdn *
              ((n : ℝ) ^ p * ((n : ℝ) ^ ((1 - lamLdn) * p))⁻¹) := by
            dsimp only [B_ldn, b_ldn]; field_simp
        _ = (cLdn / 2) * m ^ lamLdn := by
            rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos, hm_ldn, mul_assoc]
            congr 3; ring
    have hδ_ge : (3 / 4 : ℝ) * (cLdn * m ^ lamLdn) ≤ (δ : ℝ) :=
      ((lt_div_iff₀ (by positivity)).mp hδ_gt).le
    have herr_ldn_le : 2 * (√(((cLdn / 2) * m ^ lamLdn) * Real.log n) + Real.log n) ≤
        (1 / 2 : ℝ) * ((cLdn / 2) * m ^ lamLdn) :=
      ((div_lt_iff₀ (by positivity)).mp herr_ldn_lt).le
    have hsq_mono : √(w_seq j * Real.log n) ≤ √(((cLdn / 2) * m ^ lamLdn) * Real.log n) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hwj_le hlog_pos.le)
    have hdeg_le : (G.degree j : ℝ) ≤ (δ : ℝ) := by linarith [(abs_le.mp (hG_good j)).2]
    exact mem_lowDegSet.mpr (by exact_mod_cast hdeg_le)
  have hLn_le_n : L ≤ n := Nat.sub_le n K
  have hlow_sub : ∀ j : Fin n, n - L ≤ j.1 → j ∈ lowDegSet G δ := fun j hj ↦
    hlow_in j ((Nat.sub_sub_self hKn_le_n) ▸ hj)
  have hL_card : (L : ℝ) ≤ ((lowDegSet G δ).card : ℝ) := by
    rw [← card_filter_ge_sub hLn_le_n]
    exact_mod_cast Finset.card_le_card fun j hj ↦ hlow_sub j (Finset.mem_filter.mp hj).2
  have hlsl : IsLocallyStarLike G Δ δ ν := by
    rw [isLocallyStarLike_def]
    intro i hi
    have hdeg_ge_Δ : (Δ : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast mem_hubSet.mp hi
    have hdeg_ge_half : ((lamHub * cHub) / 2) * (n : ℝ) ^ p ≤ (G.degree i : ℝ) := by
      have hhalf : (1 / 2 : ℝ) * (lamHub * m) ≤ (G.degree i : ℝ) := by linarith
      simpa [hmn_eq, p, mul_assoc, mul_left_comm, div_eq_mul_inv] using hhalf
    have hdeg_pos_real : 0 < (G.degree i : ℝ) := lt_of_lt_of_le (by positivity) hdeg_ge_half
    have hwi_div : w_seq i / (G.degree i : ℝ) ≤ 2 := (div_le_iff₀ hdeg_pos_real).mpr
      (by linarith [(abs_le.mp (herr_i i)).1])
    have hnot_bad := hG_bad i
    have hdiv_log : 6 * Real.log n / (G.degree i : ℝ) ≤
        C_ν * ((n : ℝ) ^ (-p) * Real.log n) := by
      calc 6 * Real.log n / (G.degree i : ℝ)
          ≤ 6 * Real.log n / (((lamHub * cHub) / 2) * (n : ℝ) ^ p) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hdeg_ge_half
        _ = (12 / (lamHub * cHub)) * ((n : ℝ) ^ (-p) * Real.log n) := by
            rw [Real.rpow_neg hn_pos.le]; field_simp; ring
        _ ≤ C_ν * ((n : ℝ) ^ (-p) * Real.log n) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hdiv_μ : 2 * (∑ j ∈ S_bad.erase i, chungLuEdgeProb w_seq i j) / (G.degree i : ℝ) ≤
        C_ν * ((n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * w ^ (β - 2)) := by
      calc 2 * (∑ j ∈ S_bad.erase i, chungLuEdgeProb w_seq i j) / (G.degree i : ℝ)
          ≤ 2 * (C_μ * w_seq i * (n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * w ^ (β - 2)) /
              (G.degree i : ℝ) := by gcongr; exact hμ_bad_le i
        _ = 2 * C_μ * (w_seq i / (G.degree i : ℝ)) *
              ((n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * w ^ (β - 2)) := by ring
        _ ≤ (4 * C_μ) * ((n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * w ^ (β - 2)) := by
            have h4 : 2 * C_μ * (w_seq i / (G.degree i : ℝ)) ≤ 4 * C_μ := by nlinarith
            exact mul_le_mul_of_nonneg_right h4 (by positivity)
        _ ≤ C_ν * ((n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * w ^ (β - 2)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h1sub := (one_sub_starLikeIndexAt_le_subsetDegree_div
      (Nat.cast_pos.mp hdeg_pos_real) hlow_in).trans
      ((div_le_div_of_nonneg_right hnot_bad hdeg_pos_real.le).trans
        ((add_div _ _ _).trans_le (add_le_add hdiv_μ hdiv_log)))
    dsimp only [ν, p] at h1sub ⊢; linarith
  exact ⟨hhub_in, hhub_out, hM₁_card, hM₂_card, hlow_sub, hL_card, hlsl⟩

private lemma setOf_forall_decidableRel {n : ℕ}
    (P : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Prop)
    [inst₀ : ∀ G : SimpleGraph (Fin n), DecidableRel G.Adj] :
    {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj], P G} =
      {G : SimpleGraph (Fin n) | @P G (inst₀ G)} := by
  ext G
  exact ⟨fun h ↦ @h (inst₀ G), fun h inst ↦ Subsingleton.elim inst (inst₀ G) ▸ h⟩

/-- **Locally star-like structure of Chung--Lu power-law random graphs** (`thm:loc_starlike_PL`):
for `2 < β`, `m n = cHub * n ^ (1 / (β - 1))`, `w₀ ≤ w n = o(n ^ (lamLdn / (β - 1)))`,
`Δ n ~ lamHub * m n`, and `δ n ~ cLdn * m n ^ lamLdn`, with probability at least
`1 - 2 * n ^ (-1 / 5)` eventually:
* all first `M₁ n` vertices belong to `hubSet G (Δ n)` and `hubSet G (Δ n)` is contained in the
  first `M₂ n` vertices, with `c₁ * w n ^ (β - 1) ≤ M₁ n ≤ #(hubSet G (Δ n)) ≤ M₂ n ≤
  c₂ * w n ^ (β - 1)`;
* all last `L n` vertices (`n - L n ≤ j.1`) belong to `lowDegSet G (δ n)` with `L n / n → 1` and
  `1 - C_L * n ^ (-lamLdn) * w n ^ (β - 1) ≤ L n / n`;
* `G` is `(Δ n, δ n, ν n)`-locally star-like with
  `1 - C_ν * (n ^ (-lamLdn * (β - 2) / (β - 1)) * w n ^ (β - 2) + n ^ (-1 / (β - 1)) * log n) ≤
  ν n` and `ν n → 1`. -/
theorem powerLaw_locallyStarLike_theorem {β cHub lamHub cLdn lamLdn w₀ : ℝ}
    (hβ : 2 < β) (hcHub : 0 < cHub) (hlamHub0 : 0 < lamHub) (hlamHub1 : lamHub < 1)
    (hcLdn : 0 < cLdn) (hlamLdn0 : 0 < lamLdn) (hlamLdn1 : lamLdn < 1) (hw₀ : 0 < w₀)
    {w m : ℕ → ℝ} (hw_ge : ∀ᶠ n in atTop, w₀ ≤ w n)
    (hw_o : Tendsto (fun n : ℕ ↦ w n / (n : ℝ) ^ (lamLdn / (β - 1))) atTop (𝓝 0))
    (hm_eq : ∀ᶠ n in atTop, m n = cHub * (n : ℝ) ^ (1 / (β - 1)))
    (hadm : ∀ᶠ n in atTop, IsChungLuAdmissible (powerLawWeight n β (w n) (m n)))
    {Δ δ : ℕ → ℕ} (hΔ : Tendsto (fun n : ℕ ↦ (Δ n : ℝ) / (lamHub * m n)) atTop (𝓝 1))
    (hδ : Tendsto (fun n : ℕ ↦ (δ n : ℝ) / (cLdn * m n ^ lamLdn)) atTop (𝓝 1)) :
    ∃ (M₁ M₂ L : ℕ → ℕ) (ν : ℕ → ℝ) (c₁ c₂ C_L C_ν : ℝ),
      0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < C_L ∧ 0 < C_ν ∧
      Tendsto (fun n : ℕ ↦ (L n : ℝ) / (n : ℝ)) atTop (𝓝 1) ∧
      Tendsto ν atTop (𝓝 1) ∧
      (∀ᶠ n : ℕ in atTop,
        M₁ n ≤ M₂ n ∧ M₂ n ≤ n ∧ L n ≤ n ∧
        c₁ * (w n) ^ (β - 1) ≤ (M₁ n : ℝ) ∧ (M₂ n : ℝ) ≤ c₂ * (w n) ^ (β - 1) ∧
        1 - C_L * (n : ℝ) ^ (-lamLdn) * (w n) ^ (β - 1) ≤ (L n : ℝ) / (n : ℝ) ∧
        ν n ≤ 1 ∧
        1 - C_ν * ((n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * (w n) ^ (β - 2) +
            (n : ℝ) ^ (-(1 / (β - 1))) * Real.log n) ≤ ν n ∧
        1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
          (chungLuMeasure (powerLawWeight n β (w n) (m n))).real
            {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
              (∀ i : Fin n, i.1 < M₁ n → i ∈ hubSet G (Δ n)) ∧
              (∀ i : Fin n, i ∈ hubSet G (Δ n) → i.1 < M₂ n) ∧
              (M₁ n : ℝ) ≤ ((hubSet G (Δ n)).card : ℝ) ∧
              ((hubSet G (Δ n)).card : ℝ) ≤ (M₂ n : ℝ) ∧
              (∀ j : Fin n, n - L n ≤ j.1 → j ∈ lowDegSet G (δ n)) ∧
              (L n : ℝ) ≤ ((lowDegSet G (δ n)).card : ℝ) ∧
              IsLocallyStarLike G (Δ n) (δ n) (ν n)}) := by
  classical
  simp_rw [setOf_forall_decidableRel]
  obtain ⟨hp, _, -, hq0⟩ := inv_sub_one_bounds hβ
  have hβ1 : 0 < β - 1 := by linarith
  have hβ2 : 0 < β - 2 := by linarith
  let p : ℝ := 1 / (β - 1)
  let q : ℝ := (β - 2) / (β - 1)
  let A_hub : ℝ := ((β - 2) / (cHub * (β - 1))) ^ (β - 1)
  let μ_hi : ℝ := (1 + lamHub) / 2
  let μ_lo : ℝ := lamHub / 2
  have hμ_hi_pos : 0 < μ_hi := by dsimp only [μ_hi]; positivity
  have hμ_lo_pos : 0 < μ_lo := by dsimp only [μ_lo]; positivity
  have hhi_fac : 0 < μ_hi ^ (-(β - 1)) - 1 := by
    have hlt1 : μ_hi < 1 := by dsimp only [μ_hi]; linarith
    have : 1 < μ_hi ^ (-(β - 1)) := by
      rw [Real.rpow_neg hμ_hi_pos.le, one_lt_inv₀ (Real.rpow_pos_of_pos hμ_hi_pos _)]
      simpa using Real.rpow_lt_rpow hμ_hi_pos.le hlt1 hβ1
    linarith
  let c₁ : ℝ := A_hub * (μ_hi ^ (-(β - 1)) - 1)
  let c₂ : ℝ := A_hub * (μ_lo ^ (-(β - 1)) - 1) + w₀ ^ (-(β - 1))
  have hc₁_pos : 0 < c₁ := mul_pos (by positivity) hhi_fac
  have hmono_mu : c₁ ≤ A_hub * (μ_lo ^ (-(β - 1)) - 1) := by
    dsimp only [c₁]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hrp := Real.rpow_le_rpow_of_nonpos hμ_lo_pos
      (show μ_lo ≤ μ_hi by dsimp only [μ_lo, μ_hi]; linarith) (by linarith : -(β - 1) ≤ 0)
    linarith
  have hc₁₂ : c₁ ≤ c₂ := by
    have hw0_nn : 0 ≤ w₀ ^ (-(β - 1)) := by positivity
    dsimp only [c₂]; linarith
  let M₁ : ℕ → ℕ := fun n ↦ ⌊c₁ * (w n) ^ (β - 1)⌋₊ + 1
  let M₂ : ℕ → ℕ := fun n ↦ ⌊A_hub * (μ_lo ^ (-(β - 1)) - 1) * (w n) ^ (β - 1)⌋₊ + 1
  let b_ldn : ℝ := 2 * (β - 2) / (cLdn * cHub ^ lamLdn * (β - 1))
  have hb_ldn : 0 < b_ldn := by positivity
  let B_ldn : ℕ → ℝ := fun n ↦ b_ldn * (n : ℝ) ^ ((1 - lamLdn) * p) * w n
  let c_K : ℝ := b_ldn ^ (β - 1)
  let K : ℕ → ℕ := fun n ↦ ⌊(B_ldn n) ^ (β - 1)⌋₊ + 1
  let L : ℕ → ℕ := fun n ↦ n - K n
  let C_L : ℝ := c_K + w₀ ^ (-(β - 1))
  have hC_L_pos : 0 < C_L := by positivity
  have hw_pos : ∀ᶠ n in atTop, 0 < w n := hw_ge.mono fun _ h ↦ lt_of_lt_of_le hw₀ h
  have hm_pos : ∀ᶠ n in atTop, 0 < m n := by
    filter_upwards [eventually_ge_atTop 1, hm_eq] with n hn hmn
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [hmn]; positivity
  have hr_pow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-lamLdn) * (w n) ^ (β - 1)) atTop (𝓝 0) := by
    refine (hw_o.rpow_const_nhds_zero hβ1).congr' ?_
    filter_upwards [eventually_ge_atTop 1, hw_pos] with n _ hwn
    rw [Real.div_rpow hwn.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg n),
      div_mul_cancel₀ _ hβ1.ne', div_eq_inv_mul, ← Real.rpow_neg (Nat.cast_nonneg n)]
  have hB_pow : ∀ n : ℕ, 0 ≤ w n →
      (B_ldn n) ^ (β - 1) = c_K * (n : ℝ) ^ (1 - lamLdn) * (w n) ^ (β - 1) := fun n hwn ↦ by
    dsimp only [B_ldn, c_K, p]
    rw [Real.mul_rpow (by positivity) hwn, Real.mul_rpow hb_ldn.le (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg n), mul_assoc (1 - lamLdn), one_div_mul_cancel hβ1.ne',
      mul_one]
  have hK_le : ∀ᶠ n : ℕ in atTop, (K n : ℝ) ≤ C_L * (n : ℝ) ^ (1 - lamLdn) * (w n) ^ (β - 1) := by
    filter_upwards [eventually_ge_atTop 1, hw_ge] with n hn hwn
    have hn_rpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 - lamLdn) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by linarith)
    have hw1 : (1 : ℝ) ≤ w₀ ^ (-(β - 1)) * (w n) ^ (β - 1) := by
      rw [Real.rpow_neg hw₀.le]
      exact (one_le_inv_mul₀ (Real.rpow_pos_of_pos hw₀ _)).mpr
        (Real.rpow_le_rpow hw₀.le hwn hβ1.le)
    have hwn_pos : 0 < w n := lt_of_lt_of_le hw₀ hwn
    have hfl : (⌊(B_ldn n) ^ (β - 1)⌋₊ : ℝ) ≤ c_K * (n : ℝ) ^ (1 - lamLdn) * (w n) ^ (β - 1) := by
      rw [← hB_pow n hwn_pos.le]; exact Nat.floor_le (by positivity)
    dsimp only [K, C_L]; push_cast
    nlinarith [Real.rpow_nonneg hw₀.le (-(β - 1)), Real.rpow_nonneg hwn_pos.le (β - 1)]
  have hK_div_n : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa using hr_pow.const_mul C_L)
    filter_upwards [eventually_ge_atTop 1, hK_le] with n hn hKn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    calc (K n : ℝ) / (n : ℝ)
        ≤ (C_L * (n : ℝ) ^ (1 - lamLdn) * (w n) ^ (β - 1)) / (n : ℝ) := by gcongr
      _ = C_L * (((n : ℝ) ^ (1 - lamLdn) * (n : ℝ) ^ (-1 : ℝ)) * (w n) ^ (β - 1)) := by
          rw [Real.rpow_neg_one]; ring
      _ = C_L * ((n : ℝ) ^ (-lamLdn) * (w n) ^ (β - 1)) := by
          rw [← Real.rpow_add hn_pos]; ring_nf
  have hL_lim : Tendsto (fun n : ℕ ↦ (L n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine (show Tendsto (fun n ↦ 1 - (K n : ℝ) / (n : ℝ)) atTop (𝓝 1) by
      simpa using tendsto_const_nhds.sub hK_div_n).congr' ?_
    filter_upwards [eventually_ge_atTop 1, hK_div_n.eventually (Iio_mem_nhds zero_lt_one)]
      with n hn hlt1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hKn_le : K n ≤ n := by exact_mod_cast ((div_lt_one hn_pos).mp hlt1).le
    dsimp only [L]; rw [Nat.cast_sub hKn_le, sub_div, div_self hn_pos.ne']
  let C_μ : ℝ := 2 * (cHub * w₀ ^ (-(β - 1)) + C_L ^ q)
  let C_ν : ℝ := max (4 * C_μ) (12 / (lamHub * cHub))
  have hC_ν_pos : 0 < C_ν := lt_of_lt_of_le (by positivity : 0 < 12 / (lamHub * cHub))
    (le_max_right _ _)
  let ν : ℕ → ℝ := fun n ↦
    1 - C_ν * ((n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * (w n) ^ (β - 2) +
      (n : ℝ) ^ (-(1 / (β - 1))) * Real.log n)
  have hν_lim : Tendsto ν atTop (𝓝 1) := by
    have ht1 : Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * (w n) ^ (β - 2)) atTop (𝓝 0) := by
      refine (hw_o.rpow_const_nhds_zero hβ2).congr' ?_
      filter_upwards [eventually_ge_atTop 1, hw_pos] with n _ hwn
      rw [Real.div_rpow hwn.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg n),
        div_eq_inv_mul, ← Real.rpow_neg (Nat.cast_nonneg n)]
      congr 2; ring
    have ht2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / (β - 1))) * Real.log n) atTop (𝓝 0) := by
      refine (tendsto_log_div_natCast_rpow hp).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_inv_mul]
    simpa [ν] using tendsto_const_nhds.sub ((ht1.add ht2).const_mul C_ν)
  have herr_m : Tendsto (fun n : ℕ ↦ 2 * (√(m n * Real.log n) + Real.log n) / m n)
      atTop (𝓝 0) := by
    refine tendsto_concErr_div hm_pos ?_
    refine (show Tendsto (fun n : ℕ ↦ cHub⁻¹ * (Real.log n / (n : ℝ) ^ p)) atTop (𝓝 0) by
      have h0 := (tendsto_log_div_natCast_rpow hp).const_mul cHub⁻¹
      rwa [mul_zero] at h0).congr' ?_
    filter_upwards [hm_eq] with n hmn; rw [hmn]; dsimp only [p]; ring
  have herr_ldn : Tendsto (fun n : ℕ ↦
      2 * (√(((cLdn / 2) * m n ^ lamLdn) * Real.log n) + Real.log n) /
        ((cLdn / 2) * m n ^ lamLdn)) atTop (𝓝 0) := by
    have ha_pos : ∀ᶠ n in atTop, 0 < (cLdn / 2) * m n ^ lamLdn :=
      hm_pos.mono fun _ hmn ↦ by positivity
    refine tendsto_concErr_div ha_pos ?_
    have hexp : 0 < lamLdn * p := by positivity
    refine (show Tendsto (fun n : ℕ ↦ ((cLdn / 2) * cHub ^ lamLdn)⁻¹ *
        (Real.log n / (n : ℝ) ^ (lamLdn * p))) atTop (𝓝 0) by
      have h0 := (tendsto_log_div_natCast_rpow hexp).const_mul ((cLdn / 2) * cHub ^ lamLdn)⁻¹
      rwa [mul_zero] at h0).congr' ?_
    filter_upwards [hm_eq] with n hmn
    rw [hmn, Real.mul_rpow hcHub.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg n),
      mul_comm p lamLdn]
    ring
  obtain ⟨hwm, hmnw⟩ := tendsto_div_mul_zero_of_cHub hβ hcHub hlamLdn1.le hw₀ hw_ge hm_eq hw_o
  have hsum_half : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * ((n : ℝ) * w n) ≤ ∑ k : Fin n, powerLawWeight n β (w n) (m n) k := by
    filter_upwards [eventually_ge_atTop 1, hw_pos,
      (tendsto_sum_powerLawWeight_div hβ hw_pos hm_pos hwm hmnw).eventually
        (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hwn hgt
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact ((lt_div_iff₀ (by positivity)).mp hgt).le
  have hM₂_div_n : Tendsto (fun n : ℕ ↦ (c₂ * (w n) ^ (β - 1)) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hr_pow.const_mul c₂)
    · filter_upwards [hw_pos] with n _
      have : 0 < c₂ := lt_of_lt_of_le hc₁_pos hc₁₂
      positivity
    · filter_upwards [eventually_ge_atTop 1, hw_pos] with n hn _
      have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁_pos hc₁₂
      have hn_le : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-lamLdn) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith)
      calc (c₂ * (w n) ^ (β - 1)) / (n : ℝ)
          = c₂ * ((n : ℝ) ^ (-1 : ℝ) * (w n) ^ (β - 1)) := by rw [Real.rpow_neg_one]; ring
        _ ≤ c₂ * ((n : ℝ) ^ (-lamLdn) * (w n) ^ (β - 1)) := by gcongr
  refine ⟨M₁, M₂, L, ν, c₁, c₂, C_L, C_ν, hc₁_pos, hc₁₂, hC_L_pos, hC_ν_pos, hL_lim, hν_lim, ?_⟩
  have h1_lt : (1 : ℝ) < 1 + (1 - lamHub) / (4 * lamHub) :=
    lt_add_of_pos_right 1 (div_pos (sub_pos.mpr hlamHub1) (by positivity))
  filter_upwards [eventually_ge_atTop 3, hw_ge, hm_eq, hadm, hsum_half, hK_le,
    hK_div_n.eventually (Iio_mem_nhds zero_lt_one),
    hM₂_div_n.eventually (Iio_mem_nhds zero_lt_one),
    herr_m.eventually (Iio_mem_nhds (by positivity : 0 < min ((1 - lamHub) / 4) (lamHub / 4))),
    herr_ldn.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hΔ.eventually (Iio_mem_nhds h1_lt),
    hΔ.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)),
    hδ.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))]
    with n hn3 hwn_ge hmn_eq hadm_n hsum_n hKn_le hKn_lt1 hM₂_lt1
      herr_m_lt herr_ldn_lt hΔ_lt hΔ_gt hδ_gt
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hwn_pos : 0 < w n := lt_of_lt_of_le hw₀ hwn_ge
  have hM₁_le_M₂ : M₁ n ≤ M₂ n := Nat.add_le_add_right
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hmono_mu (by positivity))) 1
  have hc₁_le_M₁ : c₁ * (w n) ^ (β - 1) ≤ (M₁ n : ℝ) := by
    dsimp only [M₁]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hM₂_le_c₂ : (M₂ n : ℝ) ≤ c₂ * (w n) ^ (β - 1) := by
    have hw1 : (1 : ℝ) ≤ w₀ ^ (-(β - 1)) * (w n) ^ (β - 1) := by
      rw [Real.rpow_neg hw₀.le]
      exact (one_le_inv_mul₀ (Real.rpow_pos_of_pos hw₀ _)).mpr
        (Real.rpow_le_rpow hw₀.le hwn_ge hβ1.le)
    have hnn : 0 ≤ A_hub * (μ_lo ^ (-(β - 1)) - 1) * (w n) ^ (β - 1) :=
      (mul_le_mul_of_nonneg_right hmono_mu (by positivity)).trans' (by positivity)
    have hfl := Nat.floor_le hnn
    dsimp only [M₂, c₂]; push_cast; linarith
  have hM₂_le_n : M₂ n ≤ n := by
    exact_mod_cast (hM₂_le_c₂.trans_lt ((div_lt_one hn_pos).mp hM₂_lt1)).le
  have hKn_le_n : K n ≤ n := by exact_mod_cast ((div_lt_one hn_pos).mp hKn_lt1).le
  have hLn_le_n : L n ≤ n := Nat.sub_le n (K n)
  have hLn_div : 1 - C_L * (n : ℝ) ^ (-lamLdn) * (w n) ^ (β - 1) ≤ (L n : ℝ) / (n : ℝ) := by
    dsimp only [L]; rw [Nat.cast_sub hKn_le_n, sub_div, div_self hn_pos.ne']
    have hdiv : (K n : ℝ) / (n : ℝ) ≤ C_L * (n : ℝ) ^ (-lamLdn) * (w n) ^ (β - 1) := by
      calc (K n : ℝ) / (n : ℝ)
          ≤ (C_L * (n : ℝ) ^ (1 - lamLdn) * (w n) ^ (β - 1)) / (n : ℝ) := by gcongr
        _ = C_L * ((n : ℝ) ^ (1 - lamLdn) * (n : ℝ) ^ (-1 : ℝ)) * (w n) ^ (β - 1) := by
            rw [Real.rpow_neg_one]; ring
        _ = C_L * (n : ℝ) ^ (-lamLdn) * (w n) ^ (β - 1) := by
            rw [← Real.rpow_add hn_pos]; ring_nf
    linarith
  have hν_le_one : ν n ≤ 1 := by
    dsimp only [ν]
    have : 0 ≤ C_ν * ((n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * (w n) ^ (β - 2) +
        (n : ℝ) ^ (-(1 / (β - 1))) * Real.log n) := by positivity
    linarith
  refine ⟨hM₁_le_M₂, hM₂_le_n, hLn_le_n, hc₁_le_M₁, hM₂_le_c₂, hLn_div, hν_le_one, le_rfl, ?_⟩
  let w_seq : Fin n → ℝ := powerLawWeight n β (w n) (m n)
  let S_bad : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < K n
  let Good : Set (SimpleGraph (Fin n)) :=
    {G | ∀ i : Fin n, |(G.degree i : ℝ) - w_seq i| ≤ 2 * (√(w_seq i * Real.log n) + Real.log n)}
  let BadSub : Set (SimpleGraph (Fin n)) :=
    ⋃ i ∈ (Finset.univ : Finset (Fin n)),
      {G | 2 * (∑ j ∈ S_bad.erase i, chungLuEdgeProb w_seq i j) + 6 * Real.log n <
        (subsetDegree G i S_bad : ℝ)}
  have hsub_target : Good ∩ BadSubᶜ ⊆
      {G : SimpleGraph (Fin n) |
        (∀ i : Fin n, i.1 < M₁ n → i ∈ hubSet G (Δ n)) ∧
        (∀ i : Fin n, i ∈ hubSet G (Δ n) → i.1 < M₂ n) ∧
        (M₁ n : ℝ) ≤ ((hubSet G (Δ n)).card : ℝ) ∧
        ((hubSet G (Δ n)).card : ℝ) ≤ (M₂ n : ℝ) ∧
        (∀ j : Fin n, n - L n ≤ j.1 → j ∈ lowDegSet G (δ n)) ∧
        (L n : ℝ) ≤ ((lowDegSet G (δ n)).card : ℝ) ∧
        IsLocallyStarLike G (Δ n) (δ n) (ν n)} := fun G ⟨hG_good, hG_bad⟩ ↦
    powerLaw_locallyStarLike_on_good hn3 hβ hcHub hlamHub0 hlamHub1 hcLdn hwn_pos hmn_eq
      (by positivity) herr_m_lt herr_ldn_lt hΔ_lt hΔ_gt hδ_gt hM₂_le_n rfl
      hKn_le_n rfl
      (powerLaw_badSubset_expected_le hn1 hKn_le_n hβ hcHub hlamLdn1.le hw₀ hC_L_pos hwn_ge
        hmn_eq hadm_n hsum_n hKn_le)
      G hG_good (fun i ↦ by
        by_contra hgt
        exact hG_bad (Set.mem_biUnion (Finset.mem_univ i) (lt_of_not_ge hgt)))
  have hgood_compl : (chungLuMeasure w_seq).real Goodᶜ ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
    rw [probReal_compl_eq_one_sub (Set.toFinite Good).measurableSet]
    have hconc := powerLaw_degree_concentration hadm_n hn1
    rw [setOf_forall_decidableRel] at hconc
    linarith
  have hbad_prob := chungLu_badSubset_union_bound hn3 hadm_n S_bad
  have hcompl_le : (chungLuMeasure w_seq).real (Good ∩ BadSubᶜ)ᶜ ≤
      2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
    rw [Set.compl_inter, compl_compl]
    exact (measureReal_union_le _ _).trans (by linarith)
  have hinter_ge : 1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
      (chungLuMeasure w_seq).real (Good ∩ BadSubᶜ) := by
    linarith [probReal_compl_eq_one_sub (μ := chungLuMeasure w_seq)
      (Set.toFinite (Good ∩ BadSubᶜ)).measurableSet]
  exact hinter_ge.trans (measureReal_mono hsub_target)

/-- Specialization of `powerLaw_locallyStarLike_theorem` when `lamLdn * (β - 2) < 1` (holding
automatically for all `2 < β ≤ 3` and `lamLdn ∈ (0, 1)`), recovering the single-term star-like rate
`1 - C_ν * n ^ (-lamLdn * (β - 2) / (β - 1)) * w n ^ (β - 2) ≤ ν n` in `sec:intro_informa_PL` and
`thm:loc_starlike_PL`. -/
theorem powerLaw_locallyStarLike_of_mul_lt_one {β cHub lamHub cLdn lamLdn w₀ : ℝ}
    (hβ : 2 < β) (hcHub : 0 < cHub) (hlamHub0 : 0 < lamHub) (hlamHub1 : lamHub < 1)
    (hcLdn : 0 < cLdn) (hlamLdn0 : 0 < lamLdn) (hlamLdn1 : lamLdn < 1)
    (hlam_lt : lamLdn * (β - 2) < 1) (hw₀ : 0 < w₀)
    {w m : ℕ → ℝ} (hw_ge : ∀ᶠ n in atTop, w₀ ≤ w n)
    (hw_o : Tendsto (fun n : ℕ ↦ w n / (n : ℝ) ^ (lamLdn / (β - 1))) atTop (𝓝 0))
    (hm_eq : ∀ᶠ n in atTop, m n = cHub * (n : ℝ) ^ (1 / (β - 1)))
    (hadm : ∀ᶠ n in atTop, IsChungLuAdmissible (powerLawWeight n β (w n) (m n)))
    {Δ δ : ℕ → ℕ} (hΔ : Tendsto (fun n : ℕ ↦ (Δ n : ℝ) / (lamHub * m n)) atTop (𝓝 1))
    (hδ : Tendsto (fun n : ℕ ↦ (δ n : ℝ) / (cLdn * m n ^ lamLdn)) atTop (𝓝 1)) :
    ∃ (M₁ M₂ L : ℕ → ℕ) (ν : ℕ → ℝ) (c₁ c₂ C_L C_ν : ℝ),
      0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < C_L ∧ 0 < C_ν ∧
      Tendsto (fun n : ℕ ↦ (L n : ℝ) / (n : ℝ)) atTop (𝓝 1) ∧
      Tendsto ν atTop (𝓝 1) ∧
      (∀ᶠ n : ℕ in atTop,
        M₁ n ≤ M₂ n ∧ M₂ n ≤ n ∧ L n ≤ n ∧
        c₁ * (w n) ^ (β - 1) ≤ (M₁ n : ℝ) ∧ (M₂ n : ℝ) ≤ c₂ * (w n) ^ (β - 1) ∧
        1 - C_L * (n : ℝ) ^ (-lamLdn) * (w n) ^ (β - 1) ≤ (L n : ℝ) / (n : ℝ) ∧
        ν n ≤ 1 ∧
        1 - C_ν * (n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * (w n) ^ (β - 2) ≤ ν n ∧
        1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
          (chungLuMeasure (powerLawWeight n β (w n) (m n))).real
            {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
              (∀ i : Fin n, i.1 < M₁ n → i ∈ hubSet G (Δ n)) ∧
              (∀ i : Fin n, i ∈ hubSet G (Δ n) → i.1 < M₂ n) ∧
              (M₁ n : ℝ) ≤ ((hubSet G (Δ n)).card : ℝ) ∧
              ((hubSet G (Δ n)).card : ℝ) ≤ (M₂ n : ℝ) ∧
              (∀ j : Fin n, n - L n ≤ j.1 → j ∈ lowDegSet G (δ n)) ∧
              (L n : ℝ) ≤ ((lowDegSet G (δ n)).card : ℝ) ∧
              IsLocallyStarLike G (Δ n) (δ n) (ν n)}) := by
  obtain ⟨M₁, M₂, L, ν, c₁, c₂, C_L, C_ν₀, hc₁, hc₁₂, hCL, hCν₀, hL_lim, hν_lim, hev⟩ :=
    powerLaw_locallyStarLike_theorem hβ hcHub hlamHub0 hlamHub1 hcLdn hlamLdn0 hlamLdn1 hw₀
      hw_ge hw_o hm_eq hadm hΔ hδ
  have hβ1 : 0 < β - 1 := by linarith
  have hβ2 : 0 < β - 2 := by linarith
  let r : ℝ := (1 - lamLdn * (β - 2)) / (β - 1)
  have hr : 0 < r := div_pos (by linarith) hβ1
  have hlog_dom : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(1 / (β - 1))) * Real.log n ≤
        (n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * (w n) ^ (β - 2) := by
    filter_upwards [eventually_ge_atTop 1, hw_ge, (tendsto_log_div_natCast_rpow hr).eventually
      (Iio_mem_nhds (by positivity : 0 < w₀ ^ (β - 2)))] with n hn hwn hlt_n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_le := ((div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos r)).mp hlt_n).le
    calc (n : ℝ) ^ (-(1 / (β - 1))) * Real.log n
        ≤ (n : ℝ) ^ (-(1 / (β - 1))) * (w₀ ^ (β - 2) * (n : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = ((n : ℝ) ^ (-(1 / (β - 1))) * (n : ℝ) ^ r) * w₀ ^ (β - 2) := by ring
      _ = (n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * w₀ ^ (β - 2) := by
          rw [← Real.rpow_add hn_pos]; congr 2; dsimp only [r]; field_simp; ring
      _ ≤ (n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * (w n) ^ (β - 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw₀.le hwn hβ2.le) (by positivity)
  refine ⟨M₁, M₂, L, ν, c₁, c₂, C_L, 2 * C_ν₀, hc₁, hc₁₂, hCL, by positivity,
    hL_lim, hν_lim, ?_⟩
  filter_upwards [hev, hlog_dom] with n ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ hdom
  exact ⟨h1, h2, h3, h4, h5, h6, h7, by linarith [mul_le_mul_of_nonneg_left hdom hCν₀.le], h9⟩

/-! ## Section 4: Concrete Intended-Domain Non-Vacuity Witness -/

/-- Concrete intended-domain non-vacuity instantiation of `powerLaw_locallyStarLike_of_mul_lt_one`
for `β = 3`, `cHub = 1`, `lamHub = 1 / 2`, `cLdn = 1`, `lamLdn = 1 / 2`, `w n = 2`,
`m n = n ^ (1 / 2)`, `Δ n = ⌊(1 / 2) * n ^ (1 / 2)⌋₊`, and `δ n = ⌊n ^ (1 / 4)⌋₊`. -/
theorem exists_powerLaw_locallyStarLike_witness :
    let m : ℕ → ℝ := fun n ↦ 1 * (n : ℝ) ^ (1 / (3 - 1 : ℝ))
    let Δ : ℕ → ℕ := fun n ↦ ⌊(1 / 2 : ℝ) * m n⌋₊
    let δ : ℕ → ℕ := fun n ↦ ⌊1 * m n ^ (1 / 2 : ℝ)⌋₊
    ∃ (M₁ M₂ L : ℕ → ℕ) (ν : ℕ → ℝ) (c₁ c₂ C_L C_ν : ℝ),
      0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < C_L ∧ 0 < C_ν ∧
      Tendsto (fun n : ℕ ↦ (L n : ℝ) / (n : ℝ)) atTop (𝓝 1) ∧
      Tendsto ν atTop (𝓝 1) ∧
      (∀ᶠ n : ℕ in atTop,
        IsChungLuAdmissible (powerLawWeight n 3 2 (m n)) ∧
        1 ≤ M₁ n ∧ M₁ n ≤ M₂ n ∧ M₂ n ≤ n ∧ L n ≤ n ∧
        0 < ν n ∧ ν n ≤ 1 ∧
        1 - C_ν * (n : ℝ) ^ (-(1 / 4 : ℝ)) * 2 ≤ ν n ∧
        0 < 1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ∧
        1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
          (chungLuMeasure (powerLawWeight n 3 2 (m n))).real
            {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
              (hubSet G (Δ n)).Nonempty ∧
              (∀ i : Fin n, i.1 < M₁ n → i ∈ hubSet G (Δ n)) ∧
              ((hubSet G (Δ n)).card : ℝ) ≤ (M₂ n : ℝ) ∧
              (L n : ℝ) ≤ ((lowDegSet G (δ n)).card : ℝ) ∧
              IsLocallyStarLike G (Δ n) (δ n) (ν n)}) := by
  intro m Δ δ
  have hwo : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ) ^ ((1 / 2 : ℝ) / (3 - 1))) atTop (𝓝 0) := by
    refine (show Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul 2).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [Real.rpow_neg (Nat.cast_nonneg n), show ((1 / 2 : ℝ) / (3 - 1)) = 1 / 4 by norm_num]; ring
  have hm_eq : ∀ᶠ n : ℕ in atTop, m n = 1 * (n : ℝ) ^ (1 / (3 - 1 : ℝ)) :=
    Eventually.of_forall fun _ ↦ rfl
  have hw_ge : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ 2 := Eventually.of_forall fun _ ↦ le_rfl
  have hadm := eventually_isChungLuAdmissible_powerLawWeight_of_three_le
    (le_refl 3) zero_lt_one (by norm_num : (1 / 2 : ℝ) ≤ 1) zero_lt_two (by norm_num)
    hw_ge hm_eq hwo
  have hm_top : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * m n) atTop atTop := by
    refine (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / (3 - 1))).comp
        tendsto_natCast_atTop_atTop)).congr fun n ↦ ?_
    dsimp [m]; ring
  have hδ_top : Tendsto (fun n : ℕ ↦ 1 * m n ^ (1 / 2 : ℝ)) atTop atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / (3 - 1))).comp
        tendsto_natCast_atTop_atTop)).congr fun n ↦ ?_
    dsimp [m]; simp only [one_mul]
  obtain ⟨M₁, M₂, L, ν, c₁, c₂, C_L, C_ν, hc₁, hc₁₂, hCL, hCν, hL_lim, hν_lim, hev⟩ :=
    powerLaw_locallyStarLike_of_mul_lt_one (by norm_num : (2 : ℝ) < 3) zero_lt_one
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_one
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 / 2 : ℝ) * (3 - 2) < 1) zero_lt_two hw_ge hwo hm_eq hadm
      (tendsto_natFloor_div hm_top) (tendsto_natFloor_div hδ_top)
  have hprob_pos : ∀ᶠ n : ℕ in atTop, 0 < 1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
    have ht0 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
      tendsto_natCast_atTop_atTop).const_mul 2
    exact (show Tendsto (fun n : ℕ ↦ 1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 1) by
      simpa using tendsto_const_nhds.sub ht0).eventually (Ioi_mem_nhds zero_lt_one)
  refine ⟨M₁, M₂, L, ν, c₁, c₂, C_L, C_ν, hc₁, hc₁₂, hCL, hCν, hL_lim, hν_lim, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hadm, hev, hprob_pos,
    hν_lim.eventually (Ioi_mem_nhds zero_lt_one)] with n hn1 hadm_n hev_n hp_pos hν_pos
  rcases hev_n with ⟨hM₁₂, hM₂n, hLn, hc₁M₁, -, -, hν1, hν_rate, hprob⟩
  have hM₁_pos : 1 ≤ M₁ n := Nat.succ_le_of_lt
    (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hc₁M₁))
  have hrate : 1 - C_ν * (n : ℝ) ^ (-(1 / 4 : ℝ)) * 2 ≤ ν n := by
    convert hν_rate using 3 <;> norm_num
  refine ⟨hadm_n, hM₁_pos, hM₁₂, hM₂n, hLn, hν_pos, hν1, hrate, hp_pos, hprob.trans ?_⟩
  refine measureReal_mono fun G hG inst ↦ ?_
  rcases @hG inst with ⟨hhub_in, _, _, hM₂_card, _, hL_card, hlsl⟩
  exact ⟨⟨⟨0, hn1⟩, hhub_in ⟨0, hn1⟩ hM₁_pos⟩, hhub_in, hM₂_card, hL_card, hlsl⟩

end LocallyStarLikePowerLaw

end Papers.arxiv_2408_11178
