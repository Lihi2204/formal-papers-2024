module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejata Kishor Bhattacharya,
   "Aaronson-Ambainis Conjecture Is True For Random Restrictions", arXiv:2402.13952,
   https://arxiv.org/abs/2402.13952. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13952.TailBound
public import Papers.arxiv_2402_13952.Tools
import CslibFrontier.Foundations.BooleanAnalysis.FriedgutJunta
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems of arXiv:2402.13952: Junta Switching Lemma, Aaronson–Ambainis & Sensitivity

Proves Theorem 6.3 (repaired + counterexample to the literal `Var[f]⁻²` / `Inf_j[f]` clause),
Theorem 6.4 (headline theorem: Aaronson–Ambainis conjecture for random restrictions), the
Section 7 `(1, ε)`-sensitivity corollary, and a concrete non-degenerate non-vacuity witness — all
unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2402_13952.random_restriction_approx_junta`: Theorem 6.3 (repaired,
  `main.tex:591-595`).
* `Papers.arxiv_2402_13952.not_approx_junta_literal`: counterexample to the literal
  `Var[f]⁻²` / `Inf_j[f]` clause printed in Theorem 6.3.
* `Papers.arxiv_2402_13952.aaronson_ambainis_for_random_restrictions`: Theorem 6.4 (headline
  theorem, `main.tex:607-611`).
* `Papers.arxiv_2402_13952.sensitive_inputs_of_low_degree`: Section 7 `(1, ε)`-sensitivity
  corollary (`main.tex:636`).
* `Papers.arxiv_2402_13952.variance_le_quarter_of_mem_Icc`: `Var[f] ≤ 1 / 4` for `[0, 1]`-valued
  functions.
* `Papers.arxiv_2402_13952.nonvacuity_headline_witness`: concrete non-degenerate witness on
  `Fin 4 → Bool` satisfying every hypothesis of Theorem 6.4.
-/

public section

namespace Papers.arxiv_2402_13952

open Finset Cslib Cslib.BitString
open scoped BigOperators

/-! ### Theorem 6.3: Random restrictions are approximated by juntas -/

section Theorem63

/-- Elementary bound `C₀ ^ ⌊log d⌋ ≤ d ^ (log C₀)` for `C₀ ≥ 1`, `d ≥ 2`. -/
private theorem pow_floor_log_le_rpow {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {d : ℕ} (hd : 2 ≤ d) :
    C₀ ^ ⌊Real.log d⌋₊ ≤ (d : ℝ) ^ (Real.log C₀) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlogd : 0 ≤ Real.log d := (Real.log_pos hd_gt1).le
  have hC₀_pos : 0 < C₀ := by linarith
  calc C₀ ^ ⌊Real.log d⌋₊ = C₀ ^ (⌊Real.log d⌋₊ : ℝ) := (Real.rpow_natCast C₀ _).symm
    _ ≤ C₀ ^ (Real.log d) := Real.rpow_le_rpow_of_exponent_le hC₀ (Nat.floor_le hlogd)
    _ = Real.exp (Real.log C₀ * Real.log d) := Real.rpow_def_of_pos hC₀_pos _
    _ = Real.exp (Real.log d * Real.log C₀) := by ring_nf
    _ = (d : ℝ) ^ (Real.log C₀) := (Real.rpow_def_of_pos hd_pos _).symm

/-- **Theorem 6.3 (repaired)** (`theorem:approx_junta`, `main.tex:591-595`):
for any `C₁, C₂ > 0`, there exist `C₃, C₄, C₅ > 0` such that for every degree-`≤ d` (`d ≥ 2`)
function `f : {-1, 1}^n → [0, 1]` with `Var[f] > 0`, under a random restriction with survival
probability `log d / (C₃ d)`, with probability `≥ 1 - d^(-C₂)`, `f_ρ` is approximated within
`d^(-C₁) Var[f]` by a junta on a set `J` of size `≤ Var[f]⁻² d^{C₄}` whose every coordinate
satisfies `Inf_j[f_ρ] ≥ Var[f]² d^(-C₅)`. -/
theorem random_restriction_approx_junta {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C₃ C₄ C₅ : ℝ, 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₅ ∧
      ∀ {n d : ℕ}, 2 ≤ d → ∀ {f : (Fin n → Bool) → ℝ},
        f ∈ lowDegree ℝ (Fin n) d → (∀ x, f x ∈ Set.Icc 0 1) → 0 < variance f →
        1 - (d : ℝ) ^ (-C₂) ≤
          randomRestrictionProb (Real.log d / (C₃ * d)) (fun S y ↦
            ∃ J : Finset (Fin n), (#J : ℝ) ≤ (variance f)⁻¹ ^ 2 * (d : ℝ) ^ C₄ ∧
              (∃ u : (Fin n → Bool) → ℝ, DependsOn u (J : Set (Fin n)) ∧
                𝔼 x, (restrict S y f x - u x) ^ 2 ≤ (d : ℝ) ^ (-C₁) * variance f) ∧
              ∀ j ∈ J, variance f ^ 2 * (d : ℝ) ^ (-C₅) ≤ influence j (restrict S y f)) := by
  set C₀ : ℝ := 32000000
  have hC₀_ge1 : (1 : ℝ) ≤ C₀ := by norm_num [C₀]
  set D : ℝ := 4 + Real.log C₀
  have hD_pos : 0 < D := by linarith [Real.log_nonneg hC₀_ge1]
  set A : ℝ := C₁ + C₂ + D + 1
  set C₃ : ℝ := Real.exp (A + 1)
  set C₅ : ℝ := 2 * C₁ + D
  set C₄ : ℝ := C₅ + 1
  refine ⟨C₃, C₄, C₅, Real.exp_pos _, by positivity, by positivity,
    fun {n d} hd {f} hf hfI hvar ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd_ge1 : 1 ≤ d := by omega
  have hlogd : 0 < Real.log d := Real.log_pos hd_gt1
  have hC₃_ge1 : 1 ≤ C₃ := Real.one_le_exp (by positivity)
  set p : ℝ := Real.log d / (C₃ * d)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hlog_le : Real.log d ≤ d := by linarith [Real.log_le_sub_one_of_pos hd_pos]
    nlinarith
  set k : ℕ := ⌊Real.log d⌋₊
  -- Bound `d^4 * C₀^k ≤ d^D`.
  have hden_le : (d : ℝ) ^ 4 * C₀ ^ k ≤ (d : ℝ) ^ D := by
    calc (d : ℝ) ^ 4 * C₀ ^ k
        ≤ (d : ℝ) ^ (4 : ℕ) * (d : ℝ) ^ (Real.log C₀) :=
          mul_le_mul_of_nonneg_left (pow_floor_log_le_rpow hC₀_ge1 hd) (by positivity)
      _ = (d : ℝ) ^ (4 : ℝ) * (d : ℝ) ^ (Real.log C₀) := by
          rw [← Real.rpow_natCast (d : ℝ) 4]; norm_cast
      _ = (d : ℝ) ^ D := by rw [← Real.rpow_add hd_pos]
  -- Tail expectation bound from Lemma 5.3 (`bounded_tail_repaired`).
  have htail_exp : randomRestrictionExpect p
      (fun S y ↦ ∑ T with k < #T, fourierCoeff (restrict S y f) T ^ 2) ≤
      (d : ℝ) ^ (-A) * variance f := by
    have hbt := bounded_tail_repaired hd hC₃_ge1 hf
    have hlogC₃ : Real.log C₃ - 1 = A := by rw [Real.log_exp]; ring
    have hexp_eq : Real.exp (-(Real.log C₃ - 1) * Real.log d) = (d : ℝ) ^ (-A) := by
      rw [hlogC₃, Real.rpow_def_of_pos hd_pos]; ring_nf
    rwa [hexp_eq] at hbt
  -- Apply Markov's inequality at threshold `t = d ^ (-(C₁ + D + 1)) * variance f`.
  set t : ℝ := (d : ℝ) ^ (-(C₁ + D + 1)) * variance f
  have ht_pos : 0 < t := mul_pos (Real.rpow_pos_of_pos hd_pos _) hvar
  have hmarkov := one_sub_div_le_randomRestrictionProb_lt hp0 hp1 ht_pos
    (F := fun S y ↦ ∑ T with k < #T, fourierCoeff (restrict S y f) T ^ 2)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hdiv_le : randomRestrictionExpect p
      (fun S y ↦ ∑ T with k < #T, fourierCoeff (restrict S y f) T ^ 2) / t ≤ (d : ℝ) ^ (-C₂) := by
    calc randomRestrictionExpect p
            (fun S y ↦ ∑ T with k < #T, fourierCoeff (restrict S y f) T ^ 2) / t
        ≤ ((d : ℝ) ^ (-A) * variance f) / t := div_le_div_of_nonneg_right htail_exp ht_pos.le
      _ = (d : ℝ) ^ (-A) / (d : ℝ) ^ (-(C₁ + D + 1)) := by
          simp only [t]; exact mul_div_mul_right _ _ hvar.ne'
      _ = (d : ℝ) ^ (-C₂) := by
          rw [← Real.rpow_sub hd_pos]; congr 1; simp only [A]; ring
  have hprob_lt : 1 - (d : ℝ) ^ (-C₂) ≤ randomRestrictionProb p
      (fun S y ↦ ∑ T with k < #T, fourierCoeff (restrict S y f) T ^ 2 < t) := by
    linarith
  refine hprob_lt.trans (randomRestrictionProb_mono hp0 hp1 fun S y hlt ↦ ?_)
  -- On the low-tail event, invoke repaired Theorem 6.2.
  set fρ := restrict S y f
  set μ : ℝ := (d : ℝ) ^ (-C₁) * variance f
  have hμ_pos : 0 < μ := mul_pos (Real.rpow_pos_of_pos hd_pos _) hvar
  set θ : ℝ := μ ^ 2 / ((d : ℝ) ^ 4 * C₀ ^ k)
  set J : Finset (Fin n) := univ.filter fun j ↦ θ ≤ influence j fρ
  have hθ_ge : variance f ^ 2 * (d : ℝ) ^ (-C₅) ≤ θ := by
    have hμ2 : μ ^ 2 / (d : ℝ) ^ D = variance f ^ 2 * (d : ℝ) ^ (-C₅) := by
      have h1 : ((d : ℝ) ^ (-C₁)) ^ 2 = (d : ℝ) ^ (-(2 * C₁)) := by
        rw [← Real.rpow_natCast ((d : ℝ) ^ (-C₁)) 2, ← Real.rpow_mul hd_pos.le]
        congr 1; push_cast; ring
      simp only [μ, mul_pow, h1, div_eq_mul_inv, ← Real.rpow_neg hd_pos.le]
      rw [mul_right_comm, ← Real.rpow_add hd_pos, mul_comm]
      congr 2; simp only [C₅]; ring
    calc variance f ^ 2 * (d : ℝ) ^ (-C₅)
        = μ ^ 2 / (d : ℝ) ^ D := hμ2.symm
      _ ≤ μ ^ 2 / ((d : ℝ) ^ 4 * C₀ ^ k) :=
          div_le_div_of_nonneg_left (sq_nonneg μ) (by positivity) hden_le
  have hJ_card : (#J : ℝ) ≤ (variance f)⁻¹ ^ 2 * (d : ℝ) ^ C₄ := by
    have htot : totalInfluence fρ ≤ (d : ℝ) := by
      calc totalInfluence fρ ≤ (d : ℝ) * variance fρ :=
            totalInfluence_le_mul_variance_of_degree (restrict_mem_lowDegree hf S y)
        _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left
            (variance_le_one_of_mem_Icc (restrict_mem_Icc hfI S y)) hd_pos.le
        _ = d := mul_one _
    have hc := card_filter_le_influence_le_div_of_totalInfluence_le fρ (by positivity : 0 < θ) htot
    refine hc.trans ?_
    calc (d : ℝ) / θ ≤ (d : ℝ) / (variance f ^ 2 * (d : ℝ) ^ (-C₅)) :=
          div_le_div_of_nonneg_left hd_pos.le (by positivity) hθ_ge
      _ = (variance f)⁻¹ ^ 2 * (d : ℝ) ^ C₄ := by
          rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hd_pos.le, neg_neg, ← inv_pow]
          have hpow : (d : ℝ) * (d : ℝ) ^ C₅ = (d : ℝ) ^ C₄ := by
            conv_lhs => arg 1; rw [← Real.rpow_one (d : ℝ)]
            rw [← Real.rpow_add hd_pos]
            congr 1
            dsimp only [C₄]
            ring
          calc (d : ℝ) * ((variance f)⁻¹ ^ 2 * (d : ℝ) ^ C₅)
              = (variance f)⁻¹ ^ 2 * ((d : ℝ) * (d : ℝ) ^ C₅) := by ring
            _ = (variance f)⁻¹ ^ 2 * (d : ℝ) ^ C₄ := by rw [hpow]
  have happrox : ∑ T with ¬ T ⊆ J, fourierCoeff fρ T ^ 2 ≤ μ := by
    by_contra hgt
    push Not at hgt
    have hlb := improved_tail_bound_final_explicit hd_ge1 (restrict_mem_lowDegree hf S y)
      (restrict_mem_Icc hfI S y) hgt.le
    have ht_lt : t < μ / ((d : ℝ) ^ 4 * C₀ ^ k) := by
      have hd_rpow : (d : ℝ) ^ (-(C₁ + D + 1)) < (d : ℝ) ^ (-(C₁ + D)) :=
        Real.rpow_lt_rpow_of_exponent_lt hd_gt1 (by linarith)
      calc t = (d : ℝ) ^ (-(C₁ + D + 1)) * variance f := rfl
        _ < (d : ℝ) ^ (-(C₁ + D)) * variance f := mul_lt_mul_of_pos_right hd_rpow hvar
        _ = μ / (d : ℝ) ^ D := by
            simp only [μ, div_eq_mul_inv, ← Real.rpow_neg hd_pos.le]
            rw [mul_right_comm, ← Real.rpow_add hd_pos]
            congr 2; ring
        _ ≤ μ / ((d : ℝ) ^ 4 * C₀ ^ k) :=
            div_le_div_of_nonneg_left hμ_pos.le (by positivity) hden_le
    linarith
  exact ⟨J, hJ_card, (exists_junta_approx_iff J fρ μ).2 happrox, fun j hj ↦
    hθ_ge.trans (mem_filter.1 hj).2⟩

/-- **Counterexample to the literal "Moreover" clause of Theorem 6.3** (`main.tex:594`):
for any `C₃ > 0` and any `C₄, C₅ : ℝ`, there exist `d ≥ 2`, `n = 1`, and a degree-`≤ d` function
`f : (Fin 1 → Bool) → [0, 1]` with `Var[f] > 0` for which the literal claim
`∀ j ∈ J, Var[f]⁻² d^(-C₅) ≤ Inf_j[f]` fails with probability `> d⁻¹` (contradicting probability
`≥ 1 - d⁻¹` with `C₁ = C₂ = 1`). -/
theorem not_approx_junta_literal {C₃ C₄ C₅ : ℝ} (hC₃ : 0 < C₃) :
    ∃ (d : ℕ) (f : (Fin 1 → Bool) → ℝ), 2 ≤ d ∧ f ∈ lowDegree ℝ (Fin 1) d ∧
      (∀ x, f x ∈ Set.Icc 0 1) ∧ 0 < variance f ∧
      randomRestrictionProb (Real.log d / (C₃ * d)) (fun S y ↦
        ∃ J : Finset (Fin 1), (#J : ℝ) ≤ (variance f)⁻¹ ^ 2 * (d : ℝ) ^ C₄ ∧
          (∃ u : (Fin 1 → Bool) → ℝ, DependsOn u (J : Set (Fin 1)) ∧
            𝔼 x, (restrict S y f x - u x) ^ 2 ≤ (d : ℝ) ^ (-(1 : ℝ)) * variance f) ∧
          ∀ j ∈ J, variance f ^ (-(2 : ℝ)) * (d : ℝ) ^ (-C₅) ≤ influence j f) <
      1 - (d : ℝ) ^ (-(1 : ℝ)) := by
  -- Choose `d ≥ 2` so `2 / d < p = log d / (C₃ d) ≤ 1`.
  set d : ℕ := max 2 (max (⌈Real.exp (2 * C₃)⌉₊ + 1) (⌈4 / C₃ ^ 2⌉₊ + 1))
  have hd2 : 2 ≤ d := le_max_left _ _
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_gt_exp : Real.exp (2 * C₃) < (d : ℝ) := by
    have h1 : Real.exp (2 * C₃) ≤ (⌈Real.exp (2 * C₃)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp (2 * C₃)⌉₊ + 1 : ℕ) ≤ d :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h3 : ((⌈Real.exp (2 * C₃)⌉₊ : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast h2
    linarith
  have hlogd_gt : 2 * C₃ < Real.log d := by
    have := Real.log_lt_log (Real.exp_pos _) hd_gt_exp
    rwa [Real.log_exp] at this
  have hd_gt_sq : 4 / C₃ ^ 2 < (d : ℝ) := by
    have h1 : 4 / C₃ ^ 2 ≤ (⌈4 / C₃ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 / C₃ ^ 2⌉₊ + 1 : ℕ) ≤ d :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h3 : ((⌈4 / C₃ ^ 2⌉₊ : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast h2
    linarith
  set p : ℝ := Real.log d / (C₃ * d)
  have hp_gt : 2 / (d : ℝ) < p := by
    rw [show p = Real.log d / (C₃ * d) from rfl, div_lt_div_iff₀ hd_pos (by positivity)]
    nlinarith
  have hp_le1 : p ≤ 1 := by
    rw [show p = Real.log d / (C₃ * d) from rfl, div_le_one (by positivity)]
    have hlog_sqrt : Real.log d ≤ 2 * √(d : ℝ) := by
      have hsq : (d : ℝ) = √(d : ℝ) ^ 2 := (Real.sq_sqrt hd_pos.le).symm
      conv_lhs => rw [hsq]
      rw [Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hd_pos)]
    have h2_le : 2 ≤ C₃ * √(d : ℝ) := by
      have hsq_le : (2 : ℝ) ^ 2 ≤ (C₃ * √(d : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hd_pos.le]
        have := (div_lt_iff₀ (pow_pos hC₃ 2)).1 hd_gt_sq
        nlinarith
      exact le_of_sq_le_sq hsq_le (by positivity)
    have hmul : 2 * √(d : ℝ) ≤ C₃ * (d : ℝ) := by
      calc 2 * √(d : ℝ) ≤ (C₃ * √(d : ℝ)) * √(d : ℝ) :=
            mul_le_mul_of_nonneg_right h2_le (Real.sqrt_nonneg _)
        _ = C₃ * (√(d : ℝ) * √(d : ℝ)) := by ring
        _ = C₃ * (d : ℝ) := by rw [Real.mul_self_sqrt hd_pos.le]
    exact hlog_sqrt.trans hmul
  have hp0 : 0 ≤ p := by positivity
  -- Define `f(x) = 1/2 + ε * signVal (x 0)` with tiny `ε`.
  set ε : ℝ := min (1 / 2 : ℝ) ((d : ℝ) ^ (-C₅) / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_lt : ε < (d : ℝ) ^ (-C₅) := by
    have h1 : ε ≤ (d : ℝ) ^ (-C₅) / 2 := min_le_right _ _
    have h2 : 0 < (d : ℝ) ^ (-C₅) := Real.rpow_pos_of_pos hd_pos _
    linarith
  set f : (Fin 1 → Bool) → ℝ := fun x ↦ (1 / 2 : ℝ) + ε * signVal (x 0)
  have hf_deg : f ∈ lowDegree ℝ (Fin 1) d := by
    have h1 : f ∈ lowDegree ℝ (Fin 1) 1 := by
      have hfun : f = (fun _ ↦ (1 / 2 : ℝ)) + ε • chi ℝ ({0} : Finset (Fin 1)) := by
        funext x; simp [f, chi_singleton]
      rw [hfun]
      exact Submodule.add_mem _ (const_mem_lowDegree 1 _)
        (Submodule.smul_mem _ _ (by simpa using chi_mem_lowDegree (F := ℝ) ({0} : Finset (Fin 1))))
    exact lowDegree_mono (by omega) h1
  have hfI (x : Fin 1 → Bool) : f x ∈ Set.Icc (0 : ℝ) 1 := by
    have hs := abs_signVal (x 0)
    have h1 : |ε * signVal (x 0)| ≤ 1 / 2 := by
      rw [abs_mul, hs, mul_one, abs_of_pos hε_pos]; exact hε_half
    have h2 := abs_le.1 h1
    exact ⟨by dsimp [f]; linarith [h2.1], by dsimp [f]; linarith [h2.2]⟩
  have hfc (S : Finset (Fin 1)) :
      fourierCoeff f S = (if S = ∅ then (1 / 2 : ℝ) else 0) +
        if ({0} : Finset (Fin 1)) = S then ε else 0 := by
    have hfun : f = fun x ↦ (1 / 2 : ℝ) + ε * chi ℝ ({0} : Finset (Fin 1)) x := by
      funext x; simp [f, chi_singleton]
    rw [hfun, fourierCoeff_add, fourierCoeff_const, fourierCoeff_const_mul, fourierCoeff_chi]
    split_ifs <;> ring
  have hvar_eq : variance f = ε ^ 2 := by
    rw [variance_eq_sum_fourierCoeff_sq, sum_eq_single ({0} : Finset (Fin 1))]
    · simp [hfc, singleton_ne_empty]
    · intro S hS hS0
      exfalso
      have hne : S ≠ ∅ := (mem_filter.1 hS).2
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hne
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      exact hS0 (Finset.ext fun j ↦ by rw [Subsingleton.elim j 0]; simp [hi])
    · intro h
      have hmem : ({0} : Finset (Fin 1)) ∈ univ.filter (fun S : Finset (Fin 1) ↦ S ≠ ∅) :=
        mem_filter.2 ⟨mem_univ _, singleton_ne_empty (0 : Fin 1)⟩
      exact absurd hmem h
  have hinf_eq : influence (0 : Fin 1) f = ε ^ 2 := by
    rw [influence_eq_sum_fourierCoeff_sq, sum_eq_single ({0} : Finset (Fin 1))]
    · simp [hfc, singleton_ne_empty]
    · intro S hS hS0
      exfalso
      have h0S : (0 : Fin 1) ∈ S := (mem_filter.1 hS).2
      exact hS0 (Finset.ext fun j ↦ by rw [Subsingleton.elim j 0]; simp [h0S])
    · intro h
      have hmem : ({0} : Finset (Fin 1)) ∈ univ.filter (fun S : Finset (Fin 1) ↦ (0 : Fin 1) ∈ S) :=
        mem_filter.2 ⟨mem_univ _, mem_singleton_self (0 : Fin 1)⟩
      exact absurd hmem h
  refine ⟨d, f, hd2, hf_deg, hfI, by rw [hvar_eq]; positivity, ?_⟩
  -- Whenever `0 ∈ S` (which occurs with probability `p`), the literal event fails.
  have hfail (S : Finset (Fin 1)) (y : Fin 1 → Bool) (h0S : (0 : Fin 1) ∈ S) :
      ¬ ∃ J : Finset (Fin 1), (#J : ℝ) ≤ (variance f)⁻¹ ^ 2 * (d : ℝ) ^ C₄ ∧
        (∃ u : (Fin 1 → Bool) → ℝ, DependsOn u (J : Set (Fin 1)) ∧
          𝔼 x, (restrict S y f x - u x) ^ 2 ≤ (d : ℝ) ^ (-(1 : ℝ)) * variance f) ∧
        ∀ j ∈ J, variance f ^ (-(2 : ℝ)) * (d : ℝ) ^ (-C₅) ≤ influence j f := by
    rintro ⟨J, -, happrox, hinf⟩
    have hSuniv : S = univ := Finset.ext fun j ↦ by rw [Subsingleton.elim j 0]; simp [h0S]
    have hres_eq : restrict S y f = f := by
      funext x; rw [restrict_apply, hSuniv, piecewise_univ]
    rw [hres_eq, exists_junta_approx_iff] at happrox
    have h0J : (0 : Fin 1) ∈ J := by
      by_contra hnot
      have hJem : J = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦ by
        rw [Subsingleton.elim j 0] at hj; exact hnot hj
      rw [hJem] at happrox
      have hsum_var : ∑ T with ¬ T ⊆ (∅ : Finset (Fin 1)), fourierCoeff f T ^ 2 = variance f := by
        rw [variance_eq_sum_fourierCoeff_sq]
        exact sum_congr (Finset.ext fun T ↦ by simp [subset_empty]) fun _ _ ↦ rfl
      rw [hsum_var, hvar_eq] at happrox
      have hd_inv : (d : ℝ) ^ (-(1 : ℝ)) < 1 := by
        rw [Real.rpow_neg hd_pos.le, Real.rpow_one, inv_lt_one_iff₀]
        right; exact_mod_cast (by omega : 1 < d)
      nlinarith [pow_pos hε_pos 2]
    have hbad := hinf 0 h0J
    rw [hvar_eq, hinf_eq] at hbad
    have hrpow : (ε ^ 2) ^ (-(2 : ℝ)) = (ε ^ 4)⁻¹ := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε_pos.le]
      have hexp : ((2 : ℕ) : ℝ) * -(2 : ℝ) = -((4 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hε_pos.le, Real.rpow_natCast]
    rw [hrpow] at hbad
    have hmul : (d : ℝ) ^ (-C₅) ≤ ε ^ 6 := by
      have h := mul_le_mul_of_nonneg_left hbad (pow_pos hε_pos 4).le
      have hL : ε ^ 4 * ((ε ^ 4)⁻¹ * (d : ℝ) ^ (-C₅)) = (d : ℝ) ^ (-C₅) := by
        rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hε_pos 4).ne', one_mul]
      have hR : ε ^ 4 * ε ^ 2 = ε ^ 6 := by ring
      linarith
    have hε6 : ε ^ 6 ≤ ε := by
      have h1 : ε ≤ 1 := by linarith
      calc ε ^ 6 = ε * ε ^ 5 := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hε_pos.le h1) hε_pos.le
        _ = ε := mul_one _
    linarith
  have hprob_le : randomRestrictionProb p (fun S y ↦
      ∃ J : Finset (Fin 1), (#J : ℝ) ≤ (variance f)⁻¹ ^ 2 * (d : ℝ) ^ C₄ ∧
        (∃ u : (Fin 1 → Bool) → ℝ, DependsOn u (J : Set (Fin 1)) ∧
          𝔼 x, (restrict S y f x - u x) ^ 2 ≤ (d : ℝ) ^ (-(1 : ℝ)) * variance f) ∧
        ∀ j ∈ J, variance f ^ (-(2 : ℝ)) * (d : ℝ) ^ (-C₅) ≤ influence j f) ≤
      1 - p := by
    have h1 := randomRestrictionProb_mono hp0 hp_le1
      (P := fun S y ↦ ∃ J : Finset (Fin 1), (#J : ℝ) ≤ (variance f)⁻¹ ^ 2 * (d : ℝ) ^ C₄ ∧
        (∃ u : (Fin 1 → Bool) → ℝ, DependsOn u (J : Set (Fin 1)) ∧
          𝔼 x, (restrict S y f x - u x) ^ 2 ≤ (d : ℝ) ^ (-(1 : ℝ)) * variance f) ∧
        ∀ j ∈ J, variance f ^ (-(2 : ℝ)) * (d : ℝ) ^ (-C₅) ≤ influence j f)
      (Q := fun S _ ↦ (0 : Fin 1) ∉ S)
      (fun S y h ↦ fun h0S ↦ hfail S y h0S h)
    have hprob0 :
        randomRestrictionProb p (fun S (_ : Fin 1 → Bool) ↦ (0 : Fin 1) ∉ S) = 1 - p := by
      rw [randomRestrictionProb_eq_expect_indicator]
      rw [randomRestrictionExpect_eq_bernoulliAverage_of_expect_eq p
        (G := fun S ↦ indicatorReal ((0 : Fin 1) ∉ S)) fun S ↦ expect_const univ_nonempty _]
      have hpt (s : Fin 1 → Bool) :
          indicatorReal ((0 : Fin 1) ∉ aliveSet s) =
            ∏ i : Fin 1, if s i = true then (0 : ℝ) else 1 := by
        rw [Fin.prod_univ_one]
        cases hs : s 0 <;> simp [hs]
      simp_rw [hpt]
      rw [bernoulliAverage_prod p (fun _ b ↦ if b = true then (0 : ℝ) else 1), Fin.prod_univ_one]
      simp
    exact h1.trans_eq hprob0
  have hd_inv : (d : ℝ) ^ (-(1 : ℝ)) = 1 / (d : ℝ) := by
    rw [Real.rpow_neg hd_pos.le, Real.rpow_one, one_div]
  have h1p : 1 - p < 1 - (d : ℝ) ^ (-(1 : ℝ)) := by
    rw [hd_inv]
    have : 1 / (d : ℝ) < 2 / (d : ℝ) := by
      rw [div_lt_div_iff₀ hd_pos hd_pos]; linarith
    linarith
  exact hprob_le.trans_lt h1p

end Theorem63

/-! ### Theorem 6.4 (Headline Theorem) and Section 7 Sensitivity Corollary -/

section HeadlineTheorem

/-- Upper bound `variance f ≤ 1 / 4` for any `[0, 1]`-valued function. -/
theorem variance_le_quarter_of_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    variance f ≤ 1 / 4 := by
  set μ := 𝔼 y, f y
  have h1 : variance f = (𝔼 x, (f x - 1 / 2) ^ 2) - (μ - 1 / 2) ^ 2 := by
    rw [variance_eq_expect_sub_sq]
    have hexp : (fun x : ι → Bool ↦ (f x - μ) ^ 2) =
        fun x ↦ (f x - 1 / 2) ^ 2 - (2 * (μ - 1 / 2) * (f x - μ) + (μ - 1 / 2) ^ 2) := by
      funext x; ring
    rw [hexp, expect_sub_distrib, expect_add_distrib, ← mul_expect, expect_sub_distrib,
      expect_const univ_nonempty, expect_const univ_nonempty]
    simp only [μ, sub_self, mul_zero, zero_add]
  have h2 : 𝔼 x, (f x - 1 / 2) ^ 2 ≤ 1 / 4 := by
    calc 𝔼 x, (f x - 1 / 2) ^ 2 ≤ 𝔼 _ : ι → Bool, (1 / 4 : ℝ) := by
          refine expect_le_expect fun x _ ↦ ?_
          have hx := hf x
          nlinarith [hx.1, hx.2]
      _ = 1 / 4 := expect_const univ_nonempty _
  linarith [sq_nonneg (μ - 1 / 2)]

/-- Internal form of Theorem 6.4 additionally recording `1 ≤ C₁` so `log d / (C₁ d) ≤ 1`. -/
private theorem aaronson_ambainis_for_random_restrictions_ge_one :
    ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 0 < C₂ ∧
      ∀ {n d : ℕ}, 2 ≤ d → ∀ {f : (Fin n → Bool) → ℝ},
        f ∈ lowDegree ℝ (Fin n) d → (∀ x, f x ∈ Set.Icc 0 1) →
        (1 : ℝ) / d ≤ variance f →
        (variance f * Real.log d) / (50 * C₁ * d) ≤
          randomRestrictionProb (Real.log d / (C₁ * d))
            (fun S y ↦ ∃ i : Fin n, variance f ^ 2 / (d : ℝ) ^ C₂ ≤
              influence i (restrict S y f)) := by
  set C₀ : ℝ := 32000000
  have hC₀_ge1 : (1 : ℝ) ≤ C₀ := by norm_num [C₀]
  set D : ℝ := 4 + Real.log C₀
  have hD_pos : 0 < D := by linarith [Real.log_nonneg hC₀_ge1]
  set B : ℝ := D + 12
  set A : ℝ := 2 * B + D + 1
  set C₁ : ℝ := Real.exp (A + 1)
  have hC₁_pos : 0 < C₁ := Real.exp_pos _
  have hC₁_ge1 : 1 ≤ C₁ := Real.one_le_exp (by positivity)
  set M_small : ℝ := 4 * (4 * C₁ * 55) ^ 2 * (55 : ℝ) ^ 4 * C₀ ^ 55
  have hM_small_ge1 : 1 ≤ M_small := by
    have h55 : (1 : ℝ) ≤ (55 : ℝ) ^ 4 := one_le_pow₀ (by norm_num)
    have hC₀55 : (1 : ℝ) ≤ C₀ ^ 55 := one_le_pow₀ hC₀_ge1
    have h1 : (1 : ℝ) ≤ 4 * C₁ * 55 := by linarith
    have h2 : (1 : ℝ) ≤ (4 * C₁ * 55) ^ 2 := one_le_pow₀ h1
    nlinarith [mul_le_mul h2 h55 zero_le_one (by positivity)]
  set C₂ : ℝ := max (2 * B + D) (Real.log M_small / Real.log 2 + 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C₁, C₂, hC₁_ge1, hC₂_pos, fun {n d} hd {f} hf hfI hvar_ge ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd_ge1 : 1 ≤ d := by omega
  have hlogd : 0 < Real.log d := Real.log_pos hd_gt1
  have hvar_pos : 0 < variance f := lt_of_lt_of_le (by positivity) hvar_ge
  set p : ℝ := Real.log d / (C₁ * d)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hlog_le : Real.log d ≤ d := by linarith [Real.log_le_sub_one_of_pos hd_pos]
    nlinarith
  -- Reverse Markov for `Var[f_ρ]` via Lemma 5.4 and Lemma 5.1.
  have hexp_var : p * variance f ≤ randomRestrictionExpect p fun S y ↦ variance (restrict S y f) :=
    variance_of_random_restriction hp0 hp1 f
  have hE_pos : 0 < randomRestrictionExpect p fun S y ↦ variance (restrict S y f) :=
    lt_of_lt_of_le (mul_pos (div_pos hlogd (by positivity)) hvar_pos) hexp_var
  have hrm := reverse_markov_randomRestriction hp0 hp1
    (F := fun S y ↦ variance (restrict S y f)) (M := 1)
    (fun S y ↦ variance_le_one_of_mem_Icc (restrict_mem_Icc hfI S y)) hE_pos
  have hhigh_var : (variance f * Real.log d) / (2 * C₁ * d) ≤
      randomRestrictionProb p
        (fun S y ↦ (variance f * Real.log d) / (2 * C₁ * d) ≤ variance (restrict S y f)) := by
    have hEq : p * variance f / 2 = (variance f * Real.log d) / (2 * C₁ * d) := by
      simp only [p]; ring
    rw [← hEq]
    have h1 : p * variance f / 2 ≤
        (randomRestrictionExpect p fun S y ↦ variance (restrict S y f)) / (2 * 1) := by
      rw [mul_one]; exact div_le_div_of_nonneg_right hexp_var zero_le_two
    refine h1.trans (hrm.trans (randomRestrictionProb_mono hp0 hp1 fun S y h ↦ ?_))
    exact (div_le_div_of_nonneg_right hexp_var zero_le_two).trans h
  by_cases hd55 : 55 ≤ d
  · -- Case 1: `d ≥ 55` (`log d > 4`), combine high variance with low tail above `⌊log d⌋`.
    have hlogd4 : 4 < Real.log d := by
      have hexp4 : Real.exp 4 < 55 := by
        have he := Real.exp_one_lt_d9
        rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        calc (Real.exp 1) ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
              pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
          _ < 55 := by norm_num
      have h55d : (55 : ℝ) ≤ d := by exact_mod_cast hd55
      have h := Real.log_lt_log (Real.exp_pos 4) (hexp4.trans_le h55d)
      rwa [Real.log_exp] at h
    set k : ℕ := ⌊Real.log d⌋₊
    have hden_le : (d : ℝ) ^ 4 * C₀ ^ k ≤ (d : ℝ) ^ D := by
      calc (d : ℝ) ^ 4 * C₀ ^ k
          ≤ (d : ℝ) ^ (4 : ℕ) * (d : ℝ) ^ (Real.log C₀) :=
            mul_le_mul_of_nonneg_left (pow_floor_log_le_rpow hC₀_ge1 hd) (by positivity)
        _ = (d : ℝ) ^ (4 : ℝ) * (d : ℝ) ^ (Real.log C₀) := by
          rw [← Real.rpow_natCast (d : ℝ) 4]; norm_cast
        _ = (d : ℝ) ^ D := by rw [← Real.rpow_add hd_pos]
    have htail_exp : randomRestrictionExpect p
        (fun S y ↦ ∑ T with k < #T, fourierCoeff (restrict S y f) T ^ 2) ≤
        (d : ℝ) ^ (-A) * variance f := by
      have hbt := bounded_tail_repaired hd hC₁_ge1 hf
      have hlogC₁ : Real.log C₁ - 1 = A := by rw [Real.log_exp]; ring
      have hexp_eq : Real.exp (-(Real.log C₁ - 1) * Real.log d) = (d : ℝ) ^ (-A) := by
        rw [hlogC₁, Real.rpow_def_of_pos hd_pos]; ring_nf
      rwa [hexp_eq] at hbt
    set t : ℝ := (d : ℝ) ^ (-(B + D + 1)) * variance f
    have ht_pos : 0 < t := mul_pos (Real.rpow_pos_of_pos hd_pos _) hvar_pos
    have hfail_le : randomRestrictionProb p
        (fun S y ↦ t ≤ ∑ T with k < #T, fourierCoeff (restrict S y f) T ^ 2) ≤
        (d : ℝ) ^ (-B) := by
      have hm := randomRestrictionProb_ge_le_div hp0 hp1 ht_pos
        (F := fun S y ↦ ∑ T with k < #T, fourierCoeff (restrict S y f) T ^ 2)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
      refine hm.trans ?_
      calc randomRestrictionExpect p
              (fun S y ↦ ∑ T with k < #T, fourierCoeff (restrict S y f) T ^ 2) / t
          ≤ ((d : ℝ) ^ (-A) * variance f) / t := div_le_div_of_nonneg_right htail_exp ht_pos.le
        _ = (d : ℝ) ^ (-A) / (d : ℝ) ^ (-(B + D + 1)) := by
            simp only [t]; exact mul_div_mul_right _ _ hvar_pos.ne'
        _ = (d : ℝ) ^ (-B) := by
            rw [← Real.rpow_sub hd_pos]; congr 1; simp only [A]; ring
    -- Show `d^(-B) ≤ 1 / (4 * C₁ * d ^ 2)` using `log d > 4` and `B = D + 12`.
    have hdB_le : (d : ℝ) ^ (-B) ≤ 1 / (4 * C₁ * (d : ℝ) ^ 2) := by
      rw [Real.rpow_neg hd_pos.le, one_div, inv_le_inv₀ (by positivity) (by positivity)]
      have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
        have he := Real.exp_one_gt_d9
        rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        calc (4 : ℝ) ≤ (2.7182818283 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he.le 2
      calc 4 * C₁ * (d : ℝ) ^ 2
          = 4 * Real.exp (A + 1) * Real.exp (2 * Real.log d) := by
            congr 1
            rw [show (d : ℝ) ^ 2 = (d : ℝ) ^ (2 : ℝ) by norm_cast, Real.rpow_def_of_pos hd_pos]
            ring_nf
        _ ≤ Real.exp 2 * Real.exp (A + 1) * Real.exp (2 * Real.log d) := by gcongr
        _ = Real.exp (A + 3 + 2 * Real.log d) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (B * Real.log d) := Real.exp_le_exp.2 (by
            have : A + 3 = 2 * B + D + 4 := by simp only [A]; ring
            have hB : B = D + 12 := rfl
            nlinarith)
        _ = (d : ℝ) ^ B := by rw [Real.rpow_def_of_pos hd_pos, mul_comm]
    have hdB_prob : (d : ℝ) ^ (-B) ≤ (variance f * Real.log d) / (4 * C₁ * d) := by
      have h1 : 1 / (4 * C₁ * (d : ℝ) ^ 2) = ((1 : ℝ) / d) / (4 * C₁ * d) := by field_simp
      have h2 : ((1 : ℝ) / d) / (4 * C₁ * d) ≤ (variance f * Real.log d) / (4 * C₁ * d) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [hvar_ge, hlogd4]
      exact hdB_le.trans (h1 ▸ h2)
    have hboth : (variance f * Real.log d) / (4 * C₁ * d) ≤
        randomRestrictionProb p (fun S y ↦
          (variance f * Real.log d) / (2 * C₁ * d) ≤ variance (restrict S y f) ∧
            ∑ T with k < #T, fourierCoeff (restrict S y f) T ^ 2 < t) := by
      have hand := randomRestrictionProb_and_ge hp0 hp1
        (fun S y ↦ (variance f * Real.log d) / (2 * C₁ * d) ≤ variance (restrict S y f))
        (fun S y ↦ ∑ T with k < #T, fourierCoeff (restrict S y f) T ^ 2 < t)
      have hnot_eq : randomRestrictionProb p
          (fun S y ↦ ¬ ∑ T with k < #T, fourierCoeff (restrict S y f) T ^ 2 < t) =
          randomRestrictionProb p
            (fun S y ↦ t ≤ ∑ T with k < #T, fourierCoeff (restrict S y f) T ^ 2) := by
        simp only [not_lt]
      rw [hnot_eq] at hand
      have hhalf : (variance f * Real.log d) / (2 * C₁ * d) -
          (variance f * Real.log d) / (4 * C₁ * d) =
          (variance f * Real.log d) / (4 * C₁ * d) := by ring
      linarith
    have h50 : (variance f * Real.log d) / (50 * C₁ * d) ≤
        (variance f * Real.log d) / (4 * C₁ * d) :=
      div_le_div_of_nonneg_left (mul_nonneg hvar_pos.le hlogd.le) (by positivity) (by nlinarith)
    refine (h50.trans hboth).trans (randomRestrictionProb_mono hp0 hp1 fun S y ⟨hvh, hlt⟩ ↦ ?_)
    set fρ := restrict S y f
    set μ : ℝ := (d : ℝ) ^ (-B) * variance f
    have hμ_pos : 0 < μ := mul_pos (Real.rpow_pos_of_pos hd_pos _) hvar_pos
    set θ : ℝ := μ ^ 2 / ((d : ℝ) ^ 4 * C₀ ^ k)
    set J : Finset (Fin n) := univ.filter fun j ↦ θ ≤ influence j fρ
    have happrox : ∑ T with ¬ T ⊆ J, fourierCoeff fρ T ^ 2 ≤ μ := by
      by_contra hgt
      push Not at hgt
      have hlb := improved_tail_bound_final_explicit hd_ge1 (restrict_mem_lowDegree hf S y)
        (restrict_mem_Icc hfI S y) hgt.le
      have ht_lt : t < μ / ((d : ℝ) ^ 4 * C₀ ^ k) := by
        have hd_rpow : (d : ℝ) ^ (-(B + D + 1)) < (d : ℝ) ^ (-(B + D)) :=
          Real.rpow_lt_rpow_of_exponent_lt hd_gt1 (by linarith)
        calc t < (d : ℝ) ^ (-(B + D)) * variance f := mul_lt_mul_of_pos_right hd_rpow hvar_pos
          _ = μ / (d : ℝ) ^ D := by
              simp only [μ, div_eq_mul_inv, ← Real.rpow_neg hd_pos.le]
              rw [mul_right_comm, ← Real.rpow_add hd_pos]
              congr 2; ring
          _ ≤ μ / ((d : ℝ) ^ 4 * C₀ ^ k) :=
              div_le_div_of_nonneg_left hμ_pos.le (by positivity) hden_le
      linarith
    have hJne : J.Nonempty := by
      by_contra hJem
      rw [Finset.not_nonempty_iff_eq_empty] at hJem
      rw [hJem] at happrox
      have hvar_eq : ∑ T with ¬ T ⊆ (∅ : Finset (Fin n)), fourierCoeff fρ T ^ 2 = variance fρ := by
        rw [variance_eq_sum_fourierCoeff_sq]
        exact sum_congr (Finset.ext fun T ↦ by simp [subset_empty]) fun _ _ ↦ rfl
      rw [hvar_eq] at happrox
      have hμ_lt : μ < (variance f * Real.log d) / (2 * C₁ * d) := by
        have h1 : (d : ℝ) ^ (-B) < Real.log d / (2 * C₁ * d) := by
          have h2 : 1 / (4 * C₁ * (d : ℝ) ^ 2) < Real.log d / (2 * C₁ * d) := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            have hcd : 0 < 2 * C₁ * (d : ℝ) := by positivity
            have hfac : 4 * C₁ * (d : ℝ) ^ 2 = (2 * C₁ * (d : ℝ)) * (2 * (d : ℝ)) := by ring
            have hprod : 1 < Real.log d * (2 * (d : ℝ)) := by nlinarith [hlogd4, hd_gt1]
            rw [hfac]
            nlinarith [hprod, hcd]
          exact hdB_le.trans_lt h2
        calc μ = (d : ℝ) ^ (-B) * variance f := rfl
          _ < (Real.log d / (2 * C₁ * d)) * variance f := mul_lt_mul_of_pos_right h1 hvar_pos
          _ = (variance f * Real.log d) / (2 * C₁ * d) := by ring
      linarith
    obtain ⟨j, hj⟩ := hJne
    refine ⟨j, ?_⟩
    have hθ_ge : variance f ^ 2 / (d : ℝ) ^ C₂ ≤ θ := by
      have hC₂_ge : (d : ℝ) ^ (2 * B + D) ≤ (d : ℝ) ^ C₂ :=
        Real.rpow_le_rpow_of_exponent_le hd_gt1.le (le_max_left _ _)
      have hμ2 : μ ^ 2 / (d : ℝ) ^ D = variance f ^ 2 / (d : ℝ) ^ (2 * B + D) := by
        have h1 : ((d : ℝ) ^ (-B)) ^ 2 = (d : ℝ) ^ (-(2 * B)) := by
          rw [← Real.rpow_natCast ((d : ℝ) ^ (-B)) 2, ← Real.rpow_mul hd_pos.le]
          congr 1; push_cast; ring
        simp only [μ, mul_pow, h1, div_eq_mul_inv, ← Real.rpow_neg hd_pos.le]
        rw [mul_right_comm, ← Real.rpow_add hd_pos, mul_comm]
        congr 2; ring
      calc variance f ^ 2 / (d : ℝ) ^ C₂
          ≤ variance f ^ 2 / (d : ℝ) ^ (2 * B + D) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hd_pos _) hC₂_ge
        _ = μ ^ 2 / (d : ℝ) ^ D := hμ2.symm
        _ ≤ μ ^ 2 / ((d : ℝ) ^ 4 * C₀ ^ k) :=
            div_le_div_of_nonneg_left (sq_nonneg μ) (by positivity) hden_le
    exact hθ_ge.trans (mem_filter.1 hj).2
  · -- Case 2: `2 ≤ d < 55`, apply repaired Theorem 6.2 directly at `k = d` where the tail is `0`.
    have hd_lt55 : d < 55 := not_le.1 hd55
    have h50 : (variance f * Real.log d) / (50 * C₁ * d) ≤
        (variance f * Real.log d) / (2 * C₁ * d) :=
      div_le_div_of_nonneg_left (mul_nonneg hvar_pos.le hlogd.le) (by positivity) (by nlinarith)
    refine (h50.trans hhigh_var).trans (randomRestrictionProb_mono hp0 hp1 fun S y hvh ↦ ?_)
    set fρ := restrict S y f
    have hvarρ_pos : 0 < variance fρ := lt_of_lt_of_le (by positivity) hvh
    set μ : ℝ := variance fρ / 2
    set θ : ℝ := μ ^ 2 / ((d : ℝ) ^ 4 * C₀ ^ d)
    set J : Finset (Fin n) := univ.filter fun j ↦ θ ≤ influence j fρ
    have hJne : J.Nonempty := by
      by_contra hJem
      rw [Finset.not_nonempty_iff_eq_empty] at hJem
      have hμ_le : μ ≤ ∑ T with ¬ T ⊆ J, fourierCoeff fρ T ^ 2 := by
        rw [hJem]
        have hvar_eq :
            ∑ T with ¬ T ⊆ (∅ : Finset (Fin n)), fourierCoeff fρ T ^ 2 = variance fρ := by
          rw [variance_eq_sum_fourierCoeff_sq]
          exact sum_congr (Finset.ext fun T ↦ by simp [subset_empty]) fun _ _ ↦ rfl
        rw [hvar_eq]
        dsimp [μ]; linarith
      have hlb := improved_tail_bound_final_explicit hd_ge1 (restrict_mem_lowDegree hf S y)
        (restrict_mem_Icc hfI S y) hμ_le
      have htail0 : ∑ T with d < #T, fourierCoeff fρ T ^ 2 = 0 := by
        have hdeg := mem_lowDegree_iff_fourierCoeff_eq_zero.1 (restrict_mem_lowDegree hf S y)
        refine sum_eq_zero fun T hT ↦ ?_
        dsimp only [fρ]
        rw [hdeg T (mem_filter.1 hT).2, zero_pow two_ne_zero]
      rw [htail0] at hlb
      have hpos : 0 < μ / ((d : ℝ) ^ 4 * C₀ ^ d) := by positivity
      linarith
    obtain ⟨j, hj⟩ := hJne
    refine ⟨j, ?_⟩
    have hlogd_ge : (1 / 2 : ℝ) ≤ Real.log d := by
      have h2le : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num
            linarith [Real.exp_one_lt_d9]
          exact le_of_sq_le_sq hsq (by norm_num)
        have := Real.log_le_log (Real.exp_pos _) he
        rwa [Real.log_exp] at this
      exact hlog2.trans (Real.log_le_log (by norm_num) h2le)
    have hden_small : (4 * C₁ * (d : ℝ)) ^ 2 * ((d : ℝ) ^ 4 * C₀ ^ d) / Real.log d ^ 2 ≤
        (d : ℝ) ^ C₂ := by
      have hd55R : (d : ℝ) ≤ 55 := by exact_mod_cast hd_lt55.le
      have h1 : (4 * C₁ * (d : ℝ)) ^ 2 * ((d : ℝ) ^ 4 * C₀ ^ d) / Real.log d ^ 2 ≤ M_small := by
        have hlog2_sq : (1 / 4 : ℝ) ≤ Real.log d ^ 2 := by nlinarith [hlogd_ge]
        have hnum : (4 * C₁ * (d : ℝ)) ^ 2 * ((d : ℝ) ^ 4 * C₀ ^ d) ≤
            (4 * C₁ * 55) ^ 2 * (55 : ℝ) ^ 4 * C₀ ^ 55 := by
          have hCd : C₀ ^ d ≤ C₀ ^ 55 := pow_le_pow_right₀ hC₀_ge1 hd_lt55.le
          have h1' : (4 * C₁ * (d : ℝ)) ^ 2 ≤ (4 * C₁ * 55) ^ 2 := by gcongr
          have h2' : (d : ℝ) ^ 4 ≤ (55 : ℝ) ^ 4 := by gcongr
          have h3' : (d : ℝ) ^ 4 * C₀ ^ d ≤ (55 : ℝ) ^ 4 * C₀ ^ 55 :=
            mul_le_mul h2' hCd (by positivity) (by positivity)
          simpa only [mul_assoc] using mul_le_mul h1' h3' (by positivity) (by positivity)
        have hM_eq : M_small = ((4 * C₁ * 55) ^ 2 * (55 : ℝ) ^ 4 * C₀ ^ 55) / (1 / 4 : ℝ) := by
          simp only [M_small]; ring
        rw [hM_eq]
        exact div_le_div₀ (by positivity) hnum (by norm_num) hlog2_sq
      have h2 : M_small ≤ (d : ℝ) ^ C₂ := by
        have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
        calc M_small = Real.exp (Real.log M_small) := (Real.exp_log (by linarith)).symm
          _ = (2 : ℝ) ^ (Real.log M_small / Real.log 2) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
              congr 1; field_simp
          _ ≤ (2 : ℝ) ^ C₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
              ((by linarith : Real.log M_small / Real.log 2 ≤
                Real.log M_small / Real.log 2 + 1).trans (le_max_right _ _))
          _ ≤ (d : ℝ) ^ C₂ := Real.rpow_le_rpow (by norm_num) h2d hC₂_pos.le
      exact h1.trans h2
    have hθ_ge : variance f ^ 2 / (d : ℝ) ^ C₂ ≤ θ := by
      have hμ_ge : (variance f * Real.log d) / (4 * C₁ * d) ≤ μ := by
        have hdiv : (variance f * Real.log d) / (2 * C₁ * d) / 2 =
            (variance f * Real.log d) / (4 * C₁ * d) := by ring
        dsimp [μ]; linarith
      have hμ_sq : ((variance f * Real.log d) / (4 * C₁ * d)) ^ 2 ≤ μ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hμ_ge 2
      have hstep : variance f ^ 2 / ((4 * C₁ * (d : ℝ)) ^ 2 * ((d : ℝ) ^ 4 * C₀ ^ d) /
            Real.log d ^ 2) =
          ((variance f * Real.log d) / (4 * C₁ * d)) ^ 2 / ((d : ℝ) ^ 4 * C₀ ^ d) := by
        field_simp
      calc variance f ^ 2 / (d : ℝ) ^ C₂
          ≤ variance f ^ 2 /
              ((4 * C₁ * (d : ℝ)) ^ 2 * ((d : ℝ) ^ 4 * C₀ ^ d) / Real.log d ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_small
        _ = ((variance f * Real.log d) / (4 * C₁ * d)) ^ 2 / ((d : ℝ) ^ 4 * C₀ ^ d) := hstep
        _ ≤ θ := div_le_div_of_nonneg_right hμ_sq (by positivity)
    exact hθ_ge.trans (mem_filter.1 hj).2

/-- **Theorem 6.4 (Headline Theorem)** (`theorem:aa_for_restrictions`, `main.tex:607-611`):
there exist universal constants `C₁, C₂ > 0` such that for any degree-`≤ d` (`d ≥ 2`) polynomial
`f : {-1, 1}^n → [0, 1]` with `Var[f] ≥ 1 / d`, a random restriction `ρ` with survival probability
`log d / (C₁ d)` satisfies
`Pr[∃ i, Inf_i[f_ρ] ≥ Var[f]² / d^{C₂}] ≥ Var[f] · log d / (50 C₁ d)`. -/
theorem aaronson_ambainis_for_random_restrictions :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {n d : ℕ}, 2 ≤ d → ∀ {f : (Fin n → Bool) → ℝ},
        f ∈ lowDegree ℝ (Fin n) d → (∀ x, f x ∈ Set.Icc 0 1) →
        (1 : ℝ) / d ≤ variance f →
        (variance f * Real.log d) / (50 * C₁ * d) ≤
          randomRestrictionProb (Real.log d / (C₁ * d))
            (fun S y ↦ ∃ i : Fin n, variance f ^ 2 / (d : ℝ) ^ C₂ ≤
              influence i (restrict S y f)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, h⟩ := aaronson_ambainis_for_random_restrictions_ge_one
  exact ⟨C₁, C₂, by linarith, hC₂, h⟩

/-- Averaging `𝔼 x, G (S.piecewise x y)` over uniform `y` equals `𝔼 z, G z`. -/
private theorem expect_expect_piecewise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : (ι → Bool) → ℝ) (S : Finset ι) :
    𝔼 y : ι → Bool, 𝔼 x : ι → Bool, G (S.piecewise x y) = 𝔼 z : ι → Bool, G z := by
  let e : ((ι → Bool) × (ι → Bool)) ≃ ((ι → Bool) × (ι → Bool)) :=
    { toFun := fun p ↦ (S.piecewise p.1 p.2, S.piecewise p.2 p.1)
      invFun := fun p ↦ (S.piecewise p.1 p.2, S.piecewise p.2 p.1)
      left_inv := fun ⟨x, y⟩ ↦ by
        ext i <;> by_cases hi : i ∈ S <;> simp [hi]
      right_inv := fun ⟨x, y⟩ ↦ by
        ext i <;> by_cases hi : i ∈ S <;> simp [hi] }
  have hsum : ∑ p : (ι → Bool) × (ι → Bool), G (S.piecewise p.1 p.2) =
      ∑ p : (ι → Bool) × (ι → Bool), G p.1 :=
    Fintype.sum_equiv e _ (fun p ↦ G p.1) fun _ ↦ rfl
  have hc : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  have hL : ∑ y : ι → Bool, 𝔼 x : ι → Bool, G (S.piecewise x y) =
      (∑ p : (ι → Bool) × (ι → Bool), G (S.piecewise p.1 p.2)) / (Fintype.card (ι → Bool) : ℝ) := by
    rw [Fintype.sum_prod_type, sum_comm, Finset.sum_div]
    refine sum_congr rfl fun y _ ↦ Fintype.expect_eq_sum_div_card _
  have hR : ∑ p : (ι → Bool) × (ι → Bool), G p.1 =
      (Fintype.card (ι → Bool) : ℝ) * ∑ z : ι → Bool, G z := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun z _ ↦ by simp [sum_const, card_univ, nsmul_eq_mul]
  rw [hL, hsum, hR]
  field_simp

/-- **Section 7 Sensitivity Corollary** (`main.tex:636`):
there exist universal constants `K₁, K₂ > 0` such that for any degree-`≤ d` (`d ≥ 2`) polynomial
`f : {-1, 1}^n → [0, 1]` with `Var[f] ≥ 1 / d`, at least a `Var[f] / (K₁ d^{K₂})` fraction of
inputs are `(1, Var[f] / d^{K₂})`-sensitive. -/
theorem sensitive_inputs_of_low_degree :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
      ∀ {n d : ℕ}, 2 ≤ d → ∀ {f : (Fin n → Bool) → ℝ},
        f ∈ lowDegree ℝ (Fin n) d → (∀ x, f x ∈ Set.Icc 0 1) →
        (1 : ℝ) / d ≤ variance f →
        variance f / (K₁ * (d : ℝ) ^ K₂) ≤
          uniformProb (IsSensitiveAt 1 (variance f / (d : ℝ) ^ K₂) f) := by
  obtain ⟨C₁, C₂, hC₁_ge1, hC₂, haa⟩ := aaronson_ambainis_for_random_restrictions_ge_one
  have hC₁ : 0 < C₁ := by linarith
  refine ⟨200 * C₁, C₂ + 3, by positivity, by positivity, fun {n d} hd {f} hf hfI hvar_ge ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hvar_pos : 0 < variance f := lt_of_lt_of_le (by positivity) hvar_ge
  set p : ℝ := Real.log d / (C₁ * d)
  have hp0 : 0 ≤ p := by
    have : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    positivity
  have hp1 : p ≤ 1 := by
    rw [show p = Real.log d / (C₁ * d) from rfl, div_le_one (by positivity)]
    have hlog_le : Real.log d ≤ d := by linarith [Real.log_le_sub_one_of_pos hd_pos]
    nlinarith
  set θ : ℝ := variance f ^ 2 / (d : ℝ) ^ C₂
  have hθ_pos : 0 < θ := by positivity
  set ε : ℝ := variance f / (d : ℝ) ^ (C₂ + 3)
  have hε_le : ε ≤ √(2 * θ) := by
    have hsq : ε ^ 2 ≤ 2 * θ := by
      simp only [ε, θ, div_pow]
      have hpow : (d : ℝ) ^ C₂ ≤ (d : ℝ) ^ (2 * (C₂ + 3)) :=
        Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)
      have hden : ((d : ℝ) ^ (C₂ + 3)) ^ 2 = (d : ℝ) ^ (2 * (C₂ + 3)) := by
        rw [← Real.rpow_natCast ((d : ℝ) ^ (C₂ + 3)) 2, ← Real.rpow_mul hd_pos.le]
        congr 1; push_cast; ring
      rw [hden]
      calc variance f ^ 2 / (d : ℝ) ^ (2 * (C₂ + 3))
          ≤ variance f ^ 2 / (d : ℝ) ^ C₂ :=
            div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hd_pos _) hpow
        _ ≤ 2 * (variance f ^ 2 / (d : ℝ) ^ C₂) := by linarith
    exact Real.le_sqrt_of_sq_le hsq
  -- For any `(S, y)` with an influential coordinate `i`, at least `θ / 2` fraction of `x` are
  -- `(1, ε)`-sensitive at `S.piecewise x y`.
  have hpt (S : Finset (Fin n)) (y : Fin n → Bool) :
      (θ / 2) * indicatorReal (∃ i : Fin n, θ ≤ influence i (restrict S y f)) ≤
        𝔼 x, indicatorReal (IsSensitiveAt 1 ε f (S.piecewise x y)) := by
    by_cases hex : ∃ i : Fin n, θ ≤ influence i (restrict S y f)
    · rw [indicatorReal_of_true hex, mul_one]
      obtain ⟨i, hi⟩ := hex
      have hiS : i ∈ S := by
        by_contra hnot
        rw [influence_restrict_eq_zero_of_notMem f S y hnot] at hi
        linarith
      set X : (Fin n → Bool) → ℝ := fun x ↦
        ((restrict S y f x - restrict S y f (flipOn {i} x)) / 2) ^ 2
      have hX_le1 (x : Fin n → Bool) : X x ≤ 1 := by
        have h1 := restrict_mem_Icc hfI S y x
        have h2 := restrict_mem_Icc hfI S y (flipOn {i} x)
        dsimp [X]
        nlinarith [h1.1, h1.2, h2.1, h2.2]
      have hEX : 𝔼 x, X x = influence i (restrict S y f) := by
        change 𝔼 x, X x = 𝔼 x, Cslib.BitString.derivative i (restrict S y f) x ^ 2
        refine expect_congr rfl fun x _ ↦ ?_
        dsimp only [X, Cslib.BitString.derivative]
        rw [flipOn_singleton]
        cases hx : x i
        · rw [show Function.update x i false = x from Function.update_eq_self_iff.2 hx.symm,
            Bool.not_false]
        · rw [show Function.update x i true = x from Function.update_eq_self_iff.2 hx.symm,
            Bool.not_true]
          ring
      have hrm := reverse_markov_uniform (X := X) (M := 1) hX_le1
        (by rw [hEX]; exact hθ_pos.trans_le hi)
      rw [hEX, mul_one] at hrm
      have h1 : θ / 2 ≤ 𝔼 x, indicatorReal (θ / 2 ≤ X x) := by
        refine (div_le_div_of_nonneg_right hi zero_le_two).trans (hrm.trans ?_)
        exact expect_le_expect fun x _ ↦ indicatorReal_mono fun h ↦
          (div_le_div_of_nonneg_right hi zero_le_two).trans h
      refine h1.trans (expect_le_expect fun x _ ↦ indicatorReal_mono fun hXx ↦ ?_)
      rw [isSensitiveAt_iff]
      refine ⟨flipOn {i} (S.piecewise x y), ?_, ?_⟩
      · have hne : (S.piecewise x y) i ≠ flipOn {i} (S.piecewise x y) i := by
          rw [flipOn_apply_of_mem (mem_singleton_self i)]; cases S.piecewise x y i <;> decide
        have hfilt : (univ.filter fun j : Fin n ↦
            S.piecewise x y j ≠ flipOn {i} (S.piecewise x y) j) = {i} := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro hj
            by_contra hji
            exact hj (flipOn_apply_of_notMem (by simpa using hji)).symm
          · rintro rfl; exact hne
        rw [hammingDist, hfilt, card_singleton]
      · have hflip_eq : S.piecewise (flipOn {i} x) y = flipOn {i} (S.piecewise x y) := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [hiS, flipOn]
          · by_cases hjS : j ∈ S <;> simp [hjS, hji, flipOn]
        rw [← hflip_eq]
        have hsq : 2 * θ ≤ |f (S.piecewise x y) - f (S.piecewise (flipOn {i} x) y)| ^ 2 := by
          rw [sq_abs]
          dsimp only [X] at hXx
          rw [restrict_apply, restrict_apply] at hXx
          nlinarith
        exact hε_le.trans (Real.sqrt_le_iff.2 ⟨abs_nonneg _, hsq⟩)
    · rw [indicatorReal_of_false hex, mul_zero]
      exact expect_nonneg fun _ _ ↦ indicatorReal_nonneg _
  have havg : (θ / 2) * randomRestrictionProb p
      (fun S y ↦ ∃ i : Fin n, θ ≤ influence i (restrict S y f)) ≤
      uniformProb (IsSensitiveAt 1 ε f) := by
    have hmono := randomRestrictionExpect_mono hp0 hp1 hpt
    rw [randomRestrictionExpect_const_mul, ← randomRestrictionProb_eq_expect_indicator] at hmono
    have hR : randomRestrictionExpect p
        (fun S y ↦ 𝔼 x, indicatorReal (IsSensitiveAt 1 ε f (S.piecewise x y))) =
        uniformProb (IsSensitiveAt 1 ε f) := by
      rw [randomRestrictionExpect_eq_bernoulliAverage_of_expect_eq p
        (G := fun _ ↦ uniformProb (IsSensitiveAt 1 ε f)) fun S ↦ by
          rw [expect_expect_piecewise (fun z ↦ indicatorReal (IsSensitiveAt 1 ε f z)) S,
            expect_indicatorReal_eq_uniformProb],
        bernoulliAverage_const]
    exact hmono.trans_eq hR
  have haa_bd := haa hd hf hfI hvar_ge
  have hlogd_ge : (1 / 2 : ℝ) ≤ Real.log d := by
    have h2le : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
        exact le_of_sq_le_sq hsq (by norm_num)
      have := Real.log_le_log (Real.exp_pos _) he
      rwa [Real.log_exp] at this
    exact hlog2.trans (Real.log_le_log (by norm_num) h2le)
  calc variance f / (200 * C₁ * (d : ℝ) ^ (C₂ + 3))
      = (variance f / (d : ℝ) ^ 2) * (1 / 2 : ℝ) / (100 * C₁ * (d : ℝ) ^ (C₂ + 1)) := by
        have hd3 : (d : ℝ) ^ (C₂ + 3) = (d : ℝ) ^ 2 * (d : ℝ) ^ (C₂ + 1) := by
          rw [show (d : ℝ) ^ 2 = (d : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hd_pos]
          congr 1; ring
        rw [hd3]; ring
    _ ≤ (variance f * variance f ^ 2) * Real.log d / (100 * C₁ * (d : ℝ) ^ (C₂ + 1)) := by
        gcongr
        have hvar2 : (1 : ℝ) / (d : ℝ) ^ 2 ≤ variance f ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity) hvar_ge 2
          rwa [div_pow, one_pow] at h
        calc variance f / (d : ℝ) ^ 2 = variance f * (1 / (d : ℝ) ^ 2) := by ring
          _ ≤ variance f * variance f ^ 2 := mul_le_mul_of_nonneg_left hvar2 hvar_pos.le
    _ = (θ / 2) * ((variance f * Real.log d) / (50 * C₁ * d)) := by
        simp only [θ]
        have hd1 : (d : ℝ) ^ (C₂ + 1) = (d : ℝ) ^ C₂ * d := by
          rw [Real.rpow_add hd_pos, Real.rpow_one]
        rw [hd1]; ring
    _ ≤ (θ / 2) * randomRestrictionProb p
          (fun S y ↦ ∃ i : Fin n, θ ≤ influence i (restrict S y f)) := by gcongr
    _ ≤ uniformProb (IsSensitiveAt 1 ε f) := havg

/-- Concrete non-degenerate joint-hypothesis witness for Theorem 6.4 on `Fin 4 → Bool`:
the `0`/`1`-valued 4-variable parity function has degree `4`, takes values in `{0, 1} ⊆ [0, 1]`,
is non-constant, and satisfies `Var[f] = 1 / 4 ≥ 1 / d`. -/
theorem nonvacuity_headline_witness :
    ∃ f : (Fin 4 → Bool) → ℝ,
      (2 : ℕ) ≤ 4 ∧
      f ∈ lowDegree ℝ (Fin 4) 4 ∧
      (∀ x, f x ∈ Set.Icc 0 1) ∧
      (1 : ℝ) / (4 : ℕ) ≤ variance f ∧
      ∃ x y : Fin 4 → Bool, f x ≠ f y := by
  set f : (Fin 4 → Bool) → ℝ := fun x ↦ (1 + chi ℝ (univ : Finset (Fin 4)) x) / 2
  refine ⟨f, by omega, ?_, ?_, ?_, ?_⟩
  · have hfun : f = (1 / 2 : ℝ) • ((fun _ ↦ (1 : ℝ)) + chi ℝ (univ : Finset (Fin 4))) := by
      funext x; simp [f]; ring
    rw [hfun]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (const_mem_lowDegree 4 _)
      (by simpa [Fintype.card_fin] using chi_mem_lowDegree (F := ℝ) (univ : Finset (Fin 4))))
  · intro x
    have h1 := abs_le.1 (abs_chi (univ : Finset (Fin 4)) x).le
    exact ⟨by dsimp [f]; linarith [h1.1], by dsimp [f]; linarith [h1.2]⟩
  · have hfc (S : Finset (Fin 4)) :
        fourierCoeff f S = (if S = ∅ then (1 / 2 : ℝ) else 0) +
          if (univ : Finset (Fin 4)) = S then 1 / 2 else 0 := by
      have hfun : f = fun x ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * chi ℝ (univ : Finset (Fin 4)) x := by
        funext x; simp [f]; ring
      rw [hfun, fourierCoeff_add, fourierCoeff_const, fourierCoeff_const_mul, fourierCoeff_chi]
      split_ifs <;> ring
    have hvar : variance f = 1 / 4 := by
      rw [variance_eq_sum_fourierCoeff_sq, sum_eq_single (univ : Finset (Fin 4))]
      · have hne : (univ : Finset (Fin 4)) ≠ ∅ := by decide
        simp [hfc, hne]; norm_num
      · intro S hS hSu
        have hne : S ≠ ∅ := (mem_filter.1 hS).2
        simp [hfc, hne, hSu.symm]
      · intro h
        exact absurd (mem_filter.2 ⟨mem_univ (univ : Finset (Fin 4)), by decide⟩) h
    rw [hvar]; norm_num
  · refine ⟨fun _ ↦ false, fun i ↦ decide (i = 0), ?_⟩
    have h1 : chi ℝ (univ : Finset (Fin 4)) (fun _ ↦ false) = 1 := by
      simp [chi_eq_prod_signVal]
    have h2 : chi ℝ (univ : Finset (Fin 4)) (fun i ↦ decide (i = 0)) = -1 := by
      rw [chi_eq_prod_signVal, Fin.prod_univ_four]
      norm_num
    simp only [f, h1, h2]
    norm_num

end HeadlineTheorem

end Papers.arxiv_2402_13952
