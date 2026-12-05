module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19553.BackwardLpPropagation

/-!
# Dyadic `L^{2^m}` Backward Operator Propagation

Formalizes the dyadic recursion `deltaRec` (`δ(2^m)`, `main.tex:1529`), the iterated backward
`L^{2^m}` contraction bound `lpNorm_dyadic_qHatOp_le` (`main.tex:1529–1530`), and the `p = 8`
(`m = 3`) specialization bound `deltaRec_three_le` (`main.tex:1583–1584`) for Lee &
Santana-Gijzen (`arXiv:2405.19553v1`).

## Main declarations

- `Papers.arxiv_2405_19553.deltaRec`: dyadic stability factor recursion `δ(2^m)`.
- `Papers.arxiv_2405_19553.deltaRec_zero`, `Papers.arxiv_2405_19553.deltaRec_succ`,
  `Papers.arxiv_2405_19553.one_le_deltaRec`,
  `Papers.arxiv_2405_19553.deltaRec_le_succ`: equational, lower-bound, and monotonicity API
  for `deltaRec`.
- `Papers.arxiv_2405_19553.lpNorm_dyadic_qHatOp_le`: iterated dyadic backward `L^{2^m}`
  contraction bound for `qHatOp`.
- `Papers.arxiv_2405_19553.deltaRec_three_le`: numerical bound `δ(8) ≤ (2 β)^{7/8} γ^{5/4}`
  at `α = 1 / (2 γ^6)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace Papers.arxiv_2405_19553

section DyadicPropagation

/-- Dyadic recursion `δ(2^m)` defined by `δ(1) = 1` (`m = 0`) and
`δ(2^{m+1}) = δ(2^m) (β γ^{2^{m+1}-2} / (1 - α γ^{2^{m+1}-2}))^{1/2^{m+1}}`. -/
def deltaRec (α β γ : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
      let q : ℝ := (2 : ℝ) ^ (m + 1)
      deltaRec α β γ m * (β * γ ^ (q - 2) / (1 - α * γ ^ (q - 2))) ^ (1 / q)

@[simp]
lemma deltaRec_zero (α β γ : ℝ) : deltaRec α β γ 0 = 1 := by simp [deltaRec]

lemma deltaRec_succ (α β γ : ℝ) (m : ℕ) :
    deltaRec α β γ (m + 1) =
      deltaRec α β γ m *
        (β * γ ^ ((2 : ℝ) ^ (m + 1) - 2) / (1 - α * γ ^ ((2 : ℝ) ^ (m + 1) - 2))) ^
          (1 / (2 : ℝ) ^ (m + 1)) := by
  simp [deltaRec]

/-- Lower bound `1 ≤ δ(2^m)` whenever `0 ≤ α`, `1 ≤ β`, `1 ≤ γ`, and
`α γ^{2^m - 2} < 1`. -/
lemma one_le_deltaRec {α β γ : ℝ} (hα0 : 0 ≤ α) (hβ1 : 1 ≤ β) (hγ1 : 1 ≤ γ) :
    ∀ {m : ℕ}, α * γ ^ ((2 : ℝ) ^ m - 2) < 1 → 1 ≤ deltaRec α β γ m
  | 0, _ => le_rfl
  | m + 1, hθ => by
    have hpow_le : (2 : ℝ) ^ m - 2 ≤ (2 : ℝ) ^ (m + 1) - 2 := by
      have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]; linarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) m]
      linarith
    have hγ_mono : γ ^ ((2 : ℝ) ^ m - 2) ≤ γ ^ ((2 : ℝ) ^ (m + 1) - 2) :=
      Real.rpow_le_rpow_of_exponent_le hγ1 hpow_le
    have hθ_prev : α * γ ^ ((2 : ℝ) ^ m - 2) < 1 :=
      (mul_le_mul_of_nonneg_left hγ_mono hα0).trans_lt hθ
    have hih := one_le_deltaRec hα0 hβ1 hγ1 hθ_prev
    rw [deltaRec_succ]
    have h2m1_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (m + 1) :=
            pow_le_pow_right₀ one_le_two (Nat.succ_le_succ (Nat.zero_le m))
    have hγp1 : 1 ≤ γ ^ ((2 : ℝ) ^ (m + 1) - 2) := Real.one_le_rpow hγ1 (by linarith)
    have hnum_ge1 : 1 ≤ β * γ ^ ((2 : ℝ) ^ (m + 1) - 2) :=
      one_le_mul_of_one_le_of_one_le hβ1 hγp1
    have hden_pos : 0 < 1 - α * γ ^ ((2 : ℝ) ^ (m + 1) - 2) := sub_pos.mpr hθ
    have hden_le1 : 1 - α * γ ^ ((2 : ℝ) ^ (m + 1) - 2) ≤ 1 := by
      have : 0 ≤ α * γ ^ ((2 : ℝ) ^ (m + 1) - 2) :=
        mul_nonneg hα0 (Real.rpow_nonneg (by linarith) _)
      linarith
    have hfrac_ge1 : 1 ≤ β * γ ^ ((2 : ℝ) ^ (m + 1) - 2) /
        (1 - α * γ ^ ((2 : ℝ) ^ (m + 1) - 2)) := by
      rw [one_le_div hden_pos]; linarith
    have hfac_ge1 : 1 ≤ (β * γ ^ ((2 : ℝ) ^ (m + 1) - 2) /
        (1 - α * γ ^ ((2 : ℝ) ^ (m + 1) - 2))) ^ (1 / (2 : ℝ) ^ (m + 1)) :=
      Real.one_le_rpow hfrac_ge1 (by positivity)
    exact one_le_mul_of_one_le_of_one_le hih hfac_ge1

/-- Monotonicity step `δ(2^m) ≤ δ(2^{m+1})` whenever `0 ≤ α`, `1 ≤ β`, `1 ≤ γ`, and
`α γ^{2^{m+1} - 2} < 1`. -/
lemma deltaRec_le_succ {α β γ : ℝ} (hα0 : 0 ≤ α) (hβ1 : 1 ≤ β) (hγ1 : 1 ≤ γ) {m : ℕ}
    (hθ : α * γ ^ ((2 : ℝ) ^ (m + 1) - 2) < 1) :
    deltaRec α β γ m ≤ deltaRec α β γ (m + 1) := by
  have hpow_le : (2 : ℝ) ^ m - 2 ≤ (2 : ℝ) ^ (m + 1) - 2 := by
    have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ]; linarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) m]
    linarith
  have hθ_prev : α * γ ^ ((2 : ℝ) ^ m - 2) < 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hγ1 hpow_le) hα0).trans_lt hθ
  have hm_ge1 := one_le_deltaRec hα0 hβ1 hγ1 hθ_prev
  rw [deltaRec_succ]
  have h2m1_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ one_le_two (Nat.succ_le_succ (Nat.zero_le m))
  have hγp1 : 1 ≤ γ ^ ((2 : ℝ) ^ (m + 1) - 2) := Real.one_le_rpow hγ1 (by linarith)
  have hnum_ge1 : 1 ≤ β * γ ^ ((2 : ℝ) ^ (m + 1) - 2) :=
    one_le_mul_of_one_le_of_one_le hβ1 hγp1
  have hden_pos : 0 < 1 - α * γ ^ ((2 : ℝ) ^ (m + 1) - 2) := sub_pos.mpr hθ
  have hden_le1 : 1 - α * γ ^ ((2 : ℝ) ^ (m + 1) - 2) ≤ 1 := by
    have : 0 ≤ α * γ ^ ((2 : ℝ) ^ (m + 1) - 2) :=
      mul_nonneg hα0 (Real.rpow_nonneg (by linarith) _)
    linarith
  have hfac_ge1 : 1 ≤ (β * γ ^ ((2 : ℝ) ^ (m + 1) - 2) /
      (1 - α * γ ^ ((2 : ℝ) ^ (m + 1) - 2))) ^ (1 / (2 : ℝ) ^ (m + 1)) :=
    Real.one_le_rpow ((one_le_div hden_pos).mpr (by linarith)) (by positivity)
  calc deltaRec α β γ m = deltaRec α β γ m * 1 := (mul_one _).symm
    _ ≤ deltaRec α β γ m * _ := mul_le_mul_of_nonneg_left hfac_ge1 (by linarith)

/-- Iterated dyadic backward `L^{2^m}` contraction bound for `qHatOp` under the one-step
`L²` contraction hypothesis. -/
theorem lpNorm_dyadic_qHatOp_le {E : Type*} [MeasurableSpace E] {steps : ℕ}
    (μ : Fin (steps + 1) → Measure E) [∀ k, IsProbabilityMeasure (μ k)]
    (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {gBar : Fin steps → E → ℝ} (hg_bm : ∀ j, IsBoundedMeasurable (gBar j))
    (hg_nn : ∀ j x, 0 ≤ gBar j x)
    (hg_rn : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, gBar j x * h x ∂(μ j.castSucc) = ∫ x, h x ∂(μ j.succ))
    (hP_inv : ∀ (k : Fin (steps + 1)) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, markovStepOp (P k) h x ∂(μ k) = ∫ x, h x ∂(μ k))
    {γ α β : ℝ} (hγ1 : 1 ≤ γ) (hγ_le : ∀ j x, gBar j x ≤ γ)
    (hα0 : 0 ≤ α) (hβ1 : 1 ≤ β)
    (hab : ∀ (m : Fin steps) (h : E → ℝ), IsBoundedMeasurable h → (∀ x, 0 ≤ h x) →
      lpNorm 2 (μ m.castSucc) (qHatStep (gBar m) (P m.castSucc) h) ^ 2 ≤
        α * lpNorm 2 (μ m.succ) h ^ 2 + β * (∫ x, h x ∂(μ m.succ)) ^ 2) :
    ∀ (m : ℕ), α * γ ^ ((2 : ℝ) ^ m - 2) < 1 →
      ∀ (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ steps) (f : E → ℝ), IsBoundedMeasurable f →
        lpNorm ((2 : ℝ) ^ m) (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩)
            (qHatOp gBar P j k f) ≤
          deltaRec α β γ m * lpNorm ((2 : ℝ) ^ m) (μ ⟨k, Nat.lt_succ_of_le hk⟩) f := by
  intro m
  induction m with
  | zero =>
    intro _ j k hjk hk f hf
    simp only [pow_zero, deltaRec_zero, one_mul]
    have hq_bm := isBoundedMeasurable_qHatOp hg_bm P j k hf
    have hq_abs_bm := isBoundedMeasurable_qHatOp hg_bm P j k (isBoundedMeasurable_abs hf)
    have hdom : lpNorm 1 (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) (qHatOp gBar P j k f) ≤
        lpNorm 1 (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩)
          (qHatOp gBar P j k (fun x ↦ |f x|)) :=
      lpNorm_mono _ hq_bm hq_abs_bm fun x ↦
        (abs_qHatOp_le_qHatOp_abs hg_bm hg_nn P hjk hk hf x).trans (le_abs_self _)
    have hnn : ∀ x, 0 ≤ qHatOp gBar P j k (fun y ↦ |f y|) x :=
      qHatOp_nonneg hg_nn P hjk hk fun _ ↦ abs_nonneg _
    have hl1_eq : lpNorm 1 (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩)
          (qHatOp gBar P j k (fun x ↦ |f x|)) =
        lpNorm 1 (μ ⟨k, Nat.lt_succ_of_le hk⟩) f := by
      rw [lpNorm_eq_integral_rpow zero_lt_one _ hq_abs_bm,
        lpNorm_eq_integral_rpow zero_lt_one _ hf]
      simp only [Real.rpow_one, div_one]
      have hcongr : ∫ x, |qHatOp gBar P j k (fun y ↦ |f y|) x|
            ∂(μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) =
          ∫ x, qHatOp gBar P j k (fun y ↦ |f y|) x
            ∂(μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) :=
        integral_congr_ae (ae_of_all _ fun x ↦ abs_of_nonneg (hnn x))
      rw [hcongr]
      exact integral_qHatOp_eq μ P hg_bm
        (fun i h hh ↦ integral_qHatStep_eq_of_rn_inv μ P hg_bm hg_rn hP_inv i hh)
        hjk hk (isBoundedMeasurable_abs hf)
    exact hdom.trans_eq hl1_eq
  | succ m ih =>
    intro hθ j k hjk hk f hf
    have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
    have h2m_mul : 2 * (2 : ℝ) ^ m = (2 : ℝ) ^ (m + 1) := by rw [pow_succ']
    have hpow_le : (2 : ℝ) ^ m - 2 ≤ (2 : ℝ) ^ (m + 1) - 2 := by
      have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]; linarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) m]
      linarith
    have hθ_prev : α * γ ^ ((2 : ℝ) ^ m - 2) < 1 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hγ1 hpow_le) hα0).trans_lt hθ
    have hδm1 := one_le_deltaRec hα0 hβ1 hγ1 hθ_prev
    have hstep := lpNorm_two_mul_qHatOp_le μ P hg_bm hg_nn hγ1 hγ_le h2m_ge1 hα0 hβ1 hδm1
      (by rwa [h2m_mul]) hab (ih hθ_prev) hjk hk hf
    rw [deltaRec_succ]
    simpa only [h2m_mul] using hstep

/-- Numerical bound `δ(8) ≤ (2 β)^{7/8} γ^{5/4}` at `α = 1 / (2 γ^6)` for `1 ≤ β` and
`1 ≤ γ`. -/
lemma deltaRec_three_le {β γ : ℝ} (hβ1 : 1 ≤ β) (hγ1 : 1 ≤ γ) :
    deltaRec (1 / (2 * γ ^ 6)) β γ 3 ≤ (2 * β) ^ (7 / 8 : ℝ) * γ ^ (5 / 4 : ℝ) := by
  have hγ_pos : 0 < γ := by linarith
  have hβ_pos : 0 < β := by linarith
  have hden_bound : ∀ k : ℕ, k ≤ 6 →
      1 / (1 - (1 / (2 * γ ^ 6)) * γ ^ (k : ℝ)) ≤ 2 := fun k hk ↦ by
    have hγk : γ ^ (k : ℝ) ≤ γ ^ (6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hγ1 (by exact_mod_cast hk)
    have hγ6 : γ ^ (6 : ℝ) = γ ^ (6 : ℕ) := by norm_cast
    have hprod_le : (1 / (2 * γ ^ 6)) * γ ^ (k : ℝ) ≤ 1 / 2 := by
      have h1 : (1 / (2 * γ ^ 6)) * γ ^ (k : ℝ) ≤ (1 / (2 * γ ^ 6)) * γ ^ (6 : ℝ) :=
        mul_le_mul_of_nonneg_left hγk (by positivity)
      rw [hγ6] at h1
      have hne : γ ^ (6 : ℕ) ≠ 0 := by positivity
      have h2 : (1 / (2 * γ ^ 6)) * γ ^ (6 : ℕ) = 1 / 2 := by field_simp [hne]
      linarith
    have hden_pos : 0 < 1 - (1 / (2 * γ ^ 6)) * γ ^ (k : ℝ) := by linarith
    rw [div_le_iff₀ hden_pos]
    linarith
  have hstep_le : ∀ (m : ℕ) (k : ℕ), k ≤ 6 → (2 : ℝ) ^ (m + 1) - 2 = (k : ℝ) →
      (β * γ ^ ((2 : ℝ) ^ (m + 1) - 2) /
          (1 - (1 / (2 * γ ^ 6)) * γ ^ ((2 : ℝ) ^ (m + 1) - 2))) ^ (1 / (2 : ℝ) ^ (m + 1)) ≤
        (2 * β * γ ^ (k : ℝ)) ^ (1 / (2 : ℝ) ^ (m + 1)) := fun m k hk hkeq ↦ by
    rw [hkeq]
    have h2m1_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have hγk_nn : 0 ≤ γ ^ (k : ℝ) := Real.rpow_nonneg hγ_pos.le _
    have hd := hden_bound k hk
    have hden_pos : 0 < 1 - (1 / (2 * γ ^ 6)) * γ ^ (k : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hγ1 (by exact_mod_cast hk : (k : ℝ) ≤ 6)
      have hγ6 : γ ^ (6 : ℝ) = γ ^ (6 : ℕ) := by norm_cast
      have hne : γ ^ (6 : ℕ) ≠ 0 := by positivity
      have : (1 / (2 * γ ^ 6)) * γ ^ (k : ℝ) ≤ 1 / 2 := by
        calc (1 / (2 * γ ^ 6)) * γ ^ (k : ℝ)
            ≤ (1 / (2 * γ ^ 6)) * γ ^ (6 : ℝ) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 / 2 := by rw [hγ6]; field_simp [hne]
      linarith
    have hfrac : β * γ ^ (k : ℝ) / (1 - (1 / (2 * γ ^ 6)) * γ ^ (k : ℝ)) ≤
        2 * β * γ ^ (k : ℝ) := by
      rw [div_eq_mul_inv, ← one_div]
      calc (β * γ ^ (k : ℝ)) * (1 / (1 - (1 / (2 * γ ^ 6)) * γ ^ (k : ℝ)))
          ≤ (β * γ ^ (k : ℝ)) * 2 := mul_le_mul_of_nonneg_left hd (mul_nonneg hβ_pos.le hγk_nn)
        _ = 2 * β * γ ^ (k : ℝ) := by ring
    exact Real.rpow_le_rpow (div_nonneg (mul_nonneg hβ_pos.le hγk_nn) hden_pos.le) hfrac
      (by positivity)
  have hd1 : deltaRec (1 / (2 * γ ^ 6)) β γ 1 ≤ (2 * β) ^ (1 / 2 : ℝ) := by
    rw [deltaRec_succ, deltaRec_zero, one_mul]
    have h := hstep_le 0 0 (by omega) (by norm_num)
    simpa using h
  have hd2 : deltaRec (1 / (2 * γ ^ 6)) β γ 2 ≤
      (2 * β) ^ (1 / 2 : ℝ) * (2 * β * γ ^ (2 : ℝ)) ^ (1 / 4 : ℝ) := by
    rw [deltaRec_succ]
    have h := hstep_le 1 2 (by omega) (by norm_num)
    have hnorm : (1 : ℝ) / (2 : ℝ) ^ (1 + 1) = 1 / 4 := by norm_num
    rw [hnorm] at h ⊢
    exact mul_le_mul hd1 h (Real.rpow_nonneg (by
      have hpos : 0 < 1 - (1 / (2 * γ ^ 6)) * γ ^ ((2 : ℝ) ^ 2 - 2) := by
        have h2 : ((2 : ℝ) ^ 2 - 2 : ℝ) = (2 : ℕ) := by norm_num
        have hle := Real.rpow_le_rpow_of_exponent_le hγ1 (by norm_num : (2 : ℝ) ≤ 6)
        have hγ6 : γ ^ (6 : ℝ) = γ ^ (6 : ℕ) := by norm_cast
        have hne : γ ^ (6 : ℕ) ≠ 0 := by positivity
        have : (1 / (2 * γ ^ 6)) * γ ^ ((2 : ℝ) ^ 2 - 2) ≤ 1 / 2 := by
          calc (1 / (2 * γ ^ 6)) * γ ^ ((2 : ℝ) ^ 2 - 2)
              = (1 / (2 * γ ^ 6)) * γ ^ (2 : ℝ) := by norm_num
            _ ≤ (1 / (2 * γ ^ 6)) * γ ^ (6 : ℝ) := mul_le_mul_of_nonneg_left hle (by positivity)
            _ = 1 / 2 := by rw [hγ6]; field_simp [hne]
        linarith
      exact div_nonneg (mul_nonneg hβ_pos.le (Real.rpow_nonneg hγ_pos.le _)) hpos.le) _)
      (Real.rpow_nonneg (by positivity) _)
  have hd3 : deltaRec (1 / (2 * γ ^ 6)) β γ 3 ≤
      ((2 * β) ^ (1 / 2 : ℝ) * (2 * β * γ ^ (2 : ℝ)) ^ (1 / 4 : ℝ)) *
        (2 * β * γ ^ (6 : ℝ)) ^ (1 / 8 : ℝ) := by
    rw [deltaRec_succ]
    have h := hstep_le 2 6 (by omega) (by norm_num)
    have hnorm : (1 : ℝ) / (2 : ℝ) ^ (2 + 1) = 1 / 8 := by norm_num
    rw [hnorm] at h ⊢
    refine mul_le_mul hd2 h (Real.rpow_nonneg (by
      have hpos : 0 < 1 - (1 / (2 * γ ^ 6)) * γ ^ ((2 : ℝ) ^ 3 - 2) := by
        have hγ6 : γ ^ (6 : ℝ) = γ ^ (6 : ℕ) := by norm_cast
        have hne : γ ^ (6 : ℕ) ≠ 0 := by positivity
        have : (1 / (2 * γ ^ 6)) * γ ^ ((2 : ℝ) ^ 3 - 2) = 1 / 2 := by
          have : (2 : ℝ) ^ 3 - 2 = (6 : ℝ) := by norm_num
          rw [this, hγ6]; field_simp [hne]
        linarith
      exact div_nonneg (mul_nonneg hβ_pos.le (Real.rpow_nonneg hγ_pos.le _)) hpos.le) _)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
  refine hd3.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hγ_pos.le _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hγ_pos.le _),
    ← Real.rpow_mul hγ_pos.le, ← Real.rpow_mul hγ_pos.le]
  have h2β_pos : 0 < 2 * β := by positivity
  calc ((2 * β) ^ (1 / 2 : ℝ) * ((2 * β) ^ (1 / 4 : ℝ) * γ ^ ((2 : ℝ) * (1 / 4)))) *
        ((2 * β) ^ (1 / 8 : ℝ) * γ ^ ((6 : ℝ) * (1 / 8)))
      = ((2 * β) ^ (1 / 2 : ℝ) * (2 * β) ^ (1 / 4 : ℝ) * (2 * β) ^ (1 / 8 : ℝ)) *
          (γ ^ ((2 : ℝ) * (1 / 4)) * γ ^ ((6 : ℝ) * (1 / 8))) := by ring
    _ = (2 * β) ^ (1 / 2 + 1 / 4 + 1 / 8 : ℝ) * γ ^ (2 * (1 / 4) + 6 * (1 / 8) : ℝ) := by
        rw [← Real.rpow_add h2β_pos, ← Real.rpow_add h2β_pos, ← Real.rpow_add hγ_pos]
    _ = (2 * β) ^ (7 / 8 : ℝ) * γ ^ (5 / 4 : ℝ) := by norm_num

end DyadicPropagation

end Papers.arxiv_2405_19553
