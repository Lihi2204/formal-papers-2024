module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymyr Braiman, Anatoliy Malyarenko,
   Yuliya Mishura, Yevheniia Anastasiia Rudyk, "Properties of Shannon and R\'{e}nyi entropies of
   the Poisson distribution as the functions of intensity parameter", arXiv:2403.08805 (v1),
   https://arxiv.org/abs/2403.08805. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08805.PoissonEntropy

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Derivatives and Strict Concavity of Poisson Shannon Entropy (`arXiv:2403.08805`)

Formalization of the first and second derivatives of the Poisson Shannon entropy `H_S(λ)` and
its strict concavity on `(0, ∞)` (Section 2 of `Poisson.tex`,
`arXiv:2403.08805v1`).

## Main declarations

- `Papers.arxiv_2403_08805.summable_pow_mul_log_succ_div_factorial`,
  `Papers.arxiv_2403_08805.tsum_pow_mul_log_succ_div_factorial_eq_pnat`,
  `Papers.arxiv_2403_08805.hasDerivAt_poissonShannonEntropy`,
  `Papers.arxiv_2403_08805.deriv_poissonShannonEntropy`,
  `Papers.arxiv_2403_08805.deriv_poissonShannonEntropy_eq_pnat`.
- `Papers.arxiv_2403_08805.summable_pow_mul_log_one_add_inv_div_factorial`,
  `Papers.arxiv_2403_08805.hasDerivAt_deriv_poissonShannonEntropy`,
  `Papers.arxiv_2403_08805.deriv_deriv_poissonShannonEntropy`,
  `Papers.arxiv_2403_08805.deriv_deriv_poissonShannonEntropy_neg`.
- `Papers.arxiv_2403_08805.strictAntiOn_deriv_poissonShannonEntropy`,
  `Papers.arxiv_2403_08805.strictConcaveOn_poissonShannonEntropy`,
  `Papers.arxiv_2403_08805.concaveOn_poissonShannonEntropy`,
  `Papers.arxiv_2403_08805.exists_shannonDerivatives_witness`.

## Source correspondence

In `Poisson.tex` (`arXiv:2403.08805v1`):
- Section 2 (`\eqref{equ1}`): `summable_pow_mul_log_succ_div_factorial`,
  `tsum_pow_mul_log_succ_div_factorial_eq_pnat`, `hasDerivAt_poissonShannonEntropy`,
  `deriv_poissonShannonEntropy`, `deriv_poissonShannonEntropy_eq_pnat`.
- Section 2 (`H_S''(\lambda) < 0` and Theorem 1 concavity):
  `summable_pow_mul_log_one_add_inv_div_factorial`,
  `hasDerivAt_deriv_poissonShannonEntropy`, `deriv_deriv_poissonShannonEntropy`,
  `deriv_deriv_poissonShannonEntropy_neg`, `strictAntiOn_deriv_poissonShannonEntropy`,
  `strictConcaveOn_poissonShannonEntropy`, `concaveOn_poissonShannonEntropy`.
- Concrete non-vacuity witness: `exists_shannonDerivatives_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_08805

open scoped BigOperators Topology
open Filter

/-! ### First derivative of Poisson Shannon entropy -/

private lemma log_factorial_le_sq (k : ℕ) :
    Real.log (k.factorial : ℝ) ≤ (k : ℝ) ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) :=
      (Real.log_le_sub_one_of_pos hk_pos).trans (sub_le_self _ zero_le_one)
    calc
      Real.log (k.factorial : ℝ) ≤ Real.log ((k : ℝ) ^ k) := by
        refine Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos k)) ?_
        exact_mod_cast Nat.factorial_le_pow k
      _ = (k : ℝ) * Real.log (k : ℝ) := Real.log_pow (k : ℝ) k
      _ ≤ (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hlog_le hk_pos.le
      _ = (k : ℝ) ^ 2 := (sq (k : ℝ)).symm

/-- For `0 ≤ lam`, `lam ^ k * Real.log (k + 1) / k!` is summable over `k : ℕ`. -/
theorem summable_pow_mul_log_succ_div_factorial (lam : ℝ) (hlam : 0 ≤ lam) :
    Summable (fun k : ℕ ↦ lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ)) := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · have hzero : (fun k : ℕ ↦ (0 : ℝ) ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ)) = 0 := by
      ext k
      cases k <;> simp
    rw [hzero]
    exact summable_zero
  · have hmaj := summable_rpow_div_factorial 1 zero_lt_one lam hpos 1
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hmaj
    · exact div_nonneg
        (mul_nonneg (pow_nonneg hpos.le k)
          (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k))))
        (Nat.cast_nonneg k.factorial)
    · simp only [pow_one, one_mul, Real.rpow_natCast, Real.rpow_one]
      have hlog : Real.log ((k : ℝ) + 1) ≤ (k : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (add_sub_cancel_right _ 1)
      rw [mul_comm (k : ℝ) (lam ^ k)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog (pow_nonneg hpos.le k))
        (Nat.cast_nonneg k.factorial)

/-- Reindexing `∑' k : ℕ, lam ^ k * Real.log (k + 1) / k!` over `ℕ+` since the `k = 0` term
vanishes. -/
theorem tsum_pow_mul_log_succ_div_factorial_eq_pnat (lam : ℝ) :
    (∑' k : ℕ, lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ)) =
      ∑' k : ℕ+, lam ^ (k : ℕ) * Real.log ((k : ℝ) + 1) / ((k : ℕ).factorial : ℝ) := by
  have habs : Summable (fun k : ℕ ↦ |lam| ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ)) :=
    summable_pow_mul_log_succ_div_factorial |lam| (abs_nonneg lam)
  have hsum : Summable (fun k : ℕ ↦ lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ)) := by
    refine habs.of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
      abs_of_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k))),
      abs_of_nonneg (Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ k.factorial)]
  rw [hsum.tsum_eq_zero_add]
  have h0 : lam ^ 0 * Real.log (((0 : ℕ) : ℝ) + 1) / ((0 : ℕ).factorial : ℝ) = 0 := by simp
  rw [h0, zero_add, ← Equiv.pnatEquivNat.symm.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp

/-- For `0 < lam`, `poissonShannonEntropy` has derivative
`-Real.log lam + Real.exp (-lam) * ∑' k, lam ^ k * Real.log (k + 1) / k!` at `lam`. -/
theorem hasDerivAt_poissonShannonEntropy {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt poissonShannonEntropy
      (-Real.log lam + Real.exp (-lam) *
        ∑' k : ℕ, lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ)) lam := by
  let a : ℝ := lam / 2
  let b : ℝ := max lam 1 + 1
  have ha : 0 < a := half_pos hlam
  have hb : 0 < b := by positivity
  have hb1 : (1 : ℝ) ≤ b := le_add_of_le_of_nonneg (le_max_right lam 1) zero_le_one
  have hlam_mem : lam ∈ Set.Ioo a b :=
    ⟨half_lt_self hlam, lt_add_of_le_of_pos (le_max_left _ _) one_pos⟩
  let g : ℕ → ℝ → ℝ := fun k x ↦ x ^ k * (Real.log (k.factorial : ℝ) / (k.factorial : ℝ))
  let g' : ℕ → ℝ → ℝ :=
    fun k x ↦ (k : ℝ) * x ^ (k - 1) * (Real.log (k.factorial : ℝ) / (k.factorial : ℝ))
  let u : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 3 * b ^ (1 * (k : ℝ)) / (k.factorial : ℝ) ^ (1 : ℝ)
  have hu : Summable u := summable_rpow_div_factorial 1 zero_lt_one b hb 3
  have hg : ∀ k x, x ∈ Set.Ioo a b → HasDerivAt (g k) (g' k x) x :=
    fun k x _ ↦ (hasDerivAt_pow k x).mul_const _
  have hg' : ∀ k x, x ∈ Set.Ioo a b → ‖g' k x‖ ≤ u k := by
    intro k x hx
    have hx0 : 0 ≤ x := (ha.trans hx.1).le
    have hnn : 0 ≤ g' k x := mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hx0 _))
      (div_nonneg (Real.log_natCast_nonneg k.factorial) (Nat.cast_nonneg k.factorial))
    rw [Real.norm_of_nonneg hnn]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [g', u]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp only [Nat.add_one_sub_one, one_mul, Real.rpow_natCast, Real.rpow_one, u, g']
      have hpow : x ^ m ≤ b ^ (m + 1) :=
        (pow_le_pow_left₀ hx0 hx.2.le m).trans (pow_le_pow_right₀ hb1 (Nat.le_succ m))
      have hlog : Real.log ((m + 1).factorial : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 :=
        log_factorial_le_sq (m + 1)
      have hdiv : Real.log ((m + 1).factorial : ℝ) / ((m + 1).factorial : ℝ) ≤
          ((m + 1 : ℕ) : ℝ) ^ 2 / ((m + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _)
      calc
        ((m + 1 : ℕ) : ℝ) * x ^ m * (Real.log ((m + 1).factorial : ℝ) / ((m + 1).factorial : ℝ))
          ≤ ((m + 1 : ℕ) : ℝ) * b ^ (m + 1) * (((m + 1 : ℕ) : ℝ) ^ 2 / ((m + 1).factorial : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) hdiv
              (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb.le _))
        _ = ((m + 1 : ℕ) : ℝ) ^ 3 * b ^ (m + 1) / ((m + 1).factorial : ℝ) := by ring
  have hglam : Summable (fun k ↦ g k lam) := by
    simpa [g, mul_div_assoc] using summable_pow_mul_log_factorial_div_factorial lam hlam.le
  have hderiv_tsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg'
    hlam_mem hglam hlam_mem
  have hsum_g' : Summable (fun k ↦ g' k lam) :=
    hu.of_norm_bounded fun k ↦ hg' k lam hlam_mem
  let L : ℝ := ∑' k : ℕ, lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ)
  let S : ℝ := ∑' k : ℕ, g k lam
  have htsum_eq : (∑' k : ℕ, g' k lam) = L + S := by
    rw [hsum_g'.tsum_eq_zero_add]
    have h0 : g' 0 lam = 0 := by simp [g']
    rw [h0, zero_add]
    have hterm : (fun k : ℕ ↦ g' (k + 1) lam) =
        fun k : ℕ ↦ lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ) + g k lam := by
      ext k
      simp only [g', g, Nat.add_one_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hlog : Real.log (((k : ℝ) + 1) * (k.factorial : ℝ)) =
          Real.log ((k : ℝ) + 1) + Real.log (k.factorial : ℝ) :=
        Real.log_mul hk1 hkf
      rw [hlog]
      field_simp
    have hs1 : Summable (fun k : ℕ ↦ lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ)) :=
      summable_pow_mul_log_succ_div_factorial lam hlam.le
    rw [hterm, hs1.tsum_add hglam]
  rw [htsum_eq] at hderiv_tsum
  have hfn : poissonShannonEntropy =
      fun x : ℝ ↦ x - x * Real.log x + Real.exp (-x) * ∑' k : ℕ, g k x := by
    ext x
    rw [poissonShannonEntropy_def]
    dsimp only [g]
    simp_rw [mul_div_assoc]
  rw [hfn]
  have hd1 : HasDerivAt (fun x : ℝ ↦ x - x * Real.log x) (-Real.log lam) lam := by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - x * Real.log x)
        (1 - (1 * Real.log lam + lam * lam⁻¹)) lam :=
      (hasDerivAt_id lam).sub ((hasDerivAt_id lam).mul (Real.hasDerivAt_log hlam.ne'))
    refine hsub.congr_deriv ?_
    rw [one_mul, mul_inv_cancel₀ hlam.ne']
    ring
  have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) * ∑' k : ℕ, g k x)
      (Real.exp (-lam) * L) lam := by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-lam)) lam := by
      simpa using (hasDerivAt_neg lam).exp
    have hmul := hexp.mul hderiv_tsum
    convert hmul using 1
    dsimp only [S]
    ring
  exact hd1.add hd2

/-- Derivative formula for `poissonShannonEntropy` at `0 < lam`. -/
theorem deriv_poissonShannonEntropy {lam : ℝ} (hlam : 0 < lam) :
    deriv poissonShannonEntropy lam =
      -Real.log lam + Real.exp (-lam) *
        ∑' k : ℕ, lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ) :=
  (hasDerivAt_poissonShannonEntropy hlam).deriv

/-- Equation `(\ref{equ1})` form of `deriv poissonShannonEntropy lam` indexed over `ℕ+`. -/
theorem deriv_poissonShannonEntropy_eq_pnat {lam : ℝ} (hlam : 0 < lam) :
    deriv poissonShannonEntropy lam =
      -Real.log lam + Real.exp (-lam) *
        ∑' k : ℕ+, lam ^ (k : ℕ) * Real.log ((k : ℝ) + 1) / ((k : ℕ).factorial : ℝ) := by
  rw [deriv_poissonShannonEntropy hlam, tsum_pow_mul_log_succ_div_factorial_eq_pnat]

/-! ### Second derivative and strict concavity of Poisson Shannon entropy -/

/-- For `0 ≤ lam`, `lam ^ k * Real.log (1 + (k + 1)⁻¹) / k!` is summable over `k : ℕ`. -/
theorem summable_pow_mul_log_one_add_inv_div_factorial (lam : ℝ) (hlam : 0 ≤ lam) :
    Summable (fun k : ℕ ↦ lam ^ k * Real.log (1 + ((k : ℝ) + 1)⁻¹) / (k.factorial : ℝ)) := by
  have hmaj : Summable (fun k : ℕ ↦ Real.exp lam * poissonWeight lam k) :=
    (summable_poissonWeight lam hlam).mul_left (Real.exp lam)
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hmaj
  · have hge1 : (1 : ℝ) ≤ 1 + ((k : ℝ) + 1)⁻¹ := le_add_of_nonneg_right (by positivity)
    exact div_nonneg (mul_nonneg (pow_nonneg hlam k) (Real.log_nonneg hge1))
      (Nat.cast_nonneg k.factorial)
  · have hpos : (0 : ℝ) < 1 + ((k : ℝ) + 1)⁻¹ := by positivity
    have hlog1 : Real.log (1 + ((k : ℝ) + 1)⁻¹) ≤ ((k : ℝ) + 1)⁻¹ :=
      (Real.log_le_sub_one_of_pos hpos).trans_eq (add_sub_cancel_left 1 _)
    have hinv : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg k))
    have hle1 : Real.log (1 + ((k : ℝ) + 1)⁻¹) ≤ 1 := hlog1.trans hinv
    have hpw : Real.exp lam * poissonWeight lam k = lam ^ k / (k.factorial : ℝ) := by
      rw [poissonWeight_def]
      calc
        Real.exp lam * (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ))
          = (Real.exp lam * Real.exp (-lam)) * (lam ^ k / (k.factorial : ℝ)) := by ring
        _ = lam ^ k / (k.factorial : ℝ) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hpw]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (pow_nonneg hlam k) hle1) (Nat.cast_nonneg k.factorial)

/-- For `0 < lam`, `deriv poissonShannonEntropy` has derivative
`-(lam⁻¹) + Real.exp (-lam) * ∑' k, lam ^ k * Real.log (1 + (k + 1)⁻¹) / k!` at `lam`. -/
theorem hasDerivAt_deriv_poissonShannonEntropy {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (deriv poissonShannonEntropy)
      (-(lam⁻¹) + Real.exp (-lam) *
        ∑' k : ℕ, lam ^ k * Real.log (1 + ((k : ℝ) + 1)⁻¹) / (k.factorial : ℝ)) lam := by
  let a : ℝ := lam / 2
  let b : ℝ := max lam 1 + 1
  have ha : 0 < a := half_pos hlam
  have hb : 0 < b := by positivity
  have hb1 : (1 : ℝ) ≤ b := le_add_of_le_of_nonneg (le_max_right lam 1) zero_le_one
  have hlam_mem : lam ∈ Set.Ioo a b :=
    ⟨half_lt_self hlam, lt_add_of_le_of_pos (le_max_left _ _) one_pos⟩
  let h : ℕ → ℝ → ℝ := fun k x ↦ x ^ k * (Real.log ((k : ℝ) + 1) / (k.factorial : ℝ))
  let h' : ℕ → ℝ → ℝ :=
    fun k x ↦ (k : ℝ) * x ^ (k - 1) * (Real.log ((k : ℝ) + 1) / (k.factorial : ℝ))
  let u : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2 * b ^ (1 * (k : ℝ)) / (k.factorial : ℝ) ^ (1 : ℝ)
  have hu : Summable u := summable_rpow_div_factorial 1 zero_lt_one b hb 2
  have hh : ∀ k x, x ∈ Set.Ioo a b → HasDerivAt (h k) (h' k x) x :=
    fun k x _ ↦ (hasDerivAt_pow k x).mul_const _
  have hh' : ∀ k x, x ∈ Set.Ioo a b → ‖h' k x‖ ≤ u k := by
    intro k x hx
    have hx0 : 0 ≤ x := (ha.trans hx.1).le
    have hnn : 0 ≤ h' k x := mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hx0 _))
      (div_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k)))
        (Nat.cast_nonneg k.factorial))
    rw [Real.norm_of_nonneg hnn]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [h', u]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp only [Nat.add_one_sub_one, one_mul, Real.rpow_natCast, Real.rpow_one, u, h']
      have hpow : x ^ m ≤ b ^ (m + 1) :=
        (pow_le_pow_left₀ hx0 hx.2.le m).trans (pow_le_pow_right₀ hb1 (Nat.le_succ m))
      have hlog : Real.log (((m + 1 : ℕ) : ℝ) + 1) ≤ ((m + 1 : ℕ) : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (add_sub_cancel_right _ 1)
      have hdiv : Real.log (((m + 1 : ℕ) : ℝ) + 1) / ((m + 1).factorial : ℝ) ≤
          ((m + 1 : ℕ) : ℝ) / ((m + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _)
      calc
        ((m + 1 : ℕ) : ℝ) * x ^ m * (Real.log (((m + 1 : ℕ) : ℝ) + 1) / ((m + 1).factorial : ℝ))
          ≤ ((m + 1 : ℕ) : ℝ) * b ^ (m + 1) * (((m + 1 : ℕ) : ℝ) / ((m + 1).factorial : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) hdiv
              (div_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))
                (Nat.cast_nonneg _))
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb.le _))
        _ = ((m + 1 : ℕ) : ℝ) ^ 2 * b ^ (m + 1) / ((m + 1).factorial : ℝ) := by ring
  have hhlam : Summable (fun k ↦ h k lam) := by
    simpa [h, mul_div_assoc] using summable_pow_mul_log_succ_div_factorial lam hlam.le
  have hderiv_tsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hh hh'
    hlam_mem hhlam hlam_mem
  have hsum_h' : Summable (fun k ↦ h' k lam) :=
    hu.of_norm_bounded fun k ↦ hh' k lam hlam_mem
  let M : ℝ := ∑' k : ℕ, lam ^ k * Real.log (1 + ((k : ℝ) + 1)⁻¹) / (k.factorial : ℝ)
  let T : ℝ := ∑' k : ℕ, h k lam
  have htsum_eq : (∑' k : ℕ, h' k lam) = M + T := by
    rw [hsum_h'.tsum_eq_zero_add]
    have h0 : h' 0 lam = 0 := by simp [h']
    rw [h0, zero_add]
    have hterm : (fun k : ℕ ↦ h' (k + 1) lam) =
        fun k : ℕ ↦ lam ^ k * Real.log (1 + ((k : ℝ) + 1)⁻¹) / (k.factorial : ℝ) + h k lam := by
      ext k
      simp only [h', h, Nat.add_one_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h1inv : 1 + ((k : ℝ) + 1)⁻¹ ≠ 0 := by positivity
      have hprod : ((k : ℝ) + 1) + 1 = ((k : ℝ) + 1) * (1 + ((k : ℝ) + 1)⁻¹) := by
        field_simp
      have hlog : Real.log (((k : ℝ) + 1) + 1) =
          Real.log ((k : ℝ) + 1) + Real.log (1 + ((k : ℝ) + 1)⁻¹) := by
        rw [hprod, Real.log_mul hk1 h1inv]
      rw [hlog]
      field_simp
      rw [add_comm]
    have hs1 : Summable
        (fun k : ℕ ↦ lam ^ k * Real.log (1 + ((k : ℝ) + 1)⁻¹) / (k.factorial : ℝ)) :=
      summable_pow_mul_log_one_add_inv_div_factorial lam hlam.le
    rw [hterm, hs1.tsum_add hhlam]
  rw [htsum_eq] at hderiv_tsum
  have hd1 : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-(lam⁻¹)) lam :=
    (Real.hasDerivAt_log hlam.ne').neg
  have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) * ∑' k : ℕ, h k x)
      (Real.exp (-lam) * M) lam := by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-lam)) lam := by
      simpa using (hasDerivAt_neg lam).exp
    have hmul := hexp.mul hderiv_tsum
    convert hmul using 1
    dsimp only [T]
    ring
  have heq : deriv poissonShannonEntropy =ᶠ[𝓝 lam]
      fun x : ℝ ↦ -Real.log x + Real.exp (-x) * ∑' k : ℕ, h k x := by
    refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds hlam) fun x hx ↦ ?_
    rw [deriv_poissonShannonEntropy hx]
    dsimp only [h]
    simp_rw [mul_div_assoc]
  exact (hd1.add hd2).congr_of_eventuallyEq heq

/-- Second derivative formula for `poissonShannonEntropy` at `0 < lam`. -/
theorem deriv_deriv_poissonShannonEntropy {lam : ℝ} (hlam : 0 < lam) :
    deriv (deriv poissonShannonEntropy) lam =
      -(lam⁻¹) + Real.exp (-lam) *
        ∑' k : ℕ, lam ^ k * Real.log (1 + ((k : ℝ) + 1)⁻¹) / (k.factorial : ℝ) :=
  (hasDerivAt_deriv_poissonShannonEntropy hlam).deriv

/-- For `0 < lam`, the second derivative `deriv (deriv poissonShannonEntropy) lam` is strictly
negative. -/
theorem deriv_deriv_poissonShannonEntropy_neg {lam : ℝ} (hlam : 0 < lam) :
    deriv (deriv poissonShannonEntropy) lam < 0 := by
  rw [deriv_deriv_poissonShannonEntropy hlam]
  have hexp_sum : Summable (fun k : ℕ ↦ lam ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp lam).summable.comp_injective Nat.succ_injective
  have htsum_succ : (∑' k : ℕ, lam ^ (k + 1) / ((k + 1).factorial : ℝ)) = Real.exp lam - 1 := by
    have h0 := (NormedSpace.expSeries_div_hasSum_exp lam).summable.tsum_eq_zero_add
    rw [(NormedSpace.expSeries_div_hasSum_exp lam).tsum_eq, ← Real.exp_eq_exp_ℝ] at h0
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h0
    linarith
  have hsum_div : Summable (fun k : ℕ ↦ lam ^ k / ((k + 1).factorial : ℝ)) := by
    have hcongr : (fun k : ℕ ↦ lam⁻¹ * (lam ^ (k + 1) / ((k + 1).factorial : ℝ))) =
        fun k : ℕ ↦ lam ^ k / ((k + 1).factorial : ℝ) := by
      ext k
      rw [pow_succ']
      field_simp [hlam.ne']
    rw [← hcongr]
    exact hexp_sum.mul_left lam⁻¹
  have htsum_div : (∑' k : ℕ, lam ^ k / ((k + 1).factorial : ℝ)) = lam⁻¹ * (Real.exp lam - 1) := by
    have hcongr : (fun k : ℕ ↦ lam ^ k / ((k + 1).factorial : ℝ)) =
        fun k : ℕ ↦ lam⁻¹ * (lam ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      ext k
      rw [pow_succ']
      field_simp [hlam.ne']
    rw [hcongr, tsum_mul_left, htsum_succ]
  have hle_sum : (∑' k : ℕ, lam ^ k * Real.log (1 + ((k : ℝ) + 1)⁻¹) / (k.factorial : ℝ)) ≤
      ∑' k : ℕ, lam ^ k / ((k + 1).factorial : ℝ) := by
    refine (summable_pow_mul_log_one_add_inv_div_factorial lam hlam.le).tsum_le_tsum (fun k ↦ ?_)
      hsum_div
    have hpos : (0 : ℝ) < 1 + ((k : ℝ) + 1)⁻¹ := by positivity
    have hlog : Real.log (1 + ((k : ℝ) + 1)⁻¹) ≤ ((k : ℝ) + 1)⁻¹ :=
      (Real.log_le_sub_one_of_pos hpos).trans_eq (add_sub_cancel_left 1 _)
    have hmul : lam ^ k * Real.log (1 + ((k : ℝ) + 1)⁻¹) / (k.factorial : ℝ) ≤
        lam ^ k * ((k : ℝ) + 1)⁻¹ / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (pow_nonneg hlam.le k))
        (Nat.cast_nonneg k.factorial)
    refine hmul.trans_eq ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp
  have hlt_exp : (∑' k : ℕ, lam ^ k * Real.log (1 + ((k : ℝ) + 1)⁻¹) / (k.factorial : ℝ)) <
      lam⁻¹ * Real.exp lam := by
    refine hle_sum.trans_lt ?_
    rw [htsum_div]
    exact mul_lt_mul_of_pos_left (sub_one_lt (Real.exp lam)) (inv_pos.mpr hlam)
  have hmul_exp : Real.exp (-lam) *
      (∑' k : ℕ, lam ^ k * Real.log (1 + ((k : ℝ) + 1)⁻¹) / (k.factorial : ℝ)) < lam⁻¹ := by
    calc
      Real.exp (-lam) * (∑' k : ℕ, lam ^ k * Real.log (1 + ((k : ℝ) + 1)⁻¹) / (k.factorial : ℝ))
        < Real.exp (-lam) * (lam⁻¹ * Real.exp lam) :=
          mul_lt_mul_of_pos_left hlt_exp (Real.exp_pos (-lam))
      _ = (Real.exp (-lam) * Real.exp lam) * lam⁻¹ := by ring
      _ = lam⁻¹ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  linarith

/-- `deriv poissonShannonEntropy` is strictly antitone on `(0, ∞)`. -/
theorem strictAntiOn_deriv_poissonShannonEntropy :
    StrictAntiOn (deriv poissonShannonEntropy) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · exact (hasDerivAt_deriv_poissonShannonEntropy hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    exact deriv_deriv_poissonShannonEntropy_neg hx

/-- `poissonShannonEntropy` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_poissonShannonEntropy :
    StrictConcaveOn ℝ (Set.Ioi 0) poissonShannonEntropy := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi (0 : ℝ)) (fun x hx ↦ ?_) ?_
  · exact (hasDerivAt_poissonShannonEntropy hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact strictAntiOn_deriv_poissonShannonEntropy

/-- `poissonShannonEntropy` is concave on `(0, ∞)`. -/
theorem concaveOn_poissonShannonEntropy :
    ConcaveOn ℝ (Set.Ioi 0) poissonShannonEntropy :=
  strictConcaveOn_poissonShannonEntropy.concaveOn

/-- Concrete non-vacuity witness verifying strict concavity and negative second derivative of
`poissonShannonEntropy`. -/
theorem exists_shannonDerivatives_witness :
    deriv (deriv poissonShannonEntropy) 1 < 0 ∧
      (1 / 2 : ℝ) * poissonShannonEntropy 1 + (1 / 2 : ℝ) * poissonShannonEntropy 3 <
        poissonShannonEntropy 2 := by
  refine ⟨deriv_deriv_poissonShannonEntropy_neg zero_lt_one, ?_⟩
  have hconc := strictConcaveOn_poissonShannonEntropy.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (3 : ℝ) ∈ Set.Ioi 0) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 3 = 2 by norm_num] at hconc
  exact hconc

end Papers.arxiv_2403_08805
